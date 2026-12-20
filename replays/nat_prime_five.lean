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
s 2
s 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n1
* 13 3
= 14 7
imp 15 9
all 16
imp 17 9
= 3 1
imp 19 9
= 3 7
imp 20 21
imp 18 22
all 23
imp 24 9
imp 12 25
imp 26 9"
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
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 59 106
imp 445 83
all 446
imp 447 83
imp 448 83
imp 189 449
imp 291 450
all 451
= 1 17
imp 297 453
imp 448 454
all 455
imp 456 83
imp 314 457
imp 458 83
imp 452 459
imp 252 460
imp 314 461
all 462
all 463
* 286 1
* 286 5
+ 466 51
= 465 467
imp 468 83
all 469
all 470
imp 470 83
imp 472 83
all 473
= 8 286
imp 475 83
all 476
imp 477 83
s 286
s 479
s 480
= 59 481
imp 482 83
all 483
imp 484 83
imp 485 83
imp 478 486
imp 291 487
all 488
s 481
+ 490 1
* 479 479
= 491 492
imp 493 83
all 494
imp 495 83
= 287 481
imp 497 83
all 498
imp 499 83
= 491 230
imp 501 83
all 502
imp 503 83
imp 189 486
imp 291 505
all 506
= 1 481
imp 297 508
imp 485 509
all 510
imp 511 83
imp 500 512
imp 513 83
imp 507 514
imp 504 515
imp 500 516
hyp
spec 463 481 518
spec 517 286 519
+ 286 479
= 521 481
spec 498 479 518
= 521 1
+ 51 51
+ 51 525
+ 51 526
+ 51 527
= 481 1
+ 527 51
= 530 1
+ 526 51
+ 51 532
= 533 207
= 532 1
+ 525 51
+ 51 536
= 537 207
+ 525 1
+ 51 207
= 539 540
+ 51 5
+ 542 1
+ 51 8
= 543 544
all 545
spec 23 51 518
spec 546 51 547
spec 541 51 548
refl 537
law 550
subst 538 536 526 549 551
+ 526 1
+ 51 539
= 553 554
spec 546 525 547
spec 555 51 556
subst 535 537 527 552 557
refl 533
law 559
subst 534 532 527 558 560
+ 527 1
+ 51 553
= 562 563
spec 546 526 547
spec 564 51 565
subst 531 533 528 561 566
s 527
= 1 530
+ 527 0
s 570
= 571 178
add0 527
law 573
refl 571
law 575
subst 572 570 527 574 576
addS 527 0
law 578
subst 531 571 568 577 579
refl 530
law 581
subst 569 530 568 580 582
= 481 178
= 480 1
s 526
= 1 532
+ 526 0
s 588
= 589 178
add0 526
law 591
refl 589
law 593
subst 590 588 526 592 594
addS 526 0
law 596
subst 535 589 586 595 597
refl 532
law 599
subst 587 532 586 598 600
= 480 178
= 479 1
s 525
= 1 536
= 536 1
+ 525 0
s 607
= 608 178
add0 525
law 610
refl 608
law 612
subst 609 607 525 611 613
addS 525 0
law 615
subst 606 608 604 614 616
refl 536
law 618
subst 605 536 604 617 619
= 479 178
= 1 525
= 525 1
+ 51 0
s 624
= 625 178
add0 51
law 627
refl 625
law 629
subst 626 624 51 628 630
addS 51 0
law 632
subst 623 625 286 631 633
refl 525
law 635
subst 622 525 286 634 636
refl 479
law 638
subst 621 286 525 637 639
subst 603 604 536 620 640
subst 603 536 526 549 641
refl 480
law 643
subst 602 479 526 642 644
subst 585 586 532 601 645
subst 585 532 527 558 646
refl 481
law 648
subst 584 480 527 647 649
subst 529 568 530 583 650
subst 529 530 528 567 651
subst 508 481 528 652 649
+ 525 526
spec 541 526 548
+ 525 479
= 656 539
refl 656
law 658
subst 657 479 526 642 659
+ 1 479
= 521 661
refl 521
law 663
subst 662 286 525 637 664
subst 524 656 654 660 665
subst 524 654 528 655 666
subst 524 528 481 653 667
mp 522 523 668
intro 669
mp 500 520 670
+ 490 479
= 672 492
spec 494 479 518
= 672 1
+ 51 528
+ 51 676
+ 51 677
+ 51 678
= 1 492
= 492 1
* 526 526
= 682 1
+ 526 676
= 684 1
+ 525 676
+ 51 686
= 687 207
spec 541 676 548
refl 687
law 690
subst 688 686 678 689 691
spec 555 676 556
subst 685 687 679 692 693
* 51 526
* 525 526
+ 695 696
= 697 1
+ 526 696
= 699 553
= 696 1
+ 526 526
= 702 1
+ 51 654
= 704 207
refl 704
law 706
subst 705 654 528 655 707
spec 555 526 556
subst 703 704 676 708 709
+ 695 695
= 711 1
+ 526 695
= 713 553
= 695 1
* 51 525
+ 208 716
= 717 1
+ 51 716
= 719 207
= 716 1
+ 208 208
= 722 1
+ 51 208
= 724 207
spec 56 51 518
refl 724
law 727
subst 725 208 51 726 728
+ 1 208
= 722 730
refl 722
law 732
subst 731 208 51 726 733
subst 723 724 525 729 734
* 51 207
+ 208 55
= 736 737
* 51 8
* 51 5
+ 740 55
= 739 741
all 742
spec 74 51 518
spec 743 51 744
spec 738 51 745
subst 721 722 525 735 746
refl 719
law 748
subst 720 716 525 747 749
+ 1 716
= 717 751
refl 717
law 753
subst 752 208 51 726 754
subst 718 719 526 750 755
spec 738 525 745
subst 715 717 526 756 757
refl 713
law 759
subst 714 695 526 758 760
+ 1 695
= 711 762
refl 711
law 764
subst 763 695 526 758 765
subst 712 713 702 761 766
* 525 1
+ 55 55
= 768 769
* 542 1
+ 55 59
= 771 772
all 773
spec 80 51 518
spec 774 51 775
spec 770 526 776
subst 701 711 702 767 777
subst 701 702 676 710 778
refl 699
law 780
subst 700 696 676 779 781
+ 1 696
= 697 783
refl 697
law 785
subst 784 695 526 758 786
subst 698 699 684 782 787
* 526 1
+ 55 768
= 789 790
spec 774 525 775
spec 791 526 792
subst 683 697 684 788 793
subst 683 684 679 694 794
* 526 479
= 796 789
refl 796
law 798
subst 797 479 526 642 799
* 1 479
= 492 801
refl 492
law 803
subst 802 479 526 642 804
subst 681 796 682 800 805
subst 681 682 679 795 806
subst 680 492 679 807 804
+ 676 526
= 809 1
+ 528 526
+ 51 811
= 812 207
= 811 1
+ 527 526
+ 51 815
= 816 207
= 815 1
+ 51 702
= 819 207
refl 819
law 821
subst 820 702 676 710 822
spec 564 526 565
subst 818 819 677 823 824
refl 816
law 826
subst 817 815 677 825 827
+ 528 1
+ 51 562
= 829 830
spec 546 527 547
spec 831 526 832
subst 814 816 678 828 833
refl 812
law 835
subst 813 811 678 834 836
+ 676 1
+ 51 829
= 838 839
spec 546 528 547
spec 840 526 841
subst 810 812 679 837 842
+ 676 479
= 844 838
refl 844
law 846
subst 845 479 526 642 847
= 672 661
= 490 1
+ 528 51
= 851 1
+ 51 530
= 853 207
refl 853
law 855
subst 854 530 528 567 856
spec 831 51 832
subst 852 853 676 857 858
s 528
= 1 851
+ 528 0
s 862
= 863 178
add0 528
law 865
refl 863
law 867
subst 864 862 528 866 868
addS 528 0
law 870
subst 852 863 860 869 871
refl 851
law 873
subst 861 851 860 872 874
= 490 178
refl 490
law 877
subst 876 481 528 652 878
subst 850 860 851 875 879
subst 850 851 676 859 880
refl 672
law 882
subst 849 490 676 881 883
subst 675 844 809 848 884
subst 675 809 679 843 885
subst 675 679 492 808 886
mp 673 674 887
intro 888
mp 496 671 889
= 1 286
= 465 481
imp 892 83
all 893
imp 894 83
= 465 5
imp 896 83
all 897
imp 898 83
imp 899 83
* 286 286
+ 901 51
= 902 1
+ 1 51
= 902 904
= 901 1
* 525 525
= 907 1
+ 525 525
spec 541 525 548
+ 716 716
= 911 1
+ 525 716
= 913 539
refl 913
law 915
subst 914 716 525 747 916
= 911 751
refl 911
law 919
subst 918 716 525 747 920
subst 912 913 909 917 921
spec 770 525 776
subst 908 911 909 922 923
subst 908 909 527 910 924
* 525 286
= 926 768
refl 926
law 928
subst 927 286 525 637 929
* 1 286
= 901 931
refl 901
law 933
subst 932 286 525 637 934
subst 906 926 907 930 935
subst 906 907 527 925 936
refl 902
law 938
subst 905 901 527 937 939
subst 903 530 528 567 940
subst 903 528 481 653 941
spec 473 286 518
subst 900 902 481 942 943
subst 485 1 286 518 518
mp 895 944 945
intro 946
spec 199 1 518
spec 198 286 948
mp 478 949 518
mp 291 950 518
mp 891 947 951
intro 952
intro 953
intro 954
gen 955
mp 489 890 956
intro 957
* 286 17
+ 959 51
= 465 960
imp 961 83
spec 470 5 518
spec 962 1 963
mp 468 964 518
mp 83 518 965
intro 966
gen 967
mp 470 518 968
intro 969
dne 970
intro 971
gen 972
mp 474 958 973
intro 974
imp 189 83
s 960
+ 977 1
= 978 960
imp 979 83
all 980
imp 981 83
spec 166 467 518
+ 960 1
= 984 960
imp 985 83
all 986
imp 987 83
* 286 106
+ 989 51
s 990
+ 991 1
= 992 990
imp 993 83
all 994
imp 995 83
+ 990 1
= 997 5
imp 998 83
all 999
imp 1000 83
= 992 5
imp 1002 83
all 1003
imp 1004 83
imp 1001 1005
imp 996 1006
* 286 121
+ 1008 51
s 1009
+ 1010 1
= 1011 17
imp 1012 83
all 1013
imp 1014 83
= 1011 5
imp 1016 83
all 1017
imp 1018 83
imp 102 1019
imp 1015 1020
all 1021
s 467
spec 119 1023 518
spec 1022 467 1024
spec 1007 467 1025
* 286 153
+ 1027 1
= 1028 960
imp 1029 83
all 1030
imp 1031 83
= 978 1027
imp 1033 83
all 1034
imp 1035 83
* 286 256
= 992 1037
imp 1038 83
all 1039
imp 1040 83
+ 1037 1
= 1042 5
imp 1043 83
all 1044
imp 1045 83
imp 1046 1005
imp 1041 1047
* 286 6
spec 1022 1049 1024
spec 1048 467 1050
= 1023 1049
= 977 1
imp 1053 1005
spec 104 1023 518
spec 1054 1049 1055
+ 5 5
+ 51 1057
+ 51 1058
= 1 1027
= 1027 1
* 525 542
+ 51 17
* 525 1063
= 1064 1
+ 542 542
+ 1063 1063
= 1067 1
+ 5 542
+ 51 1069
+ 17 1063
+ 51 1071
= 1072 207
+ 17 207
+ 51 25
= 1074 1075
+ 106 8
+ 5 107
= 1077 1078
all 1079
spec 34 5 518
spec 1080 51 1081
spec 1076 5 1082
refl 1070
law 1084
subst 1073 1069 1058 1083 1085
+ 1063 1
= 1087 1075
spec 546 5 547
spec 1088 542 1089
subst 1068 1070 1059 1086 1090
* 51 542
+ 1092 1092
* 51 1063
+ 1094 1094
= 1095 1
+ 542 1092
+ 1063 1094
= 1098 1087
= 1094 1
+ 208 740
* 51 17
+ 208 1102
= 1103 1
+ 51 740
+ 51 1102
= 1106 207
spec 56 5 518
refl 1105
law 1109
subst 1107 740 5 1108 1110
+ 1 1102
= 1103 1112
refl 1101
law 1114
subst 1113 208 51 726 1115
subst 1104 1105 542 1111 1116
spec 738 5 745
subst 1100 1101 542 1117 1118
refl 1097
law 1120
subst 1099 1092 542 1119 1121
+ 1 1094
= 1095 1123
refl 1093
law 1125
subst 1124 1092 542 1119 1126
subst 1096 1097 1066 1122 1127
spec 770 542 776
subst 1065 1093 1066 1128 1129
subst 1065 1066 1059 1091 1130
* 525 6
* 525 153
= 1133 768
= 153 1
+ 5 51
= 25 42
spec 15 5 518
spec 1137 51 1138
+ 17 51
= 1 1140
= 1140 1
+ 5 0
s 1143
+ 17 0
s 1145
= 1146 178
add0 5
law 1148
refl 1144
law 1150
subst 1147 1143 5 1149 1151
addS 5 0
law 1153
subst 1142 1144 6 1152 1154
refl 1136
law 1156
subst 1141 1136 6 1155 1157
subst 1135 1136 542 1139 1158
refl 1132
law 1160
subst 1134 6 542 1159 1161
* 1 153
= 1027 1163
refl 1049
law 1165
subst 1164 286 525 637 1166
subst 1061 1132 1062 1162 1167
subst 1061 1062 1059 1131 1168
subst 1060 1049 1059 1169 1166
+ 1058 51
+ 17 17
+ 51 1172
+ 1173 51
= 1174 1
+ 1057 51
+ 51 1176
+ 1172 51
+ 51 1178
= 1179 207
= 1178 1
+ 5 1136
+ 17 1140
= 1183 25
refl 1182
law 1185
subst 1184 1136 542 1139 1186
+ 1172 1
+ 17 25
= 1188 1189
+ 129 1
= 1191 1077
all 1192
spec 23 5 518
spec 1193 5 1194
spec 1190 51 1195
subst 1181 1182 1069 1187 1196
subst 1181 1069 1058 1083 1197
refl 1177
law 1199
subst 1180 1176 1058 1198 1200
+ 1173 1
+ 51 1188
= 1202 1203
spec 546 1057 547
spec 1204 51 1205
subst 1175 1177 1059 1201 1206
s 1058
= 1 1174
+ 1058 0
s 1210
+ 1173 0
s 1212
= 1213 178
add0 1058
law 1215
refl 1211
law 1217
subst 1214 1210 1058 1216 1218
addS 1058 0
law 1220
subst 1175 1211 1208 1219 1221
refl 1171
law 1223
subst 1209 1171 1208 1222 1224
= 977 178
= 960 1
= 960 904
= 959 1
* 525 5
* 525 17
= 1231 1
+ 740 740
+ 1102 1102
= 1234 1
+ 5 740
+ 17 1102
= 1237 25
refl 1236
law 1239
subst 1238 740 5 1108 1240
= 1234 1112
refl 1233
law 1243
subst 1242 740 5 1108 1244
subst 1235 1236 1057 1241 1245
spec 770 5 776
subst 1232 1233 1057 1246 1247
* 1 17
= 959 1249
refl 466
law 1251
subst 1250 286 525 637 1252
subst 1229 1230 1057 1248 1253
refl 467
law 1255
subst 1228 466 1057 1254 1256
subst 1227 1176 1058 1198 1257
refl 1023
law 1259
subst 1226 467 1058 1258 1260
subst 1053 1208 1171 1225 1261
subst 1053 1171 1059 1207 1262
subst 1053 1059 1049 1170 1263
mp 1052 1056 1264
mp 1036 1051 1265
+ 466 1
= 1267 960
imp 1268 83
all 1269
imp 1270 83
= 1028 466
imp 1272 83
all 1273
imp 1274 83
= 1042 959
imp 1276 83
all 1277
imp 1278 83
+ 959 1
= 1280 5
imp 1281 83
all 1282
imp 1283 83
imp 1284 1046
imp 1279 1285
* 286 320
+ 1287 1
= 1288 17
imp 1289 83
all 1290
imp 1291 83
= 1288 5
imp 1293 83
all 1294
imp 1295 83
imp 102 1296
imp 1292 1297
all 1298
spec 119 1049 518
spec 1299 465 1300
spec 1286 467 1301
= 287 286
imp 1303 83
all 1304
imp 1305 83
= 418 5
imp 1307 83
all 1308
imp 1309 83
= 1042 466
imp 1311 83
all 1312
imp 1313 83
imp 1310 1314
imp 1306 1315
= 1280 466
imp 1317 83
all 1318
imp 1319 83
imp 102 1320
imp 1306 1321
all 1322
= 287 106
imp 1324 83
all 1325
imp 1326 83
= 1280 142
imp 1328 83
all 1329
imp 1330 83
imp 102 1331
imp 1327 1332
all 1333
all 1334
spec 151 286 518
spec 1335 286 1336
spec 1323 6 1337
spec 1316 1 1338
spec 86 286 518
mp 1306 1339 1340
spec 221 1 518
spec 220 5 1342
mp 976 1343 518
mp 171 1341 1344
mp 1275 1302 1345
= 466 1
imp 1347 1284
spec 104 465 518
spec 1348 467 1349
mp 468 1350 518
mp 1271 1346 1351
mp 1032 1266 1352
mp 982 1026 1353
spec 86 467 518
mp 988 1354 1355
mp 982 983 1356
mp 83 518 1357
intro 1358
s 959
+ 1360 1
= 1361 959
imp 1362 83
all 1363
imp 1364 83
spec 166 466 518
= 1280 959
imp 1367 83
all 1368
imp 1369 83
s 989
+ 1371 1
= 1372 989
imp 1373 83
all 1374
imp 1375 83
+ 989 1
= 1377 5
imp 1378 83
all 1379
imp 1380 83
= 1372 5
imp 1382 83
all 1383
imp 1384 83
imp 1381 1385
imp 1376 1386
s 1008
+ 1388 1
= 1389 17
imp 1390 83
all 1391
imp 1392 83
= 1389 5
imp 1394 83
all 1395
imp 1396 83
imp 102 1397
imp 1393 1398
all 1399
s 466
spec 119 1401 518
spec 1400 466 1402
spec 1387 466 1403
= 1267 959
imp 1405 83
all 1406
imp 1407 83
= 1361 466
imp 1409 83
all 1410
imp 1411 83
= 1372 959
imp 1413 83
all 1414
imp 1415 83
imp 1284 1385
imp 1416 1417
spec 1400 465 1402
spec 1418 466 1419
= 1401 465
= 1360 1
imp 1422 1385
spec 104 1401 518
spec 1423 465 1424
= 1 466
refl 465
law 1427
subst 1426 465 467 518 1428
= 1 960
subst 1430 467 1058 1258 1256
s 1057
= 1 1178
+ 1057 0
s 1434
+ 1172 0
s 1436
= 1437 178
add0 1057
law 1439
refl 1435
law 1441
subst 1438 1434 1057 1440 1442
addS 1057 0
law 1444
subst 1181 1435 1432 1443 1445
refl 1176
law 1447
subst 1433 1176 1432 1446 1448
= 1360 178
refl 1401
law 1451
subst 1450 466 1057 1254 1452
subst 1422 1432 1176 1449 1453
subst 1422 1176 1058 1198 1454
subst 1422 1058 467 1431 1455
subst 1422 467 465 1429 1456
mp 1421 1425 1457
mp 1412 1420 1458
spec 1323 1 1337
spec 1322 5 1460
mp 1306 1461 1340
mp 189 1462 518
mp 1408 1459 1463
mp 1365 1404 1464
spec 86 466 518
mp 1370 1465 1466
mp 1365 1366 1467
mp 83 518 1468
intro 1469
mp 976 1359 1470
intro 1471
dne 1472
intro 1473
gen 1474
gen 1475
mp 471 975 1476
intro 1477
= 236 121
imp 1479 83
all 1480
imp 1481 83
= 321 230
imp 1483 83
all 1484
imp 1485 83
imp 1486 83
imp 1482 1487
imp 1488 83
imp 1489 102
all 1490
imp 1491 449
imp 291 1492
all 1493
imp 1494 83
imp 314 1495
imp 1496 83
imp 459 1497
imp 1497 459
imp 1499 83
imp 1498 1500
spec 443 5 518
mp 1499 518 518
intro 1503
intro 1504
mp 1501 1502 1505
intro 1506
dne 1507
mp 314 518 518
= 8 106
imp 1510 83
all 1511
imp 1512 83
= 59 121
imp 1514 83
all 1515
imp 1516 83
imp 1517 83
imp 1513 1518
imp 291 1519
spec 1520 1 518
mp 291 1521 518
imp 1310 83
imp 1523 1513
spec 225 5 518
spec 1524 1 1525
imp 1489 83
all 1527
spec 278 17 518
= 321 121
imp 1530 83
all 1531
imp 1532 83
spec 166 106 518
* 256 256
+ 1535 1
= 1536 121
imp 1537 83
all 1538
imp 1539 83
= 321 1535
imp 1541 83
all 1542
imp 1543 83
v n5
s 1545
+ 1546 1
* 320 320
= 1547 1548
imp 1549 83
all 1550
imp 1551 83
+ 1548 1
= 1553 5
imp 1554 83
all 1555
imp 1556 83
= 1547 5
imp 1558 83
all 1559
imp 1560 83
imp 1557 1561
imp 1552 1562
v n6
s 1564
+ 1565 1
= 1566 17
imp 1567 83
all 1568
imp 1569 83
= 1566 5
imp 1571 83
all 1572
imp 1573 83
imp 102 1574
imp 1570 1575
all 1576
* 153 153
spec 119 256 518
spec 1577 1578 1579
spec 1563 106 1580
mp 1544 1581 518
= 1536 227
imp 1583 83
all 1584
imp 1585 83
= 1553 408
imp 1587 83
all 1588
imp 1589 83
= 409 5
imp 1591 83
all 1592
imp 1593 83
imp 1594 1557
imp 1590 1595
* 1546 1546
+ 1597 1
= 1598 17
imp 1599 83
all 1600
imp 1601 83
= 1598 5
imp 1603 83
all 1604
imp 1605 83
imp 102 1606
imp 1602 1607
all 1608
* 1 1
spec 119 1578 518
spec 1609 1610 1611
spec 1596 106 1612
= 321 17
imp 1614 83
all 1615
imp 1616 83
= 321 5
imp 1618 83
all 1619
imp 1620 83
= 1553 69
imp 1622 83
all 1623
imp 1624 83
imp 1621 1625
imp 1617 1626
= 1547 106
imp 1628 83
all 1629
imp 1630 83
* 1546 17
+ 1632 1
= 1633 142
imp 1634 83
all 1635
imp 1636 83
imp 102 1637
imp 1631 1638
all 1639
= 1566 106
imp 1641 83
all 1642
imp 1643 83
* 1565 17
+ 1645 1
= 1646 142
imp 1647 83
all 1648
imp 1649 83
imp 102 1650
imp 1644 1651
all 1652
all 1653
spec 151 153 518
spec 1654 1 1655
spec 1640 153 1656
spec 1627 1 1657
= 418 17
imp 1659 83
all 1660
imp 1661 83
imp 115 1621
imp 325 1663
= 1547 17
imp 1665 83
all 1666
imp 1667 83
imp 102 1561
imp 1668 1669
all 1670
spec 119 153 518
spec 1671 5 1672
spec 1664 1 1673
mp 1662 1674 518
= 236 1545
imp 1676 83
all 1677
imp 1678 83
= 1547 230
imp 1680 83
all 1681
imp 1682 83
imp 1683 83
imp 1679 1684
imp 1685 83
imp 1686 115
spec 1687 1 518
mp 1489 1688 518
mp 102 1675 1689
mp 1310 1658 1690
mp 1310 1691 1690
mp 1586 1613 1692
mp 1482 518 518
intro 1694
intro 1695
mp 1488 518 1696
intro 1697
dne 1698
mp 1482 1693 1699
mp 1540 1582 1700
mp 1533 1534 1701
mp 83 518 1702
intro 1703
gen 1704
mp 1528 1529 1705
intro 1706
dne 1707
intro 1708
mp 223 1526 1709
mp 189 1522 1710
mp 448 1711 518
intro 1712
intro 1713
intro 1714
gen 1715
mp 1494 1509 1716
intro 1717
mp 1497 1508 1718
intro 1719
intro 1720
intro 1721
gen 1722
gen 1723
mp 464 1478 1724
intro 1725
mp 291 518 518
intro 1727
intro 1728
mp 303 518 1729
intro 1730
dne 1731
mp 291 518 1732
imp 425 83
all 1734
spec 278 5 518
= 1 106
imp 297 1737
imp 1517 1738
all 1739
imp 1740 83
imp 1327 1741
imp 1742 83
= 154 106
imp 1744 83
all 1745
imp 1746 83
= 70 106
imp 1748 83
all 1749
imp 1750 83
* 106 1
= 1752 5
imp 1753 83
all 1754
imp 1755 83
imp 1310 305
imp 1327 1757
imp 1756 1758
spec 318 5 518
spec 1759 17 1760
mp 1751 1761 518
mp 314 1762 518
= 7 106
imp 1764 83
all 1765
imp 1766 83
= 418 153
imp 1768 83
all 1769
imp 1770 83
imp 171 1310
imp 1771 1772
imp 102 1621
imp 1617 1774
all 1775
spec 119 6 518
spec 1776 178 1777
spec 1773 17 1778
= 418 6
imp 1780 83
all 1781
imp 1782 83
imp 115 1783
spec 160 5 518
spec 1784 1 1785
imp 1489 115
spec 1787 1 518
mp 425 1788 518
mp 102 1786 1789
mp 158 1779 1790
= 7 121
imp 1792 83
all 1793
imp 1794 83
imp 1489 1795
spec 354 17 518
mp 1327 518 518
intro 1798
intro 1799
mp 1742 518 1800
intro 1801
dne 1802
mp 1327 1797 1803
spec 1796 1 1804
mp 425 1805 518
mp 1767 1791 1806
mp 1747 1763 1807
mp 1743 1808 518
mp 83 518 1809
intro 1810
gen 1811
mp 1735 1736 1812
intro 1813
dne 1814
intro 1815
intro 1816
intro 1817
gen 1818
mp 435 1733 1819
intro 1820
intro 1821
mp 439 518 1822
spec 406 1 518
mp 291 1824 518
mp 305 1825 518
imp 1686 102
all 1827
imp 1828 1518
imp 291 1829
spec 1830 1 518
= 51 1
imp 1832 83
imp 1833 291
imp 384 1834
spec 195 51 518
spec 1835 1 1836
= 0 1
imp 1838 83
imp 1839 384
imp 91 1840
spec 195 0 518
spec 1841 1 1842
spec 91 1 518
mp 91 1843 1844
= 17 0
imp 1846 83
spec 379 1 518
spec 378 17 1848
= 64 17
spec 446 5 518
* 5 17
= 1852 1
= 1 69
= 70 1249
spec 66 5 518
spec 1855 1 1856
refl 59
law 1858
subst 1854 59 64 1857 1859
subst 1853 59 17 518 1860
mp 1850 1851 1861
intro 1862
mp 448 1849 1863
= 0 17
= 207 106
imp 1866 83
all 1867
imp 1868 83
imp 384 1839
spec 174 0 518
spec 1870 17 1871
= 207 286
imp 1873 83
all 1874
imp 1875 83
imp 291 384
imp 1876 1877
imp 102 384
imp 329 1879
all 1880
spec 119 51 518
spec 1881 286 1882
spec 1878 17 1883
spec 96 51 518
mp 1876 1884 1885
mp 1327 1886 518
mp 1869 1872 1887
refl 17
law 1889
subst 1737 17 0 518 1890
mp 1865 1888 1891
intro 1892
mp 1847 1864 1893
refl 0
law 1895
subst 176 0 1 518 1896
mp 176 1894 1897
intro 1898
mp 1839 1845 1899
mp 384 1837 1900
= 5 17
= 17 1
imp 1903 83
imp 1310 1904
spec 174 5 518
spec 1905 17 1906
mp 1747 1907 518
= 70 17
refl 1
law 1910
subst 298 1 51 518 1911
spec 53 5 518
subst 1909 51 1 1912 1913
subst 1854 59 5 1914 1859
subst 1903 59 17 518 1915
mp 1902 1908 1916
intro 1917
refl 51
law 1919
subst 296 51 1 518 1920
mp 296 1918 1921
intro 1922
mp 1833 1901 1923
mp 291 1831 1924
= 409 121
imp 1926 83
all 1927
imp 1928 83
* 106 106
+ 1930 1
= 1931 1545
imp 1932 83
all 1933
imp 1934 83
imp 1935 1687
= 409 1564
imp 1937 83
all 1938
imp 1939 83
= 236 1564
imp 1941 83
all 1942
imp 1943 83
= 1566 230
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
imp 1944 1949
imp 1950 83
imp 1951 102
imp 1940 1952
all 1953
spec 429 106 518
spec 1954 5 1955
spec 1936 1 1956
* 106 17
+ 1958 1
= 1959 121
imp 1960 83
all 1961
imp 1962 83
= 409 1958
imp 1964 83
all 1965
imp 1966 83
* 121 106
= 1931 1968
imp 1969 83
all 1970
imp 1971 83
+ 1968 1
= 1973 5
imp 1974 83
all 1975
imp 1976 83
= 1931 5
imp 1978 83
all 1979
imp 1980 83
imp 1977 1981
imp 1972 1982
* 121 121
+ 1984 1
= 1985 17
imp 1986 83
all 1987
imp 1988 83
= 1985 5
imp 1990 83
all 1991
imp 1992 83
imp 102 1993
imp 1989 1994
all 1995
spec 119 227 518
spec 1996 69 1997
spec 1983 106 1998
= 25 17
imp 2000 83
all 2001
imp 2002 83
= 25 106
imp 2004 83
all 2005
imp 2006 83
= 107 121
imp 2008 83
all 2009
imp 2010 83
* 121 5
= 1931 2012
imp 2013 83
all 2014
imp 2015 83
imp 115 2016
imp 2011 2017
= 122 1545
imp 2019 83
all 2020
imp 2021 83
* 1545 5
= 141 2023
imp 2024 83
all 2025
imp 2026 83
imp 102 2027
imp 2022 2028
all 2029
+ 1545 1
= 2031 106
imp 2032 83
all 2033
imp 2034 83
* 1545 17
+ 2036 1
= 2037 142
imp 2038 83
all 2039
imp 2040 83
imp 102 2041
imp 2035 2042
all 2043
all 2044
spec 151 5 518
spec 2045 17 2046
spec 2030 5 2047
spec 2018 5 2048
imp 111 83
= 122 5
imp 2051 83
all 2052
imp 2053 83
imp 2054 83
= 8 121
imp 2056 83
all 2057
imp 2058 83
imp 2055 2059
spec 191 17 518
spec 2060 5 2061
mp 2050 2062 518
mp 2007 2049 2063
spec 86 5 518
mp 2003 2064 2065
mp 1967 1999 2066
= 69 106
= 1958 1
imp 2069 1977
spec 104 69 518
spec 2070 106 2071
mp 2068 2072 518
mp 1963 2067 2073
mp 1929 1957 2074
mp 1489 2075 518
intro 2076
gen 2077
mp 1491 1925 2078
mp 448 2079 1863
mp 83 518 2080
intro 2081
all 1787
spec 1830 5 518
mp 314 2084 518
= 1931 121
imp 2086 83
all 2087
imp 2088 83
= 1985 1545
imp 2090 83
all 2091
imp 2092 83
imp 1686 2054
imp 2093 2094
spec 1954 17 1955
spec 2095 1 2096
= 1931 1958
imp 2098 83
all 2099
imp 2100 83
= 1985 1968
imp 2102 83
all 2103
imp 2104 83
imp 1977 1993
imp 2105 2106
* 1545 1545
+ 2108 1
= 2109 17
imp 2110 83
all 2111
imp 2112 83
= 2109 5
imp 2114 83
all 2115
imp 2116 83
imp 102 2117
imp 2113 2118
all 2119
spec 119 408 518
spec 2120 69 2121
spec 2107 106 2122
= 107 106
imp 2124 83
all 2125
imp 2126 83
= 122 121
imp 2128 83
all 2129
imp 2130 83
= 1985 2012
imp 2132 83
all 2133
imp 2134 83
imp 2054 2135
imp 2131 2136
= 2031 1545
imp 2138 83
all 2139
imp 2140 83
= 2037 2023
imp 2142 83
all 2143
imp 2144 83
imp 102 2145
imp 2141 2146
all 2147
+ 1564 1
= 2149 106
imp 2150 83
all 2151
imp 2152 83
* 1564 17
+ 2154 1
= 2155 142
imp 2156 83
all 2157
imp 2158 83
imp 102 2159
imp 2153 2160
all 2161
all 2162
spec 151 17 518
spec 2163 17 2164
spec 2148 17 2165
spec 2137 5 2166
spec 86 17 518
mp 2127 2167 2168
mp 111 2169 518
mp 2101 2123 2170
mp 1963 2171 2073
mp 2089 2097 2172
mp 1489 2173 518
intro 2174
gen 2175
mp 2083 2085 2176
mp 1751 2177 518
mp 83 518 2178
intro 2179
mp 185 2082 2180
intro 2181
dne 2182
mp 83 518 2183
intro 2184
gen 2185
mp 294 518 2186
intro 2187
dne 2188
intro 2189
mp 219 518 518
intro 2191
intro 2192
mp 397 518 2193
intro 2194
dne 2195
mp 219 2190 2196
intro 2197
mp 397 518 1729
intro 2199
dne 2200
mp 291 2198 2201
intro 2202
mp 398 518 518
intro 2204
intro 2205
mp 400 518 2206
intro 2207
dne 2208
mp 398 2203 2209
intro 2210
mp 295 518 518
intro 2212
intro 2213
mp 400 518 2214
intro 2215
dne 2216
mp 295 2211 2217
intro 2218
mp 401 2219 518
mp 83 518 2220
intro 2221
gen 2222
mp 403 1826 2223
intro 2224
dne 2225
intro 2226
dne 2227
intro 2228
mp 435 518 518
intro 2230
intro 2231
mp 437 518 2232
intro 2233
dne 2234
mp 435 2229 2235
intro 2236
mp 437 518 1729
intro 2238
dne 2239
mp 291 2237 2240
intro 2241
mp 438 2242 518
intro 2243
mp 440 1823 2244
intro 2245
gen 2246
mp 444 1726 2247
intro 2248
spec 225 1 518
spec 224 5 2250
= 418 106
imp 2252 83
all 2253
imp 2254 83
spec 166 17 518
+ 230 1
= 2257 106
imp 2258 83
all 2259
imp 2260 83
= 321 1578
imp 2262 83
all 2263
imp 2264 83
+ 1578 1
= 2266 5
imp 2267 83
all 2268
imp 2269 83
imp 2270 1621
imp 2265 2271
* 178 178
spec 1671 2273 1672
spec 2272 17 2274
mp 422 518 518
intro 2276
intro 2277
mp 424 518 2278
intro 2279
dne 2280
mp 422 2275 2281
= 2257 408
imp 2283 83
all 2284
imp 2285 83
= 2266 1930
imp 2287 83
all 2288
imp 2289 83
imp 1981 2270
imp 2290 2291
= 1536 17
imp 2293 83
all 2294
imp 2295 83
= 1536 5
imp 2297 83
all 2298
imp 2299 83
imp 102 2300
imp 2296 2301
all 2302
spec 119 2273 518
spec 2303 227 2304
spec 2292 17 2305
= 2266 142
imp 2307 83
all 2308
imp 2309 83
imp 171 2310
imp 1747 2311
= 418 121
imp 2313 83
all 2314
imp 2315 83
* 256 17
+ 2317 1
= 2318 2012
imp 2319 83
all 2320
imp 2321 83
imp 102 2322
imp 2316 2323
all 2324
* 320 17
+ 2326 1
= 2327 142
imp 2328 83
all 2329
imp 2330 83
imp 102 2331
imp 325 2332
all 2333
all 2334
spec 151 178 518
spec 2335 5 2336
spec 2325 178 2337
spec 2312 5 2338
mp 219 2339 518
mp 219 2340 518
mp 2286 2306 2341
mp 413 2342 518
mp 2261 2282 2343
mp 2255 2256 2344
intro 2345
mp 396 2251 2346
intro 2347
intro 2348
gen 2349
gen 2350
gen 2351
mp 430 2249 2352
intro 2353
spec 367 1 518
mp 291 2355 518
mp 305 2356 518
imp 1767 83
imp 291 2358
imp 2359 83
imp 2360 83
imp 448 2361
imp 2362 83
imp 2363 83
all 2364
imp 2365 83
spec 2364 1 518
spec 378 5 1848
mp 295 2368 518
= 0 5
spec 1870 5 1871
spec 1878 5 1883
mp 1876 2372 1885
mp 314 2373 518
mp 329 2371 2374
refl 5
law 2376
subst 453 5 0 518 2377
mp 2370 2375 2378
intro 2379
mp 376 2369 2380
mp 176 2381 1897
intro 2382
mp 1839 1845 2383
mp 384 1837 2384
mp 296 518 1921
intro 2386
mp 1833 2385 2387
mp 291 518 2388
spec 195 1 518
spec 194 5 2390
spec 394 1 518
spec 393 5 2392
mp 295 2393 518
mp 376 2394 2380
mp 189 2391 2395
mp 356 2396 518
mp 219 2389 2397
intro 2398
mp 398 2212 2399
intro 2400
mp 401 2367 2401
intro 2402
intro 2403
mp 356 518 518
intro 2405
intro 2406
mp 358 518 2407
intro 2408
dne 2409
mp 356 2404 2410
intro 2411
mp 297 518 518
intro 2413
intro 2414
mp 358 518 2415
intro 2416
dne 2417
mp 297 2412 2418
intro 2419
mp 359 518 518
intro 2421
intro 2422
mp 361 518 2423
intro 2424
dne 2425
mp 359 2420 2426
intro 2427
mp 361 518 2214
intro 2429
dne 2430
mp 295 2428 2431
intro 2432
mp 362 2433 518
mp 2366 518 2434
intro 2435
gen 2436
mp 364 2357 2437
intro 2438
dne 2439
intro 2440
intro 2441
gen 2442
mp 407 2354 2443
intro 2444
+ 142 1
= 2446 17
imp 2447 83
all 2448
imp 2449 83
= 107 142
imp 2451 83
all 2452
imp 2453 83
= 122 140
imp 2455 83
all 2456
imp 2457 83
= 141 5
imp 2459 83
all 2460
imp 2461 83
imp 2462 2054
imp 2458 2463
= 2031 17
imp 2465 83
all 2466
imp 2467 83
= 2031 5
imp 2469 83
all 2470
imp 2471 83
imp 102 2472
imp 2468 2473
all 2474
spec 119 17 518
spec 2475 70 2476
spec 2464 5 2477
= 122 2012
imp 2479 83
all 2480
imp 2481 83
imp 384 2482
spec 390 17 518
spec 2483 1 2484
mp 176 518 1897
intro 2486
mp 1839 1845 2487
mp 384 2485 2488
mp 2454 2478 2489
= 142 1
imp 2491 2462
spec 104 70 518
spec 2492 5 2493
mp 280 2494 518
mp 2450 2490 2495
intro 2496
* 17 0
mul0 17
law 2499
= 142 1752
refl 70
law 2502
subst 2501 1 0 518 2503
subst 2491 2498 0 2500 2504
= 1 142
subst 2506 70 5 518 2503
subst 1903 70 0 2505 2507
mp 375 518 2508
intro 2509
mp 177 2497 2510
mp 111 518 2511
intro 2512
gen 2513
mp 282 518 2514
intro 2515
dne 2516
intro 2517
intro 2518
gen 2519
gen 2520
mp 395 2445 2521
intro 2522
* 17 51
+ 2524 1
= 2525 69
imp 2526 83
all 2527
imp 2528 83
= 25 2524
imp 2530 83
all 2531
imp 2532 83
* 106 51
= 107 2534
imp 2535 83
all 2536
imp 2537 83
+ 2534 1
= 2539 5
imp 2540 83
all 2541
imp 2542 83
imp 2543 115
imp 2538 2544
= 122 17
imp 2546 83
all 2547
imp 2548 83
imp 102 2054
imp 2549 2550
all 2551
* 5 51
spec 119 5 518
spec 2552 2553 2554
spec 2545 59 2555
= 5 2553
imp 1903 115
spec 104 5 518
spec 2558 2553 2559
= 1 2524
refl 2553
law 2562
subst 2561 2553 5 1913 2563
mp 2557 2560 2564
mp 2533 2556 2565
= 2539 142
imp 2567 83
all 2568
imp 2569 83
imp 384 2570
imp 2127 2571
= 141 2012
imp 2573 83
all 2574
imp 2575 83
imp 102 2576
imp 2131 2577
all 2578
spec 2045 5 2046
spec 2579 51 2580
spec 2572 1 2581
mp 2003 2582 2065
mp 384 2583 518
mp 2529 2566 2584
intro 2585
gen 2586
gen 2587
mp 391 2523 2588
intro 2589
spec 373 1 518
subst 295 5 0 518 518
mp 372 2591 2592
mp 176 518 2593
intro 2594
intro 2595
intro 2596
gen 2597
gen 2598
mp 380 2590 2599
intro 2600
spec 49 1 518
* 0 5
= 1 2603
refl 48
law 2605
subst 2604 48 5 518 2606
subst 1903 48 0 2602 2607
mp 375 518 2608
intro 2609
gen 2610
mp 371 518 2611
intro 2612
dne 2613
intro 2614
gen 2615
mp 374 2601 2616
intro 2617
imp 453 83
imp 2619 83
imp 297 2620
imp 2621 83
imp 2622 83
imp 448 2623
imp 2624 83
imp 2625 83
all 2626
imp 2627 83
spec 2626 1 518
mp 356 2413 518
intro 2630
mp 359 2212 2631
intro 2632
mp 362 2629 2633
intro 2634
mp 2628 518 2635
intro 2636
dne 2637
intro 2638
intro 2639
gen 2640
mp 301 1727 2641
intro 2642
mp 304 518 2643
intro 2644
dne 2645
intro 2646
intro 2647
gen 2648
mp 368 2618 2649
intro 2650
imp 425 1767
imp 1327 2652
spec 351 5 518
spec 2653 1 2654
mp 314 2655 518
mp 255 2656 518
intro 2657
gen 2658
intro 2659
gen 2660
mp 355 2651 2661
intro 2662
imp 115 83
imp 2664 1767
spec 221 5 518
spec 2665 1 2666
= 154 17
imp 2668 83
all 2669
imp 2670 83
spec 166 5 518
= 409 17
imp 2673 83
all 2674
imp 2675 83
= 154 408
imp 2677 83
all 2678
imp 2679 83
= 418 1930
imp 2681 83
all 2682
imp 2683 83
imp 1981 1310
imp 2684 2685
spec 1776 227 1777
spec 2686 5 2687
spec 347 5 518
mp 314 2689 518
mp 2680 2688 2690
= 409 227
imp 2692 83
all 2693
imp 2694 83
= 1931 408
imp 2696 83
all 2697
imp 2698 83
imp 1594 1981
imp 2699 2700
spec 1996 1610 1997
spec 2701 5 2702
= 1931 69
imp 2704 83
all 2705
imp 2706 83
imp 115 2707
imp 111 2708
spec 2045 1 2046
spec 149 5 2710
spec 2709 1 2711
mp 102 2712 518
mp 102 2713 518
mp 2695 2703 2714
mp 248 518 518
intro 2716
intro 2717
mp 254 518 2718
intro 2719
dne 2720
mp 248 2715 2721
mp 2676 2691 2722
mp 2671 2672 2723
intro 2724
mp 185 2667 2725
intro 2726
intro 2727
gen 2728
gen 2729
mp 352 2663 2730
intro 2731
s 740
+ 2733 1
= 2734 227
imp 2735 83
all 2736
imp 2737 83
= 7 2733
imp 2739 83
all 2740
imp 2741 83
s 1102
= 154 2743
imp 2744 83
all 2745
imp 2746 83
+ 2743 1
= 2748 5
imp 2749 83
all 2750
imp 2751 83
imp 2752 171
imp 2747 2753
imp 102 1310
imp 1662 2755
all 2756
s 55
spec 119 178 518
spec 2757 2758 2759
spec 2754 1610 2760
= 178 2758
= 6 1
imp 2763 171
spec 104 178 518
spec 2764 2758 2765
= 1 2733
= 2733 1
spec 15 1 518
spec 14 51 2769
= 1 1136
= 1136 1
+ 1 0
s 2773
= 1144 178
add0 1
law 2776
refl 2774
law 2778
subst 2775 2773 1 2777 2779
addS 1 0
law 2781
subst 2772 2774 178 2780 2782
refl 904
law 2784
subst 2771 904 178 2783 2785
= 2733 178
spec 56 1 518
refl 2758
law 2789
subst 2787 55 1 2788 2790
subst 2768 178 904 2786 2791
subst 2768 904 207 2770 2792
subst 2767 2758 207 2793 2790
subst 2763 904 207 2770 2786
subst 2763 207 2758 2794 2795
mp 2762 2766 2796
mp 2742 2761 2797
= 2748 408
imp 2799 83
all 2800
imp 2801 83
imp 1594 2752
imp 2802 2803
* 51 106
s 2805
+ 2806 1
= 2807 17
imp 2808 83
all 2809
imp 2810 83
= 2807 5
imp 2812 83
all 2813
imp 2814 83
imp 102 2815
imp 2811 2816
all 2817
spec 119 2758 518
spec 2818 1610 2819
spec 2804 1610 2820
= 2748 69
imp 2822 83
all 2823
imp 2824 83
imp 102 2825
imp 329 2826
imp 314 2827
= 2748 142
imp 2829 83
all 2830
imp 2831 83
imp 102 2832
imp 329 2833
imp 1327 2834
all 2835
all 2836
spec 341 51 518
spec 2837 1 2838
spec 2836 1 2839
spec 2828 1 2840
mp 291 2841 518
spec 1878 1 1883
mp 1876 2843 1885
mp 291 2844 518
mp 384 2842 2845
spec 86 1 518
mp 86 2846 2847
mp 2738 2821 2848
= 1610 1610
= 227 1
imp 2851 1594
spec 104 1610 518
spec 2852 1610 2853
refl 1610
law 2855
mp 2850 2854 2856
mp 240 2849 2857
mp 2738 2798 2858
intro 2859
gen 2860
mp 348 2732 2861
intro 2862
= 331 2326
imp 2864 83
all 2865
imp 2866 83
* 1545 106
s 2868
+ 2869 1
* 1546 106
= 2870 2871
imp 2872 83
all 2873
imp 2874 83
+ 2871 1
= 2876 5
imp 2877 83
all 2878
imp 2879 83
= 2870 5
imp 2881 83
all 2882
imp 2883 83
imp 2880 2884
imp 2875 2885
* 1564 121
s 2887
+ 2888 1
= 2889 17
imp 2890 83
all 2891
imp 2892 83
= 2889 5
imp 2894 83
all 2895
imp 2896 83
imp 102 2897
imp 2893 2898
all 2899
* 256 5
s 142
spec 119 2902 518
spec 2900 2901 2903
spec 2886 70 2904
+ 140 51
+ 2906 1
= 2907 2326
imp 2908 83
all 2909
imp 2910 83
= 331 2906
imp 2912 83
all 2913
imp 2914 83
+ 2868 51
= 2870 2916
imp 2917 83
all 2918
imp 2919 83
+ 2916 1
= 2921 5
imp 2922 83
all 2923
imp 2924 83
imp 2925 2884
imp 2920 2926
+ 142 51
spec 2900 2928 2903
spec 2927 2901 2929
= 2902 2928
= 330 1
imp 2932 2884
spec 104 2902 518
spec 2933 2928 2934
* 5 106
+ 51 2936
= 1 2906
= 2906 1
+ 2936 51
* 17 121
+ 2941 1
+ 1 2941
= 2942 2943
spec 15 2936 518
spec 2944 51 2945
= 2906 904
* 121 1
* 1 121
= 2948 2949
spec 66 106 518
spec 2950 5 2951
refl 2928
law 2953
subst 2947 142 2936 2952 2954
subst 2939 2940 2937 2946 2955
subst 2938 2928 2937 2956 2954
s 2936
+ 2941 51
= 1 2959
= 2959 1
+ 2936 0
s 2962
+ 2941 0
s 2964
= 2965 178
add0 2936
law 2967
refl 2963
law 2969
subst 2966 2962 2936 2968 2970
addS 2936 0
law 2972
subst 2961 2963 2958 2971 2973
refl 2940
law 2975
subst 2960 2940 2958 2974 2976
= 330 178
refl 2902
law 2979
subst 2978 142 2936 2952 2980
subst 2932 2958 2940 2977 2981
subst 2932 2940 2937 2946 2982
subst 2932 2937 2928 2957 2983
mp 2931 2935 2984
mp 2915 2930 2985
+ 140 17
+ 2987 1
= 2988 2326
imp 2989 83
all 2990
imp 2991 83
= 2907 2987
imp 2993 83
all 2994
imp 2995 83
+ 2868 106
= 2921 2997
imp 2998 83
all 2999
imp 3000 83
+ 2997 1
= 3002 5
imp 3003 83
all 3004
imp 3005 83
imp 3006 2925
imp 3001 3007
+ 2887 51
+ 3009 1
= 3010 17
imp 3011 83
all 3012
imp 3013 83
= 3010 5
imp 3015 83
all 3016
imp 3017 83
imp 102 3018
imp 3014 3019
all 3020
+ 142 5
spec 119 2928 518
spec 3021 3022 3023
spec 3008 2901 3024
= 141 140
imp 3026 83
all 3027
imp 3028 83
+ 2868 1
= 3030 2868
imp 3031 83
all 3032
imp 3033 83
+ 2868 5
= 2921 3035
imp 3036 83
all 3037
imp 3038 83
imp 384 3039
imp 3034 3040
+ 2887 1
= 3042 2887
imp 3043 83
all 3044
imp 3045 83
+ 2887 17
+ 3047 1
+ 2887 5
= 3048 3049
imp 3050 83
all 3051
imp 3052 83
imp 102 3053
imp 3046 3054
all 3055
v n7
* 3057 1545
+ 3058 1
= 3059 106
imp 3060 83
all 3061
imp 3062 83
+ 3058 17
+ 3064 1
= 3065 129
imp 3066 83
all 3067
imp 3068 83
imp 102 3069
imp 3063 3070
all 3071
all 3072
spec 138 142 518
spec 3073 142 3074
spec 3056 51 3075
spec 3041 5 3076
spec 86 142 518
mp 3029 3077 3078
mp 329 3079 518
mp 2996 3025 3080
= 3022 2901
= 2987 1
imp 3083 3006
spec 104 3022 518
spec 3084 2901 3085
+ 5 2936
= 1 2326
= 2326 1
+ 51 106
* 3090 5
+ 51 121
* 3092 17
= 3093 1
+ 740 142
+ 1102 140
= 3096 1
+ 5 142
+ 17 140
= 3099 25
refl 3098
law 3101
subst 3100 142 2936 2952 3102
+ 1 140
= 3096 3104
refl 3095
law 3106
subst 3105 740 5 1108 3107
subst 3097 3098 3087 3103 3108
* 3092 1
+ 55 2948
= 3110 3111
spec 774 106 775
spec 3112 5 3113
subst 3094 3095 3087 3109 3114
= 2326 1249
= 320 1
+ 106 51
+ 1 121
= 122 3119
spec 15 106 518
spec 3120 51 3121
+ 121 51
= 1 3123
= 3123 1
+ 106 0
s 3126
+ 121 0
s 3128
= 3129 178
add0 106
law 3131
refl 3127
law 3133
subst 3130 3126 106 3132 3134
addS 106 0
law 3136
subst 3125 3127 256 3135 3137
refl 3118
law 3139
subst 3124 3118 256 3138 3140
subst 3117 3118 3090 3122 3141
refl 2901
law 3143
subst 3116 256 3090 3142 3144
subst 3089 3091 3087 3115 3145
subst 3088 2901 3087 3146 3144
+ 2936 5
spec 2944 5 2945
= 2987 42
refl 3022
law 3151
subst 3150 142 2936 2952 3152
subst 3083 3148 3087 3149 3153
subst 3083 3087 2901 3147 3154
mp 3082 3086 3155
mp 2992 3081 3156
mp 2911 2986 3157
mp 2867 2905 3158
= 1547 121
imp 3160 83
all 3161
imp 3162 83
= 2876 2012
imp 3164 83
all 3165
imp 3166 83
imp 115 3167
imp 3163 3168
= 1566 1545
imp 3170 83
all 3171
imp 3172 83
= 1646 2023
imp 3174 83
all 3175
imp 3176 83
imp 102 3177
imp 3173 3178
all 3179
s 3057
+ 3181 1
= 3182 106
imp 3183 83
all 3184
imp 3185 83
* 3181 17
+ 3187 1
= 3188 142
imp 3189 83
all 3190
imp 3191 83
imp 102 3192
imp 3186 3193
all 3194
all 3195
spec 151 256 518
spec 3196 17 3197
spec 3180 5 3198
spec 3169 1 3199
mp 325 3200 518
mp 102 3201 518
mp 2331 3159 3202
intro 3203
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
gen 3209
mp 342 2863 3210
intro 3211
= 17 51
imp 3213 83
imp 1904 305
imp 3214 3215
imp 1756 3216
spec 309 5 518
spec 3217 1 3218
mp 283 3219 518
= 51 5
imp 291 1833
spec 174 51 518
spec 3222 5 3223
mp 314 3224 518
subst 453 5 51 518 2377
mp 3221 3225 3226
intro 3227
mp 285 3220 3228
spec 1905 1 1906
mp 171 3230 518
mp 172 3229 3231
intro 3232
intro 3233
intro 3234
gen 3235
gen 3236
mp 319 3212 3237
intro 3238
mp 301 518 518
intro 3240
intro 3241
mp 303 518 3242
intro 3243
dne 3244
spec 300 5 3245
mp 283 3246 518
mp 285 3247 518
mp 98 518 3248
intro 3249
intro 3250
intro 3251
intro 3252
gen 3253
gen 3254
mp 310 3239 3255
intro 3256
= 236 153
imp 3258 83
all 3259
imp 3260 83
s 153
+ 3262 1
= 3263 230
imp 3264 83
all 3265
imp 3266 83
imp 3267 83
imp 3261 3268
imp 3269 83
imp 3270 83
all 3271
imp 3272 83
imp 278 3273
all 3274
= 236 0
imp 3276 83
all 3277
imp 3278 83
= 207 230
imp 3280 83
all 3281
imp 3282 83
imp 3283 83
imp 3279 3284
imp 3285 83
imp 3286 83
all 3287
imp 3288 83
ind 278
spec 3287 0 518
mp 215 3291 518
intro 3292
mp 3289 3290 3293
= 236 320
imp 3295 83
all 3296
imp 3297 83
s 320
+ 3299 1
= 3300 230
imp 3301 83
all 3302
imp 3303 83
imp 3304 83
imp 3298 3305
imp 3306 83
imp 3307 83
all 3308
imp 3309 83
imp 425 3310
spec 274 5 518
spec 3311 1 3312
mp 255 3313 518
mp 272 518 3314
intro 3315
gen 3316
mp 277 518 3317
intro 3318
dne 3319
intro 3320
gen 3321
mp 3275 3294 3322
mp 279 3257 3323
intro 3324
= 2257 153
imp 3326 83
all 3327
imp 3328 83
s 6
* 3330 3330
= 3263 3331
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
imp 3329 3336
imp 3337 83
spec 270 178 518
* 3262 3262
= 7 3340
imp 3341 83
all 3342
imp 3343 83
imp 3344 83
imp 2270 3345
imp 3346 83
= 8 1578
imp 3348 83
all 3349
imp 3350 83
= 230 1
imp 3351 3352
imp 2270 3353
spec 199 2273 518
spec 3354 6 3355
= 262 5
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
= 8 256
imp 3362 83
all 3363
imp 3364 83
imp 3361 3365
spec 225 6 518
spec 3366 2273 3367
mp 3268 3368 518
mp 3329 3356 3369
mp 252 518 518
intro 3371
intro 3372
mp 254 518 3373
intro 3374
dne 3375
mp 252 3370 3376
spec 243 178 518
subst 3347 2273 6 3377 3378
mp 3338 3339 3379
intro 3380
mp 272 518 3381
intro 3382
spec 270 1 518
= 25 153
imp 3385 83
all 3386
imp 3387 83
imp 115 1594
imp 413 3389
= 1931 17
imp 3391 83
all 3392
imp 3393 83
imp 102 1981
imp 3394 3395
all 3396
spec 119 1610 518
spec 3397 5 3398
spec 3390 6 3399
mp 248 3400 2721
spec 96 5 518
mp 3388 3401 3402
mp 3261 518 3403
mp 3267 3404 518
intro 3405
mp 3270 3384 3406
intro 3407
mp 272 518 3408
intro 3409
mp 3268 3383 3410
intro 3411
dne 3412
intro 3413
gen 3414
gen 3415
mp 275 3325 3416
intro 3417
spec 86 1610 518
mp 240 518 3419
spec 234 1 518
mp 234 3420 3421
intro 3422
gen 3423
mp 244 3418 3424
intro 3425
s 1610
+ 1 1
+ 3427 3428
= 3429 2273
spec 232 3428 518
+ 228 1057
= 3432 1
+ 1 1610
+ 1 3434
+ 51 3435
= 1 230
* 207 207
* 542 542
= 3439 1
+ 207 3434
spec 546 1 547
spec 545 3434 3442
* 1 207
+ 736 3444
* 5 542
+ 1092 3446
= 3447 1
+ 207 3444
+ 542 3446
= 3450 543
= 3446 1
+ 52 1610
+ 2553 227
+ 1 227
= 3454 3455
spec 53 1 518
refl 3453
law 3458
subst 3456 52 1 3457 3459
* 5 207
+ 2553 59
= 3461 3462
spec 74 1 518
spec 73 51 3464
spec 3463 1 3465
subst 3452 3453 3434 3460 3466
refl 3449
law 3468
subst 3451 3444 3434 3467 3469
+ 1 3446
= 3447 3471
= 1092 1
= 1101 1
+ 51 55
= 1105 207
refl 3475
law 3477
subst 3476 55 1 2788 3478
+ 1 740
= 1101 3480
refl 737
law 3482
subst 3481 208 51 726 3483
subst 3474 3475 207 3479 3484
spec 738 1 745
subst 3473 737 207 3485 3486
refl 3445
law 3488
subst 3472 736 207 3487 3489
subst 3448 3449 3441 3470 3490
spec 774 1 775
spec 773 207 3492
subst 3440 3445 3441 3491 3493
subst 3440 3441 3436 3443 3494
* 207 178
* 542 6
= 3497 771
refl 3496
law 3499
subst 3498 178 207 2795 3500
* 1 6
= 230 3502
refl 2273
law 3504
subst 3503 178 207 2795 3505
subst 3352 3496 3438 3501 3506
subst 3352 3438 3436 3495 3507
subst 3437 2273 3436 3508 3505
+ 51 1610
+ 3510 3428
+ 51 227
+ 3512 1057
= 3513 1
+ 1610 3428
+ 51 3515
+ 227 1057
+ 51 3517
= 3518 207
= 3517 1
+ 1610 1
+ 1 3521
+ 227 5
+ 5 3523
= 3524 8
= 236 3455
spec 15 1610 518
spec 3526 1 3527
refl 3522
law 3529
subst 3525 3521 3434 3528 3530
+ 227 8
+ 5 236
= 3532 3533
+ 408 8
+ 5 409
= 3535 3536
all 3537
spec 34 1610 518
spec 3538 1 3539
spec 3534 1 3540
subst 3520 3522 3435 3531 3541
refl 3516
law 3543
subst 3519 3515 3435 3542 3544
+ 3512 1
+ 51 236
= 3546 3547
spec 546 1610 547
spec 3548 3428 3549
subst 3514 3516 3436 3545 3550
+ 1 1057
= 3432 3552
= 228 1
+ 1610 51
spec 3526 51 3527
+ 227 51
= 1 3557
= 3557 1
+ 1610 0
s 3560
+ 227 0
s 3562
= 3563 178
add0 1610
law 3565
refl 3561
law 3567
subst 3564 3560 1610 3566 3568
addS 1610 0
law 3570
subst 3559 3561 3427 3569 3571
refl 3555
law 3573
subst 3558 3555 3427 3572 3574
subst 3554 3555 3510 3556 3575
refl 3429
law 3577
subst 3553 3427 3510 3576 3578
subst 3433 3511 3436 3551 3579
subst 3433 3436 2273 3509 3580
mp 3430 3431 3581
intro 3582
gen 3583
mp 235 3426 3584
intro 3585
mp 171 518 1344
intro 3587
dne 3588
intro 3589
gen 3590
gen 3591
mp 226 3586 3592
intro 3593
imp 2664 1513
spec 191 5 518
spec 3595 1 3596
mp 185 3597 518
mp 189 2391 3598
spec 2558 1 2559
subst 298 1 5 518 1911
mp 98 3600 3601
mp 102 518 3602
intro 3603
mp 356 3599 3604
intro 3605
gen 3606
gen 3607
mp 222 3594 3608
intro 3609
+ 201 0
= 3611 0
spec 204 0 518
= 3611 1
+ 0 0
add0 0
law 3616
= 3611 2773
mul0 0
law 3619
refl 3611
law 3621
subst 3618 201 0 3620 3622
subst 3614 3615 0 3617 3623
mp 3612 3613 3624
intro 3625
mp 206 518 3626
= 624 208
spec 210 0 518
= 624 1
= 1 208
refl 208
law 3632
subst 3631 208 51 726 3633
subst 3630 51 208 3634 628
mp 3628 3629 3635
intro 3636
mp 212 3627 3637
intro 3638
mp 215 3610 3639
intro 3640
spec 1776 1 1777
spec 2756 5 3642
imp 1904 1310
imp 115 3644
spec 195 5 518
spec 3645 1 3646
mp 102 3647 518
mp 172 3648 518
mp 171 3643 3649
mp 189 3650 518
mp 2671 2672 3651
intro 3652
dne 3653
intro 3654
intro 3655
gen 3656
gen 3657
mp 200 3641 3658
intro 3659
spec 183 1 518
mp 177 3661 518
spec 323 1 518
+ 320 5
= 3664 1
= 1 127
refl 129
law 3667
subst 3666 129 17 518 3668
subst 1737 17 129 3669 1890
= 3664 122
subst 453 5 178 518 2377
+ 1 106
+ 51 3673
+ 106 178
+ 121 6
= 1 3676
= 3676 1
+ 106 207
+ 121 542
= 3680 1
+ 51 107
+ 121 5
+ 51 3683
= 3684 207
spec 3120 1 3121
refl 3682
law 3687
subst 3685 107 3673 3686 3688
+ 121 207
+ 51 122
= 3690 3691
+ 1545 8
+ 5 2031
= 3693 3694
all 3695
spec 34 106 518
spec 3696 51 3697
spec 3692 1 3698
subst 3681 3682 3674 3689 3699
= 3676 122
refl 3675
law 3702
subst 3701 178 207 2795 3703
subst 3678 3679 3674 3700 3704
subst 3677 3675 3674 3705 3703
+ 3090 1
+ 3092 5
= 3708 1
+ 3092 1
= 3710 3691
spec 546 106 547
spec 3711 1 3712
subst 3709 3682 3674 3689 3713
= 3664 13
refl 418
law 3716
subst 3715 256 3090 3142 3717
subst 3665 3707 3674 3714 3718
subst 3665 3674 3675 3706 3719
subst 3671 178 5 3672 3720
subst 3665 129 17 3670 3721
mp 1659 3663 3722
intro 3723
mp 325 518 3724
intro 3725
gen 3726
mp 181 3662 3727
intro 3728
dne 3729
mp 1662 518 3730
intro 3731
= 106 1
= 106 107
subst 298 1 0 518 1911
= 1 3126
add0 17
law 3737
refl 1145
law 3739
subst 3736 1145 17 3738 3740
subst 3734 0 1 3735 3741
subst 3733 25 5 518 3742
mp 37 518 3743
intro 3744
dne 3745
mp 1662 518 3746
intro 3747
mp 177 3732 3748
intro 3749
dne 3750
mp 1662 518 3751
intro 3752
gen 3753
mp 101 518 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
gen 3760
mp 196 3660 3761
intro 3762
= 8 153
imp 3764 83
all 3765
imp 3766 83
imp 223 3767
all 3768
imp 191 3769
all 3770
imp 91 83
= 8 0
imp 3773 83
all 3774
imp 3775 83
imp 3772 3776
all 3777
ind 191
mp 91 518 1844
intro 3780
dne 3781
intro 3782
gen 3783
mp 3778 3779 3784
= 25 256
imp 3786 83
all 3787
imp 3788 83
= 8 320
imp 3790 83
all 3791
imp 3792 83
spec 160 1 518
spec 159 17 3794
spec 2060 1 518
= 321 6
imp 3797 83
all 3798
imp 3799 83
imp 2054 3800
spec 160 17 518
spec 3801 1 3802
mp 115 3803 518
subst 1621 178 5 3672 3804
mp 1662 518 3805
intro 3806
mp 2664 3796 3807
mp 1513 3795 3808
subst 3793 178 5 3672 3809
mp 3789 518 3810
intro 3811
gen 3812
mp 181 3662 3813
intro 3814
dne 3815
mp 3767 518 3816
intro 3817
spec 91 6 518
subst 3365 0 1 3735 3819
mp 3767 518 3820
intro 3821
mp 177 3818 3822
intro 3823
dne 3824
intro 3825
gen 3826
intro 3827
gen 3828
mp 3771 3785 3829
mp 192 3763 3830
intro 3831
= 178 0
imp 3833 83
= 6 178
imp 3835 83
all 3836
imp 3837 83
imp 3834 3838
imp 183 3839
all 3840
= 0 0
imp 3842 83
= 0 178
imp 3844 83
all 3845
imp 3846 83
imp 3843 3847
ind 183
mp 3842 518 1896
intro 3850
dne 3851
intro 3852
mp 3848 3849 3853
= 178 178
spec 3836 1 518
refl 178
law 3857
mp 3855 3856 3858
intro 3859
intro 3860
intro 3861
gen 3862
mp 3841 3854 3863
mp 184 3832 3864
intro 3865
mp 171 3643 518
spec 104 1 518
spec 103 5 3868
subst 453 5 1 518 2377
mp 298 3869 3870
mp 189 3867 3871
mp 2671 2672 3872
intro 3873
intro 3874
gen 3875
gen 3876
mp 175 3866 3877
intro 3878
nz 1
law 3880
+ 5 178
= 3882 1143
+ 1 6
= 3884 2773
= 6 0
imp 3885 3886
+ 1 153
= 3888 13
= 153 5
imp 3889 3890
all 3891
spec 46 178 518
spec 3892 0 3893
spec 3887 5 3894
+ 17 6
= 3896 1
+ 153 5
= 3898 1
= 1 1145
refl 1143
law 3901
subst 3900 1143 5 1149 3902
subst 3899 5 1143 3903 518
+ 51 13
= 1 3898
+ 1063 5
= 3907 1
+ 51 18
= 3909 207
spec 1137 1 1138
refl 544
law 3912
subst 3910 8 13 3911 3913
spec 1088 1 1089
subst 3908 544 3905 3914 3915
= 3898 13
refl 7
law 3918
subst 3917 6 542 1159 3919
subst 3899 543 3905 3916 3920
subst 3906 7 3905 3921 3919
+ 5 207
+ 17 542
= 3924 1
spec 1076 1 1082
subst 3925 544 3905 3914 3926
= 3896 25
refl 3882
law 3929
subst 3928 178 207 2795 3930
subst 3897 3923 3905 3927 3931
subst 3897 3905 7 3922 3932
subst 3897 7 1143 3904 3933
mp 3883 3895 3934
mp 3833 3881 3935
mp 83 518 3936
intro 3937
gen 3938
mp 164 518 3939
intro 3940
dne 3941
intro 3942
gen 3943
mp 167 3879 3944
intro 3945
spec 1769 1 518
+ 256 5
= 3948 178
= 1 129
refl 25
law 3951
subst 3950 25 5 518 3952
subst 453 5 25 3953 2377
= 3948 1
+ 51 42
s 25
s 129
= 1 3958
= 3958 1
+ 42 51
+ 5 106
+ 3962 51
= 3963 1
+ 1 1063
= 3923 544
spec 34 1 518
spec 33 51 3967
spec 3966 17 3968
+ 1 1140
+ 5 3118
= 3971 8
= 107 3673
spec 15 17 518
spec 3973 51 3974
refl 3970
law 3976
subst 3972 1140 1063 3975 3977
+ 3962 1
= 3979 1078
spec 23 1 518
spec 22 17 3981
spec 3980 51 3982
subst 3964 3970 3965 3978 3983
subst 3964 3965 3956 3969 3984
s 42
= 1 3963
+ 42 0
s 3988
+ 3962 0
s 3990
= 3991 178
add0 42
law 3993
refl 3989
law 3995
subst 3992 3988 42 3994 3996
addS 42 0
law 3998
subst 3964 3989 3986 3997 3999
refl 3961
law 4001
subst 3987 3961 3986 4000 4002
= 3958 178
spec 3973 1 3974
refl 3957
law 4006
subst 4004 25 42 4005 4007
subst 3960 3986 3961 4003 4008
subst 3960 3961 3956 3985 4009
subst 3959 3957 3956 4010 4007
+ 3090 5
= 4012 1
+ 51 129
= 4014 207
refl 1075
law 4016
subst 4015 25 42 4005 4017
= 3707 3682
spec 546 17 547
spec 4019 1 4020
subst 4013 1075 3956 4018 4021
= 3948 13
= 256 1
= 1 3118
= 3118 1
= 3127 178
refl 1146
law 4028
subst 4027 1145 17 3738 4029
addS 17 0
law 4031
subst 4026 1146 153 4030 4032
refl 1140
law 4034
subst 4025 1140 153 4033 4035
subst 4024 1140 1063 3975 4036
refl 154
law 4038
subst 4023 153 1063 4037 4039
subst 3955 1087 3956 4022 4040
subst 3955 3956 3957 4011 4041
subst 3949 25 5 3954 4042
mp 155 3947 4043
intro 4044
mp 1771 518 4045
intro 4046
gen 4047
mp 101 518 4048
intro 4049
dne 4050
intro 4051
gen 4052
gen 4053
mp 161 3946 4054
intro 4055
= 3030 140
imp 4057 83
all 4058
imp 4059 83
= 3042 2868
imp 4061 83
all 4062
imp 4063 83
+ 2936 2948
+ 2868 4065
= 4066 140
spec 4062 4065 518
+ 2941 64
+ 2887 4069
* 1 106
= 4070 4071
+ 1545 5
= 1 1545
+ 1564 17
= 1 4075
refl 4073
law 4077
subst 4076 4073 121 518 4078
refl 121
law 4080
subst 4074 121 4073 4079 4081
* 4075 5
+ 2941 4083
+ 2887 4084
* 4075 1
= 4085 4086
= 1 3683
refl 107
law 4089
subst 4088 107 17 518 4090
subst 1737 17 107 4091 1890
= 4085 1
* 1 1545
* 106 1545
+ 2936 4095
+ 4094 4096
+ 64 4097
* 4073 107
* 4075 3683
= 1 4100
= 4100 1
+ 5 1545
* 4103 3673
+ 17 1564
+ 5 121
* 4105 4106
= 4107 1
+ 64 2936
+ 4094 4095
+ 4109 4110
+ 1852 2941
* 5 1564
* 121 1564
+ 4113 4114
+ 4112 4115
= 4116 1
+ 2936 4110
+ 64 4118
+ 2941 4115
+ 1852 4120
+ 1852 1
= 4121 4122
+ 4113 1
+ 2941 4124
+ 4113 2942
= 4125 4126
+ 4095 8
+ 4095 1
+ 5 4129
= 4128 4130
all 4131
spec 34 2936 518
spec 4132 4094 4133
spec 4127 4095 4134
refl 4119
law 4136
subst 4123 4118 4097 4135 4137
+ 4112 1
+ 1852 2942
= 4139 4140
* 17 106
+ 4142 5
+ 4143 1
+ 4142 8
= 4144 4145
all 4146
spec 23 64 518
spec 4147 2936 4148
spec 4141 4110 4149
subst 4117 4119 4098 4138 4150
* 5 3673
* 1545 3673
+ 4152 4153
* 17 4106
* 1564 4106
+ 4155 4156
= 4157 1
+ 4109 4153
+ 4112 4156
= 4160 4139
= 4156 1
* 1545 1
+ 4163 2868
* 1564 5
+ 4165 2887
= 4166 1
+ 4094 2868
+ 4113 2887
= 4169 4124
* 1564 1
* 1 1564
= 4171 4172
spec 66 1545 518
spec 4173 106 4174
refl 4168
law 4176
subst 4170 2868 4095 4175 4177
+ 1 2887
= 4166 4179
spec 4173 1 4174
refl 4164
law 4182
subst 4180 4163 4094 4181 4183
subst 4167 4168 4110 4178 4184
* 1564 8
+ 4165 4171
= 4186 4187
* 3057 8
* 3057 5
* 3057 1
+ 4190 4191
= 4189 4192
all 4193
spec 74 1545 518
spec 4194 1 4195
spec 4188 106 4196
subst 4162 4164 4110 4185 4197
refl 4159
law 4199
subst 4161 4153 4110 4198 4200
+ 1 4156
= 4157 4202
= 4155 1
+ 59 2936
+ 69 2941
= 4206 2943
refl 4205
law 4208
subst 4207 59 64 1857 4209
* 106 8
+ 142 1752
= 4211 4212
all 4213
spec 74 5 518
spec 4214 1 4215
spec 72 106 4216
subst 4204 4205 4109 4210 4217
refl 4154
law 4219
subst 4203 4152 4109 4218 4220
subst 4158 4159 4111 4201 4221
* 4105 1
+ 70 4171
= 4223 4224
* 129 1
+ 1752 59
= 4226 4227
all 4228
spec 80 5 518
spec 4229 1545 4230
spec 4225 3673 4231
subst 4108 4154 4111 4222 4232
subst 4108 4111 4098 4151 4233
* 4103 107
* 4105 3683
= 4236 4223
refl 4235
law 4238
subst 4237 107 3673 3686 4239
* 1 3683
= 4100 4241
+ 1 1564
= 2149 4243
spec 15 1545 518
spec 4244 5 4245
refl 4099
law 4247
subst 4242 4073 4103 4246 4248
subst 4102 4235 4104 4240 4249
subst 4102 4104 4098 4234 4250
subst 4101 4099 4098 4251 4248
+ 4094 2936
+ 64 4253
+ 4095 4254
+ 4113 2941
+ 1852 4256
+ 4114 4257
= 4258 1
+ 4095 4253
+ 64 4260
+ 4114 4256
+ 1852 4262
= 4263 4122
= 4262 1
+ 4095 2936
+ 4094 4266
+ 4114 2941
+ 4113 4268
= 4269 4124
+ 4114 1
+ 1 4114
= 4271 4272
spec 15 4095 518
spec 4273 2936 4274
refl 4267
law 4276
subst 4270 4266 4096 4275 4277
+ 4114 4124
+ 4113 4271
= 4279 4280
* 1545 3057
+ 4282 8
+ 4282 1
+ 5 4284
= 4283 4285
all 4286
spec 34 4095 518
spec 4287 4094 4288
spec 4281 2936 4289
subst 4265 4267 4097 4278 4290
refl 4261
law 4292
subst 4264 4260 4097 4291 4293
+ 4114 4122
+ 1852 4271
= 4295 4296
spec 4287 64 4288
spec 4297 4253 4298
subst 4259 4261 4098 4294 4299
* 4073 1
+ 2936 4301
+ 4095 4302
+ 4114 4084
= 4304 4271
= 4084 1
+ 64 4094
+ 2936 4307
+ 1852 4113
+ 2941 4309
= 4310 1
+ 2936 4094
+ 64 4312
+ 2941 4113
+ 1852 4314
= 4315 4122
spec 2944 4094 2945
refl 4313
law 4318
subst 4316 4312 4253 4317 4319
+ 2941 4122
= 4321 4140
spec 4132 64 4133
spec 4322 4094 4323
subst 4311 4313 4254 4320 4324
= 4084 2942
= 4083 1
* 4103 1
* 4105 5
= 4329 1
+ 59 4163
+ 69 4165
= 4332 1
+ 64 4163
+ 1852 4165
= 4335 4122
refl 4334
law 4337
subst 4336 4163 4094 4181 4338
+ 1 4165
= 4332 4340
refl 4331
law 4342
subst 4341 59 64 1857 4343
subst 4333 4334 4307 4339 4344
spec 4225 1 4231
subst 4330 4331 4307 4345 4346
= 4083 64
refl 4301
law 4349
subst 4348 4073 4103 4246 4350
subst 4327 4328 4307 4347 4351
refl 4302
law 4353
subst 4326 4301 4307 4352 4354
subst 4306 4308 4254 4325 4355
refl 4303
law 4357
subst 4305 4302 4254 4356 4358
+ 1 4084
= 4085 4360
+ 2868 4302
refl 4362
law 4363
subst 4361 2868 4095 4175 4364
subst 4093 4303 4255 4359 4365
subst 4093 4255 4098 4300 4366
subst 4093 4098 4099 4252 4367
subst 4087 107 17 4092 4368
subst 4072 4073 121 4082 4369
mp 4067 4068 4370
intro 4371
mp 4064 518 4372
intro 4373
gen 4374
mp 110 518 4375
intro 4376
dne 4377
mp 4060 518 4378
intro 4379
gen 4380
mp 125 518 4381
intro 4382
dne 4383
intro 4384
intro 4385
gen 4386
gen 4387
gen 4388
gen 4389
mp 152 4056 4390
intro 4391
+ 1545 106
+ 4393 1
= 4394 127
imp 4395 83
all 4396
imp 4397 83
+ 1564 121
+ 4399 1
= 4400 4393
imp 4401 83
all 4402
imp 4403 83
+ 4393 8
= 4405 127
spec 4402 8 518
+ 4399 18
= 4408 3673
+ 4075 1
= 4408 4410
= 4408 1
+ 106 1545
+ 5 4413
+ 1 4414
+ 4073 107
+ 4075 3683
= 1 4417
= 4417 1
+ 4103 3673
+ 4105 4106
= 4421 1
+ 1 4413
+ 5 4423
spec 1080 1 1081
spec 32 4413 4425
+ 1545 3673
+ 5 4427
+ 1564 4106
+ 17 4429
= 4430 25
= 4429 1
+ 1 4393
+ 5 4399
= 4434 8
spec 4244 106 4245
refl 4433
law 4437
subst 4435 4393 4413 4436 4438
+ 1564 8
+ 5 2149
= 4440 4441
+ 3057 8
+ 3057 1
+ 5 4444
= 4443 4445
all 4446
spec 34 1545 518
spec 4447 1 4448
spec 4442 106 4449
subst 4432 4433 4423 4439 4450
refl 4428
law 4452
subst 4431 4427 4423 4451 4453
+ 4105 1
+ 17 2149
= 4455 4456
spec 1193 1545 1194
spec 4457 3673 4458
subst 4422 4428 4424 4454 4459
subst 4422 4424 4415 4426 4460
+ 4103 107
+ 4105 3683
= 4463 4455
refl 4462
law 4465
subst 4464 107 3673 3686 4466
+ 1 3683
= 4417 4468
refl 4416
law 4470
subst 4469 4073 4103 4246 4471
subst 4419 4462 4420 4467 4472
subst 4419 4420 4415 4461 4473
subst 4418 4416 4415 4474 4471
+ 4413 13
+ 121 1564
+ 5 17
+ 4477 4478
= 4479 1
+ 1 4103
+ 106 4481
+ 5 4105
+ 121 4483
= 4484 1
+ 106 4103
+ 1 4486
+ 121 4105
+ 5 4488
= 4489 8
+ 121 25
+ 17 122
= 4491 4492
spec 3696 5 3697
spec 4493 1545 4494
refl 4487
law 4496
subst 4490 4486 4414 4495 4497
+ 121 8
+ 5 122
= 4499 4500
spec 3696 1 3697
spec 4501 4103 4502
subst 4485 4487 4415 4498 4503
+ 1545 13
+ 106 4505
+ 1564 4478
+ 121 4507
= 4508 122
= 4507 1
+ 1 4073
+ 5 4075
= 4512 8
refl 4511
law 4514
subst 4513 4073 4103 4246 4515
spec 4442 5 4449
subst 4510 4511 4481 4516 4517
refl 4506
law 4519
subst 4509 4505 4481 4518 4520
+ 4477 1
+ 121 2149
= 4522 4523
+ 4073 1
= 4525 3693
all 4526
spec 23 106 518
spec 4527 1545 4528
spec 4524 13 4529
subst 4480 4506 4482 4521 4530
subst 4480 4482 4415 4504 4531
+ 4413 8
+ 4477 18
= 4534 4522
refl 4533
law 4536
subst 4535 8 13 3911 4537
+ 1 18
= 4408 4539
refl 4405
law 4541
subst 4540 4393 4413 4436 4542
subst 4412 4533 4476 4538 4543
subst 4412 4476 4415 4532 4544
subst 4412 4415 4416 4475 4545
subst 4411 107 17 4092 4546
subst 4409 4073 121 4082 4547
mp 4406 4407 4548
intro 4549
mp 4404 518 4550
intro 4551
gen 4552
mp 110 518 4553
intro 4554
dne 4555
mp 4398 518 4556
intro 4557
gen 4558
mp 125 518 4559
intro 4560
dne 4561
intro 4562
intro 4563
gen 4564
gen 4565
gen 4566
gen 4567
mp 139 4392 4568
intro 4569
= 4499 17
spec 2033 8 518
+ 1545 18
= 4573 1
= 4573 13
= 1 121
+ 1545 17
= 1 4577
refl 3683
law 4579
subst 4578 3683 106 518 4580
refl 106
law 4582
subst 4576 106 3683 4581 4583
+ 1 4106
+ 3683 1
+ 4577 5
= 1 4587
= 4587 1
+ 4106 1
+ 17 1545
+ 4591 5
= 4592 1
+ 5 3119
spec 32 121 4425
+ 17 4073
= 4596 25
+ 1 1545
= 2031 4598
spec 15 121 518
spec 4599 1 4600
refl 4500
law 4602
subst 4597 122 3119 4601 4603
+ 4591 1
+ 17 2031
= 4605 4606
spec 1193 121 1194
spec 4607 1 4608
subst 4593 4500 4594 4604 4609
subst 4593 4594 4585 4595 4610
= 4587 13
spec 4599 5 4600
refl 4586
law 4614
subst 4612 3683 4106 4613 4615
subst 4589 4590 4585 4611 4616
subst 4588 4586 4585 4617 4615
+ 121 13
+ 1545 4478
= 4620 1
+ 5 4577
= 4622 8
refl 4468
law 4624
subst 4623 3683 4106 4613 4625
all 4442
spec 34 121 518
spec 4627 1 4628
spec 3695 5 4629
subst 4621 4468 4585 4626 4630
= 4573 2031
refl 4499
law 4633
subst 4632 8 13 3911 4634
subst 4574 4619 4585 4631 4635
subst 4574 4585 4586 4618 4636
subst 4575 3683 106 4584 4637
subst 4574 107 17 4092 4638
mp 4571 4572 4639
intro 4640
mp 2035 518 4641
intro 4642
gen 4643
mp 110 518 4644
intro 4645
dne 4646
mp 2549 518 4647
intro 4648
gen 4649
mp 110 518 4650
intro 4651
dne 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
mp 120 4570 4658
intro 4659
= 1143 1
spec 100 0 518
= 1145 1
subst 4663 5 1 518 1149
mp 4661 4662 4664
intro 4665
intro 4666
gen 4667
gen 4668
mp 105 4660 4669
intro 4670
= 904 178
spec 94 51 518
= 1 6
subst 4674 178 207 2795 3858
subst 2772 207 178 4675 2770
mp 4672 4673 4676
intro 4677
gen 4678
mp 97 4671 4679
intro 4680
spec 89 1 518
spec 3 1 518
mp 3 4682 4683
intro 4684
gen 4685
mp 92 4681 4686
intro 4687
= 2773 1
spec 84 0 518
mp 4689 4690 2777
intro 4691
gen 4692
mp 87 4688 4693
intro 4694
+ 106 17
* 4696 5
= 4697 1
* 1 18
* 5 4696
= 4700 1
+ 1249 64
+ 2936 1852
= 4703 1
+ 70 64
+ 142 1852
= 4706 2446
spec 66 1 518
spec 65 5 4708
refl 4705
law 4710
subst 4707 64 59 4709 4711
+ 1 1852
= 4703 4713
spec 65 17 4708
refl 4702
law 4716
subst 4714 1249 70 4715 4717
subst 4704 4705 77 4712 4718
* 5 107
+ 2936 59
= 4720 4721
spec 73 17 3464
spec 4722 5 4723
subst 4701 4702 77 4719 4724
* 4696 1
* 1 4696
= 4726 4727
spec 66 18 518
spec 4728 1 4729
subst 4698 4699 77 4725 4730
gen 4731
gen 4732
gen 4733
mp 81 4695 4734
intro 4735
* 17 3882
* 17 178
+ 69 4738
= 4737 4739
imp 72 4740
all 4741
* 5 2773
* 5 0
+ 59 4744
= 4743 4745
ind 72
* 17 1143
= 4748 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4752 4753
= 1 2498
mul0 5
law 4756
refl 4744
law 4758
subst 4755 4744 0 4757 4759
refl 4751
law 4761
subst 4754 0 4744 4760 4762
= 1 4752
add0 59
law 4765
subst 4764 4751 59 4766 4762
subst 4750 4751 4745 4763 4767
= 4748 70
refl 4743
law 4770
subst 4769 2773 1 2777 4771
subst 4749 59 4745 4768 4772
mp 4746 4747 4773
* 106 3896
= 4775 1
* 17 9
s 18
* 106 4778
= 4779 1
+ 68 17
* 106 18
+ 4782 106
= 4783 1
+ 71 17
+ 1958 142
+ 4786 106
= 4787 1
+ 70 17
+ 69 4789
+ 142 106
+ 1958 4791
= 4792 1959
* 106 6
= 1 4794
mulS 17 1
law 4796
refl 4738
law 4798
subst 4795 4738 4789 4797 4799
refl 4790
law 4801
subst 4793 4789 4738 4800 4802
+ 4786 1
+ 1958 2446
= 4804 4805
+ 1968 5
+ 4807 1
+ 1968 8
= 4808 4809
all 4810
spec 23 69 518
spec 4811 70 4812
spec 4806 17 4813
subst 4788 4790 4739 4803 4814
= 4783 3673
refl 4781
law 4817
subst 4816 68 71 518 4818
subst 4784 4785 4739 4815 4819
mulS 17 8
law 4821
subst 4780 4781 4739 4820 4822
= 4775 1752
addS 5 1
law 4825
refl 4737
law 4827
subst 4824 3882 9 4826 4828
subst 4776 4777 4739 4823 4829
intro 4830
gen 4831
mp 4742 4774 4832
gen 4833
gen 4834
mp 75 4736 4835
intro 4836
* 5 178
* 178 5
= 4838 4839
imp 65 4840
all 4841
* 1 0
= 4843 48
ind 65
= 4744 1
subst 2604 48 0 2602 2606
mul0 1
law 4848
subst 4846 0 48 4847 4849
mp 4844 4845 4850
* 17 6
= 4852 1
+ 59 5
+ 69 17
= 4855 1
+ 64 5
* 6 17
= 1 4858
spec 62 1 518
spec 61 5 4860
refl 4839
law 4862
subst 4859 4839 4857 4861 4863
= 4855 42
refl 4854
law 4866
subst 4865 59 64 518 4867
subst 4856 4857 4839 4864 4868
mulS 5 1
law 4870
subst 4853 4854 4839 4869 4871
intro 4872
gen 4873
mp 4842 4851 4874
gen 4875
mp 67 4837 4876
intro 4877
* 6 178
+ 4838 178
= 4879 4880
imp 61 4881
all 4882
* 178 0
+ 4843 0
= 4884 4885
ind 61
* 6 0
= 4888 1
+ 4744 0
= 1 4890
add0 4843
law 4892
refl 4885
law 4894
subst 4891 4885 4843 4893 4895
= 1 4744
refl 4843
law 4898
subst 4897 4843 0 4849 4899
subst 1838 4843 4885 4896 4900
mul0 178
law 4902
subst 4889 0 4885 4901 4903
mp 4886 4887 4904
* 153 6
= 4906 1
+ 58 6
* 153 5
+ 4909 153
= 4910 1
+ 60 6
+ 69 5
+ 4913 153
= 4914 1
+ 60 5
s 4916
+ 4913 17
s 4918
= 4919 1
+ 4854 1
s 4921
+ 4855 5
s 4923
= 4924 1
+ 4854 178
+ 4855 6
= 4927 3884
= 1 4852
refl 4838
law 4930
subst 4929 4838 4854 4871 4931
refl 4926
law 4933
subst 4928 4854 4838 4932 4934
= 1 4927
addS 4854 1
law 4937
subst 4936 4926 4922 4938 4934
subst 4925 4926 4880 4935 4939
= 4919 178
+ 4913 1
+ 4753 5
= 4942 4943
+ 1958 5
+ 4945 1
+ 1959 5
= 4946 4947
all 4948
spec 29 59 518
spec 4949 1 4950
spec 4944 5 4951
refl 4917
law 4953
subst 4941 4916 4921 4952 4954
subst 4920 4922 4880 4940 4955
addS 60 5
law 4957
subst 4915 4917 4880 4956 4958
= 4910 3888
refl 4908
law 4961
subst 4960 58 60 518 4962
subst 4911 4912 4880 4959 4963
mulS 6 1
law 4965
subst 4907 4908 4880 4964 4966
intro 4967
gen 4968
mp 4883 4905 4969
gen 4970
mp 63 4878 4971
intro 4972
* 51 178
= 4974 178
imp 56 4975
all 4976
* 51 0
= 4978 0
ind 56
mul0 51
law 4981
mp 4979 4980 4982
* 51 6
= 4984 1
+ 55 51
+ 740 51
= 4987 1
+ 55 0
s 4989
+ 740 0
s 4991
= 4992 1
subst 2787 55 1 518 2790
= 4992 178
add0 55
law 4996
refl 4990
law 4998
subst 4995 4989 55 4997 4999
subst 4993 2758 178 4994 5000
addS 55 0
law 5002
subst 4988 4990 178 5001 5003
mulS 51 1
law 5005
subst 4985 4986 178 5004 5006
intro 5007
gen 5008
mp 4977 4983 5009
mp 57 4973 5010
intro 5011
= 2553 1
+ 4843 1
+ 4744 5
= 5015 1
= 5015 13
refl 5014
law 5018
subst 5017 4843 0 4849 5019
subst 5016 2 1 4683 5020
mulS 1 0
law 5022
subst 5013 5014 1 5021 5023
gen 5024
mp 54 5012 5025
intro 5026
* 0 178
= 5028 0
imp 49 5029
all 5030
= 201 0
ind 49
mp 5032 5033 3620
* 0 6
= 5035 1
+ 48 0
+ 2603 0
= 5038 1
add0 48
law 5040
subst 5039 48 0 518 5041
mulS 0 1
law 5043
subst 5036 5037 0 5042 5044
intro 5045
gen 5046
mp 5031 5034 5047
mp 50 5027 5048
intro 5049
= 107 25
= 106 17
imp 5051 5052
= 122 8
= 121 5
imp 5054 5055
all 5056
spec 40 17 518
spec 5057 5 5058
spec 5053 1 5059
= 129 1
= 3962 1
spec 14 5 2769
subst 5062 13 8 5063 518
subst 5061 42 8 5064 4005
mp 36 5060 5065
intro 5066
gen 5067
gen 5068
gen 5069
mp 47 5050 5070
intro 5071
+ 17 178
= 5073 3882
imp 5074 37
imp 38 5075
all 5076
= 1143 2773
imp 5078 98
ind 38
subst 4663 2773 1 2777 518
subst 1903 1143 1 5081 3903
intro 5082
mp 5079 5080 5083
= 3957 9
inj 25 8
law 5086
+ 106 6
= 5088 1
subst 5089 3882 9 4826 518
= 1 5088
addS 17 1
law 5092
refl 5073
law 5094
subst 5091 5073 3957 5093 5095
subst 3960 5073 9 5090 5096
mp 5085 5087 5097
mp 36 518 5098
intro 5099
intro 5100
gen 5101
mp 5077 5084 5102
gen 5103
gen 5104
mp 41 5072 5105
intro 5106
+ 106 18
= 5108 1
+ 4696 5
= 5110 1
+ 4478 1
+ 17 106
+ 5113 1
+ 17 107
= 5114 5115
spec 1193 17 1194
spec 5116 1 5117
= 5110 13
spec 3973 5 3974
refl 19
law 5121
subst 5119 18 4478 5120 5122
subst 5111 5112 31 5118 5123
= 1 5110
+ 4696 1
+ 106 25
= 5126 5127
= 4586 4499
all 5129
spec 23 17 518
spec 5130 5 5131
spec 5128 1 5132
subst 5125 19 20 5133 5122
subst 5109 19 31 5124 5134
gen 5135
gen 5136
gen 5137
mp 35 5107 5138
intro 5139
+ 17 13
+ 129 17
= 1 5142
spec 5130 1 5131
spec 1192 5 5144
refl 26
law 5146
subst 5143 26 5141 5145 5147
= 5108 107
refl 20
law 5150
subst 5149 8 13 3911 5151
subst 5109 5141 26 5148 5152
subst 5111 20 26 5153 5133
gen 5154
gen 5155
gen 5156
mp 30 5140 5157
intro 5158
+ 18 178
+ 17 3882
= 5160 5161
imp 21 5162
all 5163
+ 8 0
+ 5 2773
= 5165 5166
ind 21
+ 18 0
= 5169 1
= 18 25
= 1 1143
refl 2773
law 5173
subst 5172 2773 1 2777 5174
refl 8
law 5176
subst 5171 1 2773 5175 5177
add0 8
law 5179
subst 5170 8 5166 5178 5180
mp 5167 5168 5181
+ 4696 6
= 5183 1
s 19
s 5110
= 5186 1
s 20
s 5108
= 5189 1
+ 17 9
+ 106 4778
= 5192 107
= 1 3896
subst 5194 3882 9 4826 3930
refl 5191
law 5196
subst 5193 9 3882 5195 5197
= 1 5192
addS 17 8
law 5200
subst 5199 5191 5188 5201 5197
subst 5190 5191 5161 5198 5202
= 5186 178
refl 5185
law 5205
subst 5204 19 20 518 5206
subst 5187 5188 5161 5203 5207
addS 18 1
law 5209
subst 5184 5185 5161 5208 5210
intro 5211
gen 5212
mp 5164 5182 5213
gen 5214
gen 5215
mp 24 5159 5216
intro 5217
+ 178 5
= 3882 5219
imp 14 5220
all 5221
= 2773 2
ind 14
+ 0 5
= 1 5225
refl 2
law 5227
subst 5226 2 1 4683 5228
subst 4661 1 2 5229 2777
mp 5223 5224 5230
= 4778 1
s 13
+ 6 17
= 1 5234
spec 11 1 518
spec 10 5 5236
refl 5219
law 5238
subst 5235 5219 5233 5237 5239
= 4778 178
refl 9
law 5242
subst 5241 8 13 518 5243
subst 5232 5233 5219 5240 5244
subst 3897 9 5219 5245 4826
intro 5246
gen 5247
mp 5222 5231 5248
gen 5249
mp 16 5218 5250
intro 5251
+ 6 178
s 3882
= 5253 5254
imp 10 5255
all 5256
+ 178 0
= 5258 2774
ind 10
+ 6 0
= 5261 1
subst 3835 1 2773 5175 3858
add0 178
law 5264
subst 5262 178 2774 5263 5265
mp 5259 5260 5266
+ 153 6
= 5268 1
s 7
s 3898
= 5271 1
s 9
s 4778
= 5274 178
refl 5273
law 5276
subst 5275 9 3882 5195 5277
= 5271 178
refl 5270
law 5280
subst 5279 7 9 518 5281
subst 5272 5273 5254 5278 5282
addS 6 1
law 5284
subst 5269 5270 5254 5283 5285
intro 5286
gen 5287
mp 5257 5267 5288
gen 5289
mp 12 5252 5290
intro 5291
+ 0 178
= 5293 178
imp 3 5294
all 5295
= 3615 0
ind 3
mp 5297 5298 3617
+ 0 6
= 5300 1
s 2
s 5225
= 5303 178
refl 5302
law 5305
subst 5304 2 1 518 5306
addS 0 1
law 5308
subst 5301 5302 178 5307 5309
intro 5310
gen 5311
mp 5296 5299 5312
mp 4 5292 5313"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) :=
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
