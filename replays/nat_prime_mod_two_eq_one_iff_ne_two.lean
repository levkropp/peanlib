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
= 2 0
imp 26 19
+ 1 3
= 28 2
imp 29 7
all 30
imp 31 7
s 5
+ 33 3
= 34 2
imp 35 7
all 36
imp 37 7
* 2 3
+ 39 5
= 40 12
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
imp 32 47
imp 48 7
imp 27 49
imp 50 7
imp 51 17
all 52
= 3 2
imp 54 7
imp 53 55
imp 55 53
imp 57 7
imp 56 58
imp 59 7
imp 25 60
all 61"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 59 0
imp 88 83
all 89
imp 90 83
all 91
= 8 5
imp 93 83
all 94
imp 95 83
all 96
= 2 5
imp 98 83
all 99
imp 100 83
all 101
= 8 6
imp 103 83
all 104
imp 105 83
all 106
= 5 1
= 25 5
imp 109 83
all 110
imp 111 83
imp 108 112
all 113
all 114
v n3
+ 116 1
= 117 17
imp 118 83
all 119
imp 120 83
= 117 5
imp 122 83
all 123
imp 124 83
imp 112 125
imp 121 126
all 127
all 128
all 129
v n4
+ 131 1
= 132 116
imp 133 83
all 134
imp 135 83
+ 131 17
+ 137 1
+ 116 5
= 138 139
imp 140 83
all 141
imp 142 83
imp 112 143
imp 136 144
all 145
all 146
all 147
all 148
* 131 17
+ 150 1
* 116 5
= 151 152
imp 153 83
all 154
imp 155 83
imp 112 156
imp 136 157
all 158
all 159
all 160
all 161
+ 139 1
= 163 18
imp 164 83
all 165
imp 166 83
imp 167 121
all 168
all 169
all 170
s 17
+ 172 1
= 173 6
imp 174 83
all 175
imp 176 83
imp 112 177
all 178
all 179
= 7 5
imp 181 83
all 182
imp 183 83
imp 184 83
all 185
= 173 5
imp 187 83
all 188
imp 189 83
imp 108 83
imp 190 191
all 192
all 193
= 1 0
imp 195 83
s 1
= 5 197
imp 198 83
all 199
imp 200 83
imp 196 201
all 202
imp 112 83
= 8 17
imp 205 83
all 206
imp 207 83
imp 204 208
all 209
all 210
imp 191 190
imp 112 212
all 213
all 214
imp 208 108
imp 112 216
all 217
all 218
+ 51 1
= 220 5
imp 221 83
all 222
imp 223 83
imp 224 201
all 225
= 220 6
imp 227 83
all 228
imp 229 83
all 230
s 116
= 7 232
imp 233 83
all 234
imp 235 83
* 232 1
+ 237 5
= 238 17
imp 239 83
all 240
imp 241 83
imp 242 83
imp 236 243
imp 244 83
imp 245 83
all 246
imp 247 83
all 248
all 249
= 7 116
imp 251 83
all 252
imp 253 83
+ 69 1
= 255 116
imp 256 83
imp 254 257
imp 258 83
imp 259 83
all 260
imp 261 83
imp 262 83
all 263
imp 264 83
imp 224 265
all 266
all 267
= 17 0
= 5 0
imp 269 270
= 220 116
imp 272 83
all 273
imp 274 83
= 7 131
imp 276 83
all 277
imp 278 83
* 116 17
+ 280 1
= 281 131
imp 282 83
imp 279 283
imp 284 83
imp 285 83
all 286
imp 287 83
imp 275 288
imp 289 83
imp 271 290
imp 291 83
imp 259 292
all 293
all 294
all 295
all 296
imp 270 195
= 220 17
imp 299 83
all 300
imp 301 83
imp 302 262
imp 303 83
imp 298 304
imp 305 83
imp 306 83
all 307
imp 308 83
all 309
all 310
= 1 116
imp 269 312
* 116 1
+ 314 5
= 315 131
imp 316 83
all 317
imp 318 83
imp 319 83
imp 254 320
imp 321 83
imp 275 322
imp 323 83
imp 313 324
imp 325 83
imp 259 326
all 327
all 328
all 329
all 330
= 1 17
imp 270 332
= 7 17
imp 334 83
all 335
imp 336 83
+ 70 5
= 338 116
imp 339 83
all 340
imp 341 83
imp 342 83
imp 337 343
imp 344 83
imp 302 345
imp 346 83
imp 333 347
imp 348 83
imp 349 83
all 350
imp 351 83
all 352
all 353
imp 177 112
all 355
all 356
s 51
= 358 0
= 1 5
imp 359 360
= 220 358
imp 362 83
all 363
imp 364 83
= 7 358
imp 366 83
all 367
imp 368 83
* 358 1
+ 370 5
= 371 17
imp 372 83
all 373
imp 374 83
imp 375 83
imp 369 376
imp 377 83
imp 365 378
imp 379 83
imp 361 380
imp 381 83
= 1 51
imp 196 383
imp 382 384
all 385
all 386
+ 1 1
= 5 388
imp 389 83
all 390
imp 391 83
= 370 5
imp 393 83
all 394
imp 395 83
imp 392 396
imp 396 392
imp 398 83
imp 397 399
imp 400 83
all 401
= 8 0
imp 403 83
all 404
imp 405 83
imp 406 195
all 407
= 314 17
imp 409 83
all 410
imp 411 83
= 314 18
imp 413 83
all 414
imp 415 83
= 314 5
imp 417 83
all 418
imp 419 83
imp 416 420
imp 412 421
all 422
all 423
all 424
imp 416 412
imp 420 426
all 427
all 428
all 429
+ 17 152
+ 0 314
= 431 432
imp 433 83
all 434
imp 435 83
imp 436 83
all 437
imp 438 83
= 70 5
imp 440 83
all 441
imp 442 83
imp 439 443
all 444
all 445
* 131 5
+ 116 447
* 131 1
+ 17 449
= 448 450
imp 451 83
all 452
imp 453 83
imp 454 83
all 455
imp 456 83
+ 17 447
+ 116 449
= 458 459
imp 460 83
all 461
imp 462 83
imp 463 83
all 464
imp 465 83
imp 457 466
all 467
all 468
all 469
imp 204 337
all 471
all 472
s 131
+ 474 1
v n5
s 476
= 475 477
imp 478 83
all 479
imp 480 83
* 474 5
+ 482 116
= 483 476
* 474 1
+ 485 17
= 486 476
imp 487 208
imp 484 488
imp 481 489
all 490
all 491
all 492
all 493
all 494
all 495
+ 232 1
= 497 476
imp 498 83
all 499
imp 500 83
* 131 116
+ 502 17
= 503 476
imp 504 83
imp 501 505
imp 506 83
= 7 476
imp 508 83
all 509
imp 510 83
+ 447 1
= 512 476
imp 513 83
imp 511 514
imp 515 83
= 116 5
= 17 1
imp 518 83
imp 517 519
imp 520 83
imp 516 521
imp 507 522
all 523
all 524
all 525
all 526
all 527
all 528
imp 326 259
imp 292 530
imp 275 531
all 532
all 533
all 534
all 535
imp 326 256
imp 292 537
all 538
all 539
all 540
all 541
+ 131 314
= 431 543
imp 544 83
all 545
imp 546 83
imp 547 83
all 548
imp 549 83
imp 349 550
all 551
all 552
all 553
= 25 69
imp 555 83
all 556
imp 557 83
imp 224 558
all 559
all 560
imp 196 112
imp 443 562
all 563
all 564
+ 17 131
* 476 5
+ 566 567
+ 17 116
* 476 1
+ 569 570
= 568 571
imp 572 83
all 573
imp 574 83
imp 575 83
all 576
imp 577 83
+ 131 567
+ 116 570
= 579 580
imp 581 83
all 582
imp 583 83
imp 584 83
all 585
imp 586 83
imp 578 587
all 588
all 589
all 590
all 591
imp 587 578
all 593
all 594
all 595
all 596
imp 443 439
all 598
all 599
+ 116 17
+ 601 449
= 448 602
imp 603 83
all 604
imp 605 83
imp 606 83
all 607
imp 608 83
imp 609 420
imp 420 609
imp 611 83
imp 610 612
imp 613 83
all 614
all 615
all 616
+ 569 1
= 618 5
imp 619 83
all 620
imp 621 83
imp 190 622
imp 457 623
all 624
all 625
all 626
+ 5 116
= 173 628
imp 629 83
all 630
imp 631 83
imp 632 112
imp 457 633
all 634
all 635
all 636
= 173 116
imp 638 83
all 639
imp 640 83
imp 254 108
imp 641 642
imp 457 643
all 644
all 645
all 646
+ 116 567
+ 17 570
= 648 649
imp 650 83
all 651
imp 652 83
imp 653 83
all 654
imp 655 83
= 579 649
imp 657 83
all 658
imp 659 83
imp 660 83
all 661
imp 662 83
imp 656 663
imp 587 664
all 665
all 666
all 667
all 668
+ 17 314
= 431 670
imp 671 83
all 672
imp 673 83
imp 674 83
all 675
imp 676 83
all 677
all 678
* 0 5
+ 116 680
+ 17 48
= 681 682
imp 683 83
all 684
imp 685 83
imp 686 83
all 687
imp 688 83
imp 689 108
imp 108 689
imp 691 83
imp 690 692
imp 693 83
all 694
all 695
= 131 0
= 5 116
imp 697 698
= 220 476
imp 700 83
all 701
imp 702 83
= 173 476
imp 704 83
all 705
imp 706 83
+ 570 17
= 708 131
imp 709 83
all 710
imp 711 83
imp 712 83
imp 707 713
imp 714 83
imp 703 715
imp 716 83
imp 699 717
imp 718 83
imp 697 332
+ 570 5
= 721 116
imp 722 83
all 723
imp 724 83
imp 725 83
imp 511 726
imp 727 83
imp 703 728
imp 729 83
imp 720 730
imp 731 83
v n6
* 733 5
+ 476 734
* 733 1
+ 131 736
= 735 737
imp 738 83
all 739
imp 740 83
imp 741 83
all 742
imp 743 83
imp 744 108
imp 108 744
imp 746 83
imp 745 747
imp 748 83
imp 732 749
imp 719 750
all 751
all 752
all 753
all 754
all 755
imp 269 698
+ 314 17
= 758 131
imp 759 83
all 760
imp 761 83
imp 762 83
imp 641 763
imp 764 83
imp 275 765
imp 766 83
imp 757 767
imp 768 83
imp 326 108
imp 769 770
all 771
all 772
all 773
all 774
= 338 0
imp 776 83
all 777
imp 778 83
imp 779 83
imp 337 780
imp 781 83
imp 302 782
imp 783 83
imp 298 784
imp 785 83
imp 786 195
all 787
all 788
= 70 116
imp 790 83
all 791
imp 792 83
imp 195 793
imp 793 195
imp 795 83
imp 794 796
imp 797 83
imp 349 798
all 799
all 800
all 801
+ 131 69
+ 116 70
= 803 804
imp 805 83
all 806
imp 807 83
imp 808 83
all 809
imp 810 83
imp 270 312
= 338 131
imp 813 83
all 814
imp 815 83
imp 816 83
imp 337 817
imp 818 83
imp 302 819
imp 820 83
imp 812 821
imp 822 83
imp 823 332
all 824
imp 190 825
imp 811 826
all 827
all 828
all 829
imp 382 195
all 831
imp 392 832
imp 832 392
imp 834 83
imp 833 835
imp 836 83
all 837
imp 392 83
imp 382 383
all 840
imp 839 841
imp 841 839
imp 843 83
imp 842 844
imp 845 83
all 846
* 358 5
+ 848 51
= 370 849
imp 850 83
all 851
all 852
imp 852 83
imp 854 83
all 855
= 849 388
imp 857 83
all 858
imp 859 83
imp 860 83
all 861
+ 370 51
= 5 863
imp 864 83
all 865
imp 866 83
imp 839 867
imp 867 839
imp 869 83
imp 868 870
imp 871 83
all 872
imp 396 83
imp 867 874
all 875
= 5 358
imp 877 83
imp 443 878
imp 867 879
all 880
all 881
* 0 0
+ 883 1
= 884 0
imp 885 83
all 886
imp 887 83
* 51 51
= 220 889
imp 890 83
all 891
imp 892 83
imp 893 83
imp 888 894
imp 895 83
imp 190 83
imp 897 208
all 898
all 899
* 5 5
s 901
+ 902 1
* 6 6
= 903 904
imp 905 83
all 906
imp 907 83
all 908
+ 901 1
= 910 901
imp 911 83
all 912
imp 913 83
imp 908 83
imp 914 915
imp 916 83
all 917
= 910 17
imp 919 83
all 920
imp 921 83
= 173 904
imp 923 83
all 924
imp 925 83
imp 926 83
imp 922 927
imp 928 83
= 910 232
imp 930 83
all 931
imp 932 83
s 232
+ 934 1
= 935 904
imp 936 83
all 937
imp 938 83
imp 939 83
imp 933 940
imp 941 83
imp 942 83
all 943
imp 944 83
imp 929 945
all 946
all 947
imp 929 83
all 949
imp 950 83
all 951
= 5 51
imp 953 83
+ 358 1
= 955 5
imp 956 83
all 957
imp 958 83
= 59 17
imp 960 83
all 961
imp 962 83
imp 383 83
imp 964 360
imp 963 965
all 966
imp 967 83
imp 959 968
imp 969 83
imp 970 83
imp 191 971
imp 954 972
imp 443 973
all 974
all 975
= 955 17
imp 977 83
all 978
imp 979 83
imp 190 971
imp 980 981
imp 443 982
all 983
all 984
= 475 116
imp 986 83
all 987
imp 988 83
s 150
+ 990 1
= 991 152
imp 992 83
all 993
imp 994 83
imp 112 995
imp 302 996
imp 989 997
all 998
all 999
all 1000
all 1001
= 7 901
imp 1003 83
all 1004
imp 1005 83
imp 959 1006
all 1007
imp 929 337
imp 980 1009
all 1010
all 1011
all 1009
imp 959 1013
all 1014
imp 360 83
imp 1016 83
imp 964 1017
imp 1018 83
imp 1019 83
imp 963 1020
imp 1021 83
imp 1022 83
all 1023
imp 1024 83
imp 971 1025
imp 959 1026
all 1027
= 48 5
imp 1029 83
all 1030
imp 1031 83
imp 1032 195
all 1033
imp 270 83
imp 196 1035
imp 443 1036
all 1037
all 1038
imp 337 83
imp 959 1040
imp 1041 83
imp 1042 83
imp 963 1043
imp 1044 83
imp 1045 83
all 1046
imp 1047 83
imp 971 1048
imp 959 1049
all 1050
* 17 17
+ 1052 1
= 1053 116
imp 1054 83
all 1055
imp 1056 83
= 910 116
imp 1058 83
all 1059
imp 1060 83
= 497 904
imp 1062 83
all 1063
imp 1064 83
imp 1065 83
imp 1061 1066
imp 1067 83
imp 1068 112
imp 1057 1069
all 1070
all 1071
all 1072
all 1069
imp 963 83
imp 1074 1075
imp 959 1076
all 1077
imp 1078 83
imp 959 1079
imp 1080 83
imp 970 1081
imp 1081 970
imp 1083 83
imp 1082 1084
imp 1085 83
all 1086
= 59 116
imp 1088 83
all 1089
imp 1090 83
imp 1091 83
imp 208 1092
imp 959 1093
all 1094
imp 964 332
imp 1091 1096
all 1097
imp 1098 83
imp 980 1099
imp 1100 83
imp 1095 1101
imp 926 1102
imp 980 1103
all 1104
all 1105
= 955 358
imp 1107 83
all 1108
imp 1109 83
= 59 358
imp 1111 83
all 1112
imp 1113 83
= 1 358
imp 964 1115
imp 1114 1116
all 1117
imp 1118 83
imp 1110 1119
imp 1120 83
imp 1115 83
imp 1122 841
imp 841 1122
hyp
spec 881 1 1125
spec 880 1 1126
mp 867 1127 1125
spec 86 1 1125
mp 86 1128 1129
intro 1130
spec 872 1 1125
mp 868 1125 1125
intro 1133
intro 1134
mp 871 1132 1135
intro 1136
dne 1137
spec 846 1 1125
mp 843 1125 1125
intro 1140
intro 1141
mp 845 1139 1142
intro 1143
dne 1144
mp 841 1145 1125
mp 839 1138 1146
mp 867 1131 1147
intro 1148
mp 1124 1125 1149
mp 842 1125 1125
intro 1151
intro 1152
mp 845 1139 1153
intro 1154
dne 1155
mp 869 1125 1125
intro 1157
intro 1158
mp 871 1132 1159
intro 1160
dne 1161
= 358 51
imp 1163 83
mp 967 1125 1125
intro 1165
intro 1166
mp 969 1125 1167
intro 1168
dne 1169
spec 966 358 1170
spec 401 1 1125
mp 397 1125 1125
intro 1173
intro 1174
mp 400 1172 1175
intro 1176
dne 1177
mp 392 1178 1125
mp 396 1171 1179
= 51 358
= 51 1
imp 1182 83
imp 959 1183
spec 193 51 1125
spec 1184 358 1185
mp 1110 1125 1125
intro 1187
intro 1188
mp 1120 1125 1189
intro 1190
dne 1191
mp 1110 1186 1192
refl 358
law 1194
subst 1115 358 51 1125 1195
mp 1181 1193 1196
intro 1197
mp 1164 1180 1198
subst 1115 358 1 1199 1195
mp 1115 1125 1200
intro 1201
mp 839 1138 1202
mp 867 1162 1203
mp 839 1156 1204
intro 1205
mp 1123 1150 1206
intro 1207
intro 1208
gen 1209
intro 1210
= 8 51
imp 1212 83
all 1213
imp 1214 83
imp 1114 83
imp 1215 1216
imp 959 1217
all 1218
s 358
+ 1220 1
* 358 358
= 1221 1222
imp 1223 83
all 1224
imp 1225 83
= 1221 904
imp 1227 83
all 1228
imp 1229 83
imp 208 1216
imp 959 1231
all 1232
imp 1233 1121
imp 1230 1234
imp 1110 1235
spec 1105 358 1125
spec 1236 51 1237
+ 358 0
= 1239 358
spec 1108 0 1125
= 1239 1
+ 51 51
= 1 1243
= 1243 1
+ 51 0
s 1246
= 1247 197
add0 51
law 1249
refl 1247
law 1251
subst 1248 1246 51 1250 1252
addS 51 0
law 1254
subst 1245 1247 358 1253 1255
refl 1243
law 1257
subst 1244 1243 358 1256 1258
subst 1115 358 1243 1259 1195
+ 1243 0
add0 1243
law 1262
+ 1 0
= 1239 1264
refl 1239
law 1266
subst 1265 358 1243 1259 1267
subst 1242 1261 1243 1263 1268
subst 1242 1243 358 1260 1269
mp 1240 1241 1270
intro 1271
mp 1110 1238 1272
+ 1220 51
= 1274 1222
spec 1224 51 1125
= 1274 1
+ 51 1243
+ 51 1278
= 1 1222
= 1222 1
* 1243 1243
= 1282 1
+ 1243 1243
+ 1243 1
+ 51 220
= 1285 1286
+ 51 5
+ 1288 1
+ 51 8
= 1289 1290
all 1291
spec 23 51 1125
spec 1292 51 1293
spec 1287 1243 1294
* 51 1243
+ 1296 1296
= 1297 1
+ 1243 1296
= 1299 1285
= 1296 1
+ 889 889
= 1302 1
+ 51 889
= 1304 220
spec 56 51 1125
refl 1304
law 1307
subst 1305 889 51 1306 1308
+ 1 889
= 1302 1310
refl 1302
law 1312
subst 1311 889 51 1306 1313
subst 1303 1304 1243 1309 1314
* 51 220
+ 889 55
= 1316 1317
* 51 8
* 51 5
+ 1320 55
= 1319 1321
all 1322
spec 74 51 1125
spec 1323 51 1324
spec 1318 51 1325
subst 1301 1302 1243 1315 1326
refl 1299
law 1328
subst 1300 1296 1243 1327 1329
+ 1 1296
= 1297 1331
refl 1297
law 1333
subst 1332 1296 1243 1327 1334
subst 1298 1299 1284 1330 1335
* 1243 1
+ 55 55
= 1337 1338
* 1288 1
+ 55 59
= 1340 1341
all 1342
spec 80 51 1125
spec 1343 51 1344
spec 1339 1243 1345
subst 1283 1297 1284 1336 1346
subst 1283 1284 1279 1295 1347
* 1243 358
= 1349 1337
refl 1349
law 1351
subst 1350 358 1243 1259 1352
* 1 358
= 1222 1354
refl 1222
law 1356
subst 1355 358 1243 1259 1357
subst 1281 1349 1282 1353 1358
subst 1281 1282 1279 1348 1359
subst 1280 1222 1279 1360 1357
+ 1278 51
= 1362 1
+ 1243 51
+ 51 1364
= 1365 220
spec 1287 51 1294
refl 1365
law 1368
subst 1366 1364 1278 1367 1369
+ 1278 1
+ 51 1285
= 1371 1372
spec 1292 1243 1293
spec 1373 51 1374
subst 1363 1365 1279 1370 1375
+ 1 51
= 1274 1377
= 1220 1
s 1243
= 1 1364
= 1364 1
s 1261
= 1383 197
refl 1383
law 1385
subst 1384 1261 1243 1263 1386
addS 1243 0
law 1388
subst 1382 1383 1380 1387 1389
refl 1364
law 1391
subst 1381 1364 1380 1390 1392
= 1220 197
refl 1220
law 1395
subst 1394 358 1243 1259 1396
subst 1379 1380 1364 1393 1397
subst 1379 1364 1278 1367 1398
refl 1274
law 1400
subst 1378 1220 1278 1399 1401
subst 1277 1362 1279 1376 1402
subst 1277 1279 1222 1361 1403
mp 1275 1276 1404
intro 1405
mp 1226 1273 1406
= 955 51
imp 1408 83
all 1409
imp 1410 83
spec 185 51 1125
imp 112 959
imp 980 1413
all 1414
spec 129 358 1125
spec 1415 1 1416
spec 1414 51 1417
mp 959 1418 1125
mp 1215 1419 1125
mp 1411 1412 1420
intro 1421
intro 1422
intro 1423
gen 1424
mp 1219 1407 1425
mp 1121 1211 1426
intro 1427
= 910 131
imp 1429 83
all 1430
imp 1431 83
= 475 904
imp 1433 83
all 1434
imp 1435 83
imp 1436 83
imp 1432 1437
imp 1438 83
imp 1439 112
all 1440
imp 1441 1092
imp 959 1442
all 1443
imp 1444 83
imp 980 1445
imp 1446 83
imp 1101 1447
imp 1447 1101
imp 1449 83
imp 1448 1450
spec 1086 5 1125
mp 1449 1125 1125
intro 1453
intro 1454
mp 1451 1452 1455
intro 1456
dne 1457
mp 980 1125 1125
= 8 116
imp 1460 83
all 1461
imp 1462 83
= 59 131
imp 1464 83
all 1465
imp 1466 83
imp 1467 83
imp 1463 1468
imp 959 1469
spec 1470 1 1125
mp 959 1471 1125
= 497 5
imp 1473 83
all 1474
imp 1475 83
imp 1476 83
imp 1477 1463
spec 899 5 1125
spec 1478 1 1479
imp 1439 83
all 1481
spec 951 17 1125
= 475 131
imp 1484 83
all 1485
imp 1486 83
spec 185 116 1125
* 232 232
+ 1489 1
= 1490 131
imp 1491 83
all 1492
imp 1493 83
= 475 1489
imp 1495 83
all 1496
imp 1497 83
+ 477 1
* 474 474
= 1499 1500
imp 1501 83
all 1502
imp 1503 83
+ 1500 1
= 1505 5
imp 1506 83
all 1507
imp 1508 83
= 1499 5
imp 1510 83
all 1511
imp 1512 83
imp 1509 1513
imp 1504 1514
s 733
+ 1516 1
= 1517 17
imp 1518 83
all 1519
imp 1520 83
= 1517 5
imp 1522 83
all 1523
imp 1524 83
imp 112 1525
imp 1521 1526
all 1527
* 172 172
spec 129 232 1125
spec 1528 1529 1530
spec 1515 116 1531
mp 1498 1532 1125
= 1490 901
imp 1534 83
all 1535
imp 1536 83
= 1505 1052
imp 1538 83
all 1539
imp 1540 83
= 1053 5
imp 1542 83
all 1543
imp 1544 83
imp 1545 1509
imp 1541 1546
* 477 477
+ 1548 1
= 1549 17
imp 1550 83
all 1551
imp 1552 83
= 1549 5
imp 1554 83
all 1555
imp 1556 83
imp 112 1557
imp 1553 1558
all 1559
* 1 1
spec 129 1529 1125
spec 1560 1561 1562
spec 1547 116 1563
= 475 17
imp 1565 83
all 1566
imp 1567 83
= 475 5
imp 1569 83
all 1570
imp 1571 83
= 1505 69
imp 1573 83
all 1574
imp 1575 83
imp 1572 1576
imp 1568 1577
= 1499 116
imp 1579 83
all 1580
imp 1581 83
* 477 17
+ 1583 1
= 1584 152
imp 1585 83
all 1586
imp 1587 83
imp 112 1588
imp 1582 1589
all 1590
= 1517 116
imp 1592 83
all 1593
imp 1594 83
* 1516 17
+ 1596 1
= 1597 152
imp 1598 83
all 1599
imp 1600 83
imp 112 1601
imp 1595 1602
all 1603
all 1604
spec 161 172 1125
spec 1605 1 1606
spec 1591 172 1607
spec 1578 1 1608
= 497 17
imp 1610 83
all 1611
imp 1612 83
imp 125 1572
imp 989 1614
= 1499 17
imp 1616 83
all 1617
imp 1618 83
imp 112 1513
imp 1619 1620
all 1621
spec 129 172 1125
spec 1622 5 1623
spec 1615 1 1624
mp 1613 1625 1125
= 910 476
imp 1627 83
all 1628
imp 1629 83
= 1499 904
imp 1631 83
all 1632
imp 1633 83
imp 1634 83
imp 1630 1635
imp 1636 83
imp 1637 125
spec 1638 1 1125
mp 1439 1639 1125
mp 112 1626 1640
mp 1476 1609 1641
mp 1476 1642 1641
mp 1537 1564 1643
mp 1432 1125 1125
intro 1645
intro 1646
mp 1438 1125 1647
intro 1648
dne 1649
mp 1432 1644 1650
mp 1494 1533 1651
mp 1487 1488 1652
mp 83 1125 1653
intro 1654
gen 1655
mp 1482 1483 1656
intro 1657
dne 1658
intro 1659
mp 897 1480 1660
mp 208 1472 1661
mp 1091 1662 1125
intro 1663
intro 1664
intro 1665
gen 1666
mp 1444 1459 1667
intro 1668
mp 1447 1458 1669
intro 1670
intro 1671
intro 1672
gen 1673
gen 1674
mp 1106 1428 1675
intro 1676
mp 959 1125 1125
intro 1678
intro 1679
mp 969 1125 1680
intro 1681
dne 1682
mp 959 1125 1683
imp 1068 83
all 1685
spec 951 5 1125
= 955 116
imp 1688 83
all 1689
imp 1690 83
imp 964 312
imp 1467 1692
all 1693
imp 1694 83
imp 1691 1695
imp 1696 83
imp 1476 971
imp 1691 1698
imp 420 1699
spec 984 5 1125
spec 1700 17 1701
mp 793 1702 1125
mp 980 1703 1125
= 497 172
imp 1705 83
all 1706
imp 1707 83
imp 190 1476
imp 1708 1709
imp 112 1572
imp 1568 1711
all 1712
spec 129 6 1125
spec 1713 197 1714
spec 1710 17 1715
= 497 6
imp 1717 83
all 1718
imp 1719 83
imp 125 1720
spec 179 5 1125
spec 1721 1 1722
imp 1439 125
spec 1724 1 1125
mp 1068 1725 1125
mp 112 1723 1726
mp 177 1716 1727
imp 1439 279
spec 1014 17 1125
mp 1691 1125 1125
intro 1731
intro 1732
mp 1696 1125 1733
intro 1734
dne 1735
mp 1691 1730 1736
spec 1729 1 1737
mp 1068 1738 1125
mp 254 1728 1739
mp 641 1704 1740
mp 1697 1741 1125
mp 83 1125 1742
intro 1743
gen 1744
mp 1686 1687 1745
intro 1746
dne 1747
intro 1748
intro 1749
intro 1750
gen 1751
mp 1078 1684 1752
intro 1753
intro 1754
mp 1082 1125 1755
spec 1050 1 1125
mp 959 1757 1125
mp 971 1758 1125
imp 1637 112
all 1760
imp 1761 1468
imp 959 1762
spec 1763 1 1125
imp 1183 959
imp 224 1765
spec 214 51 1125
spec 1766 1 1767
= 0 1
imp 1769 83
imp 1770 224
imp 101 1771
spec 214 0 1125
spec 1772 1 1773
spec 101 1 1125
mp 101 1774 1775
imp 269 83
spec 1038 1 1125
spec 1037 17 1778
= 64 17
spec 1089 5 1125
* 5 17
= 1782 1
= 1 69
* 1 17
= 70 1785
spec 66 5 1125
spec 1786 1 1787
refl 59
law 1789
subst 1784 59 64 1788 1790
subst 1783 59 17 1125 1791
mp 1780 1781 1792
intro 1793
mp 1091 1779 1794
= 0 17
imp 224 1770
spec 193 0 1125
spec 1797 17 1798
imp 959 224
imp 365 1800
imp 112 224
imp 302 1802
all 1803
spec 129 51 1125
spec 1804 358 1805
spec 1801 17 1806
spec 106 51 1125
mp 365 1807 1808
mp 1691 1809 1125
mp 275 1799 1810
refl 17
law 1812
subst 312 17 0 1125 1813
mp 1796 1811 1814
intro 1815
mp 1777 1795 1816
refl 0
law 1818
subst 195 0 1 1125 1819
mp 195 1817 1820
intro 1821
mp 1770 1776 1822
mp 224 1768 1823
= 5 17
imp 1476 519
spec 193 5 1125
spec 1826 17 1827
mp 641 1828 1125
= 70 17
refl 1
law 1831
subst 360 1 51 1125 1832
spec 53 5 1125
subst 1830 51 1 1833 1834
subst 1784 59 5 1835 1790
subst 518 59 17 1125 1836
mp 1825 1829 1837
intro 1838
refl 51
law 1840
subst 383 51 1 1125 1841
mp 383 1839 1842
intro 1843
mp 1183 1824 1844
mp 959 1764 1845
= 1053 131
imp 1847 83
all 1848
imp 1849 83
* 116 116
+ 1851 1
= 1852 476
imp 1853 83
all 1854
imp 1855 83
imp 1856 1638
= 1053 733
imp 1858 83
all 1859
imp 1860 83
= 910 733
imp 1862 83
all 1863
imp 1864 83
= 1517 904
imp 1866 83
all 1867
imp 1868 83
imp 1869 83
imp 1865 1870
imp 1871 83
imp 1872 112
imp 1861 1873
all 1874
spec 1072 116 1125
spec 1875 5 1876
spec 1857 1 1877
all 283
imp 1879 83
= 1053 280
imp 1881 83
all 1882
imp 1883 83
= 1852 502
imp 1885 83
all 1886
imp 1887 83
+ 502 1
= 1889 5
imp 1890 83
all 1891
imp 1892 83
= 1852 5
imp 1894 83
all 1895
imp 1896 83
imp 1893 1897
imp 1888 1898
* 131 131
+ 1900 1
= 1901 17
imp 1902 83
all 1903
imp 1904 83
= 1901 5
imp 1906 83
all 1907
imp 1908 83
imp 112 1909
imp 1905 1910
all 1911
spec 129 901 1125
spec 1912 69 1913
spec 1899 116 1914
= 25 17
imp 1916 83
all 1917
imp 1918 83
= 25 116
imp 1920 83
all 1921
imp 1922 83
= 117 131
imp 1924 83
all 1925
imp 1926 83
= 1852 447
imp 1928 83
all 1929
imp 1930 83
imp 125 1931
imp 1927 1932
= 132 476
imp 1934 83
all 1935
imp 1936 83
= 151 567
imp 1938 83
all 1939
imp 1940 83
imp 112 1941
imp 1937 1942
all 1943
+ 476 1
= 1945 116
imp 1946 83
all 1947
imp 1948 83
* 476 17
+ 1950 1
= 1951 152
imp 1952 83
all 1953
imp 1954 83
imp 112 1955
imp 1949 1956
all 1957
all 1958
spec 161 5 1125
spec 1959 17 1960
spec 1944 5 1961
spec 1933 5 1962
imp 121 83
= 132 5
imp 1965 83
all 1966
imp 1967 83
imp 1968 83
= 8 131
imp 1970 83
all 1971
imp 1972 83
imp 1969 1973
spec 210 17 1125
spec 1974 5 1975
mp 1964 1976 1125
mp 1923 1963 1977
spec 96 5 1125
mp 1919 1978 1979
mp 1884 1915 1980
= 69 116
= 280 1
imp 1983 1893
spec 114 69 1125
spec 1984 116 1985
mp 1982 1986 1125
mp 1880 1981 1987
mp 1850 1878 1988
mp 1439 1989 1125
intro 1990
gen 1991
mp 1441 1846 1992
mp 1091 1993 1794
mp 83 1125 1994
intro 1995
all 1724
spec 1763 5 1125
mp 980 1998 1125
= 1852 131
imp 2000 83
all 2001
imp 2002 83
= 1901 476
imp 2004 83
all 2005
imp 2006 83
imp 1637 1968
imp 2007 2008
spec 1875 17 1876
spec 2009 1 2010
= 1852 280
imp 2012 83
all 2013
imp 2014 83
= 1901 502
imp 2016 83
all 2017
imp 2018 83
imp 1893 1909
imp 2019 2020
* 476 476
+ 2022 1
= 2023 17
imp 2024 83
all 2025
imp 2026 83
= 2023 5
imp 2028 83
all 2029
imp 2030 83
imp 112 2031
imp 2027 2032
all 2033
spec 129 1052 1125
spec 2034 69 2035
spec 2021 116 2036
= 117 116
imp 2038 83
all 2039
imp 2040 83
= 132 131
imp 2042 83
all 2043
imp 2044 83
= 1901 447
imp 2046 83
all 2047
imp 2048 83
imp 1968 2049
imp 2045 2050
= 1945 476
imp 2052 83
all 2053
imp 2054 83
= 1951 567
imp 2056 83
all 2057
imp 2058 83
imp 112 2059
imp 2055 2060
all 2061
+ 733 1
= 2063 116
imp 2064 83
all 2065
imp 2066 83
* 733 17
+ 2068 1
= 2069 152
imp 2070 83
all 2071
imp 2072 83
imp 112 2073
imp 2067 2074
all 2075
all 2076
spec 161 17 1125
spec 2077 17 2078
spec 2062 17 2079
spec 2051 5 2080
spec 96 17 1125
mp 2041 2081 2082
mp 121 2083 1125
mp 2015 2037 2084
mp 1880 2085 1987
mp 2003 2011 2086
mp 1439 2087 1125
intro 2088
gen 2089
mp 1997 1999 2090
mp 793 2091 1125
mp 83 1125 2092
intro 2093
mp 204 1996 2094
intro 2095
dne 2096
mp 83 1125 2097
intro 2098
gen 2099
mp 962 1125 2100
intro 2101
dne 2102
intro 2103
mp 337 1125 1125
intro 2105
intro 2106
mp 1041 1125 2107
intro 2108
dne 2109
mp 337 2104 2110
intro 2111
mp 1041 1125 1680
intro 2113
dne 2114
mp 959 2112 2115
intro 2116
mp 1042 1125 1125
intro 2118
intro 2119
mp 1044 1125 2120
intro 2121
dne 2122
mp 1042 2117 2123
intro 2124
mp 963 1125 1125
intro 2126
intro 2127
mp 1044 1125 2128
intro 2129
dne 2130
mp 963 2125 2131
intro 2132
mp 1045 2133 1125
mp 83 1125 2134
intro 2135
gen 2136
mp 1047 1759 2137
intro 2138
dne 2139
intro 2140
dne 2141
intro 2142
mp 1078 1125 1125
intro 2144
intro 2145
mp 1080 1125 2146
intro 2147
dne 2148
mp 1078 2143 2149
intro 2150
mp 1080 1125 1680
intro 2152
dne 2153
mp 959 2151 2154
intro 2155
mp 1081 2156 1125
intro 2157
mp 1083 1756 2158
intro 2159
gen 2160
mp 1087 1677 2161
intro 2162
spec 899 1 1125
spec 898 5 2164
= 497 116
imp 2166 83
all 2167
imp 2168 83
spec 185 17 1125
+ 904 1
= 2171 116
imp 2172 83
all 2173
imp 2174 83
= 475 1529
imp 2176 83
all 2177
imp 2178 83
+ 1529 1
= 2180 5
imp 2181 83
all 2182
imp 2183 83
imp 2184 1572
imp 2179 2185
* 197 197
spec 1622 2187 1623
spec 2186 17 2188
mp 1065 1125 1125
intro 2190
intro 2191
mp 1067 1125 2192
intro 2193
dne 2194
mp 1065 2189 2195
= 2171 1052
imp 2197 83
all 2198
imp 2199 83
= 2180 1851
imp 2201 83
all 2202
imp 2203 83
imp 1897 2184
imp 2204 2205
= 1490 17
imp 2207 83
all 2208
imp 2209 83
= 1490 5
imp 2211 83
all 2212
imp 2213 83
imp 112 2214
imp 2210 2215
all 2216
spec 129 2187 1125
spec 2217 901 2218
spec 2206 17 2219
= 2180 152
imp 2221 83
all 2222
imp 2223 83
imp 190 2224
imp 641 2225
= 497 131
imp 2227 83
all 2228
imp 2229 83
* 232 17
+ 2231 1
= 2232 447
imp 2233 83
all 2234
imp 2235 83
imp 112 2236
imp 2230 2237
all 2238
* 474 17
+ 2240 1
= 2241 152
imp 2242 83
all 2243
imp 2244 83
imp 112 2245
imp 989 2246
all 2247
all 2248
spec 161 197 1125
spec 2249 5 2250
spec 2239 197 2251
spec 2226 5 2252
mp 337 2253 1125
mp 337 2254 1125
mp 2200 2220 2255
mp 1057 2256 1125
mp 2175 2196 2257
mp 2169 2170 2258
intro 2259
mp 1040 2165 2260
intro 2261
intro 2262
gen 2263
gen 2264
gen 2265
mp 1073 2163 2266
intro 2267
spec 1027 1 1125
mp 959 2269 1125
mp 971 2270 1125
imp 254 83
imp 959 2272
imp 2273 83
imp 2274 83
imp 1091 2275
imp 2276 83
imp 2277 83
all 2278
imp 2279 83
spec 2278 1 1125
spec 1037 5 1778
mp 963 2282 1125
= 0 5
spec 1797 5 1798
spec 1801 5 1806
mp 365 2286 1808
mp 980 2287 1125
mp 302 2285 2288
refl 5
law 2290
subst 332 5 0 1125 2291
mp 2284 2289 2292
intro 2293
mp 1035 2283 2294
mp 195 2295 1820
intro 2296
mp 1770 1776 2297
mp 224 1768 2298
mp 383 1125 1842
intro 2300
mp 1183 2299 2301
mp 959 1125 2302
spec 214 1 1125
spec 213 5 2304
spec 564 1 1125
spec 563 5 2306
mp 963 2307 1125
mp 1035 2308 2294
mp 208 2305 2309
mp 1016 2310 1125
mp 337 2303 2311
intro 2312
mp 1042 2126 2313
intro 2314
mp 1045 2281 2315
intro 2316
intro 2317
mp 1016 1125 1125
intro 2319
intro 2320
mp 1018 1125 2321
intro 2322
dne 2323
mp 1016 2318 2324
intro 2325
mp 964 1125 1125
intro 2327
intro 2328
mp 1018 1125 2329
intro 2330
dne 2331
mp 964 2326 2332
intro 2333
mp 1019 1125 1125
intro 2335
intro 2336
mp 1021 1125 2337
intro 2338
dne 2339
mp 1019 2334 2340
intro 2341
mp 1021 1125 2128
intro 2343
dne 2344
mp 963 2342 2345
intro 2346
mp 1022 2347 1125
mp 2280 1125 2348
intro 2349
gen 2350
mp 1024 2271 2351
intro 2352
dne 2353
intro 2354
intro 2355
gen 2356
mp 1051 2268 2357
intro 2358
spec 1033 1 1125
subst 963 5 0 1125 1125
mp 1032 2360 2361
mp 195 1125 2362
intro 2363
intro 2364
intro 2365
gen 2366
gen 2367
mp 1039 2359 2368
intro 2369
spec 49 1 1125
= 1 680
refl 48
law 2373
subst 2372 48 5 1125 2374
subst 518 48 0 2371 2375
mp 270 1125 2376
intro 2377
gen 2378
mp 1031 1125 2379
intro 2380
dne 2381
intro 2382
gen 2383
mp 1034 2370 2384
intro 2385
imp 332 83
imp 2387 83
imp 964 2388
imp 2389 83
imp 2390 83
imp 1091 2391
imp 2392 83
imp 2393 83
all 2394
imp 2395 83
spec 2394 1 1125
mp 1016 2327 1125
intro 2398
mp 1019 2126 2399
intro 2400
mp 1022 2397 2401
intro 2402
mp 2396 1125 2403
intro 2404
dne 2405
intro 2406
intro 2407
gen 2408
mp 967 1678 2409
intro 2410
mp 970 1125 2411
intro 2412
dne 2413
intro 2414
intro 2415
gen 2416
mp 1028 2386 2417
intro 2418
imp 1068 254
imp 1691 2420
spec 1011 5 1125
spec 2421 1 2422
mp 980 2423 1125
mp 929 2424 1125
intro 2425
gen 2426
intro 2427
gen 2428
mp 1015 2419 2429
intro 2430
imp 125 83
imp 2432 254
spec 472 5 1125
spec 2433 1 2434
= 173 17
imp 2436 83
all 2437
imp 2438 83
spec 185 5 1125
= 1053 17
imp 2441 83
all 2442
imp 2443 83
= 173 1052
imp 2445 83
all 2446
imp 2447 83
= 497 1851
imp 2449 83
all 2450
imp 2451 83
imp 1897 1476
imp 2452 2453
spec 1713 901 1714
spec 2454 5 2455
spec 1007 5 1125
mp 980 2457 1125
mp 2448 2456 2458
= 1053 901
imp 2460 83
all 2461
imp 2462 83
= 1852 1052
imp 2464 83
all 2465
imp 2466 83
imp 1545 1897
imp 2467 2468
spec 1912 1561 1913
spec 2469 5 2470
= 1852 69
imp 2472 83
all 2473
imp 2474 83
imp 125 2475
imp 121 2476
spec 1959 1 1960
spec 159 5 2478
spec 2477 1 2479
mp 112 2480 1125
mp 112 2481 1125
mp 2463 2471 2482
mp 922 1125 1125
intro 2484
intro 2485
mp 928 1125 2486
intro 2487
dne 2488
mp 922 2483 2489
mp 2444 2459 2490
mp 2439 2440 2491
intro 2492
mp 204 2435 2493
intro 2494
intro 2495
gen 2496
gen 2497
mp 1012 2431 2498
intro 2499
s 1320
+ 2501 1
= 2502 901
imp 2503 83
all 2504
imp 2505 83
= 7 2501
imp 2507 83
all 2508
imp 2509 83
* 51 17
s 2511
= 173 2512
imp 2513 83
all 2514
imp 2515 83
+ 2512 1
= 2517 5
imp 2518 83
all 2519
imp 2520 83
imp 2521 190
imp 2516 2522
imp 112 1476
imp 1613 2524
all 2525
s 55
spec 129 197 1125
spec 2526 2527 2528
spec 2523 1561 2529
= 197 2527
= 6 1
imp 2532 190
spec 114 197 1125
spec 2533 2527 2534
= 1 2501
= 2501 1
spec 15 1 1125
spec 14 51 2538
+ 5 51
= 1 2540
= 2540 1
s 1264
+ 5 0
s 2544
= 2545 197
add0 1
law 2547
refl 2543
law 2549
subst 2546 1264 1 2548 2550
addS 1 0
law 2552
subst 2542 2543 197 2551 2553
refl 1377
law 2555
subst 2541 1377 197 2554 2556
= 2501 197
spec 56 1 1125
refl 2527
law 2560
subst 2558 55 1 2559 2561
subst 2537 197 1377 2557 2562
subst 2537 1377 220 2539 2563
subst 2536 2527 220 2564 2561
subst 2532 1377 220 2539 2557
subst 2532 220 2527 2565 2566
mp 2531 2535 2567
mp 2510 2530 2568
= 2517 1052
imp 2570 83
all 2571
imp 2572 83
imp 1545 2521
imp 2573 2574
* 51 116
s 2576
+ 2577 1
= 2578 17
imp 2579 83
all 2580
imp 2581 83
= 2578 5
imp 2583 83
all 2584
imp 2585 83
imp 112 2586
imp 2582 2587
all 2588
spec 129 2527 1125
spec 2589 1561 2590
spec 2575 1561 2591
= 2517 69
imp 2593 83
all 2594
imp 2595 83
imp 112 2596
imp 302 2597
imp 980 2598
= 2517 152
imp 2600 83
all 2601
imp 2602 83
imp 112 2603
imp 302 2604
imp 1691 2605
all 2606
all 2607
spec 1001 51 1125
spec 2608 1 2609
spec 2607 1 2610
spec 2599 1 2611
mp 959 2612 1125
spec 1801 1 1806
mp 365 2614 1808
mp 959 2615 1125
mp 224 2613 2616
spec 96 1 1125
mp 96 2617 2618
mp 2506 2592 2619
= 1561 1561
= 901 1
imp 2622 1545
spec 114 1561 1125
spec 2623 1561 2624
refl 1561
law 2626
mp 2621 2625 2627
mp 914 2620 2628
mp 2506 2569 2629
intro 2630
gen 2631
mp 1008 2500 2632
intro 2633
= 991 2240
imp 2635 83
all 2636
imp 2637 83
* 476 116
s 2639
+ 2640 1
* 477 116
= 2641 2642
imp 2643 83
all 2644
imp 2645 83
+ 2642 1
= 2647 5
imp 2648 83
all 2649
imp 2650 83
= 2641 5
imp 2652 83
all 2653
imp 2654 83
imp 2651 2655
imp 2646 2656
* 733 131
s 2658
+ 2659 1
= 2660 17
imp 2661 83
all 2662
imp 2663 83
= 2660 5
imp 2665 83
all 2666
imp 2667 83
imp 112 2668
imp 2664 2669
all 2670
* 232 5
s 152
spec 129 2673 1125
spec 2671 2672 2674
spec 2657 70 2675
+ 150 51
+ 2677 1
= 2678 2240
imp 2679 83
all 2680
imp 2681 83
= 991 2677
imp 2683 83
all 2684
imp 2685 83
+ 2639 51
= 2641 2687
imp 2688 83
all 2689
imp 2690 83
+ 2687 1
= 2692 5
imp 2693 83
all 2694
imp 2695 83
imp 2696 2655
imp 2691 2697
+ 152 51
spec 2671 2699 2674
spec 2698 2672 2700
= 2673 2699
= 990 1
imp 2703 2655
spec 114 2673 1125
spec 2704 2699 2705
* 5 116
+ 51 2707
= 1 2677
= 2677 1
+ 2707 51
* 17 131
+ 2712 1
+ 1 2712
= 2713 2714
spec 15 2707 1125
spec 2715 51 2716
= 2677 1377
* 1 131
= 449 2719
spec 66 116 1125
spec 2720 5 2721
refl 2699
law 2723
subst 2718 152 2707 2722 2724
subst 2710 2711 2708 2717 2725
subst 2709 2699 2708 2726 2724
s 2707
+ 2712 51
= 1 2729
= 2729 1
+ 2707 0
s 2732
+ 2712 0
s 2734
= 2735 197
add0 2707
law 2737
refl 2733
law 2739
subst 2736 2732 2707 2738 2740
addS 2707 0
law 2742
subst 2731 2733 2728 2741 2743
refl 2711
law 2745
subst 2730 2711 2728 2744 2746
= 990 197
refl 2673
law 2749
subst 2748 152 2707 2722 2750
subst 2703 2728 2711 2747 2751
subst 2703 2711 2708 2717 2752
subst 2703 2708 2699 2727 2753
mp 2702 2706 2754
mp 2686 2701 2755
+ 150 17
+ 2757 1
= 2758 2240
imp 2759 83
all 2760
imp 2761 83
= 2678 2757
imp 2763 83
all 2764
imp 2765 83
+ 2639 116
= 2692 2767
imp 2768 83
all 2769
imp 2770 83
+ 2767 1
= 2772 5
imp 2773 83
all 2774
imp 2775 83
imp 2776 2696
imp 2771 2777
+ 2658 51
+ 2779 1
= 2780 17
imp 2781 83
all 2782
imp 2783 83
= 2780 5
imp 2785 83
all 2786
imp 2787 83
imp 112 2788
imp 2784 2789
all 2790
+ 152 5
spec 129 2699 1125
spec 2791 2792 2793
spec 2778 2672 2794
= 151 150
imp 2796 83
all 2797
imp 2798 83
+ 2639 1
= 2800 2639
imp 2801 83
all 2802
imp 2803 83
+ 2639 5
= 2692 2805
imp 2806 83
all 2807
imp 2808 83
imp 224 2809
imp 2804 2810
+ 2658 1
= 2812 2658
imp 2813 83
all 2814
imp 2815 83
+ 2658 17
+ 2817 1
+ 2658 5
= 2818 2819
imp 2820 83
all 2821
imp 2822 83
imp 112 2823
imp 2816 2824
all 2825
v n7
* 2827 476
+ 2828 1
= 2829 116
imp 2830 83
all 2831
imp 2832 83
+ 2828 17
+ 2834 1
= 2835 139
imp 2836 83
all 2837
imp 2838 83
imp 112 2839
imp 2833 2840
all 2841
all 2842
spec 148 152 1125
spec 2843 152 2844
spec 2826 51 2845
spec 2811 5 2846
spec 96 152 1125
mp 2799 2847 2848
mp 302 2849 1125
mp 2766 2795 2850
= 2792 2672
= 2757 1
imp 2853 2776
spec 114 2792 1125
spec 2854 2672 2855
+ 5 2707
= 1 2240
= 2240 1
+ 51 116
* 2860 5
+ 51 131
* 2862 17
= 2863 1
+ 1320 152
+ 2511 150
= 2866 1
+ 5 152
+ 17 150
= 2869 25
refl 2868
law 2871
subst 2870 152 2707 2722 2872
+ 1 150
= 2866 2874
spec 56 5 1125
refl 2865
law 2877
subst 2875 1320 5 2876 2878
subst 2867 2868 2857 2873 2879
* 2862 1
+ 55 449
= 2881 2882
spec 1343 116 1344
spec 2883 5 2884
subst 2864 2865 2857 2880 2885
= 2240 1785
= 474 1
+ 116 51
+ 1 131
= 132 2890
spec 15 116 1125
spec 2891 51 2892
+ 131 51
= 1 2894
= 2894 1
+ 116 0
s 2897
+ 131 0
s 2899
= 2900 197
add0 116
law 2902
refl 2898
law 2904
subst 2901 2897 116 2903 2905
addS 116 0
law 2907
subst 2896 2898 232 2906 2908
refl 2889
law 2910
subst 2895 2889 232 2909 2911
subst 2888 2889 2860 2893 2912
refl 2672
law 2914
subst 2887 232 2860 2913 2915
subst 2859 2861 2857 2886 2916
subst 2858 2672 2857 2917 2915
+ 2707 5
spec 2715 5 2716
= 2757 42
refl 2792
law 2922
subst 2921 152 2707 2722 2923
subst 2853 2919 2857 2920 2924
subst 2853 2857 2672 2918 2925
mp 2852 2856 2926
mp 2762 2851 2927
mp 2682 2756 2928
mp 2638 2676 2929
= 1499 131
imp 2931 83
all 2932
imp 2933 83
= 2647 447
imp 2935 83
all 2936
imp 2937 83
imp 125 2938
imp 2934 2939
= 1517 476
imp 2941 83
all 2942
imp 2943 83
= 1597 567
imp 2945 83
all 2946
imp 2947 83
imp 112 2948
imp 2944 2949
all 2950
s 2827
+ 2952 1
= 2953 116
imp 2954 83
all 2955
imp 2956 83
* 2952 17
+ 2958 1
= 2959 152
imp 2960 83
all 2961
imp 2962 83
imp 112 2963
imp 2957 2964
all 2965
all 2966
spec 161 232 1125
spec 2967 17 2968
spec 2951 5 2969
spec 2940 1 2970
mp 989 2971 1125
mp 112 2972 1125
mp 2245 2930 2973
intro 2974
intro 2975
intro 2976
gen 2977
gen 2978
gen 2979
gen 2980
mp 1002 2634 2981
intro 2982
= 17 51
imp 2984 83
imp 519 971
imp 2985 2986
imp 420 2987
spec 975 5 1125
spec 2988 1 2989
mp 443 2990 1125
= 51 5
spec 1184 5 1185
mp 980 2993 1125
subst 332 5 51 1125 2291
mp 2992 2994 2995
intro 2996
mp 954 2991 2997
spec 1826 1 1827
mp 190 2999 1125
mp 191 2998 3000
intro 3001
intro 3002
intro 3003
gen 3004
gen 3005
mp 985 2983 3006
intro 3007
spec 966 5 1170
mp 443 3009 1125
mp 954 3010 1125
mp 108 1125 3011
intro 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
mp 976 3008 3018
intro 3019
= 910 172
imp 3021 83
all 3022
imp 3023 83
s 172
+ 3025 1
= 3026 904
imp 3027 83
all 3028
imp 3029 83
imp 3030 83
imp 3024 3031
imp 3032 83
imp 3033 83
all 3034
imp 3035 83
imp 951 3036
all 3037
= 910 0
imp 3039 83
all 3040
imp 3041 83
= 220 904
imp 3043 83
all 3044
imp 3045 83
imp 3046 83
imp 3042 3047
imp 3048 83
imp 3049 83
all 3050
imp 3051 83
ind 951
spec 3050 0 1125
mp 896 3054 1125
intro 3055
mp 3052 3053 3056
= 910 474
imp 3058 83
all 3059
imp 3060 83
s 474
+ 3062 1
= 3063 904
imp 3064 83
all 3065
imp 3066 83
imp 3067 83
imp 3061 3068
imp 3069 83
imp 3070 83
all 3071
imp 3072 83
imp 1068 3073
spec 947 5 1125
spec 3074 1 3075
mp 929 3076 1125
mp 945 1125 3077
intro 3078
gen 3079
mp 950 1125 3080
intro 3081
dne 3082
intro 3083
gen 3084
mp 3038 3057 3085
mp 952 3020 3086
intro 3087
= 2171 172
imp 3089 83
all 3090
imp 3091 83
s 6
* 3093 3093
= 3026 3094
imp 3095 83
all 3096
imp 3097 83
imp 3098 83
imp 3092 3099
imp 3100 83
spec 943 197 1125
* 3025 3025
= 7 3103
imp 3104 83
all 3105
imp 3106 83
imp 3107 83
imp 2184 3108
imp 3109 83
= 8 1529
imp 3111 83
all 3112
imp 3113 83
= 904 1
imp 3114 3115
imp 2184 3116
spec 218 2187 1125
spec 3117 6 3118
= 935 5
imp 3120 83
all 3121
imp 3122 83
imp 3123 83
= 8 232
imp 3125 83
all 3126
imp 3127 83
imp 3124 3128
spec 899 6 1125
spec 3129 2187 3130
mp 3031 3131 1125
mp 3092 3119 3132
mp 926 1125 1125
intro 3134
intro 3135
mp 928 1125 3136
intro 3137
dne 3138
mp 926 3133 3139
spec 917 197 1125
subst 3110 2187 6 3140 3141
mp 3101 3102 3142
intro 3143
mp 945 1125 3144
intro 3145
spec 943 1 1125
= 25 172
imp 3148 83
all 3149
imp 3150 83
imp 125 1545
imp 1057 3152
= 1852 17
imp 3154 83
all 3155
imp 3156 83
imp 112 1897
imp 3157 3158
all 3159
spec 129 1561 1125
spec 3160 5 3161
spec 3153 6 3162
mp 922 3163 2489
spec 106 5 1125
mp 3151 3164 3165
mp 3024 1125 3166
mp 3030 3167 1125
intro 3168
mp 3033 3147 3169
intro 3170
mp 945 1125 3171
intro 3172
mp 3031 3146 3173
intro 3174
dne 3175
intro 3176
gen 3177
gen 3178
mp 948 3088 3179
intro 3180
spec 96 1561 1125
mp 914 1125 3182
spec 908 1 1125
mp 908 3183 3184
intro 3185
gen 3186
mp 918 3181 3187
intro 3188
s 1561
+ 3190 388
= 3191 2187
spec 906 388 1125
+ 5 5
+ 902 3194
= 3195 1
+ 1 1561
+ 1 3197
+ 51 3198
= 1 904
* 220 220
* 1288 1288
= 3202 1
+ 220 3197
spec 1292 1 1293
spec 1291 3197 3205
* 1 220
+ 1316 3207
* 51 1288
* 5 1288
+ 3209 3210
= 3211 1
+ 220 3207
+ 1288 3210
= 3214 1289
= 3210 1
+ 52 1561
* 5 51
+ 3218 901
+ 1 901
= 3219 3220
spec 53 1 1125
refl 3217
law 3223
subst 3221 52 1 3222 3224
* 5 220
+ 3218 59
= 3226 3227
spec 74 1 1125
spec 73 51 3229
spec 3228 1 3230
subst 3216 3217 3197 3225 3231
refl 3213
law 3233
subst 3215 3207 3197 3232 3234
+ 1 3210
= 3211 3236
= 3209 1
+ 889 1320
= 3239 1
+ 51 55
+ 51 1320
= 3242 220
refl 3241
law 3244
subst 3243 55 1 2559 3245
+ 1 1320
= 3239 3247
refl 1317
law 3249
subst 3248 889 51 1306 3250
subst 3240 3241 220 3246 3251
spec 1318 1 1325
subst 3238 1317 220 3252 3253
refl 3208
law 3255
subst 3237 1316 220 3254 3256
subst 3212 3213 3204 3235 3257
spec 1343 1 1344
spec 1342 220 3259
subst 3203 3208 3204 3258 3260
subst 3203 3204 3199 3206 3261
* 220 197
* 1288 6
= 3264 1340
refl 3263
law 3266
subst 3265 197 220 2566 3267
* 1 6
= 904 3269
refl 2187
law 3271
subst 3270 197 220 2566 3272
subst 3115 3263 3201 3268 3273
subst 3115 3201 3199 3262 3274
subst 3200 2187 3199 3275 3272
+ 51 1561
+ 3277 388
+ 51 901
+ 3279 3194
= 3280 1
+ 1561 388
+ 51 3282
+ 901 3194
+ 51 3284
= 3285 220
= 3284 1
+ 1561 1
+ 1 3288
+ 901 5
+ 5 3290
= 3291 8
= 910 3220
spec 15 1561 1125
spec 3293 1 3294
refl 3289
law 3296
subst 3292 3288 3197 3295 3297
+ 901 8
+ 5 910
= 3299 3300
+ 1052 8
+ 5 1053
= 3302 3303
all 3304
spec 34 1561 1125
spec 3305 1 3306
spec 3301 1 3307
subst 3287 3289 3198 3298 3308
refl 3283
law 3310
subst 3286 3282 3198 3309 3311
+ 3279 1
+ 51 910
= 3313 3314
spec 1292 1561 1293
spec 3315 388 3316
subst 3281 3283 3199 3312 3317
+ 1 3194
= 3195 3319
= 902 1
+ 1561 51
spec 3293 51 3294
+ 901 51
= 1 3324
= 3324 1
+ 1561 0
s 3327
+ 901 0
s 3329
= 3330 197
add0 1561
law 3332
refl 3328
law 3334
subst 3331 3327 1561 3333 3335
addS 1561 0
law 3337
subst 3326 3328 3190 3336 3338
refl 3322
law 3340
subst 3325 3322 3190 3339 3341
subst 3321 3322 3277 3323 3342
refl 3191
law 3344
subst 3320 3190 3277 3343 3345
subst 3196 3278 3199 3318 3346
subst 3196 3199 2187 3276 3347
mp 3192 3193 3348
intro 3349
gen 3350
mp 909 3189 3351
intro 3352
imp 208 83
spec 472 1 1125
spec 471 5 3355
mp 3354 3356 1125
mp 190 1125 3357
intro 3358
dne 3359
intro 3360
gen 3361
gen 3362
mp 900 3353 3363
intro 3364
+ 883 0
= 3366 0
spec 886 0 1125
= 3366 1
+ 0 0
add0 0
law 3371
= 3366 1264
mul0 0
law 3374
refl 3366
law 3376
subst 3373 883 0 3375 3377
subst 3369 3370 0 3372 3378
mp 3367 3368 3379
intro 3380
mp 888 1125 3381
= 1246 889
spec 891 0 1125
= 1246 1
= 1 889
refl 889
law 3387
subst 3386 889 51 1306 3388
subst 3385 51 889 3389 1250
mp 3383 3384 3390
intro 3391
mp 893 3382 3392
intro 3393
mp 896 3365 3394
intro 3395
spec 875 1 1125
mp 867 3397 1125
subst 963 5 358 1125 1125
mp 396 3398 3399
intro 3400
intro 3401
intro 3402
gen 3403
gen 3404
mp 882 3396 3405
intro 3406
mp 867 1162 1125
mp 398 1125 1125
intro 3409
intro 3410
mp 400 1172 3411
intro 3412
dne 3413
mp 396 3414 1125
mp 392 3408 3415
intro 3416
intro 3417
gen 3418
mp 876 3407 3419
intro 3420
imp 359 195
+ 848 1
= 3423 17
imp 3424 83
imp 369 3425
imp 3426 83
imp 3427 83
all 3428
imp 3429 83
imp 365 3430
imp 3431 83
imp 3422 3432
imp 3433 83
imp 3434 83
all 3435
spec 310 1 1125
spec 309 358 3437
= 17 863
imp 3439 83
all 3440
imp 3441 83
imp 359 332
= 371 116
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
imp 369 3448
imp 3449 83
imp 365 3450
imp 3451 83
imp 3443 3452
imp 3453 83
imp 3454 83
all 3455
imp 823 83
all 3457
imp 3458 83
spec 353 5 1125
spec 3459 358 3460
= 116 863
imp 3462 83
all 3463
imp 3464 83
= 17 849
spec 3463 5 1125
* 358 17
+ 3468 51
= 1 3469
= 3469 1
imp 359 270
+ 3468 1
= 3473 116
imp 3474 83
imp 369 3475
imp 3476 83
imp 3477 83
all 3478
imp 3479 83
imp 365 3480
imp 3481 83
imp 3472 3482
imp 3483 83
imp 359 269
* 358 116
+ 3486 1
= 3487 131
imp 3488 83
imp 369 3489
imp 3490 83
imp 3491 83
all 3492
imp 3493 83
imp 365 3494
imp 3495 83
imp 3485 3496
imp 3497 83
imp 359 312
= 371 131
imp 3500 83
all 3501
imp 3502 83
imp 3503 83
imp 369 3504
imp 3505 83
imp 365 3506
imp 3507 83
imp 3499 3508
imp 3509 83
imp 3510 3474
imp 3498 3511
= 3473 476
imp 3513 83
imp 369 3514
imp 3515 83
imp 3516 83
all 3517
imp 3518 83
imp 365 3519
imp 3520 83
imp 3472 3521
imp 3522 83
= 1 131
imp 359 3524
= 371 476
imp 3526 83
all 3527
imp 3528 83
imp 3529 83
imp 369 3530
imp 3531 83
imp 365 3532
imp 3533 83
imp 3525 3534
imp 3535 83
= 3423 131
imp 3536 3537
imp 3523 3538
all 3539
= 281 733
imp 3541 83
imp 279 3542
imp 3543 83
imp 3544 83
all 3545
imp 3546 83
imp 275 3547
imp 3548 83
imp 271 3549
imp 3550 83
= 1 476
imp 269 3552
= 315 733
imp 3554 83
all 3555
imp 3556 83
imp 3557 83
imp 254 3558
imp 3559 83
imp 275 3560
imp 3561 83
imp 3553 3562
imp 3563 83
= 255 476
imp 3564 3565
imp 3551 3566
all 3567
all 3568
spec 541 17 1125
spec 3569 358 3570
spec 3540 5 3571
spec 3512 1 3572
mp 3484 3573 1125
mp 3454 3574 1125
= 3469 3473
imp 3510 383
= 116 388
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
all 3577
imp 3582 3583
imp 3583 3582
imp 3585 83
imp 3584 3586
spec 846 17 1125
mp 3584 1125 1125
intro 3589
intro 3590
mp 3587 3588 3591
intro 3592
dne 3593
mp 3582 3594 1125
spec 3577 1 3595
mp 3454 3596 1125
subst 360 1 51 3597 1832
refl 849
law 3599
subst 3576 51 1 3598 3600
subst 3471 3423 17 3575 3601
subst 3470 849 17 3602 3600
mp 3466 3467 3603
intro 3604
mp 3465 1125 3605
intro 3606
gen 3607
mp 3456 3461 3608
intro 3609
dne 3610
mp 3442 1125 3611
intro 3612
gen 3613
mp 3436 3438 3614
intro 3615
dne 3616
intro 3617
mp 868 1125 3618
= 17 388
imp 3620 83
all 3621
imp 3622 83
imp 3623 83
subst 332 5 863 1125 2291
spec 861 1 1125
subst 839 863 5 3625 3626
mp 3624 1125 3627
intro 3628
gen 3629
mp 866 1125 3630
intro 3631
dne 3632
intro 3633
mp 869 3619 3634
intro 3635
gen 3636
mp 873 3421 3637
intro 3638
spec 855 1 1125
imp 860 854
imp 854 860
imp 3642 83
imp 3641 3643
spec 401 863 1125
mp 3641 1125 1125
intro 3646
intro 3647
mp 3644 3645 3648
intro 3649
dne 3650
mp 860 3651 1125
mp 854 3640 3652
intro 3653
gen 3654
mp 862 3639 3655
intro 3656
= 370 3469
imp 3658 83
spec 852 5 1125
spec 3659 1 3660
mp 850 3661 1125
mp 83 1125 3662
intro 3663
gen 3664
mp 852 1125 3665
intro 3666
dne 3667
intro 3668
gen 3669
mp 856 3657 3670
intro 3671
s 3469
+ 3673 1
= 3674 3469
imp 3675 83
all 3676
imp 3677 83
spec 185 849 1125
+ 3469 1
= 3680 3469
imp 3681 83
all 3682
imp 3683 83
+ 3486 51
s 3685
+ 3686 1
= 3687 3685
imp 3688 83
all 3689
imp 3690 83
+ 3685 1
= 3692 5
imp 3693 83
all 3694
imp 3695 83
= 3687 5
imp 3697 83
all 3698
imp 3699 83
imp 3696 3700
imp 3691 3701
* 358 131
+ 3703 51
s 3704
+ 3705 1
= 3706 17
imp 3707 83
all 3708
imp 3709 83
= 3706 5
imp 3711 83
all 3712
imp 3713 83
imp 112 3714
imp 3710 3715
all 3716
s 849
spec 129 3718 1125
spec 3717 849 3719
spec 3702 849 3720
* 358 172
+ 3722 1
= 3723 3469
imp 3724 83
all 3725
imp 3726 83
= 3674 3722
imp 3728 83
all 3729
imp 3730 83
* 358 232
= 3687 3732
imp 3733 83
all 3734
imp 3735 83
+ 3732 1
= 3737 5
imp 3738 83
all 3739
imp 3740 83
imp 3741 3700
imp 3736 3742
* 358 6
spec 3717 3744 3719
spec 3743 849 3745
= 3718 3744
= 3673 1
imp 3748 3700
spec 114 3718 1125
spec 3749 3744 3750
+ 51 3194
+ 51 3752
= 1 3722
= 3722 1
* 1243 1288
+ 51 17
* 1243 3757
= 3758 1
+ 1288 1288
+ 3757 3757
= 3761 1
+ 5 1288
+ 51 3763
+ 17 3757
+ 51 3765
= 3766 220
+ 17 220
+ 51 25
= 3768 3769
+ 116 8
+ 5 117
= 3771 3772
all 3773
spec 34 5 1125
spec 3774 51 3775
spec 3770 5 3776
refl 3764
law 3778
subst 3767 3763 3752 3777 3779
+ 3757 1
= 3781 3769
spec 1292 5 1293
spec 3782 1288 3783
subst 3762 3764 3753 3780 3784
+ 3209 3209
* 51 3757
+ 3787 3787
= 3788 1
+ 1288 3209
+ 3757 3787
= 3791 3781
= 3787 1
+ 889 2511
= 3794 1
+ 51 2511
= 3796 220
refl 3242
law 3798
subst 3797 1320 5 2876 3799
+ 1 2511
= 3794 3801
refl 3239
law 3803
subst 3802 889 51 1306 3804
subst 3795 3242 1288 3800 3805
spec 1318 5 1325
subst 3793 3239 1288 3806 3807
refl 3790
law 3809
subst 3792 3209 1288 3808 3810
+ 1 3787
= 3788 3812
refl 3786
law 3814
subst 3813 3209 1288 3808 3815
subst 3789 3790 3760 3811 3816
spec 1339 1288 1345
subst 3759 3786 3760 3817 3818
subst 3759 3760 3753 3785 3819
* 1243 6
* 1243 172
= 3822 1337
= 172 1
= 25 42
spec 15 5 1125
spec 3825 51 3826
+ 17 51
= 1 3828
= 3828 1
+ 17 0
s 3831
= 3832 197
add0 5
law 3834
refl 2545
law 3836
subst 3833 2544 5 3835 3837
addS 5 0
law 3839
subst 3830 2545 6 3838 3840
refl 2540
law 3842
subst 3829 2540 6 3841 3843
subst 3824 2540 1288 3827 3844
refl 3821
law 3846
subst 3823 6 1288 3845 3847
* 1 172
= 3722 3849
refl 3744
law 3851
subst 3850 358 1243 1259 3852
subst 3755 3821 3756 3848 3853
subst 3755 3756 3753 3820 3854
subst 3754 3744 3753 3855 3852
+ 3752 51
+ 17 17
+ 51 3858
+ 3859 51
= 3860 1
+ 3194 51
+ 51 3862
+ 3858 51
+ 51 3864
= 3865 220
= 3864 1
+ 5 2540
+ 17 3828
= 3869 25
refl 3868
law 3871
subst 3870 2540 1288 3827 3872
+ 3858 1
+ 17 25
= 3874 3875
= 163 3771
all 3877
spec 23 5 1125
spec 3878 5 3879
spec 3876 51 3880
subst 3867 3868 3763 3873 3881
subst 3867 3763 3752 3777 3882
refl 3863
law 3884
subst 3866 3862 3752 3883 3885
+ 3859 1
+ 51 3874
= 3887 3888
spec 1292 3194 1293
spec 3889 51 3890
subst 3861 3863 3753 3886 3891
s 3752
= 1 3860
+ 3752 0
s 3895
+ 3859 0
s 3897
= 3898 197
add0 3752
law 3900
refl 3896
law 3902
subst 3899 3895 3752 3901 3903
addS 3752 0
law 3905
subst 3861 3896 3893 3904 3906
refl 3857
law 3908
subst 3894 3857 3893 3907 3909
= 3673 197
= 3469 1377
= 3468 1
* 1243 5
* 1243 17
= 3915 1
+ 1320 1320
+ 2511 2511
= 3918 1
+ 5 1320
+ 17 2511
= 3921 25
refl 3920
law 3923
subst 3922 1320 5 2876 3924
= 3918 3801
refl 3917
law 3927
subst 3926 1320 5 2876 3928
subst 3919 3920 3194 3925 3929
spec 1339 5 1345
subst 3916 3917 3194 3930 3931
= 3468 1785
refl 848
law 3934
subst 3933 358 1243 1259 3935
subst 3913 3914 3194 3932 3936
subst 3912 848 3194 3937 3600
subst 3471 3862 3752 3883 3938
refl 3718
law 3940
subst 3911 849 3752 3939 3941
subst 3748 3893 3857 3910 3942
subst 3748 3857 3753 3892 3943
subst 3748 3753 3744 3856 3944
mp 3747 3751 3945
mp 3731 3746 3946
= 3423 3469
imp 3948 83
all 3949
imp 3950 83
= 3723 848
imp 3952 83
all 3953
imp 3954 83
= 3737 3468
imp 3956 83
all 3957
imp 3958 83
= 3473 5
imp 3960 83
all 3961
imp 3962 83
imp 3963 3741
imp 3959 3964
* 358 474
+ 3966 1
= 3967 17
imp 3968 83
all 3969
imp 3970 83
= 3967 5
imp 3972 83
all 3973
imp 3974 83
imp 112 3975
imp 3971 3976
all 3977
spec 129 3744 1125
spec 3978 370 3979
spec 3965 849 3980
= 3737 848
imp 3982 83
all 3983
imp 3984 83
imp 1476 3985
imp 1110 3986
= 3473 848
imp 3988 83
all 3989
imp 3990 83
imp 112 3991
imp 1110 3992
all 3993
= 3473 152
imp 3995 83
all 3996
imp 3997 83
imp 112 3998
imp 1691 3999
all 4000
all 4001
spec 161 358 1125
spec 4002 358 4003
spec 3994 6 4004
spec 3987 1 4005
spec 96 358 1125
mp 1110 4006 4007
mp 190 4008 3357
mp 3955 3981 4009
= 848 1
imp 4011 3963
spec 114 370 1125
spec 4012 849 4013
mp 850 4014 1125
mp 3951 4010 4015
mp 3727 3947 4016
mp 3678 3721 4017
spec 96 849 1125
mp 3684 4018 4019
mp 3678 3679 4020
mp 83 1125 4021
intro 4022
s 3468
+ 4024 1
= 4025 3468
imp 4026 83
all 4027
imp 4028 83
spec 185 848 1125
= 3473 3468
imp 4031 83
all 4032
imp 4033 83
s 3486
+ 4035 1
= 4036 3486
imp 4037 83
all 4038
imp 4039 83
= 3487 5
imp 4041 83
all 4042
imp 4043 83
= 4036 5
imp 4045 83
all 4046
imp 4047 83
imp 4044 4048
imp 4040 4049
s 3703
+ 4051 1
= 4052 17
imp 4053 83
all 4054
imp 4055 83
= 4052 5
imp 4057 83
all 4058
imp 4059 83
imp 112 4060
imp 4056 4061
all 4062
s 848
spec 129 4064 1125
spec 4063 848 4065
spec 4050 848 4066
= 3423 3468
imp 4068 83
all 4069
imp 4070 83
= 4025 848
imp 4072 83
all 4073
imp 4074 83
= 4036 3468
imp 4076 83
all 4077
imp 4078 83
imp 3963 4048
imp 4079 4080
spec 4063 370 4065
spec 4081 848 4082
= 4064 370
= 4024 1
imp 4085 4048
spec 114 4064 1125
spec 4086 370 4087
= 1 848
refl 370
law 4090
subst 4089 370 849 1125 4091
subst 3470 849 3752 3939 3600
s 3194
= 1 3864
+ 3194 0
s 4096
+ 3858 0
s 4098
= 4099 197
add0 3194
law 4101
refl 4097
law 4103
subst 4100 4096 3194 4102 4104
addS 3194 0
law 4106
subst 3867 4097 4094 4105 4107
refl 3862
law 4109
subst 4095 3862 4094 4108 4110
= 4024 197
refl 4064
law 4113
subst 4112 848 3194 3937 4114
subst 4085 4094 3862 4111 4115
subst 4085 3862 3752 3883 4116
subst 4085 3752 849 4093 4117
subst 4085 849 370 4092 4118
mp 4084 4088 4119
mp 4075 4083 4120
spec 3994 1 4004
spec 3993 5 4122
mp 1110 4123 4007
mp 208 4124 1125
mp 4071 4121 4125
mp 4029 4067 4126
spec 96 848 1125
mp 4034 4127 4128
mp 4029 4030 4129
mp 83 1125 4130
intro 4131
mp 3354 4023 4132
intro 4133
dne 4134
intro 4135
gen 4136
gen 4137
mp 853 3672 4138
intro 4139
imp 3454 384
spec 386 5 1125
spec 4141 1 4142
mp 382 4143 1125
= 370 17
imp 4145 83
all 4146
imp 4147 83
imp 3623 4148
imp 4148 3623
imp 4150 83
imp 4149 4151
spec 401 5 1125
mp 4150 1125 1125
intro 4154
intro 4155
mp 4152 4153 4156
intro 4157
dne 4158
imp 195 4148
imp 4148 195
imp 4161 83
imp 4160 4162
= 370 116
imp 4164 83
all 4165
imp 4166 83
imp 195 4167
imp 4167 195
imp 4169 83
imp 4168 4170
imp 4171 83
imp 3454 4172
= 70 131
imp 4174 83
all 4175
imp 4176 83
imp 195 4177
imp 4177 195
imp 4179 83
imp 4178 4180
imp 4181 83
imp 823 4182
all 4183
spec 801 5 1125
spec 4184 358 4185
spec 4173 1 4186
mp 382 4187 1125
mp 4160 1125 1125
intro 4189
intro 4190
mp 4163 4188 4191
intro 4192
dne 4193
mp 195 4194 1125
mp 4148 4159 4195
mp 3623 1125 4196
intro 4197
mp 196 4144 4198
intro 4199
gen 4200
intro 4201
mp 842 1125 4202
imp 382 83
all 4204
spec 353 1 1125
spec 352 358 4206
= 0 51
= 220 51
imp 4209 83
all 4210
imp 4211 83
spec 1797 51 1798
spec 230 0 1125
mp 4212 4213 4214
imp 3454 383
spec 4216 1 1125
mp 382 4217 1125
imp 3454 195
all 4219
imp 3623 4220
imp 4220 3623
imp 4222 83
imp 4221 4223
spec 837 5 1125
mp 4221 1125 1125
intro 4226
intro 4227
mp 4224 4225 4228
intro 4229
dne 4230
mp 3623 4231 1125
spec 4219 1 4232
mp 382 4233 1125
subst 360 1 0 4234 1832
subst 1769 1 51 4218 4235
mp 4208 4215 4236
mp 83 1125 4237
intro 4238
gen 4239
mp 4205 4207 4240
intro 4241
dne 4242
intro 4243
intro 4244
mp 843 4203 4245
intro 4246
gen 4247
mp 847 4140 4248
intro 4249
+ 17 848
+ 0 370
= 4251 4252
imp 4253 83
all 4254
imp 4255 83
imp 4256 83
all 4257
imp 4258 83
+ 116 69
+ 0 70
= 4260 4261
imp 4262 83
all 4263
imp 4264 83
imp 4265 83
all 4266
imp 4267 83
imp 349 195
all 4269
imp 224 4270
imp 4268 4271
spec 829 1 1125
spec 828 0 4273
spec 4272 358 4274
imp 396 4259
spec 599 358 1125
spec 4276 1 4277
mp 396 4278 1179
mp 4259 4275 4279
= 1243 358
spec 363 51 1125
mp 4281 4282 1260
intro 4283
mp 365 4280 4284
intro 4285
mp 833 1125 4286
imp 4259 396
spec 445 358 1125
spec 4288 1 4289
+ 116 848
= 4291 4252
imp 4292 83
all 4293
imp 4294 83
imp 4295 83
all 4296
imp 4297 83
+ 131 848
+ 17 370
= 4299 4300
imp 4301 83
all 4302
imp 4303 83
imp 4304 83
all 4305
imp 4306 83
spec 4219 1 1125
mp 382 4308 1125
+ 116 370
= 4251 4310
imp 4311 83
all 4312
imp 4313 83
imp 4314 83
all 4315
imp 4316 83
= 4291 4300
imp 4318 83
all 4319
imp 4320 83
imp 4321 83
all 4322
imp 4323 83
imp 4324 4317
all 4325
spec 469 358 1125
spec 4326 1 4327
spec 4325 5 4328
+ 131 370
= 4251 4330
imp 4331 83
all 4332
imp 4333 83
imp 4334 83
all 4335
imp 4336 83
imp 3454 4337
+ 476 314
= 431 4339
imp 4340 83
all 4341
imp 4342 83
imp 4343 83
all 4344
imp 4345 83
imp 823 4346
all 4347
spec 553 5 1125
spec 4348 358 4349
spec 4338 1 4350
mp 382 4351 1125
mp 4317 4329 4352
subst 4307 1 0 4309 4353
mp 4298 1125 4354
intro 4355
gen 4356
mp 4205 4207 4357
intro 4358
dne 4359
mp 4259 4290 4360
mp 396 3414 4361
intro 4362
mp 834 4287 4363
intro 4364
gen 4365
mp 838 4250 4366
intro 4367
= 173 131
imp 4369 83
all 4370
imp 4371 83
imp 279 108
imp 4372 4373
imp 656 4374
all 4375
spec 646 5 1125
spec 4376 1 4377
spec 644 17 4378
+ 476 152
= 4380 543
imp 4381 83
all 4382
imp 4383 83
imp 4384 83
all 4385
imp 4386 83
+ 733 449
= 448 4388
imp 4389 83
all 4390
imp 4391 83
imp 4392 83
all 4393
imp 4394 83
+ 733 447
= 4396 450
imp 4397 83
all 4398
imp 4399 83
imp 4400 83
all 4401
imp 4402 83
imp 4403 457
imp 4395 4404
+ 131 734
+ 116 736
= 4406 4407
imp 4408 83
all 4409
imp 4410 83
imp 4411 83
all 4412
imp 4413 83
+ 116 734
+ 17 736
= 4415 4416
imp 4417 83
all 4418
imp 4419 83
imp 4420 83
all 4421
imp 4422 83
= 4406 4416
imp 4424 83
all 4425
imp 4426 83
imp 4427 83
all 4428
imp 4429 83
imp 4423 4430
imp 4414 4431
all 4432
all 4433
spec 668 5 1125
spec 4434 1 4435
spec 666 116 4436
spec 4405 17 4437
imp 269 3524
= 315 476
imp 4440 83
all 4441
imp 4442 83
imp 4443 83
imp 254 4444
imp 4445 83
imp 275 4446
imp 4447 83
imp 4439 4448
imp 4449 83
= 458 4388
imp 4451 83
all 4452
imp 4453 83
imp 4454 83
all 4455
imp 4456 83
imp 4450 4457
imp 270 3552
= 338 733
imp 4460 83
all 4461
imp 4462 83
imp 4463 83
imp 337 4464
imp 4465 83
imp 302 4466
imp 4467 83
imp 4459 4468
imp 4469 83
+ 2827 314
= 431 4471
imp 4472 83
all 4473
imp 4474 83
imp 4475 83
all 4476
imp 4477 83
imp 4470 4478
all 4479
spec 553 116 1125
spec 4480 5 4481
spec 4458 1 4482
mp 823 4483 1125
mp 4346 4438 4484
mp 4387 4485 1125
mp 550 4379 4486
mp 820 1125 1125
intro 4488
intro 4489
mp 822 1125 4490
intro 4491
dne 4492
= 220 232
imp 4494 83
all 4495
imp 4496 83
= 220 474
imp 4498 83
all 4499
imp 4500 83
imp 1572 224
imp 4501 4502
spec 1804 172 1805
spec 4503 5 4504
= 2 116
imp 4506 83
all 4507
imp 4508 83
imp 101 230
spec 179 0 1125
spec 4510 17 4511
spec 101 17 1125
mp 4509 4512 4513
mp 4497 4505 4514
mp 1613 4515 1125
mp 302 4493 4516
mp 818 4517 2107
intro 4518
dne 4519
mp 337 4487 4520
mp 1613 4521 1125
intro 4522
gen 4523
intro 4524
intro 4525
gen 4526
gen 4527
gen 4528
mp 830 4368 4529
intro 4530
+ 131 152
= 4532 432
imp 4533 83
all 4534
imp 4535 83
imp 4536 83
all 4537
imp 4538 83
+ 0 449
= 458 4540
imp 4541 83
all 4542
imp 4543 83
imp 4544 83
all 4545
imp 4546 83
imp 4547 420
spec 445 5 1125
spec 4548 17 4549
+ 476 447
= 4551 450
imp 4552 83
all 4553
imp 4554 83
imp 4555 83
all 4556
imp 4557 83
+ 17 567
= 4559 580
imp 4560 83
all 4561
imp 4562 83
imp 4563 83
all 4564
imp 4565 83
imp 656 4566
all 4567
spec 469 5 1125
spec 4568 1 4569
spec 467 17 4570
+ 476 449
= 458 4572
imp 4573 83
all 4574
imp 4575 83
imp 4576 83
all 4577
imp 4578 83
imp 326 4579
imp 270 3524
= 338 476
imp 4582 83
all 4583
imp 4584 83
imp 4585 83
imp 337 4586
imp 4587 83
imp 302 4588
imp 4589 83
imp 4581 4590
imp 4591 83
+ 733 314
= 431 4593
imp 4594 83
all 4595
imp 4596 83
imp 4597 83
all 4598
imp 4599 83
imp 4592 4600
all 4601
spec 553 17 1125
spec 4602 5 4603
spec 4580 1 4604
mp 349 4605 1125
mp 550 4571 4606
subst 4558 1 0 1125 4607
mp 4539 4550 4608
intro 4609
mp 794 1125 4610
imp 269 195
= 315 0
imp 4613 83
all 4614
imp 4615 83
imp 4616 83
imp 254 4617
imp 4618 83
imp 275 4619
imp 4620 83
imp 4612 4621
imp 4622 83
imp 4623 83
all 4624
imp 786 83
all 4626
imp 4627 83
spec 353 0 1125
spec 4628 5 4629
= 116 0
imp 4631 195
= 220 131
imp 4633 83
all 4634
imp 4635 83
+ 449 5
= 4637 0
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
imp 279 4642
imp 4643 83
imp 4636 4644
imp 4645 83
imp 4632 4646
imp 4647 83
imp 4648 195
spec 788 17 1125
spec 4649 1 4650
mp 4623 4651 1125
= 4551 4540
imp 4653 83
all 4654
imp 4655 83
imp 4656 83
all 4657
imp 4658 83
imp 4659 108
imp 108 4659
imp 4661 83
imp 4660 4662
= 17 131
imp 4631 4664
+ 449 116
= 4666 476
imp 4667 83
all 4668
imp 4669 83
imp 4670 83
imp 2230 4671
imp 4672 83
imp 4636 4673
imp 4674 83
imp 4665 4675
imp 4676 83
+ 733 567
+ 0 570
= 4678 4679
imp 4680 83
all 4681
imp 4682 83
imp 4683 83
all 4684
imp 4685 83
imp 4686 518
imp 518 4686
imp 4688 83
imp 4687 4689
imp 4690 83
imp 4648 4691
imp 4677 4692
= 5 476
imp 697 4694
= 708 733
imp 4696 83
all 4697
imp 4698 83
imp 4699 83
imp 707 4700
imp 4701 83
imp 703 4702
imp 4703 83
imp 4695 4704
imp 4705 83
imp 697 195
= 721 0
imp 4708 83
all 4709
imp 4710 83
imp 4711 83
imp 511 4712
imp 4713 83
imp 703 4714
imp 4715 83
imp 4707 4716
imp 4717 83
+ 2827 734
+ 0 736
= 4719 4720
imp 4721 83
all 4722
imp 4723 83
imp 4724 83
all 4725
imp 4726 83
imp 4727 108
imp 108 4727
imp 4729 83
imp 4728 4730
imp 4731 83
imp 4718 4732
imp 4706 4733
all 4734
= 476 0
= 5 733
imp 4736 4737
= 220 733
imp 4739 83
all 4740
imp 4741 83
= 173 733
imp 4743 83
all 4744
imp 4745 83
+ 736 17
= 4747 2827
imp 4748 83
all 4749
imp 4750 83
imp 4751 83
imp 4746 4752
imp 4753 83
imp 4742 4754
imp 4755 83
imp 4738 4756
imp 4757 83
imp 4736 332
= 7 733
imp 4760 83
all 4761
imp 4762 83
+ 736 5
= 4764 116
imp 4765 83
all 4766
imp 4767 83
imp 4768 83
imp 4763 4769
imp 4770 83
imp 4742 4771
imp 4772 83
imp 4759 4773
imp 4774 83
v n8
* 2827 5
+ 4776 4777
* 2827 1
+ 131 4779
= 4778 4780
imp 4781 83
all 4782
imp 4783 83
imp 4784 83
all 4785
imp 4786 83
imp 4787 108
imp 108 4787
imp 4789 83
imp 4788 4790
imp 4791 83
imp 4775 4792
imp 4758 4793
all 4794
all 4795
= 733 0
imp 4797 698
= 220 2827
imp 4799 83
all 4800
imp 4801 83
= 173 2827
imp 4803 83
all 4804
imp 4805 83
+ 4779 17
= 4807 131
imp 4808 83
all 4809
imp 4810 83
imp 4811 83
imp 4806 4812
imp 4813 83
imp 4802 4814
imp 4815 83
imp 4798 4816
imp 4817 83
imp 4797 332
= 7 2827
imp 4820 83
all 4821
imp 4822 83
+ 4779 5
= 4824 116
imp 4825 83
all 4826
imp 4827 83
imp 4828 83
imp 4823 4829
imp 4830 83
imp 4802 4831
imp 4832 83
imp 4819 4833
imp 4834 83
* 4776 5
+ 476 4836
* 4776 1
+ 131 4838
= 4837 4839
imp 4840 83
all 4841
imp 4842 83
imp 4843 83
all 4844
imp 4845 83
imp 4846 108
imp 108 4846
imp 4848 83
imp 4847 4849
imp 4850 83
imp 4835 4851
imp 4818 4852
all 4853
all 4854
all 4855
spec 755 17 1125
spec 4856 116 4857
spec 4796 0 4858
spec 4735 5 4859
spec 4693 1 4860
mp 769 4861 1125
mp 4623 4862 1125
mp 4660 1125 1125
intro 4864
intro 4865
mp 4663 4863 4866
intro 4867
dne 4868
= 314 131
imp 4870 83
all 4871
imp 4872 83
= 449 5
imp 4874 83
all 4875
imp 4876 83
= 4559 4679
imp 4878 83
all 4879
imp 4880 83
imp 4881 83
all 4882
imp 4883 83
imp 4877 4884
spec 599 17 1125
spec 4885 116 4886
mp 4873 4887 1125
mp 4659 4869 4888
subst 518 1 0 4652 4889
mp 270 1125 4890
intro 4891
gen 4892
mp 4625 4630 4893
intro 4894
dne 4895
intro 4896
mp 795 4611 4897
intro 4898
intro 4899
gen 4900
gen 4901
gen 4902
mp 802 4531 4903
intro 4904
= 0 0
imp 270 4906
+ 70 0
= 4908 0
imp 4909 83
all 4910
imp 4911 83
imp 4912 83
imp 302 4913
imp 4914 83
imp 302 4915
imp 4916 83
imp 4907 4917
imp 4918 83
= 758 0
imp 4920 83
all 4921
imp 4922 83
imp 4923 83
imp 641 4924
imp 4925 83
imp 275 4926
imp 4927 83
imp 271 4928
imp 4929 83
imp 4623 108
imp 4930 4931
imp 4631 270
+ 449 17
= 4934 0
imp 4935 83
all 4936
imp 4937 83
imp 4938 83
imp 4372 4939
imp 4940 83
imp 4636 4941
imp 4942 83
imp 4933 4943
imp 4944 83
imp 4648 108
imp 4945 4946
all 4947
all 4932
all 4949
spec 774 0 1125
spec 4950 5 4951
spec 4948 1 4952
spec 4932 0 4953
mp 786 4954 1125
intro 1819
mp 4907 1125 4956
mp 302 1125 1125
* 5 0
+ 4959 0
= 4960 0
spec 4910 0 1125
* 17 0
+ 4963 0
= 4964 1
= 4964 1264
mul0 5
law 4967
refl 4960
law 4969
subst 4966 4959 0 4968 4970
subst 4965 3370 0 3372 4971
mp 4961 4962 4972
intro 4973
mp 4912 4958 4974
intro 4975
intro 4976
mp 4916 4957 4977
intro 4978
mp 4919 4955 4979
intro 4980
gen 4981
gen 4982
mp 789 4905 4983
intro 4984
imp 2230 760
imp 4986 83
= 4934 476
imp 4988 83
all 4989
imp 4990 83
imp 4991 83
imp 4372 4992
imp 4993 83
= 116 17
imp 501 4989
imp 4996 83
imp 4995 83
imp 108 4998
= 475 476
imp 5000 83
all 5001
imp 5002 83
+ 447 116
= 5004 476
imp 5005 83
imp 5003 5006
imp 5007 83
= 1499 733
imp 5009 83
all 5010
imp 5011 83
+ 1950 131
= 5013 733
imp 5014 83
imp 5012 5015
imp 5016 83
+ 567 1
= 5018 733
imp 5019 83
imp 4763 5020
imp 5021 83
= 131 1
imp 5023 83
imp 37 5024
imp 5025 83
imp 5022 5026
imp 5017 5027
= 1517 2827
imp 5029 83
all 5030
imp 5031 83
* 733 116
+ 5033 476
= 5034 2827
imp 5035 83
imp 5032 5036
imp 5037 83
+ 734 1
= 5039 2827
imp 5040 83
imp 4823 5041
imp 5042 83
= 476 1
imp 5044 83
imp 517 5045
imp 5046 83
imp 5043 5047
imp 5038 5048
all 5049
= 497 4776
imp 5051 83
all 5052
imp 5053 83
* 2827 131
+ 5055 17
= 5056 4776
imp 5057 83
imp 5054 5058
imp 5059 83
= 7 4776
imp 5061 83
all 5062
imp 5063 83
+ 4777 1
= 5065 4776
imp 5066 83
imp 5064 5067
imp 5068 83
= 131 5
imp 5070 519
imp 5071 83
imp 5069 5072
imp 5060 5073
all 5074
all 5075
v n9
= 497 5077
imp 5078 83
all 5079
imp 5080 83
* 4776 116
+ 5082 17
= 5083 5077
imp 5084 83
imp 5081 5085
imp 5086 83
= 7 5077
imp 5088 83
all 5089
imp 5090 83
+ 4836 1
= 5092 5077
imp 5093 83
imp 5091 5094
imp 5095 83
imp 5096 521
imp 5087 5097
all 5098
all 5099
all 5100
v n10
= 503 5102
imp 5103 83
imp 501 5104
imp 5105 83
= 512 5102
imp 5107 83
imp 511 5108
imp 5109 83
imp 5110 521
imp 5106 5111
all 5112
all 5113
all 5114
all 5115
spec 528 476 1125
spec 5116 131 5117
spec 5101 5 5118
spec 5076 116 5119
spec 5050 1 5120
spec 5028 17 5121
mp 5008 5122 1125
mp 4997 5123 1125
mp 4995 1125 1125
intro 5125
intro 5126
mp 4999 5124 5127
intro 5128
dne 5129
intro 5130
mp 501 1125 1125
mp 4988 5132 1125
intro 5133
mp 4997 5131 5134
mp 4995 1125 5135
intro 5136
gen 5137
mp 4990 1125 5138
intro 5139
dne 5140
intro 5141
mp 4991 1125 1125
intro 5143
intro 5144
mp 4993 1125 5145
intro 5146
dne 5147
mp 4991 5142 5148
intro 5149
mp 4372 1125 1125
intro 5151
intro 5152
mp 4993 1125 5153
intro 5154
dne 5155
mp 4372 5150 5156
intro 5157
= 5 131
imp 4631 5159
imp 4636 4994
imp 5161 83
imp 5160 5162
mp 5161 1125 1125
intro 5164
intro 5165
mp 5163 1125 5166
intro 5167
dne 5168
= 0 116
imp 5170 83
= 2 131
imp 5172 83
all 5173
imp 5174 83
spec 1772 116 1773
spec 101 116 1125
mp 5175 5176 5177
subst 195 0 116 1125 1819
mp 4631 1125 5179
intro 5180
mp 5171 5178 5181
mp 4636 5169 5182
mp 4994 5158 5183
intro 5184
mp 2230 1125 1125
mp 759 5186 1125
intro 5187
mp 4987 5185 5188
mp 37 1125 5189
intro 5190
gen 5191
mp 761 1125 5192
intro 5193
dne 5194
intro 5195
mp 762 1125 1125
intro 5197
intro 5198
mp 764 1125 5199
intro 5200
dne 5201
mp 762 5196 5202
intro 5203
mp 641 1125 1125
intro 5205
intro 5206
mp 764 1125 5207
intro 5208
dne 5209
mp 641 5204 5210
intro 5211
mp 766 1125 1125
intro 5213
intro 5214
mp 768 1125 5215
intro 5216
dne 5217
imp 1796 83
spec 1772 17 1773
mp 4509 5220 4513
subst 195 0 17 1125 1819
mp 269 1125 5222
intro 5223
mp 5219 5221 5224
mp 275 5218 5225
mp 765 5212 5226
mp 108 1125 5227
intro 5228
mp 313 1125 1125
intro 5230
intro 5231
mp 325 1125 5232
intro 5233
dne 5234
mp 269 5235 1125
subst 360 1 116 5236 1832
mp 757 1125 1125
intro 5238
intro 5239
mp 768 1125 5240
intro 5241
dne 5242
mp 269 5243 1125
subst 518 116 1 5237 5244
mp 108 1125 5245
intro 5246
mp 1777 5229 5247
intro 5248
dne 5249
intro 5250
intro 5251
gen 5252
gen 5253
gen 5254
gen 5255
mp 775 4985 5256
intro 5257
imp 697 83
+ 131 4777
+ 17 4779
= 5260 5261
imp 5262 83
all 5263
imp 5264 83
imp 5265 83
all 5266
imp 5267 83
= 497 733
imp 5269 83
all 5270
imp 5271 83
imp 4763 518
imp 5272 5273
imp 5268 5274
+ 116 4836
+ 17 4838
= 5276 5277
imp 5278 83
all 5279
imp 5280 83
imp 5281 83
all 5282
imp 5283 83
imp 4823 108
imp 4806 5285
imp 5284 5286
all 5287
spec 646 131 1125
spec 5288 5 5289
spec 5275 1 5290
= 735 4416
imp 5292 83
all 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
+ 476 736
= 4415 5299
imp 5300 83
all 5301
imp 5302 83
imp 5303 83
all 5304
imp 5305 83
+ 733 4779
= 5260 5307
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
+ 733 4777
= 5315 5261
imp 5316 83
all 5317
imp 5318 83
imp 5319 83
all 5320
imp 5321 83
imp 5322 5268
imp 5314 5323
+ 116 4838
= 4837 5325
imp 5326 83
all 5327
imp 5328 83
imp 5329 83
all 5330
imp 5331 83
= 4837 5277
imp 5333 83
all 5334
imp 5335 83
imp 5336 83
all 5337
imp 5338 83
imp 5284 5339
imp 5332 5340
all 5341
* 5077 5
+ 131 5343
* 5077 1
+ 116 5345
= 5344 5346
imp 5347 83
all 5348
imp 5349 83
imp 5350 83
all 5351
imp 5352 83
+ 116 5343
+ 17 5345
= 5354 5355
imp 5356 83
all 5357
imp 5358 83
imp 5359 83
all 5360
imp 5361 83
= 5344 5355
imp 5363 83
all 5364
imp 5365 83
imp 5366 83
all 5367
imp 5368 83
imp 5362 5369
imp 5353 5370
all 5371
all 5372
spec 668 131 1125
spec 5373 5 5374
spec 5342 116 5375
spec 5324 1 5376
imp 4736 3524
= 4764 476
imp 5379 83
all 5380
imp 5381 83
imp 5382 83
imp 4763 5383
imp 5384 83
imp 4742 5385
imp 5386 83
imp 5378 5387
imp 5388 83
+ 17 4777
= 5390 5307
imp 5391 83
all 5392
imp 5393 83
imp 5394 83
all 5395
imp 5396 83
imp 5389 5397
spec 4480 131 4481
spec 5398 5 5399
mp 719 5400 1125
mp 5306 5377 5401
+ 476 4779
= 5315 5403
imp 5404 83
all 5405
imp 5406 83
imp 5407 83
all 5408
imp 5409 83
+ 476 4777
= 5411 5261
imp 5412 83
all 5413
imp 5414 83
imp 5415 83
all 5416
imp 5417 83
imp 5418 5322
imp 5410 5419
+ 2827 4836
= 5421 5325
imp 5422 83
all 5423
imp 5424 83
imp 5425 83
all 5426
imp 5427 83
= 5421 5277
imp 5429 83
all 5430
imp 5431 83
imp 5432 83
all 5433
imp 5434 83
imp 5284 5435
imp 5428 5436
all 5437
spec 5373 116 5374
spec 5438 17 5439
spec 5420 1 5440
mp 744 5441 1125
+ 17 734
= 5443 737
imp 5444 83
all 5445
imp 5446 83
imp 5447 83
all 5448
imp 5449 83
+ 116 4777
= 5451 5261
imp 5452 83
all 5453
imp 5454 83
imp 5455 83
all 5456
imp 5457 83
+ 116 4779
= 5390 5459
imp 5460 83
all 5461
imp 5462 83
imp 5463 83
all 5464
imp 5465 83
imp 5458 5466
+ 17 4836
= 5468 5325
imp 5469 83
all 5470
imp 5471 83
imp 5472 83
all 5473
imp 5474 83
imp 5284 5475
all 5476
spec 469 131 1125
spec 5477 1 5478
spec 5467 17 5479
imp 4736 312
= 4764 131
imp 5482 83
all 5483
imp 5484 83
imp 5485 83
imp 4763 5486
imp 5487 83
imp 4742 5488
imp 5489 83
imp 5481 5490
imp 5491 83
= 5390 5403
imp 5493 83
all 5494
imp 5495 83
imp 5496 83
all 5497
imp 5498 83
imp 5492 5499
spec 4602 131 4603
spec 5500 1 5501
mp 732 5502 1125
mp 5450 5480 5503
mp 4430 5442 5504
mp 5298 5402 5505
mp 4423 5291 5506
mp 716 1125 1125
intro 5508
intro 5509
mp 718 1125 5510
intro 5511
dne 5512
= 0 131
imp 5514 83
= 2 476
imp 5516 83
all 5517
imp 5518 83
spec 1772 131 1773
spec 101 131 1125
mp 5519 5520 5521
subst 195 0 131 1125 1819
mp 697 1125 5523
intro 5524
mp 5515 5522 5525
mp 703 5513 5526
mp 707 1125 1125
intro 5528
intro 5529
mp 714 5527 5530
intro 5531
dne 5532
mp 707 5507 5533
mp 729 1125 1125
intro 5535
intro 5536
mp 731 1125 5537
intro 5538
dne 5539
mp 703 5540 5526
mp 511 1125 1125
intro 5542
intro 5543
mp 727 5541 5544
intro 5545
dne 5546
mp 511 5534 5547
mp 108 1125 5548
intro 5549
mp 720 1125 1125
intro 5551
intro 5552
mp 731 1125 5553
intro 5554
dne 5555
mp 697 5556 1125
subst 360 1 17 5557 1832
+ 476 680
+ 131 48
= 5559 5560
imp 5561 83
all 5562
imp 5563 83
imp 5564 83
all 5565
imp 5566 83
imp 5567 4995
imp 4995 5567
imp 5569 83
imp 5568 5570
+ 733 680
= 5572 682
imp 5573 83
all 5574
imp 5575 83
imp 5576 83
all 5577
imp 5578 83
imp 5579 5023
imp 5023 5579
imp 5581 83
imp 5580 5582
imp 5583 83
spec 695 116 1125
spec 5584 17 5585
mp 5568 1125 1125
intro 5587
intro 5588
mp 5571 5586 5589
intro 5590
dne 5591
+ 733 69
+ 476 70
= 5593 5594
imp 5595 83
all 5596
imp 5597 83
imp 5598 83
all 5599
imp 5600 83
subst 5601 131 0 1125 1125
mp 5567 5592 5602
subst 5023 17 1 5558 5603
mp 699 1125 1125
intro 5605
intro 5606
mp 718 1125 5607
intro 5608
dne 5609
mp 697 5610 1125
subst 518 116 1 5604 5611
mp 108 1125 5612
intro 5613
mp 5259 5550 5614
intro 5615
dne 5616
intro 5617
mp 745 1125 5618
= 4415 737
imp 5620 83
all 5621
imp 5622 83
imp 5623 83
all 5624
imp 5625 83
= 735 4407
imp 5627 83
all 5628
imp 5629 83
imp 5630 83
all 5631
imp 5632 83
= 5315 4780
imp 5634 83
all 5635
imp 5636 83
imp 5637 83
all 5638
imp 5639 83
imp 5268 5322
imp 5640 5641
spec 5438 5 5439
spec 5642 17 5643
= 5390 4780
imp 5645 83
all 5646
imp 5647 83
imp 5648 83
all 5649
imp 5650 83
imp 5268 5651
spec 5477 5 5478
spec 5652 116 5653
mp 5306 5654 5401
mp 5633 5644 5655
subst 332 5 1 1125 2291
subst 5499 1 5 5657 5503
mp 5626 5656 5658
intro 5659
mp 746 5619 5660
intro 5661
intro 5662
intro 5663
gen 5664
gen 5665
gen 5666
gen 5667
gen 5668
mp 756 5258 5669
intro 5670
* 0 17
+ 131 5672
= 5673 1
= 681 1
add0 17
law 5676
= 681 117
refl 682
law 5679
subst 5678 48 0 2371 5680
subst 5675 3831 17 5677 5681
subst 5674 682 17 5682 1125
= 1 5673
= 5673 132
spec 49 5 1125
refl 681
law 5687
subst 5685 680 0 5686 5688
subst 5674 2897 116 2903 5689
subst 5684 681 116 5690 5688
subst 5023 681 17 5683 5691
mp 4995 1125 5692
intro 5693
gen 5694
mp 685 1125 5695
intro 5696
dne 5697
mp 37 1125 5698
intro 5699
gen 5700
mp 688 1125 5701
intro 5702
dne 5703
intro 5704
mp 690 1125 5705
+ 131 680
= 5707 682
imp 5708 83
all 5709
imp 5710 83
imp 5711 83
all 5712
imp 5713 83
+ 17 680
= 5715 682
imp 5716 83
all 5717
imp 5718 83
imp 5719 83
all 5720
imp 5721 83
spec 678 0 1125
spec 5722 5 5723
subst 5714 5 1 1125 5724
intro 5725
mp 691 5706 5726
intro 5727
gen 5728
gen 5729
mp 696 5671 5730
intro 5731
+ 5 4963
+ 5 70
= 5733 5734
imp 5735 83
all 5736
imp 5737 83
spec 675 0 1125
+ 1 4959
= 5740 5740
spec 5736 0 1125
refl 5740
law 5743
mp 5741 5742 5744
intro 5745
mp 5738 5739 5746
intro 5747
gen 5748
gen 5749
mp 679 5732 5750
intro 5751
= 5411 4780
imp 5753 83
all 5754
imp 5755 83
imp 5756 83
all 5757
+ 476 4838
= 5421 5759
imp 5760 83
all 5761
imp 5762 83
imp 5763 83
all 5764
imp 5765 83
+ 4776 5343
+ 733 5345
= 5767 5768
imp 5769 83
all 5770
imp 5771 83
imp 5772 83
all 5773
imp 5774 83
* 4776 137
+ 2827 5776
= 5777 5759
imp 5778 83
all 5779
imp 5780 83
spec 5773 139 1125
* 2827 139
+ 733 5783
* 2827 25
+ 131 5785
= 5784 5786
spec 5779 25 1125
= 5777 1
* 2827 116
+ 733 5790
+ 5791 4777
* 4776 131
+ 2827 5793
* 4776 17
+ 5794 5795
= 5796 1
* 2827 17
+ 476 5798
+ 5799 4777
+ 733 5082
+ 5801 5795
= 5802 1
+ 5411 5798
+ 733 5795
+ 5805 5082
= 5806 1
+ 4780 5798
+ 4837 5082
= 5809 1
* 1 2827
* 17 2827
+ 5812 131
+ 5811 5813
* 4776 139
+ 476 5815
= 1 5816
= 5816 1
+ 5811 5812
+ 131 5819
* 5 4776
* 116 4776
+ 5821 5822
+ 476 5823
= 5824 1
+ 131 5812
+ 5811 5826
+ 476 5822
+ 5821 5828
+ 5821 1
= 5829 5830
+ 1 476
= 1945 5832
spec 15 131 1125
spec 5833 5812 5834
refl 5827
law 5836
subst 5831 5826 5813 5835 5837
+ 476 5830
+ 5821 1945
= 5839 5840
+ 733 8
+ 5 2063
= 5842 5843
all 5844
spec 34 131 1125
spec 5845 5811 5846
spec 5841 5812 5847
subst 5825 5827 5814 5838 5848
= 5816 1945
= 5815 1
* 2827 42
* 4776 628
= 5853 1
+ 4779 5798
+ 4836 5082
= 5856 1
+ 5811 5798
+ 5821 5082
= 5859 5830
* 1 4776
= 4838 5861
spec 66 2827 1125
spec 5862 17 5863
refl 5858
law 5865
subst 5860 5798 5812 5864 5866
+ 1 5082
= 5856 5868
spec 5862 1 5863
refl 5855
law 5871
subst 5869 4779 5811 5870 5872
subst 5857 5858 5819 5867 5873
* 4776 8
+ 4836 4838
= 5875 5876
* 5077 8
+ 5343 5345
= 5878 5879
all 5880
spec 74 2827 1125
spec 5881 1 5882
spec 5877 17 5883
subst 5854 5855 5819 5874 5884
= 5815 4838
+ 1 116
= 117 5887
spec 15 17 1125
spec 5888 1 5889
refl 5785
law 5891
subst 5886 25 42 5890 5892
subst 5851 5852 5819 5885 5893
refl 5786
law 5895
subst 5850 5785 5819 5894 5896
subst 5818 5820 5814 5849 5897
subst 5817 5786 5814 5898 5896
+ 5811 131
+ 5900 5812
+ 5821 476
+ 5902 5822
= 5903 1
+ 5902 1
= 5905 5840
* 17 5077
+ 5907 5
+ 5908 1
+ 5907 8
= 5909 5910
all 5911
spec 23 5811 1125
spec 5912 131 5913
spec 5906 5812 5914
subst 5904 5827 5814 5838 5915
+ 5900 5798
+ 5902 5082
= 5918 5905
refl 5917
law 5920
subst 5919 5798 5812 5864 5921
= 5809 5868
= 4837 1
+ 131 5811
spec 5833 5811 5834
= 4837 1945
refl 4780
law 5928
subst 5927 4779 5811 5870 5929
subst 5924 5925 5900 5926 5930
refl 5808
law 5932
subst 5923 4780 5900 5931 5933
subst 5810 5917 5901 5922 5934
subst 5810 5901 5814 5916 5935
subst 5810 5814 5786 5899 5936
= 5806 5868
refl 5804
law 5939
subst 5938 5411 4780 1125 5940
subst 5807 5808 5786 5937 5941
* 5 2827
+ 5812 476
+ 5943 5944
= 1 5806
+ 5943 476
+ 5947 5812
* 17 4776
+ 5949 733
+ 5950 5822
= 5951 1
+ 476 5812
+ 5943 5953
+ 733 5822
+ 5949 5955
+ 5949 1
= 5956 5957
+ 1 733
= 2063 5959
spec 15 476 1125
spec 5960 5812 5961
refl 5954
law 5963
subst 5958 5953 5944 5962 5964
+ 5950 1
+ 5949 2063
= 5966 5967
* 116 5077
+ 5969 5
+ 5970 1
+ 5969 8
= 5971 5972
all 5973
spec 23 5943 1125
spec 5974 476 5975
spec 5968 5812 5976
subst 5952 5954 5945 5965 5977
+ 5947 5798
+ 5950 5082
= 5980 5966
refl 5979
law 5982
subst 5981 5798 5812 5864 5983
= 5805 1
+ 476 5943
spec 5960 5943 5961
= 5805 2063
spec 5862 5 5863
refl 5411
law 5990
subst 5988 4777 5943 5989 5991
subst 5985 5986 5947 5987 5992
subst 5938 5411 5947 5993 5940
subst 5807 5979 5948 5984 5994
subst 5807 5948 5945 5978 5995
subst 5946 5804 5945 5996 5940
+ 5944 5943
+ 5822 733
+ 5999 5949
= 6000 1
+ 5812 5947
+ 5822 5957
+ 5822 1
+ 5949 6004
= 6003 6005
* 131 5077
+ 6007 8
+ 6007 1
+ 5 6009
= 6008 6010
all 6011
spec 34 5812 1125
spec 6012 5943 6013
spec 6006 476 6014
+ 5812 5986
+ 733 5949
+ 5822 6017
= 6018 6004
refl 6016
law 6020
subst 6019 5986 5947 5987 6021
+ 5999 1
+ 5822 2063
= 6023 6024
+ 6007 5
+ 6026 1
= 6027 6008
all 6028
spec 23 5812 1125
spec 6029 476 6030
spec 6025 5943 6031
subst 6001 6016 6002 6022 6032
subst 6001 6002 5945 6015 6033
+ 5944 4777
+ 5999 5795
= 6036 6023
refl 6035
law 6038
subst 6037 4777 5943 5989 6039
+ 1 5795
= 5802 6041
= 5801 1
= 5801 2063
refl 5799
law 6045
subst 6044 5798 5812 5864 6046
subst 6043 5953 5944 5962 6047
refl 5800
law 6049
subst 6042 5799 5944 6048 6050
subst 5803 6035 5998 6040 6051
subst 5803 5998 5945 6034 6052
subst 5803 5945 5804 5997 6053
subst 5803 5804 5786 5942 6054
= 5796 6041
refl 5792
law 6057
subst 6056 5791 5799 1125 6058
subst 5797 5800 5786 6055 6059
* 116 2827
+ 6061 733
+ 5943 6062
= 1 5796
+ 6062 5943
* 131 4776
+ 6066 2827
+ 6067 5949
= 6068 1
+ 5943 733
+ 6061 6070
+ 6066 5957
+ 6066 1
+ 5949 6073
= 6072 6074
* 476 5077
+ 6076 8
+ 6076 1
+ 5 6078
= 6077 6079
all 6080
spec 34 6061 1125
spec 6081 5943 6082
spec 6075 733 6083
+ 733 5943
+ 6061 6085
+ 2827 5949
+ 6066 6087
= 6088 6073
+ 2827 1
+ 1 2827
= 6090 6091
spec 15 733 1125
spec 6092 5943 6093
refl 6086
law 6095
subst 6089 6085 6070 6094 6096
+ 6067 1
+ 6066 6090
= 6098 6099
+ 6076 5
+ 6101 1
= 6102 6077
all 6103
spec 23 6061 1125
spec 6104 733 6105
spec 6100 5943 6106
subst 6069 6086 6071 6097 6107
subst 6069 6071 6063 6084 6108
+ 6062 4777
+ 6067 5795
= 6111 6098
refl 6110
law 6113
subst 6112 4777 5943 5989 6114
= 5794 1
+ 733 6061
spec 6092 6061 6093
= 5794 6090
spec 5862 116 5863
refl 5791
law 6121
subst 6119 5790 6061 6120 6122
subst 6116 6117 6062 6118 6123
subst 6056 5791 6062 6124 6058
subst 5797 6110 6065 6115 6125
subst 5797 6065 6063 6109 6126
subst 6064 5792 6063 6127 6058
+ 5943 6061
+ 733 6129
+ 5949 6066
+ 2827 6131
= 6132 1
+ 5943 6117
+ 2827 6066
+ 5949 6135
= 6136 5957
refl 6134
law 6138
subst 6137 6117 6062 6118 6139
+ 2827 5957
+ 5949 6090
= 6141 6142
+ 4776 8
+ 4776 1
+ 5 6145
= 6144 6146
all 6147
spec 34 733 1125
spec 6148 5943 6149
spec 6143 6061 6150
subst 6133 6134 6063 6140 6151
= 5777 6090
= 5776 1
* 2827 628
* 4776 566
= 6156 1
+ 4777 5790
+ 5795 5793
= 6159 1
+ 5943 5790
+ 5949 5793
= 6162 5957
refl 6161
law 6164
subst 6163 5790 6061 6120 6165
+ 1 5793
= 6159 6167
refl 6158
law 6169
subst 6168 4777 5943 5989 6170
subst 6160 6161 6129 6166 6171
* 4776 25
+ 5795 4838
= 6173 6174
spec 5881 5 5882
spec 6175 116 6176
subst 6157 6158 6129 6172 6177
= 5776 4838
spec 2891 5 2892
refl 5783
law 6181
subst 6179 139 628 6180 6182
subst 6154 6155 6129 6178 6183
refl 5784
law 6185
subst 6153 5783 6129 6184 6186
subst 5789 6130 6063 6152 6187
subst 5789 6063 5792 6128 6188
subst 5789 5792 5786 6060 6189
mp 5787 5788 6190
intro 6191
mp 5781 5782 6192
intro 6193
mp 5775 1125 6194
intro 6195
gen 6196
mp 5755 1125 6197
intro 6198
dne 6199
mp 5766 1125 6200
intro 6201
gen 6202
mp 5758 1125 6203
intro 6204
dne 6205
mp 5640 1125 6206
intro 6207
gen 6208
mp 583 1125 6209
intro 6210
dne 6211
mp 5633 1125 6212
intro 6213
gen 6214
mp 586 1125 6215
intro 6216
dne 6217
intro 6218
intro 6219
gen 6220
gen 6221
gen 6222
gen 6223
mp 669 5752 6224
intro 6225
imp 1463 518
imp 125 6227
spec 218 5 1125
spec 6228 1 6229
+ 5 131
= 497 6231
imp 6232 83
all 6233
imp 6234 83
imp 6235 125
imp 663 6236
+ 5 476
= 173 6238
imp 6239 83
all 6240
imp 6241 83
imp 6242 112
imp 4423 6243
all 6244
spec 636 17 1125
spec 6245 5 6246
spec 6237 1 6247
mp 457 6248 1125
= 117 628
imp 6250 83
all 6251
imp 6252 83
imp 1968 1476
imp 2230 6254
spec 1713 17 1714
spec 6255 42 6256
mp 641 6257 1125
spec 6251 1 1125
mp 3825 6259 5890
intro 6260
mp 6253 6258 6261
mp 632 6249 6262
mp 112 6230 6263
= 7 569
imp 6265 83
all 6266
imp 6267 83
= 173 6231
imp 6269 83
all 6270
imp 6271 83
imp 6272 112
imp 656 6273
spec 6245 1 6246
spec 6274 5 6275
+ 131 570
= 4559 6277
imp 6278 83
all 6279
imp 6280 83
imp 6281 83
all 6282
imp 6283 83
imp 663 6284
= 5443 4407
imp 6286 83
all 6287
imp 6288 83
imp 6289 83
all 6290
imp 6291 83
imp 4423 6292
all 6293
spec 469 17 1125
spec 6294 5 6295
spec 6285 1 6296
mp 457 6297 1125
mp 466 6276 6298
= 117 569
imp 6300 83
all 6301
imp 6302 83
imp 1968 190
imp 4372 6304
+ 5 17
spec 2526 17 2528
spec 6305 6306 6307
mp 254 6308 1125
= 18 6306
spec 6301 5 1125
spec 5888 5 5889
mp 6310 6311 6312
intro 6313
mp 6303 6309 6314
mp 6268 6299 6315
mp 208 6264 6316
intro 6317
intro 6318
intro 6319
gen 6320
gen 6321
gen 6322
mp 647 6226 6323
intro 6324
+ 628 1
= 6326 17
imp 6327 83
all 6328
imp 6329 83
= 497 566
imp 6331 83
all 6332
imp 6333 83
+ 566 1
= 6335 5
imp 6336 83
all 6337
imp 6338 83
imp 6339 1476
imp 6334 6340
spec 1713 42 1714
spec 6341 5 6342
mp 632 6343 1125
imp 190 6339
imp 656 6345
+ 17 476
+ 6347 1
= 6348 5
imp 6349 83
all 6350
imp 6351 83
imp 190 6352
imp 4423 6353
all 6354
spec 626 17 1125
spec 6355 1 6356
spec 6346 5 6357
mp 466 6358 6298
mp 204 2435 1125
mp 337 6359 6360
mp 6330 6344 6361
mp 2439 2440 6362
intro 6363
dne 6364
intro 6365
intro 6366
gen 6367
gen 6368
gen 6369
mp 637 6325 6370
intro 6371
= 117 232
imp 6373 83
all 6374
imp 6375 83
imp 1476 125
imp 6376 6377
= 132 17
imp 6379 83
all 6380
imp 6381 83
imp 112 1968
imp 6382 6383
all 6384
spec 129 5 1125
spec 6385 6 6386
spec 6378 1 6387
mp 3151 6388 3165
mp 190 6389 1125
+ 116 131
+ 6391 1
= 6392 17
imp 6393 83
all 6394
imp 6395 83
= 163 17
imp 6397 83
all 6398
imp 6399 83
= 6392 139
imp 6401 83
all 6402
imp 6403 83
+ 131 476
+ 6405 1
= 6406 137
imp 6407 83
all 6408
imp 6409 83
= 138 5
imp 6411 83
all 6412
imp 6413 83
= 6406 5
imp 6415 83
all 6416
imp 6417 83
imp 6414 6418
imp 6410 6419
+ 476 733
+ 6421 1
= 6422 17
imp 6423 83
all 6424
imp 6425 83
= 6422 5
imp 6427 83
all 6428
imp 6429 83
imp 112 6430
imp 6426 6431
all 6432
spec 129 569 1125
spec 6433 25 6434
spec 6420 5 6435
= 1945 5
imp 6437 83
all 6438
imp 6439 83
+ 131 5
= 6406 6441
imp 6442 83
all 6443
imp 6444 83
imp 6440 6445
imp 2045 6446
+ 476 17
+ 6448 1
+ 476 5
= 6449 6450
imp 6451 83
all 6452
imp 6453 83
imp 112 6454
imp 2055 6455
all 6456
+ 733 17
+ 6458 1
= 6459 139
imp 6460 83
all 6461
imp 6462 83
imp 112 6463
imp 2067 6464
all 6465
all 6466
spec 148 17 1125
spec 6467 17 6468
spec 6457 116 6469
spec 6447 1 6470
mp 2041 6471 2082
= 570 5
imp 6473 83
all 6474
imp 6475 83
imp 196 6440
imp 6476 6477
spec 564 116 1125
spec 6478 1 6479
+ 137 570
= 579 6481
imp 6482 83
all 6483
imp 6484 83
imp 6485 83
all 6486
imp 6487 83
imp 6488 4877
imp 4877 6488
imp 6490 83
imp 6489 6491
+ 6448 736
= 735 6493
imp 6494 83
all 6495
imp 6496 83
imp 6497 83
all 6498
imp 6499 83
imp 6500 6476
imp 6476 6500
imp 6502 83
imp 6501 6503
imp 6504 83
+ 601 4779
= 5451 6506
imp 6507 83
all 6508
imp 6509 83
imp 6510 83
all 6511
imp 6512 83
= 736 5
imp 6514 83
all 6515
imp 6516 83
imp 6513 6517
imp 6517 6513
imp 6519 83
imp 6518 6520
imp 6521 83
all 6522
spec 616 116 1125
spec 6523 17 6524
spec 6505 1 6525
mp 6489 1125 1125
intro 6527
intro 6528
mp 6492 6526 6529
intro 6530
dne 6531
= 1 139
refl 25
law 6534
subst 6533 25 5 1125 6535
subst 5298 5 25 6536 1125
mp 6488 6532 6537
mp 4877 6480 6538
mp 196 6539 1125
mp 1968 6472 6540
mp 6404 6436 6541
= 139 1
imp 6543 6414
spec 114 25 1125
spec 6544 5 6545
mp 109 6546 1125
mp 6400 6542 6547
intro 6548
= 116 1
imp 6550 83
imp 1572 6551
spec 193 17 1125
spec 6552 5 6553
mp 1613 6554 1125
= 2897 1
= 2897 117
subst 360 1 0 1125 1832
refl 3831
law 6559
subst 6557 0 1 6558 6560
subst 6556 25 5 1125 6561
= 1 2897
subst 6563 3831 17 5677 6560
subst 6550 3831 5 6562 6564
mp 37 6555 6565
intro 6566
mp 196 6549 6567
mp 6396 1125 6568
intro 6569
gen 6570
mp 111 6390 6571
intro 6572
dne 6573
intro 6574
intro 6575
gen 6576
gen 6577
gen 6578
mp 627 6372 6579
intro 6580
imp 4884 4877
spec 445 17 1125
spec 6582 1 6583
+ 601 447
+ 2897 449
= 6585 6586
imp 6587 83
all 6588
imp 6589 83
imp 6590 83
all 6591
imp 6592 83
+ 569 567
+ 3831 570
= 6594 6595
imp 6596 83
all 6597
imp 6598 83
imp 6599 83
all 6600
imp 6601 83
= 648 4679
imp 6603 83
all 6604
imp 6605 83
imp 6606 83
all 6607
imp 6608 83
imp 6602 6609
+ 566 734
+ 569 736
= 6611 6612
imp 6613 83
all 6614
imp 6615 83
imp 6616 83
all 6617
imp 6618 83
imp 6619 4414
all 6620
+ 566 4777
+ 569 4779
= 6622 6623
imp 6624 83
all 6625
imp 6626 83
imp 6627 83
all 6628
imp 6629 83
= 5260 5459
imp 6631 83
all 6632
imp 6633 83
imp 6634 83
all 6635
imp 6636 83
imp 6630 6637
all 6638
all 6639
spec 591 17 1125
spec 6640 1 6641
spec 6621 0 6642
spec 6610 5 6643
+ 131 116
+ 6645 567
= 6646 649
imp 6647 83
all 6648
imp 6649 83
imp 6650 83
all 6651
imp 6652 83
= 1 3831
refl 2544
law 6655
subst 6654 2544 5 3835 6656
refl 8
law 6658
spec 6285 8 6296
mp 609 6660 1125
subst 6284 8 8 6659 6661
subst 6653 5 2544 6657 6662
mp 6593 6644 6663
mp 4547 6584 6664
intro 6665
mp 610 1125 6666
= 6585 459
imp 6668 83
all 6669
imp 6670 83
imp 6671 83
all 6672
imp 6673 83
+ 6645 570
= 4559 6675
imp 6676 83
all 6677
imp 6678 83
imp 6679 83
all 6680
imp 6681 83
imp 6653 6682
spec 6294 8 6295
spec 6683 5 6684
+ 2899 570
= 4559 6686
imp 6687 83
all 6688
imp 6689 83
imp 6690 83
all 6691
imp 6692 83
imp 6609 6602
imp 4414 6619
all 6695
imp 6637 6630
all 6697
all 6698
spec 596 17 1125
spec 6699 1 6700
spec 6696 0 6701
spec 6694 5 6702
spec 4885 1 4886
mp 420 6704 1125
mp 4547 6703 6705
subst 6693 8 8 6659 6706
subst 6653 2544 5 3835 6707
mp 6674 6685 6708
intro 6709
mp 611 6667 6710
intro 6711
gen 6712
gen 6713
gen 6714
mp 617 6581 6715
intro 6716
= 448 4540
imp 6718 83
all 6719
imp 6720 83
imp 6721 83
all 6722
imp 6723 83
* 116 0
+ 17 6725
= 6726 432
imp 6727 83
all 6728
imp 6729 83
spec 6722 0 1125
= 5733 4261
spec 6728 1 1125
= 6726 1
= 152 1
+ 0 152
= 1 6736
= 6736 1
+ 0 1785
spec 3 1785 1125
= 6736 2
* 1 116
= 314 6742
spec 66 17 1125
spec 6743 1 6744
refl 4261
law 6746
subst 6741 70 1785 6745 6747
subst 6738 6739 1785 6740 6748
subst 6737 4261 1785 6749 6747
subst 6735 1785 4261 6750 6745
= 1 152
refl 70
law 6753
subst 6752 70 5 1125 6754
subst 518 70 4261 6751 6755
= 6726 25
mul0 17
law 6758
refl 5733
law 6760
subst 6757 4963 0 6759 6761
subst 6734 2544 5 3835 6762
subst 6734 5 4261 6756 6763
mp 6732 6733 6764
intro 6765
mp 6730 6731 6766
intro 6767
mp 6724 1125 6768
intro 6769
gen 6770
mp 442 1125 6771
intro 6772
dne 6773
intro 6774
gen 6775
gen 6776
mp 600 6717 6777
intro 6778
+ 116 476
+ 6780 734
+ 6391 736
= 6781 6782
imp 6783 83
all 6784
imp 6785 83
imp 6786 83
all 6787
imp 6788 83
+ 131 733
+ 6790 4777
+ 6405 4779
= 6791 6792
imp 6793 83
all 6794
imp 6795 83
imp 6796 83
all 6797
imp 6798 83
+ 6780 2068
= 6800 6782
imp 6801 83
all 6802
imp 6803 83
spec 6797 5 1125
spec 6802 1 1125
= 6800 1
+ 17 579
+ 476 2068
+ 116 6809
= 6810 1
+ 17 580
+ 116 4406
= 6813 1
* 1 476
+ 6815 569
+ 6391 734
= 1 6817
= 6817 1
+ 569 6815
* 5 733
+ 6391 6821
= 6822 1
+ 6815 116
+ 17 6824
+ 6821 1
+ 116 6826
+ 6821 117
= 6827 6828
+ 131 8
+ 5 132
= 6830 6831
all 6832
spec 34 17 1125
spec 6833 6815 6834
spec 6829 116 6835
+ 116 6815
+ 17 6837
+ 131 6821
+ 116 6839
= 6840 117
spec 2891 6815 2892
refl 6838
law 6843
subst 6841 6837 6824 6842 6844
+ 116 132
= 6392 6846
+ 6441 1
= 6848 6830
all 6849
spec 23 17 1125
spec 6850 116 6851
spec 6847 6815 6852
subst 6823 6838 6825 6845 6853
subst 6823 6825 6816 6836 6854
= 6817 6392
* 1 733
= 736 6857
spec 66 476 1125
spec 6858 1 6859
refl 571
law 6861
subst 6856 570 6815 6860 6862
subst 6819 6820 6816 6855 6863
subst 6818 571 6816 6864 6862
= 6813 117
= 4406 1
= 4406 132
refl 580
law 6869
subst 6868 570 6815 6860 6870
subst 6867 6837 6824 6842 6871
refl 6812
law 6873
subst 6866 580 6824 6872 6874
subst 6814 6825 6816 6836 6875
subst 6814 6816 571 6865 6876
= 6810 117
refl 6808
law 6879
subst 6878 579 580 1125 6880
subst 6811 6812 571 6877 6881
* 5 476
+ 6883 566
= 1 6810
+ 6883 131
+ 17 6886
* 17 733
+ 6888 1
+ 116 6889
+ 6888 117
= 6890 6891
spec 6833 6883 6834
spec 6892 131 6893
= 6809 1
+ 131 6883
spec 5833 6883 5834
= 6809 1945
spec 6858 5 6859
refl 579
law 6900
subst 6898 567 6883 6899 6901
subst 6895 6896 6886 6897 6902
subst 6878 579 6886 6903 6880
subst 6811 6887 6884 6894 6904
subst 6885 6808 6884 6905 6880
+ 566 6883
+ 6780 6888
= 6908 1
+ 17 6896
+ 476 6888
+ 116 6911
= 6912 117
refl 6910
law 6914
subst 6913 6896 6886 6897 6915
+ 6780 1
+ 116 1945
= 6917 6918
spec 6850 131 6851
spec 6919 6883 6920
subst 6909 6910 6887 6916 6921
subst 6909 6887 6884 6894 6922
= 6800 6917
refl 568
law 6925
subst 6924 567 6883 6899 6926
subst 6807 6907 6884 6923 6927
subst 6807 6884 6808 6906 6928
subst 6807 6808 571 6882 6929
mp 572 6806 6930
intro 6931
mp 6804 6805 6932
intro 6933
mp 6799 1125 6934
intro 6935
gen 6936
mp 583 1125 6937
intro 6938
dne 6939
mp 6789 1125 6940
intro 6941
gen 6942
mp 586 1125 6943
intro 6944
dne 6945
intro 6946
gen 6947
gen 6948
gen 6949
gen 6950
mp 597 6779 6951
intro 6952
= 6809 737
imp 6954 83
all 6955
imp 6956 83
spec 5408 5 1125
spec 6955 1 1125
= 6808 6812
+ 1 6809
+ 1 4406
= 6961 6962
= 6809 4406
imp 6963 6964
+ 1 5791
= 6966 13
= 5791 5
imp 6967 6968
all 6969
spec 46 579 1125
spec 6970 580 6971
spec 6965 17 6972
= 1 6813
subst 6974 6812 6816 6876 6874
subst 6819 6816 6812 6975 6864
subst 6807 571 6812 6976 1125
= 1 6800
subst 6978 568 6884 6928 6926
subst 6811 6884 568 6979 6905
subst 6811 568 6812 6977 6980
mp 6960 6973 6981
mp 581 6959 6982
intro 6983
mp 6957 6958 6984
intro 6985
mp 5410 1125 6986
intro 6987
gen 6988
mp 574 1125 6989
intro 6990
dne 6991
mp 744 1125 6992
intro 6993
gen 6994
mp 577 1125 6995
intro 6996
dne 6997
intro 6998
gen 6999
gen 7000
gen 7001
gen 7002
mp 592 6953 7003
intro 7004
+ 152 1
= 7006 17
imp 7007 83
all 7008
imp 7009 83
= 117 152
imp 7011 83
all 7012
imp 7013 83
= 132 150
imp 7015 83
all 7016
imp 7017 83
= 151 5
imp 7019 83
all 7020
imp 7021 83
imp 7022 1968
imp 7018 7023
= 1945 17
imp 7025 83
all 7026
imp 7027 83
imp 112 6440
imp 7028 7029
all 7030
spec 129 17 1125
spec 7031 70 7032
spec 7024 5 7033
= 132 447
imp 7035 83
all 7036
imp 7037 83
imp 224 7038
spec 560 17 1125
spec 7039 1 7040
mp 195 1125 1820
intro 7042
mp 1770 1776 7043
mp 224 7041 7044
mp 7014 7034 7045
imp 6735 7022
spec 114 70 1125
spec 7047 5 7048
mp 440 7049 1125
mp 7010 7046 7050
intro 7051
= 152 314
subst 7053 1 0 1125 6754
subst 6735 4963 0 6759 7054
subst 518 70 0 7055 6755
mp 270 1125 7056
intro 7057
mp 196 7052 7058
mp 121 1125 7059
intro 7060
gen 7061
mp 442 1125 7062
intro 7063
dne 7064
intro 7065
intro 7066
gen 7067
gen 7068
mp 565 7005 7069
intro 7070
* 17 51
+ 7072 1
= 7073 69
imp 7074 83
all 7075
imp 7076 83
= 25 7072
imp 7078 83
all 7079
imp 7080 83
* 116 51
= 117 7082
imp 7083 83
all 7084
imp 7085 83
+ 7082 1
= 7087 5
imp 7088 83
all 7089
imp 7090 83
imp 7091 125
imp 7086 7092
spec 6385 3218 6386
spec 7093 59 7094
= 5 3218
imp 518 125
spec 114 5 1125
spec 7097 3218 7098
= 1 7072
refl 3218
law 7101
subst 7100 3218 5 1834 7102
mp 7096 7099 7103
mp 7081 7095 7104
= 7087 152
imp 7106 83
all 7107
imp 7108 83
imp 224 7109
imp 2041 7110
= 151 447
imp 7112 83
all 7113
imp 7114 83
imp 112 7115
imp 2045 7116
all 7117
spec 1959 5 1960
spec 7118 51 7119
spec 7111 1 7120
mp 1919 7121 1979
mp 224 7122 1125
mp 7077 7105 7123
intro 7124
gen 7125
gen 7126
mp 561 7071 7127
intro 7128
= 7006 131
imp 7130 83
imp 279 7131
imp 7132 83
imp 7133 83
all 7134
imp 7135 83
imp 275 7136
imp 7137 83
imp 4612 7138
imp 7139 83
imp 7140 83
all 7141
imp 3565 83
imp 254 7143
imp 7144 83
imp 7145 83
all 7146
imp 7147 83
imp 302 7148
imp 7149 83
imp 298 7150
imp 7151 83
imp 7152 83
all 7153
imp 7154 83
spec 310 17 1125
spec 7155 5 7156
= 448 4572
imp 7158 83
all 7159
imp 7160 83
imp 7161 83
all 7162
imp 7163 83
spec 7162 1 1125
+ 116 4963
= 5734 7166
spec 545 0 1125
= 431 1
+ 152 17
= 7170 1
+ 131 6725
= 1 7172
= 7172 1
= 7172 132
refl 7166
law 7176
subst 7175 4963 0 6759 7177
subst 7174 2897 116 2903 7178
subst 7173 7166 116 7179 7177
= 151 476
imp 7181 83
imp 511 7182
imp 7183 83
imp 7184 83
all 7185
imp 7186 83
imp 4636 7187
imp 7188 83
imp 4933 7189
imp 7190 83
imp 4631 3524
= 4637 476
imp 7193 83
all 7194
imp 7195 83
imp 7196 83
imp 279 7197
imp 7198 83
imp 4636 7199
imp 7200 83
imp 7192 7201
imp 7202 83
imp 7203 7130
imp 7191 7204
imp 697 270
= 1951 733
imp 7207 83
imp 4763 7208
imp 7209 83
imp 7210 83
all 7211
imp 7212 83
imp 703 7213
imp 7214 83
imp 7206 7215
imp 7216 83
imp 697 3552
= 721 733
imp 7219 83
all 7220
imp 7221 83
imp 7222 83
imp 511 7223
imp 7224 83
imp 703 7225
imp 7226 83
imp 7218 7227
imp 7228 83
imp 7229 513
imp 7217 7230
all 7231
= 281 2827
imp 7233 83
imp 279 7234
imp 7235 83
imp 7236 83
all 7237
imp 7238 83
imp 275 7239
imp 7240 83
imp 271 7241
imp 7242 83
= 1 733
imp 269 7244
= 315 2827
imp 7246 83
all 7247
imp 7248 83
imp 7249 83
imp 254 7250
imp 7251 83
imp 275 7252
imp 7253 83
imp 7245 7254
imp 7255 83
= 255 733
imp 7256 7257
imp 7243 7258
all 7259
all 7260
spec 541 116 1125
spec 7261 17 7262
spec 7232 1 7263
spec 7205 5 7264
mp 7140 7265 1125
mp 769 7266 1125
subst 7171 116 7166 7180 7267
+ 1785 5
= 1 7170
= 7170 42
refl 338
law 7272
subst 7271 70 1785 6745 7273
subst 7270 338 7269 7274 7273
+ 5 1785
spec 3825 1785 3826
= 431 25
refl 5734
law 7279
subst 7278 70 1785 6745 7280
subst 7169 7276 7269 7277 7281
subst 7169 7269 338 7275 7282
subst 7169 338 7166 7268 7283
mp 7167 7168 7284
intro 7285
mp 547 7165 7286
intro 7287
mp 7164 1125 7288
intro 7289
gen 7290
mp 7142 7157 7291
intro 7292
dne 7293
intro 7294
gen 7295
gen 7296
gen 7297
mp 554 7129 7298
intro 7299
imp 4631 269
= 1889 476
imp 7302 83
imp 511 7303
imp 7304 83
imp 7305 83
all 7306
imp 7307 83
imp 4636 7308
imp 7309 83
imp 7301 7310
imp 7311 83
imp 7203 285
imp 7312 7313
imp 4636 7314
imp 7229 516
imp 7217 7316
imp 703 7317
all 7318
imp 7257 83
imp 254 7320
imp 7321 83
imp 7256 7322
imp 7243 7323
imp 275 7324
all 7325
all 7326
spec 535 116 1125
spec 7327 17 7328
spec 7319 5 7329
spec 7315 1 7330
mp 275 7331 5225
mp 292 7332 1125
mp 326 7333 1125
mp 256 1125 1125
intro 7335
intro 7336
mp 258 7334 7337
intro 7338
dne 7339
mp 256 1125 7340
intro 7341
+ 280 5
= 7343 1
spec 3 1 1125
= 7343 13
= 280 1785
refl 69
law 7348
subst 7347 17 0 1125 7349
subst 1983 680 0 5686 7350
refl 255
law 7352
subst 7346 69 0 7351 7353
subst 7344 2 1 7345 7354
subst 7344 1 116 5236 7355
mp 256 1125 7356
intro 7357
mp 1777 7342 7358
intro 7359
dne 7360
intro 7361
intro 7362
gen 7363
gen 7364
gen 7365
gen 7366
mp 542 7300 7367
intro 7368
mp 289 1125 1125
intro 7370
intro 7371
mp 291 1125 7372
intro 7373
dne 7374
mp 275 7375 1125
= 7343 131
imp 7377 83
imp 4372 7378
imp 7379 83
* 476 131
+ 7381 1
= 7382 733
imp 7383 83
imp 4763 7384
imp 7385 83
imp 1825 83
imp 6550 7387
+ 502 5
= 7389 476
imp 7390 83
imp 707 7391
imp 7392 83
+ 7381 17
= 7394 733
imp 7395 83
imp 5272 7396
imp 7397 83
imp 5022 5072
imp 7398 7399
= 475 2827
imp 7401 83
all 7402
imp 7403 83
* 733 476
+ 7405 116
= 7406 2827
imp 7407 83
imp 7404 7408
imp 7409 83
= 476 5
imp 7411 6551
imp 7412 83
imp 5043 7413
imp 7410 7414
all 7415
* 2827 733
+ 7417 17
= 7418 4776
imp 7419 83
imp 5054 7420
imp 7421 83
= 733 5
imp 7423 519
imp 7424 83
imp 5069 7425
imp 7422 7426
all 7427
all 7428
spec 5101 116 5118
spec 7429 5 7430
spec 7416 1 7431
spec 7400 17 7432
mp 7393 7433 1125
mp 4997 7434 1125
mp 1825 1125 1125
intro 7436
intro 7437
mp 7388 7435 7438
intro 7439
dne 7440
subst 7386 5 17 7441 1125
intro 7442
mp 4997 7443 5134
mp 507 1125 7444
intro 7445
gen 7446
mp 4990 1125 7447
intro 7448
dne 7449
intro 7450
mp 4991 7451 5148
intro 7452
mp 4372 7453 5156
intro 7454
mp 4636 5169 1125
mp 4994 7455 7456
intro 7457
mp 282 1125 1125
intro 7459
intro 7460
mp 284 1125 7461
intro 7462
dne 7463
mp 282 7458 7464
intro 7465
mp 279 1125 1125
intro 7467
intro 7468
mp 284 1125 7469
intro 7470
dne 7471
mp 279 7466 7472
intro 7473
mp 285 7474 1125
mp 7380 1125 7475
intro 7476
gen 7477
mp 287 7376 7478
intro 7479
dne 7480
intro 7481
intro 7482
intro 7483
gen 7484
gen 7485
gen 7486
gen 7487
mp 536 7369 7488
intro 7489
= 476 197
imp 7491 83
all 7492
spec 225 131 1125
spec 4503 131 4504
mp 4497 7495 4514
intro 5132
intro 7497
mp 506 1125 7498
intro 7499
dne 7500
mp 501 7496 7501
mp 703 7494 7502
= 131 17
imp 517 83
imp 7504 7505
imp 7506 83
= 475 6
imp 7508 83
all 7509
imp 7510 83
* 197 131
+ 7512 116
= 7513 733
imp 7514 83
imp 7511 7515
imp 7516 83
* 197 17
+ 7518 5
= 7519 733
imp 7520 83
imp 177 7521
imp 7522 83
= 117 476
imp 7524 83
all 7525
imp 7526 83
= 2063 5
imp 7528 83
all 7529
imp 7530 83
= 8 733
imp 7532 83
all 7533
imp 7534 83
imp 7535 5044
imp 7531 7536
spec 218 131 1125
spec 7537 17 7538
* 6 116
+ 7540 17
= 7541 2827
+ 58 131
= 7543 2827
imp 7544 1973
imp 7542 7545
imp 1708 7546
= 475 232
imp 7548 83
all 7549
imp 7550 83
* 172 5
+ 7552 116
= 7553 4776
* 172 1
+ 7555 476
= 7556 4776
imp 7557 208
imp 7554 7558
imp 7551 7559
all 7560
= 1499 474
imp 7562 83
all 7563
imp 7564 83
+ 2672 131
= 7566 5077
+ 237 17
= 7568 5077
imp 7569 208
imp 7567 7570
imp 7565 7571
all 7572
all 7573
= 483 5102
= 486 5102
imp 7576 208
imp 7575 7577
imp 481 7578
all 7579
all 7580
all 7581
v n11
= 483 7583
= 486 7583
imp 7585 208
imp 7584 7586
imp 481 7587
all 7588
all 7589
all 7590
all 7591
spec 495 733 1125
spec 7592 1 7593
spec 7582 5 7594
spec 7574 116 7595
spec 7561 17 7596
spec 7547 131 7597
mp 177 7598 1125
mp 7520 7599 1125
mp 7514 7600 1125
mp 1949 7539 7601
= 1499 172
imp 7603 83
all 7604
imp 7605 83
* 6 476
+ 7607 131
= 7608 2827
+ 58 17
= 7610 2827
imp 7611 7535
imp 7609 7612
imp 7606 7613
= 1517 232
imp 7615 83
all 7616
imp 7617 83
+ 7552 476
= 7619 4776
+ 7555 116
= 7621 4776
imp 7622 208
imp 7620 7623
imp 7618 7624
all 7625
= 2953 474
imp 7627 83
all 7628
imp 7629 83
+ 2672 733
= 7631 5077
imp 7632 7570
imp 7630 7633
all 7634
all 7635
spec 7582 116 7594
spec 7636 5 7637
spec 7626 131 7638
spec 7614 17 7639
mp 7511 7640 1125
mp 7514 7641 1125
mp 7520 7642 1125
mp 7527 7602 7643
mp 7504 1125 7644
+ 7512 5
= 7513 7646
= 2890 42
imp 7648 7504
= 5832 13
imp 7650 7411
all 7651
spec 46 116 1125
spec 7652 5 7653
spec 7649 7512 7654
= 7608 1
= 2827 1
= 7541 7610
refl 131
law 7659
subst 3552 131 17 7644 7660
refl 7519
law 7662
subst 7658 17 131 7661 7663
= 1 7541
subst 7665 7519 733 1125 7663
subst 7657 7519 7646 7664 7666
subst 7656 733 7646 7667 1125
mp 7647 7655 7668
mp 517 7645 7669
intro 7670
intro 7671
mp 7520 1125 1125
intro 7673
intro 7674
mp 7522 1125 7675
intro 7676
dne 7677
mp 7520 7672 7678
intro 7679
mp 177 1125 1125
intro 7681
intro 7682
mp 7522 1125 7683
intro 7684
dne 7685
mp 177 7680 7686
intro 7687
+ 6742 17
= 7689 2827
imp 7690 83
imp 1476 7691
imp 7692 83
subst 7693 476 197 1125 1125
mp 7523 7688 7694
intro 7695
mp 7514 1125 1125
intro 7697
intro 7698
mp 7516 1125 7699
intro 7700
dne 7701
mp 7514 7696 7702
intro 7703
mp 7511 1125 1125
intro 7705
intro 7706
mp 7516 1125 7707
intro 7708
dne 7709
mp 7511 7704 7710
intro 7711
+ 6815 131
= 7713 2827
imp 7714 83
imp 1513 7715
imp 7716 83
subst 7717 476 197 1125 1125
mp 7517 7712 7718
mp 7507 1125 7719
intro 7720
gen 7721
mp 7493 7503 7722
intro 7723
dne 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
gen 7730
gen 7731
gen 7732
mp 529 7490 7733
intro 7734
+ 1583 131
s 7736
+ 7737 1
= 7738 7736
imp 7739 83
all 7740
imp 7741 83
spec 185 483 1125
* 477 5
+ 7744 116
+ 7745 1
= 7746 7736
imp 7747 83
all 7748
imp 7749 83
= 7738 7745
imp 7751 83
all 7752
imp 7753 83
* 1516 116
+ 7755 476
s 7756
+ 7757 1
+ 1596 131
= 7758 7759
imp 7760 83
all 7761
imp 7762 83
+ 7759 1
= 7764 5
imp 7765 83
all 7766
imp 7767 83
= 7758 5
imp 7769 83
all 7770
imp 7771 83
imp 7768 7772
imp 7763 7773
* 2952 131
+ 7775 733
s 7776
+ 7777 1
= 7778 17
imp 7779 83
all 7780
imp 7781 83
= 7778 5
imp 7783 83
all 7784
imp 7785 83
imp 112 7786
imp 7782 7787
all 7788
s 483
spec 129 7790 1125
spec 7789 486 7791
spec 7774 483 7792
+ 1583 477
+ 7794 1
= 7795 7745
imp 7796 83
all 7797
imp 7798 83
= 7738 7794
imp 7800 83
all 7801
imp 7802 83
+ 7755 1516
= 7758 7804
imp 7805 83
all 7806
imp 7807 83
+ 7804 1
= 7809 5
imp 7810 83
all 7811
imp 7812 83
imp 7813 7772
imp 7808 7814
+ 482 474
spec 7789 7816 7791
spec 7815 486 7817
+ 1583 474
+ 7819 1
= 7820 7794
imp 7821 83
all 7822
imp 7823 83
= 7738 7819
imp 7825 83
all 7826
imp 7827 83
+ 7755 477
= 7758 7829
imp 7830 83
all 7831
imp 7832 83
+ 7829 1
= 7834 5
imp 7835 83
all 7836
imp 7837 83
imp 7838 7772
imp 7833 7839
+ 482 232
spec 7789 7841 7791
spec 7840 7816 7842
= 7790 7841
= 7737 1
imp 7845 7772
spec 114 7790 1125
spec 7846 7841 7847
= 1 7819
addS 482 116
law 7850
refl 7841
law 7852
subst 7849 7841 7790 7851 7853
mp 7844 7848 7854
mp 7828 7843 7855
= 1584 1583
imp 7857 83
all 7858
imp 7859 83
+ 7755 1
= 7861 7755
imp 7862 83
all 7863
imp 7864 83
+ 7755 5
= 7834 7866
imp 7867 83
all 7868
imp 7869 83
imp 1513 7870
imp 7865 7871
+ 7775 1
= 7873 7775
imp 7874 83
all 7875
imp 7876 83
+ 7775 17
+ 7878 1
+ 7775 5
= 7879 7880
imp 7881 83
all 7882
imp 7883 83
imp 112 7884
imp 7877 7885
all 7886
s 4776
* 7888 476
+ 7889 1
= 7890 116
imp 7891 83
all 7892
imp 7893 83
+ 7889 17
+ 7895 1
= 7896 139
imp 7897 83
all 7898
imp 7899 83
imp 112 7900
imp 7894 7901
all 7902
all 7903
spec 148 482 1125
spec 7904 482 7905
spec 7887 232 7906
spec 7872 474 7907
spec 96 482 1125
mp 7860 7908 7909
mp 481 7910 1125
mp 7824 7856 7911
mp 7803 7818 7912
+ 7744 1
= 7914 7745
imp 7915 83
all 7916
imp 7917 83
= 7795 7744
imp 7919 83
all 7920
imp 7921 83
= 7809 1596
imp 7923 83
all 7924
imp 7925 83
= 1597 5
imp 7927 83
all 7928
imp 7929 83
imp 7930 7813
imp 7926 7931
+ 7775 2952
+ 7933 1
= 7934 17
imp 7935 83
all 7936
imp 7937 83
= 7934 5
imp 7939 83
all 7940
imp 7941 83
imp 112 7942
imp 7938 7943
all 7944
spec 129 7816 1125
spec 7945 485 7946
spec 7932 486 7947
* 477 172
+ 7949 1
= 7950 7744
imp 7951 83
all 7952
imp 7953 83
= 7795 7949
imp 7955 83
all 7956
imp 7957 83
* 1516 232
= 7809 7959
imp 7960 83
all 7961
imp 7962 83
+ 7959 1
= 7964 5
imp 7965 83
all 7966
imp 7967 83
imp 7968 7813
imp 7963 7969
* 474 6
spec 7945 7971 7946
spec 7970 485 7972
= 7816 7971
= 7794 1
imp 7975 7813
spec 114 7816 1125
spec 7976 7971 7977
= 1 7949
mulS 474 5
law 7980
refl 7971
law 7982
subst 7979 7971 7816 7981 7983
mp 7974 7978 7984
mp 7958 7973 7985
= 1499 477
imp 7987 83
all 7988
imp 7989 83
= 1517 1516
imp 7991 83
all 7992
imp 7993 83
* 1516 5
= 7964 7995
imp 7996 83
all 7997
imp 7998 83
imp 1476 7999
imp 7994 8000
= 2953 2952
imp 8002 83
all 8003
imp 8004 83
* 2952 5
= 2959 8006
imp 8007 83
all 8008
imp 8009 83
imp 112 8010
imp 8005 8011
all 8012
+ 7888 1
= 8014 116
imp 8015 83
all 8016
imp 8017 83
* 7888 17
+ 8019 1
= 8020 152
imp 8021 83
all 8022
imp 8023 83
imp 112 8024
imp 8018 8025
all 8026
all 8027
spec 161 474 1125
spec 8028 474 8029
spec 8013 6 8030
spec 8001 1 8031
spec 96 474 1125
mp 7990 8032 8033
mp 190 8034 1125
mp 7954 7986 8035
mp 7922 7948 8036
= 486 486
spec 7916 17 1125
refl 486
law 8040
mp 8038 8039 8041
intro 8042
mp 7918 8037 8043
mp 7799 7913 8044
mp 7754 7793 8045
= 486 483
= 7745 1
imp 8048 7768
spec 114 486 1125
spec 8049 483 8050
= 1 7736
refl 483
law 8053
subst 8052 483 476 1125 8054
subst 8048 476 483 8055 1125
mp 8047 8051 8056
mp 7750 8046 8057
mp 7742 7743 8058
intro 8059
mp 190 8060 3357
intro 8061
dne 8062
intro 8063
intro 8064
intro 8065
gen 8066
gen 8067
gen 8068
gen 8069
gen 8070
gen 8071
mp 496 7735 8072
intro 8073
imp 2432 1463
spec 210 5 1125
spec 8075 1 8076
mp 204 8077 1125
mp 208 2305 8078
spec 7097 1 7098
subst 360 1 5 1125 1832
mp 108 8080 8081
mp 112 1125 8082
intro 8083
mp 1016 8079 8084
intro 8085
gen 8086
gen 8087
mp 473 8074 8088
intro 8089
= 648 6277
imp 8091 83
all 8092
imp 8093 83
imp 8094 83
all 8095
imp 8096 83
= 4406 5299
imp 8098 83
all 8099
imp 8100 83
imp 8101 83
all 8102
imp 8103 83
spec 8102 1 1125
= 450 448
spec 8092 5 1125
+ 131 1950
= 1 8108
refl 448
law 8110
subst 8109 448 450 1125 8111
mp 8106 8107 8112
intro 8113
mp 8094 8105 8114
intro 8115
mp 8104 1125 8116
intro 8117
gen 8118
mp 453 1125 8119
intro 8120
dne 8121
mp 8097 1125 8122
intro 8123
gen 8124
mp 456 1125 8125
intro 8126
dne 8127
intro 8128
gen 8129
gen 8130
gen 8131
mp 470 8090 8132
intro 8133
= 449 116
imp 8135 83
all 8136
imp 8137 83
+ 116 150
= 449 8139
imp 8140 83
all 8141
imp 8142 83
= 449 150
imp 8144 83
all 8145
imp 8146 83
= 570 6441
imp 8148 83
all 8149
imp 8150 83
= 570 131
imp 8152 83
all 8153
imp 8154 83
imp 8151 8155
imp 6476 8156
= 736 18
imp 8158 83
all 8159
imp 8160 83
= 736 17
imp 8162 83
all 8163
imp 8164 83
imp 8161 8165
imp 6517 8166
all 8167
spec 429 116 1125
spec 8168 17 8169
spec 8157 152 8170
= 152 152
spec 8145 5 1125
refl 152
law 8174
mp 8172 8173 8175
intro 8176
mp 8147 8171 8177
= 314 431
spec 8141 1 1125
= 447 1
= 1 8139
refl 431
law 8183
subst 8182 431 432 1125 8184
+ 0 447
= 1 8186
= 8186 1
+ 0 6742
spec 3 6742 1125
= 8186 2
spec 2720 1 2721
refl 432
law 8193
subst 8191 314 6742 8192 8194
subst 8188 8189 6742 8190 8195
subst 8187 432 6742 8196 8194
subst 8181 6742 432 8197 8192
subst 8181 432 431 8185 8198
mp 8179 8180 8199
intro 8200
mp 8143 8178 8201
mp 8138 1125 8202
intro 8203
gen 8204
mp 435 1125 8205
intro 8206
dne 8207
mp 412 1125 8208
intro 8209
gen 8210
mp 438 1125 8211
intro 8212
dne 8213
intro 8214
gen 8215
gen 8216
mp 446 8134 8217
intro 8218
= 314 6306
imp 8220 83
all 8221
imp 8222 83
= 449 17
imp 8224 83
all 8225
imp 8226 83
= 449 18
imp 8228 83
all 8229
imp 8230 83
imp 8231 4877
imp 8227 8232
= 570 17
imp 8234 83
all 8235
imp 8236 83
= 570 18
imp 8238 83
all 8239
imp 8240 83
imp 8241 6476
imp 8237 8242
all 8243
spec 424 17 1125
spec 8244 1 8245
spec 8233 5 8246
mp 420 8247 1125
spec 3825 1 3826
subst 4877 8 13 8249 1125
mp 8223 8248 8250
intro 8251
intro 8252
gen 8253
gen 8254
gen 8255
mp 430 8219 8256
intro 8257
= 449 601
imp 8259 83
all 8260
= 570 116
imp 8262 83
all 8263
imp 8264 83
+ 6645 1
= 8266 131
imp 8267 83
all 8268
imp 8269 83
spec 91 131 1125
subst 6517 0 17 1814 8271
intro 8272
= 117 0
imp 8274 83
all 8275
imp 8276 83
spec 407 17 1125
+ 0 131
= 6392 8279
imp 8280 83
all 8281
imp 8282 83
+ 0 5
= 6848 8284
imp 8285 83
all 8286
imp 8287 83
= 132 0
imp 8289 83
all 8290
imp 8291 83
imp 8288 8292
+ 6450 1
= 8294 18
imp 8295 83
all 8296
imp 8297 83
imp 8298 7028
all 8299
spec 170 17 1125
spec 8300 0 8301
spec 8293 116 8302
= 8266 8279
imp 8304 83
all 8305
imp 8306 83
= 6392 6645
imp 8308 83
all 8309
imp 8310 83
+ 476 131
= 6406 8312
imp 8313 83
all 8314
imp 8315 83
+ 8312 1
= 8317 5
imp 8318 83
all 8319
imp 8320 83
imp 8321 6418
imp 8316 8322
+ 0 116
spec 6433 601 6434
spec 8323 8324 8325
= 569 601
= 6391 1
imp 8328 6418
spec 114 569 1125
spec 8329 601 8330
= 1 6645
spec 2891 17 2892
refl 601
law 8334
subst 8332 601 569 8333 8335
mp 8327 8331 8336
mp 8311 8326 8337
= 132 8279
imp 8339 83
all 8340
imp 8341 83
= 8317 476
imp 8343 83
all 8344
imp 8345 83
imp 6440 8321
imp 8346 8347
+ 733 476
+ 8349 1
= 8350 17
imp 8351 83
all 8352
imp 8353 83
= 8350 5
imp 8355 83
all 8356
imp 8357 83
imp 112 8358
imp 8354 8359
all 8360
spec 129 601 1125
spec 8361 116 8362
spec 8348 8324 8363
mp 8270 8364 1125
= 116 8324
imp 5023 6440
spec 114 116 1125
spec 8367 8324 8368
= 1 8279
spec 3 116 1125
refl 8324
law 8372
subst 8370 8324 116 8371 8373
mp 8366 8369 8374
mp 8342 8365 8375
mp 8307 8338 8376
mp 8283 8303 8377
mp 8277 8278 8378
mp 269 8273 8379
intro 8380
= 5018 131
imp 8382 83
all 8383
imp 8384 83
= 8266 567
imp 8386 83
all 8387
imp 8388 83
= 8317 2068
imp 8390 83
all 8391
imp 8392 83
= 2069 5
imp 8394 83
all 8395
imp 8396 83
imp 8397 8321
imp 8393 8398
spec 8361 449 8362
spec 8399 116 8400
= 601 449
= 6645 1
imp 8403 8321
spec 114 601 1125
spec 8404 449 8405
= 1 567
refl 449
law 8408
subst 8407 449 601 1125 8409
mp 8402 8406 8410
mp 8389 8401 8411
= 1951 131
imp 8413 83
all 8414
imp 8415 83
= 5018 1950
imp 8417 83
all 8418
imp 8419 83
= 2069 5033
imp 8421 83
all 8422
imp 8423 83
+ 5033 1
= 8425 5
imp 8426 83
all 8427
imp 8428 83
imp 8429 8397
imp 8424 8430
+ 5790 1
= 8432 17
imp 8433 83
all 8434
imp 8435 83
= 8432 5
imp 8437 83
all 8438
imp 8439 83
imp 112 8440
imp 8436 8441
all 8442
spec 129 449 1125
spec 8443 447 8444
spec 8431 116 8445
= 2063 733
imp 8447 83
all 8448
imp 8449 83
= 2069 734
imp 8451 83
all 8452
imp 8453 83
imp 112 8454
imp 8450 8455
= 6090 2827
imp 8457 83
all 8458
imp 8459 83
+ 5798 1
= 8461 4777
imp 8462 83
all 8463
imp 8464 83
imp 112 8465
imp 8460 8466
all 8467
= 6145 116
imp 8469 83
all 8470
imp 8471 83
+ 5795 1
= 8473 152
imp 8474 83
all 8475
imp 8476 83
imp 112 8477
imp 8472 8478
all 8479
all 8480
spec 161 131 1125
spec 8481 131 8482
spec 8468 1 8483
spec 8456 5 8484
spec 96 131 1125
mp 2055 8485 8486
mp 208 8487 8078
mp 8420 8446 8488
= 447 116
= 1950 1
imp 8491 8429
spec 114 447 1125
spec 8492 116 8493
mp 8490 8494 1125
mp 8416 8489 8495
mp 8385 8412 8496
mp 8270 8381 8497
mp 8265 1125 8498
intro 8499
= 736 131
imp 8501 83
all 8502
imp 8503 83
spec 8502 1 1125
= 6277 6645
+ 1 734
= 8507 2890
= 734 131
imp 8508 8509
+ 1 5798
= 8511 13
= 5798 5
imp 8512 8513
all 8514
spec 46 570 1125
spec 8515 116 8516
spec 8510 131 8517
= 735 1
+ 1950 570
+ 5033 734
= 8521 1
* 476 25
* 733 139
= 8524 1
= 8524 736
refl 8523
law 8527
subst 8526 25 5 1125 8528
subst 8525 567 6645 1125 8529
= 1 8524
* 733 117
+ 5033 736
= 8532 8533
* 2827 8
+ 4777 4779
= 8535 8536
all 8537
spec 74 476 1125
spec 8538 17 8539
spec 8534 1 8540
subst 8531 8523 8520 8541 8528
subst 8522 8523 6645 8530 8542
= 735 8507
= 1 5033
refl 1950
law 8546
subst 8545 1950 131 1125 8547
refl 6277
law 8549
subst 8544 131 1950 8548 8550
subst 8519 8520 6645 8543 8551
mp 8506 8518 8552
mp 8262 8505 8553
intro 8554
mp 8504 1125 8555
intro 8556
gen 8557
mp 111 1125 8558
intro 8559
dne 8560
mp 8265 1125 8561
intro 8562
mp 204 8500 8563
intro 8564
dne 8565
mp 8265 1125 8566
intro 8567
gen 8568
mp 8261 1125 8569
intro 8570
dne 8571
mp 8227 1125 8572
intro 8573
gen 8574
mp 411 1125 8575
intro 8576
dne 8577
intro 8578
intro 8579
gen 8580
gen 8581
gen 8582
mp 425 8258 8583
intro 8584
spec 218 1 1125
spec 217 0 8586
mp 406 8587 1125
mp 101 8588 1775
intro 8589
gen 8590
mp 408 8585 8591
intro 8592
spec 4146 1 1125
subst 332 5 388 1125 2291
= 3914 1
= 3917 1
+ 1 55
= 3920 8
refl 8598
law 8600
subst 8599 55 1 2559 8601
= 3917 3247
refl 1338
law 8604
subst 8603 55 1 2559 8605
subst 8597 8598 388 8602 8606
spec 1339 1 1345
subst 8596 1338 388 8607 8608
= 848 64
subst 8610 358 1243 1259 4091
subst 4011 1337 388 8609 8611
subst 4011 388 5 8595 8612
mp 393 8594 8613
intro 8614
mp 4148 1125 8615
intro 8616
gen 8617
mp 391 1125 8618
intro 8619
dne 8620
intro 8621
mp 397 1125 8622
spec 3621 1 1125
subst 4089 370 5 1125 4091
subst 518 370 388 8612 8625
mp 389 8624 8626
intro 8627
mp 3623 1125 8628
intro 8629
gen 8630
mp 395 1125 8631
intro 8632
dne 8633
intro 8634
mp 398 8623 8635
intro 8636
gen 8637
mp 402 8593 8638
intro 8639
spec 217 51 8586
spec 356 1 1125
spec 355 51 8642
mp 379 1125 1125
intro 8644
intro 8645
mp 381 1125 8646
intro 8647
dne 8648
spec 230 51 1125
mp 365 8649 8650
mp 369 1125 1125
intro 8652
intro 8653
mp 377 8651 8654
intro 8655
dne 8656
mp 369 8643 8657
mp 1215 8641 8658
mp 224 8659 7044
intro 8660
intro 8661
gen 8662
gen 8663
mp 387 8640 8664
intro 8665
+ 3828 1
= 8667 2540
imp 8668 83
all 8669
imp 8670 83
= 6848 18
imp 8672 83
all 8673
imp 8674 83
imp 8675 6382
all 8676
spec 170 5 1125
spec 8677 1 8678
spec 168 51 8679
= 173 2540
imp 8681 83
all 8682
imp 8683 83
= 8667 172
imp 8685 83
all 8686
imp 8687 83
+ 2889 1
= 8689 232
imp 8690 83
all 8691
imp 8692 83
= 8689 5
imp 8694 83
all 8695
imp 8696 83
imp 1476 8697
imp 8693 8698
+ 2894 1
= 8700 17
imp 8701 83
all 8702
imp 8703 83
= 8700 5
imp 8705 83
all 8706
imp 8707 83
imp 112 8708
imp 8704 8709
all 8710
spec 129 2540 1125
spec 8711 6 8712
spec 8699 1377 8713
= 2540 6
imp 3830 8697
spec 114 2540 1125
spec 8716 6 8717
= 1 172
refl 6
law 8720
subst 8719 6 1288 3845 8721
subst 3830 1288 6 8722 3827
mp 8715 8718 8723
mp 8688 8714 8724
= 7 2540
imp 8726 83
all 8727
imp 8728 83
spec 1710 1377 1715
mp 177 8730 1125
= 197 1377
spec 2533 1377 2534
subst 2541 1377 220 2539 2556
subst 2532 220 1377 8734 2566
mp 8732 8733 8735
mp 8729 8731 8736
mp 8684 8725 8737
mp 8671 8680 8738
intro 8739
gen 8740
gen 8741
mp 357 8666 8742
intro 8743
= 255 131
imp 8745 83
imp 254 8746
imp 8747 83
imp 8748 83
all 8749
imp 8750 83
imp 8751 83
all 8752
imp 8753 83
imp 224 8754
spec 267 5 1125
spec 8755 1 8756
mp 224 8757 7044
imp 326 83
all 8759
imp 8760 83
imp 7203 83
all 8762
imp 8763 83
spec 8762 1 1125
imp 285 7203
imp 516 7229
all 8767
imp 7322 7256
all 8769
all 8770
spec 330 116 1125
spec 8771 17 8772
spec 8768 5 8773
spec 8766 1 8774
mp 259 8775 1125
mp 326 8765 8776
intro 8777
mp 8764 1125 8778
intro 8779
gen 8780
mp 261 1125 8781
intro 8782
dne 8783
mp 8761 1125 8784
intro 8785
gen 8786
mp 264 8758 8787
intro 8788
dne 8789
mp 352 1125 8790
intro 8791
= 5 5
imp 195 8793
+ 59 17
= 8795 17
imp 8796 83
all 8797
imp 8798 83
imp 8799 83
imp 190 8800
imp 8801 83
imp 224 8802
imp 8803 83
imp 8794 8804
imp 8805 83
spec 350 5 1125
intro 2291
mp 8794 1125 8808
spec 1797 1 1798
mp 224 8810 1125
mp 1769 8811 6558
intro 8812
dne 8813
intro 8814
mp 8803 8809 8815
intro 8816
mp 8806 8807 8817
intro 8818
mp 352 1125 8819
intro 8820
mp 196 8792 8821
intro 8822
dne 8823
gen 8824
gen 8825
mp 354 8744 8826
intro 8827
= 220 172
imp 8829 83
all 8830
imp 8831 83
imp 190 224
imp 8832 8833
spec 1804 197 1805
spec 8834 17 8835
spec 4510 1 4511
mp 101 8837 1775
mp 230 8836 8838
mp 254 1125 1125
intro 8840
intro 8841
mp 258 1125 8842
intro 8843
dne 8844
mp 254 8839 8845
mp 275 1799 8846
mp 1796 8847 1814
intro 8848
dne 8849
intro 8850
mp 313 1125 8851
mp 254 1125 8845
spec 317 5 1125
mp 258 1125 7337
intro 8855
dne 8856
mp 256 8854 8857
intro 8858
mp 319 8853 8859
intro 8860
intro 8861
mp 323 8852 8862
intro 8863
intro 8864
gen 8865
gen 8866
gen 8867
gen 8868
mp 331 8828 8869
intro 8870
imp 7142 83
imp 516 83
all 8873
imp 8874 83
imp 4636 8875
imp 8876 83
imp 4632 8877
imp 8878 83
imp 8879 83
all 8880
imp 8881 83
spec 8880 5 1125
imp 285 7312
imp 516 7217
all 8885
imp 7322 7243
all 8887
all 8888
spec 296 116 1125
spec 8889 17 8890
spec 8886 5 8891
spec 8884 1 8892
mp 259 8893 1125
mp 292 8883 8894
intro 8895
mp 8882 1125 8896
intro 8897
gen 8898
mp 261 1125 8899
intro 8900
dne 8901
mp 8872 1125 8902
intro 8903
gen 8904
mp 264 8758 8905
intro 8906
dne 8907
mp 309 1125 8908
intro 8909
imp 195 4906
+ 4959 1
= 8912 17
imp 8913 83
imp 337 8914
imp 8915 83
imp 8916 83
all 8917
imp 8918 83
imp 224 8919
imp 8920 83
imp 8911 8921
imp 8922 83
spec 307 0 1125
mp 8911 1125 4956
mp 8920 8925 8815
intro 8926
mp 8923 8924 8927
intro 8928
mp 309 1125 8929
intro 8930
mp 196 8910 8931
intro 8932
dne 8933
gen 8934
gen 8935
mp 311 8871 8936
intro 8937
mp 271 1125 8851
spec 286 1 1125
mp 259 8940 1125
intro 8941
intro 8942
mp 289 8939 8943
intro 8944
intro 8945
gen 8946
gen 8947
gen 8948
gen 8949
mp 297 8938 8950
intro 8951
spec 225 1 1125
mp 224 8953 1125
imp 7136 83
all 8955
imp 8956 83
imp 7148 83
all 8958
imp 8959 83
subst 332 5 197 1125 2291
= 7 172
imp 8962 83
all 8963
imp 8964 83
+ 7555 5
= 8966 131
imp 8967 83
all 8968
imp 8969 83
imp 8970 83
imp 8965 8971
imp 8972 83
imp 8973 83
all 8974
spec 249 1 1125
spec 248 17 8976
= 7 474
imp 8978 83
all 8979
imp 8980 83
+ 2672 1
= 8982 476
imp 8983 83
imp 8981 8984
imp 8985 83
imp 8986 83
all 8987
imp 8988 83
imp 8989 83
all 8990
imp 8991 83
= 7 477
imp 8993 83
all 8994
imp 8995 83
+ 482 1
= 8997 733
imp 8998 83
imp 8996 8999
imp 9000 83
imp 9001 83
all 9002
imp 9003 83
imp 9004 83
all 9005
imp 9006 83
spec 9005 1 1125
= 173 232
imp 9009 83
all 9010
imp 9011 83
imp 9012 8968
imp 9013 83
spec 8987 5 1125
mp 9012 1125 1125
mp 8967 9016 1125
intro 9017
mp 9014 9015 9018
intro 9019
mp 8989 9008 9020
intro 9021
mp 9007 1125 9022
intro 9023
gen 9024
mp 8969 1125 9025
intro 9026
dne 9027
intro 9028
mp 8970 1125 1125
intro 9030
intro 9031
mp 8972 1125 9032
intro 9033
dne 9034
mp 8970 9029 9035
intro 9036
mp 8965 1125 1125
intro 9038
intro 9039
mp 8972 1125 9040
intro 9041
dne 9042
mp 8965 9037 9043
intro 9044
mp 8973 9045 1125
mp 8992 1125 9046
intro 9047
gen 9048
mp 8975 8977 9049
intro 9050
dne 9051
subst 8960 197 5 8961 9052
mp 8957 1125 9053
intro 9054
gen 9055
mp 200 8954 9056
intro 9057
dne 9058
intro 9059
gen 9060
gen 9061
mp 268 8952 9062
intro 9063
= 238 172
imp 9065 83
all 9066
imp 9067 83
imp 9068 83
imp 236 9069
imp 9070 83
imp 9071 83
all 9072
imp 9073 83
imp 248 9074
all 9075
= 8966 0
imp 9077 83
all 9078
imp 9079 83
imp 9080 83
imp 8965 9081
imp 9082 83
imp 9083 83
all 9084
imp 9085 83
ind 248
+ 58 0
= 9088 0
imp 9089 83
all 9090
imp 9091 83
imp 9092 83
imp 230 9093
imp 9094 83
spec 9084 0 1125
spec 230 1 1125
mp 230 1125 9097
* 197 0
+ 9099 0
= 9100 0
spec 9090 0 1125
* 6 0
+ 9103 0
= 9104 1
mul0 197
law 9106
add0 9099
law 9108
subst 9105 9099 0 9107 9109
mp 9101 9102 9110
intro 9111
mp 9092 9098 9112
intro 9113
mp 9095 9096 9114
intro 9115
mp 9086 9087 9116
+ 485 5
= 9118 232
imp 9119 83
all 9120
imp 9121 83
imp 9122 83
imp 8981 9123
imp 9124 83
imp 9125 83
all 9126
imp 9127 83
mp 242 1125 1125
intro 9129
intro 9130
mp 244 1125 9131
intro 9132
dne 9133
* 477 1
+ 9135 5
= 9136 474
imp 9137 83
all 9138
imp 9139 83
imp 9140 83
imp 8996 9141
imp 9142 83
imp 9143 83
all 9144
imp 9145 83
= 6 232
imp 9147 83
= 3026 474
imp 9149 83
all 9150
imp 9151 83
+ 485 172
= 9153 232
imp 9154 83
all 9155
imp 9156 83
imp 9157 83
imp 9152 9158
imp 9159 83
spec 9144 6 1125
= 173 474
imp 9162 83
all 9163
imp 9164 83
imp 3824 83
imp 9166 3123
imp 1476 9167
spec 214 6 1125
spec 9168 232 9169
mp 9165 9170 1125
mp 9148 9171 1125
mp 9152 1125 9172
+ 237 6
= 9174 172
spec 9155 1 1125
+ 482 172
= 9177 1
s 238
+ 482 17
s 9180
= 9181 197
refl 9179
law 9183
subst 9182 238 17 1125 9184
addS 237 5
law 9186
subst 9178 9179 172 9185 9187
mp 9175 9176 9188
intro 9189
mp 9157 9173 9190
intro 9191
mp 9160 9161 9192
intro 9193
mp 9146 1125 9194
intro 9195
+ 485 0
= 9197 232
imp 9198 83
all 9199
imp 9200 83
imp 9201 83
imp 4501 9202
imp 9203 83
spec 9144 0 1125
spec 230 116 1125
mp 4501 1125 9206
* 232 197
+ 9208 0
= 9209 172
spec 9199 197 1125
+ 7971 0
= 9212 1
+ 237 232
= 7816 1
+ 64 1
+ 64 172
= 9216 9217
= 1 474
subst 8719 6 232 1125 8721
refl 232
law 9221
subst 9219 232 6 9220 9222
+ 58 6
refl 9224
law 9225
subst 9218 6 232 9223 9226
subst 9215 9174 172 9188 9227
mulS 232 1
law 9229
add0 9208
law 9231
subst 9213 9208 9214 9230 9232
subst 9213 9214 172 9228 9233
mp 9210 9211 9234
intro 9235
mp 9201 9207 9236
intro 9237
mp 9204 9205 9238
intro 9239
mp 9146 1125 9240
intro 9241
mp 9148 9196 9242
intro 9243
dne 9244
mp 9146 1125 9245
intro 9246
gen 9247
mp 241 9134 9248
intro 9249
dne 9250
intro 9251
mp 236 1125 1125
intro 9253
intro 9254
mp 244 1125 9255
intro 9256
dne 9257
mp 236 9252 9258
mp 9128 1125 9259
intro 9260
gen 9261
mp 247 1125 9262
intro 9263
dne 9264
intro 9265
gen 9266
mp 9076 9117 9267
gen 9268
mp 250 9064 9269
intro 9270
gen 8838
mp 231 9271 9272
intro 9273
spec 202 1 1125
mp 196 9275 8813
intro 9276
gen 9277
mp 226 9274 9278
intro 9279
spec 1713 1 1714
spec 2525 5 9281
imp 519 1476
imp 125 9283
spec 214 5 1125
spec 9284 1 9285
mp 112 9286 1125
mp 191 9287 1125
mp 190 9282 9288
mp 208 9289 1125
mp 2439 2440 9290
intro 9291
dne 9292
intro 9293
intro 9294
gen 9295
gen 9296
mp 219 9280 9297
intro 9298
mp 196 9275 1125
spec 987 1 1125
+ 474 5
= 9302 1
= 1 137
refl 139
law 9305
subst 9304 139 17 1125 9306
subst 312 17 139 9307 1813
= 9302 132
+ 51 5887
+ 116 197
+ 131 6
= 1 9312
= 9312 1
+ 116 220
+ 131 1288
= 9316 1
+ 51 117
+ 51 6441
= 9319 220
spec 2891 1 2892
refl 9318
law 9322
subst 9320 117 5887 9321 9323
+ 131 220
+ 51 132
= 9325 9326
+ 476 8
+ 5 1945
= 9328 9329
all 9330
spec 34 116 1125
spec 9331 51 9332
spec 9327 1 9333
subst 9317 9318 9310 9324 9334
= 9312 132
refl 9311
law 9337
subst 9336 197 220 2566 9338
subst 9314 9315 9310 9335 9339
subst 9313 9311 9310 9340 9338
+ 2860 1
+ 2862 5
= 9343 1
+ 2862 1
= 9345 9326
spec 1292 116 1293
spec 9346 1 9347
subst 9344 9318 9310 9324 9348
= 9302 13
refl 497
law 9351
subst 9350 232 2860 2913 9352
subst 9303 9342 9310 9349 9353
subst 9303 9310 9311 9341 9354
subst 9309 197 5 8961 9355
subst 9303 139 17 9308 9356
mp 1610 9301 9357
intro 9358
mp 989 1125 9359
intro 9360
gen 9361
mp 200 9300 9362
intro 9363
dne 9364
mp 1613 1125 9365
intro 9366
= 116 117
subst 9368 0 1 6558 6564
subst 6550 25 5 1125 9369
mp 37 1125 9370
intro 9371
dne 9372
mp 1613 1125 9373
intro 9374
mp 196 9367 9375
intro 9376
dne 9377
mp 1613 1125 9378
intro 9379
gen 9380
mp 111 1125 9381
intro 9382
dne 9383
intro 9384
intro 9385
gen 9386
gen 9387
mp 215 9299 9388
intro 9389
= 8 172
imp 9391 83
all 9392
imp 9393 83
imp 897 9394
all 9395
imp 210 9396
all 9397
imp 101 83
imp 9399 406
all 9400
ind 210
mp 101 1125 1775
intro 9403
dne 9404
intro 9405
gen 9406
mp 9401 9402 9407
= 25 232
imp 9409 83
all 9410
imp 9411 83
= 8 474
imp 9413 83
all 9414
imp 9415 83
spec 179 1 1125
spec 178 17 9417
spec 1974 1 1125
imp 1968 7511
spec 179 17 1125
spec 9420 1 9421
mp 125 9422 1125
subst 1572 197 5 8961 9423
mp 1613 1125 9424
intro 9425
mp 2432 9419 9426
mp 1463 9418 9427
subst 9416 197 5 8961 9428
mp 9412 1125 9429
intro 9430
gen 9431
mp 200 9300 9432
intro 9433
dne 9434
mp 9394 1125 9435
intro 9436
spec 101 6 1125
subst 3128 0 1 6558 9438
mp 9394 1125 9439
intro 9440
mp 196 9437 9441
intro 9442
dne 9443
intro 9444
gen 9445
intro 9446
gen 9447
mp 9398 9408 9448
mp 211 9390 9449
intro 9450
= 197 0
imp 9452 83
= 6 197
imp 9454 83
all 9455
imp 9456 83
imp 9453 9457
imp 202 9458
all 9459
imp 4906 83
= 0 197
imp 9462 83
all 9463
imp 9464 83
imp 9461 9465
ind 202
mp 4906 1125 1819
intro 9468
dne 9469
intro 9470
mp 9466 9467 9471
= 197 197
spec 9455 1 1125
refl 197
law 9475
mp 9473 9474 9476
intro 9477
intro 9478
intro 9479
gen 9480
mp 9460 9472 9481
mp 203 9451 9482
intro 9483
mp 190 9282 1125
spec 114 1 1125
spec 113 5 9486
mp 360 9487 5657
mp 208 9485 9488
mp 2439 2440 9489
intro 9490
intro 9491
gen 9492
gen 9493
mp 194 9484 9494
intro 9495
nz 1
law 9497
+ 5 197
= 9499 2544
+ 1 6
= 9501 1264
= 6 0
imp 9502 9503
+ 1 172
= 9505 13
= 172 5
imp 9506 9507
all 9508
spec 46 197 1125
spec 9509 0 9510
spec 9504 5 9511
+ 17 6
= 9513 1
+ 172 5
= 9515 1
subst 9516 5 2544 6657 1125
+ 51 13
= 1 9515
+ 3757 5
= 9520 1
+ 51 18
= 9522 220
refl 1290
law 9524
subst 9523 8 13 8249 9525
spec 3782 1 3783
subst 9521 1290 9518 9526 9527
= 9515 13
refl 7
law 9530
subst 9529 6 1288 3845 9531
subst 9516 1289 9518 9528 9532
subst 9519 7 9518 9533 9531
+ 5 220
+ 17 1288
= 9536 1
spec 3770 1 3776
subst 9537 1290 9518 9526 9538
= 9513 25
refl 9499
law 9541
subst 9540 197 220 2566 9542
subst 9514 9535 9518 9539 9543
subst 9514 9518 7 9534 9544
subst 9514 7 2544 9517 9545
mp 9500 9512 9546
mp 9452 9498 9547
mp 83 1125 9548
intro 9549
gen 9550
mp 183 1125 9551
intro 9552
dne 9553
intro 9554
gen 9555
mp 186 9496 9556
intro 9557
spec 1706 1 1125
+ 232 5
= 9560 197
subst 332 5 25 6536 2291
= 9560 1
+ 51 42
s 25
s 139
= 1 9566
= 9566 1
+ 42 51
+ 628 51
= 9570 1
+ 1 3757
= 9535 1290
spec 34 1 1125
spec 33 51 9574
spec 9573 17 9575
+ 1 3828
+ 5 2889
= 9578 8
spec 5888 51 5889
refl 9577
law 9581
subst 9579 3828 3757 9580 9582
= 6326 3772
spec 23 1 1125
spec 22 17 9585
spec 9584 51 9586
subst 9571 9577 9572 9583 9587
subst 9571 9572 9564 9576 9588
s 42
= 1 9570
+ 42 0
s 9592
+ 628 0
s 9594
= 9595 197
add0 42
law 9597
refl 9593
law 9599
subst 9596 9592 42 9598 9600
addS 42 0
law 9602
subst 9571 9593 9590 9601 9603
refl 9569
law 9605
subst 9591 9569 9590 9604 9606
= 9566 197
refl 9565
law 9609
subst 9608 25 42 5890 9610
subst 9568 9590 9569 9607 9611
subst 9568 9569 9564 9589 9612
subst 9567 9565 9564 9613 9610
+ 2860 5
= 9615 1
+ 51 139
= 9617 220
refl 3769
law 9619
subst 9618 25 42 5890 9620
= 9342 9318
spec 1292 17 1293
spec 9622 1 9623
subst 9616 3769 9564 9621 9624
= 9560 13
= 232 1
= 1 2889
= 2889 1
= 2898 197
refl 3832
law 9631
subst 9630 3831 17 5677 9632
addS 17 0
law 9634
subst 9629 3832 172 9633 9635
refl 3828
law 9637
subst 9628 3828 172 9636 9638
subst 9627 3828 3757 9580 9639
refl 173
law 9641
subst 9626 172 3757 9640 9642
subst 9563 3781 9564 9625 9643
subst 9563 9564 9565 9614 9644
subst 9561 25 5 9562 9645
mp 174 9559 9646
intro 9647
mp 1708 1125 9648
intro 9649
gen 9650
mp 111 1125 9651
intro 9652
dne 9653
intro 9654
gen 9655
gen 9656
mp 180 9558 9657
intro 9658
spec 134 1 1125
+ 117 5
= 9661 18
= 6848 117
= 6441 116
imp 9663 9664
= 6449 8
= 6448 5
imp 9666 9667
all 9668
spec 40 117 1125
spec 9669 17 9670
spec 9665 5 9671
+ 6441 17
= 9673 1
+ 1 628
+ 137 5
= 1 9676
= 9676 1
+ 566 5
= 9679 1
+ 5 5887
spec 3774 1 3775
spec 32 116 9682
+ 17 6441
= 9684 25
refl 3772
law 9686
subst 9685 117 5887 9321 9687
+ 17 132
= 6335 9689
spec 3878 116 3879
spec 9690 1 9691
subst 9680 3772 9681 9688 9692
subst 9680 9681 9675 9683 9693
= 9676 13
refl 163
law 9696
subst 9695 139 628 6180 9697
subst 9678 6326 9675 9694 9698
subst 9677 163 9675 9699 9697
+ 5887 5
+ 6231 17
= 9702 1
+ 1 139
+ 5 137
= 9705 8
refl 9704
law 9707
subst 9706 139 628 6180 9708
+ 6231 1
= 9710 6831
spec 22 116 9585
spec 9711 5 9712
subst 9703 9704 9675 9709 9713
= 9673 42
refl 9661
law 9716
subst 9715 117 5887 9321 9717
subst 9674 9701 9675 9714 9718
subst 9674 9675 163 9700 9719
subst 9674 163 18 1125 9720
mp 9662 9672 9721
mp 118 9660 9722
intro 9723
mp 136 1125 9724
intro 9725
gen 9726
mp 166 1125 9727
intro 9728
dne 9729
intro 9730
gen 9731
gen 9732
gen 9733
mp 171 9659 9734
intro 9735
= 2800 150
imp 9737 83
all 9738
imp 9739 83
= 2812 2639
imp 9741 83
all 9742
imp 9743 83
+ 2707 449
+ 2639 9745
= 9746 150
spec 9742 9745 1125
+ 2712 64
+ 2658 9749
= 9750 6742
= 1 6458
refl 6450
law 9753
subst 9752 6450 131 1125 9754
subst 3552 131 6450 9755 7660
* 6458 5
+ 2712 9757
+ 2658 9758
* 6458 1
= 9759 9760
= 1 6441
refl 117
law 9763
subst 9762 117 17 1125 9764
subst 312 17 117 9765 1813
= 9759 1
* 116 476
+ 2707 9768
+ 6815 9769
+ 64 9770
* 6450 117
* 6458 6441
= 1 9773
= 9773 1
* 6238 5887
+ 17 733
* 9777 6231
= 9778 1
+ 64 2707
+ 6815 9768
+ 9780 9781
+ 1782 2712
* 131 733
+ 6821 9784
+ 9783 9785
= 9786 1
+ 2707 9781
+ 64 9788
+ 2712 9785
+ 1782 9790
+ 1782 1
= 9791 9792
+ 2712 6826
+ 6821 2713
= 9794 9795
+ 9768 8
+ 9768 1
+ 5 9798
= 9797 9799
all 9800
spec 34 2707 1125
spec 9801 6815 9802
spec 9796 9768 9803
refl 9789
law 9805
subst 9793 9788 9770 9804 9806
+ 9783 1
+ 1782 2713
= 9808 9809
* 17 116
+ 9811 5
+ 9812 1
+ 9811 8
= 9813 9814
all 9815
spec 23 64 1125
spec 9816 2707 9817
spec 9810 9781 9818
subst 9787 9789 9771 9807 9819
* 5 5887
* 476 5887
+ 9821 9822
* 17 6231
* 733 6231
+ 9824 9825
= 9826 1
+ 9780 9822
+ 9783 9825
= 9829 9808
= 9825 1
+ 570 2639
+ 734 2658
= 9833 1
+ 6815 2639
+ 6821 2658
= 9836 6826
spec 6858 116 6859
refl 9835
law 9839
subst 9837 2639 9768 9838 9840
+ 1 2658
= 9833 9842
refl 9832
law 9844
subst 9843 570 6815 6860 9845
subst 9834 9835 9781 9841 9846
* 733 8
+ 734 736
= 9848 9849
spec 8538 1 8539
spec 9850 116 9851
subst 9831 9832 9781 9847 9852
refl 9828
law 9854
subst 9830 9822 9781 9853 9855
+ 1 9825
= 9826 9857
= 9824 1
+ 59 2707
+ 69 2712
= 9861 2714
refl 9860
law 9863
subst 9862 59 64 1788 9864
* 116 8
+ 152 314
= 9866 9867
all 9868
spec 74 5 1125
spec 9869 1 9870
spec 72 116 9871
subst 9859 9860 9780 9865 9872
refl 9823
law 9874
subst 9858 9821 9780 9873 9875
subst 9827 9828 9782 9856 9876
* 9777 1
+ 70 736
= 9878 9879
* 139 1
+ 314 59
= 9881 9882
all 9883
spec 80 5 1125
spec 9884 476 9885
spec 9880 5887 9886
subst 9779 9823 9782 9877 9887
subst 9779 9782 9771 9820 9888
* 6238 117
* 9777 6441
= 9891 9878
refl 9890
law 9893
subst 9892 117 5887 9321 9894
* 1 6441
= 9773 9896
spec 5960 5 5961
refl 9772
law 9899
subst 9897 6450 6238 9898 9900
subst 9775 9890 9776 9895 9901
subst 9775 9776 9771 9889 9902
subst 9774 9772 9771 9903 9900
+ 6815 2707
+ 64 9905
+ 9768 9906
+ 6821 2712
+ 1782 9908
+ 9784 9909
= 9910 1
+ 9768 9905
+ 64 9912
+ 9784 9908
+ 1782 9914
= 9915 9792
= 9914 1
+ 9768 2707
+ 6815 9918
+ 9784 2712
+ 6821 9920
= 9921 6826
+ 9784 1
+ 1 9784
= 9923 9924
spec 15 9768 1125
spec 9925 2707 9926
refl 9919
law 9928
subst 9922 9918 9769 9927 9929
+ 9784 6826
+ 6821 9923
= 9931 9932
* 476 2827
+ 9934 8
+ 9934 1
+ 5 9936
= 9935 9937
all 9938
spec 34 9768 1125
spec 9939 6815 9940
spec 9933 2707 9941
subst 9917 9919 9770 9930 9942
refl 9913
law 9944
subst 9916 9912 9770 9943 9945
+ 9784 9792
+ 1782 9923
= 9947 9948
spec 9939 64 9940
spec 9949 9905 9950
subst 9911 9913 9771 9946 9951
* 6450 1
+ 2707 9953
+ 9768 9954
+ 9784 9758
= 9956 9923
= 9758 1
+ 64 6815
+ 2707 9959
+ 1782 6821
+ 2712 9961
= 9962 1
+ 2707 6815
+ 64 9964
+ 2712 6821
+ 1782 9966
= 9967 9792
spec 2715 6815 2716
refl 9965
law 9970
subst 9968 9964 9905 9969 9971
+ 2712 9792
= 9973 9809
spec 9801 64 9802
spec 9974 6815 9975
subst 9963 9965 9906 9972 9976
= 9758 2713
= 9757 1
* 6238 1
* 9777 5
= 9981 1
+ 59 570
+ 69 734
= 9984 1
+ 64 570
+ 1782 734
= 9987 9792
refl 9986
law 9989
subst 9988 570 6815 6860 9990
= 9984 8507
refl 9983
law 9993
subst 9992 59 64 1788 9994
subst 9985 9986 9959 9991 9995
spec 9880 1 9886
subst 9982 9983 9959 9996 9997
= 9757 64
refl 9953
law 10000
subst 9999 6450 6238 9898 10001
subst 9979 9980 9959 9998 10002
refl 9954
law 10004
subst 9978 9953 9959 10003 10005
subst 9958 9960 9906 9977 10006
refl 9955
law 10008
subst 9957 9954 9906 10007 10009
+ 1 9758
= 9759 10011
+ 2639 9954
refl 10013
law 10014
subst 10012 2639 9768 9838 10015
subst 9767 9955 9907 10010 10016
subst 9767 9907 9771 9952 10017
subst 9767 9771 9772 9904 10018
subst 9761 117 17 9766 10019
subst 9751 6450 131 9756 10020
mp 9747 9748 10021
intro 10022
mp 9744 1125 10023
intro 10024
gen 10025
mp 120 1125 10026
intro 10027
dne 10028
mp 9740 1125 10029
intro 10030
gen 10031
mp 135 1125 10032
intro 10033
dne 10034
intro 10035
intro 10036
gen 10037
gen 10038
gen 10039
gen 10040
mp 162 9736 10041
intro 10042
+ 476 116
+ 10044 1
= 10045 137
imp 10046 83
all 10047
imp 10048 83
+ 733 131
+ 10050 1
= 10051 10044
imp 10052 83
all 10053
imp 10054 83
+ 10044 8
= 10056 137
spec 10053 8 1125
+ 10050 18
= 10059 5887
= 10059 6459
= 10059 1
+ 5 6780
+ 1 10063
+ 6450 117
+ 6458 6441
= 1 10066
= 10066 1
+ 6238 5887
+ 9777 6231
= 10070 1
+ 1 6780
+ 5 10072
spec 32 6780 9682
+ 476 5887
+ 5 10075
+ 733 6231
+ 17 10077
= 10078 25
= 10077 1
+ 1 10044
+ 5 10050
= 10082 8
spec 5960 116 5961
refl 10081
law 10085
subst 10083 10044 6780 10084 10086
+ 2827 8
+ 5 6090
= 10088 10089
all 10090
spec 34 476 1125
spec 10091 1 10092
spec 5844 116 10093
subst 10080 10081 10072 10087 10094
refl 10076
law 10096
subst 10079 10075 10072 10095 10097
+ 9777 1
+ 17 2063
= 10099 10100
spec 3878 476 3879
spec 10101 5887 10102
subst 10071 10076 10073 10098 10103
subst 10071 10073 10064 10074 10104
+ 6238 117
+ 9777 6441
= 10107 10099
refl 10106
law 10109
subst 10108 117 5887 9321 10110
+ 1 6441
= 10066 10112
refl 10065
law 10114
subst 10113 6450 6238 9898 10115
subst 10068 10106 10069 10111 10116
subst 10068 10069 10064 10105 10117
subst 10067 10065 10064 10118 10115
+ 6780 13
+ 6790 6306
= 10121 1
+ 1 6238
+ 116 10123
+ 5 9777
+ 131 10125
= 10126 1
+ 116 6238
+ 1 10128
+ 131 9777
+ 5 10130
= 10131 8
+ 131 25
= 10133 9689
spec 9331 5 9332
spec 10134 476 10135
refl 10129
law 10137
subst 10132 10128 10063 10136 10138
spec 9331 1 9332
spec 6832 6238 10140
subst 10127 10129 10064 10139 10141
+ 476 13
+ 116 10143
+ 733 6306
+ 131 10145
= 10146 132
= 10145 1
+ 1 6450
+ 5 6458
= 10150 8
refl 10149
law 10152
subst 10151 6450 6238 9898 10153
spec 5844 5 10093
subst 10148 10149 10123 10154 10155
refl 10144
law 10157
subst 10147 10143 10123 10156 10158
+ 6790 1
+ 131 2063
= 10160 10161
= 8294 9328
all 10163
spec 23 116 1125
spec 10164 476 10165
spec 10162 13 10166
subst 10122 10144 10124 10159 10167
subst 10122 10124 10064 10142 10168
+ 6780 8
+ 6790 18
= 10171 10160
refl 10170
law 10173
subst 10172 8 13 8249 10174
+ 1 18
= 10059 10176
refl 10056
law 10178
subst 10177 10044 6780 10084 10179
subst 10062 10170 10120 10175 10180
subst 10062 10120 10064 10169 10181
subst 10062 10064 10065 10119 10182
subst 10061 117 17 9766 10183
subst 10060 6450 131 9756 10184
mp 10057 10058 10185
intro 10186
mp 10055 1125 10187
intro 10188
gen 10189
mp 120 1125 10190
intro 10191
dne 10192
mp 10049 1125 10193
intro 10194
gen 10195
mp 135 1125 10196
intro 10197
dne 10198
intro 10199
intro 10200
gen 10201
gen 10202
gen 10203
gen 10204
mp 149 10043 10205
intro 10206
= 6830 17
spec 1947 8 1125
+ 476 18
= 10210 1
= 10210 13
= 1 6448
refl 6441
law 10214
subst 10213 6441 116 1125 10215
refl 116
law 10217
subst 3524 116 6441 10216 10218
+ 1 6231
+ 6448 5
= 1 10221
= 10221 1
+ 6347 5
= 10224 1
+ 5 2890
spec 32 131 9682
+ 17 6450
= 10228 25
spec 5833 1 5834
refl 6831
law 10231
subst 10229 132 2890 10230 10232
+ 17 1945
= 6348 10234
spec 3878 131 3879
spec 10235 1 10236
subst 10225 6831 10226 10233 10237
subst 10225 10226 10220 10227 10238
= 10221 13
spec 5833 5 5834
refl 6848
law 10242
subst 10240 6441 6231 10241 10243
subst 10223 9710 10220 10239 10244
subst 10222 6848 10220 10245 10243
+ 131 13
+ 476 6306
= 10248 1
+ 5 6448
= 10250 8
refl 10112
law 10252
subst 10251 6441 6231 10241 10253
spec 5845 1 5846
spec 9330 5 10255
subst 10249 10112 10220 10254 10256
= 10210 1945
refl 6830
law 10259
subst 10258 8 13 8249 10260
subst 10211 10247 10220 10257 10261
subst 10211 10220 6848 10246 10262
subst 10212 6441 116 10219 10263
subst 10211 117 17 9766 10264
mp 10208 10209 10265
intro 10266
mp 1949 1125 10267
intro 10268
gen 10269
mp 120 1125 10270
intro 10271
dne 10272
mp 6382 1125 10273
intro 10274
gen 10275
mp 120 1125 10276
intro 10277
dne 10278
intro 10279
intro 10280
gen 10281
gen 10282
gen 10283
mp 130 10207 10284
intro 10285
= 2544 1
spec 110 0 1125
= 3831 1
subst 10289 5 1 1125 3835
mp 10287 10288 10290
intro 10291
intro 10292
gen 10293
gen 10294
mp 115 10286 10295
intro 10296
= 1377 197
spec 104 51 1125
= 1 6
subst 10300 197 220 2566 9476
subst 2542 220 197 10301 2539
mp 10298 10299 10302
intro 10303
gen 10304
mp 107 10297 10305
intro 10306
spec 99 1 1125
mp 3 10308 7345
intro 10309
gen 10310
mp 102 10307 10311
intro 10312
= 1264 1
spec 94 0 1125
mp 10314 10315 2548
intro 10316
gen 10317
mp 97 10313 10318
intro 10319
* 1 0
= 10321 0
spec 89 0 1125
mul0 1
law 10324
mp 10322 10323 10325
intro 10326
gen 10327
mp 92 10320 10328
intro 10329
spec 84 51 1125
mp 53 10331 3222
intro 10332
gen 10333
mp 87 10330 10334
intro 10335
* 601 5
= 10337 1
* 1 18
* 5 601
= 10340 1
+ 1785 64
+ 2707 1782
= 10343 1
+ 70 64
+ 152 1782
= 10346 7006
spec 66 1 1125
spec 65 5 10348
refl 10345
law 10350
subst 10347 64 59 10349 10351
+ 1 1782
= 10343 10353
spec 65 17 10348
refl 10342
law 10356
subst 10354 1785 70 10355 10357
subst 10344 10345 77 10352 10358
* 5 117
+ 2707 59
= 10360 10361
spec 73 17 3229
spec 10362 5 10363
subst 10341 10342 77 10359 10364
* 601 1
* 1 601
= 10366 10367
spec 66 18 1125
spec 10368 1 10369
subst 10338 10339 77 10365 10370
gen 10371
gen 10372
gen 10373
mp 81 10336 10374
intro 10375
* 17 9499
* 17 197
+ 69 10378
= 10377 10379
imp 72 10380
all 10381
* 5 1264
+ 59 4959
= 10383 10384
ind 72
* 17 2544
= 10387 1
= 69 1
+ 59 0
+ 69 0
= 10391 255
= 1 4963
refl 4959
law 10394
subst 10393 4959 0 4968 10395
refl 10390
law 10397
subst 10392 0 4959 10396 10398
= 1 10391
add0 59
law 10401
subst 10400 10390 59 10402 10398
subst 10389 10390 10384 10399 10403
= 10387 70
refl 10383
law 10406
subst 10405 1264 1 2548 10407
subst 10388 59 10384 10404 10408
mp 10385 10386 10409
* 116 9513
= 10411 1
* 17 9
s 18
* 116 10414
= 10415 1
+ 68 17
* 116 18
+ 10418 116
= 10419 1
+ 71 17
+ 280 152
+ 10422 116
= 10423 1
+ 70 17
+ 69 10425
+ 152 116
+ 280 10427
= 10428 281
* 116 6
= 1 10430
mulS 17 1
law 10432
refl 10378
law 10434
subst 10431 10378 10425 10433 10435
refl 10426
law 10437
subst 10429 10425 10378 10436 10438
+ 10422 1
+ 280 7006
= 10440 10441
+ 7389 1
+ 502 8
= 10443 10444
all 10445
spec 23 69 1125
spec 10446 70 10447
spec 10442 17 10448
subst 10424 10426 10379 10439 10449
= 10419 5887
refl 10417
law 10452
subst 10451 68 71 1125 10453
subst 10420 10421 10379 10450 10454
mulS 17 8
law 10456
subst 10416 10417 10379 10455 10457
= 10411 314
addS 5 1
law 10460
refl 10377
law 10462
subst 10459 9499 9 10461 10463
subst 10412 10413 10379 10458 10464
intro 10465
gen 10466
mp 10382 10410 10467
gen 10468
gen 10469
mp 75 10376 10470
intro 10471
* 5 197
* 197 5
= 10473 10474
imp 65 10475
all 10476
= 10321 48
ind 65
= 4959 1
subst 2372 48 0 2371 2374
subst 10480 0 48 10481 10325
mp 10478 10479 10482
* 17 6
= 10484 1
+ 59 5
+ 69 17
= 10487 1
+ 64 5
* 6 17
= 1 10490
spec 62 1 1125
spec 61 5 10492
refl 10474
law 10494
subst 10491 10474 10489 10493 10495
= 10487 42
refl 10486
law 10498
subst 10497 59 64 1125 10499
subst 10488 10489 10474 10496 10500
mulS 5 1
law 10502
subst 10485 10486 10474 10501 10503
intro 10504
gen 10505
mp 10477 10483 10506
gen 10507
mp 67 10472 10508
intro 10509
* 6 197
+ 10473 197
= 10511 10512
imp 61 10513
all 10514
+ 10321 0
= 9099 10516
ind 61
= 9103 1
= 1 4960
add0 10321
law 10521
refl 10516
law 10523
subst 10520 10516 10321 10522 10524
= 1 4959
refl 10321
law 10527
subst 10526 10321 0 10325 10528
subst 1769 10321 10516 10525 10529
subst 10519 0 10516 10530 9107
mp 10517 10518 10531
* 172 6
= 10533 1
+ 7552 172
= 10535 1
+ 60 6
+ 69 5
+ 10538 172
= 10539 1
+ 60 5
s 10541
+ 10538 17
s 10543
= 10544 1
+ 10486 1
s 10546
+ 10487 5
s 10548
= 10549 1
+ 10486 197
+ 10487 6
= 10552 9501
= 1 10484
refl 10473
law 10555
subst 10554 10473 10486 10503 10556
refl 10551
law 10558
subst 10553 10486 10473 10557 10559
= 1 10552
addS 10486 1
law 10562
subst 10561 10551 10547 10563 10559
subst 10550 10551 10512 10560 10564
= 10544 197
+ 10538 1
+ 255 5
= 10567 10568
+ 7343 1
+ 281 5
= 10570 10571
all 10572
spec 29 59 1125
spec 10573 1 10574
spec 10569 5 10575
refl 10542
law 10577
subst 10566 10541 10546 10576 10578
subst 10545 10547 10512 10565 10579
addS 60 5
law 10581
subst 10540 10542 10512 10580 10582
= 10535 9505
subst 10584 58 60 1125 9226
subst 10536 10537 10512 10583 10585
mulS 6 1
law 10587
subst 10534 9224 10512 10586 10588
intro 10589
gen 10590
mp 10515 10532 10591
gen 10592
mp 63 10510 10593
intro 10594
* 51 197
= 10596 197
imp 56 10597
all 10598
* 51 0
= 10600 0
ind 56
mul0 51
law 10603
mp 10601 10602 10604
* 51 6
= 10606 1
+ 55 51
+ 1320 51
= 10609 1
+ 55 0
s 10611
+ 1320 0
s 10613
= 10614 1
subst 2558 55 1 1125 2561
= 10614 197
add0 55
law 10618
refl 10612
law 10620
subst 10617 10611 55 10619 10621
subst 10615 2527 197 10616 10622
addS 55 0
law 10624
subst 10610 10612 197 10623 10625
mulS 51 1
law 10627
subst 10607 10608 197 10626 10628
intro 10629
gen 10630
mp 10599 10605 10631
mp 57 10595 10632
intro 10633
= 3218 1
+ 10321 1
+ 4959 5
= 10637 1
= 10637 13
refl 10636
law 10640
subst 10639 10321 0 10325 10641
subst 10638 2 1 7345 10642
mulS 1 0
law 10644
subst 10635 10636 1 10643 10645
gen 10646
mp 54 10634 10647
intro 10648
* 0 197
= 10650 0
imp 49 10651
all 10652
= 883 0
ind 49
mp 10654 10655 3375
* 0 6
= 10657 1
+ 48 0
+ 680 0
= 10660 1
add0 48
law 10662
subst 10661 48 0 1125 10663
mulS 0 1
law 10665
subst 10658 10659 0 10664 10666
intro 10667
gen 10668
mp 10653 10656 10669
mp 50 10649 10670
intro 10671
= 117 25
imp 10673 4995
= 132 8
imp 10675 5070
all 10676
spec 40 17 1125
spec 10677 5 10678
spec 10674 1 10679
= 628 1
spec 14 5 2538
subst 10681 13 8 10682 1125
subst 6543 42 8 10683 5890
mp 36 10680 10684
intro 10685
gen 10686
gen 10687
gen 10688
mp 47 10672 10689
intro 10690
+ 17 197
= 10692 9499
imp 10693 37
imp 38 10694
all 10695
= 2544 1264
imp 10697 108
ind 38
subst 10289 1264 1 2548 1125
subst 518 2544 1 10700 6657
intro 10701
mp 10698 10699 10702
= 9565 9
inj 25 8
law 10705
+ 116 6
= 10707 1
subst 10708 9499 9 10461 1125
= 1 10707
addS 17 1
law 10711
refl 10692
law 10713
subst 10710 10692 9565 10712 10714
subst 9568 10692 9 10709 10715
mp 10704 10706 10716
mp 36 1125 10717
intro 10718
intro 10719
gen 10720
mp 10696 10703 10721
gen 10722
gen 10723
mp 41 10691 10724
intro 10725
+ 116 18
= 10727 1
+ 601 5
= 10729 1
+ 6306 1
+ 17 117
= 618 10732
spec 3878 17 3879
spec 10733 1 10734
= 10729 13
refl 19
law 10737
subst 10736 18 6306 6312 10738
subst 10730 10731 31 10735 10739
= 1 10729
+ 601 1
+ 116 25
= 10742 10743
spec 6850 5 6851
spec 10744 1 10745
subst 10741 19 20 10746 10738
subst 10728 19 31 10740 10747
gen 10748
gen 10749
gen 10750
mp 35 10726 10751
intro 10752
+ 17 13
+ 139 17
= 1 10755
spec 6850 1 6851
spec 3877 5 10757
refl 26
law 10759
subst 10756 26 10754 10758 10760
= 10727 117
refl 20
law 10763
subst 10762 8 13 8249 10764
subst 10728 10754 26 10761 10765
subst 10730 20 26 10766 10746
gen 10767
gen 10768
gen 10769
mp 30 10753 10770
intro 10771
+ 18 197
+ 17 9499
= 10773 10774
imp 21 10775
all 10776
+ 8 0
+ 5 1264
= 10778 10779
ind 21
+ 18 0
= 10782 1
= 18 25
= 1 2544
refl 1264
law 10786
subst 10785 1264 1 2548 10787
subst 10784 1 1264 10788 6659
add0 8
law 10790
subst 10783 8 10779 10789 10791
mp 10780 10781 10792
+ 601 6
= 10794 1
s 19
s 10729
= 10797 1
s 20
s 10727
= 10800 1
+ 17 9
+ 116 10414
= 10803 117
= 1 9513
subst 10805 9499 9 10461 9542
refl 10802
law 10807
subst 10804 9 9499 10806 10808
= 1 10803
addS 17 8
law 10811
subst 10810 10802 10799 10812 10808
subst 10801 10802 10774 10809 10813
= 10797 197
refl 10796
law 10816
subst 10815 19 20 1125 10817
subst 10798 10799 10774 10814 10818
addS 18 1
law 10820
subst 10795 10796 10774 10819 10821
intro 10822
gen 10823
mp 10777 10793 10824
gen 10825
gen 10826
mp 24 10772 10827
intro 10828
+ 197 5
= 9499 10830
imp 14 10831
all 10832
= 1264 2
ind 14
= 1 8284
refl 2
law 10837
subst 10836 2 1 7345 10838
subst 10287 1 2 10839 2548
mp 10834 10835 10840
= 10414 1
s 13
+ 6 17
= 1 10844
spec 11 1 1125
spec 10 5 10846
refl 10830
law 10848
subst 10845 10830 10843 10847 10849
= 10414 197
refl 9
law 10852
subst 10851 8 13 1125 10853
subst 10842 10843 10830 10850 10854
subst 9514 9 10830 10855 10461
intro 10856
gen 10857
mp 10833 10841 10858
gen 10859
mp 16 10829 10860
intro 10861
+ 6 197
s 9499
= 10863 10864
imp 10 10865
all 10866
+ 197 0
= 10868 2543
ind 10
+ 6 0
= 10871 1
subst 9454 1 1264 10788 9476
add0 197
law 10874
subst 10872 197 2543 10873 10875
mp 10869 10870 10876
+ 172 6
= 10878 1
s 7
s 9515
= 10881 1
s 9
s 10414
= 10884 197
refl 10883
law 10886
subst 10885 9 9499 10806 10887
= 10881 197
refl 10880
law 10890
subst 10889 7 9 1125 10891
subst 10882 10883 10864 10888 10892
addS 6 1
law 10894
subst 10879 10880 10864 10893 10895
intro 10896
gen 10897
mp 10867 10877 10898
gen 10899
mp 12 10862 10900
intro 10901
+ 0 197
= 10903 197
imp 3 10904
all 10905
= 3370 0
ind 3
mp 10907 10908 3372
+ 0 6
= 10910 1
s 2
s 8284
= 10913 197
refl 10912
law 10915
subst 10914 2 1 1125 10916
addS 0 1
law 10918
subst 10911 10912 197 10917 10919
intro 10920
gen 10921
mp 10906 10909 10922
mp 4 10902 10923"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → ((n0 = (Nat.succ (Nat.succ 0))) → False)) → ((((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → ((n0 = (Nat.succ (Nat.succ 0))) → False)) ∧ (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))))))) :=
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
