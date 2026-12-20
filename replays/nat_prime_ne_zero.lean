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
= 3 0
imp 26 7
imp 25 27
all 28"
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
= 8 6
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
= 0 1
+ 51 1
= 134 5
imp 135 89
all 136
imp 137 89
imp 133 89
imp 138 139
hyp
spec 131 0 141
spec 140 1 142
s 51
+ 144 1
= 145 5
imp 146 89
all 147
imp 148 89
= 134 144
imp 150 89
all 151
imp 152 89
imp 149 138
imp 153 154
= 134 17
imp 156 89
all 157
imp 158 89
imp 98 138
imp 159 160
all 161
spec 115 51 141
spec 162 144 163
spec 155 1 164
spec 92 51 141
mp 153 165 166
= 59 17
imp 168 89
all 169
imp 170 89
= 1 51
imp 172 89
= 1 5
imp 173 174
imp 171 175
all 176
imp 177 89
imp 149 178
mp 149 141 141
intro 180
intro 181
mp 179 141 182
intro 183
dne 184
mp 149 167 185
mp 138 143 186
refl 1
law 188
subst 174 1 0 141 189
mp 133 187 190
intro 191
intro 192
gen 193
intro 194
= 124 17
imp 196 89
all 197
imp 198 89
spec 121 5 141
= 8 17
imp 201 89
all 202
imp 203 89
s 102
+ 205 1
= 206 17
imp 207 89
all 208
imp 209 89
= 206 5
imp 211 89
all 212
imp 213 89
imp 98 214
imp 210 215
v n4
s 217
+ 218 1
= 219 17
imp 220 89
all 221
imp 222 89
= 219 5
imp 224 89
all 225
imp 226 89
imp 98 227
imp 223 228
all 229
spec 115 6 141
spec 230 1 231
spec 216 5 232
mp 128 233 141
spec 100 1 141
spec 99 5 235
= 1 17
refl 5
law 238
subst 237 5 1 141 239
mp 174 236 240
mp 204 234 241
mp 199 200 242
intro 243
intro 244
gen 245
gen 246
mp 132 195 247
intro 248
s 1
= 250 0
nz 1
law 252
+ 5 250
+ 5 0
= 254 255
+ 1 6
+ 1 0
= 257 258
= 6 0
imp 259 260
+ 1 123
= 262 13
= 123 5
imp 263 264
all 265
spec 46 250 141
spec 266 0 267
spec 261 5 268
+ 17 6
= 270 1
+ 123 5
= 272 1
+ 17 0
= 1 274
add0 5
law 276
refl 255
law 278
subst 275 255 5 277 279
subst 273 5 255 280 141
+ 51 13
= 1 272
+ 51 5
+ 284 1
+ 51 17
+ 286 5
= 287 1
+ 51 8
+ 51 18
= 290 134
= 25 42
spec 15 5 141
spec 292 1 293
refl 289
law 295
subst 291 8 13 294 296
+ 286 1
+ 51 25
= 298 299
= 285 289
all 301
spec 23 51 141
spec 302 5 303
spec 300 1 304
subst 288 289 282 297 305
= 272 13
= 123 1
+ 5 51
spec 292 51 293
+ 17 51
= 1 311
= 311 1
s 255
s 274
= 315 250
refl 314
law 317
subst 316 255 5 277 318
addS 5 0
law 320
subst 313 314 6 319 321
refl 309
law 323
subst 312 309 6 322 324
subst 308 309 284 310 325
refl 7
law 327
subst 307 6 284 326 328
subst 273 285 282 306 329
subst 283 7 282 330 328
+ 5 134
+ 17 284
= 333 1
+ 17 134
= 335 299
+ 102 8
+ 5 103
= 337 338
all 339
spec 34 5 141
spec 340 51 341
spec 336 1 342
subst 334 289 282 297 343
= 270 25
= 6 1
+ 1 51
spec 15 1 141
spec 14 51 348
= 1 309
= 309 1
s 258
= 314 250
add0 1
law 354
refl 352
law 356
subst 353 258 1 355 357
addS 1 0
law 359
subst 351 352 250 358 360
refl 347
law 362
subst 350 347 250 361 363
subst 346 347 134 349 364
refl 254
law 366
subst 345 250 134 365 367
subst 271 332 282 344 368
subst 271 282 7 331 369
subst 271 7 255 281 370
mp 256 269 371
mp 251 253 372
mp 89 141 373
intro 374
gen 375
mp 119 141 376
intro 377
dne 378
intro 379
gen 380
mp 122 249 381
intro 382
+ 217 1
= 384 17
imp 385 89
all 386
imp 387 89
v n5
+ 389 1
= 390 102
imp 391 89
all 392
imp 393 89
+ 217 8
= 395 17
spec 392 8 141
+ 389 18
= 398 1
= 1 102
+ 217 5
= 1 401
refl 103
law 403
subst 402 103 17 141 404
refl 17
law 406
subst 400 17 103 405 407
= 398 13
= 1 217
+ 389 17
= 1 411
refl 401
law 413
subst 412 401 102 141 414
refl 102
law 416
subst 410 102 401 415 417
+ 5 217
+ 1 419
+ 401 1
+ 411 5
= 1 422
= 422 1
+ 419 1
+ 17 389
+ 426 5
= 427 1
+ 1 217
+ 5 429
spec 340 1 341
spec 32 217 431
+ 5 384
+ 389 5
+ 17 434
= 435 25
+ 1 389
= 390 437
spec 15 217 141
spec 438 1 439
refl 433
law 441
subst 436 384 429 440 442
+ 426 1
+ 17 390
= 444 445
+ 102 5
+ 447 1
= 448 337
all 449
spec 23 5 141
spec 450 217 451
spec 446 1 452
subst 428 433 430 443 453
subst 428 430 420 432 454
= 422 13
spec 438 5 439
refl 421
law 458
subst 456 401 419 457 459
subst 424 425 420 455 460
subst 423 421 420 461 459
+ 217 13
+ 5 17
+ 389 464
= 465 1
+ 1 401
+ 5 411
= 468 8
refl 467
law 470
subst 469 401 419 457 471
+ 389 8
+ 5 390
= 473 474
v n6
+ 476 8
+ 476 1
+ 5 478
= 477 479
all 480
spec 34 217 141
spec 481 1 482
spec 475 5 483
subst 466 467 420 472 484
= 398 390
refl 395
law 487
subst 486 8 13 294 488
subst 399 463 420 485 489
subst 399 420 421 462 490
subst 409 401 102 418 491
subst 399 103 17 408 492
mp 396 397 493
intro 494
mp 394 141 495
intro 496
gen 497
mp 106 141 498
intro 499
dne 500
mp 388 141 501
intro 502
gen 503
mp 106 141 504
intro 505
dne 506
intro 507
intro 508
gen 509
gen 510
gen 511
mp 116 383 512
intro 513
= 255 1
spec 96 0 141
= 274 1
subst 517 5 1 141 277
mp 515 516 518
intro 519
intro 520
gen 521
gen 522
mp 101 514 523
intro 524
= 347 250
spec 90 51 141
= 1 6
refl 250
law 529
subst 528 250 134 365 530
subst 351 134 250 531 349
mp 526 527 532
intro 533
gen 534
mp 93 525 535
intro 536
* 69 250
* 5 250
* 17 539
= 538 540
imp 84 541
all 542
* 59 0
* 1 0
* 5 545
= 544 546
ind 84
* 69 0
= 549 1
* 5 0
* 17 0
= 552 70
= 1 551
mul0 1
law 555
refl 545
law 557
subst 554 545 0 556 558
refl 551
law 560
subst 553 0 545 559 561
= 1 552
mul0 5
law 564
subst 563 551 0 565 561
subst 133 551 546 562 566
mul0 59
law 568
subst 550 0 546 567 569
mp 547 548 570
* 102 17
* 572 6
= 573 1
+ 82 69
* 572 5
+ 576 572
= 577 1
+ 83 69
* 102 69
+ 580 572
= 581 1
+ 59 5
* 17 583
+ 69 17
* 102 585
* 102 1
= 586 587
* 17 6
= 1 589
mulS 5 1
law 591
refl 539
law 593
subst 590 539 583 592 594
refl 584
law 596
subst 588 583 539 595 597
= 1 586
+ 69 1
* 102 600
+ 580 587
= 601 602
* 217 8
* 217 5
* 217 1
+ 605 606
= 604 607
all 608
spec 74 17 141
spec 609 59 610
spec 603 5 611
subst 599 584 579 612 597
subst 582 584 540 598 613
+ 1 572
= 577 615
refl 575
law 617
subst 616 82 83 141 618
subst 578 579 540 614 619
mulS 69 1
law 621
subst 574 575 540 620 622
intro 623
gen 624
mp 543 571 625
gen 626
gen 627
mp 87 537 628
intro 629
+ 102 17
* 631 5
= 632 1
* 1 18
* 5 631
= 635 1
* 1 17
+ 637 64
* 5 102
* 5 17
+ 639 640
= 641 1
+ 70 64
* 102 5
+ 644 640
+ 644 1
= 645 646
spec 66 1 141
spec 65 5 648
refl 643
law 650
subst 647 64 59 649 651
+ 1 640
= 641 653
spec 65 17 648
refl 638
law 656
subst 654 637 70 655 657
subst 642 643 77 652 658
* 5 103
+ 639 59
= 660 661
spec 74 1 141
spec 73 17 663
spec 662 5 664
subst 636 638 77 659 665
* 631 1
* 1 631
= 667 668
spec 66 18 141
spec 669 1 670
subst 633 634 77 666 671
gen 672
gen 673
gen 674
mp 81 630 675
intro 676
* 17 254
* 17 250
+ 69 679
= 678 680
imp 72 681
all 682
* 5 258
+ 59 551
= 684 685
ind 72
* 17 255
= 688 1
= 69 1
+ 59 0
+ 69 0
= 692 600
refl 691
law 694
subst 693 0 551 566 695
= 1 692
add0 59
law 698
subst 697 691 59 699 695
subst 690 691 685 696 700
= 688 70
refl 684
law 703
subst 702 258 1 355 704
subst 689 59 685 701 705
mp 686 687 706
* 102 270
= 708 1
* 17 9
s 18
* 102 711
= 712 1
+ 68 17
* 102 18
+ 715 102
= 716 1
+ 71 17
+ 572 644
+ 719 102
= 720 1
+ 70 17
+ 69 722
+ 644 102
+ 572 724
+ 572 1
= 725 726
* 102 6
= 1 728
mulS 17 1
law 730
refl 679
law 732
subst 729 679 722 731 733
refl 723
law 735
subst 727 722 679 734 736
+ 719 1
+ 572 646
= 738 739
* 217 102
+ 741 5
+ 742 1
+ 741 8
= 743 744
all 745
spec 23 69 141
spec 746 70 747
spec 740 17 748
subst 721 723 680 737 749
+ 1 102
= 716 751
refl 714
law 753
subst 752 68 71 141 754
subst 717 718 680 750 755
mulS 17 8
law 757
subst 713 714 680 756 758
= 708 587
addS 5 1
law 761
refl 678
law 763
subst 760 254 9 762 764
subst 709 710 680 759 765
intro 766
gen 767
mp 683 707 768
gen 769
gen 770
mp 75 677 771
intro 772
* 250 5
= 539 774
imp 65 775
all 776
= 545 48
ind 65
= 551 1
* 0 5
= 1 781
spec 49 1 141
refl 48
law 784
subst 782 48 0 783 785
subst 780 0 48 786 556
mp 778 779 787
= 589 1
= 585 1
+ 64 5
* 6 17
= 1 792
spec 62 1 141
spec 61 5 794
refl 774
law 796
subst 793 774 791 795 797
= 585 42
refl 583
law 800
subst 799 59 64 141 801
subst 790 791 774 798 802
subst 789 583 774 803 592
intro 804
gen 805
mp 777 788 806
gen 807
mp 67 773 808
intro 809
* 6 250
+ 539 250
= 811 812
imp 61 813
all 814
* 250 0
+ 545 0
= 816 817
ind 61
* 6 0
= 820 1
+ 551 0
= 1 822
add0 545
law 824
refl 817
law 826
subst 823 817 545 825 827
subst 133 545 817 828 559
mul0 250
law 830
subst 821 0 817 829 831
mp 818 819 832
* 123 6
= 834 1
+ 58 6
* 123 5
+ 837 123
= 838 1
+ 60 6
+ 69 5
+ 841 123
= 842 1
+ 60 5
s 844
+ 841 17
s 846
= 847 1
+ 583 1
s 849
+ 585 5
s 851
= 852 1
+ 583 250
+ 585 6
= 855 257
refl 854
law 857
subst 856 583 539 595 858
= 1 855
addS 583 1
law 861
subst 860 854 850 862 858
subst 853 854 812 859 863
= 847 250
+ 841 1
+ 600 5
= 866 867
+ 572 5
+ 869 1
+ 726 5
= 870 871
all 872
spec 29 59 141
spec 873 1 874
spec 868 5 875
refl 845
law 877
subst 865 844 849 876 878
subst 848 850 812 864 879
addS 60 5
law 881
subst 843 845 812 880 882
= 838 262
refl 836
law 885
subst 884 58 60 141 886
subst 839 840 812 883 887
mulS 6 1
law 889
subst 835 836 812 888 890
intro 891
gen 892
mp 815 833 893
gen 894
mp 63 810 895
intro 896
* 51 250
= 898 250
imp 56 899
all 900
* 51 0
= 902 0
ind 56
mul0 51
law 905
mp 903 904 906
* 51 6
= 908 1
+ 55 51
* 51 5
+ 911 51
= 912 1
+ 55 0
s 914
+ 911 0
s 916
= 917 1
s 55
s 911
= 920 250
refl 919
law 922
subst 921 55 1 141 923
= 917 250
add0 55
law 926
refl 915
law 928
subst 925 914 55 927 929
subst 918 919 250 924 930
addS 55 0
law 932
subst 913 915 250 931 933
mulS 51 1
law 935
subst 909 910 250 934 936
intro 937
gen 938
mp 901 907 939
mp 57 897 940
intro 941
* 5 51
= 943 1
+ 545 1
+ 551 5
= 946 1
spec 3 1 141
= 946 13
refl 945
law 950
subst 949 545 0 556 951
subst 947 2 1 948 952
mulS 1 0
law 954
subst 944 945 1 953 955
gen 956
mp 54 942 957
intro 958
* 0 250
= 960 0
imp 49 961
all 962
* 0 0
= 964 0
ind 49
mul0 0
law 967
mp 965 966 968
* 0 6
= 970 1
+ 48 0
+ 781 0
= 973 1
add0 48
law 975
subst 974 48 0 141 976
mulS 0 1
law 978
subst 971 972 0 977 979
intro 980
gen 981
mp 963 969 982
mp 50 959 983
intro 984
= 103 25
= 102 17
imp 986 987
= 384 8
= 217 5
imp 989 990
all 991
spec 40 17 141
spec 992 5 993
spec 988 1 994
= 447 1
+ 5 102
= 997 1
spec 14 5 348
subst 998 13 8 999 141
= 103 751
spec 15 17 141
spec 1001 1 1002
subst 996 42 8 1000 1003
mp 36 995 1004
intro 1005
gen 1006
gen 1007
gen 1008
mp 47 985 1009
intro 1010
+ 17 250
= 1012 254
imp 1013 37
imp 38 1014
all 1015
= 255 258
imp 1017 94
ind 38
= 17 1
subst 517 258 1 355 141
subst 1020 255 1 1021 280
intro 1022
mp 1018 1019 1023
s 25
= 1025 9
inj 25 8
law 1027
s 447
= 1029 1
+ 102 6
= 1031 1
subst 1032 254 9 762 141
= 1 1031
addS 17 1
law 1035
refl 1012
law 1037
subst 1034 1012 1025 1036 1038
subst 1030 1012 9 1033 1039
mp 1026 1028 1040
mp 36 141 1041
intro 1042
intro 1043
gen 1044
mp 1016 1024 1045
gen 1046
gen 1047
mp 41 1011 1048
intro 1049
+ 102 18
= 1051 1
+ 631 5
= 1053 1
+ 464 1
+ 17 102
+ 1056 1
+ 17 103
= 1057 1058
spec 450 17 451
spec 1059 1 1060
= 1053 13
spec 1001 5 1002
refl 19
law 1064
subst 1062 18 464 1063 1065
subst 1054 1055 31 1061 1066
= 1 1053
+ 631 1
+ 102 25
= 1069 1070
= 421 395
all 1072
spec 23 17 141
spec 1073 5 1074
spec 1071 1 1075
subst 1068 19 20 1076 1065
subst 1052 19 31 1067 1077
gen 1078
gen 1079
gen 1080
mp 35 1050 1081
intro 1082
+ 17 13
+ 447 17
= 1 1085
spec 1073 1 1074
spec 449 5 1087
refl 26
law 1089
subst 1086 26 1084 1088 1090
= 1051 103
refl 20
law 1093
subst 1092 8 13 294 1094
subst 1052 1084 26 1091 1095
subst 1054 20 26 1096 1076
gen 1097
gen 1098
gen 1099
mp 30 1083 1100
intro 1101
+ 18 250
+ 17 254
= 1103 1104
imp 21 1105
all 1106
+ 8 0
+ 5 258
= 1108 1109
ind 21
+ 18 0
= 1112 1
= 18 25
= 1 255
refl 258
law 1116
subst 1115 258 1 355 1117
refl 8
law 1119
subst 1114 1 258 1118 1120
add0 8
law 1122
subst 1113 8 1109 1121 1123
mp 1110 1111 1124
+ 631 6
= 1126 1
s 19
s 1053
= 1129 1
s 20
s 1051
= 1132 1
+ 17 9
+ 102 711
= 1135 103
= 1 270
subst 1137 254 9 762 367
refl 1134
law 1139
subst 1136 9 254 1138 1140
= 1 1135
addS 17 8
law 1143
subst 1142 1134 1131 1144 1140
subst 1133 1134 1104 1141 1145
= 1129 250
refl 1128
law 1148
subst 1147 19 20 141 1149
subst 1130 1131 1104 1146 1150
addS 18 1
law 1152
subst 1127 1128 1104 1151 1153
intro 1154
gen 1155
mp 1107 1125 1156
gen 1157
gen 1158
mp 24 1102 1159
intro 1160
+ 250 5
= 254 1162
imp 14 1163
all 1164
= 258 2
ind 14
+ 0 5
= 1 1168
refl 2
law 1170
subst 1169 2 1 948 1171
subst 515 1 2 1172 355
mp 1166 1167 1173
= 711 1
s 13
+ 6 17
= 1 1177
spec 11 1 141
spec 10 5 1179
refl 1162
law 1181
subst 1178 1162 1176 1180 1182
= 711 250
refl 9
law 1185
subst 1184 8 13 141 1186
subst 1175 1176 1162 1183 1187
subst 271 9 1162 1188 762
intro 1189
gen 1190
mp 1165 1174 1191
gen 1192
mp 16 1161 1193
intro 1194
+ 6 250
s 254
= 1196 1197
imp 10 1198
all 1199
+ 250 0
= 1201 352
ind 10
+ 6 0
= 1204 1
= 6 250
subst 1206 1 258 1118 530
add0 250
law 1208
subst 1205 250 352 1207 1209
mp 1202 1203 1210
+ 123 6
= 1212 1
s 7
s 272
= 1215 1
s 9
s 711
= 1218 250
refl 1217
law 1220
subst 1219 9 254 1138 1221
= 1215 250
refl 1214
law 1224
subst 1223 7 9 141 1225
subst 1216 1217 1197 1222 1226
addS 6 1
law 1228
subst 1213 1214 1197 1227 1229
intro 1230
gen 1231
mp 1200 1211 1232
gen 1233
mp 12 1195 1234
intro 1235
+ 0 250
= 1237 250
imp 3 1238
all 1239
+ 0 0
= 1241 0
ind 3
add0 0
law 1244
mp 1242 1243 1245
+ 0 6
= 1247 1
s 2
s 1168
= 1250 250
refl 1249
law 1252
subst 1251 2 1 141 1253
addS 0 1
law 1255
subst 1248 1249 250 1254 1256
intro 1257
gen 1258
mp 1240 1246 1259
mp 4 1236 1260"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((n0 = 0) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((n0 = 0) → False))) :=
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
