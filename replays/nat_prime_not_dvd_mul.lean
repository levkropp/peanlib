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
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
= 27 11
imp 34 7
all 35
imp 36 7
imp 37 7
* 28 11
= 27 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 38 44
imp 33 45
imp 26 46
all 47
all 48
all 49"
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
hyp
imp 792 406
imp 406 792
imp 827 89
imp 826 828
imp 372 797
all 830
imp 507 765
imp 249 832
all 833
= 59 156
imp 835 89
all 836
imp 837 89
imp 838 249
imp 249 838
imp 840 89
imp 839 841
imp 842 89
imp 834 843
all 844
spec 823 5 825
spec 845 1 846
spec 821 17 847
imp 765 89
= 1 137
imp 849 850
imp 507 851
s 51
+ 853 1
= 854 137
imp 855 89
all 856
imp 857 89
all 852
imp 859 89
imp 858 860
mp 859 825 825
intro 862
intro 863
mp 861 825 864
intro 865
dne 866
spec 852 1 867
mp 372 868 825
mp 849 869 825
subst 372 1 122 870 825
mp 494 825 871
intro 872
dne 873
intro 874
intro 875
gen 876
mp 831 848 877
mp 826 825 825
intro 879
intro 880
mp 829 878 881
intro 882
dne 883
mp 792 884 825
mp 406 825 885
intro 886
intro 887
intro 888
intro 889
gen 890
gen 891
gen 892
intro 893
imp 753 249
imp 249 753
imp 896 89
imp 895 897
* 122 137
= 59 899
imp 900 89
all 901
imp 902 89
imp 903 368
imp 368 903
imp 905 89
imp 904 906
imp 907 89
imp 834 908
imp 838 372
imp 372 838
imp 911 89
imp 910 912
imp 913 89
imp 799 914
all 915
spec 811 5 825
spec 916 17 917
spec 909 1 918
mp 815 919 825
mp 895 825 825
intro 921
intro 922
mp 898 920 923
intro 924
dne 925
* 5 17
* 1 122
= 316 928
spec 66 17 825
spec 929 5 930
subst 429 69 927 931 825
mp 753 926 932
intro 933
mp 816 825 934
= 1 536
refl 69
law 937
subst 936 69 927 931 938
= 70 122
imp 940 89
all 941
imp 942 89
= 70 158
imp 944 89
all 945
imp 946 89
imp 943 947
spec 795 1 825
spec 794 5 949
spec 948 17 950
mp 249 951 825
subst 429 927 69 939 952
intro 953
mp 817 935 954
intro 955
intro 956
gen 957
gen 958
gen 959
mp 824 894 960
intro 961
* 17 51
spec 53 17 825
= 59 158
imp 965 89
all 966
imp 967 89
imp 368 776
imp 249 969
all 970
imp 971 89
imp 772 972
imp 973 89
imp 974 89
imp 97 975
imp 976 89
= 55 122
imp 978 89
all 979
imp 980 89
imp 372 776
imp 368 982
all 983
imp 984 89
imp 981 985
imp 986 89
imp 987 89
imp 772 988
imp 989 89
= 59 594
imp 991 89
all 992
imp 993 89
* 137 51
= 59 995
imp 996 89
all 997
imp 998 89
imp 994 999
imp 838 1000
imp 990 1001
= 55 137
imp 1003 89
all 1004
imp 1005 89
imp 507 776
imp 372 1007
all 1008
imp 1009 89
imp 1006 1010
imp 1011 89
imp 1012 89
imp 981 1013
imp 1014 89
= 59 963
imp 1016 89
all 1017
imp 1018 89
imp 748 1019
imp 753 1020
imp 1015 1021
all 1022
imp 729 372
imp 507 1024
all 1025
imp 1026 89
imp 720 1027
imp 1028 89
imp 1029 89
imp 724 1030
imp 1031 89
imp 743 753
imp 748 1033
imp 1032 1034
all 1035
all 1036
spec 760 1 825
spec 759 5 1038
spec 1037 51 1039
spec 1023 17 1040
spec 1002 1 1041
spec 787 1 825
spec 786 5 1043
mp 799 1044 825
mp 977 1042 1045
* 1 17
= 1047 70
spec 966 17 825
= 1 158
spec 929 1 930
refl 70
law 1052
subst 1050 70 1047 1051 1053
mp 1048 1049 1054
intro 1055
mp 968 1046 1056
mp 803 1057 825
subst 429 963 17 964 1058
intro 1059
mp 804 825 1060
= 70 137
imp 1062 89
all 1063
imp 1064 89
= 70 467
imp 1066 89
all 1067
imp 1068 89
imp 1065 1069
spec 794 17 949
spec 1070 5 1071
mp 368 1072 825
intro 1073
mp 805 1061 1074
intro 1075
intro 1076
gen 1077
gen 1078
gen 1079
mp 812 962 1080
intro 1081
= 469 536
imp 1083 89
all 1084
imp 1085 89
* 122 64
= 1087 69
spec 1084 64 825
* 137 927
= 1090 1
* 316 5
* 467 17
= 1093 1047
refl 1092
law 1095
subst 1094 316 17 825 1096
= 1 1093
* 467 1
* 137 59
= 1099 1100
* 434 1
* 433 59
= 1102 1103
all 1104
spec 86 122 825
spec 1105 1 1106
spec 1101 5 1107
subst 1098 1092 1087 1108 1096
subst 1091 1092 69 1097 1109
mp 1088 1089 1110
intro 1111
mp 1086 825 1112
intro 1113
gen 1114
mp 397 825 1115
intro 1116
dne 1117
intro 1118
gen 1119
gen 1120
gen 1121
mp 796 1082 1122
intro 1123
spec 97 5 825
mp 772 825 1125
spec 97 1 825
mp 97 825 1127
spec 763 1 825
spec 762 51 1129
spec 830 1 825
mp 368 1131 825
mp 249 1132 825
mp 765 1130 1133
intro 1134
intro 1135
gen 1136
mp 779 1128 1137
intro 1138
mp 782 1126 1139
intro 1140
intro 1141
gen 1142
gen 1143
mp 788 1124 1144
intro 1145
spec 92 5 825
subst 406 5 1 825 1147
intro 1148
gen 1149
gen 1150
mp 764 1146 1151
intro 1152
imp 334 89
* 122 725
= 59 1155
imp 1156 89
all 1157
imp 1158 89
* 122 433
= 59 1160
imp 1161 89
all 1162
imp 1163 89
v n7
* 137 1165
= 59 1166
imp 1167 89
all 1168
imp 1169 89
* 137 725
= 59 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 249
imp 1170 1176
all 1177
imp 1178 89
imp 1164 1179
imp 1180 89
imp 1181 89
imp 1159 1182
imp 1183 89
imp 1184 89
all 1185
v n8
* 433 1187
= 59 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 373
all 1193
imp 1194 89
imp 249 1195
imp 1196 89
imp 1197 89
imp 1170 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
* 5 122
* 5 137
spec 695 1205 825
spec 1203 1204 1206
= 70 899
imp 1208 89
all 1209
imp 1210 89
= 316 1160
imp 1212 89
all 1213
imp 1214 89
= 316 1155
imp 1216 89
all 1217
imp 1218 89
mp 1181 825 825
intro 1220
intro 1221
mp 1183 825 1222
intro 1223
dne 1224
mp 1178 825 825
intro 1226
intro 1227
mp 1180 1225 1228
intro 1229
dne 1230
spec 1177 17 1231
= 739 739
spec 1217 433 825
refl 739
law 1235
mp 1233 1234 1236
intro 1237
mp 1219 1232 1238
= 744 744
spec 1213 137 825
refl 744
law 1242
mp 1240 1241 1243
intro 1244
mp 1215 1239 1245
* 137 433
= 316 1247
imp 1248 89
all 1249
imp 1250 89
= 70 1247
imp 1252 89
all 1253
imp 1254 89
= 469 5
imp 1256 89
all 1257
imp 1258 89
imp 406 1259
imp 494 1260
= 436 17
imp 1262 89
all 1263
imp 1264 89
= 436 5
imp 1266 89
all 1267
imp 1268 89
imp 429 1269
imp 1265 1270
all 1271
spec 700 17 825
spec 1272 5 1273
spec 1261 899 1274
= 316 1171
imp 1276 89
all 1277
imp 1278 89
= 316 1166
imp 1280 89
all 1281
imp 1282 89
* 433 1165
= 59 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 368
imp 1192 1289
= 70 1171
imp 1291 89
all 1292
imp 1293 89
all 1290
imp 1295 89
imp 1294 1296
= 70 1166
imp 1298 89
all 1299
imp 1300 89
imp 1297 89
imp 1302 89
imp 1301 1303
mp 1302 825 825
intro 1305
intro 1306
mp 1304 825 1307
intro 1308
dne 1309
mp 1295 825 825
intro 1311
intro 1312
mp 1297 1310 1313
intro 1314
dne 1315
spec 1290 17 1316
mp 1283 1317 825
mp 1279 1318 825
mp 398 1275 1319
* 433 725
= 59 1321
imp 1322 89
all 1323
imp 1324 89
* 433 17
* 1326 1
= 1327 434
imp 1328 89
all 1329
imp 1330 89
imp 429 1331
* 725 17
* 1333 1
* 725 5
= 1334 1335
imp 1336 89
all 1337
imp 1338 89
imp 429 1339
all 1340
spec 709 122 825
spec 1341 1 1342
spec 1332 137 1343
= 59 1165
imp 1345 89
all 1346
imp 1347 89
= 59 1187
imp 1349 89
all 1350
imp 1351 89
imp 1348 729
imp 1352 1353
= 436 725
imp 1355 89
all 1356
imp 1357 89
all 1354
imp 1359 89
imp 1358 1360
= 436 1165
imp 1362 89
all 1363
imp 1364 89
imp 1361 89
imp 1366 89
imp 1365 1367
mp 1366 825 825
intro 1369
intro 1370
mp 1368 825 1371
intro 1372
dne 1373
mp 1359 825 825
intro 1375
intro 1376
mp 1361 1374 1377
intro 1378
dne 1379
spec 1354 1 1380
= 1099 1166
imp 1382 89
all 1383
imp 1384 89
imp 647 89
= 137 0
imp 1387 89
imp 1331 429
imp 1388 1389
= 433 0
imp 1391 89
imp 1339 429
imp 1392 1393
all 1394
spec 715 122 825
spec 1395 1 1396
spec 1390 725 1397
mp 1386 1398 825
= 1 467
refl 316
law 1401
subst 1400 316 5 825 1402
mp 1301 825 825
intro 1404
intro 1405
mp 1304 825 1406
intro 1407
dne 1408
subst 1192 5 316 1403 1409
mp 1385 1399 1410
mp 1348 1381 1411
= 1099 1171
imp 1413 89
all 1414
imp 1415 89
spec 1390 433 1397
mp 1386 1417 825
mp 1294 825 825
intro 1419
intro 1420
mp 1297 1310 1421
intro 1422
dne 1423
subst 1288 5 316 1403 1424
mp 1416 1418 1425
mp 729 1412 1426
mp 507 1344 1427
subst 1325 316 5 825 1428
mp 1255 1320 1429
mp 1251 825 1430
intro 1431
gen 1432
mp 405 1246 1433
intro 1434
dne 1435
mp 1211 825 1436
intro 1437
gen 1438
mp 1186 1207 1439
intro 1440
dne 1441
mp 753 825 1442
intro 1443
= 1 749
= 928 0
refl 5
law 1447
subst 335 5 0 825 1448
spec 49 17 825
subst 1446 0 5 1449 1450
refl 927
law 1452
subst 1445 927 0 1451 1453
spec 102 1 825
subst 429 0 927 1454 1455
mp 753 825 1456
intro 1457
mp 1154 1444 1458
intro 1459
dne 1460
intro 1461
intro 1462
intro 1463
gen 1464
gen 1465
gen 1466
gen 1467
gen 1468
mp 761 1153 1469
intro 1470
spec 396 1 825
= 137 203
imp 1473 89
all 1474
spec 208 122 825
mp 1386 1476 825
= 158 17
* 158 203
= 1479 230
* 156 203
* 122 203
= 1481 1482
= 156 122
imp 1483 1484
* 433 122
* 1486 203
= 1487 231
= 1486 5
imp 1488 1489
all 1490
spec 239 158 825
spec 1491 17 1492
spec 1485 1 1493
* 156 1
= 1495 316
* 156 433
= 1497 1
* 594 5
* 433 137
* 1500 17
= 1501 1
* 1 433
= 436 1503
spec 66 137 825
spec 1504 17 1505
subst 1502 156 744 1506 825
* 5 899
= 1 1501
* 899 5
* 1247 17
= 1511 1
* 122 1205
* 137 739
= 1514 1
* 1204 137
* 744 1
* 17 469
= 1517 1518
* 158 1
* 122 59
= 1520 1521
all 1522
spec 86 5 825
spec 1523 122 1524
spec 1519 137 1525
* 158 137
= 1497 1503
* 1 137
= 469 1529
spec 66 122 825
spec 1530 5 1531
refl 1527
law 1533
subst 1528 158 1204 1532 1534
= 1 1497
* 137 70
= 1495 1537
spec 1105 5 1106
spec 1538 137 1539
subst 1536 1527 1513 1540 1534
subst 1515 1527 1516 1535 1541
subst 1515 1516 1508 1526 1542
* 122 467
* 137 1326
= 1545 469
spec 1504 5 1505
refl 1544
law 1548
subst 1546 467 1205 1547 1549
* 1247 1
* 137 436
= 1551 1552
spec 1105 137 1106
spec 1553 5 1554
subst 1512 1544 1513 1550 1555
subst 1512 1513 1508 1543 1556
= 1501 1047
spec 1504 122 1505
refl 1499
law 1560
subst 1558 594 899 1559 1561
subst 1502 1510 1508 1557 1562
subst 1509 1499 1508 1563 1561
subst 1498 1516 1508 1526 1535
subst 1498 1508 1499 1564 1565
subst 1498 1499 744 1507 1566
subst 1496 137 203 825 1567
mp 1480 1494 1568
mp 1478 825 1569
intro 1570
gen 1571
mp 1475 1477 1572
intro 1573
dne 1574
mp 426 1472 1575
intro 1576
mp 398 825 1577
intro 1578
gen 1579
mp 705 825 1580
intro 1581
dne 1582
intro 1583
intro 1584
gen 1585
gen 1586
gen 1587
mp 716 1471 1588
intro 1589
* 594 1
= 1591 156
imp 1592 89
all 1593
imp 1594 89
spec 1593 1 825
= 1499 1
* 122 70
* 137 158
= 1599 469
refl 1598
law 1601
subst 1600 70 5 825 1602
* 1 749
= 1 1599
= 1599 1
* 122 1047
* 137 1204
= 1608 1
* 1 536
* 5 594
= 1611 59
spec 1530 17 1531
refl 1610
law 1614
subst 1612 536 749 1613 1615
* 928 17
* 1205 1
* 5 469
= 1618 1619
spec 86 1 825
spec 85 122 1621
spec 1620 17 1622
* 316 17
* 467 122
= 1625 928
spec 1530 1 1531
refl 1624
law 1628
subst 1626 316 928 1627 1629
= 1 1625
spec 1101 17 1107
subst 1631 1624 1607 1632 1629
subst 1609 1624 1617 1630 1633
subst 1609 1617 1610 1623 1634
subst 1609 1610 1604 1616 1635
subst 1600 70 1047 1051 1602
subst 1606 1607 1604 1636 1637
subst 1605 1598 1604 1638 1602
* 749 1
= 1510 1
* 17 928
= 1513 1
* 1047 122
* 1204 1
* 5 316
= 1645 1646
spec 85 17 1621
spec 1647 122 1648
* 70 122
= 1527 1529
refl 1650
law 1652
subst 1651 70 1047 1051 1653
= 1 1527
all 1101
spec 86 17 825
spec 1656 1 1657
spec 1522 122 1658
subst 1655 1650 1642 1659 1653
subst 1643 1650 1644 1654 1660
subst 1643 1644 1604 1649 1661
* 17 316
= 1544 316
refl 1663
law 1665
subst 1664 316 928 1627 1666
* 899 1
* 122 469
= 1668 1669
spec 1656 122 1657
spec 1670 1 1671
subst 1641 1663 1642 1667 1672
subst 1641 1642 1604 1662 1673
= 1499 64
refl 702
law 1676
subst 1675 536 749 1613 1677
subst 1597 1640 1604 1674 1678
subst 1597 1604 1598 1639 1679
subst 1597 1598 158 1603 1680
mp 703 1596 1681
intro 1682
mp 1595 825 1683
intro 1684
gen 1685
mp 428 825 1686
intro 1687
dne 1688
intro 1689
gen 1690
gen 1691
gen 1692
mp 710 1590 1693
intro 1694
= 469 17
imp 1696 89
all 1697
imp 1698 89
= 436 122
imp 1700 89
all 1701
imp 1702 89
= 1100 17
spec 1701 59 825
* 433 69
= 1706 1
* 1326 5
= 1708 1
= 1708 64
refl 1099
law 1711
subst 1710 467 122 825 1712
subst 1709 316 17 825 1713
= 1 1708
* 433 70
= 1327 1716
* 1335 1
* 725 59
= 1718 1719
all 1720
spec 86 137 825
spec 1721 5 1722
spec 1717 1 1723
subst 1715 1099 1100 1724 1712
subst 1707 1099 17 1714 1725
mp 1704 1705 1726
intro 1727
mp 1703 825 1728
intro 1729
gen 1730
mp 397 825 1731
intro 1732
dne 1733
mp 1699 825 1734
intro 1735
gen 1736
mp 397 825 1737
intro 1738
dne 1739
intro 1740
intro 1741
gen 1742
gen 1743
gen 1744
mp 701 1695 1745
intro 1746
= 25 17
imp 1748 89
all 1749
imp 1750 89
= 123 122
imp 1752 89
all 1753
imp 1754 89
imp 507 373
all 1756
imp 1757 89
imp 249 1758
imp 1759 89
imp 1760 89
imp 372 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1755 1766
= 25 137
imp 1768 89
all 1769
imp 1770 89
imp 1771 690
all 1772
spec 693 5 825
spec 1773 5 1774
spec 1767 1 1775
spec 107 5 825
mp 1751 1776 1777
gen 1778
gen 1779
mp 696 1747 1780
intro 1781
= 25 272
imp 1783 89
all 1784
imp 1785 89
imp 1786 690
all 1787
all 1788
imp 693 1789
all 1790
= 25 0
imp 1792 89
all 1793
imp 1794 89
imp 1795 690
all 1796
all 1797
ind 693
imp 368 250
all 1800
imp 1801 89
imp 92 1802
imp 1803 89
imp 1804 89
imp 249 1805
imp 1806 89
spec 688 1 825
= 70 17
imp 1809 89
all 1810
imp 1811 89
imp 368 368
imp 249 1813
all 1814
imp 1815 89
imp 1812 1816
imp 1817 89
imp 1818 89
imp 429 1819
imp 1820 89
spec 244 5 825
mp 1795 1822 825
subst 335 5 0 1823 1448
spec 258 1 825
subst 1821 0 5 1824 1825
mp 1807 1808 1826
intro 1827
intro 1828
gen 1829
gen 1830
mp 1798 1799 1831
= 1 5
imp 309 1833
= 317 17
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 294 1839
imp 1840 89
imp 315 1841
imp 1842 89
imp 1834 1843
imp 1844 89
imp 1845 89
all 1846
spec 360 1 825
spec 359 5 1848
imp 677 89
all 1850
imp 1851 89
imp 524 89
all 1853
= 8 137
imp 1855 89
all 1856
imp 1857 89
= 25 433
imp 1859 89
all 1860
imp 1861 89
imp 1862 690
= 25 725
imp 1864 89
all 1865
imp 1866 89
imp 1867 690
all 1868
spec 1869 1 825
spec 1863 17 1870
= 7 567
imp 1872 89
all 1873
imp 1874 89
spec 363 1 825
spec 362 122 1876
= 123 567
imp 1878 89
all 1879
imp 1880 89
= 138 5
imp 1882 89
all 1883
imp 1884 89
imp 1885 196
imp 657 1886
= 589 17
imp 1888 89
all 1889
imp 1890 89
= 589 5
imp 1892 89
all 1893
imp 1894 89
imp 118 1895
imp 1891 1896
all 1897
spec 135 203 825
spec 1898 17 1899
spec 1887 272 1900
mp 1842 825 825
intro 1902
intro 1903
mp 1844 825 1904
intro 1905
dne 1906
= 0 17
imp 1908 89
= 2 122
imp 1910 89
all 1911
imp 1912 89
= 0 1
imp 1914 89
imp 1915 264
imp 112 1916
spec 220 0 825
spec 1917 17 1918
spec 112 17 825
mp 1913 1919 1920
refl 0
law 1922
subst 201 0 17 825 1923
mp 309 825 1924
intro 1925
mp 1909 1921 1926
mp 315 1907 1927
mp 294 825 825
intro 1929
intro 1930
mp 1840 1928 1931
intro 1932
dne 1933
mp 294 1901 1934
mp 1881 1935 825
mp 1875 1877 1936
mp 1858 1871 1937
imp 729 508
all 1939
imp 1940 89
imp 372 1941
imp 1942 89
imp 1943 89
imp 507 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
spec 1947 1 825
= 17 122
imp 1387 1951
= 260 433
imp 1953 89
all 1954
imp 1955 89
+ 436 122
= 1957 137
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 593 1962
imp 1963 89
imp 1956 1964
imp 1965 89
imp 1952 1966
imp 1967 89
imp 729 249
imp 372 1969
all 1970
imp 1971 89
imp 507 1972
imp 1973 89
imp 1974 89
imp 368 1975
imp 1976 89
imp 1977 1946
imp 1968 1978
= 5 137
imp 1391 1980
= 260 725
imp 1982 89
all 1983
imp 1984 89
= 179 725
imp 1986 89
all 1987
imp 1988 89
* 725 1
+ 1990 17
= 1991 433
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1985 1998
imp 1999 89
imp 1981 2000
imp 2001 89
imp 1348 249
imp 368 2003
all 2004
imp 2005 89
imp 729 2006
imp 2007 89
imp 2008 89
imp 249 2009
imp 2010 89
imp 1348 1969
all 2012
imp 2013 89
imp 507 2014
imp 2015 89
imp 2016 89
imp 729 2017
imp 2018 89
imp 2011 2019
imp 2002 2020
all 2021
= 725 0
imp 2023 648
= 260 1165
imp 2025 89
all 2026
imp 2027 89
= 179 1165
imp 2029 89
all 2030
imp 2031 89
* 1165 1
+ 2033 17
= 2034 122
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2028 2041
imp 2042 89
imp 2024 2043
imp 2044 89
imp 1352 249
imp 368 2046
all 2047
imp 2048 89
imp 1348 2049
imp 2050 89
imp 2051 89
imp 249 2052
imp 2053 89
imp 1352 382
all 2055
imp 2056 89
imp 368 2057
imp 2058 89
imp 2059 89
imp 1348 2060
imp 2061 89
imp 2054 2062
imp 2045 2063
all 2064
all 2065
spec 682 122 825
spec 2066 17 2067
spec 2022 5 2068
spec 1979 1 2069
mp 669 2070 825
mp 524 2071 825
mp 677 1950 2072
intro 2073
mp 1949 825 2074
intro 2075
gen 2076
mp 1854 1938 2077
intro 2078
dne 2079
mp 1852 825 2080
intro 2081
gen 2082
mp 1847 1849 2083
intro 2084
dne 2085
mp 690 825 2086
intro 2087
subst 1821 0 5 1449 1825
mp 1807 1808 2089
intro 2090
mp 690 825 2091
intro 2092
mp 1154 2088 2093
intro 2094
dne 2095
intro 2096
gen 2097
gen 2098
intro 2099
gen 2100
mp 1791 1832 2101
mp 694 1782 2102
intro 2103
imp 507 1969
all 2105
imp 2106 89
imp 507 2107
imp 2108 89
imp 2109 89
imp 372 2110
imp 2111 89
imp 2112 1946
imp 729 373
all 2114
imp 2115 89
imp 249 2116
imp 2117 89
imp 2118 89
imp 507 2119
imp 2120 89
imp 368 1969
all 2122
imp 2123 89
imp 507 2124
imp 2125 89
imp 2126 89
imp 249 2127
imp 2128 89
imp 2121 2129
all 2130
spec 393 17 825
spec 2131 122 2132
spec 2113 1 2133
+ 137 436
= 445 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
+ 137 1335
+ 433 1990
= 2143 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 1977 2112
imp 2151 2152
* 1165 5
+ 433 2154
+ 122 2033
= 2155 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 507 2003
all 2164
imp 2165 89
imp 729 2166
imp 2167 89
imp 2168 89
imp 372 2169
imp 2170 89
imp 2171 2011
imp 2163 2172
all 2173
* 1187 5
+ 137 2175
* 1187 1
+ 122 2177
= 2176 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 372 2046
all 2186
imp 2187 89
imp 1348 2188
imp 2189 89
imp 2190 89
imp 368 2191
imp 2192 89
imp 2193 2054
imp 2185 2194
all 2195
all 2196
spec 529 122 825
spec 2197 5 2198
spec 2174 17 2199
spec 2153 1 2200
imp 1387 310
+ 436 5
= 2203 137
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 603 2208
imp 2209 89
imp 1956 2210
imp 2211 89
imp 2202 2212
imp 2213 89
+ 17 1335
= 2215 2144
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2214 2222
imp 334 850
= 345 433
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 344 2229
imp 2230 89
imp 340 2231
imp 2232 89
imp 2224 2233
imp 2234 89
+ 725 316
= 417 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2235 2243
all 2244
spec 645 17 825
spec 2245 122 2246
spec 2223 5 2247
mp 669 2248 825
mp 2142 2201 2249
mp 524 2250 825
mp 516 2134 2251
intro 2252
intro 2253
gen 2254
gen 2255
gen 2256
gen 2257
mp 683 2104 2258
intro 2259
imp 309 201
+ 158 1
= 2262 137
imp 2263 89
imp 535 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 315 2269
imp 2270 89
imp 2261 2271
imp 2272 89
imp 2273 89
all 2274
= 295 433
imp 2276 89
imp 294 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 340 2282
imp 2283 89
imp 554 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
spec 562 17 825
spec 2289 5 2290
+ 433 469
= 468 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
spec 2297 1 825
+ 5 70
* 17 0
+ 122 2302
= 2301 2303
spec 637 0 825
= 417 1
+ 158 17
= 2307 1
* 122 0
+ 137 2309
= 1 2310
= 2310 1
+ 122 0
add0 122
law 2314
= 2310 138
mul0 17
law 2317
refl 2303
law 2319
subst 2316 2302 0 2318 2320
subst 2312 2313 122 2315 2321
subst 2311 2303 122 2322 2320
= 5 122
imp 309 2324
= 179 122
imp 2326 89
all 2327
imp 2328 89
+ 316 17
= 2330 137
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 315 2337
imp 2338 89
imp 2325 2339
imp 2340 89
imp 647 334
= 157 433
imp 2343 89
imp 603 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 653 2349
imp 2350 89
imp 2342 2351
imp 2352 89
imp 647 850
+ 469 5
= 2355 433
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 535 2360
imp 2361 89
imp 653 2362
imp 2363 89
imp 2354 2364
imp 2365 89
imp 2366 2263
imp 2353 2367
imp 1387 334
= 7 725
imp 2370 89
all 2371
imp 2372 89
+ 1326 1
= 2374 725
imp 2375 89
imp 2373 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1956 2381
imp 2382 89
imp 2369 2383
imp 2384 89
= 1 433
imp 1387 2386
= 2203 725
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 603 2392
imp 2393 89
imp 1956 2394
imp 2395 89
imp 2387 2396
imp 2397 89
imp 2398 605
imp 2385 2399
all 2400
= 537 1165
imp 2402 89
imp 535 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 315 2408
imp 2409 89
imp 531 2410
imp 2411 89
= 1 725
imp 309 2413
= 317 1165
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 294 2419
imp 2420 89
imp 315 2421
imp 2422 89
imp 2414 2423
imp 2424 89
= 295 725
imp 2425 2426
imp 2412 2427
all 2428
all 2429
spec 633 122 825
spec 2430 17 2431
spec 2401 1 2432
spec 2368 5 2433
mp 2273 2434 825
mp 2341 2435 825
subst 2308 122 2303 2323 2436
+ 1047 5
= 1 2307
= 2307 42
refl 345
law 2441
subst 2440 70 1047 1051 2442
subst 2439 345 2438 2443 2442
+ 5 1047
= 25 42
spec 15 5 825
spec 2446 1047 2447
= 417 25
refl 2301
law 2450
subst 2449 70 1047 1051 2451
subst 2306 2445 2438 2448 2452
subst 2306 2438 345 2444 2453
subst 2306 345 2303 2437 2454
mp 2304 2305 2455
intro 2456
mp 639 2300 2457
intro 2458
mp 2299 825 2459
intro 2460
gen 2461
mp 2275 2291 2462
intro 2463
dne 2464
intro 2465
gen 2466
gen 2467
gen 2468
mp 646 2260 2469
intro 2470
imp 647 309
+ 594 1
= 2473 433
imp 2474 89
imp 603 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 653 2480
imp 2481 89
imp 2472 2482
imp 2483 89
imp 2366 541
imp 2484 2485
imp 653 2486
imp 2398 608
imp 2385 2488
imp 1956 2489
all 2490
imp 2426 89
imp 294 2492
imp 2493 89
imp 2425 2494
imp 2412 2495
imp 315 2496
all 2497
all 2498
spec 627 122 825
spec 2499 17 2500
spec 2491 5 2501
spec 2487 1 2502
mp 315 2503 1927
mp 548 2504 825
mp 328 2505 825
mp 296 825 825
intro 2507
intro 2508
mp 298 2506 2509
intro 2510
dne 2511
mp 296 825 2512
intro 2513
+ 536 5
= 2515 1
mp 311 825 825
intro 2517
intro 2518
mp 327 825 2519
intro 2520
dne 2521
mp 309 2522 825
spec 3 1 825
= 2515 13
= 536 1
* 0 5
spec 49 5 825
= 536 1047
subst 2529 17 0 825 938
subst 2526 2527 0 2528 2530
refl 295
law 2532
subst 2525 69 0 2531 2533
subst 2516 2 1 2524 2534
subst 2516 1 122 2523 2535
mp 296 825 2536
intro 2537
mp 711 2514 2538
intro 2539
dne 2540
intro 2541
intro 2542
gen 2543
gen 2544
gen 2545
gen 2546
mp 634 2471 2547
intro 2548
mp 545 825 825
intro 2550
intro 2551
mp 547 825 2552
intro 2553
dne 2554
mp 315 2555 825
= 2515 137
imp 2557 89
imp 657 2558
imp 2559 89
= 658 433
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 657 2565
imp 2566 89
imp 593 2562
imp 2568 89
+ 1500 1
= 2570 725
imp 2571 89
imp 2373 2572
imp 2573 89
= 122 1
imp 648 89
imp 2575 2576
= 179 433
imp 2578 89
all 2579
imp 2580 89
+ 594 5
= 2582 433
imp 2583 89
imp 2581 2584
imp 2585 89
= 589 725
imp 2587 89
all 2588
imp 2589 89
+ 1500 17
= 2591 725
imp 2592 89
imp 2590 2593
imp 2594 89
+ 434 1
= 2596 725
imp 2597 89
imp 2373 2598
imp 2599 89
= 137 5
imp 2601 611
imp 2602 89
imp 2600 2603
imp 2595 2604
= 568 1165
imp 2606 89
all 2607
imp 2608 89
* 725 433
+ 2610 122
= 2611 1165
imp 2612 89
imp 2609 2613
imp 2614 89
= 7 1165
imp 2616 89
all 2617
imp 2618 89
+ 1335 1
= 2620 1165
imp 2621 89
imp 2619 2622
imp 2623 89
= 433 5
imp 2575 89
imp 2625 2626
imp 2627 89
imp 2624 2628
imp 2615 2629
all 2630
= 589 1187
imp 2632 89
all 2633
imp 2634 89
* 1165 725
+ 2636 17
= 2637 1187
imp 2638 89
imp 2635 2639
imp 2640 89
= 7 1187
imp 2642 89
all 2643
imp 2644 89
+ 2154 1
= 2646 1187
imp 2647 89
imp 2645 2648
imp 2649 89
= 725 5
imp 2651 611
imp 2652 89
imp 2650 2653
imp 2641 2654
all 2655
all 2656
v n9
= 589 2658
imp 2659 89
all 2660
imp 2661 89
* 1187 122
+ 2663 17
= 2664 2658
imp 2665 89
imp 2662 2666
imp 2667 89
= 7 2658
imp 2669 89
all 2670
imp 2671 89
+ 2175 1
= 2673 2658
imp 2674 89
imp 2672 2675
imp 2676 89
imp 2677 613
imp 2668 2678
all 2679
all 2680
all 2681
v n10
= 595 2683
imp 2684 89
imp 593 2685
imp 2686 89
= 604 2683
imp 2688 89
imp 603 2689
imp 2690 89
imp 2691 613
imp 2687 2692
all 2693
all 2694
all 2695
all 2696
spec 620 433 825
spec 2697 137 2698
spec 2682 122 2699
spec 2657 5 2700
spec 2631 1 2701
spec 2605 17 2702
mp 2586 2703 825
mp 2569 2704 825
mp 648 825 825
intro 2706
intro 2707
mp 2577 2705 2708
intro 2709
dne 2710
subst 2574 5 17 2711 825
intro 2712
mp 593 825 825
mp 2561 2714 825
intro 2715
mp 2569 2713 2716
mp 599 825 2717
intro 2718
gen 2719
mp 2563 825 2720
intro 2721
dne 2722
intro 2723
mp 2564 825 825
intro 2725
intro 2726
mp 2566 825 2727
intro 2728
dne 2729
mp 2564 2724 2730
intro 2731
mp 657 825 825
intro 2733
intro 2734
mp 2566 825 2735
intro 2736
dne 2737
mp 657 2732 2738
intro 2739
imp 647 1980
imp 653 2567
imp 2742 89
imp 2741 2743
mp 2742 825 825
intro 2745
intro 2746
mp 2744 825 2747
intro 2748
dne 2749
mp 653 2750 825
mp 2567 2740 2751
intro 2752
mp 538 825 825
intro 2754
intro 2755
mp 540 825 2756
intro 2757
dne 2758
mp 538 2753 2759
intro 2760
mp 535 825 825
intro 2762
intro 2763
mp 540 825 2764
intro 2765
dne 2766
mp 535 2761 2767
intro 2768
mp 541 2769 825
mp 2560 825 2770
intro 2771
gen 2772
mp 543 2556 2773
intro 2774
dne 2775
intro 2776
intro 2777
intro 2778
gen 2779
gen 2780
gen 2781
gen 2782
mp 628 2549 2783
intro 2784
= 433 203
imp 2786 89
all 2787
spec 265 137 825
= 260 272
imp 2790 89
all 2791
imp 2792 89
= 260 567
imp 2794 89
all 2795
imp 2796 89
= 568 5
imp 2798 89
all 2799
imp 2800 89
imp 2801 264
imp 2797 2802
imp 118 264
imp 340 2804
all 2805
spec 135 51 825
spec 2806 178 2807
spec 2803 137 2808
imp 112 270
spec 185 0 825
spec 2810 17 2811
mp 1913 2812 1920
mp 2793 2809 2813
intro 2714
intro 2815
mp 598 825 2816
intro 2817
dne 2818
mp 593 2814 2819
mp 1956 2789 2820
= 137 17
imp 609 89
imp 2822 2823
imp 2824 89
= 568 6
imp 2826 89
all 2827
imp 2828 89
* 203 137
+ 2830 122
= 2831 725
imp 2832 89
imp 2829 2833
imp 2834 89
* 203 17
+ 2836 5
= 2837 725
imp 2838 89
imp 183 2839
imp 2840 89
= 123 433
imp 2842 89
all 2843
imp 2844 89
+ 433 1
= 2846 122
imp 2847 89
all 2848
imp 2849 89
+ 725 1
= 2851 5
imp 2852 89
all 2853
imp 2854 89
= 8 725
imp 2856 89
all 2857
imp 2858 89
= 433 1
imp 2859 2860
imp 2855 2861
spec 224 137 825
spec 2862 17 2863
= 589 178
imp 2865 89
all 2866
imp 2867 89
* 6 122
+ 2869 17
= 2870 1165
+ 58 137
= 2872 1165
imp 2873 1858
imp 2871 2874
imp 2868 2875
= 568 272
imp 2877 89
all 2878
imp 2879 89
* 178 5
+ 2881 122
= 2882 1187
* 178 1
+ 2884 433
= 2885 1187
imp 2886 214
imp 2883 2887
imp 2880 2888
all 2889
+ 569 1
= 2891 567
imp 2892 89
all 2893
imp 2894 89
* 272 5
+ 2896 137
= 2897 2658
+ 277 17
= 2899 2658
imp 2900 214
imp 2898 2901
imp 2895 2902
all 2903
all 2904
= 575 2683
= 578 2683
imp 2907 214
imp 2906 2908
imp 573 2909
all 2910
all 2911
all 2912
v n11
= 575 2914
= 578 2914
imp 2916 214
imp 2915 2917
imp 573 2918
all 2919
all 2920
all 2921
all 2922
spec 587 725 825
spec 2923 1 2924
spec 2913 5 2925
spec 2905 122 2926
spec 2890 17 2927
spec 2876 137 2928
mp 183 2929 825
mp 2838 2930 825
mp 2832 2931 825
mp 2850 2864 2932
= 2891 178
imp 2934 89
all 2935
imp 2936 89
* 6 433
+ 2938 137
= 2939 1165
+ 58 17
= 2941 1165
imp 2942 2859
imp 2940 2943
imp 2937 2944
s 725
+ 2946 1
= 2947 272
imp 2948 89
all 2949
imp 2950 89
+ 2881 433
= 2952 1187
+ 2884 122
= 2954 1187
imp 2955 214
imp 2953 2956
imp 2951 2957
all 2958
s 1165
+ 2960 1
= 2961 567
imp 2962 89
all 2963
imp 2964 89
+ 2896 725
= 2966 2658
imp 2967 2901
imp 2965 2968
all 2969
all 2970
spec 2913 122 2925
spec 2971 5 2972
spec 2959 137 2973
spec 2945 17 2974
mp 2829 2975 825
mp 2832 2976 825
mp 2838 2977 825
mp 2845 2933 2978
mp 2822 825 2979
+ 2830 5
= 2831 2981
+ 1 137
= 2983 42
imp 2984 2822
+ 1 433
= 2986 13
imp 2987 2625
all 2988
spec 46 122 825
spec 2989 5 2990
spec 2985 2830 2991
= 2939 1
= 1165 1
= 2870 2941
refl 137
law 2996
subst 2386 137 17 2979 2997
refl 2837
law 2999
subst 2995 17 137 2998 3000
= 1 2870
subst 3002 2837 725 825 3000
subst 2994 2837 2981 3001 3003
subst 2993 725 2981 3004 825
mp 2982 2992 3005
mp 609 2980 3006
intro 3007
intro 3008
mp 2838 825 825
intro 3010
intro 3011
mp 2840 825 3012
intro 3013
dne 3014
mp 2838 3009 3015
intro 3016
mp 183 825 825
intro 3018
intro 3019
mp 2840 825 3020
intro 3021
dne 3022
mp 183 3017 3023
intro 3024
+ 928 17
= 3026 1165
imp 3027 89
imp 1895 3028
imp 3029 89
subst 3030 433 203 825 825
mp 2841 3025 3031
intro 3032
mp 2832 825 825
intro 3034
intro 3035
mp 2834 825 3036
intro 3037
dne 3038
mp 2832 3033 3039
intro 3040
mp 2829 825 825
intro 3042
intro 3043
mp 2834 825 3044
intro 3045
dne 3046
mp 2829 3041 3047
intro 3048
= 2891 5
imp 3050 89
all 3051
imp 3052 89
+ 1503 137
= 3054 1165
imp 3055 89
imp 3053 3056
imp 3057 89
subst 3058 433 203 825 825
mp 2835 3049 3059
mp 2825 825 3060
intro 3061
gen 3062
mp 2788 2821 3063
intro 3064
dne 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
gen 3073
mp 621 2785 3074
intro 3075
* 569 17
+ 3077 137
s 3078
+ 3079 1
= 3080 3078
imp 3081 89
all 3082
imp 3083 89
spec 191 575 825
* 569 5
+ 3086 122
+ 3087 1
= 3088 3078
imp 3089 89
all 3090
imp 3091 89
= 3080 3087
imp 3093 89
all 3094
imp 3095 89
* 2946 122
+ 3097 433
s 3098
+ 3099 1
* 2946 17
+ 3101 137
= 3100 3102
imp 3103 89
all 3104
imp 3105 89
+ 3102 1
= 3107 5
imp 3108 89
all 3109
imp 3110 89
= 3100 5
imp 3112 89
all 3113
imp 3114 89
imp 3111 3115
imp 3106 3116
* 2960 137
+ 3118 725
s 3119
+ 3120 1
= 3121 17
imp 3122 89
all 3123
imp 3124 89
= 3121 5
imp 3126 89
all 3127
imp 3128 89
imp 118 3129
imp 3125 3130
all 3131
s 575
spec 135 3133 825
spec 3132 578 3134
spec 3117 575 3135
+ 3077 569
+ 3137 1
= 3138 3087
imp 3139 89
all 3140
imp 3141 89
= 3080 3137
imp 3143 89
all 3144
imp 3145 89
+ 3097 2946
= 3100 3147
imp 3148 89
all 3149
imp 3150 89
+ 3147 1
= 3152 5
imp 3153 89
all 3154
imp 3155 89
imp 3156 3115
imp 3151 3157
+ 574 567
spec 3132 3159 3134
spec 3158 578 3160
+ 3077 567
+ 3162 1
= 3163 3137
imp 3164 89
all 3165
imp 3166 89
= 3080 3162
imp 3168 89
all 3169
imp 3170 89
+ 3097 569
= 3100 3172
imp 3173 89
all 3174
imp 3175 89
+ 3172 1
= 3177 5
imp 3178 89
all 3179
imp 3180 89
imp 3181 3115
imp 3176 3182
+ 574 272
spec 3132 3184 3134
spec 3183 3159 3185
= 3133 3184
= 3079 1
imp 3188 3115
spec 120 3133 825
spec 3189 3184 3190
= 1 3162
addS 574 122
law 3193
refl 3184
law 3195
subst 3192 3184 3133 3194 3196
mp 3187 3191 3197
mp 3171 3186 3198
+ 3077 1
= 3200 3077
imp 3201 89
all 3202
imp 3203 89
+ 3097 1
= 3205 3097
imp 3206 89
all 3207
imp 3208 89
+ 3097 5
= 3177 3210
imp 3211 89
all 3212
imp 3213 89
imp 3053 3214
imp 3209 3215
+ 3118 1
= 3217 3118
imp 3218 89
all 3219
imp 3220 89
+ 3118 17
+ 3222 1
+ 3118 5
= 3223 3224
imp 3225 89
all 3226
imp 3227 89
imp 118 3228
imp 3221 3229
all 3230
s 1187
* 3232 433
+ 3233 1
= 3234 122
imp 3235 89
all 3236
imp 3237 89
+ 3233 17
+ 3239 1
= 3240 145
imp 3241 89
all 3242
imp 3243 89
imp 118 3244
imp 3238 3245
all 3246
all 3247
spec 154 574 825
spec 3248 574 3249
spec 3231 272 3250
spec 3216 567 3251
spec 107 574 825
mp 3204 3252 3253
mp 573 3254 825
mp 3167 3199 3255
mp 3146 3161 3256
+ 3086 1
= 3258 3087
imp 3259 89
all 3260
imp 3261 89
= 3138 3086
imp 3263 89
all 3264
imp 3265 89
= 3152 3101
imp 3267 89
all 3268
imp 3269 89
+ 3101 1
= 3271 5
imp 3272 89
all 3273
imp 3274 89
imp 3275 3156
imp 3270 3276
+ 3118 2960
+ 3278 1
= 3279 17
imp 3280 89
all 3281
imp 3282 89
= 3279 5
imp 3284 89
all 3285
imp 3286 89
imp 118 3287
imp 3283 3288
all 3289
spec 135 3159 825
spec 3290 577 3291
spec 3277 578 3292
* 569 178
+ 3294 1
= 3295 3086
imp 3296 89
all 3297
imp 3298 89
= 3138 3294
imp 3300 89
all 3301
imp 3302 89
* 2946 272
= 3152 3304
imp 3305 89
all 3306
imp 3307 89
+ 3304 1
= 3309 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 3156
imp 3308 3314
* 567 6
spec 3290 3316 3291
spec 3315 577 3317
= 3159 3316
= 3137 1
imp 3320 3156
spec 120 3159 825
spec 3321 3316 3322
= 1 3294
mulS 567 5
law 3325
refl 3316
law 3327
subst 3324 3316 3159 3326 3328
mp 3319 3323 3329
mp 3303 3318 3330
= 2891 569
imp 3332 89
all 3333
imp 3334 89
= 2947 2946
imp 3336 89
all 3337
imp 3338 89
* 2946 5
= 3309 3340
imp 3341 89
all 3342
imp 3343 89
imp 1895 3344
imp 3339 3345
= 2961 2960
imp 3347 89
all 3348
imp 3349 89
* 2960 17
+ 3351 1
* 2960 5
= 3352 3353
imp 3354 89
all 3355
imp 3356 89
imp 118 3357
imp 3350 3358
all 3359
+ 3232 1
= 3361 122
imp 3362 89
all 3363
imp 3364 89
* 3232 17
+ 3366 1
= 3367 158
imp 3368 89
all 3369
imp 3370 89
imp 118 3371
imp 3365 3372
all 3373
all 3374
spec 167 567 825
spec 3375 567 3376
spec 3360 6 3377
spec 3346 1 3378
spec 107 567 825
mp 3335 3379 3380
mp 196 3381 825
mp 3299 3331 3382
mp 3266 3293 3383
= 578 578
spec 3260 17 825
refl 578
law 3387
mp 3385 3386 3388
intro 3389
mp 3262 3384 3390
mp 3142 3257 3391
mp 3096 3136 3392
= 578 575
= 3087 1
imp 3395 3111
spec 120 578 825
spec 3396 575 3397
= 1 3078
refl 575
law 3400
subst 3399 575 433 825 3401
subst 3395 433 575 3402 825
mp 3394 3398 3403
mp 3092 3393 3404
mp 3084 3085 3405
intro 3406
imp 214 89
spec 565 1 825
spec 564 5 3409
mp 3408 3410 825
mp 196 3407 3411
intro 3412
dne 3413
intro 3414
intro 3415
intro 3416
gen 3417
gen 3418
gen 3419
gen 3420
gen 3421
gen 3422
mp 588 3076 3423
intro 3424
imp 1833 89
spec 220 1 825
spec 219 5 3427
imp 131 89
= 8 122
imp 3430 89
all 3431
imp 3432 89
imp 3429 3433
spec 216 5 825
spec 3434 1 3435
mp 210 3436 825
mp 214 3428 3437
imp 610 131
spec 120 5 825
spec 3439 1 3440
refl 1
law 3442
subst 1833 1 5 825 3443
mp 114 3441 3444
mp 118 825 3445
intro 3446
mp 3426 3438 3447
intro 3448
gen 3449
gen 3450
mp 566 3425 3451
intro 3452
= 295 137
imp 3454 89
imp 294 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 264 3463
spec 307 5 825
spec 3464 1 3465
spec 1917 1 1918
spec 112 1 825
mp 112 3467 3468
subst 201 0 1 825 1923
mp 201 825 3470
intro 3471
mp 1915 3469 3472
mp 264 3466 3473
imp 2275 89
imp 647 201
imp 608 89
all 3477
imp 3478 89
imp 653 3479
imp 3480 89
imp 3476 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
spec 3484 5 825
imp 541 2484
imp 608 2385
all 3489
imp 2494 2412
all 3491
all 3492
spec 552 122 825
spec 3493 17 3494
spec 3490 5 3495
spec 3488 1 3496
mp 299 3497 825
mp 548 3487 3498
intro 3499
mp 3486 825 3500
intro 3501
gen 3502
mp 301 825 3503
intro 3504
dne 3505
mp 3475 825 3506
intro 3507
gen 3508
mp 304 3474 3509
intro 3510
dne 3511
mp 561 825 3512
intro 3513
= 0 0
imp 201 3515
* 5 0
+ 3517 1
= 3518 17
imp 3519 89
imp 344 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 264 3525
imp 3526 89
imp 3516 3527
imp 3528 89
spec 559 0 825
intro 1923
mp 3516 825 3531
imp 264 1915
spec 199 0 825
spec 3533 1 3534
mp 264 3535 825
subst 1833 1 0 825 3443
mp 1914 3536 3537
intro 3538
dne 3539
intro 3540
mp 3526 3532 3541
intro 3542
mp 3529 3530 3543
intro 3544
mp 561 825 3545
intro 3546
mp 202 3514 3547
intro 3548
dne 3549
gen 3550
gen 3551
mp 563 3453 3552
intro 3553
spec 3533 17 3534
= 260 178
imp 3556 89
all 3557
imp 3558 89
imp 196 264
imp 3559 3560
spec 2806 203 2807
spec 3561 17 3562
spec 2810 1 2811
mp 112 3564 3468
mp 270 3563 3565
mp 298 825 1931
intro 3567
dne 3568
mp 294 3566 3569
mp 315 3555 3570
refl 17
law 3572
subst 310 17 0 825 3573
mp 1908 3571 3574
intro 3575
dne 3576
intro 3577
mp 531 825 3578
spec 542 1 825
mp 299 3580 825
intro 3581
intro 3582
mp 545 3579 3583
intro 3584
intro 3585
gen 3586
gen 3587
gen 3588
gen 3589
mp 553 3554 3590
intro 3591
+ 122 69
+ 0 70
= 3593 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
spec 431 1 825
spec 430 5 3602
+ 137 69
= 3604 3594
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 137 70
= 3593 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
+ 137 158
+ 433 316
= 3620 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
+ 433 158
+ 17 316
= 3629 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
= 3620 3630
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3637 3644
imp 3628 3645
+ 433 467
= 3647 479
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
= 3647 470
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 477 3661
imp 3654 3662
all 3663
spec 465 1 825
spec 464 5 3665
spec 3664 17 3666
spec 3646 0 3667
+ 122 70
= 3604 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 417 3621
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3637 3683
spec 489 1 825
spec 488 17 3685
spec 3684 5 3686
= 70 433
imp 3688 89
all 3689
imp 3690 89
+ 433 1335
+ 17 1990
= 3692 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 3637
imp 3691 3701
= 316 725
imp 3703 89
all 3704
imp 3705 89
+ 122 2154
+ 17 2033
= 3707 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 477
imp 3706 3716
all 3717
spec 499 1 825
spec 498 122 3719
spec 3718 17 3720
spec 3702 5 3721
mp 513 825 825
intro 3723
intro 3724
mp 515 825 3725
intro 3726
dne 3727
mp 372 825 825
intro 3729
intro 3730
mp 512 3728 3731
intro 3732
dne 3733
mp 372 3722 3734
mp 444 3735 825
mp 3676 3687 3736
mp 3619 3668 3737
spec 502 1 825
spec 501 17 3739
mp 368 825 825
intro 3741
intro 3742
mp 515 825 3743
intro 3744
dne 3745
mp 368 3740 3746
mp 3611 3738 3747
mp 3601 3603 3748
mp 249 825 3749
mp 372 825 3734
imp 729 368
imp 507 3752
all 3753
imp 3754 89
imp 3691 3755
imp 3756 89
imp 3757 89
imp 1065 3758
mp 3757 825 825
intro 3760
intro 3761
mp 3759 825 3762
intro 3763
dne 3764
mp 3754 825 825
intro 3766
intro 3767
mp 3756 3765 3768
intro 3769
dne 3770
spec 3753 1 3771
+ 433 69
= 3773 3594
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
spec 430 122 3602
= 3773 3612
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
+ 725 158
= 3789 3621
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
= 3789 3630
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3637 3803
imp 3796 3804
+ 1165 467
= 3806 479
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
= 3806 470
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 477 3820
imp 3813 3821
all 3822
spec 464 122 3665
spec 3823 17 3824
spec 3805 0 3825
+ 433 70
= 3604 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
spec 3684 122 3686
= 70 725
imp 3836 89
all 3837
imp 3838 89
= 2155 3708
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 3637
imp 3839 3847
= 316 1165
imp 3849 89
all 3850
imp 3851 89
+ 122 2175
+ 17 2177
= 3853 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 477
imp 3852 3862
all 3863
spec 498 137 3719
spec 3864 17 3865
spec 3848 122 3866
mp 507 3867 825
+ 137 1990
= 3692 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
+ 725 2154
= 3877 3708
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
+ 17 2154
+ 725 2033
= 3885 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3884 3893
+ 17 2175
= 3895 2178
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3861 3902
all 3903
spec 489 137 825
spec 3904 122 3905
spec 3894 17 3906
mp 3876 3907 825
mp 2151 3868 3908
mp 3834 3835 3909
mp 3788 3826 3910
mp 368 3740 825
mp 3611 3911 3912
mp 3780 3781 3913
mp 372 3772 3914
mp 507 3915 825
intro 3916
intro 3917
gen 3918
mp 518 3751 3919
intro 3920
mp 521 3750 3921
intro 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
gen 3928
mp 530 3592 3929
intro 3930
+ 0 469
= 468 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
+ 17 2309
= 3940 418
imp 3941 89
all 3942
imp 3943 89
spec 3937 0 825
+ 5 2302
= 3946 3594
spec 3942 1 825
= 3940 1
= 158 1
+ 0 158
= 1 3951
= 3951 1
+ 0 1047
spec 3 1047 825
= 3951 2
refl 3594
law 3957
subst 3956 70 1047 1051 3958
subst 3953 3954 1047 3955 3959
subst 3952 3594 1047 3960 3958
subst 3950 1047 3594 3961 1051
subst 1050 70 5 825 1053
subst 610 70 3594 3962 3963
+ 5 0
add0 5
law 3966
= 3940 25
refl 3946
law 3969
subst 3968 2302 0 2318 3970
subst 3949 3965 5 3967 3971
subst 3949 5 3594 3964 3972
mp 3947 3948 3973
intro 3974
mp 3944 3945 3975
intro 3976
mp 3939 825 3977
intro 3978
gen 3979
mp 428 825 3980
intro 3981
dne 3982
intro 3983
gen 3984
gen 3985
mp 503 3931 3986
intro 3987
+ 122 1990
= 2143 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
+ 137 2033
= 2155 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
+ 725 2175
+ 433 2177
= 4005 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
* 1165 536
+ 433 4014
= 4015 3997
imp 4016 89
all 4017
imp 4018 89
spec 4011 69 825
* 725 69
+ 137 4021
* 725 70
+ 122 4023
= 4022 4024
spec 4017 70 825
= 4015 1
* 1333 5
+ 137 4028
* 1165 122
* 4030 17
+ 433 4031
= 4032 1
+ 433 1333
= 4034 1
= 2143 1
+ 122 1334
* 4030 5
+ 137 4038
= 4039 1
* 17 725
* 1 4041
+ 4042 122
* 1165 158
+ 137 4044
= 1 4045
= 4045 1
+ 122 4042
= 138 2983
spec 15 122 825
spec 4049 4042 4050
= 4045 138
= 4044 1
* 725 1047
* 1165 1204
= 4055 1
* 1 1333
* 5 4030
= 4058 59
* 1 1165
= 2033 4060
spec 66 725 825
spec 4061 17 4062
refl 4057
law 4064
subst 4059 1333 4041 4063 4065
* 1 725
* 4067 17
* 5 1165
* 4069 1
* 5 2033
= 4070 4071
spec 85 725 1621
spec 4072 17 4073
* 1990 17
* 2154 122
= 4076 928
spec 4061 1 4062
refl 4075
law 4079
subst 4077 1990 4067 4078 4080
= 1 4076
* 2154 1
* 1165 59
= 4083 4084
* 2175 1
* 1187 59
= 4086 4087
all 4088
spec 86 725 825
spec 4089 1 4090
spec 4085 17 4091
subst 4082 4075 4054 4092 4080
subst 4056 4075 4068 4081 4093
subst 4056 4068 4057 4074 4094
subst 4056 4057 4042 4066 4095
= 4044 2033
refl 4023
law 4098
subst 4097 70 1047 1051 4099
subst 4053 4054 4042 4096 4100
refl 4024
law 4102
subst 4052 4023 4042 4101 4103
subst 4047 4048 4043 4051 4104
subst 4046 4024 4043 4105 4103
= 4039 138
= 4038 1
* 4041 1
* 122 1165
* 4110 5
= 4111 1
* 17 4067
* 122 4069
= 4114 1
* 1047 725
spec 1647 725 1648
* 70 725
* 158 1165
= 4119 4060
refl 4118
law 4121
subst 4120 70 1047 1051 4122
= 1 4119
spec 1522 725 1658
subst 4124 4118 4113 4125 4122
subst 4115 4118 4116 4123 4126
subst 4115 4116 4042 4117 4127
* 17 1990
* 122 2154
= 4130 316
refl 4129
law 4132
subst 4131 1990 4067 4078 4133
* 4110 1
* 122 2033
= 4135 4136
spec 1656 725 1657
spec 4137 1 4138
subst 4112 4129 4113 4134 4139
subst 4112 4113 4042 4128 4140
= 4038 64
refl 1334
law 4143
subst 4142 1333 4041 4063 4144
subst 4108 4109 4042 4141 4145
refl 4037
law 4147
subst 4107 1334 4042 4146 4148
subst 4040 4048 4043 4051 4149
subst 4040 4043 4024 4106 4150
+ 137 64
= 2143 4152
= 1 4030
refl 1333
law 4155
subst 4154 1333 433 825 4156
refl 437
law 4158
subst 4153 433 1333 4157 4159
subst 4036 4037 4024 4151 4160
subst 4035 437 4024 4161 825
+ 433 1047
= 4032 4163
refl 4029
law 4165
subst 4164 1333 433 825 4166
subst 4033 435 4024 4162 4167
* 5 4041
+ 4169 137
= 1 4032
+ 137 4169
= 2846 2986
spec 15 137 825
spec 4173 4169 4174
= 4032 2846
= 4031 1
* 4041 5
* 4110 17
= 4179 1
* 5 725
* 17 4181
* 17 1165
* 122 4183
= 4184 1
* 927 725
= 1640 1663
spec 1523 17 1524
spec 4187 725 4188
* 69 725
* 536 1165
= 4191 4060
refl 4190
law 4193
subst 4192 69 927 931 4194
= 1 4191
= 702 1598
spec 1656 5 1657
spec 4197 725 4198
subst 4196 4190 4182 4199 4194
subst 4185 4190 4186 4195 4200
subst 4185 4186 4169 4189 4201
* 17 1335
* 1165 17
* 122 4204
= 4205 316
spec 4061 5 4062
refl 4203
law 4208
subst 4206 1335 4181 4207 4209
spec 4137 5 4138
subst 4180 4203 4182 4210 4211
subst 4180 4182 4169 4202 4212
= 4031 1047
refl 4028
law 4215
subst 4214 1333 4041 4063 4216
subst 4177 4178 4169 4213 4217
subst 4176 4028 4169 4218 4166
subst 4033 4172 4170 4175 4219
subst 4171 4029 4170 4220 4166
= 4015 2846
= 4014 1
* 725 927
* 1165 749
= 4225 1
* 5 1333
* 17 4030
= 4228 70
refl 4227
law 4230
subst 4229 1333 4041 4063 4231
* 4181 17
* 4183 1
* 17 2033
= 4234 4235
spec 1523 725 1524
spec 4236 17 4237
* 1335 17
* 4204 122
= 4240 928
refl 4239
law 4242
subst 4241 1335 4181 4207 4243
= 1 4240
* 4204 1
* 1165 70
= 4246 4247
spec 4089 5 4090
spec 4248 17 4249
subst 4245 4239 4224 4250 4243
subst 4226 4239 4233 4244 4251
subst 4226 4233 4227 4238 4252
subst 4226 4227 4169 4232 4253
= 4014 2033
refl 4021
law 4256
subst 4255 69 927 931 4257
subst 4223 4224 4169 4254 4258
refl 4022
law 4260
subst 4222 4021 4169 4259 4261
subst 4027 4172 4170 4175 4262
subst 4027 4170 4029 4221 4263
subst 4027 4029 4024 4168 4264
mp 4025 4026 4265
intro 4266
mp 4019 4020 4267
intro 4268
mp 4013 825 4269
intro 4270
gen 4271
mp 440 825 4272
intro 4273
dne 4274
mp 4004 825 4275
intro 4276
gen 4277
mp 443 825 4278
intro 4279
dne 4280
mp 3996 825 4281
intro 4282
gen 4283
mp 493 825 4284
intro 4285
dne 4286
intro 4287
intro 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 500 3988 4293
intro 4294
spec 2149 1 825
= 470 468
spec 2137 5 825
+ 137 1326
= 1 4299
refl 468
law 4301
subst 4300 468 470 825 4302
mp 4297 4298 4303
intro 4304
mp 2139 4296 4305
intro 4306
mp 2151 825 4307
intro 4308
gen 4309
mp 473 825 4310
intro 4311
dne 4312
mp 2142 825 4313
intro 4314
gen 4315
mp 476 825 4316
intro 4317
dne 4318
intro 4319
gen 4320
gen 4321
gen 4322
mp 490 4295 4323
intro 4324
= 3692 3989
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
= 3877 3997
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
+ 1165 2175
= 4340 4006
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
* 2658 5
+ 1187 4348
* 2658 1
+ 725 4350
= 4349 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
* 1187 143
+ 1165 4359
= 4360 4006
imp 4361 89
all 4362
imp 4363 89
spec 4356 145 825
* 1165 145
+ 725 4366
* 1165 25
+ 137 4368
= 4367 4369
spec 4362 25 825
= 4360 1
+ 725 4030
+ 4373 2154
* 1187 137
+ 1165 4375
* 1187 17
+ 4376 4377
= 4378 1
+ 433 4204
+ 4380 2154
+ 725 2663
+ 4382 4377
= 4383 1
+ 2155 4204
+ 725 4377
+ 4386 2663
= 4387 1
+ 3997 4204
+ 433 2175
+ 4390 2663
= 4391 1
+ 4183 137
+ 4060 4393
* 1187 145
+ 433 4395
= 1 4396
= 4396 1
+ 4060 4183
+ 137 4399
* 5 1187
* 122 1187
+ 4401 4402
+ 433 4403
= 4404 1
+ 137 4183
+ 4060 4406
+ 433 4402
+ 4401 4408
+ 4401 1
= 4409 4410
spec 4173 4183 4174
refl 4407
law 4413
subst 4411 4406 4393 4412 4414
+ 433 4410
+ 4401 2846
= 4416 4417
+ 725 8
+ 5 2851
= 4419 4420
all 4421
spec 34 137 825
spec 4422 4060 4423
spec 4418 4183 4424
subst 4405 4407 4394 4415 4425
= 4396 2846
= 4395 1
* 1165 42
+ 5 122
* 1187 4430
= 4431 1
+ 2033 4204
+ 2175 2663
= 4434 1
+ 4060 4204
+ 4401 2663
= 4437 4410
* 1 1187
= 2177 4439
spec 66 1165 825
spec 4440 17 4441
refl 4436
law 4443
subst 4438 4204 4183 4442 4444
+ 1 2663
= 4434 4446
spec 4440 1 4441
refl 4433
law 4449
subst 4447 2033 4060 4448 4450
subst 4435 4436 4399 4445 4451
* 1187 8
+ 2175 2177
= 4453 4454
* 2658 8
+ 4348 4350
= 4456 4457
all 4458
spec 74 1165 825
spec 4459 1 4460
spec 4455 17 4461
subst 4432 4433 4399 4452 4462
= 4395 2177
+ 1 122
= 123 4465
spec 15 17 825
spec 4466 1 4467
refl 4368
law 4469
subst 4464 25 42 4468 4470
subst 4428 4429 4399 4463 4471
refl 4369
law 4473
subst 4427 4368 4399 4472 4474
subst 4398 4400 4394 4426 4475
subst 4397 4369 4394 4476 4474
+ 4060 137
+ 4478 4183
+ 4401 433
+ 4480 4402
= 4481 1
+ 4480 1
= 4483 4417
* 17 2658
+ 4485 5
+ 4486 1
+ 4485 8
= 4487 4488
all 4489
spec 23 4060 825
spec 4490 137 4491
spec 4484 4183 4492
subst 4482 4407 4394 4415 4493
+ 4478 4204
+ 4480 2663
= 4496 4483
refl 4495
law 4498
subst 4497 4204 4183 4442 4499
= 4391 4446
= 4390 1
+ 137 4060
spec 4173 4060 4174
= 4390 2846
refl 3997
law 4506
subst 4505 2033 4060 4448 4507
subst 4502 4503 4478 4504 4508
refl 4389
law 4510
subst 4501 3997 4478 4509 4511
subst 4392 4495 4479 4500 4512
subst 4392 4479 4394 4494 4513
subst 4392 4394 4369 4477 4514
= 4387 4446
refl 4385
law 4517
subst 4516 2155 3997 825 4518
subst 4388 4389 4369 4515 4519
+ 4183 433
+ 4069 4521
= 1 4387
+ 4069 433
+ 4524 4183
* 17 1187
+ 4526 725
+ 4527 4402
= 4528 1
+ 433 4183
+ 4069 4530
+ 725 4402
+ 4526 4532
+ 4526 1
= 4533 4534
+ 1 725
= 2851 4536
spec 15 433 825
spec 4537 4183 4538
refl 4531
law 4540
subst 4535 4530 4521 4539 4541
+ 4527 1
+ 4526 2851
= 4543 4544
* 122 2658
+ 4546 5
+ 4547 1
+ 4546 8
= 4548 4549
all 4550
spec 23 4069 825
spec 4551 433 4552
spec 4545 4183 4553
subst 4529 4531 4522 4542 4554
+ 4524 4204
+ 4527 2663
= 4557 4543
refl 4556
law 4559
subst 4558 4204 4183 4442 4560
= 4386 1
+ 433 4069
spec 4537 4069 4538
= 4386 2851
spec 4440 5 4441
refl 2155
law 4567
subst 4565 2154 4069 4566 4568
subst 4562 4563 4524 4564 4569
subst 4516 2155 4524 4570 4518
subst 4388 4556 4525 4561 4571
subst 4388 4525 4522 4555 4572
subst 4523 4385 4522 4573 4518
+ 4521 4069
+ 4402 725
+ 4576 4526
= 4577 1
+ 4183 4524
+ 4402 4534
+ 4402 1
+ 4526 4581
= 4580 4582
* 137 2658
+ 4584 8
+ 4584 1
+ 5 4586
= 4585 4587
all 4588
spec 34 4183 825
spec 4589 4069 4590
spec 4583 433 4591
+ 4183 4563
+ 725 4526
+ 4402 4594
= 4595 4581
refl 4593
law 4597
subst 4596 4563 4524 4564 4598
+ 4576 1
+ 4402 2851
= 4600 4601
+ 4584 5
+ 4603 1
= 4604 4585
all 4605
spec 23 4183 825
spec 4606 433 4607
spec 4602 4069 4608
subst 4578 4593 4579 4599 4609
subst 4578 4579 4522 4592 4610
+ 4521 2154
+ 4576 4377
= 4613 4600
refl 4612
law 4615
subst 4614 2154 4069 4566 4616
+ 1 4377
= 4383 4618
= 4382 1
= 4382 2851
refl 4380
law 4622
subst 4621 4204 4183 4442 4623
subst 4620 4530 4521 4539 4624
refl 4381
law 4626
subst 4619 4380 4521 4625 4627
subst 4384 4612 4575 4617 4628
subst 4384 4575 4522 4611 4629
subst 4384 4522 4385 4574 4630
subst 4384 4385 4369 4520 4631
= 4378 4618
refl 4374
law 4634
subst 4633 4373 4380 825 4635
subst 4379 4381 4369 4632 4636
+ 4110 725
+ 4069 4638
= 1 4378
+ 4638 4069
* 137 1187
+ 4642 1165
+ 4643 4526
= 4644 1
+ 4069 725
+ 4110 4646
+ 4642 4534
+ 4642 1
+ 4526 4649
= 4648 4650
* 433 2658
+ 4652 8
+ 4652 1
+ 5 4654
= 4653 4655
all 4656
spec 34 4110 825
spec 4657 4069 4658
spec 4651 725 4659
+ 725 4069
+ 4110 4661
+ 1165 4526
+ 4642 4663
= 4664 4649
+ 1165 1
+ 1 1165
= 4666 4667
spec 15 725 825
spec 4668 4069 4669
refl 4662
law 4671
subst 4665 4661 4646 4670 4672
+ 4643 1
+ 4642 4666
= 4674 4675
+ 4652 5
+ 4677 1
= 4678 4653
all 4679
spec 23 4110 825
spec 4680 725 4681
spec 4676 4069 4682
subst 4645 4662 4647 4673 4683
subst 4645 4647 4639 4660 4684
+ 4638 2154
+ 4643 4377
= 4687 4674
refl 4686
law 4689
subst 4688 2154 4069 4566 4690
= 4376 1
+ 725 4110
spec 4668 4110 4669
= 4376 4666
spec 4440 122 4441
refl 4373
law 4697
subst 4695 4030 4110 4696 4698
subst 4692 4693 4638 4694 4699
subst 4633 4373 4638 4700 4635
subst 4379 4686 4641 4691 4701
subst 4379 4641 4639 4685 4702
subst 4640 4374 4639 4703 4635
+ 4069 4110
+ 725 4705
+ 4526 4642
+ 1165 4707
= 4708 1
+ 4069 4693
+ 1165 4642
+ 4526 4711
= 4712 4534
refl 4710
law 4714
subst 4713 4693 4638 4694 4715
+ 1165 4534
+ 4526 4666
= 4717 4718
+ 1187 8
+ 1187 1
+ 5 4721
= 4720 4722
all 4723
spec 34 725 825
spec 4724 4069 4725
spec 4719 4110 4726
subst 4709 4710 4639 4716 4727
= 4360 4666
= 4359 1
* 1165 4430
+ 17 137
* 1187 4732
= 4733 1
+ 2154 4030
+ 4377 4375
= 4736 1
+ 4069 4030
+ 4526 4375
= 4739 4534
refl 4738
law 4741
subst 4740 4030 4110 4696 4742
+ 1 4375
= 4736 4744
refl 4735
law 4746
subst 4745 2154 4069 4566 4747
subst 4737 4738 4705 4743 4748
* 1187 25
+ 4377 2177
= 4750 4751
spec 4459 5 4460
spec 4752 122 4753
subst 4734 4735 4705 4749 4754
= 4359 2177
spec 4049 5 4050
refl 4366
law 4758
subst 4756 145 4430 4757 4759
subst 4730 4731 4705 4755 4760
refl 4367
law 4762
subst 4729 4366 4705 4761 4763
subst 4372 4706 4639 4728 4764
subst 4372 4639 4374 4704 4765
subst 4372 4374 4369 4637 4766
mp 4370 4371 4767
intro 4768
mp 4364 4365 4769
intro 4770
mp 4358 825 4771
intro 4772
gen 4773
mp 4000 825 4774
intro 4775
dne 4776
mp 4347 825 4777
intro 4778
gen 4779
mp 4003 825 4780
intro 4781
dne 4782
mp 4339 825 4783
intro 4784
gen 4785
mp 440 825 4786
intro 4787
dne 4788
mp 4332 825 4789
intro 4790
gen 4791
mp 443 825 4792
intro 4793
dne 4794
intro 4795
intro 4796
gen 4797
gen 4798
gen 4799
gen 4800
mp 466 4325 4801
intro 4802
+ 122 156
= 469 4804
imp 4805 89
all 4806
imp 4807 89
= 469 156
imp 4809 89
all 4810
imp 4811 89
+ 137 5
= 436 4813
imp 4814 89
all 4815
imp 4816 89
= 436 137
imp 4818 89
all 4819
imp 4820 89
imp 4817 4821
imp 1269 4822
= 1990 5
imp 4824 89
all 4825
imp 4826 89
= 1990 18
imp 4828 89
all 4829
imp 4830 89
= 1990 17
imp 4832 89
all 4833
imp 4834 89
imp 4831 4835
imp 4827 4836
all 4837
spec 415 122 825
spec 4838 17 4839
spec 4823 158 4840
= 158 158
spec 4810 5 825
refl 158
law 4844
mp 4842 4843 4845
intro 4846
mp 4812 4841 4847
= 316 417
spec 4806 1 825
= 467 1
= 1 4804
refl 417
law 4853
subst 4852 417 418 825 4854
+ 0 467
= 1 4856
= 4856 1
+ 0 928
spec 3 928 825
= 4856 2
refl 418
law 4862
subst 4861 316 928 1627 4863
subst 4858 4859 928 4860 4864
subst 4857 418 928 4865 4863
subst 4851 928 418 4866 1627
subst 4851 418 417 4855 4867
mp 4849 4850 4868
intro 4869
mp 4808 4848 4870
mp 494 825 4871
intro 4872
gen 4873
mp 421 825 4874
intro 4875
dne 4876
mp 398 825 4877
intro 4878
gen 4879
mp 424 825 4880
intro 4881
dne 4882
intro 4883
gen 4884
gen 4885
mp 432 4803 4886
intro 4887
+ 5 17
= 316 4889
imp 4890 89
all 4891
imp 4892 89
= 469 18
imp 4894 89
all 4895
imp 4896 89
imp 4897 1259
imp 1699 4898
= 436 18
imp 4900 89
all 4901
imp 4902 89
imp 4903 1269
imp 1265 4904
all 4905
spec 410 17 825
spec 4906 1 4907
spec 4899 5 4908
mp 406 4909 825
spec 2446 1 2447
subst 1259 8 13 4911 825
mp 4893 4910 4912
intro 4913
intro 4914
gen 4915
gen 4916
gen 4917
mp 416 4888 4918
intro 4919
+ 122 17
= 469 4921
imp 4922 89
all 4923
+ 137 122
+ 4925 1
= 4926 137
imp 4927 89
all 4928
imp 4929 89
spec 102 137 825
subst 4827 0 17 3574 4931
intro 4932
= 123 0
imp 4934 89
all 4935
imp 4936 89
spec 244 17 825
+ 122 137
+ 4939 1
+ 0 137
= 4940 4941
imp 4942 89
all 4943
imp 4944 89
+ 4813 1
+ 0 5
= 4946 4947
imp 4948 89
all 4949
imp 4950 89
= 138 0
imp 4952 89
all 4953
imp 4954 89
imp 4951 4955
+ 433 5
+ 4957 1
= 4958 18
imp 4959 89
all 4960
imp 4961 89
= 2846 17
imp 4963 89
all 4964
imp 4965 89
imp 4962 4966
all 4967
spec 176 17 825
spec 4968 0 4969
spec 4956 122 4970
= 4926 4941
imp 4972 89
all 4973
imp 4974 89
= 4940 4925
imp 4976 89
all 4977
imp 4978 89
+ 137 433
+ 4980 1
+ 433 137
= 4981 4982
imp 4983 89
all 4984
imp 4985 89
+ 4982 1
= 4987 5
imp 4988 89
all 4989
imp 4990 89
= 4981 5
imp 4992 89
all 4993
imp 4994 89
imp 4991 4995
imp 4986 4996
+ 0 122
+ 433 725
+ 4999 1
= 5000 17
imp 5001 89
all 5002
imp 5003 89
= 5000 5
imp 5005 89
all 5006
imp 5007 89
imp 118 5008
imp 5004 5009
all 5010
+ 17 122
spec 135 5012 825
spec 5011 4921 5013
spec 4997 4998 5014
= 5012 4921
= 4939 1
imp 5017 4995
spec 120 5012 825
spec 5018 4921 5019
= 1 4925
spec 4049 17 4050
refl 4921
law 5023
subst 5021 4921 5012 5022 5024
mp 5016 5020 5025
mp 4979 5015 5026
= 138 4941
imp 5028 89
all 5029
imp 5030 89
= 4987 433
imp 5032 89
all 5033
imp 5034 89
= 2846 5
imp 5036 89
all 5037
imp 5038 89
imp 5039 4991
imp 5035 5040
+ 725 433
+ 5042 1
= 5043 17
imp 5044 89
all 5045
imp 5046 89
= 5043 5
imp 5048 89
all 5049
imp 5050 89
imp 118 5051
imp 5047 5052
all 5053
spec 135 4921 825
spec 5054 122 5055
spec 5041 4998 5056
mp 4930 5057 825
= 122 4998
= 137 1
imp 5060 5039
spec 120 122 825
spec 5061 4998 5062
= 1 4941
spec 3 122 825
refl 4998
law 5066
subst 5064 4998 122 5065 5067
mp 5059 5063 5068
mp 5031 5058 5069
mp 4975 5027 5070
mp 4945 4971 5071
mp 4937 4938 5072
mp 309 4933 5073
intro 5074
= 2596 137
imp 5076 89
all 5077
imp 5078 89
= 4926 434
imp 5080 89
all 5081
imp 5082 89
= 4987 1333
imp 5084 89
all 5085
imp 5086 89
+ 1333 1
= 5088 5
imp 5089 89
all 5090
imp 5091 89
imp 5092 4991
imp 5087 5093
spec 5054 469 5055
spec 5094 122 5095
= 4921 469
= 4925 1
imp 5098 4991
spec 120 4921 825
spec 5099 469 5100
= 1 434
refl 469
law 5103
subst 5102 469 4921 825 5104
mp 5097 5101 5105
mp 5083 5096 5106
= 2374 137
imp 5108 89
all 5109
imp 5110 89
= 2596 1326
imp 5112 89
all 5113
imp 5114 89
* 725 122
= 5088 5116
imp 5117 89
all 5118
imp 5119 89
+ 5116 1
= 5121 5
imp 5122 89
all 5123
imp 5124 89
imp 5125 5092
imp 5120 5126
+ 4030 1
= 5128 17
imp 5129 89
all 5130
imp 5131 89
= 5128 5
imp 5133 89
all 5134
imp 5135 89
imp 118 5136
imp 5132 5137
all 5138
spec 135 469 825
spec 5139 467 5140
spec 5127 122 5141
= 2846 433
imp 5143 89
all 5144
imp 5145 89
= 2851 725
imp 5147 89
all 5148
imp 5149 89
= 5088 1335
imp 5151 89
all 5152
imp 5153 89
imp 118 5154
imp 5150 5155
= 4666 1165
imp 5157 89
all 5158
imp 5159 89
+ 4204 1
= 5161 2154
imp 5162 89
all 5163
imp 5164 89
imp 118 5165
imp 5160 5166
all 5167
= 4721 122
imp 5169 89
all 5170
imp 5171 89
+ 4377 1
= 5173 158
imp 5174 89
all 5175
imp 5176 89
imp 118 5177
imp 5172 5178
all 5179
all 5180
spec 167 137 825
spec 5181 137 5182
spec 5168 1 5183
spec 5156 5 5184
spec 107 137 825
mp 5146 5185 5186
mp 214 5187 3437
mp 5115 5142 5188
= 467 122
= 1326 1
imp 5191 5125
spec 120 467 825
spec 5192 122 5193
mp 5190 5194 825
mp 5111 5189 5195
mp 5079 5107 5196
mp 4930 5075 5197
mp 1703 825 5198
intro 5199
= 1990 137
imp 5201 89
all 5202
imp 5203 89
spec 5202 1 825
= 2135 4925
+ 1 1335
= 5207 2983
= 1335 137
imp 5208 5209
+ 1 4204
= 5211 13
= 4204 5
imp 5212 5213
all 5214
spec 46 436 825
spec 5215 122 5216
spec 5210 137 5217
= 3692 1
+ 1326 436
+ 5116 1335
= 5221 1
* 433 25
* 725 145
= 5224 1
= 5224 1990
refl 5223
law 5227
subst 5226 25 5 825 5228
subst 5225 434 4925 825 5229
= 1 5224
* 725 123
+ 5116 1990
= 5232 5233
* 1165 8
+ 2154 2033
= 5235 5236
all 5237
spec 74 433 825
spec 5238 17 5239
spec 5234 1 5240
subst 5231 5223 5220 5241 5228
subst 5222 5223 4925 5230 5242
= 3692 5207
= 1 5116
refl 1326
law 5246
subst 5245 1326 137 825 5247
refl 2135
law 5249
subst 5244 137 1326 5248 5250
subst 5219 5220 4925 5243 5251
mp 5206 5218 5252
mp 1700 5205 5253
intro 5254
mp 5204 825 5255
intro 5256
gen 5257
mp 117 825 5258
intro 5259
dne 5260
mp 1703 825 5261
intro 5262
mp 210 5200 5263
intro 5264
dne 5265
mp 1703 825 5266
intro 5267
gen 5268
mp 4924 825 5269
intro 5270
dne 5271
mp 1699 825 5272
intro 5273
gen 5274
mp 397 825 5275
intro 5276
dne 5277
intro 5278
intro 5279
gen 5280
gen 5281
gen 5282
mp 411 4920 5283
intro 5284
mp 378 825 825
intro 5286
intro 5287
mp 380 825 5288
intro 5289
dne 5290
mp 249 825 825
intro 5292
intro 5293
mp 377 5291 5294
intro 5295
dne 5296
mp 249 825 5297
mp 380 825 3743
intro 5299
dne 5300
mp 368 825 5301
imp 372 368
imp 507 5303
all 5304
imp 5305 89
imp 943 5306
imp 5307 89
imp 5308 89
imp 1065 5309
mp 5308 825 825
intro 5311
intro 5312
mp 5310 825 5313
intro 5314
dne 5315
mp 5305 825 825
intro 5317
intro 5318
mp 5307 5316 5319
intro 5320
dne 5321
spec 5304 1 5322
mp 372 5323 825
mp 368 5324 825
intro 5325
intro 5326
gen 5327
mp 384 5302 5328
intro 5329
mp 387 5298 5330
intro 5331
intro 5332
gen 5333
gen 5334
gen 5335
mp 394 5285 5336
intro 5337
+ 17 51
+ 5339 1
+ 5 51
= 5340 5341
imp 5342 89
all 5343
imp 5344 89
= 4946 18
imp 5346 89
all 5347
imp 5348 89
= 138 17
imp 5350 89
all 5351
imp 5352 89
imp 5349 5353
all 5354
spec 176 5 825
spec 5355 1 5356
spec 174 51 5357
= 179 5341
imp 5359 89
all 5360
imp 5361 89
= 5340 178
imp 5363 89
all 5364
imp 5365 89
+ 122 51
+ 5367 1
= 5368 272
imp 5369 89
all 5370
imp 5371 89
= 5368 5
imp 5373 89
all 5374
imp 5375 89
imp 1895 5376
imp 5372 5377
+ 1 51
+ 137 51
+ 5380 1
= 5381 17
imp 5382 89
all 5383
imp 5384 89
= 5381 5
imp 5386 89
all 5387
imp 5388 89
imp 118 5389
imp 5385 5390
all 5391
spec 135 5341 825
spec 5392 6 5393
spec 5378 5379 5394
= 5341 6
= 5339 1
imp 5397 5376
spec 120 5341 825
spec 5398 6 5399
+ 51 5
= 1 178
= 178 1
spec 2446 51 2447
= 1 5339
s 3965
+ 17 0
s 5407
= 5408 203
refl 5406
law 5410
subst 5409 3965 5 3967 5411
addS 5 0
law 5413
subst 5397 5406 6 5412 5414
refl 5341
law 5416
subst 5405 5341 6 5415 5417
subst 5403 5341 5401 5404 5418
refl 6
law 5420
subst 5402 6 5401 5419 5421
subst 5397 5401 6 5422 5404
mp 5396 5400 5423
mp 5366 5395 5424
= 7 5341
imp 5426 89
all 5427
imp 5428 89
imp 196 1895
imp 2868 5430
= 568 17
imp 5432 89
all 5433
imp 5434 89
imp 118 2801
imp 5435 5436
all 5437
spec 135 6 825
spec 5438 203 5439
spec 5431 5379 5440
mp 183 5441 825
= 203 5379
= 6 1
imp 5444 196
spec 120 203 825
spec 5445 5379 5446
= 1 5341
spec 15 1 825
spec 14 51 5449
refl 5379
law 5451
subst 5448 5379 260 5450 5452
= 5341 1
+ 1 0
s 5455
= 5406 203
add0 1
law 5458
refl 5456
law 5460
subst 5457 5455 1 5459 5461
addS 1 0
law 5463
subst 5454 5456 203 5462 5464
subst 5448 5379 203 5465 5452
subst 5444 5379 260 5450 5466
subst 5444 260 5379 5453 5467
mp 5443 5447 5468
mp 5429 5442 5469
mp 5362 5425 5470
mp 5345 5358 5471
intro 5472
gen 5473
gen 5474
mp 364 5338 5475
intro 5476
imp 328 89
all 5478
imp 5479 89
imp 2366 89
all 5481
imp 5482 89
spec 5481 1 825
imp 541 2366
imp 608 2398
all 5486
imp 2494 2425
all 5488
all 5489
spec 332 122 825
spec 5490 17 5491
spec 5487 5 5492
spec 5485 1 5493
mp 299 5494 825
mp 328 5484 5495
intro 5496
mp 5483 825 5497
intro 5498
gen 5499
mp 301 825 5500
intro 5501
dne 5502
mp 5480 825 5503
intro 5504
gen 5505
mp 304 3474 5506
intro 5507
dne 5508
mp 359 825 5509
intro 5510
= 5 5
imp 201 5512
+ 59 17
= 5514 17
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 196 5519
imp 5520 89
imp 264 5521
imp 5522 89
imp 5513 5523
imp 5524 89
spec 357 5 825
intro 1448
mp 5513 825 5527
mp 5522 5528 3541
intro 5529
mp 5525 5526 5530
intro 5531
mp 359 825 5532
intro 5533
mp 202 5511 5534
intro 5535
dne 5536
gen 5537
gen 5538
mp 361 5477 5539
intro 5540
mp 311 825 3578
mp 294 825 3569
spec 319 5 825
mp 298 825 2509
intro 5545
dne 5546
mp 296 5544 5547
intro 5548
mp 321 5543 5549
intro 5550
intro 5551
mp 325 5542 5552
intro 5553
intro 5554
gen 5555
gen 5556
gen 5557
gen 5558
mp 333 5541 5559
intro 5560
spec 265 1 825
mp 264 5562 825
imp 2269 89
all 5564
imp 5565 89
imp 2282 89
all 5567
imp 5568 89
subst 335 5 203 825 1448
= 7 178
imp 5571 89
all 5572
imp 5573 89
+ 2884 5
= 5575 137
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
imp 5582 89
all 5583
spec 289 1 825
spec 288 17 5585
+ 2896 1
= 5587 433
imp 5588 89
imp 1875 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 7 569
imp 5598 89
all 5599
imp 5600 89
+ 574 1
= 5602 725
imp 5603 89
imp 5601 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
spec 5610 1 825
= 179 272
imp 5614 89
all 5615
imp 5616 89
imp 5617 5577
imp 5618 89
spec 5592 5 825
mp 5617 825 825
mp 5576 5621 825
intro 5622
mp 5619 5620 5623
intro 5624
mp 5594 5613 5625
intro 5626
mp 5612 825 5627
intro 5628
gen 5629
mp 5578 825 5630
intro 5631
dne 5632
intro 5633
mp 5579 825 825
intro 5635
intro 5636
mp 5581 825 5637
intro 5638
dne 5639
mp 5579 5634 5640
intro 5641
mp 5574 825 825
intro 5643
intro 5644
mp 5581 825 5645
intro 5646
dne 5647
mp 5574 5642 5648
intro 5649
mp 5582 5650 825
mp 5597 825 5651
intro 5652
gen 5653
mp 5584 5586 5654
intro 5655
dne 5656
subst 5569 203 5 5570 5657
mp 5566 825 5658
intro 5659
gen 5660
mp 206 5563 5661
intro 5662
dne 5663
intro 5664
gen 5665
gen 5666
mp 308 5561 5667
intro 5668
= 278 178
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 276 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 288 5679
all 5680
= 5575 0
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5574 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
ind 288
+ 58 0
= 5693 0
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 270 5698
imp 5699 89
spec 5689 0 825
spec 270 1 825
mp 270 825 5702
* 203 0
+ 5704 0
= 5705 0
spec 5695 0 825
* 6 0
+ 5708 0
= 5709 1
mul0 203
law 5711
add0 5704
law 5713
subst 5710 5704 0 5712 5714
mp 5706 5707 5715
intro 5716
mp 5697 5703 5717
intro 5718
mp 5700 5701 5719
intro 5720
mp 5691 5692 5721
+ 577 5
= 5723 272
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 1875 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
mp 282 825 825
intro 5734
intro 5735
mp 284 825 5736
intro 5737
dne 5738
* 569 1
+ 5740 5
= 5741 567
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5601 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
= 6 272
imp 5752 89
s 178
+ 5754 1
= 5755 567
imp 5756 89
all 5757
imp 5758 89
+ 577 178
= 5760 272
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
spec 5749 6 825
= 179 567
imp 5769 89
all 5770
imp 5771 89
imp 5403 89
s 272
+ 5774 1
= 5775 5
imp 5776 89
all 5777
imp 5778 89
imp 5773 5779
imp 1895 5780
spec 220 6 825
spec 5781 272 5782
mp 5772 5783 825
mp 5753 5784 825
mp 5759 825 5785
+ 277 6
= 5787 178
spec 5762 1 825
+ 574 178
= 5790 1
s 278
+ 574 17
s 5793
= 5794 203
refl 5792
law 5796
subst 5795 278 17 825 5797
addS 277 5
law 5799
subst 5791 5792 178 5798 5800
mp 5788 5789 5801
intro 5802
mp 5764 5786 5803
intro 5804
mp 5767 5768 5805
intro 5806
mp 5751 825 5807
intro 5808
+ 577 0
= 5810 272
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 2797 5815
imp 5816 89
spec 5749 0 825
spec 270 122 825
mp 2797 825 5819
* 272 203
+ 5821 0
= 5822 178
spec 5812 203 825
+ 3316 0
= 5825 1
+ 277 272
= 3159 1
+ 64 1
+ 64 178
= 5829 5830
= 1 567
subst 5402 6 272 825 5421
refl 272
law 5834
subst 5832 272 6 5833 5835
+ 58 6
refl 5837
law 5838
subst 5831 6 272 5836 5839
subst 5828 5787 178 5801 5840
mulS 272 1
law 5842
add0 5821
law 5844
subst 5826 5821 5827 5843 5845
subst 5826 5827 178 5841 5846
mp 5823 5824 5847
intro 5848
mp 5814 5820 5849
intro 5850
mp 5817 5818 5851
intro 5852
mp 5751 825 5853
intro 5854
mp 5753 5809 5855
intro 5856
dne 5857
mp 5751 825 5858
intro 5859
gen 5860
mp 281 5739 5861
intro 5862
dne 5863
intro 5864
mp 276 825 825
intro 5866
intro 5867
mp 284 825 5868
intro 5869
dne 5870
mp 276 5865 5871
mp 5733 825 5872
intro 5873
gen 5874
mp 287 825 5875
intro 5876
dne 5877
intro 5878
gen 5879
mp 5681 5722 5880
gen 5881
mp 290 5669 5882
intro 5883
gen 3565
mp 271 5884 5885
intro 5886
spec 208 1 825
mp 202 5888 3539
intro 5889
gen 5890
mp 266 5887 5891
intro 5892
mp 102 825 1455
spec 92 1 825
mp 92 825 5895
intro 825
intro 5897
gen 5898
mp 252 5896 5899
intro 5900
mp 255 5894 5901
intro 5902
gen 5903
mp 259 5893 5904
intro 5905
spec 224 1 825
spec 223 0 5907
mp 243 5908 825
mp 112 5909 3468
intro 5910
gen 5911
mp 245 5906 5912
intro 5913
imp 127 89
= 231 230
= 123 137
imp 5917 89
all 5918
imp 5919 89
= 230 1482
imp 5921 1951
imp 5920 5922
= 1482 231
imp 5924 609
imp 5353 5925
all 5926
spec 236 5 825
spec 5927 17 5928
spec 5923 1 5929
imp 1885 89
imp 5931 1858
spec 216 17 825
spec 5932 5 5933
mp 5915 5934 825
mp 687 5930 5935
* 122 6
= 1 5937
refl 230
law 5939
subst 5938 230 231 825 5940
mp 5916 5936 5941
subst 335 5 17 5942 1448
mp 37 825 5943
intro 5944
= 1482 230
= 122 17
imp 5946 5947
imp 142 5948
* 137 203
= 5950 231
imp 5951 2601
imp 4966 5952
all 5953
spec 236 17 825
spec 5954 5 5955
spec 5949 1 5956
mp 127 5957 825
mp 232 5958 825
mp 37 825 5959
intro 5960
mp 5915 5945 5961
intro 5962
dne 5963
intro 5964
gen 5965
gen 5966
gen 5967
mp 240 5914 5968
intro 5969
* 1 6
= 5971 0
= 137 138
+ 137 0
= 1 5974
refl 2313
law 5976
subst 5975 2313 122 2315 5977
subst 5973 0 1 3537 5978
subst 5060 123 17 825 5979
intro 5980
= 5829 0
+ 927 1
= 5983 0
imp 5984 201
spec 228 64 825
spec 5985 1 5986
+ 927 5
= 5988 1
* 5 178
= 1 5990
mulS 1 5
law 5992
refl 5971
law 5994
subst 5991 5971 5829 5993 5995
subst 5989 5971 0 825 5996
mp 5982 5987 5997
mp 201 5981 5998
intro 5999
+ 5937 5971
+ 5937 0
= 6001 6002
+ 1 5990
= 6004 5455
= 5990 0
imp 6005 6006
* 17 272
+ 1 6008
= 6009 13
= 6008 5
imp 6010 6011
all 6012
spec 46 5971 825
spec 6013 0 6014
spec 6007 5937 6015
* 137 178
+ 6017 5990
= 6018 1
* 123 6
* 4813 178
= 6021 1
* 17 6
* 122 178
= 6024 1
+ 6017 0
= 1 6026
add0 5937
law 6028
refl 6002
law 6030
subst 6027 6002 5937 6029 6031
= 1 6017
refl 5937
law 6034
subst 6033 5937 6023 825 6035
subst 6025 5937 6002 6032 6036
* 1 178
= 6021 6038
refl 6020
law 6040
subst 6039 123 17 825 6041
subst 6022 6023 6002 6037 6042
+ 1204 122
+ 64 6044
+ 1 6045
= 1 6021
* 4465 5401
+ 5 137
+ 51 17
* 6049 6050
= 6051 1
+ 1 64
+ 6053 6044
+ 5 927
+ 6055 1
+ 5 5983
= 6056 6057
spec 23 1 825
spec 22 64 6059
spec 6058 6044 6060
* 1 5401
* 122 5401
+ 6062 6063
* 5 6050
* 137 6050
+ 6065 6066
= 6067 1
+ 6053 6063
+ 6055 6066
= 6070 6056
= 6066 1
+ 122 1204
spec 4049 1204 4050
* 122 51
+ 6075 158
+ 995 156
= 6077 1
+ 122 158
+ 137 156
= 6080 138
refl 6079
law 6082
subst 6081 158 1204 1532 6083
+ 1 156
= 6077 6085
spec 53 122 825
refl 6076
law 6088
subst 6086 6075 122 6087 6089
subst 6078 6079 6073 6084 6090
* 137 260
+ 995 469
= 6092 6093
* 433 8
+ 434 436
= 6095 6096
all 6097
spec 74 122 825
spec 6098 51 6099
spec 6094 5 6100
subst 6072 6076 6073 6091 6101
subst 6072 6073 6044 6074 6102
refl 6069
law 6104
subst 6071 6063 6044 6103 6105
+ 1 6066
= 6067 6107
= 6065 1
+ 52 64
* 5 51
+ 6111 927
+ 1 927
= 6112 6113
spec 53 1 825
refl 6110
law 6116
subst 6114 52 1 6115 6117
* 5 260
+ 6111 59
= 6119 6120
spec 74 1 825
spec 73 51 6122
spec 6121 5 6123
subst 6109 6110 6053 6118 6124
refl 6064
law 6126
subst 6108 6062 6053 6125 6127
subst 6068 6069 6054 6106 6128
* 6049 1
+ 59 469
= 6130 6131
spec 80 1 825
spec 79 122 6133
spec 6132 5401 6134
subst 6052 6064 6054 6129 6135
subst 6052 6054 6046 6061 6136
* 4465 6
* 6049 178
= 6139 6130
refl 6138
law 6141
subst 6140 6 5401 5419 6142
spec 4049 1 4050
subst 6039 123 4465 6144 6041
subst 6022 6138 6048 6143 6145
subst 6022 6048 6046 6137 6146
subst 6047 6020 6046 6147 6041
+ 6044 6053
+ 744 137
+ 6150 6055
= 6151 1
+ 64 122
+ 1 6153
+ 1204 6154
+ 927 137
+ 5 6156
+ 744 6157
= 6158 1
+ 1204 6153
+ 1 6160
+ 744 6156
+ 5 6162
= 6163 8
+ 744 5983
+ 744 1
+ 927 6166
= 6165 6167
+ 1160 8
+ 1160 1
+ 5 6170
= 6169 6171
all 6172
spec 34 1204 825
spec 6173 64 6174
spec 6168 122 6175
refl 6161
law 6177
subst 6164 6160 6045 6176 6178
+ 744 8
+ 5 6166
= 6180 6181
spec 6173 1 6174
spec 6182 6153 6183
subst 6159 6161 6046 6179 6184
+ 122 6053
+ 1204 6186
+ 137 6055
+ 744 6188
= 6189 6166
= 6188 1
+ 122 64
+ 1 6192
+ 137 927
+ 5 6194
= 6195 8
spec 4049 64 4050
refl 6193
law 6198
subst 6196 6192 6153 6197 6199
+ 137 8
+ 5 138
= 6201 6202
+ 433 8
+ 5 2846
= 6204 6205
all 6206
spec 34 122 825
spec 6207 1 6208
spec 6203 64 6209
subst 6191 6193 6154 6200 6210
refl 6187
law 6212
subst 6190 6186 6154 6211 6213
+ 6150 1
+ 744 138
= 6215 6216
+ 1160 5
+ 6218 1
= 6219 6169
all 6220
spec 23 1204 825
spec 6221 122 6222
spec 6217 6053 6223
subst 6152 6187 6155 6214 6224
subst 6152 6155 6046 6185 6225
+ 6044 5971
+ 6150 5990
= 6228 6215
= 5990 1
= 5990 59
subst 6231 6 5401 5419 5995
subst 6230 6062 6053 6125 6232
refl 6227
law 6234
subst 6229 5971 6053 6233 6235
= 6018 6004
= 6017 1
= 6017 469
subst 6239 6 5401 5419 6035
subst 6238 6063 6044 6103 6240
refl 6001
law 6242
subst 6237 5937 6044 6241 6243
subst 6019 6227 6149 6236 6244
subst 6019 6149 6046 6226 6245
subst 6019 6046 6020 6148 6246
subst 6019 6020 6002 6043 6247
mp 6003 6016 6248
mp 5972 6000 6249
mp 5947 825 6250
intro 6251
gen 6252
mp 126 825 6253
intro 6254
dne 6255
intro 6256
intro 6257
gen 6258
gen 6259
gen 6260
mp 237 5970 6261
intro 6262
+ 5 203
= 6264 0
= 203 0
imp 6265 6266
imp 227 6267
all 6268
= 5455 0
imp 6270 3515
ind 227
mp 6271 6272 3531
= 9 0
nz 8
law 6275
s 18
= 6277 1
+ 17 6
= 1 6279
addS 5 1
law 6281
refl 6264
law 6283
subst 6280 6264 9 6282 6284
subst 6278 6264 0 825 6285
mp 6274 6276 6286
intro 6287
dne 6288
intro 6289
intro 6290
gen 6291
mp 6269 6273 6292
gen 6293
mp 229 6263 6294
intro 6295
= 179 17
imp 6297 89
all 6298
imp 6299 89
spec 191 5 825
spec 5438 1 5439
spec 1897 5 6302
imp 611 1895
imp 131 6304
spec 220 5 825
spec 6305 1 6306
mp 118 6307 825
mp 197 6308 825
mp 196 6303 6309
mp 214 6310 825
mp 6300 6301 6311
intro 6312
dne 6313
intro 6314
intro 6315
gen 6316
gen 6317
mp 225 6296 6318
intro 6319
mp 202 5888 825
= 568 122
imp 6322 89
all 6323
imp 6324 89
spec 6323 1 825
+ 567 5
= 6327 1
= 1 143
refl 145
law 6330
subst 6329 145 17 825 6331
subst 310 17 145 6332 3573
= 6327 138
+ 51 4465
+ 122 203
+ 137 6
= 1 6337
= 6337 1
+ 122 260
+ 137 5401
= 6341 1
+ 51 123
+ 51 4813
= 6344 260
refl 6343
law 6346
subst 6345 123 4465 6144 6347
+ 137 260
+ 51 138
= 6349 6350
spec 6207 51 6208
spec 6351 1 6352
subst 6342 6343 6335 6348 6353
= 6337 138
refl 6336
law 6356
subst 6355 203 260 5467 6357
subst 6339 6340 6335 6354 6358
subst 6338 6336 6335 6359 6357
+ 51 122
+ 6361 1
+ 51 137
+ 6363 5
= 6364 1
+ 6363 1
= 6366 6350
+ 5401 1
+ 51 8
= 6368 6369
all 6370
spec 23 51 825
spec 6371 122 6372
spec 6367 1 6373
subst 6365 6343 6335 6348 6374
= 6327 13
= 567 1
spec 4049 51 4050
= 1 5380
= 5380 1
s 2313
s 5974
= 6382 203
refl 6381
law 6384
subst 6383 2313 122 2315 6385
addS 122 0
law 6387
subst 6380 6381 272 6386 6388
refl 5367
law 6390
subst 6379 5367 272 6389 6391
subst 6377 5367 6361 6378 6392
refl 589
law 6394
subst 6376 272 6361 6393 6395
subst 6328 6362 6335 6375 6396
subst 6328 6335 6336 6360 6397
subst 6334 203 5 5570 6398
subst 6328 145 17 6333 6399
mp 1888 6326 6400
intro 6401
mp 6325 825 6402
intro 6403
gen 6404
mp 206 6321 6405
intro 6406
dne 6407
mp 1891 825 6408
intro 6409
= 122 123
= 1 2313
add0 17
law 6413
refl 5407
law 6415
subst 6412 5407 17 6414 6416
subst 6411 0 1 3537 6417
subst 2575 25 5 825 6418
mp 37 825 6419
intro 6420
dne 6421
mp 1891 825 6422
intro 6423
mp 202 6410 6424
intro 6425
dne 6426
mp 1891 825 6427
intro 6428
gen 6429
mp 117 825 6430
intro 6431
dne 6432
intro 6433
intro 6434
gen 6435
gen 6436
mp 221 6320 6437
intro 6438
imp 196 89
= 8 178
imp 6441 89
all 6442
imp 6443 89
imp 6440 6444
all 6445
imp 216 6446
all 6447
imp 112 89
imp 6449 243
all 6450
ind 216
mp 112 825 3468
intro 6453
dne 6454
intro 6455
gen 6456
mp 6451 6452 6457
= 8 567
imp 6459 89
all 6460
imp 6461 89
spec 185 1 825
spec 184 17 6463
spec 5932 1 825
imp 1885 2829
spec 185 17 825
spec 6466 1 6467
mp 131 6468 825
subst 2801 203 5 5570 6469
mp 1891 825 6470
intro 6471
mp 3429 6465 6472
mp 3433 6464 6473
subst 6462 203 5 5570 6474
mp 1786 825 6475
intro 6476
gen 6477
mp 206 6321 6478
intro 6479
dne 6480
mp 6444 825 6481
intro 6482
= 8 272
imp 6484 89
all 6485
imp 6486 89
spec 112 6 825
subst 6487 0 1 3537 6488
mp 6444 825 6489
intro 6490
mp 202 6483 6491
intro 6492
dne 6493
intro 6494
gen 6495
intro 6496
gen 6497
mp 6448 6458 6498
mp 217 6439 6499
intro 6500
imp 6266 89
= 6 203
imp 6503 89
all 6504
imp 6505 89
imp 6502 6506
imp 208 6507
all 6508
imp 3515 89
= 0 203
imp 6511 89
all 6512
imp 6513 89
imp 6510 6514
ind 208
mp 3515 825 1923
intro 6517
dne 6518
intro 6519
mp 6515 6516 6520
= 203 203
spec 6504 1 825
refl 203
law 6524
mp 6522 6523 6525
intro 6526
intro 6527
intro 6528
gen 6529
mp 6509 6521 6530
mp 209 6501 6531
intro 6532
mp 196 6303 825
spec 120 1 825
spec 119 5 6535
subst 335 5 1 825 1448
mp 1833 6536 6537
mp 214 6534 6538
mp 6300 6301 6539
intro 6540
intro 6541
gen 6542
gen 6543
mp 200 6533 6544
intro 6545
nz 1
law 6547
= 6264 3965
+ 1 6
= 6550 5455
= 6 0
imp 6551 6552
+ 1 178
= 6554 13
= 178 5
imp 6555 6556
all 6557
spec 46 203 825
spec 6558 0 6559
spec 6553 5 6560
= 6279 1
+ 178 5
= 6563 1
= 1 5407
refl 3965
law 6566
subst 6565 3965 5 3967 6567
subst 6564 5 3965 6568 825
+ 51 13
= 1 6563
+ 6050 5
= 6572 1
+ 51 18
= 6574 260
refl 6369
law 6576
subst 6575 8 13 4911 6577
+ 6050 1
+ 51 25
= 6579 6580
spec 6371 5 6372
spec 6581 1 6582
subst 6573 6369 6570 6578 6583
= 6563 13
refl 7
law 6586
subst 6585 6 5401 5419 6587
subst 6564 6368 6570 6584 6588
subst 6571 7 6570 6589 6587
+ 5 260
+ 17 5401
= 6592 1
+ 17 260
= 6594 6580
+ 122 8
+ 5 123
= 6596 6597
all 6598
spec 34 5 825
spec 6599 51 6600
spec 6595 1 6601
subst 6593 6369 6570 6578 6602
= 6279 25
subst 6604 203 260 5467 6284
subst 6562 6591 6570 6603 6605
subst 6562 6570 7 6590 6606
subst 6562 7 3965 6569 6607
mp 6549 6561 6608
mp 6266 6548 6609
mp 89 825 6610
intro 6611
gen 6612
mp 189 825 6613
intro 6614
dne 6615
intro 6616
gen 6617
mp 192 6546 6618
intro 6619
spec 2866 1 825
+ 272 5
= 6622 203
= 1 145
refl 25
law 6625
subst 6624 25 5 825 6626
subst 335 5 25 6627 1448
= 6622 1
+ 51 42
s 25
s 145
= 1 6632
= 6632 1
+ 42 51
+ 4430 51
= 6636 1
+ 1 6050
= 6591 6369
spec 34 1 825
spec 33 51 6640
spec 6639 17 6641
+ 1 5339
+ 5 5367
= 6644 8
spec 4466 51 4467
refl 6643
law 6647
subst 6645 5339 6050 6646 6648
+ 4430 1
= 6650 6597
spec 22 17 6059
spec 6651 51 6652
subst 6637 6643 6638 6649 6653
subst 6637 6638 6630 6642 6654
s 42
= 1 6636
+ 42 0
s 6658
+ 4430 0
s 6660
= 6661 203
add0 42
law 6663
refl 6659
law 6665
subst 6662 6658 42 6664 6666
addS 42 0
law 6668
subst 6637 6659 6656 6667 6669
refl 6635
law 6671
subst 6657 6635 6656 6670 6672
= 6632 203
refl 6631
law 6675
subst 6674 25 42 4468 6676
subst 6634 6656 6635 6673 6677
subst 6634 6635 6630 6655 6678
subst 6633 6631 6630 6679 6676
+ 6361 5
= 6681 1
+ 51 145
= 6683 260
refl 6580
law 6685
subst 6684 25 42 4468 6686
= 6362 6343
spec 6371 17 6372
spec 6688 1 6689
subst 6682 6580 6630 6687 6690
= 6622 13
= 272 1
= 1 5367
= 5367 1
= 6381 203
refl 5408
law 6697
subst 6696 5407 17 6414 6698
addS 17 0
law 6700
subst 6695 5408 178 6699 6701
refl 5339
law 6703
subst 6694 5339 178 6702 6704
subst 6693 5339 6050 6646 6705
refl 179
law 6707
subst 6692 178 6050 6706 6708
subst 6629 6579 6630 6691 6709
subst 6629 6630 6631 6680 6710
subst 6623 25 5 6628 6711
mp 180 6621 6712
intro 6713
mp 2868 825 6714
intro 6715
gen 6716
mp 117 825 6717
intro 6718
dne 6719
intro 6720
gen 6721
gen 6722
mp 186 6620 6723
intro 6724
spec 140 1 825
+ 123 5
= 6727 18
= 4946 123
= 4813 122
imp 6729 6730
+ 433 17
+ 6732 1
= 6733 8
= 6732 5
imp 6734 6735
all 6736
spec 40 123 825
spec 6737 17 6738
spec 6731 5 6739
+ 4813 17
= 6741 1
+ 1 4430
+ 143 5
= 1 6744
= 6744 1
+ 4732 5
= 6747 1
+ 5 4465
spec 6599 1 6600
spec 32 122 6750
+ 17 4813
= 6752 25
refl 6597
law 6754
subst 6753 123 4465 6144 6755
+ 4732 1
+ 17 138
= 6757 6758
= 169 6596
all 6760
spec 23 5 825
spec 6761 122 6762
spec 6759 1 6763
subst 6748 6597 6749 6756 6764
subst 6748 6749 6743 6751 6765
= 6744 13
refl 169
law 6768
subst 6767 145 4430 4757 6769
subst 6746 6650 6743 6766 6770
subst 6745 169 6743 6771 6769
+ 4465 5
+ 6049 17
= 6774 1
+ 1 145
+ 5 143
= 6777 8
refl 6776
law 6779
subst 6778 145 4430 4757 6780
+ 6049 1
= 6782 6202
spec 22 122 6059
spec 6783 5 6784
subst 6775 6776 6743 6781 6785
= 6741 42
refl 6727
law 6788
subst 6787 123 4465 6144 6789
subst 6742 6773 6743 6786 6790
subst 6742 6743 169 6772 6791
subst 6742 169 18 825 6792
mp 6728 6740 6793
mp 124 6726 6794
intro 6795
mp 142 825 6796
intro 6797
gen 6798
mp 172 825 6799
intro 6800
dne 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 177 6725 6806
intro 6807
+ 1486 1
= 6809 156
imp 6810 89
all 6811
imp 6812 89
* 725 137
+ 6814 1
= 6815 1486
imp 6816 89
all 6817
imp 6818 89
+ 1204 469
+ 1486 6820
= 6821 156
spec 6817 6820 825
+ 744 64
+ 6814 6824
= 6825 928
+ 725 17
= 1 6827
refl 4957
law 6829
subst 6828 4957 137 825 6830
subst 2386 137 4957 6831 2997
* 6827 5
+ 744 6833
+ 6814 6834
* 6827 1
= 6835 6836
= 1 4813
refl 123
law 6839
subst 6838 123 17 825 6840
subst 310 17 123 6841 3573
= 6835 1
+ 1204 1160
+ 1503 6844
+ 64 6845
* 4957 123
* 6827 4813
= 1 6848
= 6848 1
+ 5 433
* 6851 4465
+ 17 725
* 6853 6049
= 6854 1
+ 64 1204
+ 1503 1160
+ 6856 6857
+ 927 744
+ 4181 1171
+ 6859 6860
= 6861 1
+ 1204 6857
+ 64 6863
+ 744 6860
+ 927 6865
= 6866 5983
+ 4181 1
+ 744 6868
+ 4181 6166
= 6869 6870
spec 6173 1503 6174
spec 6871 1160 6872
refl 6864
law 6874
subst 6867 6863 6845 6873 6875
+ 6859 1
= 6877 6167
+ 749 5
+ 6879 1
+ 749 8
= 6880 6881
all 6882
spec 23 64 825
spec 6883 1204 6884
spec 6878 6857 6885
subst 6862 6864 6846 6876 6886
* 5 4465
* 433 4465
+ 6888 6889
* 17 6049
* 725 6049
+ 6891 6892
= 6893 1
+ 6856 6889
+ 6859 6892
= 6896 6877
= 6892 1
+ 436 1486
+ 1335 6814
= 6900 1
+ 1503 1486
+ 4181 6814
= 6903 6868
= 1990 4067
spec 66 433 825
spec 6905 122 6906
refl 6902
law 6908
subst 6904 1486 1160 6907 6909
+ 1 6814
= 6900 6911
spec 6905 1 6906
refl 6899
law 6914
subst 6912 436 1503 6913 6915
subst 6901 6902 6857 6910 6916
* 725 8
+ 1335 1990
= 6918 6919
spec 5238 1 5239
spec 6920 122 6921
subst 6898 6899 6857 6917 6922
refl 6895
law 6924
subst 6897 6889 6857 6923 6925
+ 1 6892
= 6893 6927
= 6891 1
+ 59 1204
+ 69 744
+ 1 744
= 6931 6932
= 70 1047
spec 66 5 825
spec 6934 1 6935
refl 6930
law 6937
subst 6933 59 64 6936 6938
* 122 8
+ 158 316
= 6940 6941
all 6942
spec 74 5 825
spec 6943 1 6944
spec 72 122 6945
subst 6929 6930 6856 6939 6946
refl 6890
law 6948
subst 6928 6888 6856 6947 6949
subst 6894 6895 6858 6926 6950
* 6853 1
+ 70 1990
= 6952 6953
* 145 1
+ 316 59
= 6955 6956
all 6957
spec 80 5 825
spec 6958 433 6959
spec 6954 4465 6960
subst 6855 6890 6858 6951 6961
subst 6855 6858 6846 6887 6962
* 6851 123
* 6853 4813
= 6965 6952
refl 6964
law 6967
subst 6966 123 4465 6144 6968
* 1 4813
= 6848 6970
spec 4537 5 4538
refl 6847
law 6973
subst 6971 4957 6851 6972 6974
subst 6850 6964 6852 6969 6975
subst 6850 6852 6846 6963 6976
subst 6849 6847 6846 6977 6974
+ 1503 1204
+ 64 6979
+ 1160 6980
+ 4181 744
+ 927 6982
+ 1171 6983
= 6984 1
+ 1160 6979
+ 64 6986
+ 1171 6982
+ 927 6988
= 6989 5983
= 6988 1
+ 1160 1204
+ 1503 6992
+ 1171 744
+ 4181 6994
= 6995 6868
+ 1171 1
+ 1 1171
= 6997 6998
spec 15 1160 825
spec 6999 1204 7000
refl 6993
law 7002
subst 6996 6992 6844 7001 7003
+ 1171 6868
+ 4181 6997
= 7005 7006
+ 1284 8
+ 1284 1
+ 5 7009
= 7008 7010
all 7011
spec 34 1160 825
spec 7012 1503 7013
spec 7007 1204 7014
subst 6991 6993 6845 7004 7015
refl 6987
law 7017
subst 6990 6986 6845 7016 7018
+ 1171 5983
+ 927 6997
= 7020 7021
spec 7012 64 7013
spec 7022 6979 7023
subst 6985 6987 6846 7019 7024
* 4957 1
+ 1204 7026
+ 1160 7027
+ 1171 6834
= 7029 6997
= 6834 1
+ 64 1503
+ 1204 7032
+ 927 4181
+ 744 7034
= 7035 1
+ 1204 1503
+ 64 7037
+ 744 4181
+ 927 7039
= 7040 5983
= 6166 6932
spec 15 1204 825
spec 7042 1503 7043
refl 7038
law 7045
subst 7041 7037 6979 7044 7046
spec 6168 1503 6175
subst 7036 7038 6980 7047 7048
= 6834 6166
= 6833 1
* 6851 1
* 6853 5
= 7053 1
+ 59 436
+ 69 1335
= 7056 1
+ 64 436
+ 927 1335
= 7059 5983
refl 7058
law 7061
subst 7060 436 1503 6913 7062
= 7056 5207
refl 7055
law 7065
subst 7064 59 64 6936 7066
subst 7057 7058 7032 7063 7067
spec 6954 1 6960
subst 7054 7055 7032 7068 7069
= 6833 64
refl 7026
law 7072
subst 7071 4957 6851 6972 7073
subst 7051 7052 7032 7070 7074
refl 7027
law 7076
subst 7050 7026 7032 7075 7077
subst 7031 7033 6980 7049 7078
refl 7028
law 7080
subst 7030 7027 6980 7079 7081
+ 1 6834
= 6835 7083
+ 1486 7027
refl 7085
law 7086
subst 7084 1486 1160 6907 7087
subst 6843 7028 6981 7082 7088
subst 6843 6981 6846 7025 7089
subst 6843 6846 6847 6978 7090
subst 6837 123 17 6842 7091
subst 6826 4957 137 6832 7092
mp 6822 6823 7093
intro 7094
mp 6819 825 7095
intro 7096
gen 7097
mp 126 825 7098
intro 7099
dne 7100
mp 6813 825 7101
intro 7102
gen 7103
mp 141 825 7104
intro 7105
dne 7106
intro 7107
intro 7108
gen 7109
gen 7110
gen 7111
gen 7112
mp 168 6808 7113
intro 7114
+ 433 122
+ 7116 1
= 7117 143
imp 7118 89
all 7119
imp 7120 89
+ 725 137
+ 7122 1
= 7123 7116
imp 7124 89
all 7125
imp 7126 89
+ 7116 8
= 7128 143
spec 7125 8 825
+ 7122 18
= 7131 4465
+ 6827 1
= 7131 7133
= 7131 1
+ 122 433
+ 5 7136
+ 1 7137
+ 4957 123
+ 6827 4813
= 1 7140
= 7140 1
+ 6851 4465
+ 6853 6049
= 7144 1
+ 1 7136
+ 5 7146
spec 32 7136 6750
+ 433 4465
+ 5 7149
+ 725 6049
+ 17 7151
= 7152 25
= 7151 1
+ 1 7116
+ 5 7122
= 7156 8
spec 4537 122 4538
refl 7155
law 7159
subst 7157 7116 7136 7158 7160
+ 1165 8
+ 5 4666
= 7162 7163
all 7164
spec 34 433 825
spec 7165 1 7166
spec 4421 122 7167
subst 7154 7155 7146 7161 7168
refl 7150
law 7170
subst 7153 7149 7146 7169 7171
+ 6853 1
+ 17 2851
= 7173 7174
spec 6761 433 6762
spec 7175 4465 7176
subst 7145 7150 7147 7172 7177
subst 7145 7147 7138 7148 7178
+ 6851 123
+ 6853 4813
= 7181 7173
refl 7180
law 7183
subst 7182 123 4465 6144 7184
+ 1 4813
= 7140 7186
refl 7139
law 7188
subst 7187 4957 6851 6972 7189
subst 7142 7180 7143 7185 7190
subst 7142 7143 7138 7179 7191
subst 7141 7139 7138 7192 7189
+ 7136 13
+ 137 725
+ 7195 4889
= 7196 1
+ 1 6851
+ 122 7198
+ 5 6853
+ 137 7200
= 7201 1
+ 122 6851
+ 1 7203
+ 137 6853
+ 5 7205
= 7206 8
+ 137 25
= 7208 6758
spec 6207 5 6208
spec 7209 433 7210
refl 7204
law 7212
subst 7207 7203 7137 7211 7213
spec 6203 6851 6209
subst 7202 7204 7138 7214 7215
+ 433 13
+ 122 7217
+ 725 4889
+ 137 7219
= 7220 138
= 7219 1
+ 1 4957
+ 5 6827
= 7224 8
refl 7223
law 7226
subst 7225 4957 6851 6972 7227
spec 4421 5 7167
subst 7222 7223 7198 7228 7229
refl 7218
law 7231
subst 7221 7217 7198 7230 7232
+ 7195 1
+ 137 2851
= 7234 7235
= 4958 6204
all 7237
spec 23 122 825
spec 7238 433 7239
spec 7236 13 7240
subst 7197 7218 7199 7233 7241
subst 7197 7199 7138 7216 7242
+ 7136 8
+ 7195 18
= 7245 7234
refl 7244
law 7247
subst 7246 8 13 4911 7248
+ 1 18
= 7131 7250
refl 7128
law 7252
subst 7251 7116 7136 7158 7253
subst 7135 7244 7194 7249 7254
subst 7135 7194 7138 7243 7255
subst 7135 7138 7139 7193 7256
subst 7134 123 17 6842 7257
subst 7132 4957 137 6832 7258
mp 7129 7130 7259
intro 7260
mp 7127 825 7261
intro 7262
gen 7263
mp 126 825 7264
intro 7265
dne 7266
mp 7121 825 7267
intro 7268
gen 7269
mp 141 825 7270
intro 7271
dne 7272
intro 7273
intro 7274
gen 7275
gen 7276
gen 7277
gen 7278
mp 155 7115 7279
intro 7280
= 6201 17
spec 2848 8 825
+ 433 18
= 7284 1
= 7284 13
= 1 6732
refl 4813
law 7288
subst 7287 4813 122 825 7289
refl 122
law 7291
subst 850 122 4813 7290 7292
+ 1 6049
+ 6732 5
= 1 7295
= 7295 1
+ 17 433
+ 7298 5
= 7299 1
+ 5 2983
spec 32 137 6750
+ 17 4957
= 7303 25
spec 4173 1 4174
refl 6202
law 7306
subst 7304 138 2983 7305 7307
+ 7298 1
+ 17 2846
= 7309 7310
spec 6761 137 6762
spec 7311 1 7312
subst 7300 6202 7301 7308 7313
subst 7300 7301 7294 7302 7314
= 7295 13
spec 4173 5 4174
refl 4946
law 7318
subst 7316 4813 6049 7317 7319
subst 7297 6782 7294 7315 7320
subst 7296 4946 7294 7321 7319
+ 137 13
+ 433 4889
= 7324 1
+ 5 6732
= 7326 8
refl 7186
law 7328
subst 7327 4813 6049 7317 7329
spec 4422 1 4423
spec 6206 5 7331
subst 7325 7186 7294 7330 7332
= 7284 2846
refl 6201
law 7335
subst 7334 8 13 4911 7336
subst 7285 7323 7294 7333 7337
subst 7285 7294 4946 7322 7338
subst 7286 4813 122 7293 7339
subst 7285 123 17 6842 7340
mp 7282 7283 7341
intro 7342
mp 2850 825 7343
intro 7344
gen 7345
mp 126 825 7346
intro 7347
dne 7348
mp 5353 825 7349
intro 7350
gen 7351
mp 126 825 7352
intro 7353
dne 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
mp 136 7281 7360
intro 7361
= 3965 1
spec 116 0 825
= 5407 1
subst 7365 5 1 825 3967
mp 7363 7364 7366
intro 7367
intro 7368
gen 7369
gen 7370
mp 121 7362 7371
intro 7372
spec 110 1 825
mp 3 7374 2524
intro 7375
gen 7376
mp 113 7373 7377
intro 7378
= 5455 1
spec 105 0 825
mp 7380 7381 5459
intro 7382
gen 7383
mp 108 7379 7384
intro 7385
* 1 0
= 7387 0
spec 100 0 825
mul0 1
law 7390
mp 7388 7389 7391
intro 7392
gen 7393
mp 103 7386 7394
intro 7395
spec 95 1 825
spec 56 1 825
mp 56 7397 7398
intro 7399
gen 7400
mp 98 7396 7401
intro 7402
spec 90 51 825
mp 53 7404 6115
intro 7405
gen 7406
mp 93 7403 7407
intro 7408
* 69 203
* 17 231
= 7410 7411
imp 84 7412
all 7413
* 59 0
* 5 7387
= 7415 7416
ind 84
* 69 0
= 7419 1
= 2302 70
= 1 3517
refl 7387
law 7423
subst 7422 7387 0 7391 7424
refl 3517
law 7426
subst 7421 0 7387 7425 7427
= 1 2302
mul0 5
law 7430
subst 7429 3517 0 7431 7427
subst 1914 3517 7416 7428 7432
mul0 59
law 7434
subst 7420 0 7416 7433 7435
mp 7417 7418 7436
* 536 6
= 7438 1
+ 82 69
* 536 5
+ 7441 536
= 7442 1
+ 83 69
* 122 69
+ 7445 536
= 7446 1
+ 59 5
* 17 7448
+ 69 17
* 122 7450
= 7451 316
= 1 6023
mulS 5 1
law 7454
refl 231
law 7456
subst 7453 231 7448 7455 7457
refl 7449
law 7459
subst 7452 7448 231 7458 7460
= 1 7451
* 122 295
+ 7445 316
= 7463 7464
* 137 8
+ 467 469
= 7466 7467
all 7468
spec 74 17 825
spec 7469 59 7470
spec 7465 5 7471
subst 7462 7449 7444 7472 7460
subst 7447 7449 7411 7461 7473
+ 1 536
= 7442 7475
refl 7440
law 7477
subst 7476 82 83 825 7478
subst 7443 7444 7411 7474 7479
mulS 69 1
law 7481
subst 7439 7440 7411 7480 7482
intro 7483
gen 7484
mp 7414 7437 7485
gen 7486
gen 7487
mp 87 7409 7488
intro 7489
* 4921 5
= 7491 1
* 1 18
* 5 4921
= 7494 1
+ 1047 64
+ 1204 927
= 7497 1
+ 70 64
+ 158 927
= 7500 2262
spec 66 1 825
spec 65 5 7502
refl 7499
law 7504
subst 7501 64 59 7503 7505
= 7497 6113
spec 65 17 7502
refl 7496
law 7509
subst 7507 1047 70 7508 7510
subst 7498 7499 77 7506 7511
* 5 123
+ 1204 59
= 7513 7514
spec 73 17 6122
spec 7515 5 7516
subst 7495 7496 77 7512 7517
* 4921 1
* 1 4921
= 7519 7520
spec 66 18 825
spec 7521 1 7522
subst 7492 7493 77 7518 7523
gen 7524
gen 7525
gen 7526
mp 81 7490 7527
intro 7528
* 17 6264
+ 69 230
= 7530 7531
imp 72 7532
all 7533
* 5 5455
+ 59 3517
= 7535 7536
ind 72
* 17 3965
= 7539 1
= 69 1
+ 59 0
+ 69 0
= 7543 295
refl 7542
law 7545
subst 7544 0 3517 7432 7546
= 1 7543
add0 59
law 7549
subst 7548 7542 59 7550 7546
subst 7541 7542 7536 7547 7551
= 7539 70
refl 7535
law 7554
subst 7553 5455 1 5459 7555
subst 7540 59 7536 7552 7556
mp 7537 7538 7557
* 122 6279
= 7559 1
* 17 9
* 122 6277
= 7562 1
+ 68 17
* 122 18
+ 7565 122
= 7566 1
+ 71 17
+ 536 158
+ 7569 122
= 7570 1
+ 70 17
+ 69 7572
+ 158 122
+ 536 7574
= 7575 537
mulS 17 1
law 7577
subst 5938 230 7572 7578 5940
refl 7573
law 7580
subst 7576 7572 230 7579 7581
+ 7569 1
+ 536 2262
= 7583 7584
+ 2582 1
+ 594 8
= 7586 7587
all 7588
spec 23 69 825
spec 7589 70 7590
spec 7585 17 7591
subst 7571 7573 7531 7582 7592
= 7566 4465
refl 7564
law 7595
subst 7594 68 71 825 7596
subst 7567 7568 7531 7593 7597
mulS 17 8
law 7599
subst 7563 7564 7531 7598 7600
= 7559 316
refl 7530
law 7603
subst 7602 6264 9 6282 7604
subst 7560 7561 7531 7601 7605
intro 7606
gen 7607
mp 7534 7558 7608
gen 7609
gen 7610
mp 75 7529 7611
intro 7612
* 203 5
= 231 7614
imp 65 7615
all 7616
= 7387 48
ind 65
= 3517 1
= 1 2527
spec 49 1 825
refl 48
law 7623
subst 7621 48 0 7622 7624
subst 7620 0 48 7625 7391
mp 7618 7619 7626
= 6023 1
= 7450 1
+ 64 5
* 6 17
= 1 7631
spec 62 1 825
spec 61 5 7633
refl 7614
law 7635
subst 7632 7614 7630 7634 7636
= 7450 42
refl 7448
law 7639
subst 7638 59 64 825 7640
subst 7629 7630 7614 7637 7641
subst 7628 7448 7614 7642 7455
intro 7643
gen 7644
mp 7617 7627 7645
gen 7646
mp 67 7613 7647
intro 7648
* 6 203
+ 231 203
= 7650 7651
imp 61 7652
all 7653
+ 7387 0
= 5704 7655
ind 61
= 5708 1
+ 3517 0
= 1 7659
add0 7387
law 7661
refl 7655
law 7663
subst 7660 7655 7387 7662 7664
subst 1914 7387 7655 7665 7425
subst 7658 0 7655 7666 5712
mp 7656 7657 7667
* 178 6
= 7669 1
+ 2881 178
= 7671 1
+ 60 6
+ 69 5
+ 7674 178
= 7675 1
+ 60 5
s 7677
+ 7674 17
s 7679
= 7680 1
+ 7448 1
s 7682
+ 7450 5
s 7684
= 7685 1
+ 7448 203
+ 7450 6
= 7688 6550
refl 7687
law 7690
subst 7689 7448 231 7458 7691
= 1 7688
addS 7448 1
law 7694
subst 7693 7687 7683 7695 7691
subst 7686 7687 7651 7692 7696
= 7680 203
+ 7674 1
+ 295 5
= 7699 7700
+ 2515 1
+ 537 5
= 7702 7703
all 7704
spec 29 59 825
spec 7705 1 7706
spec 7701 5 7707
refl 7678
law 7709
subst 7698 7677 7682 7708 7710
subst 7681 7683 7651 7697 7711
addS 60 5
law 7713
subst 7676 7678 7651 7712 7714
= 7671 6554
subst 7716 58 60 825 5839
subst 7672 7673 7651 7715 7717
mulS 6 1
law 7719
subst 7670 5837 7651 7718 7720
intro 7721
gen 7722
mp 7654 7668 7723
gen 7724
mp 63 7649 7725
intro 7726
* 51 203
= 7728 203
imp 56 7729
all 7730
* 51 0
= 7732 0
ind 56
mul0 51
law 7735
mp 7733 7734 7736
* 51 6
= 7738 1
+ 55 51
* 51 5
+ 7741 51
= 7742 1
+ 55 0
s 7744
+ 7741 0
s 7746
= 7747 1
s 55
s 7741
= 7750 203
refl 7749
law 7752
subst 7751 55 1 825 7753
= 7747 203
add0 55
law 7756
refl 7745
law 7758
subst 7755 7744 55 7757 7759
subst 7748 7749 203 7754 7760
addS 55 0
law 7762
subst 7743 7745 203 7761 7763
mulS 51 1
law 7765
subst 7739 7740 203 7764 7766
intro 7767
gen 7768
mp 7731 7737 7769
mp 57 7727 7770
intro 7771
= 6111 1
+ 7387 1
+ 3517 5
= 7775 1
= 7775 13
refl 7774
law 7778
subst 7777 7387 0 7391 7779
subst 7776 2 1 2524 7780
mulS 1 0
law 7782
subst 7773 7774 1 7781 7783
gen 7784
mp 54 7772 7785
intro 7786
* 0 203
= 7788 0
imp 49 7789
all 7790
* 0 0
= 7792 0
ind 49
mul0 0
law 7795
mp 7793 7794 7796
* 0 6
= 7798 1
+ 48 0
+ 2527 0
= 7801 1
add0 48
law 7803
subst 7802 48 0 825 7804
mulS 0 1
law 7806
subst 7799 7800 0 7805 7807
intro 7808
gen 7809
mp 7791 7797 7810
mp 50 7787 7811
intro 7812
= 123 25
imp 7814 5947
= 138 8
imp 7816 2601
all 7817
spec 40 17 825
spec 7818 5 7819
spec 7815 1 7820
= 145 1
= 4430 1
spec 14 5 5449
subst 7823 13 8 7824 825
subst 7822 42 8 7825 4468
mp 36 7821 7826
intro 7827
gen 7828
gen 7829
gen 7830
mp 47 7813 7831
intro 7832
+ 17 203
= 7834 6264
imp 7835 37
imp 38 7836
all 7837
= 3965 5455
imp 7839 114
ind 38
subst 7365 5455 1 5459 825
subst 610 3965 1 7842 6568
intro 7843
mp 7840 7841 7844
= 6631 9
inj 25 8
law 7847
+ 122 6
= 7849 1
subst 7850 6264 9 6282 825
= 1 7849
addS 17 1
law 7853
refl 7834
law 7855
subst 7852 7834 6631 7854 7856
subst 6634 7834 9 7851 7857
mp 7846 7848 7858
mp 36 825 7859
intro 7860
intro 7861
gen 7862
mp 7838 7845 7863
gen 7864
gen 7865
mp 41 7833 7866
intro 7867
+ 122 18
= 7869 1
+ 4921 5
= 7871 1
+ 4889 1
+ 5012 1
+ 17 123
= 7874 7875
spec 6761 17 6762
spec 7876 1 7877
= 7871 13
spec 4466 5 4467
refl 19
law 7881
subst 7879 18 4889 7880 7882
subst 7872 7873 31 7878 7883
= 1 7871
+ 4921 1
+ 122 25
= 7886 7887
= 4946 6201
all 7889
spec 23 17 825
spec 7890 5 7891
spec 7888 1 7892
subst 7885 19 20 7893 7882
subst 7870 19 31 7884 7894
gen 7895
gen 7896
gen 7897
mp 35 7868 7898
intro 7899
+ 17 13
+ 145 17
= 1 7902
spec 7890 1 7891
spec 6760 5 7904
refl 26
law 7906
subst 7903 26 7901 7905 7907
= 7869 123
refl 20
law 7910
subst 7909 8 13 4911 7911
subst 7870 7901 26 7908 7912
subst 7872 20 26 7913 7893
gen 7914
gen 7915
gen 7916
mp 30 7900 7917
intro 7918
+ 18 203
+ 17 6264
= 7920 7921
imp 21 7922
all 7923
+ 8 0
+ 5 5455
= 7925 7926
ind 21
+ 18 0
= 7929 1
= 18 25
= 1 3965
refl 5455
law 7933
subst 7932 5455 1 5459 7934
refl 8
law 7936
subst 7931 1 5455 7935 7937
add0 8
law 7939
subst 7930 8 7926 7938 7940
mp 7927 7928 7941
+ 4921 6
= 7943 1
s 19
s 7871
= 7946 1
s 20
s 7869
= 7949 1
+ 17 9
+ 122 6277
= 7952 123
refl 7951
law 7954
subst 7953 9 6264 6285 7955
= 1 7952
addS 17 8
law 7958
subst 7957 7951 7948 7959 7955
subst 7950 7951 7921 7956 7960
= 7946 203
refl 7945
law 7963
subst 7962 19 20 825 7964
subst 7947 7948 7921 7961 7965
addS 18 1
law 7967
subst 7944 7945 7921 7966 7968
intro 7969
gen 7970
mp 7924 7942 7971
gen 7972
gen 7973
mp 24 7919 7974
intro 7975
+ 203 5
= 6264 7977
imp 14 7978
all 7979
= 5455 2
ind 14
= 1 4947
refl 2
law 7984
subst 7983 2 1 2524 7985
subst 7363 1 2 7986 5459
mp 7981 7982 7987
s 13
+ 6 17
= 1 7990
spec 11 1 825
spec 10 5 7992
refl 7977
law 7994
subst 7991 7977 7989 7993 7995
= 6277 203
refl 9
law 7998
subst 7997 8 13 825 7999
subst 6278 7989 7977 7996 8000
subst 6562 9 7977 8001 6282
intro 8002
gen 8003
mp 7980 7988 8004
gen 8005
mp 16 7976 8006
intro 8007
+ 6 203
s 6264
= 8009 8010
imp 10 8011
all 8012
+ 203 0
= 8014 5456
ind 10
+ 6 0
= 8017 1
subst 6503 1 5455 7935 6525
add0 203
law 8020
subst 8018 203 5456 8019 8021
mp 8015 8016 8022
+ 178 6
= 8024 1
s 7
s 6563
= 8027 1
s 9
s 6277
= 8030 203
refl 8029
law 8032
subst 8031 9 6264 6285 8033
= 8027 203
refl 8026
law 8036
subst 8035 7 9 825 8037
subst 8028 8029 8010 8034 8038
addS 6 1
law 8040
subst 8025 8026 8010 8039 8041
intro 8042
gen 8043
mp 8013 8023 8044
gen 8045
mp 12 8008 8046
intro 8047
+ 0 203
= 8049 203
imp 3 8050
all 8051
+ 0 0
= 8053 0
ind 3
add0 0
law 8056
mp 8054 8055 8057
+ 0 6
= 8059 1
s 2
s 4947
= 8062 203
refl 8061
law 8064
subst 8063 2 1 825 8065
addS 0 1
law 8067
subst 8060 8061 203 8066 8068
intro 8069
gen 8070
mp 8052 8058 8071
mp 4 8048 8072"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → False))))))) :=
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
