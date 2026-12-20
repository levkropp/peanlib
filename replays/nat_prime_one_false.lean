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
= 4 1
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 1
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
imp 17 16
imp 15 18
all 19
imp 20 6
imp 9 21
imp 22 6
imp 23 6"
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
= 7 5
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
s 51
+ 95 1
= 96 51
imp 97 89
all 98
imp 99 89
= 59 51
imp 101 89
all 102
imp 103 89
= 1 51
imp 105 89
imp 106 105
imp 104 107
all 108
imp 109 89
imp 100 110
imp 111 89
imp 112 89
hyp
mp 112 114 114
intro 115
intro 116
spec 93 51 114
mp 100 114 114
intro 119
intro 120
mp 111 114 121
intro 122
dne 123
mp 100 118 124
intro 125
mp 113 117 126
intro 127
s 1
= 129 0
nz 1
law 131
+ 5 129
+ 5 0
= 133 134
+ 1 6
+ 1 0
= 136 137
= 6 0
imp 138 139
s 17
+ 1 141
= 142 13
= 141 5
imp 143 144
all 145
spec 46 129 114
spec 146 0 147
spec 140 5 148
+ 17 6
= 150 1
+ 141 5
= 152 1
+ 17 0
= 1 154
add0 5
law 156
refl 134
law 158
subst 155 134 5 157 159
subst 153 5 134 160 114
+ 51 13
= 1 152
+ 51 5
+ 164 1
+ 51 17
+ 166 5
= 167 1
+ 51 8
+ 51 18
+ 51 1
= 170 171
= 25 42
spec 15 5 114
spec 173 1 174
refl 169
law 176
subst 172 8 13 175 177
+ 166 1
+ 51 25
= 179 180
= 165 169
all 182
spec 23 51 114
spec 183 5 184
spec 181 1 185
subst 168 169 162 178 186
= 152 13
= 141 1
+ 5 51
spec 173 51 174
+ 17 51
= 1 192
= 192 1
s 134
s 154
= 196 129
refl 195
law 198
subst 197 134 5 157 199
addS 5 0
law 201
subst 194 195 6 200 202
refl 190
law 204
subst 193 190 6 203 205
subst 189 190 164 191 206
refl 7
law 208
subst 188 6 164 207 209
subst 153 165 162 187 210
subst 163 7 162 211 209
+ 5 171
+ 17 164
= 214 1
+ 17 171
= 216 180
v n3
+ 218 8
+ 218 1
+ 5 220
= 219 221
all 222
spec 34 5 114
spec 223 51 224
spec 217 1 225
subst 215 169 162 178 226
= 150 25
= 6 1
+ 1 51
spec 15 1 114
spec 14 51 231
= 1 190
= 190 1
s 137
= 195 129
add0 1
law 237
refl 235
law 239
subst 236 137 1 238 240
addS 1 0
law 242
subst 234 235 129 241 243
refl 230
law 245
subst 233 230 129 244 246
subst 229 230 171 232 247
refl 133
law 249
subst 228 129 171 248 250
subst 151 213 162 227 251
subst 151 162 7 212 252
subst 151 7 134 161 253
mp 135 149 254
mp 130 132 255
mp 89 114 256
intro 257
gen 258
mp 91 114 259
intro 260
dne 261
intro 262
gen 263
mp 94 128 264
intro 265
* 69 129
* 5 129
* 17 268
= 267 269
imp 84 270
all 271
* 59 0
* 1 0
* 5 274
= 273 275
ind 84
* 69 0
= 278 1
= 0 1
* 5 0
* 17 0
= 282 70
= 1 281
mul0 1
law 285
refl 274
law 287
subst 284 274 0 286 288
refl 281
law 290
subst 283 0 274 289 291
= 1 282
mul0 5
law 294
subst 293 281 0 295 291
subst 280 281 275 292 296
mul0 59
law 298
subst 279 0 275 297 299
mp 276 277 300
* 218 17
* 302 6
= 303 1
+ 82 69
* 302 5
+ 306 302
= 307 1
+ 83 69
* 218 69
+ 310 302
= 311 1
+ 59 5
* 17 313
+ 69 17
* 218 315
* 218 1
= 316 317
* 17 6
= 1 319
mulS 5 1
law 321
refl 268
law 323
subst 320 268 313 322 324
refl 314
law 326
subst 318 313 268 325 327
= 1 316
+ 69 1
* 218 330
+ 310 317
= 331 332
v n4
* 334 8
* 334 5
* 334 1
+ 336 337
= 335 338
all 339
spec 74 17 114
spec 340 59 341
spec 333 5 342
subst 329 314 309 343 327
subst 312 314 269 328 344
+ 1 302
= 307 346
refl 305
law 348
subst 347 82 83 114 349
subst 308 309 269 345 350
mulS 69 1
law 352
subst 304 305 269 351 353
intro 354
gen 355
mp 272 301 356
gen 357
gen 358
mp 87 266 359
intro 360
+ 218 17
* 362 5
= 363 1
* 1 18
* 5 362
= 366 1
* 1 17
+ 368 64
* 5 218
* 5 17
+ 370 371
= 372 1
+ 70 64
* 218 5
+ 375 371
+ 375 1
= 376 377
spec 66 1 114
spec 65 5 379
refl 374
law 381
subst 378 64 59 380 382
+ 1 371
= 372 384
spec 65 17 379
refl 369
law 387
subst 385 368 70 386 388
subst 373 374 77 383 389
* 5 220
+ 370 59
= 391 392
spec 74 1 114
spec 73 17 394
spec 393 5 395
subst 367 369 77 390 396
* 362 1
* 1 362
= 398 399
spec 66 18 114
spec 400 1 401
subst 364 365 77 397 402
gen 403
gen 404
gen 405
mp 81 361 406
intro 407
* 17 133
* 17 129
+ 69 410
= 409 411
imp 72 412
all 413
* 5 137
+ 59 281
= 415 416
ind 72
* 17 134
= 419 1
= 69 1
+ 59 0
+ 69 0
= 423 330
refl 422
law 425
subst 424 0 281 296 426
= 1 423
add0 59
law 429
subst 428 422 59 430 426
subst 421 422 416 427 431
= 419 70
refl 415
law 434
subst 433 137 1 238 435
subst 420 59 416 432 436
mp 417 418 437
* 218 150
= 439 1
* 17 9
s 18
* 218 442
= 443 1
+ 68 17
* 218 18
+ 446 218
= 447 1
+ 71 17
+ 302 375
+ 450 218
= 451 1
+ 70 17
+ 69 453
+ 375 218
+ 302 455
+ 302 1
= 456 457
* 218 6
= 1 459
mulS 17 1
law 461
refl 410
law 463
subst 460 410 453 462 464
refl 454
law 466
subst 458 453 410 465 467
+ 450 1
+ 302 377
= 469 470
* 334 218
+ 472 5
+ 473 1
+ 472 8
= 474 475
all 476
spec 23 69 114
spec 477 70 478
spec 471 17 479
subst 452 454 411 468 480
+ 1 218
= 447 482
refl 445
law 484
subst 483 68 71 114 485
subst 448 449 411 481 486
mulS 17 8
law 488
subst 444 445 411 487 489
= 439 317
addS 5 1
law 492
refl 409
law 494
subst 491 133 9 493 495
subst 440 441 411 490 496
intro 497
gen 498
mp 414 438 499
gen 500
gen 501
mp 75 408 502
intro 503
* 129 5
= 268 505
imp 65 506
all 507
= 274 48
ind 65
= 281 1
* 0 5
= 1 512
spec 49 1 114
refl 48
law 515
subst 513 48 0 514 516
subst 511 0 48 517 286
mp 509 510 518
= 319 1
= 315 1
+ 64 5
* 6 17
= 1 523
spec 62 1 114
spec 61 5 525
refl 505
law 527
subst 524 505 522 526 528
= 315 42
refl 313
law 531
subst 530 59 64 114 532
subst 521 522 505 529 533
subst 520 313 505 534 322
intro 535
gen 536
mp 508 519 537
gen 538
mp 67 504 539
intro 540
* 6 129
+ 268 129
= 542 543
imp 61 544
all 545
* 129 0
+ 274 0
= 547 548
ind 61
* 6 0
= 551 1
+ 281 0
= 1 553
add0 274
law 555
refl 548
law 557
subst 554 548 274 556 558
subst 280 274 548 559 289
mul0 129
law 561
subst 552 0 548 560 562
mp 549 550 563
* 141 6
= 565 1
+ 58 6
* 141 5
+ 568 141
= 569 1
+ 60 6
+ 69 5
+ 572 141
= 573 1
+ 60 5
s 575
+ 572 17
s 577
= 578 1
+ 313 1
s 580
+ 315 5
s 582
= 583 1
+ 313 129
+ 315 6
= 586 136
refl 585
law 588
subst 587 313 268 325 589
= 1 586
addS 313 1
law 592
subst 591 585 581 593 589
subst 584 585 543 590 594
= 578 129
+ 572 1
+ 330 5
= 597 598
+ 302 5
+ 600 1
+ 457 5
= 601 602
all 603
spec 29 59 114
spec 604 1 605
spec 599 5 606
refl 576
law 608
subst 596 575 580 607 609
subst 579 581 543 595 610
addS 60 5
law 612
subst 574 576 543 611 613
= 569 142
refl 567
law 616
subst 615 58 60 114 617
subst 570 571 543 614 618
mulS 6 1
law 620
subst 566 567 543 619 621
intro 622
gen 623
mp 546 564 624
gen 625
mp 63 541 626
intro 627
* 51 129
= 629 129
imp 56 630
all 631
* 51 0
= 633 0
ind 56
mul0 51
law 636
mp 634 635 637
* 51 6
= 639 1
+ 55 51
* 51 5
+ 642 51
= 643 1
+ 55 0
s 645
+ 642 0
s 647
= 648 1
s 55
s 642
= 651 129
refl 650
law 653
subst 652 55 1 114 654
= 648 129
add0 55
law 657
refl 646
law 659
subst 656 645 55 658 660
subst 649 650 129 655 661
addS 55 0
law 663
subst 644 646 129 662 664
mulS 51 1
law 666
subst 640 641 129 665 667
intro 668
gen 669
mp 632 638 670
mp 57 628 671
intro 672
* 5 51
= 674 1
+ 274 1
+ 281 5
= 677 1
spec 3 1 114
= 677 13
refl 676
law 681
subst 680 274 0 286 682
subst 678 2 1 679 683
mulS 1 0
law 685
subst 675 676 1 684 686
gen 687
mp 54 673 688
intro 689
* 0 129
= 691 0
imp 49 692
all 693
* 0 0
= 695 0
ind 49
mul0 0
law 698
mp 696 697 699
* 0 6
= 701 1
+ 48 0
+ 512 0
= 704 1
add0 48
law 706
subst 705 48 0 114 707
mulS 0 1
law 709
subst 702 703 0 708 710
intro 711
gen 712
mp 694 700 713
mp 50 690 714
intro 715
= 220 25
= 218 17
imp 717 718
+ 334 1
= 720 8
= 334 5
imp 721 722
all 723
spec 40 17 114
spec 724 5 725
spec 719 1 726
+ 218 5
= 728 1
+ 5 218
= 730 1
spec 14 5 231
subst 731 13 8 732 114
= 220 482
spec 15 17 114
spec 734 1 735
subst 729 42 8 733 736
mp 36 727 737
intro 738
gen 739
gen 740
gen 741
mp 47 716 742
intro 743
+ 17 129
= 745 133
imp 746 37
imp 38 747
all 748
= 134 137
= 5 1
imp 750 751
ind 38
= 17 1
= 154 1
subst 755 137 1 238 114
subst 754 134 1 756 160
intro 757
mp 752 753 758
s 25
= 760 9
inj 25 8
law 762
s 728
= 764 1
+ 218 6
= 766 1
subst 767 133 9 493 114
= 1 766
addS 17 1
law 770
refl 745
law 772
subst 769 745 760 771 773
subst 765 745 9 768 774
mp 761 763 775
mp 36 114 776
intro 777
intro 778
gen 779
mp 749 759 780
gen 781
gen 782
mp 41 744 783
intro 784
+ 218 18
= 786 1
+ 362 5
= 788 1
+ 5 17
+ 790 1
+ 17 218
+ 792 1
+ 17 220
= 793 794
+ 728 1
= 796 219
all 797
spec 23 5 114
spec 798 17 799
spec 795 1 800
= 788 13
spec 734 5 735
refl 19
law 804
subst 802 18 790 803 805
subst 789 791 31 801 806
= 1 788
+ 362 1
+ 218 25
= 809 810
+ 334 5
+ 812 1
+ 334 8
= 813 814
all 815
spec 23 17 114
spec 816 5 817
spec 811 1 818
subst 808 19 20 819 805
subst 787 19 31 807 820
gen 821
gen 822
gen 823
mp 35 785 824
intro 825
+ 17 13
+ 728 17
= 1 828
spec 816 1 817
spec 797 5 830
refl 26
law 832
subst 829 26 827 831 833
= 786 220
refl 20
law 836
subst 835 8 13 175 837
subst 787 827 26 834 838
subst 789 20 26 839 819
gen 840
gen 841
gen 842
mp 30 826 843
intro 844
+ 18 129
+ 17 133
= 846 847
imp 21 848
all 849
+ 8 0
+ 5 137
= 851 852
ind 21
+ 18 0
= 855 1
= 18 25
= 1 134
refl 137
law 859
subst 858 137 1 238 860
refl 8
law 862
subst 857 1 137 861 863
add0 8
law 865
subst 856 8 852 864 866
mp 853 854 867
+ 362 6
= 869 1
s 19
s 788
= 872 1
s 20
s 786
= 875 1
+ 17 9
+ 218 442
= 878 220
= 1 150
subst 880 133 9 493 250
refl 877
law 882
subst 879 9 133 881 883
= 1 878
addS 17 8
law 886
subst 885 877 874 887 883
subst 876 877 847 884 888
= 872 129
refl 871
law 891
subst 890 19 20 114 892
subst 873 874 847 889 893
addS 18 1
law 895
subst 870 871 847 894 896
intro 897
gen 898
mp 850 868 899
gen 900
gen 901
mp 24 845 902
intro 903
+ 129 5
= 133 905
imp 14 906
all 907
= 137 2
ind 14
= 134 1
+ 0 5
= 1 912
refl 2
law 914
subst 913 2 1 679 915
subst 911 1 2 916 238
mp 909 910 917
= 442 1
s 13
+ 6 17
= 1 921
spec 11 1 114
spec 10 5 923
refl 905
law 925
subst 922 905 920 924 926
= 442 129
refl 9
law 929
subst 928 8 13 114 930
subst 919 920 905 927 931
subst 151 9 905 932 493
intro 933
gen 934
mp 908 918 935
gen 936
mp 16 904 937
intro 938
+ 6 129
s 133
= 940 941
imp 10 942
all 943
+ 129 0
= 945 235
ind 10
+ 6 0
= 948 1
= 6 129
refl 129
law 951
subst 950 1 137 861 952
add0 129
law 954
subst 949 129 235 953 955
mp 946 947 956
+ 141 6
= 958 1
s 7
s 152
= 961 1
s 9
s 442
= 964 129
refl 963
law 966
subst 965 9 133 881 967
= 961 129
refl 960
law 970
subst 969 7 9 114 971
subst 962 963 941 968 972
addS 6 1
law 974
subst 959 960 941 973 975
intro 976
gen 977
mp 944 957 978
gen 979
mp 12 939 980
intro 981
+ 0 129
= 983 129
imp 3 984
all 985
+ 0 0
= 987 0
ind 3
add0 0
law 990
mp 988 989 991
+ 0 6
= 993 1
s 2
s 912
= 996 129
refl 995
law 998
subst 997 2 1 114 999
addS 0 1
law 1001
subst 994 995 129 1000 1002
intro 1003
gen 1004
mp 986 992 1005
mp 4 982 1006"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ 0))))) → False)) → False) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ 0)))))) → False) :=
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
