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
s 7
s 8
= 4 9
bot
imp 10 11
all 12
imp 13 11
v n1
* 15 3
= 16 9
imp 17 11
all 18
imp 19 11
= 3 1
imp 21 11
= 3 9
imp 22 23
imp 20 24
all 25
imp 26 11
imp 14 27
imp 28 11"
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
s 481
s 482
= 59 483
imp 484 83
all 485
imp 486 83
imp 487 83
imp 478 488
imp 291 489
all 490
s 483
+ 492 1
* 479 479
= 493 494
imp 495 83
all 496
imp 497 83
= 287 483
imp 499 83
all 500
imp 501 83
= 493 230
imp 503 83
all 504
imp 505 83
imp 189 488
imp 291 507
all 508
= 1 483
imp 297 510
imp 487 511
all 512
imp 513 83
imp 502 514
imp 515 83
imp 509 516
imp 506 517
imp 502 518
hyp
spec 463 483 520
spec 519 286 521
+ 286 481
= 523 483
spec 500 481 520
= 523 1
+ 51 51
+ 51 527
+ 51 528
+ 51 529
+ 51 530
+ 51 531
= 483 1
+ 531 51
= 534 1
+ 530 51
+ 51 536
= 537 207
= 536 1
+ 529 51
+ 51 540
= 541 207
= 540 1
+ 528 51
+ 51 544
= 545 207
= 544 1
+ 527 51
+ 51 548
= 549 207
+ 527 1
+ 51 207
= 551 552
+ 51 5
+ 554 1
+ 51 8
= 555 556
all 557
spec 23 51 520
spec 558 51 559
spec 553 51 560
refl 549
law 562
subst 550 548 528 561 563
+ 528 1
+ 51 551
= 565 566
spec 558 527 559
spec 567 51 568
subst 547 549 529 564 569
refl 545
law 571
subst 546 544 529 570 572
+ 529 1
+ 51 565
= 574 575
spec 558 528 559
spec 576 51 577
subst 543 545 530 573 578
refl 541
law 580
subst 542 540 530 579 581
+ 530 1
+ 51 574
= 583 584
spec 558 529 559
spec 585 51 586
subst 539 541 531 582 587
refl 537
law 589
subst 538 536 531 588 590
+ 531 1
+ 51 583
= 592 593
spec 558 530 559
spec 594 51 595
subst 535 537 532 591 596
s 531
= 1 534
+ 531 0
s 600
= 601 178
add0 531
law 603
refl 601
law 605
subst 602 600 531 604 606
addS 531 0
law 608
subst 535 601 598 607 609
refl 534
law 611
subst 599 534 598 610 612
= 483 178
= 482 1
s 530
= 1 536
+ 530 0
s 618
= 619 178
add0 530
law 621
refl 619
law 623
subst 620 618 530 622 624
addS 530 0
law 626
subst 539 619 616 625 627
refl 536
law 629
subst 617 536 616 628 630
= 482 178
= 481 1
s 529
= 1 540
+ 529 0
s 636
= 637 178
add0 529
law 639
refl 637
law 641
subst 638 636 529 640 642
addS 529 0
law 644
subst 543 637 634 643 645
refl 540
law 647
subst 635 540 634 646 648
= 481 178
= 480 1
s 528
= 1 544
+ 528 0
s 654
= 655 178
add0 528
law 657
refl 655
law 659
subst 656 654 528 658 660
addS 528 0
law 662
subst 547 655 652 661 663
refl 544
law 665
subst 653 544 652 664 666
= 480 178
= 479 1
s 527
= 1 548
= 548 1
+ 527 0
s 673
= 674 178
add0 527
law 676
refl 674
law 678
subst 675 673 527 677 679
addS 527 0
law 681
subst 672 674 670 680 682
refl 548
law 684
subst 671 548 670 683 685
= 479 178
= 1 527
= 527 1
+ 51 0
s 690
= 691 178
add0 51
law 693
refl 691
law 695
subst 692 690 51 694 696
addS 51 0
law 698
subst 689 691 286 697 699
refl 527
law 701
subst 688 527 286 700 702
refl 479
law 704
subst 687 286 527 703 705
subst 669 670 548 686 706
subst 669 548 528 561 707
refl 480
law 709
subst 668 479 528 708 710
subst 651 652 544 667 711
subst 651 544 529 570 712
refl 481
law 714
subst 650 480 529 713 715
subst 633 634 540 649 716
subst 633 540 530 579 717
refl 482
law 719
subst 632 481 530 718 720
subst 615 616 536 631 721
subst 615 536 531 588 722
refl 483
law 724
subst 614 482 531 723 725
subst 533 598 534 613 726
subst 533 534 532 597 727
subst 510 483 532 728 725
+ 527 530
spec 553 530 560
+ 527 481
= 732 551
refl 732
law 734
subst 733 481 530 718 735
+ 1 481
= 523 737
refl 523
law 739
subst 738 286 527 703 740
subst 526 732 730 736 741
subst 526 730 532 731 742
subst 526 532 483 729 743
mp 524 525 744
intro 745
mp 502 522 746
+ 492 51
= 748 494
spec 496 51 520
= 748 1
+ 51 532
+ 51 752
= 1 494
= 494 1
* 528 528
= 756 1
+ 528 531
= 758 1
+ 527 531
+ 51 760
= 761 207
spec 553 531 560
refl 761
law 764
subst 762 760 752 763 765
spec 567 531 568
subst 759 761 753 766 767
* 51 528
* 527 528
+ 769 770
= 771 1
+ 528 770
= 773 565
= 770 1
+ 528 528
= 776 1
+ 527 528
+ 51 778
= 779 207
spec 553 528 560
refl 779
law 782
subst 780 778 530 781 783
spec 567 528 568
subst 777 779 531 784 785
+ 769 769
= 787 1
+ 528 769
= 789 565
= 769 1
* 51 527
+ 208 792
= 793 1
+ 51 792
= 795 207
= 792 1
+ 208 208
= 798 1
+ 51 208
= 800 207
spec 56 51 520
refl 800
law 803
subst 801 208 51 802 804
+ 1 208
= 798 806
refl 798
law 808
subst 807 208 51 802 809
subst 799 800 527 805 810
* 51 207
+ 208 55
= 812 813
* 51 8
* 51 5
+ 816 55
= 815 817
all 818
spec 74 51 520
spec 819 51 820
spec 814 51 821
subst 797 798 527 811 822
refl 795
law 824
subst 796 792 527 823 825
+ 1 792
= 793 827
refl 793
law 829
subst 828 208 51 802 830
subst 794 795 528 826 831
spec 814 527 821
subst 791 793 528 832 833
refl 789
law 835
subst 790 769 528 834 836
+ 1 769
= 787 838
refl 787
law 840
subst 839 769 528 834 841
subst 788 789 776 837 842
* 527 1
+ 55 55
= 844 845
* 554 1
+ 55 59
= 847 848
all 849
spec 80 51 520
spec 850 51 851
spec 846 528 852
subst 775 787 776 843 853
subst 775 776 531 786 854
refl 773
law 856
subst 774 770 531 855 857
+ 1 770
= 771 859
refl 771
law 861
subst 860 769 528 834 862
subst 772 773 758 858 863
* 528 1
+ 55 844
= 865 866
spec 850 527 851
spec 867 528 868
subst 757 771 758 864 869
subst 757 758 753 768 870
* 528 479
= 872 865
refl 872
law 874
subst 873 479 528 708 875
* 1 479
= 494 877
refl 494
law 879
subst 878 479 528 708 880
subst 755 872 756 876 881
subst 755 756 753 871 882
subst 754 494 753 883 880
+ 752 51
= 885 1
+ 532 51
+ 51 887
= 888 207
= 887 1
+ 51 534
= 891 207
refl 891
law 893
subst 892 534 532 597 894
+ 532 1
+ 51 592
= 896 897
spec 558 531 559
spec 898 51 899
subst 890 891 752 895 900
refl 888
law 902
subst 889 887 752 901 903
+ 752 1
+ 51 896
= 905 906
spec 558 532 559
spec 907 51 908
subst 886 888 753 904 909
+ 1 51
= 748 911
= 492 1
s 532
= 1 887
+ 532 0
s 916
= 917 178
add0 532
law 919
refl 917
law 921
subst 918 916 532 920 922
addS 532 0
law 924
subst 890 917 914 923 925
refl 887
law 927
subst 915 887 914 926 928
= 492 178
refl 492
law 931
subst 930 483 532 728 932
subst 913 914 887 929 933
subst 913 887 752 901 934
refl 748
law 936
subst 912 492 752 935 937
subst 751 885 753 910 938
subst 751 753 494 884 939
mp 749 750 940
intro 941
mp 498 747 942
= 1 286
= 465 483
imp 945 83
all 946
imp 947 83
= 465 5
imp 949 83
all 950
imp 951 83
imp 952 83
* 286 479
+ 954 51
= 955 1
= 955 911
= 954 1
* 527 479
= 959 844
refl 959
law 961
subst 960 479 528 708 962
= 954 877
refl 954
law 965
subst 964 286 527 703 966
subst 958 959 770 963 967
subst 958 770 531 855 968
refl 955
law 970
subst 957 954 531 969 971
subst 956 534 532 597 972
subst 956 532 483 729 973
spec 473 479 520
subst 953 955 483 974 975
subst 487 1 286 520 520
mp 948 976 977
intro 978
spec 199 1 520
spec 198 286 980
mp 478 981 520
mp 291 982 520
mp 944 979 983
intro 984
intro 985
intro 986
gen 987
mp 491 943 988
intro 989
* 286 17
+ 991 51
= 465 992
imp 993 83
spec 470 5 520
spec 994 1 995
mp 468 996 520
mp 83 520 997
intro 998
gen 999
mp 470 520 1000
intro 1001
dne 1002
intro 1003
gen 1004
mp 474 990 1005
intro 1006
imp 189 83
s 992
+ 1009 1
= 1010 992
imp 1011 83
all 1012
imp 1013 83
spec 166 467 520
+ 992 1
= 1016 992
imp 1017 83
all 1018
imp 1019 83
* 286 106
+ 1021 51
s 1022
+ 1023 1
= 1024 1022
imp 1025 83
all 1026
imp 1027 83
+ 1022 1
= 1029 5
imp 1030 83
all 1031
imp 1032 83
= 1024 5
imp 1034 83
all 1035
imp 1036 83
imp 1033 1037
imp 1028 1038
* 286 121
+ 1040 51
s 1041
+ 1042 1
= 1043 17
imp 1044 83
all 1045
imp 1046 83
= 1043 5
imp 1048 83
all 1049
imp 1050 83
imp 102 1051
imp 1047 1052
all 1053
s 467
spec 119 1055 520
spec 1054 467 1056
spec 1039 467 1057
* 286 153
+ 1059 1
= 1060 992
imp 1061 83
all 1062
imp 1063 83
= 1010 1059
imp 1065 83
all 1066
imp 1067 83
* 286 256
= 1024 1069
imp 1070 83
all 1071
imp 1072 83
+ 1069 1
= 1074 5
imp 1075 83
all 1076
imp 1077 83
imp 1078 1037
imp 1073 1079
* 286 6
spec 1054 1081 1056
spec 1080 467 1082
= 1055 1081
= 1009 1
imp 1085 1037
spec 104 1055 520
spec 1086 1081 1087
+ 5 5
+ 51 1089
+ 51 1090
= 1 1059
= 1059 1
* 527 554
+ 51 17
* 527 1095
= 1096 1
+ 554 554
+ 1095 1095
= 1099 1
+ 5 554
+ 51 1101
+ 17 1095
+ 51 1103
= 1104 207
+ 17 207
+ 51 25
= 1106 1107
+ 106 8
+ 5 107
= 1109 1110
all 1111
spec 34 5 520
spec 1112 51 1113
spec 1108 5 1114
refl 1102
law 1116
subst 1105 1101 1090 1115 1117
+ 1095 1
= 1119 1107
spec 558 5 559
spec 1120 554 1121
subst 1100 1102 1091 1118 1122
* 51 554
+ 1124 1124
* 51 1095
+ 1126 1126
= 1127 1
+ 554 1124
+ 1095 1126
= 1130 1119
= 1126 1
+ 208 816
* 51 17
+ 208 1134
= 1135 1
+ 51 816
+ 51 1134
= 1138 207
spec 56 5 520
refl 1137
law 1141
subst 1139 816 5 1140 1142
+ 1 1134
= 1135 1144
refl 1133
law 1146
subst 1145 208 51 802 1147
subst 1136 1137 554 1143 1148
spec 814 5 821
subst 1132 1133 554 1149 1150
refl 1129
law 1152
subst 1131 1124 554 1151 1153
+ 1 1126
= 1127 1155
refl 1125
law 1157
subst 1156 1124 554 1151 1158
subst 1128 1129 1098 1154 1159
spec 846 554 852
subst 1097 1125 1098 1160 1161
subst 1097 1098 1091 1123 1162
* 527 6
* 527 153
= 1165 844
= 153 1
+ 5 51
= 25 42
spec 15 5 520
spec 1169 51 1170
+ 17 51
= 1 1172
= 1172 1
+ 5 0
s 1175
+ 17 0
s 1177
= 1178 178
add0 5
law 1180
refl 1176
law 1182
subst 1179 1175 5 1181 1183
addS 5 0
law 1185
subst 1174 1176 6 1184 1186
refl 1168
law 1188
subst 1173 1168 6 1187 1189
subst 1167 1168 554 1171 1190
refl 1164
law 1192
subst 1166 6 554 1191 1193
* 1 153
= 1059 1195
refl 1081
law 1197
subst 1196 286 527 703 1198
subst 1093 1164 1094 1194 1199
subst 1093 1094 1091 1163 1200
subst 1092 1081 1091 1201 1198
+ 1090 51
+ 17 17
+ 51 1204
+ 1205 51
= 1206 1
+ 1089 51
+ 51 1208
+ 1204 51
+ 51 1210
= 1211 207
= 1210 1
+ 5 1168
+ 17 1172
= 1215 25
refl 1214
law 1217
subst 1216 1168 554 1171 1218
+ 1204 1
+ 17 25
= 1220 1221
+ 129 1
= 1223 1109
all 1224
spec 23 5 520
spec 1225 5 1226
spec 1222 51 1227
subst 1213 1214 1101 1219 1228
subst 1213 1101 1090 1115 1229
refl 1209
law 1231
subst 1212 1208 1090 1230 1232
+ 1205 1
+ 51 1220
= 1234 1235
spec 558 1089 559
spec 1236 51 1237
subst 1207 1209 1091 1233 1238
s 1090
= 1 1206
+ 1090 0
s 1242
+ 1205 0
s 1244
= 1245 178
add0 1090
law 1247
refl 1243
law 1249
subst 1246 1242 1090 1248 1250
addS 1090 0
law 1252
subst 1207 1243 1240 1251 1253
refl 1203
law 1255
subst 1241 1203 1240 1254 1256
= 1009 178
= 992 1
= 992 911
= 991 1
* 527 5
* 527 17
= 1263 1
+ 816 816
+ 1134 1134
= 1266 1
+ 5 816
+ 17 1134
= 1269 25
refl 1268
law 1271
subst 1270 816 5 1140 1272
= 1266 1144
refl 1265
law 1275
subst 1274 816 5 1140 1276
subst 1267 1268 1089 1273 1277
spec 846 5 852
subst 1264 1265 1089 1278 1279
* 1 17
= 991 1281
refl 466
law 1283
subst 1282 286 527 703 1284
subst 1261 1262 1089 1280 1285
refl 467
law 1287
subst 1260 466 1089 1286 1288
subst 1259 1208 1090 1230 1289
refl 1055
law 1291
subst 1258 467 1090 1290 1292
subst 1085 1240 1203 1257 1293
subst 1085 1203 1091 1239 1294
subst 1085 1091 1081 1202 1295
mp 1084 1088 1296
mp 1068 1083 1297
+ 466 1
= 1299 992
imp 1300 83
all 1301
imp 1302 83
= 1060 466
imp 1304 83
all 1305
imp 1306 83
= 1074 991
imp 1308 83
all 1309
imp 1310 83
+ 991 1
= 1312 5
imp 1313 83
all 1314
imp 1315 83
imp 1316 1078
imp 1311 1317
* 286 320
+ 1319 1
= 1320 17
imp 1321 83
all 1322
imp 1323 83
= 1320 5
imp 1325 83
all 1326
imp 1327 83
imp 102 1328
imp 1324 1329
all 1330
spec 119 1081 520
spec 1331 465 1332
spec 1318 467 1333
= 287 286
imp 1335 83
all 1336
imp 1337 83
= 418 5
imp 1339 83
all 1340
imp 1341 83
= 1074 466
imp 1343 83
all 1344
imp 1345 83
imp 1342 1346
imp 1338 1347
= 1312 466
imp 1349 83
all 1350
imp 1351 83
imp 102 1352
imp 1338 1353
all 1354
= 287 106
imp 1356 83
all 1357
imp 1358 83
= 1312 142
imp 1360 83
all 1361
imp 1362 83
imp 102 1363
imp 1359 1364
all 1365
all 1366
spec 151 286 520
spec 1367 286 1368
spec 1355 6 1369
spec 1348 1 1370
spec 86 286 520
mp 1338 1371 1372
spec 221 1 520
spec 220 5 1374
mp 1008 1375 520
mp 171 1373 1376
mp 1307 1334 1377
= 466 1
imp 1379 1316
spec 104 465 520
spec 1380 467 1381
mp 468 1382 520
mp 1303 1378 1383
mp 1064 1298 1384
mp 1014 1058 1385
spec 86 467 520
mp 1020 1386 1387
mp 1014 1015 1388
mp 83 520 1389
intro 1390
s 991
+ 1392 1
= 1393 991
imp 1394 83
all 1395
imp 1396 83
spec 166 466 520
= 1312 991
imp 1399 83
all 1400
imp 1401 83
s 1021
+ 1403 1
= 1404 1021
imp 1405 83
all 1406
imp 1407 83
+ 1021 1
= 1409 5
imp 1410 83
all 1411
imp 1412 83
= 1404 5
imp 1414 83
all 1415
imp 1416 83
imp 1413 1417
imp 1408 1418
s 1040
+ 1420 1
= 1421 17
imp 1422 83
all 1423
imp 1424 83
= 1421 5
imp 1426 83
all 1427
imp 1428 83
imp 102 1429
imp 1425 1430
all 1431
s 466
spec 119 1433 520
spec 1432 466 1434
spec 1419 466 1435
= 1299 991
imp 1437 83
all 1438
imp 1439 83
= 1393 466
imp 1441 83
all 1442
imp 1443 83
= 1404 991
imp 1445 83
all 1446
imp 1447 83
imp 1316 1417
imp 1448 1449
spec 1432 465 1434
spec 1450 466 1451
= 1433 465
= 1392 1
imp 1454 1417
spec 104 1433 520
spec 1455 465 1456
= 1 466
refl 465
law 1459
subst 1458 465 467 520 1460
= 1 992
subst 1462 467 1090 1290 1288
s 1089
= 1 1210
+ 1089 0
s 1466
+ 1204 0
s 1468
= 1469 178
add0 1089
law 1471
refl 1467
law 1473
subst 1470 1466 1089 1472 1474
addS 1089 0
law 1476
subst 1213 1467 1464 1475 1477
refl 1208
law 1479
subst 1465 1208 1464 1478 1480
= 1392 178
refl 1433
law 1483
subst 1482 466 1089 1286 1484
subst 1454 1464 1208 1481 1485
subst 1454 1208 1090 1230 1486
subst 1454 1090 467 1463 1487
subst 1454 467 465 1461 1488
mp 1453 1457 1489
mp 1444 1452 1490
spec 1355 1 1369
spec 1354 5 1492
mp 1338 1493 1372
mp 189 1494 520
mp 1440 1491 1495
mp 1397 1436 1496
spec 86 466 520
mp 1402 1497 1498
mp 1397 1398 1499
mp 83 520 1500
intro 1501
mp 1008 1391 1502
intro 1503
dne 1504
intro 1505
gen 1506
gen 1507
mp 471 1007 1508
intro 1509
= 236 121
imp 1511 83
all 1512
imp 1513 83
= 321 230
imp 1515 83
all 1516
imp 1517 83
imp 1518 83
imp 1514 1519
imp 1520 83
imp 1521 102
all 1522
imp 1523 449
imp 291 1524
all 1525
imp 1526 83
imp 314 1527
imp 1528 83
imp 459 1529
imp 1529 459
imp 1531 83
imp 1530 1532
spec 443 5 520
mp 1531 520 520
intro 1535
intro 1536
mp 1533 1534 1537
intro 1538
dne 1539
mp 314 520 520
= 8 106
imp 1542 83
all 1543
imp 1544 83
= 59 121
imp 1546 83
all 1547
imp 1548 83
imp 1549 83
imp 1545 1550
imp 291 1551
spec 1552 1 520
mp 291 1553 520
imp 1342 83
imp 1555 1545
spec 225 5 520
spec 1556 1 1557
imp 1521 83
all 1559
spec 278 17 520
= 321 121
imp 1562 83
all 1563
imp 1564 83
spec 166 106 520
* 256 256
+ 1567 1
= 1568 121
imp 1569 83
all 1570
imp 1571 83
= 321 1567
imp 1573 83
all 1574
imp 1575 83
v n5
s 1577
+ 1578 1
* 320 320
= 1579 1580
imp 1581 83
all 1582
imp 1583 83
+ 1580 1
= 1585 5
imp 1586 83
all 1587
imp 1588 83
= 1579 5
imp 1590 83
all 1591
imp 1592 83
imp 1589 1593
imp 1584 1594
v n6
s 1596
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
* 153 153
spec 119 256 520
spec 1609 1610 1611
spec 1595 106 1612
mp 1576 1613 520
= 1568 227
imp 1615 83
all 1616
imp 1617 83
= 1585 408
imp 1619 83
all 1620
imp 1621 83
= 409 5
imp 1623 83
all 1624
imp 1625 83
imp 1626 1589
imp 1622 1627
* 1578 1578
+ 1629 1
= 1630 17
imp 1631 83
all 1632
imp 1633 83
= 1630 5
imp 1635 83
all 1636
imp 1637 83
imp 102 1638
imp 1634 1639
all 1640
* 1 1
spec 119 1610 520
spec 1641 1642 1643
spec 1628 106 1644
= 321 17
imp 1646 83
all 1647
imp 1648 83
= 321 5
imp 1650 83
all 1651
imp 1652 83
= 1585 69
imp 1654 83
all 1655
imp 1656 83
imp 1653 1657
imp 1649 1658
= 1579 106
imp 1660 83
all 1661
imp 1662 83
* 1578 17
+ 1664 1
= 1665 142
imp 1666 83
all 1667
imp 1668 83
imp 102 1669
imp 1663 1670
all 1671
= 1598 106
imp 1673 83
all 1674
imp 1675 83
* 1597 17
+ 1677 1
= 1678 142
imp 1679 83
all 1680
imp 1681 83
imp 102 1682
imp 1676 1683
all 1684
all 1685
spec 151 153 520
spec 1686 1 1687
spec 1672 153 1688
spec 1659 1 1689
= 418 17
imp 1691 83
all 1692
imp 1693 83
imp 115 1653
imp 325 1695
= 1579 17
imp 1697 83
all 1698
imp 1699 83
imp 102 1593
imp 1700 1701
all 1702
spec 119 153 520
spec 1703 5 1704
spec 1696 1 1705
mp 1694 1706 520
= 236 1577
imp 1708 83
all 1709
imp 1710 83
= 1579 230
imp 1712 83
all 1713
imp 1714 83
imp 1715 83
imp 1711 1716
imp 1717 83
imp 1718 115
spec 1719 1 520
mp 1521 1720 520
mp 102 1707 1721
mp 1342 1690 1722
mp 1342 1723 1722
mp 1618 1645 1724
mp 1514 520 520
intro 1726
intro 1727
mp 1520 520 1728
intro 1729
dne 1730
mp 1514 1725 1731
mp 1572 1614 1732
mp 1565 1566 1733
mp 83 520 1734
intro 1735
gen 1736
mp 1560 1561 1737
intro 1738
dne 1739
intro 1740
mp 223 1558 1741
mp 189 1554 1742
mp 448 1743 520
intro 1744
intro 1745
intro 1746
gen 1747
mp 1526 1541 1748
intro 1749
mp 1529 1540 1750
intro 1751
intro 1752
intro 1753
gen 1754
gen 1755
mp 464 1510 1756
intro 1757
mp 291 520 520
intro 1759
intro 1760
mp 303 520 1761
intro 1762
dne 1763
mp 291 520 1764
imp 425 83
all 1766
spec 278 5 520
= 1 106
imp 297 1769
imp 1549 1770
all 1771
imp 1772 83
imp 1359 1773
imp 1774 83
= 154 106
imp 1776 83
all 1777
imp 1778 83
= 70 106
imp 1780 83
all 1781
imp 1782 83
* 106 1
= 1784 5
imp 1785 83
all 1786
imp 1787 83
imp 1342 305
imp 1359 1789
imp 1788 1790
spec 318 5 520
spec 1791 17 1792
mp 1783 1793 520
mp 314 1794 520
= 7 106
imp 1796 83
all 1797
imp 1798 83
= 418 153
imp 1800 83
all 1801
imp 1802 83
imp 171 1342
imp 1803 1804
imp 102 1653
imp 1649 1806
all 1807
spec 119 6 520
spec 1808 178 1809
spec 1805 17 1810
= 418 6
imp 1812 83
all 1813
imp 1814 83
imp 115 1815
spec 160 5 520
spec 1816 1 1817
imp 1521 115
spec 1819 1 520
mp 425 1820 520
mp 102 1818 1821
mp 158 1811 1822
= 7 121
imp 1824 83
all 1825
imp 1826 83
imp 1521 1827
spec 354 17 520
mp 1359 520 520
intro 1830
intro 1831
mp 1774 520 1832
intro 1833
dne 1834
mp 1359 1829 1835
spec 1828 1 1836
mp 425 1837 520
mp 1799 1823 1838
mp 1779 1795 1839
mp 1775 1840 520
mp 83 520 1841
intro 1842
gen 1843
mp 1767 1768 1844
intro 1845
dne 1846
intro 1847
intro 1848
intro 1849
gen 1850
mp 435 1765 1851
intro 1852
intro 1853
mp 439 520 1854
spec 406 1 520
mp 291 1856 520
mp 305 1857 520
imp 1718 102
all 1859
imp 1860 1550
imp 291 1861
spec 1862 1 520
= 51 1
imp 1864 83
imp 1865 291
imp 384 1866
spec 195 51 520
spec 1867 1 1868
= 0 1
imp 1870 83
imp 1871 384
imp 91 1872
spec 195 0 520
spec 1873 1 1874
spec 91 1 520
mp 91 1875 1876
= 17 0
imp 1878 83
spec 379 1 520
spec 378 17 1880
= 64 17
spec 446 5 520
* 5 17
= 1884 1
= 1 69
= 70 1281
spec 66 5 520
spec 1887 1 1888
refl 59
law 1890
subst 1886 59 64 1889 1891
subst 1885 59 17 520 1892
mp 1882 1883 1893
intro 1894
mp 448 1881 1895
= 0 17
= 207 106
imp 1898 83
all 1899
imp 1900 83
imp 384 1871
spec 174 0 520
spec 1902 17 1903
= 207 286
imp 1905 83
all 1906
imp 1907 83
imp 291 384
imp 1908 1909
imp 102 384
imp 329 1911
all 1912
spec 119 51 520
spec 1913 286 1914
spec 1910 17 1915
spec 96 51 520
mp 1908 1916 1917
mp 1359 1918 520
mp 1901 1904 1919
refl 17
law 1921
subst 1769 17 0 520 1922
mp 1897 1920 1923
intro 1924
mp 1879 1896 1925
refl 0
law 1927
subst 176 0 1 520 1928
mp 176 1926 1929
intro 1930
mp 1871 1877 1931
mp 384 1869 1932
= 5 17
= 17 1
imp 1935 83
imp 1342 1936
spec 174 5 520
spec 1937 17 1938
mp 1779 1939 520
= 70 17
refl 1
law 1942
subst 298 1 51 520 1943
spec 53 5 520
subst 1941 51 1 1944 1945
subst 1886 59 5 1946 1891
subst 1935 59 17 520 1947
mp 1934 1940 1948
intro 1949
refl 51
law 1951
subst 296 51 1 520 1952
mp 296 1950 1953
intro 1954
mp 1865 1933 1955
mp 291 1863 1956
= 409 121
imp 1958 83
all 1959
imp 1960 83
* 106 106
+ 1962 1
= 1963 1577
imp 1964 83
all 1965
imp 1966 83
imp 1967 1719
= 409 1596
imp 1969 83
all 1970
imp 1971 83
= 236 1596
imp 1973 83
all 1974
imp 1975 83
= 1598 230
imp 1977 83
all 1978
imp 1979 83
imp 1980 83
imp 1976 1981
imp 1982 83
imp 1983 102
imp 1972 1984
all 1985
spec 429 106 520
spec 1986 5 1987
spec 1968 1 1988
* 106 17
+ 1990 1
= 1991 121
imp 1992 83
all 1993
imp 1994 83
= 409 1990
imp 1996 83
all 1997
imp 1998 83
* 121 106
= 1963 2000
imp 2001 83
all 2002
imp 2003 83
+ 2000 1
= 2005 5
imp 2006 83
all 2007
imp 2008 83
= 1963 5
imp 2010 83
all 2011
imp 2012 83
imp 2009 2013
imp 2004 2014
* 121 121
+ 2016 1
= 2017 17
imp 2018 83
all 2019
imp 2020 83
= 2017 5
imp 2022 83
all 2023
imp 2024 83
imp 102 2025
imp 2021 2026
all 2027
spec 119 227 520
spec 2028 69 2029
spec 2015 106 2030
= 25 17
imp 2032 83
all 2033
imp 2034 83
= 25 106
imp 2036 83
all 2037
imp 2038 83
= 107 121
imp 2040 83
all 2041
imp 2042 83
* 121 5
= 1963 2044
imp 2045 83
all 2046
imp 2047 83
imp 115 2048
imp 2043 2049
= 122 1577
imp 2051 83
all 2052
imp 2053 83
* 1577 5
= 141 2055
imp 2056 83
all 2057
imp 2058 83
imp 102 2059
imp 2054 2060
all 2061
+ 1577 1
= 2063 106
imp 2064 83
all 2065
imp 2066 83
* 1577 17
+ 2068 1
= 2069 142
imp 2070 83
all 2071
imp 2072 83
imp 102 2073
imp 2067 2074
all 2075
all 2076
spec 151 5 520
spec 2077 17 2078
spec 2062 5 2079
spec 2050 5 2080
imp 111 83
= 122 5
imp 2083 83
all 2084
imp 2085 83
imp 2086 83
= 8 121
imp 2088 83
all 2089
imp 2090 83
imp 2087 2091
spec 191 17 520
spec 2092 5 2093
mp 2082 2094 520
mp 2039 2081 2095
spec 86 5 520
mp 2035 2096 2097
mp 1999 2031 2098
= 69 106
= 1990 1
imp 2101 2009
spec 104 69 520
spec 2102 106 2103
mp 2100 2104 520
mp 1995 2099 2105
mp 1961 1989 2106
mp 1521 2107 520
intro 2108
gen 2109
mp 1523 1957 2110
mp 448 2111 1895
mp 83 520 2112
intro 2113
all 1819
spec 1862 5 520
mp 314 2116 520
= 1963 121
imp 2118 83
all 2119
imp 2120 83
= 2017 1577
imp 2122 83
all 2123
imp 2124 83
imp 1718 2086
imp 2125 2126
spec 1986 17 1987
spec 2127 1 2128
= 1963 1990
imp 2130 83
all 2131
imp 2132 83
= 2017 2000
imp 2134 83
all 2135
imp 2136 83
imp 2009 2025
imp 2137 2138
* 1577 1577
+ 2140 1
= 2141 17
imp 2142 83
all 2143
imp 2144 83
= 2141 5
imp 2146 83
all 2147
imp 2148 83
imp 102 2149
imp 2145 2150
all 2151
spec 119 408 520
spec 2152 69 2153
spec 2139 106 2154
= 107 106
imp 2156 83
all 2157
imp 2158 83
= 122 121
imp 2160 83
all 2161
imp 2162 83
= 2017 2044
imp 2164 83
all 2165
imp 2166 83
imp 2086 2167
imp 2163 2168
= 2063 1577
imp 2170 83
all 2171
imp 2172 83
= 2069 2055
imp 2174 83
all 2175
imp 2176 83
imp 102 2177
imp 2173 2178
all 2179
+ 1596 1
= 2181 106
imp 2182 83
all 2183
imp 2184 83
* 1596 17
+ 2186 1
= 2187 142
imp 2188 83
all 2189
imp 2190 83
imp 102 2191
imp 2185 2192
all 2193
all 2194
spec 151 17 520
spec 2195 17 2196
spec 2180 17 2197
spec 2169 5 2198
spec 86 17 520
mp 2159 2199 2200
mp 111 2201 520
mp 2133 2155 2202
mp 1995 2203 2105
mp 2121 2129 2204
mp 1521 2205 520
intro 2206
gen 2207
mp 2115 2117 2208
mp 1783 2209 520
mp 83 520 2210
intro 2211
mp 185 2114 2212
intro 2213
dne 2214
mp 83 520 2215
intro 2216
gen 2217
mp 294 520 2218
intro 2219
dne 2220
intro 2221
mp 219 520 520
intro 2223
intro 2224
mp 397 520 2225
intro 2226
dne 2227
mp 219 2222 2228
intro 2229
mp 397 520 1761
intro 2231
dne 2232
mp 291 2230 2233
intro 2234
mp 398 520 520
intro 2236
intro 2237
mp 400 520 2238
intro 2239
dne 2240
mp 398 2235 2241
intro 2242
mp 295 520 520
intro 2244
intro 2245
mp 400 520 2246
intro 2247
dne 2248
mp 295 2243 2249
intro 2250
mp 401 2251 520
mp 83 520 2252
intro 2253
gen 2254
mp 403 1858 2255
intro 2256
dne 2257
intro 2258
dne 2259
intro 2260
mp 435 520 520
intro 2262
intro 2263
mp 437 520 2264
intro 2265
dne 2266
mp 435 2261 2267
intro 2268
mp 437 520 1761
intro 2270
dne 2271
mp 291 2269 2272
intro 2273
mp 438 2274 520
intro 2275
mp 440 1855 2276
intro 2277
gen 2278
mp 444 1758 2279
intro 2280
spec 225 1 520
spec 224 5 2282
= 418 106
imp 2284 83
all 2285
imp 2286 83
spec 166 17 520
+ 230 1
= 2289 106
imp 2290 83
all 2291
imp 2292 83
= 321 1610
imp 2294 83
all 2295
imp 2296 83
+ 1610 1
= 2298 5
imp 2299 83
all 2300
imp 2301 83
imp 2302 1653
imp 2297 2303
* 178 178
spec 1703 2305 1704
spec 2304 17 2306
mp 422 520 520
intro 2308
intro 2309
mp 424 520 2310
intro 2311
dne 2312
mp 422 2307 2313
= 2289 408
imp 2315 83
all 2316
imp 2317 83
= 2298 1962
imp 2319 83
all 2320
imp 2321 83
imp 2013 2302
imp 2322 2323
= 1568 17
imp 2325 83
all 2326
imp 2327 83
= 1568 5
imp 2329 83
all 2330
imp 2331 83
imp 102 2332
imp 2328 2333
all 2334
spec 119 2305 520
spec 2335 227 2336
spec 2324 17 2337
= 2298 142
imp 2339 83
all 2340
imp 2341 83
imp 171 2342
imp 1779 2343
= 418 121
imp 2345 83
all 2346
imp 2347 83
* 256 17
+ 2349 1
= 2350 2044
imp 2351 83
all 2352
imp 2353 83
imp 102 2354
imp 2348 2355
all 2356
* 320 17
+ 2358 1
= 2359 142
imp 2360 83
all 2361
imp 2362 83
imp 102 2363
imp 325 2364
all 2365
all 2366
spec 151 178 520
spec 2367 5 2368
spec 2357 178 2369
spec 2344 5 2370
mp 219 2371 520
mp 219 2372 520
mp 2318 2338 2373
mp 413 2374 520
mp 2293 2314 2375
mp 2287 2288 2376
intro 2377
mp 396 2283 2378
intro 2379
intro 2380
gen 2381
gen 2382
gen 2383
mp 430 2281 2384
intro 2385
spec 367 1 520
mp 291 2387 520
mp 305 2388 520
imp 1799 83
imp 291 2390
imp 2391 83
imp 2392 83
imp 448 2393
imp 2394 83
imp 2395 83
all 2396
imp 2397 83
spec 2396 1 520
spec 378 5 1880
mp 295 2400 520
= 0 5
spec 1902 5 1903
spec 1910 5 1915
mp 1908 2404 1917
mp 314 2405 520
mp 329 2403 2406
refl 5
law 2408
subst 453 5 0 520 2409
mp 2402 2407 2410
intro 2411
mp 376 2401 2412
mp 176 2413 1929
intro 2414
mp 1871 1877 2415
mp 384 1869 2416
mp 296 520 1953
intro 2418
mp 1865 2417 2419
mp 291 520 2420
spec 195 1 520
spec 194 5 2422
spec 394 1 520
spec 393 5 2424
mp 295 2425 520
mp 376 2426 2412
mp 189 2423 2427
mp 356 2428 520
mp 219 2421 2429
intro 2430
mp 398 2244 2431
intro 2432
mp 401 2399 2433
intro 2434
intro 2435
mp 356 520 520
intro 2437
intro 2438
mp 358 520 2439
intro 2440
dne 2441
mp 356 2436 2442
intro 2443
mp 297 520 520
intro 2445
intro 2446
mp 358 520 2447
intro 2448
dne 2449
mp 297 2444 2450
intro 2451
mp 359 520 520
intro 2453
intro 2454
mp 361 520 2455
intro 2456
dne 2457
mp 359 2452 2458
intro 2459
mp 361 520 2246
intro 2461
dne 2462
mp 295 2460 2463
intro 2464
mp 362 2465 520
mp 2398 520 2466
intro 2467
gen 2468
mp 364 2389 2469
intro 2470
dne 2471
intro 2472
intro 2473
gen 2474
mp 407 2386 2475
intro 2476
+ 142 1
= 2478 17
imp 2479 83
all 2480
imp 2481 83
= 107 142
imp 2483 83
all 2484
imp 2485 83
= 122 140
imp 2487 83
all 2488
imp 2489 83
= 141 5
imp 2491 83
all 2492
imp 2493 83
imp 2494 2086
imp 2490 2495
= 2063 17
imp 2497 83
all 2498
imp 2499 83
= 2063 5
imp 2501 83
all 2502
imp 2503 83
imp 102 2504
imp 2500 2505
all 2506
spec 119 17 520
spec 2507 70 2508
spec 2496 5 2509
= 122 2044
imp 2511 83
all 2512
imp 2513 83
imp 384 2514
spec 390 17 520
spec 2515 1 2516
mp 176 520 1929
intro 2518
mp 1871 1877 2519
mp 384 2517 2520
mp 2486 2510 2521
= 142 1
imp 2523 2494
spec 104 70 520
spec 2524 5 2525
mp 280 2526 520
mp 2482 2522 2527
intro 2528
* 17 0
mul0 17
law 2531
= 142 1784
refl 70
law 2534
subst 2533 1 0 520 2535
subst 2523 2530 0 2532 2536
= 1 142
subst 2538 70 5 520 2535
subst 1935 70 0 2537 2539
mp 375 520 2540
intro 2541
mp 177 2529 2542
mp 111 520 2543
intro 2544
gen 2545
mp 282 520 2546
intro 2547
dne 2548
intro 2549
intro 2550
gen 2551
gen 2552
mp 395 2477 2553
intro 2554
* 17 51
+ 2556 1
= 2557 69
imp 2558 83
all 2559
imp 2560 83
= 25 2556
imp 2562 83
all 2563
imp 2564 83
* 106 51
= 107 2566
imp 2567 83
all 2568
imp 2569 83
+ 2566 1
= 2571 5
imp 2572 83
all 2573
imp 2574 83
imp 2575 115
imp 2570 2576
= 122 17
imp 2578 83
all 2579
imp 2580 83
imp 102 2086
imp 2581 2582
all 2583
* 5 51
spec 119 5 520
spec 2584 2585 2586
spec 2577 59 2587
= 5 2585
imp 1935 115
spec 104 5 520
spec 2590 2585 2591
= 1 2556
refl 2585
law 2594
subst 2593 2585 5 1945 2595
mp 2589 2592 2596
mp 2565 2588 2597
= 2571 142
imp 2599 83
all 2600
imp 2601 83
imp 384 2602
imp 2159 2603
= 141 2044
imp 2605 83
all 2606
imp 2607 83
imp 102 2608
imp 2163 2609
all 2610
spec 2077 5 2078
spec 2611 51 2612
spec 2604 1 2613
mp 2035 2614 2097
mp 384 2615 520
mp 2561 2598 2616
intro 2617
gen 2618
gen 2619
mp 391 2555 2620
intro 2621
spec 373 1 520
subst 295 5 0 520 520
mp 372 2623 2624
mp 176 520 2625
intro 2626
intro 2627
intro 2628
gen 2629
gen 2630
mp 380 2622 2631
intro 2632
spec 49 1 520
* 0 5
= 1 2635
refl 48
law 2637
subst 2636 48 5 520 2638
subst 1935 48 0 2634 2639
mp 375 520 2640
intro 2641
gen 2642
mp 371 520 2643
intro 2644
dne 2645
intro 2646
gen 2647
mp 374 2633 2648
intro 2649
imp 453 83
imp 2651 83
imp 297 2652
imp 2653 83
imp 2654 83
imp 448 2655
imp 2656 83
imp 2657 83
all 2658
imp 2659 83
spec 2658 1 520
mp 356 2445 520
intro 2662
mp 359 2244 2663
intro 2664
mp 362 2661 2665
intro 2666
mp 2660 520 2667
intro 2668
dne 2669
intro 2670
intro 2671
gen 2672
mp 301 1759 2673
intro 2674
mp 304 520 2675
intro 2676
dne 2677
intro 2678
intro 2679
gen 2680
mp 368 2650 2681
intro 2682
imp 425 1799
imp 1359 2684
spec 351 5 520
spec 2685 1 2686
mp 314 2687 520
mp 255 2688 520
intro 2689
gen 2690
intro 2691
gen 2692
mp 355 2683 2693
intro 2694
imp 115 83
imp 2696 1799
spec 221 5 520
spec 2697 1 2698
= 154 17
imp 2700 83
all 2701
imp 2702 83
spec 166 5 520
= 409 17
imp 2705 83
all 2706
imp 2707 83
= 154 408
imp 2709 83
all 2710
imp 2711 83
= 418 1962
imp 2713 83
all 2714
imp 2715 83
imp 2013 1342
imp 2716 2717
spec 1808 227 1809
spec 2718 5 2719
spec 347 5 520
mp 314 2721 520
mp 2712 2720 2722
= 409 227
imp 2724 83
all 2725
imp 2726 83
= 1963 408
imp 2728 83
all 2729
imp 2730 83
imp 1626 2013
imp 2731 2732
spec 2028 1642 2029
spec 2733 5 2734
= 1963 69
imp 2736 83
all 2737
imp 2738 83
imp 115 2739
imp 111 2740
spec 2077 1 2078
spec 149 5 2742
spec 2741 1 2743
mp 102 2744 520
mp 102 2745 520
mp 2727 2735 2746
mp 248 520 520
intro 2748
intro 2749
mp 254 520 2750
intro 2751
dne 2752
mp 248 2747 2753
mp 2708 2723 2754
mp 2703 2704 2755
intro 2756
mp 185 2699 2757
intro 2758
intro 2759
gen 2760
gen 2761
mp 352 2695 2762
intro 2763
s 816
+ 2765 1
= 2766 227
imp 2767 83
all 2768
imp 2769 83
= 7 2765
imp 2771 83
all 2772
imp 2773 83
s 1134
= 154 2775
imp 2776 83
all 2777
imp 2778 83
+ 2775 1
= 2780 5
imp 2781 83
all 2782
imp 2783 83
imp 2784 171
imp 2779 2785
imp 102 1342
imp 1694 2787
all 2788
s 55
spec 119 178 520
spec 2789 2790 2791
spec 2786 1642 2792
= 178 2790
= 6 1
imp 2795 171
spec 104 178 520
spec 2796 2790 2797
= 1 2765
= 2765 1
spec 15 1 520
spec 14 51 2801
= 1 1168
= 1168 1
+ 1 0
s 2805
= 1176 178
add0 1
law 2808
refl 2806
law 2810
subst 2807 2805 1 2809 2811
addS 1 0
law 2813
subst 2804 2806 178 2812 2814
refl 911
law 2816
subst 2803 911 178 2815 2817
= 2765 178
spec 56 1 520
refl 2790
law 2821
subst 2819 55 1 2820 2822
subst 2800 178 911 2818 2823
subst 2800 911 207 2802 2824
subst 2799 2790 207 2825 2822
subst 2795 911 207 2802 2818
subst 2795 207 2790 2826 2827
mp 2794 2798 2828
mp 2774 2793 2829
= 2780 408
imp 2831 83
all 2832
imp 2833 83
imp 1626 2784
imp 2834 2835
* 51 106
s 2837
+ 2838 1
= 2839 17
imp 2840 83
all 2841
imp 2842 83
= 2839 5
imp 2844 83
all 2845
imp 2846 83
imp 102 2847
imp 2843 2848
all 2849
spec 119 2790 520
spec 2850 1642 2851
spec 2836 1642 2852
= 2780 69
imp 2854 83
all 2855
imp 2856 83
imp 102 2857
imp 329 2858
imp 314 2859
= 2780 142
imp 2861 83
all 2862
imp 2863 83
imp 102 2864
imp 329 2865
imp 1359 2866
all 2867
all 2868
spec 341 51 520
spec 2869 1 2870
spec 2868 1 2871
spec 2860 1 2872
mp 291 2873 520
spec 1910 1 1915
mp 1908 2875 1917
mp 291 2876 520
mp 384 2874 2877
spec 86 1 520
mp 86 2878 2879
mp 2770 2853 2880
= 1642 1642
= 227 1
imp 2883 1626
spec 104 1642 520
spec 2884 1642 2885
refl 1642
law 2887
mp 2882 2886 2888
mp 240 2881 2889
mp 2770 2830 2890
intro 2891
gen 2892
mp 348 2764 2893
intro 2894
= 331 2358
imp 2896 83
all 2897
imp 2898 83
* 1577 106
s 2900
+ 2901 1
* 1578 106
= 2902 2903
imp 2904 83
all 2905
imp 2906 83
+ 2903 1
= 2908 5
imp 2909 83
all 2910
imp 2911 83
= 2902 5
imp 2913 83
all 2914
imp 2915 83
imp 2912 2916
imp 2907 2917
* 1596 121
s 2919
+ 2920 1
= 2921 17
imp 2922 83
all 2923
imp 2924 83
= 2921 5
imp 2926 83
all 2927
imp 2928 83
imp 102 2929
imp 2925 2930
all 2931
* 256 5
s 142
spec 119 2934 520
spec 2932 2933 2935
spec 2918 70 2936
+ 140 51
+ 2938 1
= 2939 2358
imp 2940 83
all 2941
imp 2942 83
= 331 2938
imp 2944 83
all 2945
imp 2946 83
+ 2900 51
= 2902 2948
imp 2949 83
all 2950
imp 2951 83
+ 2948 1
= 2953 5
imp 2954 83
all 2955
imp 2956 83
imp 2957 2916
imp 2952 2958
+ 142 51
spec 2932 2960 2935
spec 2959 2933 2961
= 2934 2960
= 330 1
imp 2964 2916
spec 104 2934 520
spec 2965 2960 2966
* 5 106
+ 51 2968
= 1 2938
= 2938 1
+ 2968 51
* 17 121
+ 2973 1
+ 1 2973
= 2974 2975
spec 15 2968 520
spec 2976 51 2977
= 2938 911
* 121 1
* 1 121
= 2980 2981
spec 66 106 520
spec 2982 5 2983
refl 2960
law 2985
subst 2979 142 2968 2984 2986
subst 2971 2972 2969 2978 2987
subst 2970 2960 2969 2988 2986
s 2968
+ 2973 51
= 1 2991
= 2991 1
+ 2968 0
s 2994
+ 2973 0
s 2996
= 2997 178
add0 2968
law 2999
refl 2995
law 3001
subst 2998 2994 2968 3000 3002
addS 2968 0
law 3004
subst 2993 2995 2990 3003 3005
refl 2972
law 3007
subst 2992 2972 2990 3006 3008
= 330 178
refl 2934
law 3011
subst 3010 142 2968 2984 3012
subst 2964 2990 2972 3009 3013
subst 2964 2972 2969 2978 3014
subst 2964 2969 2960 2989 3015
mp 2963 2967 3016
mp 2947 2962 3017
+ 140 17
+ 3019 1
= 3020 2358
imp 3021 83
all 3022
imp 3023 83
= 2939 3019
imp 3025 83
all 3026
imp 3027 83
+ 2900 106
= 2953 3029
imp 3030 83
all 3031
imp 3032 83
+ 3029 1
= 3034 5
imp 3035 83
all 3036
imp 3037 83
imp 3038 2957
imp 3033 3039
+ 2919 51
+ 3041 1
= 3042 17
imp 3043 83
all 3044
imp 3045 83
= 3042 5
imp 3047 83
all 3048
imp 3049 83
imp 102 3050
imp 3046 3051
all 3052
+ 142 5
spec 119 2960 520
spec 3053 3054 3055
spec 3040 2933 3056
= 141 140
imp 3058 83
all 3059
imp 3060 83
+ 2900 1
= 3062 2900
imp 3063 83
all 3064
imp 3065 83
+ 2900 5
= 2953 3067
imp 3068 83
all 3069
imp 3070 83
imp 384 3071
imp 3066 3072
+ 2919 1
= 3074 2919
imp 3075 83
all 3076
imp 3077 83
+ 2919 17
+ 3079 1
+ 2919 5
= 3080 3081
imp 3082 83
all 3083
imp 3084 83
imp 102 3085
imp 3078 3086
all 3087
v n7
* 3089 1577
+ 3090 1
= 3091 106
imp 3092 83
all 3093
imp 3094 83
+ 3090 17
+ 3096 1
= 3097 129
imp 3098 83
all 3099
imp 3100 83
imp 102 3101
imp 3095 3102
all 3103
all 3104
spec 138 142 520
spec 3105 142 3106
spec 3088 51 3107
spec 3073 5 3108
spec 86 142 520
mp 3061 3109 3110
mp 329 3111 520
mp 3028 3057 3112
= 3054 2933
= 3019 1
imp 3115 3038
spec 104 3054 520
spec 3116 2933 3117
+ 5 2968
= 1 2358
= 2358 1
+ 51 106
* 3122 5
+ 51 121
* 3124 17
= 3125 1
+ 816 142
+ 1134 140
= 3128 1
+ 5 142
+ 17 140
= 3131 25
refl 3130
law 3133
subst 3132 142 2968 2984 3134
+ 1 140
= 3128 3136
refl 3127
law 3138
subst 3137 816 5 1140 3139
subst 3129 3130 3119 3135 3140
* 3124 1
+ 55 2980
= 3142 3143
spec 850 106 851
spec 3144 5 3145
subst 3126 3127 3119 3141 3146
= 2358 1281
= 320 1
+ 106 51
+ 1 121
= 122 3151
spec 15 106 520
spec 3152 51 3153
+ 121 51
= 1 3155
= 3155 1
+ 106 0
s 3158
+ 121 0
s 3160
= 3161 178
add0 106
law 3163
refl 3159
law 3165
subst 3162 3158 106 3164 3166
addS 106 0
law 3168
subst 3157 3159 256 3167 3169
refl 3150
law 3171
subst 3156 3150 256 3170 3172
subst 3149 3150 3122 3154 3173
refl 2933
law 3175
subst 3148 256 3122 3174 3176
subst 3121 3123 3119 3147 3177
subst 3120 2933 3119 3178 3176
+ 2968 5
spec 2976 5 2977
= 3019 42
refl 3054
law 3183
subst 3182 142 2968 2984 3184
subst 3115 3180 3119 3181 3185
subst 3115 3119 2933 3179 3186
mp 3114 3118 3187
mp 3024 3113 3188
mp 2943 3018 3189
mp 2899 2937 3190
= 1579 121
imp 3192 83
all 3193
imp 3194 83
= 2908 2044
imp 3196 83
all 3197
imp 3198 83
imp 115 3199
imp 3195 3200
= 1598 1577
imp 3202 83
all 3203
imp 3204 83
= 1678 2055
imp 3206 83
all 3207
imp 3208 83
imp 102 3209
imp 3205 3210
all 3211
s 3089
+ 3213 1
= 3214 106
imp 3215 83
all 3216
imp 3217 83
* 3213 17
+ 3219 1
= 3220 142
imp 3221 83
all 3222
imp 3223 83
imp 102 3224
imp 3218 3225
all 3226
all 3227
spec 151 256 520
spec 3228 17 3229
spec 3212 5 3230
spec 3201 1 3231
mp 325 3232 520
mp 102 3233 520
mp 2363 3191 3234
intro 3235
intro 3236
intro 3237
gen 3238
gen 3239
gen 3240
gen 3241
mp 342 2895 3242
intro 3243
= 17 51
imp 3245 83
imp 1936 305
imp 3246 3247
imp 1788 3248
spec 309 5 520
spec 3249 1 3250
mp 283 3251 520
= 51 5
imp 291 1865
spec 174 51 520
spec 3254 5 3255
mp 314 3256 520
subst 453 5 51 520 2409
mp 3253 3257 3258
intro 3259
mp 285 3252 3260
spec 1937 1 1938
mp 171 3262 520
mp 172 3261 3263
intro 3264
intro 3265
intro 3266
gen 3267
gen 3268
mp 319 3244 3269
intro 3270
mp 301 520 520
intro 3272
intro 3273
mp 303 520 3274
intro 3275
dne 3276
spec 300 5 3277
mp 283 3278 520
mp 285 3279 520
mp 98 520 3280
intro 3281
intro 3282
intro 3283
intro 3284
gen 3285
gen 3286
mp 310 3271 3287
intro 3288
= 236 153
imp 3290 83
all 3291
imp 3292 83
s 153
+ 3294 1
= 3295 230
imp 3296 83
all 3297
imp 3298 83
imp 3299 83
imp 3293 3300
imp 3301 83
imp 3302 83
all 3303
imp 3304 83
imp 278 3305
all 3306
= 236 0
imp 3308 83
all 3309
imp 3310 83
= 207 230
imp 3312 83
all 3313
imp 3314 83
imp 3315 83
imp 3311 3316
imp 3317 83
imp 3318 83
all 3319
imp 3320 83
ind 278
spec 3319 0 520
mp 215 3323 520
intro 3324
mp 3321 3322 3325
= 236 320
imp 3327 83
all 3328
imp 3329 83
s 320
+ 3331 1
= 3332 230
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
imp 3330 3337
imp 3338 83
imp 3339 83
all 3340
imp 3341 83
imp 425 3342
spec 274 5 520
spec 3343 1 3344
mp 255 3345 520
mp 272 520 3346
intro 3347
gen 3348
mp 277 520 3349
intro 3350
dne 3351
intro 3352
gen 3353
mp 3307 3326 3354
mp 279 3289 3355
intro 3356
= 2289 153
imp 3358 83
all 3359
imp 3360 83
s 6
* 3362 3362
= 3295 3363
imp 3364 83
all 3365
imp 3366 83
imp 3367 83
imp 3361 3368
imp 3369 83
spec 270 178 520
* 3294 3294
= 7 3372
imp 3373 83
all 3374
imp 3375 83
imp 3376 83
imp 2302 3377
imp 3378 83
= 8 1610
imp 3380 83
all 3381
imp 3382 83
= 230 1
imp 3383 3384
imp 2302 3385
spec 199 2305 520
spec 3386 6 3387
= 262 5
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
= 8 256
imp 3394 83
all 3395
imp 3396 83
imp 3393 3397
spec 225 6 520
spec 3398 2305 3399
mp 3300 3400 520
mp 3361 3388 3401
mp 252 520 520
intro 3403
intro 3404
mp 254 520 3405
intro 3406
dne 3407
mp 252 3402 3408
spec 243 178 520
subst 3379 2305 6 3409 3410
mp 3370 3371 3411
intro 3412
mp 272 520 3413
intro 3414
spec 270 1 520
= 25 153
imp 3417 83
all 3418
imp 3419 83
imp 115 1626
imp 413 3421
= 1963 17
imp 3423 83
all 3424
imp 3425 83
imp 102 2013
imp 3426 3427
all 3428
spec 119 1642 520
spec 3429 5 3430
spec 3422 6 3431
mp 248 3432 2753
spec 96 5 520
mp 3420 3433 3434
mp 3293 520 3435
mp 3299 3436 520
intro 3437
mp 3302 3416 3438
intro 3439
mp 272 520 3440
intro 3441
mp 3300 3415 3442
intro 3443
dne 3444
intro 3445
gen 3446
gen 3447
mp 275 3357 3448
intro 3449
spec 86 1642 520
mp 240 520 3451
spec 234 1 520
mp 234 3452 3453
intro 3454
gen 3455
mp 244 3450 3456
intro 3457
s 1642
+ 1 1
+ 3459 3460
= 3461 2305
spec 232 3460 520
+ 228 1089
= 3464 1
+ 1 1642
+ 1 3466
+ 51 3467
= 1 230
* 207 207
* 554 554
= 3471 1
+ 207 3466
spec 558 1 559
spec 557 3466 3474
* 1 207
+ 812 3476
* 5 554
+ 1124 3478
= 3479 1
+ 207 3476
+ 554 3478
= 3482 555
= 3478 1
+ 52 1642
+ 2585 227
+ 1 227
= 3486 3487
spec 53 1 520
refl 3485
law 3490
subst 3488 52 1 3489 3491
* 5 207
+ 2585 59
= 3493 3494
spec 74 1 520
spec 73 51 3496
spec 3495 1 3497
subst 3484 3485 3466 3492 3498
refl 3481
law 3500
subst 3483 3476 3466 3499 3501
+ 1 3478
= 3479 3503
= 1124 1
= 1133 1
+ 51 55
= 1137 207
refl 3507
law 3509
subst 3508 55 1 2820 3510
+ 1 816
= 1133 3512
refl 813
law 3514
subst 3513 208 51 802 3515
subst 3506 3507 207 3511 3516
spec 814 1 821
subst 3505 813 207 3517 3518
refl 3477
law 3520
subst 3504 812 207 3519 3521
subst 3480 3481 3473 3502 3522
spec 850 1 851
spec 849 207 3524
subst 3472 3477 3473 3523 3525
subst 3472 3473 3468 3475 3526
* 207 178
* 554 6
= 3529 847
refl 3528
law 3531
subst 3530 178 207 2827 3532
* 1 6
= 230 3534
refl 2305
law 3536
subst 3535 178 207 2827 3537
subst 3384 3528 3470 3533 3538
subst 3384 3470 3468 3527 3539
subst 3469 2305 3468 3540 3537
+ 51 1642
+ 3542 3460
+ 51 227
+ 3544 1089
= 3545 1
+ 1642 3460
+ 51 3547
+ 227 1089
+ 51 3549
= 3550 207
= 3549 1
+ 1642 1
+ 1 3553
+ 227 5
+ 5 3555
= 3556 8
= 236 3487
spec 15 1642 520
spec 3558 1 3559
refl 3554
law 3561
subst 3557 3553 3466 3560 3562
+ 227 8
+ 5 236
= 3564 3565
+ 408 8
+ 5 409
= 3567 3568
all 3569
spec 34 1642 520
spec 3570 1 3571
spec 3566 1 3572
subst 3552 3554 3467 3563 3573
refl 3548
law 3575
subst 3551 3547 3467 3574 3576
+ 3544 1
+ 51 236
= 3578 3579
spec 558 1642 559
spec 3580 3460 3581
subst 3546 3548 3468 3577 3582
+ 1 1089
= 3464 3584
= 228 1
+ 1642 51
spec 3558 51 3559
+ 227 51
= 1 3589
= 3589 1
+ 1642 0
s 3592
+ 227 0
s 3594
= 3595 178
add0 1642
law 3597
refl 3593
law 3599
subst 3596 3592 1642 3598 3600
addS 1642 0
law 3602
subst 3591 3593 3459 3601 3603
refl 3587
law 3605
subst 3590 3587 3459 3604 3606
subst 3586 3587 3542 3588 3607
refl 3461
law 3609
subst 3585 3459 3542 3608 3610
subst 3465 3543 3468 3583 3611
subst 3465 3468 2305 3541 3612
mp 3462 3463 3613
intro 3614
gen 3615
mp 235 3458 3616
intro 3617
mp 171 520 1376
intro 3619
dne 3620
intro 3621
gen 3622
gen 3623
mp 226 3618 3624
intro 3625
imp 2696 1545
spec 191 5 520
spec 3627 1 3628
mp 185 3629 520
mp 189 2423 3630
spec 2590 1 2591
subst 298 1 5 520 1943
mp 98 3632 3633
mp 102 520 3634
intro 3635
mp 356 3631 3636
intro 3637
gen 3638
gen 3639
mp 222 3626 3640
intro 3641
+ 201 0
= 3643 0
spec 204 0 520
= 3643 1
+ 0 0
add0 0
law 3648
= 3643 2805
mul0 0
law 3651
refl 3643
law 3653
subst 3650 201 0 3652 3654
subst 3646 3647 0 3649 3655
mp 3644 3645 3656
intro 3657
mp 206 520 3658
= 690 208
spec 210 0 520
= 690 1
= 1 208
refl 208
law 3664
subst 3663 208 51 802 3665
subst 3662 51 208 3666 694
mp 3660 3661 3667
intro 3668
mp 212 3659 3669
intro 3670
mp 215 3642 3671
intro 3672
spec 1808 1 1809
spec 2788 5 3674
imp 1936 1342
imp 115 3676
spec 195 5 520
spec 3677 1 3678
mp 102 3679 520
mp 172 3680 520
mp 171 3675 3681
mp 189 3682 520
mp 2703 2704 3683
intro 3684
dne 3685
intro 3686
intro 3687
gen 3688
gen 3689
mp 200 3673 3690
intro 3691
spec 183 1 520
mp 177 3693 520
spec 323 1 520
+ 320 5
= 3696 1
= 1 127
refl 129
law 3699
subst 3698 129 17 520 3700
subst 1769 17 129 3701 1922
= 3696 122
subst 453 5 178 520 2409
+ 1 106
+ 51 3705
+ 106 178
+ 121 6
= 1 3708
= 3708 1
+ 106 207
+ 121 554
= 3712 1
+ 51 107
+ 121 5
+ 51 3715
= 3716 207
spec 3152 1 3153
refl 3714
law 3719
subst 3717 107 3705 3718 3720
+ 121 207
+ 51 122
= 3722 3723
+ 1577 8
+ 5 2063
= 3725 3726
all 3727
spec 34 106 520
spec 3728 51 3729
spec 3724 1 3730
subst 3713 3714 3706 3721 3731
= 3708 122
refl 3707
law 3734
subst 3733 178 207 2827 3735
subst 3710 3711 3706 3732 3736
subst 3709 3707 3706 3737 3735
+ 3122 1
+ 3124 5
= 3740 1
+ 3124 1
= 3742 3723
spec 558 106 559
spec 3743 1 3744
subst 3741 3714 3706 3721 3745
= 3696 13
refl 418
law 3748
subst 3747 256 3122 3174 3749
subst 3697 3739 3706 3746 3750
subst 3697 3706 3707 3738 3751
subst 3703 178 5 3704 3752
subst 3697 129 17 3702 3753
mp 1691 3695 3754
intro 3755
mp 325 520 3756
intro 3757
gen 3758
mp 181 3694 3759
intro 3760
dne 3761
mp 1694 520 3762
intro 3763
= 106 1
= 106 107
subst 298 1 0 520 1943
= 1 3158
add0 17
law 3769
refl 1177
law 3771
subst 3768 1177 17 3770 3772
subst 3766 0 1 3767 3773
subst 3765 25 5 520 3774
mp 37 520 3775
intro 3776
dne 3777
mp 1694 520 3778
intro 3779
mp 177 3764 3780
intro 3781
dne 3782
mp 1694 520 3783
intro 3784
gen 3785
mp 101 520 3786
intro 3787
dne 3788
intro 3789
intro 3790
gen 3791
gen 3792
mp 196 3692 3793
intro 3794
= 8 153
imp 3796 83
all 3797
imp 3798 83
imp 223 3799
all 3800
imp 191 3801
all 3802
imp 91 83
= 8 0
imp 3805 83
all 3806
imp 3807 83
imp 3804 3808
all 3809
ind 191
mp 91 520 1876
intro 3812
dne 3813
intro 3814
gen 3815
mp 3810 3811 3816
= 25 256
imp 3818 83
all 3819
imp 3820 83
= 8 320
imp 3822 83
all 3823
imp 3824 83
spec 160 1 520
spec 159 17 3826
spec 2092 1 520
= 321 6
imp 3829 83
all 3830
imp 3831 83
imp 2086 3832
spec 160 17 520
spec 3833 1 3834
mp 115 3835 520
subst 1653 178 5 3704 3836
mp 1694 520 3837
intro 3838
mp 2696 3828 3839
mp 1545 3827 3840
subst 3825 178 5 3704 3841
mp 3821 520 3842
intro 3843
gen 3844
mp 181 3694 3845
intro 3846
dne 3847
mp 3799 520 3848
intro 3849
spec 91 6 520
subst 3397 0 1 3767 3851
mp 3799 520 3852
intro 3853
mp 177 3850 3854
intro 3855
dne 3856
intro 3857
gen 3858
intro 3859
gen 3860
mp 3803 3817 3861
mp 192 3795 3862
intro 3863
= 178 0
imp 3865 83
= 6 178
imp 3867 83
all 3868
imp 3869 83
imp 3866 3870
imp 183 3871
all 3872
= 0 0
imp 3874 83
= 0 178
imp 3876 83
all 3877
imp 3878 83
imp 3875 3879
ind 183
mp 3874 520 1928
intro 3882
dne 3883
intro 3884
mp 3880 3881 3885
= 178 178
spec 3868 1 520
refl 178
law 3889
mp 3887 3888 3890
intro 3891
intro 3892
intro 3893
gen 3894
mp 3873 3886 3895
mp 184 3864 3896
intro 3897
mp 171 3675 520
spec 104 1 520
spec 103 5 3900
subst 453 5 1 520 2409
mp 298 3901 3902
mp 189 3899 3903
mp 2703 2704 3904
intro 3905
intro 3906
gen 3907
gen 3908
mp 175 3898 3909
intro 3910
nz 1
law 3912
+ 5 178
= 3914 1175
+ 1 6
= 3916 2805
= 6 0
imp 3917 3918
+ 1 153
= 3920 13
= 153 5
imp 3921 3922
all 3923
spec 46 178 520
spec 3924 0 3925
spec 3919 5 3926
+ 17 6
= 3928 1
+ 153 5
= 3930 1
= 1 1177
refl 1175
law 3933
subst 3932 1175 5 1181 3934
subst 3931 5 1175 3935 520
+ 51 13
= 1 3930
+ 1095 5
= 3939 1
+ 51 18
= 3941 207
spec 1169 1 1170
refl 556
law 3944
subst 3942 8 13 3943 3945
spec 1120 1 1121
subst 3940 556 3937 3946 3947
= 3930 13
refl 7
law 3950
subst 3949 6 554 1191 3951
subst 3931 555 3937 3948 3952
subst 3938 7 3937 3953 3951
+ 5 207
+ 17 554
= 3956 1
spec 1108 1 1114
subst 3957 556 3937 3946 3958
= 3928 25
refl 3914
law 3961
subst 3960 178 207 2827 3962
subst 3929 3955 3937 3959 3963
subst 3929 3937 7 3954 3964
subst 3929 7 1175 3936 3965
mp 3915 3927 3966
mp 3865 3913 3967
mp 83 520 3968
intro 3969
gen 3970
mp 164 520 3971
intro 3972
dne 3973
intro 3974
gen 3975
mp 167 3911 3976
intro 3977
spec 1801 1 520
+ 256 5
= 3980 178
= 1 129
refl 25
law 3983
subst 3982 25 5 520 3984
subst 453 5 25 3985 2409
= 3980 1
+ 51 42
s 25
s 129
= 1 3990
= 3990 1
+ 42 51
+ 5 106
+ 3994 51
= 3995 1
+ 1 1095
= 3955 556
spec 34 1 520
spec 33 51 3999
spec 3998 17 4000
+ 1 1172
+ 5 3150
= 4003 8
= 107 3705
spec 15 17 520
spec 4005 51 4006
refl 4002
law 4008
subst 4004 1172 1095 4007 4009
+ 3994 1
= 4011 1110
spec 23 1 520
spec 22 17 4013
spec 4012 51 4014
subst 3996 4002 3997 4010 4015
subst 3996 3997 3988 4001 4016
s 42
= 1 3995
+ 42 0
s 4020
+ 3994 0
s 4022
= 4023 178
add0 42
law 4025
refl 4021
law 4027
subst 4024 4020 42 4026 4028
addS 42 0
law 4030
subst 3996 4021 4018 4029 4031
refl 3993
law 4033
subst 4019 3993 4018 4032 4034
= 3990 178
spec 4005 1 4006
refl 3989
law 4038
subst 4036 25 42 4037 4039
subst 3992 4018 3993 4035 4040
subst 3992 3993 3988 4017 4041
subst 3991 3989 3988 4042 4039
+ 3122 5
= 4044 1
+ 51 129
= 4046 207
refl 1107
law 4048
subst 4047 25 42 4037 4049
= 3739 3714
spec 558 17 559
spec 4051 1 4052
subst 4045 1107 3988 4050 4053
= 3980 13
= 256 1
= 1 3150
= 3150 1
= 3159 178
refl 1178
law 4060
subst 4059 1177 17 3770 4061
addS 17 0
law 4063
subst 4058 1178 153 4062 4064
refl 1172
law 4066
subst 4057 1172 153 4065 4067
subst 4056 1172 1095 4007 4068
refl 154
law 4070
subst 4055 153 1095 4069 4071
subst 3987 1119 3988 4054 4072
subst 3987 3988 3989 4043 4073
subst 3981 25 5 3986 4074
mp 155 3979 4075
intro 4076
mp 1803 520 4077
intro 4078
gen 4079
mp 101 520 4080
intro 4081
dne 4082
intro 4083
gen 4084
gen 4085
mp 161 3978 4086
intro 4087
= 3062 140
imp 4089 83
all 4090
imp 4091 83
= 3074 2900
imp 4093 83
all 4094
imp 4095 83
+ 2968 2980
+ 2900 4097
= 4098 140
spec 4094 4097 520
+ 2973 64
+ 2919 4101
* 1 106
= 4102 4103
+ 1577 5
= 1 1577
+ 1596 17
= 1 4107
refl 4105
law 4109
subst 4108 4105 121 520 4110
refl 121
law 4112
subst 4106 121 4105 4111 4113
* 4107 5
+ 2973 4115
+ 2919 4116
* 4107 1
= 4117 4118
= 1 3715
refl 107
law 4121
subst 4120 107 17 520 4122
subst 1769 17 107 4123 1922
= 4117 1
* 1 1577
* 106 1577
+ 2968 4127
+ 4126 4128
+ 64 4129
* 4105 107
* 4107 3715
= 1 4132
= 4132 1
+ 5 1577
* 4135 3705
+ 17 1596
+ 5 121
* 4137 4138
= 4139 1
+ 64 2968
+ 4126 4127
+ 4141 4142
+ 1884 2973
* 5 1596
* 121 1596
+ 4145 4146
+ 4144 4147
= 4148 1
+ 2968 4142
+ 64 4150
+ 2973 4147
+ 1884 4152
+ 1884 1
= 4153 4154
+ 4145 1
+ 2973 4156
+ 4145 2974
= 4157 4158
+ 4127 8
+ 4127 1
+ 5 4161
= 4160 4162
all 4163
spec 34 2968 520
spec 4164 4126 4165
spec 4159 4127 4166
refl 4151
law 4168
subst 4155 4150 4129 4167 4169
+ 4144 1
+ 1884 2974
= 4171 4172
* 17 106
+ 4174 5
+ 4175 1
+ 4174 8
= 4176 4177
all 4178
spec 23 64 520
spec 4179 2968 4180
spec 4173 4142 4181
subst 4149 4151 4130 4170 4182
* 5 3705
* 1577 3705
+ 4184 4185
* 17 4138
* 1596 4138
+ 4187 4188
= 4189 1
+ 4141 4185
+ 4144 4188
= 4192 4171
= 4188 1
* 1577 1
+ 4195 2900
* 1596 5
+ 4197 2919
= 4198 1
+ 4126 2900
+ 4145 2919
= 4201 4156
* 1596 1
* 1 1596
= 4203 4204
spec 66 1577 520
spec 4205 106 4206
refl 4200
law 4208
subst 4202 2900 4127 4207 4209
+ 1 2919
= 4198 4211
spec 4205 1 4206
refl 4196
law 4214
subst 4212 4195 4126 4213 4215
subst 4199 4200 4142 4210 4216
* 1596 8
+ 4197 4203
= 4218 4219
* 3089 8
* 3089 5
* 3089 1
+ 4222 4223
= 4221 4224
all 4225
spec 74 1577 520
spec 4226 1 4227
spec 4220 106 4228
subst 4194 4196 4142 4217 4229
refl 4191
law 4231
subst 4193 4185 4142 4230 4232
+ 1 4188
= 4189 4234
= 4187 1
+ 59 2968
+ 69 2973
= 4238 2975
refl 4237
law 4240
subst 4239 59 64 1889 4241
* 106 8
+ 142 1784
= 4243 4244
all 4245
spec 74 5 520
spec 4246 1 4247
spec 72 106 4248
subst 4236 4237 4141 4242 4249
refl 4186
law 4251
subst 4235 4184 4141 4250 4252
subst 4190 4191 4143 4233 4253
* 4137 1
+ 70 4203
= 4255 4256
* 129 1
+ 1784 59
= 4258 4259
all 4260
spec 80 5 520
spec 4261 1577 4262
spec 4257 3705 4263
subst 4140 4186 4143 4254 4264
subst 4140 4143 4130 4183 4265
* 4135 107
* 4137 3715
= 4268 4255
refl 4267
law 4270
subst 4269 107 3705 3718 4271
* 1 3715
= 4132 4273
+ 1 1596
= 2181 4275
spec 15 1577 520
spec 4276 5 4277
refl 4131
law 4279
subst 4274 4105 4135 4278 4280
subst 4134 4267 4136 4272 4281
subst 4134 4136 4130 4266 4282
subst 4133 4131 4130 4283 4280
+ 4126 2968
+ 64 4285
+ 4127 4286
+ 4145 2973
+ 1884 4288
+ 4146 4289
= 4290 1
+ 4127 4285
+ 64 4292
+ 4146 4288
+ 1884 4294
= 4295 4154
= 4294 1
+ 4127 2968
+ 4126 4298
+ 4146 2973
+ 4145 4300
= 4301 4156
+ 4146 1
+ 1 4146
= 4303 4304
spec 15 4127 520
spec 4305 2968 4306
refl 4299
law 4308
subst 4302 4298 4128 4307 4309
+ 4146 4156
+ 4145 4303
= 4311 4312
* 1577 3089
+ 4314 8
+ 4314 1
+ 5 4316
= 4315 4317
all 4318
spec 34 4127 520
spec 4319 4126 4320
spec 4313 2968 4321
subst 4297 4299 4129 4310 4322
refl 4293
law 4324
subst 4296 4292 4129 4323 4325
+ 4146 4154
+ 1884 4303
= 4327 4328
spec 4319 64 4320
spec 4329 4285 4330
subst 4291 4293 4130 4326 4331
* 4105 1
+ 2968 4333
+ 4127 4334
+ 4146 4116
= 4336 4303
= 4116 1
+ 64 4126
+ 2968 4339
+ 1884 4145
+ 2973 4341
= 4342 1
+ 2968 4126
+ 64 4344
+ 2973 4145
+ 1884 4346
= 4347 4154
spec 2976 4126 2977
refl 4345
law 4350
subst 4348 4344 4285 4349 4351
+ 2973 4154
= 4353 4172
spec 4164 64 4165
spec 4354 4126 4355
subst 4343 4345 4286 4352 4356
= 4116 2974
= 4115 1
* 4135 1
* 4137 5
= 4361 1
+ 59 4195
+ 69 4197
= 4364 1
+ 64 4195
+ 1884 4197
= 4367 4154
refl 4366
law 4369
subst 4368 4195 4126 4213 4370
+ 1 4197
= 4364 4372
refl 4363
law 4374
subst 4373 59 64 1889 4375
subst 4365 4366 4339 4371 4376
spec 4257 1 4263
subst 4362 4363 4339 4377 4378
= 4115 64
refl 4333
law 4381
subst 4380 4105 4135 4278 4382
subst 4359 4360 4339 4379 4383
refl 4334
law 4385
subst 4358 4333 4339 4384 4386
subst 4338 4340 4286 4357 4387
refl 4335
law 4389
subst 4337 4334 4286 4388 4390
+ 1 4116
= 4117 4392
+ 2900 4334
refl 4394
law 4395
subst 4393 2900 4127 4207 4396
subst 4125 4335 4287 4391 4397
subst 4125 4287 4130 4332 4398
subst 4125 4130 4131 4284 4399
subst 4119 107 17 4124 4400
subst 4104 4105 121 4114 4401
mp 4099 4100 4402
intro 4403
mp 4096 520 4404
intro 4405
gen 4406
mp 110 520 4407
intro 4408
dne 4409
mp 4092 520 4410
intro 4411
gen 4412
mp 125 520 4413
intro 4414
dne 4415
intro 4416
intro 4417
gen 4418
gen 4419
gen 4420
gen 4421
mp 152 4088 4422
intro 4423
+ 1577 106
+ 4425 1
= 4426 127
imp 4427 83
all 4428
imp 4429 83
+ 1596 121
+ 4431 1
= 4432 4425
imp 4433 83
all 4434
imp 4435 83
+ 4425 8
= 4437 127
spec 4434 8 520
+ 4431 18
= 4440 3705
+ 4107 1
= 4440 4442
= 4440 1
+ 106 1577
+ 5 4445
+ 1 4446
+ 4105 107
+ 4107 3715
= 1 4449
= 4449 1
+ 4135 3705
+ 4137 4138
= 4453 1
+ 1 4445
+ 5 4455
spec 1112 1 1113
spec 32 4445 4457
+ 1577 3705
+ 5 4459
+ 1596 4138
+ 17 4461
= 4462 25
= 4461 1
+ 1 4425
+ 5 4431
= 4466 8
spec 4276 106 4277
refl 4465
law 4469
subst 4467 4425 4445 4468 4470
+ 1596 8
+ 5 2181
= 4472 4473
+ 3089 8
+ 3089 1
+ 5 4476
= 4475 4477
all 4478
spec 34 1577 520
spec 4479 1 4480
spec 4474 106 4481
subst 4464 4465 4455 4471 4482
refl 4460
law 4484
subst 4463 4459 4455 4483 4485
+ 4137 1
+ 17 2181
= 4487 4488
spec 1225 1577 1226
spec 4489 3705 4490
subst 4454 4460 4456 4486 4491
subst 4454 4456 4447 4458 4492
+ 4135 107
+ 4137 3715
= 4495 4487
refl 4494
law 4497
subst 4496 107 3705 3718 4498
+ 1 3715
= 4449 4500
refl 4448
law 4502
subst 4501 4105 4135 4278 4503
subst 4451 4494 4452 4499 4504
subst 4451 4452 4447 4493 4505
subst 4450 4448 4447 4506 4503
+ 4445 13
+ 121 1596
+ 5 17
+ 4509 4510
= 4511 1
+ 1 4135
+ 106 4513
+ 5 4137
+ 121 4515
= 4516 1
+ 106 4135
+ 1 4518
+ 121 4137
+ 5 4520
= 4521 8
+ 121 25
+ 17 122
= 4523 4524
spec 3728 5 3729
spec 4525 1577 4526
refl 4519
law 4528
subst 4522 4518 4446 4527 4529
+ 121 8
+ 5 122
= 4531 4532
spec 3728 1 3729
spec 4533 4135 4534
subst 4517 4519 4447 4530 4535
+ 1577 13
+ 106 4537
+ 1596 4510
+ 121 4539
= 4540 122
= 4539 1
+ 1 4105
+ 5 4107
= 4544 8
refl 4543
law 4546
subst 4545 4105 4135 4278 4547
spec 4474 5 4481
subst 4542 4543 4513 4548 4549
refl 4538
law 4551
subst 4541 4537 4513 4550 4552
+ 4509 1
+ 121 2181
= 4554 4555
+ 4105 1
= 4557 3725
all 4558
spec 23 106 520
spec 4559 1577 4560
spec 4556 13 4561
subst 4512 4538 4514 4553 4562
subst 4512 4514 4447 4536 4563
+ 4445 8
+ 4509 18
= 4566 4554
refl 4565
law 4568
subst 4567 8 13 3943 4569
+ 1 18
= 4440 4571
refl 4437
law 4573
subst 4572 4425 4445 4468 4574
subst 4444 4565 4508 4570 4575
subst 4444 4508 4447 4564 4576
subst 4444 4447 4448 4507 4577
subst 4443 107 17 4124 4578
subst 4441 4105 121 4114 4579
mp 4438 4439 4580
intro 4581
mp 4436 520 4582
intro 4583
gen 4584
mp 110 520 4585
intro 4586
dne 4587
mp 4430 520 4588
intro 4589
gen 4590
mp 125 520 4591
intro 4592
dne 4593
intro 4594
intro 4595
gen 4596
gen 4597
gen 4598
gen 4599
mp 139 4424 4600
intro 4601
= 4531 17
spec 2065 8 520
+ 1577 18
= 4605 1
= 4605 13
= 1 121
+ 1577 17
= 1 4609
refl 3715
law 4611
subst 4610 3715 106 520 4612
refl 106
law 4614
subst 4608 106 3715 4613 4615
+ 1 4138
+ 3715 1
+ 4609 5
= 1 4619
= 4619 1
+ 4138 1
+ 17 1577
+ 4623 5
= 4624 1
+ 5 3151
spec 32 121 4457
+ 17 4105
= 4628 25
+ 1 1577
= 2063 4630
spec 15 121 520
spec 4631 1 4632
refl 4532
law 4634
subst 4629 122 3151 4633 4635
+ 4623 1
+ 17 2063
= 4637 4638
spec 1225 121 1226
spec 4639 1 4640
subst 4625 4532 4626 4636 4641
subst 4625 4626 4617 4627 4642
= 4619 13
spec 4631 5 4632
refl 4618
law 4646
subst 4644 3715 4138 4645 4647
subst 4621 4622 4617 4643 4648
subst 4620 4618 4617 4649 4647
+ 121 13
+ 1577 4510
= 4652 1
+ 5 4609
= 4654 8
refl 4500
law 4656
subst 4655 3715 4138 4645 4657
all 4474
spec 34 121 520
spec 4659 1 4660
spec 3727 5 4661
subst 4653 4500 4617 4658 4662
= 4605 2063
refl 4531
law 4665
subst 4664 8 13 3943 4666
subst 4606 4651 4617 4663 4667
subst 4606 4617 4618 4650 4668
subst 4607 3715 106 4616 4669
subst 4606 107 17 4124 4670
mp 4603 4604 4671
intro 4672
mp 2067 520 4673
intro 4674
gen 4675
mp 110 520 4676
intro 4677
dne 4678
mp 2581 520 4679
intro 4680
gen 4681
mp 110 520 4682
intro 4683
dne 4684
intro 4685
intro 4686
gen 4687
gen 4688
gen 4689
mp 120 4602 4690
intro 4691
= 1175 1
spec 100 0 520
= 1177 1
subst 4695 5 1 520 1181
mp 4693 4694 4696
intro 4697
intro 4698
gen 4699
gen 4700
mp 105 4692 4701
intro 4702
= 911 178
spec 94 51 520
= 1 6
subst 4706 178 207 2827 3890
subst 2804 207 178 4707 2802
mp 4704 4705 4708
intro 4709
gen 4710
mp 97 4703 4711
intro 4712
spec 89 1 520
spec 3 1 520
mp 3 4714 4715
intro 4716
gen 4717
mp 92 4713 4718
intro 4719
= 2805 1
spec 84 0 520
mp 4721 4722 2809
intro 4723
gen 4724
mp 87 4720 4725
intro 4726
+ 106 17
* 4728 5
= 4729 1
* 1 18
* 5 4728
= 4732 1
+ 1281 64
+ 2968 1884
= 4735 1
+ 70 64
+ 142 1884
= 4738 2478
spec 66 1 520
spec 65 5 4740
refl 4737
law 4742
subst 4739 64 59 4741 4743
+ 1 1884
= 4735 4745
spec 65 17 4740
refl 4734
law 4748
subst 4746 1281 70 4747 4749
subst 4736 4737 77 4744 4750
* 5 107
+ 2968 59
= 4752 4753
spec 73 17 3496
spec 4754 5 4755
subst 4733 4734 77 4751 4756
* 4728 1
* 1 4728
= 4758 4759
spec 66 18 520
spec 4760 1 4761
subst 4730 4731 77 4757 4762
gen 4763
gen 4764
gen 4765
mp 81 4727 4766
intro 4767
* 17 3914
* 17 178
+ 69 4770
= 4769 4771
imp 72 4772
all 4773
* 5 2805
* 5 0
+ 59 4776
= 4775 4777
ind 72
* 17 1175
= 4780 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4784 4785
= 1 2530
mul0 5
law 4788
refl 4776
law 4790
subst 4787 4776 0 4789 4791
refl 4783
law 4793
subst 4786 0 4776 4792 4794
= 1 4784
add0 59
law 4797
subst 4796 4783 59 4798 4794
subst 4782 4783 4777 4795 4799
= 4780 70
refl 4775
law 4802
subst 4801 2805 1 2809 4803
subst 4781 59 4777 4800 4804
mp 4778 4779 4805
* 106 3928
= 4807 1
* 17 9
s 18
* 106 4810
= 4811 1
+ 68 17
* 106 18
+ 4814 106
= 4815 1
+ 71 17
+ 1990 142
+ 4818 106
= 4819 1
+ 70 17
+ 69 4821
+ 142 106
+ 1990 4823
= 4824 1991
* 106 6
= 1 4826
mulS 17 1
law 4828
refl 4770
law 4830
subst 4827 4770 4821 4829 4831
refl 4822
law 4833
subst 4825 4821 4770 4832 4834
+ 4818 1
+ 1990 2478
= 4836 4837
+ 2000 5
+ 4839 1
+ 2000 8
= 4840 4841
all 4842
spec 23 69 520
spec 4843 70 4844
spec 4838 17 4845
subst 4820 4822 4771 4835 4846
= 4815 3705
refl 4813
law 4849
subst 4848 68 71 520 4850
subst 4816 4817 4771 4847 4851
mulS 17 8
law 4853
subst 4812 4813 4771 4852 4854
= 4807 1784
addS 5 1
law 4857
refl 4769
law 4859
subst 4856 3914 9 4858 4860
subst 4808 4809 4771 4855 4861
intro 4862
gen 4863
mp 4774 4806 4864
gen 4865
gen 4866
mp 75 4768 4867
intro 4868
* 5 178
* 178 5
= 4870 4871
imp 65 4872
all 4873
* 1 0
= 4875 48
ind 65
= 4776 1
subst 2636 48 0 2634 2638
mul0 1
law 4880
subst 4878 0 48 4879 4881
mp 4876 4877 4882
* 17 6
= 4884 1
+ 59 5
+ 69 17
= 4887 1
+ 64 5
* 6 17
= 1 4890
spec 62 1 520
spec 61 5 4892
refl 4871
law 4894
subst 4891 4871 4889 4893 4895
= 4887 42
refl 4886
law 4898
subst 4897 59 64 520 4899
subst 4888 4889 4871 4896 4900
mulS 5 1
law 4902
subst 4885 4886 4871 4901 4903
intro 4904
gen 4905
mp 4874 4883 4906
gen 4907
mp 67 4869 4908
intro 4909
* 6 178
+ 4870 178
= 4911 4912
imp 61 4913
all 4914
* 178 0
+ 4875 0
= 4916 4917
ind 61
* 6 0
= 4920 1
+ 4776 0
= 1 4922
add0 4875
law 4924
refl 4917
law 4926
subst 4923 4917 4875 4925 4927
= 1 4776
refl 4875
law 4930
subst 4929 4875 0 4881 4931
subst 1870 4875 4917 4928 4932
mul0 178
law 4934
subst 4921 0 4917 4933 4935
mp 4918 4919 4936
* 153 6
= 4938 1
+ 58 6
* 153 5
+ 4941 153
= 4942 1
+ 60 6
+ 69 5
+ 4945 153
= 4946 1
+ 60 5
s 4948
+ 4945 17
s 4950
= 4951 1
+ 4886 1
s 4953
+ 4887 5
s 4955
= 4956 1
+ 4886 178
+ 4887 6
= 4959 3916
= 1 4884
refl 4870
law 4962
subst 4961 4870 4886 4903 4963
refl 4958
law 4965
subst 4960 4886 4870 4964 4966
= 1 4959
addS 4886 1
law 4969
subst 4968 4958 4954 4970 4966
subst 4957 4958 4912 4967 4971
= 4951 178
+ 4945 1
+ 4785 5
= 4974 4975
+ 1990 5
+ 4977 1
+ 1991 5
= 4978 4979
all 4980
spec 29 59 520
spec 4981 1 4982
spec 4976 5 4983
refl 4949
law 4985
subst 4973 4948 4953 4984 4986
subst 4952 4954 4912 4972 4987
addS 60 5
law 4989
subst 4947 4949 4912 4988 4990
= 4942 3920
refl 4940
law 4993
subst 4992 58 60 520 4994
subst 4943 4944 4912 4991 4995
mulS 6 1
law 4997
subst 4939 4940 4912 4996 4998
intro 4999
gen 5000
mp 4915 4937 5001
gen 5002
mp 63 4910 5003
intro 5004
* 51 178
= 5006 178
imp 56 5007
all 5008
* 51 0
= 5010 0
ind 56
mul0 51
law 5013
mp 5011 5012 5014
* 51 6
= 5016 1
+ 55 51
+ 816 51
= 5019 1
+ 55 0
s 5021
+ 816 0
s 5023
= 5024 1
subst 2819 55 1 520 2822
= 5024 178
add0 55
law 5028
refl 5022
law 5030
subst 5027 5021 55 5029 5031
subst 5025 2790 178 5026 5032
addS 55 0
law 5034
subst 5020 5022 178 5033 5035
mulS 51 1
law 5037
subst 5017 5018 178 5036 5038
intro 5039
gen 5040
mp 5009 5015 5041
mp 57 5005 5042
intro 5043
= 2585 1
+ 4875 1
+ 4776 5
= 5047 1
= 5047 13
refl 5046
law 5050
subst 5049 4875 0 4881 5051
subst 5048 2 1 4715 5052
mulS 1 0
law 5054
subst 5045 5046 1 5053 5055
gen 5056
mp 54 5044 5057
intro 5058
* 0 178
= 5060 0
imp 49 5061
all 5062
= 201 0
ind 49
mp 5064 5065 3652
* 0 6
= 5067 1
+ 48 0
+ 2635 0
= 5070 1
add0 48
law 5072
subst 5071 48 0 520 5073
mulS 0 1
law 5075
subst 5068 5069 0 5074 5076
intro 5077
gen 5078
mp 5063 5066 5079
mp 50 5059 5080
intro 5081
= 107 25
= 106 17
imp 5083 5084
= 122 8
= 121 5
imp 5086 5087
all 5088
spec 40 17 520
spec 5089 5 5090
spec 5085 1 5091
= 129 1
= 3994 1
spec 14 5 2801
subst 5094 13 8 5095 520
subst 5093 42 8 5096 4037
mp 36 5092 5097
intro 5098
gen 5099
gen 5100
gen 5101
mp 47 5082 5102
intro 5103
+ 17 178
= 5105 3914
imp 5106 37
imp 38 5107
all 5108
= 1175 2805
imp 5110 98
ind 38
subst 4695 2805 1 2809 520
subst 1935 1175 1 5113 3935
intro 5114
mp 5111 5112 5115
= 3989 9
inj 25 8
law 5118
+ 106 6
= 5120 1
subst 5121 3914 9 4858 520
= 1 5120
addS 17 1
law 5124
refl 5105
law 5126
subst 5123 5105 3989 5125 5127
subst 3992 5105 9 5122 5128
mp 5117 5119 5129
mp 36 520 5130
intro 5131
intro 5132
gen 5133
mp 5109 5116 5134
gen 5135
gen 5136
mp 41 5104 5137
intro 5138
+ 106 18
= 5140 1
+ 4728 5
= 5142 1
+ 4510 1
+ 17 106
+ 5145 1
+ 17 107
= 5146 5147
spec 1225 17 1226
spec 5148 1 5149
= 5142 13
spec 4005 5 4006
refl 19
law 5153
subst 5151 18 4510 5152 5154
subst 5143 5144 31 5150 5155
= 1 5142
+ 4728 1
+ 106 25
= 5158 5159
= 4618 4531
all 5161
spec 23 17 520
spec 5162 5 5163
spec 5160 1 5164
subst 5157 19 20 5165 5154
subst 5141 19 31 5156 5166
gen 5167
gen 5168
gen 5169
mp 35 5139 5170
intro 5171
+ 17 13
+ 129 17
= 1 5174
spec 5162 1 5163
spec 1224 5 5176
refl 26
law 5178
subst 5175 26 5173 5177 5179
= 5140 107
refl 20
law 5182
subst 5181 8 13 3943 5183
subst 5141 5173 26 5180 5184
subst 5143 20 26 5185 5165
gen 5186
gen 5187
gen 5188
mp 30 5172 5189
intro 5190
+ 18 178
+ 17 3914
= 5192 5193
imp 21 5194
all 5195
+ 8 0
+ 5 2805
= 5197 5198
ind 21
+ 18 0
= 5201 1
= 18 25
= 1 1175
refl 2805
law 5205
subst 5204 2805 1 2809 5206
refl 8
law 5208
subst 5203 1 2805 5207 5209
add0 8
law 5211
subst 5202 8 5198 5210 5212
mp 5199 5200 5213
+ 4728 6
= 5215 1
s 19
s 5142
= 5218 1
s 20
s 5140
= 5221 1
+ 17 9
+ 106 4810
= 5224 107
= 1 3928
subst 5226 3914 9 4858 3962
refl 5223
law 5228
subst 5225 9 3914 5227 5229
= 1 5224
addS 17 8
law 5232
subst 5231 5223 5220 5233 5229
subst 5222 5223 5193 5230 5234
= 5218 178
refl 5217
law 5237
subst 5236 19 20 520 5238
subst 5219 5220 5193 5235 5239
addS 18 1
law 5241
subst 5216 5217 5193 5240 5242
intro 5243
gen 5244
mp 5196 5214 5245
gen 5246
gen 5247
mp 24 5191 5248
intro 5249
+ 178 5
= 3914 5251
imp 14 5252
all 5253
= 2805 2
ind 14
+ 0 5
= 1 5257
refl 2
law 5259
subst 5258 2 1 4715 5260
subst 4693 1 2 5261 2809
mp 5255 5256 5262
= 4810 1
s 13
+ 6 17
= 1 5266
spec 11 1 520
spec 10 5 5268
refl 5251
law 5270
subst 5267 5251 5265 5269 5271
= 4810 178
refl 9
law 5274
subst 5273 8 13 520 5275
subst 5264 5265 5251 5272 5276
subst 3929 9 5251 5277 4858
intro 5278
gen 5279
mp 5254 5263 5280
gen 5281
mp 16 5250 5282
intro 5283
+ 6 178
s 3914
= 5285 5286
imp 10 5287
all 5288
+ 178 0
= 5290 2806
ind 10
+ 6 0
= 5293 1
subst 3867 1 2805 5207 3890
add0 178
law 5296
subst 5294 178 2806 5295 5297
mp 5291 5292 5298
+ 153 6
= 5300 1
s 7
s 3930
= 5303 1
s 9
s 4810
= 5306 178
refl 5305
law 5308
subst 5307 9 3914 5227 5309
= 5303 178
refl 5302
law 5312
subst 5311 7 9 520 5313
subst 5304 5305 5286 5310 5314
addS 6 1
law 5316
subst 5301 5302 5286 5315 5317
intro 5318
gen 5319
mp 5289 5299 5320
gen 5321
mp 12 5284 5322
intro 5323
+ 0 178
= 5325 178
imp 3 5326
all 5327
= 3647 0
ind 3
mp 5329 5330 3649
+ 0 6
= 5332 1
s 2
s 5257
= 5335 178
refl 5334
law 5337
subst 5336 2 1 520 5338
addS 0 1
law 5340
subst 5333 5334 178 5339 5341
intro 5342
gen 5343
mp 5328 5331 5344
mp 4 5324 5345"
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
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) :=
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
