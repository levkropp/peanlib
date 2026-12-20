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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
+ 13 3
= 102 5
imp 103 9
all 104
imp 105 9
imp 101 106
all 107
all 108"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
imp 195 104
imp 108 203
all 204
all 205
+ 51 1
= 207 5
imp 208 89
all 209
imp 210 89
= 25 69
imp 212 89
all 213
imp 214 89
imp 211 215
all 216
all 217
= 70 5
imp 219 89
all 220
imp 221 89
imp 183 108
imp 222 223
all 224
all 225
imp 211 188
all 227
= 207 6
imp 229 89
all 230
imp 231 89
all 232
s 112
= 7 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 5
= 240 17
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
imp 247 89
all 248
imp 249 89
all 250
all 251
* 159 112
s 253
= 7 254
imp 255 89
all 256
imp 257 89
* 254 1
+ 259 5
= 260 127
imp 261 89
all 262
imp 263 89
imp 264 89
imp 258 265
imp 266 89
* 1 254
+ 268 5
= 127 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 258 274
imp 275 89
imp 267 276
all 277
all 278
all 279
all 280
imp 276 89
all 282
imp 283 89
all 284
all 285
all 286
= 7 17
imp 288 89
all 289
imp 290 89
imp 191 291
all 292
all 293
s 127
+ 295 1
v n5
s 297
= 296 298
imp 299 89
all 300
imp 301 89
* 295 5
+ 303 112
= 304 297
* 295 1
+ 306 17
= 307 297
imp 308 195
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
= 160 234
imp 318 89
all 319
imp 320 89
+ 239 17
= 322 127
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
= 240 127
imp 330 89
all 331
imp 332 89
imp 333 89
imp 238 334
imp 335 89
imp 336 104
imp 329 337
all 338
all 339
all 340
all 341
imp 276 267
all 343
all 344
all 345
all 346
* 234 127
s 348
= 160 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 17
= 297 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 7 349
imp 363 89
all 364
imp 365 89
+ 354 5
= 297 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 366 372
imp 373 89
imp 374 104
imp 362 375
all 376
all 377
all 378
all 379
all 380
s 51
+ 382 1
* 51 5
s 384
= 383 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 51
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
v n6
s 399
= 160 400
imp 401 89
all 402
imp 403 89
* 159 5
s 405
+ 406 1
s 159
* 408 112
s 409
= 407 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 405
= 127 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 276 423
imp 404 424
all 425
all 426
+ 234 1
s 295
* 429 5
s 430
= 428 431
imp 432 89
all 433
imp 434 89
* 1 431
+ 436 112
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
imp 444 89
imp 427 445
imp 446 89
imp 447 89
imp 398 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
v n7
= 160 457
imp 458 89
all 459
imp 460 89
imp 461 424
all 462
all 463
* 298 5
s 465
= 428 466
imp 467 89
all 468
imp 469 89
* 1 466
+ 471 112
= 17 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
imp 479 89
imp 464 480
imp 481 89
imp 482 89
imp 398 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
* 159 1
= 5 492
imp 493 89
imp 491 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 456 499
all 500
all 501
= 207 17
imp 503 89
all 504
imp 505 89
= 160 399
imp 507 89
all 508
imp 509 89
imp 510 424
all 511
all 512
s 303
= 428 514
imp 515 89
all 516
imp 517 89
* 1 514
+ 519 112
= 17 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 518 525
imp 526 89
imp 527 89
imp 513 528
imp 529 89
imp 530 89
imp 398 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 222
imp 506 540
all 541
all 542
= 160 0
imp 544 89
all 545
imp 546 89
imp 547 424
all 548
all 549
= 428 385
imp 551 89
all 552
imp 553 89
+ 390 112
= 17 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 554 560
imp 561 89
imp 562 89
imp 550 563
imp 564 89
imp 565 89
imp 398 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
= 1 51
imp 574 575
all 576
= 207 69
imp 578 89
all 579
imp 580 89
imp 211 581
imp 506 582
all 583
all 584
imp 539 211
all 586
all 587
= 5 0
imp 589 89
hyp
* 112 1
= 592 5
imp 593 89
all 594
imp 595 89
imp 183 121
imp 596 597
spec 225 5 591
spec 598 1 599
= 207 112
imp 601 89
all 602
imp 603 89
imp 491 596
imp 604 605
spec 542 5 591
spec 606 1 607
= 0 5
imp 609 89
= 2 17
imp 611 89
all 612
imp 613 89
= 0 1
imp 615 89
imp 616 211
imp 97 617
spec 201 0 591
spec 618 5 619
spec 97 5 591
mp 614 620 621
refl 0
law 623
subst 182 0 5 591 624
mp 589 591 625
intro 626
mp 610 622 627
mp 506 608 628
mp 539 629 591
mp 222 600 630
imp 211 616
spec 180 0 591
spec 632 1 633
imp 491 211
spec 587 5 591
spec 635 1 636
mp 539 637 591
mp 211 634 638
= 1 5
refl 1
law 641
subst 640 1 0 591 642
mp 615 639 643
intro 644
mp 183 631 645
mp 108 591 646
intro 647
= 1 17
refl 5
law 650
subst 649 5 0 591 651
spec 97 1 591
subst 195 0 5 652 653
mp 108 591 654
intro 655
mp 590 648 656
intro 657
dne 658
intro 659
gen 660
gen 661
intro 662
imp 456 211
all 664
imp 587 665
all 666
imp 574 211
all 668
ind 587
spec 576 1 591
mp 574 671 591
subst 640 1 51 672 642
spec 232 0 591
subst 211 51 1 673 674
intro 675
gen 676
mp 669 670 677
s 457
= 160 679
imp 680 89
all 681
imp 682 89
imp 683 424
all 684
all 685
s 298
* 687 5
s 688
= 428 689
imp 690 89
all 691
imp 692 89
* 1 689
+ 694 112
= 17 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
imp 702 89
imp 686 703
imp 704 89
imp 705 89
imp 398 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
v n8
= 160 715
imp 716 89
all 717
imp 718 89
imp 719 424
all 720
all 721
* 400 5
s 723
= 428 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 112
= 17 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 737 89
imp 722 738
imp 739 89
imp 740 89
imp 398 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
= 5 239
imp 750 89
imp 749 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 714 756
spec 501 5 591
spec 757 1 758
mp 456 759 591
subst 649 5 492 591 651
= 207 234
imp 762 89
all 763
imp 764 89
= 207 295
imp 766 89
all 767
imp 768 89
= 207 303
imp 770 89
all 771
imp 772 89
imp 211 773
imp 769 774
spec 584 159 591
spec 775 1 776
spec 232 17 591
mp 765 777 778
imp 749 211
spec 780 1 591
mp 491 781 591
mp 211 779 782
subst 211 492 5 761 783
intro 784
mp 493 591 591
intro 786
intro 787
mp 495 591 788
intro 789
dne 790
mp 493 785 791
intro 792
mp 491 591 591
intro 794
intro 795
mp 495 591 796
intro 797
dne 798
mp 491 793 799
intro 800
mp 496 801 591
mp 506 591 802
intro 803
gen 804
mp 498 760 805
intro 806
dne 807
intro 808
gen 809
intro 810
gen 811
mp 667 678 812
mp 588 663 813
intro 814
* 51 51
+ 816 1
= 817 69
imp 818 89
all 819
imp 820 89
= 207 816
imp 822 89
all 823
imp 824 89
= 817 5
imp 826 89
all 827
imp 828 89
imp 829 211
imp 825 830
imp 108 211
imp 506 832
all 833
spec 125 51 591
spec 834 816 835
spec 831 59 836
= 51 816
= 51 1
imp 839 211
spec 110 51 591
spec 840 816 841
= 1 816
spec 56 51 591
refl 816
law 845
subst 843 816 51 844 846
mp 838 842 847
mp 825 837 848
= 817 148
imp 850 89
all 851
imp 852 89
imp 211 853
imp 604 854
= 207 127
imp 856 89
all 857
imp 858 89
* 51 17
+ 860 1
* 127 5
= 861 862
imp 863 89
all 864
imp 865 89
imp 108 866
imp 859 867
all 868
= 861 148
imp 870 89
all 871
imp 872 89
imp 108 873
imp 604 874
all 875
all 876
spec 157 51 591
spec 877 5 878
spec 869 51 879
spec 855 1 880
mp 506 881 591
mp 211 882 591
mp 821 849 883
intro 884
intro 885
gen 886
gen 887
mp 585 815 888
intro 889
= 5 51
= 17 51
s 860
= 296 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 127
= 112 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 7 893
imp 907 89
all 908
imp 909 89
+ 898 5
= 112 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 910 916
imp 917 89
= 112 1
imp 918 919
imp 906 920
* 51 112
s 922
= 160 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 17
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
= 7 923
imp 937 89
all 938
imp 939 89
+ 928 5
= 127 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 104
imp 936 949
all 950
= 399 355
imp 952 89
all 953
imp 954 89
imp 955 89
imp 353 956
imp 957 89
= 399 367
imp 959 89
all 960
imp 961 89
imp 962 89
imp 366 963
imp 964 89
imp 965 104
imp 958 966
all 967
all 968
all 969
spec 380 5 591
spec 970 1 971
spec 378 0 972
spec 951 17 973
spec 921 51 974
mp 562 975 591
mp 398 976 591
intro 977
mp 562 591 591
intro 979
intro 980
mp 564 591 981
intro 982
dne 983
mp 562 978 984
intro 985
mp 550 591 591
intro 987
intro 988
mp 564 591 989
intro 990
dne 991
mp 550 986 992
intro 993
mp 565 591 591
intro 995
intro 996
mp 567 591 997
intro 998
dne 999
mp 565 994 1000
intro 1001
mp 398 591 591
intro 1003
intro 1004
mp 567 591 1005
intro 1006
dne 1007
mp 398 1002 1008
intro 1009
mp 568 1010 591
mp 892 591 1011
intro 1012
gen 1013
mp 570 591 1014
intro 1015
dne 1016
mp 891 591 1017
intro 1018
gen 1019
mp 573 591 1020
intro 1021
dne 1022
intro 1023
gen 1024
mp 577 890 1025
intro 1026
= 17 184
imp 1028 89
all 1029
spec 227 5 591
mp 506 1031 591
= 592 17
imp 1033 89
all 1034
imp 1035 89
= 17 58
imp 1037 89
imp 539 1038
imp 1039 89
imp 1040 89
all 1041
= 160 298
imp 1043 89
all 1044
imp 1045 89
imp 1046 424
all 1047
all 1048
s 234
* 1050 5
s 1051
= 296 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 127
= 17 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
imp 1065 89
imp 1049 1066
imp 1067 89
imp 1068 89
imp 398 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
spec 501 1 591
spec 500 5 1078
= 160 297
imp 1080 89
all 1081
imp 1082 89
imp 1083 424
all 1084
all 1085
+ 298 1
* 234 5
s 1088
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 297
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 89
imp 1086 1103
imp 1104 89
imp 1105 89
imp 398 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
subst 1114 17 184 591 591
mp 1077 1079 1115
* 127 1
= 1117 112
imp 1118 89
all 1119
imp 1120 89
spec 1119 1 591
= 862 1
= 1 112
refl 17
law 1125
subst 1124 17 58 591 1126
= 862 64
refl 592
law 1129
subst 1128 112 6 591 1130
subst 1123 58 17 1127 1131
mp 1033 1122 1132
intro 1133
intro 1134
mp 1037 591 591
intro 1136
intro 1137
mp 1039 591 1138
intro 1139
dne 1140
mp 1037 1135 1141
intro 1142
mp 539 591 591
intro 1144
intro 1145
mp 1039 591 1146
intro 1147
dne 1148
mp 539 1143 1149
intro 1150
mp 1040 1151 591
mp 1121 591 1152
intro 1153
gen 1154
mp 1042 1116 1155
intro 1156
dne 1157
mp 1036 591 1158
intro 1159
gen 1160
mp 1030 1032 1161
intro 1162
dne 1163
intro 1164
intro 1165
gen 1166
gen 1167
mp 543 1027 1168
intro 1169
= 17 239
imp 1171 89
imp 749 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
v n9
= 160 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 424
all 1183
all 1184
* 679 5
s 1186
= 428 1187
imp 1188 89
all 1189
imp 1190 89
* 1 1187
+ 1192 112
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1191 1198
imp 1199 89
imp 1200 89
imp 1185 1201
imp 1202 89
imp 1203 89
imp 398 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
= 112 306
imp 1213 89
imp 1212 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
* 298 17
s 1220
= 7 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 5
= 112 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
all 1235
= 297 269
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
all 1246
spec 286 5 591
spec 1247 1 1248
spec 284 112 1249
v n10
= 160 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 424
all 1256
all 1257
s 715
* 1259 5
s 1260
= 428 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 112
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1258 1275
imp 1276 89
imp 1277 89
imp 398 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
* 298 1
= 127 1287
imp 1288 89
imp 1286 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
spec 1292 1 591
= 127 391
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 389 1300
imp 1301 89
= 399 269
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 258 1307
imp 1308 89
= 399 416
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 414 1314
imp 1315 89
imp 1309 1316
imp 719 1317
all 1318
all 1319
= 160 724
imp 1321 89
all 1322
imp 1323 89
+ 729 17
= 127 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 1320 1333
imp 1334 89
imp 1335 89
imp 1302 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
spec 1210 17 591
= 383 893
imp 1343 89
all 1344
imp 1345 89
+ 898 51
= 112 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
* 159 127
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 297 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
* 408 127
s 1370
= 407 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 405
= 297 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
imp 1369 1384
imp 461 1385
all 1386
all 1387
imp 1388 1235
imp 1389 89
imp 1390 89
imp 1354 1391
imp 1392 89
spec 1339 5 591
mp 1354 591 591
= 428 1259
imp 1396 89
all 1397
imp 1398 89
* 234 297
s 1400
= 7 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 5
= 399 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
+ 1089 1
* 1050 297
s 1416
= 1415 1417
imp 1418 89
all 1419
imp 1420 89
* 1 1417
+ 1422 1088
= 399 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
imp 1414 1430
imp 1399 1431
s 1178
= 160 1433
imp 1434 89
all 1435
imp 1436 89
* 159 399
s 1438
= 7 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 5
= 457 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
* 408 399
s 1453
= 407 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 405
= 457 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1452 1467
imp 1437 1468
all 1469
spec 1470 5 591
spec 1432 1 1471
+ 457 1
= 1473 679
imp 1474 89
all 1475
imp 1476 89
= 428 715
imp 1478 89
all 1479
imp 1480 89
+ 715 1
= 1482 5
imp 1483 89
all 1484
imp 1485 89
= 428 5
imp 1487 89
all 1488
imp 1489 89
imp 1486 1490
imp 1481 1491
= 296 17
imp 1493 89
all 1494
imp 1495 89
= 296 5
imp 1497 89
all 1498
imp 1499 89
imp 108 1500
imp 1496 1501
all 1502
spec 125 6 591
spec 1503 399 1504
spec 1492 400 1505
mp 461 1506 591
spec 102 399 591
mp 1477 1507 1508
mp 683 1472 1509
mp 1369 1510 591
intro 1511
intro 1512
gen 1513
gen 1514
mp 1388 591 1515
mp 1234 1516 591
intro 1517
mp 1390 1395 1518
intro 1519
mp 1393 1394 1520
intro 1521
mp 1341 1342 1522
intro 1523
mp 1212 591 1524
+ 466 1
* 687 17
s 1527
= 1526 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 465
= 112 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
= 296 1528
imp 1542 89
all 1543
imp 1544 89
+ 1533 127
= 112 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
s 400
* 1554 112
s 1555
= 1087 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 297
= 127 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
= 7 1556
imp 1570 89
all 1571
imp 1572 89
+ 1561 5
= 127 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
= 127 1
imp 1581 1582
imp 1569 1583
s 679
* 1585 127
s 1586
= 160 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 17
= 297 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
= 7 1587
imp 1601 89
all 1602
imp 1603 89
+ 1592 5
= 297 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1604 1610
imp 1611 89
imp 1612 104
imp 1600 1613
all 1614
= 160 1401
imp 1616 89
all 1617
imp 1618 89
+ 1406 17
= 399 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 1414 104
imp 1627 1628
all 1629
all 1630
= 457 355
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 353 1636
imp 1637 89
= 457 367
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 366 1643
imp 1644 89
imp 1645 104
imp 1638 1646
all 1647
all 1648
all 1649
spec 380 17 591
spec 1650 5 1651
spec 1631 295 1652
spec 1615 112 1653
spec 1584 306 1654
mp 1553 1655 591
= 1087 298
imp 1657 89
all 1658
imp 1659 89
+ 400 1
= 1661 400
imp 1662 89
all 1663
imp 1664 89
* 400 112
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 127 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
+ 724 1
= 1681 1556
imp 1682 89
all 1683
imp 1684 89
+ 1561 723
= 127 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
imp 1680 1693
imp 1665 1694
imp 683 1385
all 1696
spec 1697 127 591
spec 1695 1 1698
spec 92 295 591
mp 1660 1699 1700
mp 1234 1701 591
mp 1541 1656 1702
mp 1213 1525 1703
intro 1704
mp 1216 1295 1705
intro 1706
mp 1294 591 1707
intro 1708
gen 1709
mp 1236 1250 1710
intro 1711
dne 1712
intro 1713
mp 444 591 591
intro 1715
intro 1716
mp 446 591 1717
intro 1718
dne 1719
mp 444 1714 1720
intro 1721
mp 427 591 591
intro 1723
intro 1724
mp 446 591 1725
intro 1726
dne 1727
mp 427 1722 1728
intro 1729
mp 447 591 591
intro 1731
intro 1732
mp 449 591 1733
intro 1734
dne 1735
mp 447 1730 1736
intro 1737
mp 449 591 1005
intro 1739
dne 1740
mp 398 1738 1741
intro 1742
mp 450 1743 591
mp 1219 591 1744
intro 1745
gen 1746
mp 452 591 1747
intro 1748
dne 1749
mp 1177 591 1750
intro 1751
gen 1752
mp 455 591 1753
intro 1754
dne 1755
intro 1756
gen 1757
gen 1758
mp 502 1170 1759
intro 1760
* 349 1
+ 1762 5
= 1763 297
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 366 1768
imp 1769 89
+ 1762 17
= 1771 297
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 353 1776
imp 1777 89
* 295 297
s 1779
= 428 1780
imp 1781 89
all 1782
imp 1783 89
* 1780 1
+ 1785 112
= 1786 399
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
= 7 1780
imp 1794 89
all 1795
imp 1796 89
+ 1785 5
= 1798 399
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
= 17 1
imp 1805 1806
imp 1793 1807
* 298 399
s 1809
= 160 1810
imp 1811 89
all 1812
imp 1813 89
* 1810 1
+ 1815 17
= 1816 457
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
= 7 1810
imp 1824 89
all 1825
imp 1826 89
+ 1815 5
= 1828 457
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
imp 1835 104
imp 1823 1836
all 1837
= 322 715
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 321 1843
imp 1844 89
= 240 715
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 238 1850
imp 1851 89
imp 1852 104
imp 1845 1853
all 1854
all 1855
spec 341 127 591
spec 1856 253 1857
spec 1838 5 1858
spec 1808 1 1859
* 1 1780
+ 1861 5
= 399 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1797 1867
imp 1868 89
imp 1869 1805
* 1439 1
+ 1871 5
= 1872 457
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1443 1877
imp 1878 89
imp 1452 1879
all 1880
= 715 269
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 258 1886
imp 1887 89
= 260 715
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 258 1893
imp 1894 89
imp 1888 1895
all 1896
all 1897
spec 346 127 591
spec 1898 112 1899
spec 1881 17 1900
spec 1870 5 1901
mp 362 1902 591
mp 1778 1860 1903
spec 1870 1 1901
mp 374 1905 591
mp 1770 1904 1906
intro 1907
intro 1908
gen 1909
gen 1910
gen 1911
gen 1912
gen 1913
mp 381 1761 1914
intro 1915
mp 258 591 591
intro 1917
intro 1918
mp 275 591 1919
intro 1920
dne 1921
mp 258 591 1922
mp 273 591 591
intro 1924
intro 1925
mp 275 591 1926
intro 1927
dne 1928
spec 1773 1 591
* 349 5
+ 1931 17
= 1932 1
= 1 297
refl 127
law 1935
subst 1934 127 269 591 1936
= 1932 42
= 1762 354
spec 66 254 591
spec 1939 1 1940
refl 260
law 1942
subst 1938 259 268 1941 1943
subst 1933 269 127 1937 1944
mp 261 1930 1945
intro 1946
mp 1775 591 1947
intro 1948
gen 1949
mp 272 1929 1950
intro 1951
dne 1952
mp 264 1923 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
gen 1959
mp 347 1916 1960
intro 1961
imp 308 89
all 1963
= 112 17
+ 303 17
= 304 1966
+ 1 127
+ 1 112
= 1968 1969
= 127 112
imp 1970 1971
+ 1 297
= 1973 13
= 297 5
imp 1974 1975
all 1976
spec 46 112 591
spec 1977 17 1978
spec 1972 303 1979
+ 1220 127
= 1981 1
= 399 1
+ 1287 112
+ 1220 112
= 1984 1985
= 8 112
imp 1987 89
all 1988
imp 1989 89
imp 1990 1806
imp 121 1991
spec 205 5 591
spec 1992 1 1993
= 428 298
imp 1995 89
all 1996
imp 1997 89
= 296 400
imp 1999 89
all 2000
imp 2001 89
+ 465 112
= 2003 399
+ 1287 127
= 2005 399
imp 2006 195
imp 2004 2007
imp 2002 2008
= 1087 679
imp 2010 89
all 2011
imp 2012 89
+ 723 127
= 2014 457
* 400 1
+ 2016 297
= 2017 457
imp 2018 195
imp 2015 2019
imp 2013 2020
all 2021
= 1661 1259
imp 2023 89
all 2024
imp 2025 89
+ 1186 297
= 2027 715
* 679 1
+ 2029 17
= 2030 715
imp 2031 195
imp 2028 2032
imp 2026 2033
all 2034
all 2035
= 296 1433
imp 2037 89
all 2038
imp 2039 89
+ 1260 112
= 2041 1178
* 1259 1
+ 2043 17
= 2044 1178
imp 2045 195
imp 2042 2046
imp 2040 2047
all 2048
all 2049
all 2050
= 304 1251
= 307 1251
imp 2053 195
imp 2052 2054
imp 302 2055
all 2056
all 2057
all 2058
all 2059
spec 316 297 591
spec 2060 127 2061
spec 2051 17 2062
spec 2036 112 2063
spec 2022 1 2064
spec 2009 5 2065
mp 1998 2066 591
mp 308 2067 591
mp 305 2068 591
mp 108 1994 2069
= 1087 400
imp 2071 89
all 2072
imp 2073 89
= 1981 399
= 1984 399
imp 2076 1990
imp 2075 2077
imp 2074 2078
= 1661 679
imp 2080 89
all 2081
imp 2082 89
+ 723 297
= 2084 457
+ 2016 127
= 2086 457
imp 2087 195
imp 2085 2088
imp 2083 2089
all 2090
+ 679 1
= 2092 1259
imp 2093 89
all 2094
imp 2095 89
+ 1186 399
= 2097 715
imp 2098 2032
imp 2096 2099
all 2100
all 2101
spec 2051 112 2062
spec 2102 17 2103
spec 2091 5 2104
spec 2079 1 2105
mp 302 2106 591
mp 305 2107 591
mp 308 2108 591
mp 195 2070 2109
subst 649 5 1 2110 651
subst 640 1 5 2111 642
refl 1966
law 2113
subst 1986 5 1 2112 2114
= 1 2003
refl 307
law 2117
subst 2116 307 297 591 2118
subst 1983 307 1966 2115 2119
subst 1982 297 1966 2120 591
mp 1967 1980 2121
mp 1965 591 2122
intro 2123
gen 2124
mp 1964 591 2125
intro 2126
dne 2127
mp 37 591 2128
intro 2129
gen 2130
mp 325 591 2131
intro 2132
dne 2133
intro 2134
mp 333 591 591
intro 2136
intro 2137
mp 335 591 2138
intro 2139
dne 2140
mp 333 2135 2141
intro 2142
mp 238 591 591
intro 2144
intro 2145
mp 335 591 2146
intro 2147
dne 2148
mp 238 2143 2149
intro 2150
mp 336 2151 591
intro 2152
mp 326 591 591
intro 2154
intro 2155
mp 328 591 2156
intro 2157
dne 2158
mp 326 2153 2159
intro 2160
mp 321 591 591
intro 2162
intro 2163
mp 328 591 2164
intro 2165
dne 2166
mp 321 2161 2167
intro 2168
mp 329 2169 591
intro 2170
intro 2171
gen 2172
gen 2173
gen 2174
gen 2175
mp 342 1962 2176
intro 2177
s 1981
+ 2179 1
= 2180 1981
imp 2181 89
all 2182
imp 2183 89
spec 172 304 591
+ 2003 1
= 2186 1981
imp 2187 89
all 2188
imp 2189 89
= 2180 2003
imp 2191 89
all 2192
imp 2193 89
+ 1666 297
s 2195
+ 2196 1
* 400 17
+ 2198 127
= 2197 2199
imp 2200 89
all 2201
imp 2202 89
+ 2199 1
= 2204 5
imp 2205 89
all 2206
imp 2207 89
= 2197 5
imp 2209 89
all 2210
imp 2211 89
imp 2208 2212
imp 2203 2213
* 679 127
+ 2215 399
s 2216
+ 2217 1
= 2218 17
imp 2219 89
all 2220
imp 2221 89
= 2218 5
imp 2223 89
all 2224
imp 2225 89
imp 108 2226
imp 2222 2227
all 2228
s 304
spec 125 2230 591
spec 2229 307 2231
spec 2214 304 2232
+ 1220 298
+ 2234 1
= 2235 2003
imp 2236 89
all 2237
imp 2238 89
= 2180 2234
imp 2240 89
all 2241
imp 2242 89
+ 1666 400
= 2197 2244
imp 2245 89
all 2246
imp 2247 89
+ 2244 1
= 2249 5
imp 2250 89
all 2251
imp 2252 89
imp 2253 2212
imp 2248 2254
+ 303 295
spec 2229 2256 2231
spec 2255 307 2257
+ 1220 295
+ 2259 1
= 2260 2234
imp 2261 89
all 2262
imp 2263 89
= 2180 2259
imp 2265 89
all 2266
imp 2267 89
+ 1666 298
= 2197 2269
imp 2270 89
all 2271
imp 2272 89
+ 2269 1
= 2274 5
imp 2275 89
all 2276
imp 2277 89
imp 2278 2212
imp 2273 2279
+ 303 234
spec 2229 2281 2231
spec 2280 2256 2282
= 2230 2281
= 2179 1
imp 2285 2212
spec 110 2230 591
spec 2286 2281 2287
= 1 2259
addS 303 112
law 2290
refl 2281
law 2292
subst 2289 2281 2230 2291 2293
mp 2284 2288 2294
mp 2268 2283 2295
+ 1220 1
= 2297 1220
imp 2298 89
all 2299
imp 2300 89
+ 1666 1
= 2302 1666
imp 2303 89
all 2304
imp 2305 89
= 1087 5
imp 2307 89
all 2308
imp 2309 89
+ 1666 5
= 2274 2311
imp 2312 89
all 2313
imp 2314 89
imp 2310 2315
imp 2306 2316
+ 2215 1
= 2318 2215
imp 2319 89
all 2320
imp 2321 89
+ 2215 17
+ 2323 1
+ 2215 5
= 2324 2325
imp 2326 89
all 2327
imp 2328 89
imp 108 2329
imp 2322 2330
all 2331
* 1259 297
+ 2333 1
= 2334 112
imp 2335 89
all 2336
imp 2337 89
+ 2333 17
+ 2339 1
= 2340 135
imp 2341 89
all 2342
imp 2343 89
imp 108 2344
imp 2338 2345
all 2346
all 2347
spec 144 303 591
spec 2348 303 2349
spec 2332 234 2350
spec 2317 295 2351
spec 92 303 591
mp 2301 2352 2353
mp 302 2354 591
mp 2264 2296 2355
mp 2243 2258 2356
+ 465 1
= 2358 2003
imp 2359 89
all 2360
imp 2361 89
= 2235 465
imp 2363 89
all 2364
imp 2365 89
= 2249 2198
imp 2367 89
all 2368
imp 2369 89
+ 2198 1
= 2371 5
imp 2372 89
all 2373
imp 2374 89
imp 2375 2253
imp 2370 2376
+ 2215 679
+ 2378 1
= 2379 17
imp 2380 89
all 2381
imp 2382 89
= 2379 5
imp 2384 89
all 2385
imp 2386 89
imp 108 2387
imp 2383 2388
all 2389
spec 125 2256 591
spec 2390 306 2391
spec 2377 307 2392
* 298 159
+ 2394 1
= 2395 465
imp 2396 89
all 2397
imp 2398 89
= 2235 2394
imp 2400 89
all 2401
imp 2402 89
* 400 234
= 2249 2404
imp 2405 89
all 2406
imp 2407 89
+ 2404 1
= 2409 5
imp 2410 89
all 2411
imp 2412 89
imp 2413 2253
imp 2408 2414
* 295 6
spec 2390 2416 2391
spec 2415 306 2417
= 2256 2416
= 2234 1
imp 2420 2253
spec 110 2256 591
spec 2421 2416 2422
= 1 2394
mulS 295 5
law 2425
refl 2416
law 2427
subst 2424 2416 2256 2426 2428
mp 2419 2423 2429
mp 2403 2418 2430
= 2409 723
imp 2432 89
all 2433
imp 2434 89
imp 1490 2435
imp 1665 2436
= 2092 679
imp 2438 89
all 2439
imp 2440 89
* 679 17
+ 2442 1
= 2443 1186
imp 2444 89
all 2445
imp 2446 89
imp 108 2447
imp 2441 2448
all 2449
+ 1259 1
= 2451 112
imp 2452 89
all 2453
imp 2454 89
* 1259 17
+ 2456 1
= 2457 148
imp 2458 89
all 2459
imp 2460 89
imp 108 2461
imp 2455 2462
all 2463
all 2464
spec 157 295 591
spec 2465 295 2466
spec 2450 6 2467
spec 2437 1 2468
mp 1660 2469 1700
mp 177 2470 591
mp 2399 2431 2471
mp 2366 2393 2472
= 307 307
spec 2360 17 591
mp 2474 2475 2118
intro 2476
mp 2362 2473 2477
mp 2239 2357 2478
mp 2194 2233 2479
= 307 304
= 2003 1
imp 2482 2208
spec 110 307 591
spec 2483 304 2484
= 1 1981
refl 304
law 2487
subst 2486 304 297 591 2488
subst 2482 297 304 2489 591
mp 2481 2485 2490
mp 2190 2480 2491
mp 2184 2185 2492
intro 2493
imp 195 89
spec 293 1 591
spec 292 5 2496
mp 2495 2497 591
mp 177 2494 2498
intro 2499
dne 2500
intro 2501
intro 2502
intro 2503
gen 2504
gen 2505
gen 2506
gen 2507
gen 2508
gen 2509
mp 317 2178 2510
intro 2511
imp 640 89
spec 201 1 591
spec 200 5 2514
imp 121 89
imp 2516 1990
spec 197 5 591
spec 2517 1 2518
mp 191 2519 591
mp 195 2515 2520
imp 1806 121
spec 110 5 591
spec 2522 1 2523
subst 640 1 5 591 642
mp 104 2524 2525
mp 108 591 2526
intro 2527
mp 2513 2521 2528
intro 2529
gen 2530
gen 2531
mp 294 2512 2532
intro 2533
imp 267 89
all 2535
= 1763 17
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 366 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
* 184 5
spec 251 2547 591
spec 2546 17 2548
imp 374 89
all 2550
imp 2551 89
spec 2550 1 591
imp 1770 374
* 159 297
s 2555
= 7 2556
imp 2557 89
all 2558
imp 2559 89
* 2556 1
+ 2561 5
= 2562 399
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
* 1 2556
+ 2570 5
= 399 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2560 2576
imp 2577 89
imp 2569 2578
all 2579
= 260 457
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 258 2585
imp 2586 89
= 457 269
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 258 2592
imp 2593 89
imp 2587 2594
all 2595
all 2596
spec 280 112 591
spec 2597 17 2598
spec 2580 5 2599
spec 2554 1 2600
mp 267 2601 591
mp 276 2553 2602
intro 2603
mp 2552 591 2604
intro 2605
gen 2606
mp 2536 2549 2607
intro 2608
dne 2609
gen 2610
gen 2611
gen 2612
mp 287 2534 2613
intro 2614
mp 266 591 1919
intro 2616
dne 2617
mp 258 591 2618
mp 264 591 591
intro 2620
intro 2621
mp 266 591 2622
intro 2623
dne 2624
spec 357 1 591
= 297 1
= 1 1932
subst 2628 260 127 591 1943
subst 2627 260 269 1944 2629
mp 270 2626 2630
intro 2631
mp 359 591 2632
intro 2633
gen 2634
mp 263 2625 2635
intro 2636
dne 2637
mp 273 2619 2638
intro 2639
intro 2640
gen 2641
gen 2642
gen 2643
gen 2644
mp 281 2615 2645
intro 2646
= 240 159
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 238 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 250 2657
all 2658
= 7 159
imp 2660 89
all 2661
imp 2662 89
+ 492 5
= 2664 0
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
ind 250
+ 58 0
= 2676 0
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 232 2681
imp 2682 89
spec 2672 0 591
spec 232 1 591
mp 232 591 2685
* 184 0
+ 2687 0
= 2688 0
spec 2678 0 591
* 6 0
+ 2691 0
= 2692 1
mul0 184
law 2694
add0 2687
law 2696
subst 2693 2687 0 2695 2697
mp 2689 2690 2698
intro 2699
mp 2680 2686 2700
intro 2701
mp 2683 2684 2702
intro 2703
mp 2674 2675 2704
= 7 295
imp 2706 89
all 2707
imp 2708 89
+ 306 5
= 2710 234
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
mp 244 591 591
intro 2721
intro 2722
mp 246 591 2723
intro 2724
dne 2725
= 7 298
imp 2727 89
all 2728
imp 2729 89
+ 1287 5
= 2731 295
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
= 6 234
imp 2742 89
+ 408 1
= 2744 295
imp 2745 89
all 2746
imp 2747 89
+ 306 159
= 2749 234
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
spec 2739 6 591
= 160 295
imp 2758 89
all 2759
imp 2760 89
= 159 1
imp 2762 89
+ 1050 1
= 2764 5
imp 2765 89
all 2766
imp 2767 89
imp 2763 2768
imp 1490 2769
spec 201 6 591
spec 2770 234 2771
mp 2761 2772 591
mp 2743 2773 591
mp 2748 591 2774
+ 239 6
= 2776 159
spec 2751 1 591
+ 303 159
= 2779 1
s 240
s 1966
= 2782 184
refl 2781
law 2784
subst 2783 240 17 591 2785
addS 239 5
law 2787
subst 2780 2781 159 2786 2788
mp 2777 2778 2789
intro 2790
mp 2753 2775 2791
intro 2792
mp 2756 2757 2793
intro 2794
mp 2741 591 2795
intro 2796
+ 306 0
= 2798 234
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 769 2803
imp 2804 89
spec 2739 0 591
spec 232 112 591
mp 769 591 2807
* 234 184
+ 2809 0
= 2810 159
spec 2800 184 591
+ 2416 0
= 2813 1
+ 239 234
= 2256 1
+ 64 1
+ 64 159
= 2817 2818
= 1 295
= 1 159
refl 6
law 2822
subst 2821 6 234 591 2823
refl 234
law 2825
subst 2820 234 6 2824 2826
+ 58 6
refl 2828
law 2829
subst 2819 6 234 2827 2830
subst 2816 2776 159 2789 2831
mulS 234 1
law 2833
add0 2809
law 2835
subst 2814 2809 2815 2834 2836
subst 2814 2815 159 2832 2837
mp 2811 2812 2838
intro 2839
mp 2802 2808 2840
intro 2841
mp 2805 2806 2842
intro 2843
mp 2741 591 2844
intro 2845
mp 2743 2797 2846
intro 2847
dne 2848
mp 2741 591 2849
intro 2850
gen 2851
mp 243 2726 2852
intro 2853
dne 2854
intro 2855
mp 246 591 2146
intro 2857
dne 2858
mp 238 2856 2859
mp 2720 591 2860
intro 2861
gen 2862
mp 249 591 2863
intro 2864
dne 2865
intro 2866
gen 2867
mp 2659 2705 2868
gen 2869
mp 252 2647 2870
intro 2871
imp 97 232
spec 166 0 591
spec 2873 1 2874
mp 97 2875 653
gen 2876
mp 233 2872 2877
intro 2878
spec 189 1 591
mp 211 634 591
mp 615 2881 643
intro 2882
mp 183 2880 2883
intro 2884
gen 2885
mp 228 2879 2886
intro 2887
+ 148 1
= 2889 17
imp 2890 89
all 2891
imp 2892 89
= 113 148
imp 2894 89
all 2895
imp 2896 89
= 128 146
imp 2898 89
all 2899
imp 2900 89
= 147 5
imp 2902 89
all 2903
imp 2904 89
= 128 5
imp 2906 89
all 2907
imp 2908 89
imp 2905 2909
imp 2901 2910
+ 297 1
= 2912 17
imp 2913 89
all 2914
imp 2915 89
= 2912 5
imp 2917 89
all 2918
imp 2919 89
imp 108 2920
imp 2916 2921
all 2922
spec 125 17 591
spec 2923 70 2924
spec 2911 5 2925
= 128 862
imp 2927 89
all 2928
imp 2929 89
imp 211 2930
spec 217 17 591
spec 2931 1 2932
spec 618 1 619
mp 97 2934 653
subst 182 0 1 591 624
mp 182 591 2936
intro 2937
mp 616 2935 2938
mp 211 2933 2939
mp 2897 2926 2940
= 148 1
imp 2942 2905
spec 110 70 591
spec 2943 5 2944
mp 219 2945 591
mp 2893 2941 2946
intro 2947
* 17 0
mul0 17
law 2950
= 148 592
refl 70
law 2953
subst 2952 1 0 591 2954
subst 2942 2949 0 2951 2955
= 1 148
subst 2957 70 5 591 2954
subst 1806 70 0 2956 2958
mp 589 591 2959
intro 2960
mp 183 2948 2961
mp 117 591 2962
intro 2963
gen 2964
mp 221 591 2965
intro 2966
dne 2967
intro 2968
intro 2969
gen 2970
gen 2971
mp 226 2888 2972
intro 2973
* 17 51
+ 2975 1
= 2976 69
imp 2977 89
all 2978
imp 2979 89
= 25 2975
imp 2981 89
all 2982
imp 2983 89
* 112 51
= 113 2985
imp 2986 89
all 2987
imp 2988 89
+ 2985 1
= 2990 5
imp 2991 89
all 2992
imp 2993 89
imp 2994 121
imp 2989 2995
= 128 17
imp 2997 89
all 2998
imp 2999 89
imp 108 2909
imp 3000 3001
all 3002
* 5 51
spec 125 5 591
spec 3003 3004 3005
spec 2996 59 3006
= 5 3004
spec 2522 3004 2523
= 1 2975
spec 53 5 591
refl 3004
law 3012
subst 3010 3004 5 3011 3013
mp 3008 3009 3014
mp 2984 3007 3015
= 25 17
imp 3017 89
all 3018
imp 3019 89
= 113 112
imp 3021 89
all 3022
imp 3023 89
= 2990 148
imp 3025 89
all 3026
imp 3027 89
imp 211 3028
imp 3024 3029
= 128 127
imp 3031 89
all 3032
imp 3033 89
= 147 862
imp 3035 89
all 3036
imp 3037 89
imp 108 3038
imp 3034 3039
all 3040
= 2912 112
imp 3042 89
all 3043
imp 3044 89
* 297 17
+ 3046 1
= 3047 148
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3045 3052
all 3053
all 3054
spec 157 5 591
spec 3055 5 3056
spec 3041 51 3057
spec 3030 1 3058
spec 92 5 591
mp 3020 3059 3060
mp 211 3061 591
mp 2980 3016 3062
intro 3063
gen 3064
gen 3065
mp 218 2974 3066
intro 3067
= 160 17
imp 3069 89
all 3070
imp 3071 89
spec 172 5 591
= 428 17
imp 3074 89
all 3075
imp 3076 89
imp 108 1490
imp 3077 3078
spec 1503 1 1504
spec 3079 5 3080
imp 1806 89
imp 3082 1490
imp 121 3083
spec 201 5 591
spec 3084 1 3085
mp 108 3086 591
mp 178 3087 591
mp 177 3081 3088
mp 195 3089 591
mp 3072 3073 3090
intro 3091
dne 3092
intro 3093
intro 3094
gen 3095
gen 3096
mp 206 3068 3097
intro 3098
mp 183 2880 591
= 296 112
imp 3101 89
all 3102
imp 3103 89
spec 3102 1 591
+ 295 5
= 3106 1
= 1 133
refl 135
law 3109
subst 3108 135 17 591 3110
subst 1124 17 135 3111 1126
= 3106 128
subst 649 5 184 591 651
+ 51 1969
+ 112 184
+ 127 6
= 1 3117
= 3117 1
+ 112 207
+ 51 5
+ 127 3121
= 3122 1
+ 51 113
+ 127 5
+ 51 3125
= 3126 207
= 128 1968
spec 15 112 591
spec 3128 1 3129
refl 3124
law 3131
subst 3127 113 1969 3130 3132
+ 127 207
+ 51 128
= 3134 3135
+ 297 8
+ 5 2912
= 3137 3138
all 3139
spec 34 112 591
spec 3140 51 3141
spec 3136 1 3142
subst 3123 3124 3115 3133 3143
= 3117 128
= 6 1
+ 1 51
spec 15 1 591
spec 14 51 3148
+ 5 51
= 1 3150
= 3150 1
+ 1 0
s 3153
+ 5 0
s 3155
= 3156 184
add0 1
law 3158
refl 3154
law 3160
subst 3157 3153 1 3159 3161
addS 1 0
law 3163
subst 3152 3154 184 3162 3164
refl 3147
law 3166
subst 3151 3147 184 3165 3167
subst 3146 3147 207 3149 3168
refl 3116
law 3170
subst 3145 184 207 3169 3171
subst 3119 3120 3115 3144 3172
subst 3118 3116 3115 3173 3171
+ 51 112
+ 3175 1
+ 51 127
+ 3177 5
= 3178 1
+ 3177 1
= 3180 3135
+ 3121 1
+ 51 8
= 3182 3183
all 3184
spec 23 51 591
spec 3185 112 3186
spec 3181 1 3187
subst 3179 3124 3115 3133 3188
= 3106 13
= 295 1
+ 112 51
spec 3128 51 3129
+ 127 51
= 1 3194
= 3194 1
+ 112 0
s 3197
+ 127 0
s 3199
= 3200 184
add0 112
law 3202
refl 3198
law 3204
subst 3201 3197 112 3203 3205
addS 112 0
law 3207
subst 3196 3198 234 3206 3208
refl 3192
law 3210
subst 3195 3192 234 3209 3211
subst 3191 3192 3175 3193 3212
refl 428
law 3214
subst 3190 234 3175 3213 3215
subst 3107 3176 3115 3189 3216
subst 3107 3115 3116 3174 3217
subst 3113 184 5 3114 3218
subst 3107 135 17 3112 3219
mp 3074 3105 3220
intro 3221
mp 3104 591 3222
intro 3223
gen 3224
mp 187 3100 3225
intro 3226
dne 3227
mp 3077 591 3228
intro 3229
= 112 113
= 1 3197
+ 17 0
add0 17
law 3234
refl 3233
law 3236
subst 3232 3233 17 3235 3237
subst 3231 0 1 643 3238
subst 919 25 5 591 3239
mp 37 591 3240
intro 3241
dne 3242
mp 3077 591 3243
intro 3244
mp 183 3230 3245
intro 3246
dne 3247
mp 3077 591 3248
intro 3249
gen 3250
mp 107 591 3251
intro 3252
dne 3253
intro 3254
intro 3255
gen 3256
gen 3257
mp 202 3099 3258
intro 3259
imp 177 89
= 8 159
imp 3262 89
all 3263
imp 3264 89
imp 3261 3265
all 3266
imp 197 3267
all 3268
imp 97 89
= 8 0
imp 3271 89
all 3272
imp 3273 89
imp 3270 3274
all 3275
ind 197
mp 97 591 653
intro 3278
dne 3279
intro 3280
gen 3281
mp 3276 3277 3282
= 25 234
imp 3284 89
all 3285
imp 3286 89
= 8 295
imp 3288 89
all 3289
imp 3290 89
spec 166 1 591
spec 165 17 3292
imp 2909 89
= 8 127
imp 3295 89
all 3296
imp 3297 89
imp 3294 3298
spec 3299 1 591
= 296 6
imp 3301 89
all 3302
imp 3303 89
imp 2909 3304
spec 166 17 591
spec 3305 1 3306
mp 121 3307 591
subst 1500 184 5 3114 3308
mp 3077 591 3309
intro 3310
mp 2516 3300 3311
mp 1990 3293 3312
subst 3291 184 5 3114 3313
mp 3287 591 3314
intro 3315
gen 3316
mp 187 3100 3317
intro 3318
dne 3319
mp 3265 591 3320
intro 3321
= 8 234
imp 3323 89
all 3324
imp 3325 89
spec 97 6 591
subst 3326 0 1 643 3327
mp 3265 591 3328
intro 3329
mp 183 3322 3330
intro 3331
dne 3332
intro 3333
gen 3334
intro 3335
gen 3336
mp 3269 3283 3337
mp 198 3260 3338
intro 3339
= 184 0
imp 3341 89
= 6 184
imp 3343 89
all 3344
imp 3345 89
imp 3342 3346
imp 189 3347
all 3348
= 0 0
imp 3350 89
= 0 184
imp 3352 89
all 3353
imp 3354 89
imp 3351 3355
ind 189
mp 3350 591 624
intro 3358
dne 3359
intro 3360
mp 3356 3357 3361
= 184 184
spec 3344 1 591
refl 184
law 3365
mp 3363 3364 3366
intro 3367
intro 3368
intro 3369
gen 3370
mp 3349 3362 3371
mp 190 3340 3372
intro 3373
mp 177 3081 591
spec 110 1 591
spec 109 5 3376
subst 649 5 1 591 651
mp 640 3377 3378
mp 195 3375 3379
mp 3072 3073 3380
intro 3381
intro 3382
gen 3383
gen 3384
mp 181 3374 3385
intro 3386
nz 1
law 3388
+ 5 184
= 3390 3155
+ 1 6
= 3392 3153
= 6 0
imp 3393 3394
+ 1 159
= 3396 13
= 159 5
imp 3397 3398
all 3399
spec 46 184 591
spec 3400 0 3401
spec 3395 5 3402
+ 17 6
= 3404 1
+ 159 5
= 3406 1
= 1 3233
add0 5
law 3409
refl 3155
law 3411
subst 3408 3155 5 3410 3412
subst 3407 5 3155 3413 591
+ 51 13
= 1 3406
+ 51 17
+ 3417 5
= 3418 1
+ 51 18
= 3420 207
= 25 42
spec 15 5 591
spec 3422 1 3423
refl 3183
law 3425
subst 3421 8 13 3424 3426
+ 3417 1
+ 51 25
= 3428 3429
spec 3185 5 3186
spec 3430 1 3431
subst 3419 3183 3415 3427 3432
= 3406 13
spec 3422 51 3423
+ 17 51
= 1 3436
= 3436 1
s 3233
= 3439 184
refl 3156
law 3441
subst 3440 3155 5 3410 3442
addS 5 0
law 3444
subst 3438 3156 6 3443 3445
refl 3150
law 3447
subst 3437 3150 6 3446 3448
subst 2762 3150 3121 3435 3449
refl 7
law 3451
subst 3434 6 3121 3450 3452
subst 3407 3182 3415 3433 3453
subst 3416 7 3415 3454 3452
+ 5 207
+ 17 3121
= 3457 1
+ 17 207
= 3459 3429
+ 112 8
+ 5 113
= 3461 3462
all 3463
spec 34 5 591
spec 3464 51 3465
spec 3460 1 3466
subst 3458 3183 3415 3427 3467
= 3404 25
refl 3390
law 3470
subst 3469 184 207 3169 3471
subst 3405 3456 3415 3468 3472
subst 3405 3415 7 3455 3473
subst 3405 7 3155 3414 3474
mp 3391 3403 3475
mp 3341 3389 3476
mp 89 591 3477
intro 3478
gen 3479
mp 170 591 3480
intro 3481
dne 3482
intro 3483
gen 3484
mp 173 3387 3485
intro 3486
= 428 159
imp 3488 89
all 3489
imp 3490 89
spec 3489 1 591
+ 234 5
= 3493 184
= 1 135
refl 25
law 3496
subst 3495 25 5 591 3497
subst 649 5 25 3498 651
= 3493 1
+ 51 42
s 25
s 135
= 1 3503
= 3503 1
+ 42 51
+ 5 112
+ 3507 51
= 3508 1
+ 1 3417
= 3456 3183
spec 34 1 591
spec 33 51 3512
spec 3511 17 3513
+ 1 3436
+ 5 3192
= 3516 8
= 113 1969
spec 15 17 591
spec 3518 51 3519
refl 3515
law 3521
subst 3517 3436 3417 3520 3522
+ 3507 1
= 3524 3462
spec 23 1 591
spec 22 17 3526
spec 3525 51 3527
subst 3509 3515 3510 3523 3528
subst 3509 3510 3501 3514 3529
s 42
= 1 3508
+ 42 0
s 3533
+ 3507 0
s 3535
= 3536 184
add0 42
law 3538
refl 3534
law 3540
subst 3537 3533 42 3539 3541
addS 42 0
law 3543
subst 3509 3534 3531 3542 3544
refl 3506
law 3546
subst 3532 3506 3531 3545 3547
= 3503 184
spec 3518 1 3519
refl 3502
law 3551
subst 3549 25 42 3550 3552
subst 3505 3531 3506 3548 3553
subst 3505 3506 3501 3530 3554
subst 3504 3502 3501 3555 3552
+ 3175 5
= 3557 1
+ 51 135
= 3559 207
refl 3429
law 3561
subst 3560 25 42 3550 3562
= 3176 3124
spec 3185 17 3186
spec 3564 1 3565
subst 3558 3429 3501 3563 3566
= 3493 13
= 234 1
= 1 3192
= 3192 1
= 3198 184
refl 3439
law 3573
subst 3572 3233 17 3235 3574
addS 17 0
law 3576
subst 3571 3439 159 3575 3577
refl 3436
law 3579
subst 3570 3436 159 3578 3580
subst 3569 3436 3417 3520 3581
refl 160
law 3583
subst 3568 159 3417 3582 3584
subst 3500 3428 3501 3567 3585
subst 3500 3501 3502 3556 3586
subst 3494 25 5 3499 3587
mp 161 3492 3588
intro 3589
mp 3491 591 3590
intro 3591
gen 3592
mp 107 591 3593
intro 3594
dne 3595
intro 3596
gen 3597
gen 3598
mp 167 3487 3599
intro 3600
* 297 112
+ 3602 1
= 3603 146
imp 3604 89
all 3605
imp 3606 89
* 399 127
+ 3608 1
= 3609 3602
imp 3610 89
all 3611
imp 3612 89
* 5 112
+ 3614 1117
+ 3602 3615
= 3616 146
spec 3611 3615 591
* 17 127
+ 3619 64
+ 3608 3620
* 1 112
= 3621 3622
+ 297 5
+ 399 17
= 1 3625
refl 3624
law 3627
subst 3626 3624 127 591 3628
subst 1934 127 3624 3629 1936
* 3625 5
+ 3619 3631
+ 3608 3632
* 3625 1
= 3633 3634
= 1 3125
refl 113
law 3637
subst 3636 113 17 591 3638
subst 1124 17 113 3639 1126
= 3633 1
* 1 297
* 112 297
+ 3614 3643
+ 3642 3644
+ 64 3645
* 3624 113
* 3625 3125
= 1 3648
= 3648 1
+ 5 297
* 3651 1969
+ 17 399
+ 5 127
* 3653 3654
= 3655 1
+ 64 3614
+ 3642 3643
+ 3657 3658
* 5 17
+ 3660 3619
* 5 399
* 127 399
+ 3662 3663
+ 3661 3664
= 3665 1
+ 3614 3658
+ 64 3667
+ 3619 3664
+ 3660 3669
+ 3660 1
= 3670 3671
+ 3662 1
+ 3619 3673
+ 3619 1
+ 3662 3675
= 3674 3676
+ 3643 8
+ 3643 1
+ 5 3679
= 3678 3680
all 3681
spec 34 3614 591
spec 3682 3642 3683
spec 3677 3643 3684
refl 3668
law 3686
subst 3672 3667 3645 3685 3687
+ 3661 1
+ 3660 3675
= 3689 3690
* 17 112
+ 3692 5
+ 3693 1
+ 3692 8
= 3694 3695
all 3696
spec 23 64 591
spec 3697 3614 3698
spec 3691 3658 3699
subst 3666 3668 3646 3688 3700
* 5 1969
* 297 1969
+ 3702 3703
* 17 3654
* 399 3654
+ 3705 3706
= 3707 1
+ 3657 3703
+ 3661 3706
= 3710 3689
= 3706 1
* 297 1
+ 3713 3602
* 399 5
+ 3715 3608
= 3716 1
+ 3642 3602
+ 3662 3608
= 3719 3673
* 399 1
* 1 399
= 3721 3722
spec 66 297 591
spec 3723 112 3724
refl 3718
law 3726
subst 3720 3602 3643 3725 3727
+ 1 3608
= 3716 3729
spec 3723 1 3724
refl 3714
law 3732
subst 3730 3713 3642 3731 3733
subst 3717 3718 3658 3728 3734
* 399 8
+ 3715 3721
= 3736 3737
* 457 8
* 457 5
* 457 1
+ 3740 3741
= 3739 3742
all 3743
spec 74 297 591
spec 3744 1 3745
spec 3738 112 3746
subst 3712 3714 3658 3735 3747
refl 3709
law 3749
subst 3711 3703 3658 3748 3750
+ 1 3706
= 3707 3752
= 3705 1
+ 59 3614
+ 69 3619
+ 1 3619
= 3756 3757
* 1 17
= 70 3759
spec 66 5 591
spec 3760 1 3761
refl 3755
law 3763
subst 3758 59 64 3762 3764
* 112 8
+ 148 592
= 3766 3767
all 3768
spec 74 5 591
spec 3769 1 3770
spec 72 112 3771
subst 3754 3755 3657 3765 3772
refl 3704
law 3774
subst 3753 3702 3657 3773 3775
subst 3708 3709 3659 3751 3776
* 3653 1
+ 70 3721
= 3778 3779
* 135 1
+ 592 59
= 3781 3782
all 3783
spec 80 5 591
spec 3784 297 3785
spec 3780 1969 3786
subst 3656 3704 3659 3777 3787
subst 3656 3659 3646 3701 3788
* 3651 113
* 3653 3125
= 3791 3778
refl 3790
law 3793
subst 3792 113 1969 3130 3794
* 1 3125
= 3648 3796
+ 399 1
+ 1 399
= 3798 3799
spec 15 297 591
spec 3800 5 3801
refl 3647
law 3803
subst 3797 3624 3651 3802 3804
subst 3650 3790 3652 3795 3805
subst 3650 3652 3646 3789 3806
subst 3649 3647 3646 3807 3804
+ 3642 3614
+ 64 3809
+ 3643 3810
+ 3662 3619
+ 3660 3812
+ 3663 3813
= 3814 1
+ 3643 3809
+ 64 3816
+ 3663 3812
+ 3660 3818
= 3819 3671
= 3818 1
+ 3643 3614
+ 3642 3822
+ 3663 3619
+ 3662 3824
= 3825 3673
+ 3663 1
+ 1 3663
= 3827 3828
spec 15 3643 591
spec 3829 3614 3830
refl 3823
law 3832
subst 3826 3822 3644 3831 3833
+ 3663 3673
+ 3662 3827
= 3835 3836
* 297 457
+ 3838 8
+ 3838 1
+ 5 3840
= 3839 3841
all 3842
spec 34 3643 591
spec 3843 3642 3844
spec 3837 3614 3845
subst 3821 3823 3645 3834 3846
refl 3817
law 3848
subst 3820 3816 3645 3847 3849
+ 3663 3671
+ 3660 3827
= 3851 3852
spec 3843 64 3844
spec 3853 3809 3854
subst 3815 3817 3646 3850 3855
* 3624 1
+ 3614 3857
+ 3643 3858
+ 3663 3632
= 3860 3827
= 3632 1
+ 64 3642
+ 3614 3863
+ 3660 3662
+ 3619 3865
= 3866 1
+ 3614 3642
+ 64 3868
+ 3619 3662
+ 3660 3870
= 3871 3671
= 3675 3757
spec 15 3614 591
spec 3873 3642 3874
refl 3869
law 3876
subst 3872 3868 3809 3875 3877
+ 3619 3671
= 3879 3690
spec 3682 64 3683
spec 3880 3642 3881
subst 3867 3869 3810 3878 3882
= 3632 3675
= 3631 1
* 3651 1
* 3653 5
= 3887 1
+ 59 3713
+ 69 3715
= 3890 1
+ 64 3713
+ 3660 3715
= 3893 3671
refl 3892
law 3895
subst 3894 3713 3642 3731 3896
+ 1 3715
= 3890 3898
refl 3889
law 3900
subst 3899 59 64 3762 3901
subst 3891 3892 3863 3897 3902
spec 3780 1 3786
subst 3888 3889 3863 3903 3904
= 3631 64
refl 3857
law 3907
subst 3906 3624 3651 3802 3908
subst 3885 3886 3863 3905 3909
refl 3858
law 3911
subst 3884 3857 3863 3910 3912
subst 3862 3864 3810 3883 3913
refl 3859
law 3915
subst 3861 3858 3810 3914 3916
+ 1 3632
= 3633 3918
+ 3602 3858
refl 3920
law 3921
subst 3919 3602 3643 3725 3922
subst 3641 3859 3811 3917 3923
subst 3641 3811 3646 3856 3924
subst 3641 3646 3647 3808 3925
subst 3635 113 17 3640 3926
subst 3623 3624 127 3630 3927
mp 3617 3618 3928
intro 3929
mp 3613 591 3930
intro 3931
gen 3932
mp 116 591 3933
intro 3934
dne 3935
mp 3607 591 3936
intro 3937
gen 3938
mp 131 591 3939
intro 3940
dne 3941
intro 3942
intro 3943
gen 3944
gen 3945
gen 3946
gen 3947
mp 158 3601 3948
intro 3949
+ 297 112
+ 3951 1
= 3952 133
imp 3953 89
all 3954
imp 3955 89
+ 399 127
+ 3957 1
= 3958 3951
imp 3959 89
all 3960
imp 3961 89
+ 3951 8
= 3963 133
spec 3960 8 591
+ 3957 18
= 3966 1969
+ 3625 1
= 3966 3968
= 3966 1
+ 112 297
+ 5 3971
+ 1 3972
+ 3624 113
+ 3625 3125
= 1 3975
= 3975 1
+ 3651 1969
+ 3653 3654
= 3979 1
+ 1 3971
+ 5 3981
spec 3464 1 3465
spec 32 3971 3983
+ 297 1969
+ 5 3985
+ 399 3654
+ 17 3987
= 3988 25
= 3987 1
+ 1 3951
+ 5 3957
= 3992 8
spec 3800 112 3801
refl 3991
law 3995
subst 3993 3951 3971 3994 3996
+ 399 8
+ 5 3798
= 3998 3999
+ 457 8
+ 5 1473
= 4001 4002
all 4003
spec 34 297 591
spec 4004 1 4005
spec 4000 112 4006
subst 3990 3991 3981 3997 4007
refl 3986
law 4009
subst 3989 3985 3981 4008 4010
+ 3653 1
+ 17 3798
= 4012 4013
+ 135 1
= 4015 3461
all 4016
spec 23 5 591
spec 4017 297 4018
spec 4014 1969 4019
subst 3980 3986 3982 4011 4020
subst 3980 3982 3973 3984 4021
+ 3651 113
+ 3653 3125
= 4024 4012
refl 4023
law 4026
subst 4025 113 1969 3130 4027
+ 1 3125
= 3975 4029
refl 3974
law 4031
subst 4030 3624 3651 3802 4032
subst 3977 4023 3978 4028 4033
subst 3977 3978 3973 4022 4034
subst 3976 3974 3973 4035 4032
+ 3971 13
+ 127 399
+ 5 17
+ 4038 4039
= 4040 1
+ 1 3651
+ 112 4042
+ 5 3653
+ 127 4044
= 4045 1
+ 112 3651
+ 1 4047
+ 127 3653
+ 5 4049
= 4050 8
+ 127 25
+ 17 128
= 4052 4053
spec 3140 5 3141
spec 4054 297 4055
refl 4048
law 4057
subst 4051 4047 3972 4056 4058
+ 127 8
+ 5 128
= 4060 4061
spec 3140 1 3141
spec 4062 3651 4063
subst 4046 4048 3973 4059 4064
+ 297 13
+ 112 4066
+ 399 4039
+ 127 4068
= 4069 128
= 4068 1
+ 1 3624
+ 5 3625
= 4073 8
refl 4072
law 4075
subst 4074 3624 3651 3802 4076
spec 4000 5 4006
subst 4071 4072 4042 4077 4078
refl 4067
law 4080
subst 4070 4066 4042 4079 4081
+ 4038 1
+ 127 3798
= 4083 4084
+ 3624 1
= 4086 3137
all 4087
spec 23 112 591
spec 4088 297 4089
spec 4085 13 4090
subst 4041 4067 4043 4082 4091
subst 4041 4043 3973 4065 4092
+ 3971 8
+ 4038 18
= 4095 4083
refl 4094
law 4097
subst 4096 8 13 3424 4098
+ 1 18
= 3966 4100
refl 3963
law 4102
subst 4101 3951 3971 3994 4103
subst 3970 4094 4037 4099 4104
subst 3970 4037 3973 4093 4105
subst 3970 3973 3974 4036 4106
subst 3969 113 17 3640 4107
subst 3967 3624 127 3630 4108
mp 3964 3965 4109
intro 4110
mp 3962 591 4111
intro 4112
gen 4113
mp 116 591 4114
intro 4115
dne 4116
mp 3956 591 4117
intro 4118
gen 4119
mp 131 591 4120
intro 4121
dne 4122
intro 4123
intro 4124
gen 4125
gen 4126
gen 4127
gen 4128
mp 145 3950 4129
intro 4130
= 4060 17
spec 3043 8 591
+ 297 18
= 4134 1
= 4134 13
= 1 127
+ 297 17
= 1 4138
refl 3125
law 4140
subst 4139 3125 112 591 4141
refl 112
law 4143
subst 4137 112 3125 4142 4144
+ 1 3654
+ 3125 1
+ 4138 5
= 1 4148
= 4148 1
+ 3654 1
+ 17 297
+ 4152 5
= 4153 1
+ 5 1968
spec 32 127 3983
+ 17 3624
= 4157 25
= 2912 1973
spec 15 127 591
spec 4159 1 4160
refl 4061
law 4162
subst 4158 128 1968 4161 4163
+ 4152 1
+ 17 2912
= 4165 4166
spec 4017 127 4018
spec 4167 1 4168
subst 4154 4061 4155 4164 4169
subst 4154 4155 4146 4156 4170
= 4148 13
spec 4159 5 4160
refl 4147
law 4174
subst 4172 3125 3654 4173 4175
subst 4150 4151 4146 4171 4176
subst 4149 4147 4146 4177 4175
+ 127 13
+ 297 4039
= 4180 1
+ 5 4138
= 4182 8
refl 4029
law 4184
subst 4183 3125 3654 4173 4185
all 4000
spec 34 127 591
spec 4187 1 4188
spec 3139 5 4189
subst 4181 4029 4146 4186 4190
= 4134 2912
refl 4060
law 4193
subst 4192 8 13 3424 4194
subst 4135 4179 4146 4191 4195
subst 4135 4146 4147 4178 4196
subst 4136 3125 112 4145 4197
subst 4135 113 17 3640 4198
mp 4132 4133 4199
intro 4200
mp 3045 591 4201
intro 4202
gen 4203
mp 116 591 4204
intro 4205
dne 4206
mp 3000 591 4207
intro 4208
gen 4209
mp 116 591 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
mp 126 4131 4218
intro 4219
= 3155 1
spec 106 0 591
= 3233 1
subst 4223 5 1 591 3410
mp 4221 4222 4224
intro 4225
intro 4226
gen 4227
gen 4228
mp 111 4220 4229
intro 4230
= 3147 184
spec 100 51 591
= 1 6
subst 4234 184 207 3169 3366
subst 3152 207 184 4235 3149
mp 4232 4233 4236
intro 4237
gen 4238
mp 103 4231 4239
intro 4240
spec 95 1 591
spec 3 1 591
mp 3 4242 4243
intro 4244
gen 4245
mp 98 4241 4246
intro 4247
= 3153 1
spec 90 0 591
mp 4249 4250 3159
intro 4251
gen 4252
mp 93 4248 4253
intro 4254
* 69 184
* 5 184
* 17 4257
= 4256 4258
imp 84 4259
all 4260
* 59 0
* 1 0
* 5 4263
= 4262 4264
ind 84
* 69 0
= 4267 1
* 5 0
= 2949 70
= 1 4269
mul0 1
law 4272
refl 4263
law 4274
subst 4271 4263 0 4273 4275
refl 4269
law 4277
subst 4270 0 4263 4276 4278
= 1 2949
mul0 5
law 4281
subst 4280 4269 0 4282 4278
subst 615 4269 4264 4279 4283
mul0 59
law 4285
subst 4268 0 4264 4284 4286
mp 4265 4266 4287
* 112 17
* 4289 6
= 4290 1
+ 82 69
* 4289 5
+ 4293 4289
= 4294 1
+ 83 69
* 112 69
+ 4297 4289
= 4298 1
+ 59 5
* 17 4300
+ 69 17
* 112 4302
= 4303 592
* 17 6
= 1 4305
mulS 5 1
law 4307
refl 4257
law 4309
subst 4306 4257 4300 4308 4310
refl 4301
law 4312
subst 4304 4300 4257 4311 4313
= 1 4303
+ 69 1
* 112 4316
+ 4297 592
= 4317 4318
* 127 8
+ 862 1117
= 4320 4321
all 4322
spec 74 17 591
spec 4323 59 4324
spec 4319 5 4325
subst 4315 4301 4296 4326 4313
subst 4299 4301 4258 4314 4327
+ 1 4289
= 4294 4329
refl 4292
law 4331
subst 4330 82 83 591 4332
subst 4295 4296 4258 4328 4333
mulS 69 1
law 4335
subst 4291 4292 4258 4334 4336
intro 4337
gen 4338
mp 4261 4288 4339
gen 4340
gen 4341
mp 87 4255 4342
intro 4343
+ 112 17
* 4345 5
= 4346 1
* 1 18
* 5 4345
= 4349 1
+ 3759 64
+ 3614 3660
= 4352 1
+ 70 64
+ 148 3660
= 4355 2889
spec 66 1 591
spec 65 5 4357
refl 4354
law 4359
subst 4356 64 59 4358 4360
+ 1 3660
= 4352 4362
spec 65 17 4357
refl 4351
law 4365
subst 4363 3759 70 4364 4366
subst 4353 4354 77 4361 4367
* 5 113
+ 3614 59
= 4369 4370
spec 74 1 591
spec 73 17 4372
spec 4371 5 4373
subst 4350 4351 77 4368 4374
* 4345 1
* 1 4345
= 4376 4377
spec 66 18 591
spec 4378 1 4379
subst 4347 4348 77 4375 4380
gen 4381
gen 4382
gen 4383
mp 81 4344 4384
intro 4385
* 17 3390
* 17 184
+ 69 4388
= 4387 4389
imp 72 4390
all 4391
* 5 3153
+ 59 4269
= 4393 4394
ind 72
* 17 3155
= 4397 1
= 69 1
+ 59 0
+ 69 0
= 4401 4316
refl 4400
law 4403
subst 4402 0 4269 4283 4404
= 1 4401
add0 59
law 4407
subst 4406 4400 59 4408 4404
subst 4399 4400 4394 4405 4409
= 4397 70
refl 4393
law 4412
subst 4411 3153 1 3159 4413
subst 4398 59 4394 4410 4414
mp 4395 4396 4415
* 112 3404
= 4417 1
* 17 9
s 18
* 112 4420
= 4421 1
+ 68 17
* 112 18
+ 4424 112
= 4425 1
+ 71 17
+ 4289 148
+ 4428 112
= 4429 1
+ 70 17
+ 69 4431
+ 148 112
+ 4289 4433
+ 4289 1
= 4434 4435
* 112 6
= 1 4437
mulS 17 1
law 4439
refl 4388
law 4441
subst 4438 4388 4431 4440 4442
refl 4432
law 4444
subst 4436 4431 4388 4443 4445
+ 4428 1
+ 4289 2889
= 4447 4448
* 127 112
+ 4450 5
+ 4451 1
+ 4450 8
= 4452 4453
all 4454
spec 23 69 591
spec 4455 70 4456
spec 4449 17 4457
subst 4430 4432 4389 4446 4458
= 4425 1969
refl 4423
law 4461
subst 4460 68 71 591 4462
subst 4426 4427 4389 4459 4463
mulS 17 8
law 4465
subst 4422 4423 4389 4464 4466
= 4417 592
addS 5 1
law 4469
refl 4387
law 4471
subst 4468 3390 9 4470 4472
subst 4418 4419 4389 4467 4473
intro 4474
gen 4475
mp 4392 4416 4476
gen 4477
gen 4478
mp 75 4386 4479
intro 4480
= 4257 2547
imp 65 4482
all 4483
= 4263 48
ind 65
= 4269 1
* 0 5
= 1 4488
spec 49 1 591
refl 48
law 4491
subst 4489 48 0 4490 4492
subst 4487 0 48 4493 4273
mp 4485 4486 4494
= 4305 1
= 4302 1
+ 64 5
* 6 17
= 1 4499
spec 62 1 591
spec 61 5 4501
refl 2547
law 4503
subst 4500 2547 4498 4502 4504
= 4302 42
refl 4300
law 4507
subst 4506 59 64 591 4508
subst 4497 4498 2547 4505 4509
subst 4496 4300 2547 4510 4308
intro 4511
gen 4512
mp 4484 4495 4513
gen 4514
mp 67 4481 4515
intro 4516
* 6 184
+ 4257 184
= 4518 4519
imp 61 4520
all 4521
+ 4263 0
= 2687 4523
ind 61
= 2691 1
+ 4269 0
= 1 4527
add0 4263
law 4529
refl 4523
law 4531
subst 4528 4523 4263 4530 4532
subst 615 4263 4523 4533 4276
subst 4526 0 4523 4534 2695
mp 4524 4525 4535
* 159 6
= 4537 1
+ 405 159
= 4539 1
+ 60 6
+ 69 5
+ 4542 159
= 4543 1
+ 60 5
s 4545
+ 4542 17
s 4547
= 4548 1
+ 4300 1
s 4550
+ 4302 5
s 4552
= 4553 1
+ 4300 184
+ 4302 6
= 4556 3392
refl 4555
law 4558
subst 4557 4300 4257 4311 4559
= 1 4556
addS 4300 1
law 4562
subst 4561 4555 4551 4563 4559
subst 4554 4555 4519 4560 4564
= 4548 184
+ 4542 1
+ 4316 5
= 4567 4568
+ 4289 5
+ 4570 1
+ 4435 5
= 4571 4572
all 4573
spec 29 59 591
spec 4574 1 4575
spec 4569 5 4576
refl 4546
law 4578
subst 4566 4545 4550 4577 4579
subst 4549 4551 4519 4565 4580
addS 60 5
law 4582
subst 4544 4546 4519 4581 4583
= 4539 3396
subst 4585 58 60 591 2830
subst 4540 4541 4519 4584 4586
mulS 6 1
law 4588
subst 4538 2828 4519 4587 4589
intro 4590
gen 4591
mp 4522 4536 4592
gen 4593
mp 63 4517 4594
intro 4595
* 51 184
= 4597 184
imp 56 4598
all 4599
* 51 0
= 4601 0
ind 56
mul0 51
law 4604
mp 4602 4603 4605
* 51 6
= 4607 1
+ 55 51
+ 384 51
= 4610 1
+ 55 0
s 4612
+ 384 0
s 4614
= 4615 1
s 55
= 385 184
refl 4617
law 4619
subst 4618 55 1 591 4620
= 4615 184
add0 55
law 4623
refl 4613
law 4625
subst 4622 4612 55 4624 4626
subst 4616 4617 184 4621 4627
addS 55 0
law 4629
subst 4611 4613 184 4628 4630
mulS 51 1
law 4632
subst 4608 4609 184 4631 4633
intro 4634
gen 4635
mp 4600 4606 4636
mp 57 4596 4637
intro 4638
= 3004 1
+ 4263 1
+ 4269 5
= 4642 1
= 4642 13
refl 4641
law 4645
subst 4644 4263 0 4273 4646
subst 4643 2 1 4243 4647
mulS 1 0
law 4649
subst 4640 4641 1 4648 4650
gen 4651
mp 54 4639 4652
intro 4653
* 0 184
= 4655 0
imp 49 4656
all 4657
* 0 0
= 4659 0
ind 49
mul0 0
law 4662
mp 4660 4661 4663
* 0 6
= 4665 1
+ 48 0
+ 4488 0
= 4668 1
add0 48
law 4670
subst 4669 48 0 591 4671
mulS 0 1
law 4673
subst 4666 4667 0 4672 4674
intro 4675
gen 4676
mp 4658 4664 4677
mp 50 4654 4678
intro 4679
= 113 25
imp 4681 1965
= 128 8
= 127 5
imp 4683 4684
all 4685
spec 40 17 591
spec 4686 5 4687
spec 4682 1 4688
= 135 1
= 3507 1
spec 14 5 3148
subst 4691 13 8 4692 591
subst 4690 42 8 4693 3550
mp 36 4689 4694
intro 4695
gen 4696
gen 4697
gen 4698
mp 47 4680 4699
intro 4700
+ 17 184
= 4702 3390
imp 4703 37
imp 38 4704
all 4705
= 3155 3153
imp 4707 104
ind 38
subst 4223 3153 1 3159 591
subst 1806 3155 1 4710 3413
intro 4711
mp 4708 4709 4712
= 3502 9
inj 25 8
law 4715
+ 112 6
= 4717 1
subst 4718 3390 9 4470 591
= 1 4717
addS 17 1
law 4721
refl 4702
law 4723
subst 4720 4702 3502 4722 4724
subst 3505 4702 9 4719 4725
mp 4714 4716 4726
mp 36 591 4727
intro 4728
intro 4729
gen 4730
mp 4706 4713 4731
gen 4732
gen 4733
mp 41 4701 4734
intro 4735
+ 112 18
= 4737 1
+ 4345 5
= 4739 1
+ 4039 1
+ 17 112
+ 4742 1
+ 17 113
= 4743 4744
spec 4017 17 4018
spec 4745 1 4746
= 4739 13
spec 3518 5 3519
refl 19
law 4750
subst 4748 18 4039 4749 4751
subst 4740 4741 31 4747 4752
= 1 4739
+ 4345 1
+ 112 25
= 4755 4756
= 4147 4060
all 4758
spec 23 17 591
spec 4759 5 4760
spec 4757 1 4761
subst 4754 19 20 4762 4751
subst 4738 19 31 4753 4763
gen 4764
gen 4765
gen 4766
mp 35 4736 4767
intro 4768
+ 17 13
+ 135 17
= 1 4771
spec 4759 1 4760
spec 4016 5 4773
refl 26
law 4775
subst 4772 26 4770 4774 4776
= 4737 113
refl 20
law 4779
subst 4778 8 13 3424 4780
subst 4738 4770 26 4777 4781
subst 4740 20 26 4782 4762
gen 4783
gen 4784
gen 4785
mp 30 4769 4786
intro 4787
+ 18 184
+ 17 3390
= 4789 4790
imp 21 4791
all 4792
+ 8 0
+ 5 3153
= 4794 4795
ind 21
+ 18 0
= 4798 1
= 18 25
= 1 3155
refl 3153
law 4802
subst 4801 3153 1 3159 4803
refl 8
law 4805
subst 4800 1 3153 4804 4806
add0 8
law 4808
subst 4799 8 4795 4807 4809
mp 4796 4797 4810
+ 4345 6
= 4812 1
s 19
s 4739
= 4815 1
s 20
s 4737
= 4818 1
+ 17 9
+ 112 4420
= 4821 113
= 1 3404
subst 4823 3390 9 4470 3471
refl 4820
law 4825
subst 4822 9 3390 4824 4826
= 1 4821
addS 17 8
law 4829
subst 4828 4820 4817 4830 4826
subst 4819 4820 4790 4827 4831
= 4815 184
refl 4814
law 4834
subst 4833 19 20 591 4835
subst 4816 4817 4790 4832 4836
addS 18 1
law 4838
subst 4813 4814 4790 4837 4839
intro 4840
gen 4841
mp 4793 4811 4842
gen 4843
gen 4844
mp 24 4788 4845
intro 4846
+ 184 5
= 3390 4848
imp 14 4849
all 4850
= 3153 2
ind 14
+ 0 5
= 1 4854
refl 2
law 4856
subst 4855 2 1 4243 4857
subst 4221 1 2 4858 3159
mp 4852 4853 4859
= 4420 1
s 13
+ 6 17
= 1 4863
spec 11 1 591
spec 10 5 4865
refl 4848
law 4867
subst 4864 4848 4862 4866 4868
= 4420 184
refl 9
law 4871
subst 4870 8 13 591 4872
subst 4861 4862 4848 4869 4873
subst 3405 9 4848 4874 4470
intro 4875
gen 4876
mp 4851 4860 4877
gen 4878
mp 16 4847 4879
intro 4880
+ 6 184
s 3390
= 4882 4883
imp 10 4884
all 4885
+ 184 0
= 4887 3154
ind 10
+ 6 0
= 4890 1
subst 3343 1 3153 4804 3366
add0 184
law 4893
subst 4891 184 3154 4892 4894
mp 4888 4889 4895
+ 159 6
= 4897 1
s 7
s 3406
= 4900 1
s 9
s 4420
= 4903 184
refl 4902
law 4905
subst 4904 9 3390 4824 4906
= 4900 184
refl 4899
law 4909
subst 4908 7 9 591 4910
subst 4901 4902 4883 4907 4911
addS 6 1
law 4913
subst 4898 4899 4883 4912 4914
intro 4915
gen 4916
mp 4886 4896 4917
gen 4918
mp 12 4881 4919
intro 4920
+ 0 184
= 4922 184
imp 3 4923
all 4924
+ 0 0
= 4926 0
ind 3
add0 0
law 4929
mp 4927 4928 4930
+ 0 6
= 4932 1
s 2
s 4854
= 4935 184
refl 4934
law 4937
subst 4936 2 1 591 4938
addS 0 1
law 4940
subst 4933 4934 184 4939 4941
intro 4942
gen 4943
mp 4925 4931 4944
mp 4 4921 4945"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) :=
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
