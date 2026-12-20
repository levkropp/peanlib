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
  peanis_table% "v n1
* 0 0
v n0
+ 1 2
v n2
* 4 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 2
s 0
* 13 13
= 12 14
imp 15 7
all 16
imp 17 7
imp 18 7
imp 10 19
imp 20 7
= 2 0
imp 21 22
all 23
all 24"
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
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 1 0
imp 150 83
s 1
= 5 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 8 17
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 5
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
imp 163 93
imp 97 176
all 177
all 178
= 7 17
imp 180 83
all 181
imp 182 83
imp 159 183
all 184
all 185
imp 171 83
imp 187 163
all 188
all 189
* 17 17
+ 191 1
= 192 101
imp 193 83
all 194
imp 195 83
* 5 5
+ 197 1
= 198 101
imp 199 83
all 200
imp 201 83
s 101
+ 203 1
* 6 6
= 204 205
imp 206 83
all 207
imp 208 83
imp 209 83
imp 202 210
imp 211 83
imp 212 97
imp 196 213
all 214
all 215
all 216
* 135 135
= 204 218
imp 219 83
all 220
imp 221 83
imp 222 83
imp 196 223
imp 224 83
imp 212 93
imp 225 226
all 227
all 228
all 229
s 197
+ 231 1
= 232 205
imp 233 83
all 234
imp 235 83
all 236
= 198 197
imp 238 83
all 239
imp 240 83
imp 236 83
imp 241 242
imp 243 83
all 244
= 192 191
imp 246 83
all 247
imp 248 83
s 191
+ 250 1
= 251 218
imp 252 83
all 253
imp 254 83
imp 255 83
imp 249 256
imp 257 83
= 198 191
imp 259 83
all 260
imp 261 83
= 251 205
imp 263 83
all 264
imp 265 83
imp 266 83
imp 262 267
imp 268 83
* 101 101
= 192 270
imp 271 83
all 272
imp 273 83
s 270
+ 275 1
= 276 218
imp 277 83
all 278
imp 279 83
imp 280 83
imp 274 281
imp 282 83
= 198 270
imp 284 83
all 285
imp 286 83
= 276 205
imp 288 83
all 289
imp 290 83
imp 291 83
imp 287 292
imp 293 83
imp 294 93
imp 283 295
* 116 116
= 192 297
imp 298 83
all 299
imp 300 83
s 297
+ 302 1
= 303 218
imp 304 83
all 305
imp 306 83
imp 307 83
imp 301 308
imp 309 83
= 198 297
imp 311 83
all 312
imp 313 83
= 303 205
imp 315 83
all 316
imp 317 83
imp 318 83
imp 314 319
imp 320 83
imp 321 93
imp 310 322
all 323
hyp
spec 229 197 325
spec 324 1 326
spec 296 5 327
mp 269 328 325
spec 244 5 325
mp 258 329 330
intro 331
gen 332
gen 333
intro 334
* 1 1
spec 86 336 325
mp 241 325 337
spec 236 1 325
mp 236 338 339
intro 340
gen 341
mp 245 335 342
intro 343
s 336
+ 1 1
+ 345 346
* 152 152
= 347 348
spec 234 346 325
+ 5 5
+ 231 351
= 352 1
+ 1 336
+ 1 354
+ 51 355
= 1 205
= 205 1
+ 51 1
* 359 359
+ 51 5
* 361 361
= 362 1
+ 359 354
+ 361 1
+ 51 8
= 365 366
all 367
spec 23 51 325
spec 368 1 369
spec 367 354 370
* 51 359
* 1 359
+ 372 373
* 51 361
* 5 361
+ 375 376
= 377 1
+ 359 373
+ 361 376
= 380 365
= 376 1
+ 52 336
* 5 51
+ 384 197
+ 1 197
= 385 386
spec 53 1 325
refl 383
law 389
subst 387 52 1 388 390
* 5 359
+ 384 59
= 392 393
spec 74 1 325
spec 73 51 395
spec 394 1 396
subst 382 383 354 391 397
refl 379
law 399
subst 381 373 354 398 400
+ 1 376
= 377 402
= 375 1
* 51 51
+ 405 55
* 51 5
+ 405 407
= 408 1
+ 51 55
+ 51 407
= 411 359
spec 56 1 325
refl 410
law 414
subst 412 55 1 413 415
+ 1 407
= 408 417
spec 56 51 325
refl 406
law 420
subst 418 405 51 419 421
subst 409 410 359 416 422
= 372 406
* 51 8
+ 407 55
= 425 426
all 427
spec 74 51 325
spec 428 51 429
spec 424 1 430
subst 404 406 359 423 431
refl 374
law 433
subst 403 372 359 432 434
subst 378 379 364 401 435
* 361 1
+ 55 59
= 437 438
all 439
spec 80 51 325
spec 440 1 441
spec 439 359 442
subst 363 374 364 436 443
subst 363 364 356 371 444
* 359 152
* 361 6
= 447 437
= 6 1
+ 1 51
spec 15 1 325
spec 14 51 451
+ 5 51
= 1 453
= 453 1
+ 1 0
s 456
+ 5 0
s 458
= 459 152
add0 1
law 461
refl 457
law 463
subst 460 456 1 462 464
addS 1 0
law 466
subst 455 457 152 465 467
refl 450
law 469
subst 454 450 152 468 470
subst 449 450 359 452 471
refl 446
law 473
subst 448 152 359 472 474
* 1 6
= 205 476
refl 348
law 478
subst 477 152 359 472 479
subst 358 446 360 475 480
subst 358 360 356 445 481
subst 357 348 356 482 479
+ 51 336
+ 484 346
+ 51 197
+ 486 351
= 487 1
+ 336 346
+ 51 489
+ 197 351
+ 51 491
= 492 359
= 491 1
+ 336 1
+ 1 495
+ 197 5
+ 5 497
= 498 8
= 198 386
spec 15 336 325
spec 500 1 501
refl 496
law 503
subst 499 495 354 502 504
+ 197 8
+ 5 198
= 506 507
+ 191 8
+ 5 192
= 509 510
all 511
spec 34 336 325
spec 512 1 513
spec 508 1 514
subst 494 496 355 505 515
refl 490
law 517
subst 493 489 355 516 518
+ 486 1
+ 51 198
= 520 521
spec 368 336 369
spec 522 346 523
subst 488 490 356 519 524
+ 1 351
= 352 526
= 231 1
+ 336 51
spec 500 51 501
+ 197 51
= 1 531
= 531 1
+ 336 0
s 534
+ 197 0
s 536
= 537 152
add0 336
law 539
refl 535
law 541
subst 538 534 336 540 542
addS 336 0
law 544
subst 533 535 345 543 545
refl 529
law 547
subst 532 529 345 546 548
subst 528 529 484 530 549
refl 347
law 551
subst 527 345 484 550 552
subst 353 485 356 525 553
subst 353 356 348 483 554
mp 349 350 555
intro 556
gen 557
mp 237 344 558
intro 559
= 8 101
imp 561 83
all 562
imp 563 83
= 17 1
imp 564 565
imp 110 566
spec 178 5 325
spec 567 1 568
+ 270 1
= 570 116
imp 571 83
all 572
imp 573 83
= 198 116
imp 575 83
all 576
imp 577 83
s 116
+ 579 1
= 580 205
imp 581 83
all 582
imp 583 83
imp 584 83
imp 578 585
imp 586 83
imp 587 110
imp 574 588
v n5
= 192 590
imp 591 83
all 592
imp 593 83
= 198 590
imp 595 83
all 596
imp 597 83
s 590
+ 599 1
= 600 205
imp 601 83
all 602
imp 603 83
imp 604 83
imp 598 605
imp 606 83
imp 607 97
imp 594 608
all 609
spec 216 17 325
spec 610 5 611
spec 589 1 612
mp 196 325 325
intro 614
intro 615
mp 224 325 616
intro 617
dne 618
mp 196 613 619
mp 212 620 325
mp 97 569 621
= 192 116
imp 623 83
all 624
imp 625 83
imp 587 97
imp 626 627
spec 610 1 611
spec 628 5 629
mp 202 325 325
intro 631
intro 632
mp 211 325 633
intro 634
dne 635
mp 202 630 636
mp 225 637 325
mp 163 622 638
intro 639
intro 640
gen 641
gen 642
gen 643
mp 230 560 644
intro 645
imp 183 83
spec 189 1 325
spec 188 5 648
= 204 101
imp 650 83
all 651
imp 652 83
spec 148 17 325
+ 205 1
= 655 101
imp 656 83
all 657
imp 658 83
= 580 218
imp 660 83
all 661
imp 662 83
+ 218 1
= 664 5
imp 665 83
all 666
imp 667 83
= 580 5
imp 669 83
all 670
imp 671 83
imp 668 672
imp 663 673
= 600 17
imp 675 83
all 676
imp 677 83
= 600 5
imp 679 83
all 680
imp 681 83
imp 97 682
imp 678 683
all 684
spec 114 135 325
spec 685 348 686
spec 674 17 687
mp 209 325 325
intro 689
intro 690
mp 211 325 691
intro 692
dne 693
mp 209 688 694
= 655 191
imp 696 83
all 697
imp 698 83
= 664 270
imp 700 83
all 701
imp 702 83
= 570 5
imp 704 83
all 705
imp 706 83
imp 707 668
imp 703 708
* 203 203
+ 710 1
= 711 17
imp 712 83
all 713
imp 714 83
= 711 5
imp 716 83
all 717
imp 718 83
imp 97 719
imp 715 720
all 721
spec 114 348 325
spec 722 197 723
spec 709 17 724
= 136 101
imp 726 83
all 727
imp 728 83
= 664 124
imp 730 83
all 731
imp 732 83
imp 171 733
imp 729 734
= 204 116
imp 736 83
all 737
imp 738 83
* 203 17
+ 740 1
* 116 5
= 741 742
imp 743 83
all 744
imp 745 83
imp 97 746
imp 739 747
all 748
= 580 101
imp 750 83
all 751
imp 752 83
* 579 17
+ 754 1
= 755 124
imp 756 83
all 757
imp 758 83
imp 97 759
imp 753 760
all 761
all 762
spec 133 152 325
spec 763 5 764
spec 749 152 765
spec 735 5 766
mp 183 767 325
mp 183 768 325
mp 699 725 769
mp 196 770 325
mp 659 695 771
mp 653 654 772
intro 773
mp 647 649 774
intro 775
intro 776
gen 777
gen 778
gen 779
mp 217 646 780
intro 781
imp 163 83
spec 185 1 325
spec 184 5 784
mp 783 785 325
mp 171 325 786
intro 787
dne 788
intro 789
gen 790
gen 791
mp 190 782 792
intro 793
= 1 5
imp 795 83
spec 174 1 325
spec 173 5 797
imp 110 83
imp 799 564
spec 165 5 325
spec 800 1 801
mp 159 802 325
mp 163 798 803
imp 565 110
spec 99 5 325
spec 805 1 806
refl 1
law 808
subst 795 1 5 325 809
mp 93 807 810
mp 97 325 811
intro 812
mp 796 804 813
intro 814
gen 815
gen 816
mp 186 794 817
intro 818
= 136 17
imp 820 83
all 821
imp 822 83
spec 148 5 325
= 204 17
imp 825 83
all 826
imp 827 83
= 204 5
imp 829 83
all 830
imp 831 83
imp 97 832
imp 828 833
= 580 17
imp 835 83
all 836
imp 837 83
imp 97 672
imp 838 839
all 840
spec 114 6 325
spec 841 1 842
spec 834 5 843
imp 565 83
imp 845 832
imp 110 846
spec 174 5 325
spec 847 1 848
mp 97 849 325
mp 167 850 325
mp 171 844 851
mp 163 852 325
mp 823 824 853
intro 854
dne 855
intro 856
intro 857
gen 858
gen 859
mp 179 819 860
intro 861
spec 157 1 325
mp 151 863 325
spec 751 1 325
+ 579 5
= 866 1
+ 101 5
= 1 101
+ 116 17
= 1 870
refl 868
law 872
subst 871 868 17 325 873
refl 17
law 875
subst 869 17 868 874 876
= 866 117
= 1 17
refl 5
law 880
subst 879 5 152 325 881
+ 1 101
+ 51 883
+ 101 152
+ 116 6
= 1 886
= 886 1
+ 101 359
+ 116 361
= 890 1
+ 51 102
+ 116 5
+ 51 893
= 894 359
+ 1 116
= 117 896
spec 15 101 325
spec 897 1 898
refl 892
law 900
subst 895 102 883 899 901
+ 116 359
+ 51 117
= 903 904
+ 590 8
+ 590 1
+ 5 907
= 906 908
all 909
spec 34 101 325
spec 910 51 911
spec 905 1 912
subst 891 892 884 902 913
= 886 117
refl 885
law 916
subst 915 152 359 472 917
subst 888 889 884 914 918
subst 887 885 884 919 917
+ 51 101
+ 921 1
+ 51 116
+ 923 5
= 924 1
+ 923 1
= 926 904
spec 368 101 369
spec 927 1 928
subst 925 892 884 902 929
= 866 13
= 579 1
+ 101 51
spec 897 51 898
+ 116 51
= 1 935
= 935 1
+ 101 0
s 938
+ 116 0
s 940
= 941 152
add0 101
law 943
refl 939
law 945
subst 942 938 101 944 946
addS 101 0
law 948
subst 937 939 203 947 949
refl 933
law 951
subst 936 933 203 950 952
subst 932 933 921 934 953
refl 204
law 955
subst 931 203 921 954 956
subst 867 922 884 930 957
subst 867 884 885 920 958
subst 878 152 5 882 959
subst 867 868 17 877 960
mp 825 865 961
intro 962
mp 753 325 963
intro 964
gen 965
mp 155 864 966
intro 967
dne 968
mp 828 325 969
intro 970
= 101 1
= 101 102
subst 795 1 0 325 809
= 1 938
+ 17 0
add0 17
law 977
refl 976
law 979
subst 975 976 17 978 980
subst 973 0 1 974 981
subst 972 25 5 325 982
mp 37 325 983
intro 984
dne 985
mp 828 325 986
intro 987
mp 151 971 988
intro 989
dne 990
mp 828 325 991
intro 992
gen 993
mp 96 325 994
intro 995
dne 996
intro 997
intro 998
gen 999
gen 1000
mp 175 862 1001
intro 1002
= 8 135
imp 1004 83
all 1005
imp 1006 83
imp 187 1007
all 1008
imp 165 1009
all 1010
imp 91 83
= 8 0
imp 1013 83
all 1014
imp 1015 83
imp 1012 1016
all 1017
ind 165
spec 91 1 325
mp 91 325 1020
intro 1021
dne 1022
intro 1023
gen 1024
mp 1018 1019 1025
= 25 203
imp 1027 83
all 1028
imp 1029 83
= 8 579
imp 1031 83
all 1032
imp 1033 83
spec 142 1 325
spec 141 17 1035
= 117 5
imp 1037 83
all 1038
imp 1039 83
imp 1040 83
= 8 116
imp 1042 83
all 1043
imp 1044 83
imp 1041 1045
spec 1046 1 325
= 580 6
imp 1048 83
all 1049
imp 1050 83
imp 1040 1051
spec 142 17 325
spec 1052 1 1053
mp 110 1054 325
subst 672 152 5 882 1055
mp 828 325 1056
intro 1057
mp 799 1047 1058
mp 564 1036 1059
subst 1034 152 5 882 1060
mp 1030 325 1061
intro 1062
gen 1063
mp 155 864 1064
intro 1065
dne 1066
mp 1007 325 1067
intro 1068
= 8 203
imp 1070 83
all 1071
imp 1072 83
spec 91 6 325
subst 1073 0 1 974 1074
mp 1007 325 1075
intro 1076
mp 151 1069 1077
intro 1078
dne 1079
intro 1080
gen 1081
intro 1082
gen 1083
mp 1011 1026 1084
mp 166 1003 1085
intro 1086
= 152 0
imp 1088 83
= 6 152
imp 1090 83
all 1091
imp 1092 83
imp 1089 1093
imp 157 1094
all 1095
= 0 0
imp 1097 83
= 0 152
imp 1099 83
all 1100
imp 1101 83
imp 1098 1102
ind 157
refl 0
law 1105
mp 1097 325 1106
intro 1107
dne 1108
intro 1109
mp 1103 1104 1110
= 152 152
spec 1091 1 325
refl 152
law 1114
mp 1112 1113 1115
intro 1116
intro 1117
intro 1118
gen 1119
mp 1096 1111 1120
mp 158 1087 1121
intro 1122
nz 1
law 1124
+ 5 152
= 1126 458
+ 1 6
= 1128 456
= 6 0
imp 1129 1130
+ 1 135
= 1132 13
= 135 5
imp 1133 1134
all 1135
spec 46 152 325
spec 1136 0 1137
spec 1131 5 1138
+ 17 6
= 1140 1
+ 135 5
= 1142 1
= 1 976
add0 5
law 1145
refl 458
law 1147
subst 1144 458 5 1146 1148
subst 1143 5 458 1149 325
+ 51 13
= 1 1142
+ 51 17
+ 1153 5
= 1154 1
+ 51 18
= 1156 359
= 25 42
spec 15 5 325
spec 1158 1 1159
refl 366
law 1161
subst 1157 8 13 1160 1162
+ 1153 1
+ 51 25
= 1164 1165
spec 368 5 369
spec 1166 1 1167
subst 1155 366 1151 1163 1168
= 1142 13
= 135 1
spec 1158 51 1159
+ 17 51
= 1 1173
= 1173 1
s 976
= 1176 152
refl 459
law 1178
subst 1177 458 5 1146 1179
addS 5 0
law 1181
subst 1175 459 6 1180 1182
refl 453
law 1184
subst 1174 453 6 1183 1185
subst 1171 453 361 1172 1186
refl 7
law 1188
subst 1170 6 361 1187 1189
subst 1143 365 1151 1169 1190
subst 1152 7 1151 1191 1189
+ 5 359
+ 17 361
= 1194 1
+ 17 359
= 1196 1165
+ 101 8
+ 5 102
= 1198 1199
all 1200
spec 34 5 325
spec 1201 51 1202
spec 1197 1 1203
subst 1195 366 1151 1163 1204
= 1140 25
refl 1126
law 1207
subst 1206 152 359 472 1208
subst 1141 1193 1151 1205 1209
subst 1141 1151 7 1192 1210
subst 1141 7 458 1150 1211
mp 1127 1139 1212
mp 1088 1125 1213
mp 83 325 1214
intro 1215
gen 1216
mp 146 325 1217
intro 1218
dne 1219
intro 1220
gen 1221
mp 149 1123 1222
intro 1223
= 204 135
imp 1225 83
all 1226
imp 1227 83
spec 1226 1 325
+ 203 5
= 1230 152
= 1 868
refl 25
law 1233
subst 1232 25 5 325 1234
subst 879 5 25 1235 881
= 1230 1
+ 51 42
s 25
s 868
= 1 1240
= 1240 1
+ 42 51
+ 5 101
+ 1244 51
= 1245 1
+ 1 1153
= 1193 366
spec 34 1 325
spec 33 51 1249
spec 1248 17 1250
+ 1 1173
+ 5 933
= 1253 8
= 102 883
spec 15 17 325
spec 1255 51 1256
refl 1252
law 1258
subst 1254 1173 1153 1257 1259
+ 1244 1
= 1261 1199
spec 23 1 325
spec 22 17 1263
spec 1262 51 1264
subst 1246 1252 1247 1260 1265
subst 1246 1247 1238 1251 1266
s 42
= 1 1245
+ 42 0
s 1270
+ 1244 0
s 1272
= 1273 152
add0 42
law 1275
refl 1271
law 1277
subst 1274 1270 42 1276 1278
addS 42 0
law 1280
subst 1246 1271 1268 1279 1281
refl 1243
law 1283
subst 1269 1243 1268 1282 1284
= 1240 152
spec 1255 1 1256
refl 1239
law 1288
subst 1286 25 42 1287 1289
subst 1242 1268 1243 1285 1290
subst 1242 1243 1238 1267 1291
subst 1241 1239 1238 1292 1289
+ 921 5
= 1294 1
+ 51 868
= 1296 359
refl 1165
law 1298
subst 1297 25 42 1287 1299
= 922 892
spec 368 17 369
spec 1301 1 1302
subst 1295 1165 1238 1300 1303
= 1230 13
= 203 1
= 1 933
= 933 1
= 939 152
refl 1176
law 1310
subst 1309 976 17 978 1311
addS 17 0
law 1313
subst 1308 1176 135 1312 1314
refl 1173
law 1316
subst 1307 1173 135 1315 1317
subst 1306 1173 1153 1257 1318
refl 136
law 1320
subst 1305 135 1153 1319 1321
subst 1237 1164 1238 1304 1322
subst 1237 1238 1239 1293 1323
subst 1231 25 5 1236 1324
mp 137 1229 1325
intro 1326
mp 1228 325 1327
intro 1328
gen 1329
mp 96 325 1330
intro 1331
dne 1332
intro 1333
gen 1334
gen 1335
mp 143 1224 1336
intro 1337
* 590 101
+ 1339 1
= 1340 122
imp 1341 83
all 1342
imp 1343 83
v n6
* 1345 116
+ 1346 1
= 1347 1339
imp 1348 83
all 1349
imp 1350 83
* 5 101
* 116 1
+ 1352 1353
+ 1339 1354
= 1355 122
spec 1349 1354 325
* 17 116
+ 1358 64
+ 1346 1359
* 1 101
= 1360 1361
+ 590 5
= 1 590
+ 1345 17
= 1 1365
refl 1363
law 1367
subst 1366 1363 116 325 1368
refl 116
law 1370
subst 1364 116 1363 1369 1371
* 1365 5
+ 1358 1373
+ 1346 1374
* 1365 1
= 1375 1376
= 1 893
refl 102
law 1379
subst 1378 102 17 325 1380
subst 869 17 102 1381 876
= 1375 1
* 1 590
* 101 590
+ 1352 1385
+ 1384 1386
+ 64 1387
* 1363 102
* 1365 893
= 1 1390
= 1390 1
+ 5 590
* 1393 883
+ 17 1345
+ 5 116
* 1395 1396
= 1397 1
+ 64 1352
+ 1384 1385
+ 1399 1400
* 5 17
+ 1402 1358
* 5 1345
* 116 1345
+ 1404 1405
+ 1403 1406
= 1407 1
+ 1352 1400
+ 64 1409
+ 1358 1406
+ 1402 1411
+ 1402 1
= 1412 1413
+ 1404 1
+ 1358 1415
+ 1358 1
+ 1404 1417
= 1416 1418
+ 1385 8
+ 1385 1
+ 5 1421
= 1420 1422
all 1423
spec 34 1352 325
spec 1424 1384 1425
spec 1419 1385 1426
refl 1410
law 1428
subst 1414 1409 1387 1427 1429
+ 1403 1
+ 1402 1417
= 1431 1432
* 17 101
+ 1434 5
+ 1435 1
+ 1434 8
= 1436 1437
all 1438
spec 23 64 325
spec 1439 1352 1440
spec 1433 1400 1441
subst 1408 1410 1388 1430 1442
* 5 883
* 590 883
+ 1444 1445
* 17 1396
* 1345 1396
+ 1447 1448
= 1449 1
+ 1399 1445
+ 1403 1448
= 1452 1431
= 1448 1
* 590 1
+ 1455 1339
* 1345 5
+ 1457 1346
= 1458 1
+ 1384 1339
+ 1404 1346
= 1461 1415
* 1345 1
* 1 1345
= 1463 1464
spec 66 590 325
spec 1465 101 1466
refl 1460
law 1468
subst 1462 1339 1385 1467 1469
+ 1 1346
= 1458 1471
spec 1465 1 1466
refl 1456
law 1474
subst 1472 1455 1384 1473 1475
subst 1459 1460 1400 1470 1476
* 1345 8
+ 1457 1463
= 1478 1479
v n7
* 1481 8
* 1481 5
* 1481 1
+ 1483 1484
= 1482 1485
all 1486
spec 74 590 325
spec 1487 1 1488
spec 1480 101 1489
subst 1454 1456 1400 1477 1490
refl 1451
law 1492
subst 1453 1445 1400 1491 1493
+ 1 1448
= 1449 1495
= 1447 1
+ 59 1352
+ 69 1358
+ 1 1358
= 1499 1500
* 1 17
= 70 1502
spec 66 5 325
spec 1503 1 1504
refl 1498
law 1506
subst 1501 59 64 1505 1507
* 101 8
* 101 1
+ 124 1510
= 1509 1511
all 1512
spec 74 5 325
spec 1513 1 1514
spec 72 101 1515
subst 1497 1498 1399 1508 1516
refl 1446
law 1518
subst 1496 1444 1399 1517 1519
subst 1450 1451 1401 1494 1520
* 1395 1
+ 70 1463
= 1522 1523
* 868 1
+ 1510 59
= 1525 1526
all 1527
spec 80 5 325
spec 1528 590 1529
spec 1524 883 1530
subst 1398 1446 1401 1521 1531
subst 1398 1401 1388 1443 1532
* 1393 102
* 1395 893
= 1535 1522
refl 1534
law 1537
subst 1536 102 883 899 1538
* 1 893
= 1390 1540
+ 1345 1
+ 1 1345
= 1542 1543
spec 15 590 325
spec 1544 5 1545
refl 1389
law 1547
subst 1541 1363 1393 1546 1548
subst 1392 1534 1394 1539 1549
subst 1392 1394 1388 1533 1550
subst 1391 1389 1388 1551 1548
+ 1384 1352
+ 64 1553
+ 1385 1554
+ 1404 1358
+ 1402 1556
+ 1405 1557
= 1558 1
+ 1385 1553
+ 64 1560
+ 1405 1556
+ 1402 1562
= 1563 1413
= 1562 1
+ 1385 1352
+ 1384 1566
+ 1405 1358
+ 1404 1568
= 1569 1415
+ 1405 1
+ 1 1405
= 1571 1572
spec 15 1385 325
spec 1573 1352 1574
refl 1567
law 1576
subst 1570 1566 1386 1575 1577
+ 1405 1415
+ 1404 1571
= 1579 1580
* 590 1481
+ 1582 8
+ 1582 1
+ 5 1584
= 1583 1585
all 1586
spec 34 1385 325
spec 1587 1384 1588
spec 1581 1352 1589
subst 1565 1567 1387 1578 1590
refl 1561
law 1592
subst 1564 1560 1387 1591 1593
+ 1405 1413
+ 1402 1571
= 1595 1596
spec 1587 64 1588
spec 1597 1553 1598
subst 1559 1561 1388 1594 1599
* 1363 1
+ 1352 1601
+ 1385 1602
+ 1405 1374
= 1604 1571
= 1374 1
+ 64 1384
+ 1352 1607
+ 1402 1404
+ 1358 1609
= 1610 1
+ 1352 1384
+ 64 1612
+ 1358 1404
+ 1402 1614
= 1615 1413
= 1417 1500
spec 15 1352 325
spec 1617 1384 1618
refl 1613
law 1620
subst 1616 1612 1553 1619 1621
+ 1358 1413
= 1623 1432
spec 1424 64 1425
spec 1624 1384 1625
subst 1611 1613 1554 1622 1626
= 1374 1417
= 1373 1
* 1393 1
* 1395 5
= 1631 1
+ 59 1455
+ 69 1457
= 1634 1
+ 64 1455
+ 1402 1457
= 1637 1413
refl 1636
law 1639
subst 1638 1455 1384 1473 1640
+ 1 1457
= 1634 1642
refl 1633
law 1644
subst 1643 59 64 1505 1645
subst 1635 1636 1607 1641 1646
spec 1524 1 1530
subst 1632 1633 1607 1647 1648
= 1373 64
refl 1601
law 1651
subst 1650 1363 1393 1546 1652
subst 1629 1630 1607 1649 1653
refl 1602
law 1655
subst 1628 1601 1607 1654 1656
subst 1606 1608 1554 1627 1657
refl 1603
law 1659
subst 1605 1602 1554 1658 1660
+ 1 1374
= 1375 1662
+ 1339 1602
refl 1664
law 1665
subst 1663 1339 1385 1467 1666
subst 1383 1603 1555 1661 1667
subst 1383 1555 1388 1600 1668
subst 1383 1388 1389 1552 1669
subst 1377 102 17 1382 1670
subst 1362 1363 116 1372 1671
mp 1356 1357 1672
intro 1673
mp 1351 325 1674
intro 1675
gen 1676
mp 105 325 1677
intro 1678
dne 1679
mp 1344 325 1680
intro 1681
gen 1682
mp 120 325 1683
intro 1684
dne 1685
intro 1686
intro 1687
gen 1688
gen 1689
gen 1690
gen 1691
mp 134 1338 1692
intro 1693
= 117 17
imp 1695 83
all 1696
imp 1697 83
= 907 101
imp 1699 83
all 1700
imp 1701 83
+ 116 8
= 1703 17
spec 1700 8 325
+ 590 18
= 1706 1
= 1706 13
= 1 116
+ 590 17
= 1 1710
refl 893
law 1712
subst 1711 893 101 325 1713
refl 101
law 1715
subst 1709 101 893 1714 1716
+ 1 1396
+ 893 1
+ 1710 5
= 1 1720
= 1720 1
+ 1396 1
+ 17 590
+ 1724 5
= 1725 1
+ 5 896
spec 1201 1 1202
spec 32 116 1728
+ 5 117
+ 17 1363
= 1731 25
+ 1 590
= 907 1733
spec 15 116 325
spec 1734 1 1735
refl 1730
law 1737
subst 1732 117 896 1736 1738
+ 1724 1
+ 17 907
= 1740 1741
+ 868 1
= 1743 1198
all 1744
spec 23 5 325
spec 1745 116 1746
spec 1742 1 1747
subst 1726 1730 1727 1739 1748
subst 1726 1727 1718 1729 1749
= 1720 13
spec 1734 5 1735
refl 1719
law 1753
subst 1751 893 1396 1752 1754
subst 1722 1723 1718 1750 1755
subst 1721 1719 1718 1756 1754
+ 116 13
+ 5 17
+ 590 1759
= 1760 1
+ 1 893
+ 5 1710
= 1763 8
refl 1762
law 1765
subst 1764 893 1396 1752 1766
+ 1345 8
+ 5 1542
= 1768 1769
all 1770
spec 34 116 325
spec 1771 1 1772
spec 909 5 1773
subst 1761 1762 1718 1767 1774
= 1706 907
refl 1703
law 1777
subst 1776 8 13 1160 1778
subst 1707 1758 1718 1775 1779
subst 1707 1718 1719 1757 1780
subst 1708 893 101 1717 1781
subst 1707 102 17 1382 1782
mp 1704 1705 1783
intro 1784
mp 1702 325 1785
intro 1786
gen 1787
mp 105 325 1788
intro 1789
dne 1790
mp 1698 325 1791
intro 1792
gen 1793
mp 105 325 1794
intro 1795
dne 1796
intro 1797
intro 1798
gen 1799
gen 1800
gen 1801
mp 115 1694 1802
intro 1803
= 458 1
spec 95 0 325
= 976 1
subst 1807 5 1 325 1146
mp 1805 1806 1808
intro 1809
intro 1810
gen 1811
gen 1812
mp 100 1804 1813
intro 1814
spec 89 1 325
spec 3 1 325
mp 3 1816 1817
intro 1818
gen 1819
mp 92 1815 1820
intro 1821
= 456 1
spec 84 0 325
mp 1823 1824 462
intro 1825
gen 1826
mp 87 1822 1827
intro 1828
+ 101 17
* 1830 5
= 1831 1
* 1 18
* 5 1830
= 1834 1
+ 1502 64
+ 1352 1402
= 1837 1
+ 70 64
+ 124 1402
+ 124 1
= 1840 1841
spec 66 1 325
spec 65 5 1843
refl 1839
law 1845
subst 1842 64 59 1844 1846
+ 1 1402
= 1837 1848
spec 65 17 1843
refl 1836
law 1851
subst 1849 1502 70 1850 1852
subst 1838 1839 77 1847 1853
* 5 102
+ 1352 59
= 1855 1856
spec 73 17 395
spec 1857 5 1858
subst 1835 1836 77 1854 1859
* 1830 1
* 1 1830
= 1861 1862
spec 66 18 325
spec 1863 1 1864
subst 1832 1833 77 1860 1865
gen 1866
gen 1867
gen 1868
mp 81 1829 1869
intro 1870
* 17 1126
* 17 152
+ 69 1873
= 1872 1874
imp 72 1875
all 1876
* 5 456
* 5 0
+ 59 1879
= 1878 1880
ind 72
* 17 458
= 1883 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1887 1888
* 17 0
= 1 1890
mul0 5
law 1892
refl 1879
law 1894
subst 1891 1879 0 1893 1895
refl 1886
law 1897
subst 1889 0 1879 1896 1898
= 1 1887
add0 59
law 1901
subst 1900 1886 59 1902 1898
subst 1885 1886 1880 1899 1903
= 1883 70
refl 1878
law 1906
subst 1905 456 1 462 1907
subst 1884 59 1880 1904 1908
mp 1881 1882 1909
* 101 1140
= 1911 1
* 17 9
s 18
* 101 1914
= 1915 1
+ 68 17
* 101 18
+ 1918 101
= 1919 1
+ 71 17
* 101 17
+ 1922 124
+ 1923 101
= 1924 1
+ 70 17
+ 69 1926
+ 124 101
+ 1922 1928
+ 1922 1
= 1929 1930
* 101 6
= 1 1932
mulS 17 1
law 1934
refl 1873
law 1936
subst 1933 1873 1926 1935 1937
refl 1927
law 1939
subst 1931 1926 1873 1938 1940
+ 1923 1
+ 1922 1841
= 1942 1943
* 116 101
+ 1945 5
+ 1946 1
+ 1945 8
= 1947 1948
all 1949
spec 23 69 325
spec 1950 70 1951
spec 1944 17 1952
subst 1925 1927 1874 1941 1953
= 1919 883
refl 1917
law 1956
subst 1955 68 71 325 1957
subst 1920 1921 1874 1954 1958
mulS 17 8
law 1960
subst 1916 1917 1874 1959 1961
= 1911 1510
addS 5 1
law 1964
refl 1872
law 1966
subst 1963 1126 9 1965 1967
subst 1912 1913 1874 1962 1968
intro 1969
gen 1970
mp 1877 1910 1971
gen 1972
gen 1973
mp 75 1871 1974
intro 1975
* 5 152
* 152 5
= 1977 1978
imp 65 1979
all 1980
* 1 0
= 1982 48
ind 65
= 1879 1
* 0 5
= 1 1986
spec 49 1 325
refl 48
law 1989
subst 1987 48 0 1988 1990
mul0 1
law 1992
subst 1985 0 48 1991 1993
mp 1983 1984 1994
* 17 6
= 1996 1
+ 59 5
+ 69 17
= 1999 1
+ 64 5
* 6 17
= 1 2002
spec 62 1 325
spec 61 5 2004
refl 1978
law 2006
subst 2003 1978 2001 2005 2007
= 1999 42
refl 1998
law 2010
subst 2009 59 64 325 2011
subst 2000 2001 1978 2008 2012
mulS 5 1
law 2014
subst 1997 1998 1978 2013 2015
intro 2016
gen 2017
mp 1981 1995 2018
gen 2019
mp 67 1976 2020
intro 2021
* 6 152
+ 1977 152
= 2023 2024
imp 61 2025
all 2026
* 152 0
+ 1982 0
= 2028 2029
ind 61
* 6 0
= 2032 1
= 0 1
+ 1879 0
= 1 2035
add0 1982
law 2037
refl 2029
law 2039
subst 2036 2029 1982 2038 2040
= 1 1879
refl 1982
law 2043
subst 2042 1982 0 1993 2044
subst 2034 1982 2029 2041 2045
mul0 152
law 2047
subst 2033 0 2029 2046 2048
mp 2030 2031 2049
* 135 6
= 2051 1
+ 58 6
* 135 5
+ 2054 135
= 2055 1
+ 60 6
+ 69 5
+ 2058 135
= 2059 1
+ 60 5
s 2061
+ 2058 17
s 2063
= 2064 1
+ 1998 1
s 2066
+ 1999 5
s 2068
= 2069 1
+ 1998 152
+ 1999 6
= 2072 1128
= 1 1996
refl 1977
law 2075
subst 2074 1977 1998 2015 2076
refl 2071
law 2078
subst 2073 1998 1977 2077 2079
= 1 2072
addS 1998 1
law 2082
subst 2081 2071 2067 2083 2079
subst 2070 2071 2024 2080 2084
= 2064 152
+ 2058 1
+ 1888 5
= 2087 2088
+ 1922 5
+ 2090 1
+ 1930 5
= 2091 2092
all 2093
spec 29 59 325
spec 2094 1 2095
spec 2089 5 2096
refl 2062
law 2098
subst 2086 2061 2066 2097 2099
subst 2065 2067 2024 2085 2100
addS 60 5
law 2102
subst 2060 2062 2024 2101 2103
= 2055 1132
refl 2053
law 2106
subst 2105 58 60 325 2107
subst 2056 2057 2024 2104 2108
mulS 6 1
law 2110
subst 2052 2053 2024 2109 2111
intro 2112
gen 2113
mp 2027 2050 2114
gen 2115
mp 63 2022 2116
intro 2117
* 51 152
= 2119 152
imp 56 2120
all 2121
* 51 0
= 2123 0
ind 56
mul0 51
law 2126
mp 2124 2125 2127
* 51 6
= 2129 1
+ 55 51
+ 407 51
= 2132 1
+ 55 0
s 2134
+ 407 0
s 2136
= 2137 1
s 55
s 407
= 2140 152
refl 2139
law 2142
subst 2141 55 1 325 2143
= 2137 152
add0 55
law 2146
refl 2135
law 2148
subst 2145 2134 55 2147 2149
subst 2138 2139 152 2144 2150
addS 55 0
law 2152
subst 2133 2135 152 2151 2153
mulS 51 1
law 2155
subst 2130 2131 152 2154 2156
intro 2157
gen 2158
mp 2122 2128 2159
mp 57 2118 2160
intro 2161
= 384 1
+ 1982 1
+ 1879 5
= 2165 1
= 2165 13
refl 2164
law 2168
subst 2167 1982 0 1993 2169
subst 2166 2 1 1817 2170
mulS 1 0
law 2172
subst 2163 2164 1 2171 2173
gen 2174
mp 54 2162 2175
intro 2176
* 0 152
= 2178 0
imp 49 2179
all 2180
* 0 0
= 2182 0
ind 49
mul0 0
law 2185
mp 2183 2184 2186
* 0 6
= 2188 1
+ 48 0
+ 1986 0
= 2191 1
add0 48
law 2193
subst 2192 48 0 325 2194
mulS 0 1
law 2196
subst 2189 2190 0 2195 2197
intro 2198
gen 2199
mp 2181 2187 2200
mp 50 2177 2201
intro 2202
= 102 25
= 101 17
imp 2204 2205
= 117 8
= 116 5
imp 2207 2208
all 2209
spec 40 17 325
spec 2210 5 2211
spec 2206 1 2212
= 868 1
= 1244 1
spec 14 5 451
subst 2215 13 8 2216 325
subst 2214 42 8 2217 1287
mp 36 2213 2218
intro 2219
gen 2220
gen 2221
gen 2222
mp 47 2203 2223
intro 2224
+ 17 152
= 2226 1126
imp 2227 37
imp 38 2228
all 2229
= 458 456
imp 2231 93
ind 38
subst 1807 456 1 462 325
subst 565 458 1 2234 1149
intro 2235
mp 2232 2233 2236
= 1239 9
inj 25 8
law 2239
+ 101 6
= 2241 1
subst 2242 1126 9 1965 325
= 1 2241
addS 17 1
law 2245
refl 2226
law 2247
subst 2244 2226 1239 2246 2248
subst 1242 2226 9 2243 2249
mp 2238 2240 2250
mp 36 325 2251
intro 2252
intro 2253
gen 2254
mp 2230 2237 2255
gen 2256
gen 2257
mp 41 2225 2258
intro 2259
+ 101 18
= 2261 1
+ 1830 5
= 2263 1
+ 1759 1
+ 17 101
+ 2266 1
+ 17 102
= 2267 2268
spec 1745 17 1746
spec 2269 1 2270
= 2263 13
spec 1255 5 1256
refl 19
law 2274
subst 2272 18 1759 2273 2275
subst 2264 2265 31 2271 2276
= 1 2263
+ 1830 1
+ 101 25
= 2279 2280
= 1719 1703
all 2282
spec 23 17 325
spec 2283 5 2284
spec 2281 1 2285
subst 2278 19 20 2286 2275
subst 2262 19 31 2277 2287
gen 2288
gen 2289
gen 2290
mp 35 2260 2291
intro 2292
+ 17 13
+ 868 17
= 1 2295
spec 2283 1 2284
spec 1744 5 2297
refl 26
law 2299
subst 2296 26 2294 2298 2300
= 2261 102
refl 20
law 2303
subst 2302 8 13 1160 2304
subst 2262 2294 26 2301 2305
subst 2264 20 26 2306 2286
gen 2307
gen 2308
gen 2309
mp 30 2293 2310
intro 2311
+ 18 152
+ 17 1126
= 2313 2314
imp 21 2315
all 2316
+ 8 0
+ 5 456
= 2318 2319
ind 21
+ 18 0
= 2322 1
= 18 25
= 1 458
refl 456
law 2326
subst 2325 456 1 462 2327
refl 8
law 2329
subst 2324 1 456 2328 2330
add0 8
law 2332
subst 2323 8 2319 2331 2333
mp 2320 2321 2334
+ 1830 6
= 2336 1
s 19
s 2263
= 2339 1
s 20
s 2261
= 2342 1
+ 17 9
+ 101 1914
= 2345 102
= 1 1140
subst 2347 1126 9 1965 1208
refl 2344
law 2349
subst 2346 9 1126 2348 2350
= 1 2345
addS 17 8
law 2353
subst 2352 2344 2341 2354 2350
subst 2343 2344 2314 2351 2355
= 2339 152
refl 2338
law 2358
subst 2357 19 20 325 2359
subst 2340 2341 2314 2356 2360
addS 18 1
law 2362
subst 2337 2338 2314 2361 2363
intro 2364
gen 2365
mp 2317 2335 2366
gen 2367
gen 2368
mp 24 2312 2369
intro 2370
+ 152 5
= 1126 2372
imp 14 2373
all 2374
= 456 2
ind 14
+ 0 5
= 1 2378
refl 2
law 2380
subst 2379 2 1 1817 2381
subst 1805 1 2 2382 462
mp 2376 2377 2383
= 1914 1
s 13
+ 6 17
= 1 2387
spec 11 1 325
spec 10 5 2389
refl 2372
law 2391
subst 2388 2372 2386 2390 2392
= 1914 152
refl 9
law 2395
subst 2394 8 13 325 2396
subst 2385 2386 2372 2393 2397
subst 1141 9 2372 2398 1965
intro 2399
gen 2400
mp 2375 2384 2401
gen 2402
mp 16 2371 2403
intro 2404
+ 6 152
s 1126
= 2406 2407
imp 10 2408
all 2409
+ 152 0
= 2411 457
ind 10
+ 6 0
= 2414 1
subst 1090 1 456 2328 1115
add0 152
law 2417
subst 2415 152 457 2416 2418
mp 2412 2413 2419
+ 135 6
= 2421 1
s 7
s 1142
= 2424 1
s 9
s 1914
= 2427 152
refl 2426
law 2429
subst 2428 9 1126 2348 2430
= 2424 152
refl 2423
law 2433
subst 2432 7 9 325 2434
subst 2425 2426 2407 2431 2435
addS 6 1
law 2437
subst 2422 2423 2407 2436 2438
intro 2439
gen 2440
mp 2410 2420 2441
gen 2442
mp 12 2405 2443
intro 2444
+ 0 152
= 2446 152
imp 3 2447
all 2448
+ 0 0
= 2450 0
ind 3
add0 0
law 2453
mp 2451 2452 2454
+ 0 6
= 2456 1
s 2
s 2378
= 2459 152
refl 2458
law 2461
subst 2460 2 1 325 2462
addS 0 1
law 2464
subst 2457 2458 152 2463 2465
intro 2466
gen 2467
mp 2449 2455 2468
mp 4 2445 2469"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (n0 * n0)) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = (n0 * n0))) ∧ (∃ n2 : Nat, (((Nat.succ (n0 * n0)) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (n1 = n0)))) :=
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
