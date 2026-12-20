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
  peanis_table% "v n4
* 0 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n3
* 21 21
+ 22 2
= 23 4
imp 24 6
all 25
imp 26 6
s 21
* 28 28
= 11 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 27 34
imp 35 6
v n2
* 37 37
+ 38 2
= 39 4
imp 40 6
all 41
imp 42 6
s 37
* 44 44
= 11 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 43 50
imp 51 6
v n1
* 53 53
+ 54 2
= 55 4
imp 56 6
all 57
imp 58 6
s 53
* 60 60
= 11 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 59 66
imp 67 6
+ 4 2
* 0 21
+ 70 37
+ 71 53
= 69 72
imp 73 6
all 74
imp 75 6
imp 68 76
imp 52 77
imp 36 78
imp 20 79
all 80
all 81
all 82
all 83
all 84"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 1
= 112 96
imp 113 83
all 114
imp 115 83
* 111 17
+ 117 1
* 96 5
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
+ 96 5
+ 130 1
= 131 18
imp 132 83
all 133
imp 134 83
imp 135 101
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 92 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 92 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 88 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 92 177
all 178
all 179
imp 168 88
imp 92 181
all 182
all 183
= 7 17
imp 185 83
all 186
imp 187 83
imp 164 188
all 189
all 190
imp 176 83
imp 192 168
all 193
all 194
* 17 17
+ 196 1
= 197 96
imp 198 83
all 199
imp 200 83
* 5 5
+ 202 1
= 203 96
imp 204 83
all 205
imp 206 83
s 96
+ 208 1
* 6 6
= 209 210
imp 211 83
all 212
imp 213 83
imp 214 83
imp 207 215
imp 216 83
imp 217 92
imp 201 218
all 219
all 220
all 221
* 140 140
= 209 223
imp 224 83
all 225
imp 226 83
imp 227 83
imp 201 228
imp 229 83
imp 217 88
imp 230 231
all 232
all 233
all 234
imp 145 92
all 236
all 237
v n6
+ 239 1
= 240 5
imp 241 83
all 242
imp 243 83
* 96 96
+ 245 96
+ 246 96
* 96 17
+ 248 5
+ 249 1
* 111 96
+ 251 17
+ 252 5
= 1 253
* 111 1
+ 255 17
+ 256 5
* 111 111
+ 258 111
+ 259 111
= 257 260
= 1 96
+ 258 1
v n5
= 263 264
imp 265 83
all 266
imp 267 83
s 264
+ 269 1
s 111
* 271 271
= 270 272
imp 273 83
all 274
imp 275 83
imp 276 83
imp 268 277
imp 278 83
+ 245 1
= 280 264
imp 281 83
all 282
imp 283 83
* 208 208
= 270 285
imp 286 83
all 287
imp 288 83
imp 289 83
imp 284 290
imp 291 83
= 263 239
imp 293 83
all 294
imp 295 83
s 239
+ 297 1
= 298 272
imp 299 83
all 300
imp 301 83
imp 302 83
imp 296 303
imp 304 83
= 203 239
imp 306 83
all 307
imp 308 83
= 298 210
imp 310 83
all 311
imp 312 83
imp 313 83
imp 309 314
imp 315 83
= 96 1
imp 316 317
imp 305 318
v n7
= 197 320
imp 321 83
all 322
imp 323 83
s 320
+ 325 1
= 326 223
imp 327 83
all 328
imp 329 83
imp 330 83
imp 324 331
imp 332 83
= 203 320
imp 334 83
all 335
imp 336 83
= 326 210
imp 338 83
all 339
imp 340 83
imp 341 83
imp 337 342
imp 343 83
imp 344 88
imp 333 345
all 346
hyp
spec 234 111 348
spec 347 17 349
spec 319 96 350
mp 292 351 348
mp 279 352 348
refl 17
law 354
subst 262 17 96 353 355
+ 263 5
= 357 260
= 1 17
= 197 264
imp 360 83
all 361
imp 362 83
= 270 223
imp 364 83
all 365
imp 366 83
imp 367 83
imp 363 368
imp 369 83
= 280 239
imp 371 83
all 372
imp 373 83
= 298 285
imp 375 83
all 376
imp 377 83
imp 378 83
imp 374 379
imp 380 83
= 17 1
imp 316 382
imp 381 383
spec 347 5 349
spec 384 96 385
mp 370 386 348
mp 279 387 348
refl 5
law 389
subst 359 5 96 388 390
+ 259 1
= 392 260
= 1 5
= 203 264
imp 395 83
all 396
imp 397 83
= 270 210
imp 399 83
all 400
imp 401 83
imp 402 83
imp 398 403
imp 404 83
= 197 239
imp 406 83
all 407
imp 408 83
= 298 223
imp 410 83
all 411
imp 412 83
imp 413 83
imp 409 414
imp 415 83
imp 316 88
imp 416 417
spec 347 1 349
spec 418 96 419
mp 405 420 348
mp 279 421 348
refl 1
law 423
subst 394 1 96 422 424
refl 247
law 426
subst 393 96 1 425 427
subst 358 96 5 391 428
subst 261 96 17 356 429
refl 250
law 431
subst 254 250 247 430 432
s 260
= 270 434
imp 435 83
all 436
imp 437 83
= 298 6
imp 439 83
all 440
imp 441 83
imp 442 244
spec 237 111 348
spec 443 247 444
= 298 5
imp 446 83
all 447
imp 448 83
s 247
= 272 1
+ 96 245
+ 96 452
+ 51 453
= 1 434
= 434 1
+ 453 51
+ 111 258
+ 111 458
+ 459 51
= 460 1
+ 51 452
+ 96 462
+ 51 1
+ 111 464
+ 51 112
= 465 466
+ 264 8
+ 264 1
+ 5 469
= 468 470
all 471
spec 34 96 348
spec 472 51 473
spec 467 452 474
+ 452 51
+ 96 476
+ 458 51
+ 111 478
= 479 112
= 478 1
+ 51 245
+ 96 482
spec 467 245 474
+ 245 51
+ 96 485
+ 258 51
+ 111 487
= 488 112
+ 1 258
= 263 490
spec 15 245 348
spec 491 51 492
refl 486
law 494
subst 489 485 482 493 495
+ 458 1
+ 111 263
= 497 498
+ 264 5
+ 500 1
= 501 468
all 502
spec 23 96 348
spec 503 245 504
spec 499 51 505
subst 481 486 483 496 506
subst 481 483 462 484 507
refl 477
law 509
subst 480 476 462 508 510
+ 459 1
+ 111 497
= 512 513
spec 503 452 504
spec 514 51 515
subst 461 477 463 511 516
subst 461 463 454 475 517
s 453
= 1 460
+ 453 0
s 521
+ 459 0
s 523
= 524 157
add0 453
law 526
refl 522
law 528
subst 525 521 453 527 529
addS 453 0
law 531
subst 461 522 519 530 532
refl 457
law 534
subst 520 457 519 533 535
= 434 157
= 260 1
+ 452 96
+ 458 111
= 540 1
+ 96 246
+ 111 259
= 543 112
spec 491 96 492
refl 542
law 546
subst 544 246 452 545 547
spec 499 96 505
subst 541 542 453 548 549
+ 1 111
= 260 551
subst 552 246 452 545 427
subst 538 539 453 550 553
refl 450
law 555
subst 537 247 453 554 556
subst 456 519 457 536 557
subst 456 457 454 518 558
subst 455 450 454 559 556
+ 51 96
* 561 561
+ 51 111
* 563 563
= 564 1
+ 561 452
+ 563 1
= 567 466
+ 51 5
+ 569 1
+ 51 8
= 570 571
all 572
spec 23 51 348
spec 573 96 574
spec 568 452 575
* 51 561
* 96 561
+ 577 578
* 51 563
* 111 563
+ 580 581
= 582 1
+ 561 578
+ 563 581
= 585 567
= 581 1
* 96 51
+ 588 245
* 111 51
+ 590 258
= 591 490
spec 53 96 348
refl 589
law 594
subst 592 588 96 593 595
* 111 464
+ 590 255
= 597 598
* 264 8
* 264 5
* 264 1
+ 601 602
= 600 603
all 604
spec 74 96 348
spec 605 51 606
spec 599 96 607
subst 587 589 452 596 608
refl 584
law 610
subst 586 578 452 609 611
+ 1 581
= 582 613
= 580 1
* 51 51
* 51 96
+ 616 617
* 51 111
+ 616 619
= 620 1
+ 51 617
+ 51 619
= 623 464
spec 56 96 348
refl 622
law 626
subst 624 617 96 625 627
+ 1 619
= 620 629
spec 56 51 348
refl 618
law 632
subst 630 616 51 631 633
subst 621 622 561 628 634
* 51 464
+ 616 55
= 636 637
* 51 8
* 51 5
+ 640 55
= 639 641
all 642
spec 74 51 348
spec 643 51 644
spec 638 96 645
subst 615 618 561 635 646
refl 579
law 648
subst 614 577 561 647 649
subst 583 584 566 612 650
* 563 1
+ 55 255
= 652 653
* 569 1
+ 55 59
= 655 656
all 657
spec 80 51 348
spec 658 96 659
spec 654 561 660
subst 565 579 566 651 661
subst 565 566 454 576 662
* 561 208
* 563 271
= 665 652
= 271 1
+ 96 51
= 112 551
spec 15 96 348
spec 669 51 670
+ 111 51
= 1 672
= 672 1
+ 96 0
s 675
+ 111 0
s 677
= 678 157
add0 96
law 680
refl 676
law 682
subst 679 675 96 681 683
addS 96 0
law 685
subst 674 676 208 684 686
refl 668
law 688
subst 673 668 208 687 689
subst 667 668 561 671 690
refl 664
law 692
subst 666 208 561 691 693
* 1 271
= 272 695
refl 285
law 697
subst 696 208 561 691 698
subst 451 664 562 694 699
subst 451 562 454 663 700
subst 451 454 450 560 701
mp 276 348 348
intro 703
intro 704
mp 278 348 705
intro 706
dne 707
subst 449 285 450 702 708
mp 438 445 709
subst 244 247 250 433 710
intro 711
intro 712
intro 713
intro 714
gen 715
gen 716
gen 717
gen 718
gen 719
intro 720
+ 17 51
+ 722 1
+ 5 51
= 723 724
imp 725 83
all 726
imp 727 83
+ 111 5
+ 729 1
= 730 18
imp 731 83
all 732
imp 733 83
= 112 17
imp 735 83
all 736
imp 737 83
imp 734 738
all 739
spec 138 5 348
spec 740 1 741
spec 136 51 742
= 141 724
imp 744 83
all 745
imp 746 83
= 723 140
imp 748 83
all 749
imp 750 83
+ 668 1
= 752 208
imp 753 83
all 754
imp 755 83
= 209 5
imp 757 83
all 758
imp 759 83
= 752 5
imp 761 83
all 762
imp 763 83
imp 760 764
imp 756 765
+ 1 51
+ 672 1
= 768 17
imp 769 83
all 770
imp 771 83
= 768 5
imp 773 83
all 774
imp 775 83
imp 92 776
imp 772 777
all 778
spec 109 724 348
spec 779 6 780
spec 766 767 781
= 724 6
= 722 1
imp 784 764
spec 94 724 348
spec 785 6 786
= 1 140
= 140 1
= 25 42
spec 15 5 348
spec 790 51 791
= 1 722
+ 5 0
s 794
+ 17 0
s 796
= 797 157
add0 5
law 799
refl 795
law 801
subst 798 794 5 800 802
addS 5 0
law 804
subst 784 795 6 803 805
refl 724
law 807
subst 793 724 6 806 808
subst 789 724 569 792 809
refl 6
law 811
subst 788 6 569 810 812
subst 784 569 6 813 792
mp 783 787 814
mp 751 782 815
= 7 724
imp 817 83
all 818
imp 819 83
= 209 140
imp 821 83
all 822
imp 823 83
imp 176 760
imp 824 825
+ 271 1
= 827 17
imp 828 83
all 829
imp 830 83
= 827 5
imp 832 83
all 833
imp 834 83
imp 92 835
imp 831 836
all 837
spec 109 6 348
spec 838 157 839
spec 826 767 840
mp 145 841 348
= 157 767
= 6 1
imp 844 176
spec 94 157 348
spec 845 767 846
= 1 724
spec 15 1 348
spec 14 51 849
refl 767
law 851
subst 848 767 464 850 852
= 724 1
+ 1 0
s 855
= 795 157
add0 1
law 858
refl 856
law 860
subst 857 855 1 859 861
addS 1 0
law 863
subst 854 856 157 862 864
subst 848 767 157 865 852
subst 844 767 464 850 866
subst 844 464 767 853 867
mp 843 847 868
mp 820 842 869
mp 747 816 870
mp 728 743 871
intro 872
gen 873
gen 874
mp 238 721 875
intro 876
= 8 96
imp 878 83
all 879
imp 880 83
imp 881 382
imp 105 882
spec 183 5 348
spec 883 1 884
= 280 111
imp 886 83
all 887
imp 888 83
= 203 111
imp 890 83
all 891
imp 892 83
= 827 210
imp 894 83
all 895
imp 896 83
imp 897 83
imp 893 898
imp 899 83
imp 900 105
imp 889 901
imp 405 92
imp 363 903
all 904
spec 221 17 348
spec 905 5 906
spec 902 1 907
mp 201 348 348
intro 909
intro 910
mp 229 348 911
intro 912
dne 913
mp 201 908 914
mp 217 915 348
mp 92 885 916
= 197 111
imp 918 83
all 919
imp 920 83
imp 900 92
imp 921 922
spec 905 1 906
spec 923 5 924
mp 207 348 348
intro 926
intro 927
mp 216 348 928
intro 929
dne 930
mp 207 925 931
mp 230 932 348
mp 168 917 933
intro 934
intro 935
gen 936
gen 937
gen 938
mp 235 877 939
intro 940
imp 188 83
spec 194 1 348
spec 193 5 943
= 209 96
imp 945 83
all 946
imp 947 83
spec 153 17 348
+ 210 1
= 950 96
imp 951 83
all 952
imp 953 83
= 827 223
imp 955 83
all 956
imp 957 83
+ 223 1
= 959 5
imp 960 83
all 961
imp 962 83
imp 963 835
imp 958 964
= 270 17
imp 966 83
all 967
imp 968 83
= 270 5
imp 970 83
all 971
imp 972 83
imp 92 973
imp 969 974
all 975
* 157 157
spec 109 140 348
spec 976 977 978
spec 965 17 979
mp 214 348 348
intro 981
intro 982
mp 216 348 983
intro 984
dne 985
mp 214 980 986
= 950 196
imp 988 83
all 989
imp 990 83
= 959 245
imp 992 83
all 993
imp 994 83
= 280 5
imp 996 83
all 997
imp 998 83
imp 999 963
imp 995 1000
+ 285 1
= 1002 17
imp 1003 83
all 1004
imp 1005 83
= 1002 5
imp 1007 83
all 1008
imp 1009 83
imp 92 1010
imp 1006 1011
all 1012
spec 109 977 348
spec 1013 202 1014
spec 1001 17 1015
= 141 96
imp 1017 83
all 1018
imp 1019 83
= 959 119
imp 1021 83
all 1022
imp 1023 83
imp 176 1024
imp 1020 1025
= 209 111
imp 1027 83
all 1028
imp 1029 83
* 208 17
+ 1031 1
* 111 5
= 1032 1033
imp 1034 83
all 1035
imp 1036 83
imp 92 1037
imp 1030 1038
all 1039
= 827 96
imp 1041 83
all 1042
imp 1043 83
* 271 17
+ 1045 1
= 1046 119
imp 1047 83
all 1048
imp 1049 83
imp 92 1050
imp 1044 1051
all 1052
all 1053
spec 128 157 348
spec 1054 5 1055
spec 1040 157 1056
spec 1026 5 1057
mp 188 1058 348
mp 188 1059 348
mp 991 1016 1060
mp 201 1061 348
mp 954 987 1062
mp 948 949 1063
intro 1064
mp 942 944 1065
intro 1066
intro 1067
gen 1068
gen 1069
gen 1070
mp 222 941 1071
intro 1072
imp 168 83
spec 190 1 348
spec 189 5 1075
mp 1074 1076 348
mp 176 348 1077
intro 1078
dne 1079
intro 1080
gen 1081
gen 1082
mp 195 1073 1083
intro 1084
imp 394 83
spec 179 1 348
spec 178 5 1087
imp 105 83
imp 1089 881
spec 170 5 348
spec 1090 1 1091
mp 164 1092 348
mp 168 1088 1093
imp 382 105
spec 94 5 348
spec 1095 1 1096
subst 394 1 5 348 424
mp 88 1097 1098
mp 92 348 1099
intro 1100
mp 1086 1094 1101
intro 1102
gen 1103
gen 1104
mp 191 1085 1105
intro 1106
= 141 17
imp 1108 83
all 1109
imp 1110 83
spec 153 5 348
= 209 17
imp 1113 83
all 1114
imp 1115 83
imp 92 760
imp 1116 1117
spec 838 1 839
spec 1118 5 1119
imp 382 83
imp 1121 760
imp 105 1122
spec 179 5 348
spec 1123 1 1124
mp 92 1125 348
mp 172 1126 348
mp 176 1120 1127
mp 168 1128 348
mp 1111 1112 1129
intro 1130
dne 1131
intro 1132
intro 1133
gen 1134
gen 1135
mp 184 1107 1136
intro 1137
spec 162 1 348
mp 156 1139 348
spec 1042 1 348
+ 271 5
= 1142 1
+ 111 17
= 1 1144
refl 130
law 1146
subst 1145 130 17 348 1147
subst 262 17 130 1148 355
= 1142 112
subst 359 5 157 348 390
+ 1 96
+ 51 1152
+ 96 157
+ 111 6
= 1 1155
= 1155 1
+ 96 464
+ 111 569
= 1159 1
+ 51 97
+ 51 729
= 1162 464
spec 669 1 670
refl 1161
law 1165
subst 1163 97 1152 1164 1166
spec 467 1 474
subst 1160 1161 1153 1167 1168
= 1155 112
refl 1154
law 1171
subst 1170 157 464 867 1172
subst 1157 1158 1153 1169 1173
subst 1156 1154 1153 1174 1172
+ 561 1
+ 563 5
= 1177 1
spec 568 1 575
subst 1178 1161 1153 1167 1179
= 1142 13
refl 209
law 1182
subst 1181 208 561 691 1183
subst 1143 1176 1153 1180 1184
subst 1143 1153 1154 1175 1185
subst 1150 157 5 1151 1186
subst 1143 130 17 1149 1187
mp 1113 1141 1188
intro 1189
mp 1044 348 1190
intro 1191
gen 1192
mp 160 1140 1193
intro 1194
dne 1195
mp 1116 348 1196
intro 1197
= 96 97
subst 394 1 0 348 424
= 1 675
add0 17
law 1202
refl 796
law 1204
subst 1201 796 17 1203 1205
subst 1199 0 1 1200 1206
subst 317 25 5 348 1207
mp 37 348 1208
intro 1209
dne 1210
mp 1116 348 1211
intro 1212
mp 156 1198 1213
intro 1214
dne 1215
mp 1116 348 1216
intro 1217
gen 1218
mp 91 348 1219
intro 1220
dne 1221
intro 1222
intro 1223
gen 1224
gen 1225
mp 180 1138 1226
intro 1227
= 8 140
imp 1229 83
all 1230
imp 1231 83
imp 192 1232
all 1233
imp 170 1234
all 1235
imp 86 83
= 8 0
imp 1238 83
all 1239
imp 1240 83
imp 1237 1241
all 1242
ind 170
spec 86 1 348
mp 86 348 1245
intro 1246
dne 1247
intro 1248
gen 1249
mp 1243 1244 1250
= 25 208
imp 1252 83
all 1253
imp 1254 83
= 8 271
imp 1256 83
all 1257
imp 1258 83
spec 147 1 348
spec 146 17 1260
= 112 5
imp 1262 83
all 1263
imp 1264 83
imp 1265 83
= 8 111
imp 1267 83
all 1268
imp 1269 83
imp 1266 1270
spec 1271 1 348
= 827 6
imp 1273 83
all 1274
imp 1275 83
imp 1265 1276
spec 147 17 348
spec 1277 1 1278
mp 105 1279 348
subst 835 157 5 1151 1280
mp 1116 348 1281
intro 1282
mp 1089 1272 1283
mp 881 1261 1284
subst 1259 157 5 1151 1285
mp 1255 348 1286
intro 1287
gen 1288
mp 160 1140 1289
intro 1290
dne 1291
mp 1232 348 1292
intro 1293
= 8 208
imp 1295 83
all 1296
imp 1297 83
spec 86 6 348
subst 1298 0 1 1200 1299
mp 1232 348 1300
intro 1301
mp 156 1294 1302
intro 1303
dne 1304
intro 1305
gen 1306
intro 1307
gen 1308
mp 1236 1251 1309
mp 171 1228 1310
intro 1311
= 157 0
imp 1313 83
= 6 157
imp 1315 83
all 1316
imp 1317 83
imp 1314 1318
imp 162 1319
all 1320
= 0 0
imp 1322 83
= 0 157
imp 1324 83
all 1325
imp 1326 83
imp 1323 1327
ind 162
refl 0
law 1330
mp 1322 348 1331
intro 1332
dne 1333
intro 1334
mp 1328 1329 1335
= 157 157
spec 1316 1 348
refl 157
law 1339
mp 1337 1338 1340
intro 1341
intro 1342
intro 1343
gen 1344
mp 1321 1336 1345
mp 163 1312 1346
intro 1347
nz 1
law 1349
+ 5 157
= 1351 794
+ 1 6
= 1353 855
= 6 0
imp 1354 1355
+ 1 140
= 1357 13
= 140 5
imp 1358 1359
all 1360
spec 46 157 348
spec 1361 0 1362
spec 1356 5 1363
+ 17 6
= 1365 1
+ 140 5
= 1367 1
= 1 796
refl 794
law 1370
subst 1369 794 5 800 1371
subst 1368 5 794 1372 348
+ 51 13
= 1 1367
+ 51 17
+ 1376 5
= 1377 1
+ 51 18
= 1379 464
spec 790 1 791
refl 571
law 1382
subst 1380 8 13 1381 1383
+ 1376 1
+ 51 25
= 1385 1386
spec 573 5 574
spec 1387 1 1388
subst 1378 571 1374 1384 1389
= 1367 13
refl 7
law 1392
subst 1391 6 569 810 1393
subst 1368 570 1374 1390 1394
subst 1375 7 1374 1395 1393
+ 5 464
+ 17 569
= 1398 1
+ 17 464
= 1400 1386
+ 96 8
+ 5 97
= 1402 1403
all 1404
spec 34 5 348
spec 1405 51 1406
spec 1401 1 1407
subst 1399 571 1374 1384 1408
= 1365 25
refl 1351
law 1411
subst 1410 157 464 867 1412
subst 1366 1397 1374 1409 1413
subst 1366 1374 7 1396 1414
subst 1366 7 794 1373 1415
mp 1352 1364 1416
mp 1313 1350 1417
mp 83 348 1418
intro 1419
gen 1420
mp 151 348 1421
intro 1422
dne 1423
intro 1424
gen 1425
mp 154 1348 1426
intro 1427
spec 822 1 348
+ 208 5
= 1430 157
= 1 130
refl 25
law 1433
subst 1432 25 5 348 1434
subst 359 5 25 1435 390
= 1430 1
+ 51 42
s 25
s 130
= 1 1440
= 1440 1
+ 42 51
+ 5 96
+ 1444 51
= 1445 1
+ 1 1376
= 1397 571
spec 34 1 348
spec 33 51 1449
spec 1448 17 1450
+ 1 722
+ 5 668
= 1453 8
= 97 1152
spec 15 17 348
spec 1455 51 1456
refl 1452
law 1458
subst 1454 722 1376 1457 1459
+ 1444 1
= 1461 1403
spec 23 1 348
spec 22 17 1463
spec 1462 51 1464
subst 1446 1452 1447 1460 1465
subst 1446 1447 1438 1451 1466
s 42
= 1 1445
+ 42 0
s 1470
+ 1444 0
s 1472
= 1473 157
add0 42
law 1475
refl 1471
law 1477
subst 1474 1470 42 1476 1478
addS 42 0
law 1480
subst 1446 1471 1468 1479 1481
refl 1443
law 1483
subst 1469 1443 1468 1482 1484
= 1440 157
spec 1455 1 1456
refl 1439
law 1488
subst 1486 25 42 1487 1489
subst 1442 1468 1443 1485 1490
subst 1442 1443 1438 1467 1491
subst 1441 1439 1438 1492 1489
+ 561 5
= 1494 1
+ 51 130
= 1496 464
refl 1386
law 1498
subst 1497 25 42 1487 1499
= 1176 1161
spec 573 17 574
spec 1501 1 1502
subst 1495 1386 1438 1500 1503
= 1430 13
= 208 1
= 1 668
= 668 1
= 676 157
refl 797
law 1510
subst 1509 796 17 1203 1511
addS 17 0
law 1513
subst 1508 797 140 1512 1514
refl 722
law 1516
subst 1507 722 140 1515 1517
subst 1506 722 1376 1457 1518
refl 141
law 1520
subst 1505 140 1376 1519 1521
subst 1437 1385 1438 1504 1522
subst 1437 1438 1439 1493 1523
subst 1431 25 5 1436 1524
mp 142 1429 1525
intro 1526
mp 824 348 1527
intro 1528
gen 1529
mp 91 348 1530
intro 1531
dne 1532
intro 1533
gen 1534
gen 1535
mp 148 1428 1536
intro 1537
spec 114 1 348
+ 97 5
= 1540 18
= 730 97
= 729 96
imp 1542 1543
+ 264 17
+ 1545 1
= 1546 8
= 1545 5
imp 1547 1548
all 1549
spec 40 97 348
spec 1550 17 1551
spec 1544 5 1552
+ 729 17
= 1554 1
+ 1 1444
+ 1144 5
= 1 1557
= 1557 1
+ 17 111
+ 1560 5
= 1561 1
+ 5 1152
spec 1405 1 1406
spec 32 96 1564
+ 17 729
= 1566 25
refl 1403
law 1568
subst 1567 97 1152 1164 1569
+ 1560 1
+ 17 112
= 1571 1572
= 131 1402
all 1574
spec 23 5 348
spec 1575 96 1576
spec 1573 1 1577
subst 1562 1403 1563 1570 1578
subst 1562 1563 1556 1565 1579
= 1557 13
spec 669 5 670
refl 131
law 1583
subst 1581 130 1444 1582 1584
subst 1559 1461 1556 1580 1585
subst 1558 131 1556 1586 1584
+ 1152 5
+ 5 111
+ 1589 17
= 1590 1
+ 1 130
+ 5 1144
= 1593 8
refl 1592
law 1595
subst 1594 130 1444 1582 1596
+ 1589 1
+ 5 112
= 1598 1599
spec 22 96 1463
spec 1600 5 1601
subst 1591 1592 1556 1597 1602
= 1554 42
refl 1540
law 1605
subst 1604 97 1152 1164 1606
subst 1555 1588 1556 1603 1607
subst 1555 1556 131 1587 1608
subst 1555 131 18 348 1609
mp 1541 1553 1610
mp 98 1539 1611
intro 1612
mp 116 348 1613
intro 1614
gen 1615
mp 134 348 1616
intro 1617
dne 1618
intro 1619
gen 1620
gen 1621
gen 1622
mp 139 1538 1623
intro 1624
* 264 96
+ 1626 1
= 1627 117
imp 1628 83
all 1629
imp 1630 83
* 239 111
+ 1632 1
= 1633 1626
imp 1634 83
all 1635
imp 1636 83
* 5 96
+ 1638 255
+ 1626 1639
= 1640 117
spec 1635 1639 348
* 17 111
+ 1643 64
+ 1632 1644
* 1 96
= 1645 1646
= 1 264
+ 239 17
= 1 1649
refl 500
law 1651
subst 1650 500 111 348 1652
refl 111
law 1654
subst 1648 111 500 1653 1655
* 1649 5
+ 1643 1657
+ 1632 1658
* 1649 1
= 1659 1660
= 1 729
refl 97
law 1663
subst 1662 97 17 348 1664
subst 262 17 97 1665 355
= 1659 1
* 1 264
* 96 264
+ 1638 1669
+ 1668 1670
+ 64 1671
* 500 97
* 1649 729
= 1 1674
= 1674 1
+ 5 264
* 1677 1152
+ 17 239
* 1679 1589
= 1680 1
+ 64 1638
+ 1668 1669
+ 1682 1683
* 5 17
+ 1685 1643
* 5 239
* 111 239
+ 1687 1688
+ 1686 1689
= 1690 1
+ 1638 1683
+ 64 1692
+ 1643 1689
+ 1685 1694
+ 1685 1
= 1695 1696
+ 1687 1
+ 1643 1698
+ 1643 1
+ 1687 1700
= 1699 1701
+ 1669 8
+ 1669 1
+ 5 1704
= 1703 1705
all 1706
spec 34 1638 348
spec 1707 1668 1708
spec 1702 1669 1709
refl 1693
law 1711
subst 1697 1692 1671 1710 1712
+ 1686 1
+ 1685 1700
= 1714 1715
* 17 96
+ 1717 5
+ 1718 1
+ 1717 8
= 1719 1720
all 1721
spec 23 64 348
spec 1722 1638 1723
spec 1716 1683 1724
subst 1691 1693 1672 1713 1725
* 5 1152
* 264 1152
+ 1727 1728
* 17 1589
* 239 1589
+ 1730 1731
= 1732 1
+ 1682 1728
+ 1686 1731
= 1735 1714
= 1731 1
+ 602 1626
* 239 5
+ 1739 1632
= 1740 1
+ 1668 1626
+ 1687 1632
= 1743 1698
* 239 1
* 1 239
= 1745 1746
spec 66 264 348
spec 1747 96 1748
refl 1742
law 1750
subst 1744 1626 1669 1749 1751
+ 1 1632
= 1740 1753
spec 1747 1 1748
refl 1738
law 1756
subst 1754 602 1668 1755 1757
subst 1741 1742 1683 1752 1758
* 239 8
+ 1739 1745
= 1760 1761
* 320 8
* 320 5
* 320 1
+ 1764 1765
= 1763 1766
all 1767
spec 74 264 348
spec 1768 1 1769
spec 1762 96 1770
subst 1737 1738 1683 1759 1771
refl 1734
law 1773
subst 1736 1728 1683 1772 1774
+ 1 1731
= 1732 1776
= 1730 1
+ 59 1638
+ 69 1643
+ 1 1643
= 1780 1781
* 1 17
= 70 1783
spec 66 5 348
spec 1784 1 1785
refl 1779
law 1787
subst 1782 59 64 1786 1788
* 96 8
* 96 1
+ 119 1791
= 1790 1792
all 1793
spec 74 5 348
spec 1794 1 1795
spec 72 96 1796
subst 1778 1779 1682 1789 1797
refl 1729
law 1799
subst 1777 1727 1682 1798 1800
subst 1733 1734 1684 1775 1801
* 1679 1
+ 70 1745
= 1803 1804
* 130 1
+ 1791 59
= 1806 1807
all 1808
spec 80 5 348
spec 1809 264 1810
spec 1805 1152 1811
subst 1681 1729 1684 1802 1812
subst 1681 1684 1672 1726 1813
* 1677 97
* 1679 729
= 1816 1803
refl 1815
law 1818
subst 1817 97 1152 1164 1819
* 1 729
= 1674 1821
+ 1 239
= 240 1823
spec 15 264 348
spec 1824 5 1825
refl 1673
law 1827
subst 1822 500 1677 1826 1828
subst 1676 1815 1678 1820 1829
subst 1676 1678 1672 1814 1830
subst 1675 1673 1672 1831 1828
+ 1668 1638
+ 64 1833
+ 1669 1834
+ 1687 1643
+ 1685 1836
+ 1688 1837
= 1838 1
+ 1669 1833
+ 64 1840
+ 1688 1836
+ 1685 1842
= 1843 1696
= 1842 1
+ 1669 1638
+ 1668 1846
+ 1688 1643
+ 1687 1848
= 1849 1698
+ 1688 1
+ 1 1688
= 1851 1852
spec 15 1669 348
spec 1853 1638 1854
refl 1847
law 1856
subst 1850 1846 1670 1855 1857
+ 1688 1698
+ 1687 1851
= 1859 1860
* 264 320
+ 1862 8
+ 1862 1
+ 5 1864
= 1863 1865
all 1866
spec 34 1669 348
spec 1867 1668 1868
spec 1861 1638 1869
subst 1845 1847 1671 1858 1870
refl 1841
law 1872
subst 1844 1840 1671 1871 1873
+ 1688 1696
+ 1685 1851
= 1875 1876
spec 1867 64 1868
spec 1877 1833 1878
subst 1839 1841 1672 1874 1879
* 500 1
+ 1638 1881
+ 1669 1882
+ 1688 1658
= 1884 1851
= 1658 1
+ 64 1668
+ 1638 1887
+ 1685 1687
+ 1643 1889
= 1890 1
+ 1638 1668
+ 64 1892
+ 1643 1687
+ 1685 1894
= 1895 1696
= 1700 1781
spec 15 1638 348
spec 1897 1668 1898
refl 1893
law 1900
subst 1896 1892 1833 1899 1901
+ 1643 1696
= 1903 1715
spec 1707 64 1708
spec 1904 1668 1905
subst 1891 1893 1834 1902 1906
= 1658 1700
= 1657 1
* 1677 1
* 1679 5
= 1911 1
+ 59 602
+ 69 1739
= 1914 1
+ 64 602
+ 1685 1739
= 1917 1696
refl 1916
law 1919
subst 1918 602 1668 1755 1920
+ 1 1739
= 1914 1922
refl 1913
law 1924
subst 1923 59 64 1786 1925
subst 1915 1916 1887 1921 1926
spec 1805 1 1811
subst 1912 1913 1887 1927 1928
= 1657 64
refl 1881
law 1931
subst 1930 500 1677 1826 1932
subst 1909 1910 1887 1929 1933
refl 1882
law 1935
subst 1908 1881 1887 1934 1936
subst 1886 1888 1834 1907 1937
refl 1883
law 1939
subst 1885 1882 1834 1938 1940
+ 1 1658
= 1659 1942
+ 1626 1882
refl 1944
law 1945
subst 1943 1626 1669 1749 1946
subst 1667 1883 1835 1941 1947
subst 1667 1835 1672 1880 1948
subst 1667 1672 1673 1832 1949
subst 1661 97 17 1666 1950
subst 1647 500 111 1656 1951
mp 1641 1642 1952
intro 1953
mp 1637 348 1954
intro 1955
gen 1956
mp 100 348 1957
intro 1958
dne 1959
mp 1631 348 1960
intro 1961
gen 1962
mp 115 348 1963
intro 1964
dne 1965
intro 1966
intro 1967
gen 1968
gen 1969
gen 1970
gen 1971
mp 129 1625 1972
intro 1973
= 469 96
imp 1975 83
all 1976
imp 1977 83
+ 111 8
= 1979 17
spec 1976 8 348
+ 264 18
= 1982 1
= 1982 13
= 1 111
= 1 1545
refl 729
law 1987
subst 1986 729 96 348 1988
refl 96
law 1990
subst 1985 96 729 1989 1991
+ 1 1589
+ 1545 5
= 1 1994
= 1994 1
+ 17 264
+ 1997 5
= 1998 1
+ 5 551
spec 32 111 1564
+ 17 500
= 2002 25
+ 1 264
= 469 2004
spec 15 111 348
spec 2005 1 2006
refl 1599
law 2008
subst 2003 112 551 2007 2009
+ 1997 1
+ 17 469
= 2011 2012
spec 1575 111 1576
spec 2013 1 2014
subst 1999 1599 2000 2010 2015
subst 1999 2000 1993 2001 2016
= 1994 13
spec 2005 5 2006
refl 730
law 2020
subst 2018 729 1589 2019 2021
subst 1996 1598 1993 2017 2022
subst 1995 730 1993 2023 2021
+ 111 13
+ 5 17
+ 264 2026
= 2027 1
+ 1 729
+ 5 1545
= 2030 8
refl 2029
law 2032
subst 2031 729 1589 2019 2033
+ 239 8
+ 5 240
= 2035 2036
all 2037
spec 34 111 348
spec 2038 1 2039
spec 471 5 2040
subst 2028 2029 1993 2034 2041
= 1982 469
refl 1979
law 2044
subst 2043 8 13 1381 2045
subst 1983 2025 1993 2042 2046
subst 1983 1993 730 2024 2047
subst 1984 729 96 1992 2048
subst 1983 97 17 1666 2049
mp 1980 1981 2050
intro 2051
mp 1978 348 2052
intro 2053
gen 2054
mp 100 348 2055
intro 2056
dne 2057
mp 738 348 2058
intro 2059
gen 2060
mp 100 348 2061
intro 2062
dne 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
mp 110 1974 2069
intro 2070
= 794 1
spec 90 0 348
= 796 1
subst 2074 5 1 348 800
mp 2072 2073 2075
intro 2076
intro 2077
gen 2078
gen 2079
mp 95 2071 2080
intro 2081
spec 84 1 348
spec 3 1 348
mp 3 2083 2084
intro 2085
gen 2086
mp 87 2082 2087
intro 2088
+ 96 17
* 2090 5
= 2091 1
* 1 18
* 5 2090
= 2094 1
+ 1783 64
+ 1638 1685
= 2097 1
+ 70 64
+ 119 1685
+ 119 1
= 2100 2101
spec 66 1 348
spec 65 5 2103
refl 2099
law 2105
subst 2102 64 59 2104 2106
+ 1 1685
= 2097 2108
spec 65 17 2103
refl 2096
law 2111
subst 2109 1783 70 2110 2112
subst 2098 2099 77 2107 2113
* 5 97
+ 1638 59
= 2115 2116
spec 74 1 348
spec 73 17 2118
spec 2117 5 2119
subst 2095 2096 77 2114 2120
* 2090 1
* 1 2090
= 2122 2123
spec 66 18 348
spec 2124 1 2125
subst 2092 2093 77 2121 2126
gen 2127
gen 2128
gen 2129
mp 81 2089 2130
intro 2131
* 17 1351
* 17 157
+ 69 2134
= 2133 2135
imp 72 2136
all 2137
* 5 855
* 5 0
+ 59 2140
= 2139 2141
ind 72
* 17 794
= 2144 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2148 2149
* 17 0
= 1 2151
mul0 5
law 2153
refl 2140
law 2155
subst 2152 2140 0 2154 2156
refl 2147
law 2158
subst 2150 0 2140 2157 2159
= 1 2148
add0 59
law 2162
subst 2161 2147 59 2163 2159
subst 2146 2147 2141 2160 2164
= 2144 70
refl 2139
law 2167
subst 2166 855 1 859 2168
subst 2145 59 2141 2165 2169
mp 2142 2143 2170
* 96 1365
= 2172 1
* 17 9
s 18
* 96 2175
= 2176 1
+ 68 17
* 96 18
+ 2179 96
= 2180 1
+ 71 17
+ 248 119
+ 2183 96
= 2184 1
+ 70 17
+ 69 2186
+ 119 96
+ 248 2188
+ 248 1
= 2189 2190
* 96 6
= 1 2192
mulS 17 1
law 2194
refl 2134
law 2196
subst 2193 2134 2186 2195 2197
refl 2187
law 2199
subst 2191 2186 2134 2198 2200
+ 2183 1
+ 248 2101
= 2202 2203
+ 251 5
+ 2205 1
+ 251 8
= 2206 2207
all 2208
spec 23 69 348
spec 2209 70 2210
spec 2204 17 2211
subst 2185 2187 2135 2201 2212
= 2180 1152
refl 2178
law 2215
subst 2214 68 71 348 2216
subst 2181 2182 2135 2213 2217
mulS 17 8
law 2219
subst 2177 2178 2135 2218 2220
= 2172 1791
addS 5 1
law 2223
refl 2133
law 2225
subst 2222 1351 9 2224 2226
subst 2173 2174 2135 2221 2227
intro 2228
gen 2229
mp 2138 2171 2230
gen 2231
gen 2232
mp 75 2132 2233
intro 2234
* 5 157
* 157 5
= 2236 2237
imp 65 2238
all 2239
* 1 0
= 2241 48
ind 65
= 2140 1
* 0 5
= 1 2245
spec 49 1 348
refl 48
law 2248
subst 2246 48 0 2247 2249
mul0 1
law 2251
subst 2244 0 48 2250 2252
mp 2242 2243 2253
* 17 6
= 2255 1
+ 59 5
+ 69 17
= 2258 1
+ 64 5
* 6 17
= 1 2261
spec 62 1 348
spec 61 5 2263
refl 2237
law 2265
subst 2262 2237 2260 2264 2266
= 2258 42
refl 2257
law 2269
subst 2268 59 64 348 2270
subst 2259 2260 2237 2267 2271
mulS 5 1
law 2273
subst 2256 2257 2237 2272 2274
intro 2275
gen 2276
mp 2240 2254 2277
gen 2278
mp 67 2235 2279
intro 2280
* 6 157
+ 2236 157
= 2282 2283
imp 61 2284
all 2285
* 157 0
+ 2241 0
= 2287 2288
ind 61
* 6 0
= 2291 1
= 0 1
+ 2140 0
= 1 2294
add0 2241
law 2296
refl 2288
law 2298
subst 2295 2288 2241 2297 2299
= 1 2140
refl 2241
law 2302
subst 2301 2241 0 2252 2303
subst 2293 2241 2288 2300 2304
mul0 157
law 2306
subst 2292 0 2288 2305 2307
mp 2289 2290 2308
* 140 6
= 2310 1
+ 58 6
* 140 5
+ 2313 140
= 2314 1
+ 60 6
+ 69 5
+ 2317 140
= 2318 1
+ 60 5
s 2320
+ 2317 17
s 2322
= 2323 1
+ 2257 1
s 2325
+ 2258 5
s 2327
= 2328 1
+ 2257 157
+ 2258 6
= 2331 1353
= 1 2255
refl 2236
law 2334
subst 2333 2236 2257 2274 2335
refl 2330
law 2337
subst 2332 2257 2236 2336 2338
= 1 2331
addS 2257 1
law 2341
subst 2340 2330 2326 2342 2338
subst 2329 2330 2283 2339 2343
= 2323 157
+ 2317 1
+ 2149 5
= 2346 2347
+ 2190 5
= 250 2349
all 2350
spec 29 59 348
spec 2351 1 2352
spec 2348 5 2353
refl 2321
law 2355
subst 2345 2320 2325 2354 2356
subst 2324 2326 2283 2344 2357
addS 60 5
law 2359
subst 2319 2321 2283 2358 2360
= 2314 1357
refl 2312
law 2363
subst 2362 58 60 348 2364
subst 2315 2316 2283 2361 2365
mulS 6 1
law 2367
subst 2311 2312 2283 2366 2368
intro 2369
gen 2370
mp 2286 2309 2371
gen 2372
mp 63 2281 2373
intro 2374
* 51 157
= 2376 157
imp 56 2377
all 2378
* 51 0
= 2380 0
ind 56
mul0 51
law 2383
mp 2381 2382 2384
* 51 6
= 2386 1
+ 55 51
+ 640 51
= 2389 1
+ 55 0
s 2391
+ 640 0
s 2393
= 2394 1
s 55
s 640
= 2397 157
refl 2396
law 2399
subst 2398 55 1 348 2400
= 2394 157
add0 55
law 2403
refl 2392
law 2405
subst 2402 2391 55 2404 2406
subst 2395 2396 157 2401 2407
addS 55 0
law 2409
subst 2390 2392 157 2408 2410
mulS 51 1
law 2412
subst 2387 2388 157 2411 2413
intro 2414
gen 2415
mp 2379 2385 2416
mp 57 2375 2417
intro 2418
* 5 51
= 2420 1
+ 2241 1
+ 2140 5
= 2423 1
= 2423 13
refl 2422
law 2426
subst 2425 2241 0 2252 2427
subst 2424 2 1 2084 2428
mulS 1 0
law 2430
subst 2421 2422 1 2429 2431
gen 2432
mp 54 2419 2433
intro 2434
* 0 157
= 2436 0
imp 49 2437
all 2438
* 0 0
= 2440 0
ind 49
mul0 0
law 2443
mp 2441 2442 2444
* 0 6
= 2446 1
+ 48 0
+ 2245 0
= 2449 1
add0 48
law 2451
subst 2450 48 0 348 2452
mulS 0 1
law 2454
subst 2447 2448 0 2453 2455
intro 2456
gen 2457
mp 2439 2445 2458
mp 50 2435 2459
intro 2460
= 97 25
= 96 17
imp 2462 2463
= 112 8
= 111 5
imp 2465 2466
all 2467
spec 40 17 348
spec 2468 5 2469
spec 2464 1 2470
= 130 1
= 1444 1
spec 14 5 849
subst 2473 13 8 2474 348
subst 2472 42 8 2475 1487
mp 36 2471 2476
intro 2477
gen 2478
gen 2479
gen 2480
mp 47 2461 2481
intro 2482
+ 17 157
= 2484 1351
imp 2485 37
imp 38 2486
all 2487
= 794 855
imp 2489 88
ind 38
subst 2074 855 1 859 348
subst 382 794 1 2492 1372
intro 2493
mp 2490 2491 2494
= 1439 9
inj 25 8
law 2497
+ 96 6
= 2499 1
subst 2500 1351 9 2224 348
= 1 2499
addS 17 1
law 2503
refl 2484
law 2505
subst 2502 2484 1439 2504 2506
subst 1442 2484 9 2501 2507
mp 2496 2498 2508
mp 36 348 2509
intro 2510
intro 2511
gen 2512
mp 2488 2495 2513
gen 2514
gen 2515
mp 41 2483 2516
intro 2517
+ 96 18
= 2519 1
+ 2090 5
= 2521 1
+ 2026 1
+ 17 96
+ 2524 1
+ 17 97
= 2525 2526
spec 1575 17 1576
spec 2527 1 2528
= 2521 13
spec 1455 5 1456
refl 19
law 2532
subst 2530 18 2026 2531 2533
subst 2522 2523 31 2529 2534
= 1 2521
+ 2090 1
+ 96 25
= 2537 2538
= 730 1979
all 2540
spec 23 17 348
spec 2541 5 2542
spec 2539 1 2543
subst 2536 19 20 2544 2533
subst 2520 19 31 2535 2545
gen 2546
gen 2547
gen 2548
mp 35 2518 2549
intro 2550
+ 17 13
+ 130 17
= 1 2553
spec 2541 1 2542
spec 1574 5 2555
refl 26
law 2557
subst 2554 26 2552 2556 2558
= 2519 97
refl 20
law 2561
subst 2560 8 13 1381 2562
subst 2520 2552 26 2559 2563
subst 2522 20 26 2564 2544
gen 2565
gen 2566
gen 2567
mp 30 2551 2568
intro 2569
+ 18 157
+ 17 1351
= 2571 2572
imp 21 2573
all 2574
+ 8 0
+ 5 855
= 2576 2577
ind 21
+ 18 0
= 2580 1
= 18 25
= 1 794
refl 855
law 2584
subst 2583 855 1 859 2585
refl 8
law 2587
subst 2582 1 855 2586 2588
add0 8
law 2590
subst 2581 8 2577 2589 2591
mp 2578 2579 2592
+ 2090 6
= 2594 1
s 19
s 2521
= 2597 1
s 20
s 2519
= 2600 1
+ 17 9
+ 96 2175
= 2603 97
= 1 1365
subst 2605 1351 9 2224 1412
refl 2602
law 2607
subst 2604 9 1351 2606 2608
= 1 2603
addS 17 8
law 2611
subst 2610 2602 2599 2612 2608
subst 2601 2602 2572 2609 2613
= 2597 157
refl 2596
law 2616
subst 2615 19 20 348 2617
subst 2598 2599 2572 2614 2618
addS 18 1
law 2620
subst 2595 2596 2572 2619 2621
intro 2622
gen 2623
mp 2575 2593 2624
gen 2625
gen 2626
mp 24 2570 2627
intro 2628
+ 157 5
= 1351 2630
imp 14 2631
all 2632
= 855 2
ind 14
+ 0 5
= 1 2636
refl 2
law 2638
subst 2637 2 1 2084 2639
subst 2072 1 2 2640 859
mp 2634 2635 2641
= 2175 1
s 13
+ 6 17
= 1 2645
spec 11 1 348
spec 10 5 2647
refl 2630
law 2649
subst 2646 2630 2644 2648 2650
= 2175 157
refl 9
law 2653
subst 2652 8 13 348 2654
subst 2643 2644 2630 2651 2655
subst 1366 9 2630 2656 2224
intro 2657
gen 2658
mp 2633 2642 2659
gen 2660
mp 16 2629 2661
intro 2662
+ 6 157
s 1351
= 2664 2665
imp 10 2666
all 2667
+ 157 0
= 2669 856
ind 10
+ 6 0
= 2672 1
subst 1315 1 855 2586 1340
add0 157
law 2675
subst 2673 157 856 2674 2676
mp 2670 2671 2677
+ 140 6
= 2679 1
s 7
s 1367
= 2682 1
s 9
s 2175
= 2685 157
refl 2684
law 2687
subst 2686 9 1351 2606 2688
= 2682 157
refl 2681
law 2691
subst 2690 7 9 348 2692
subst 2683 2684 2665 2689 2693
addS 6 1
law 2695
subst 2680 2681 2665 2694 2696
intro 2697
gen 2698
mp 2668 2678 2699
gen 2700
mp 12 2663 2701
intro 2702
+ 0 157
= 2704 157
imp 3 2705
all 2706
+ 0 0
= 2708 0
ind 3
add0 0
law 2711
mp 2709 2710 2712
+ 0 6
= 2714 1
s 2
s 2636
= 2717 157
refl 2716
law 2719
subst 2718 2 1 348 2720
addS 0 1
law 2722
subst 2715 2716 157 2721 2723
intro 2724
gen 2725
mp 2707 2713 2726
mp 4 2703 2727"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((n1 * n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((n2 * n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((n3 * n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((n4 * n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n4) * (Nat.succ n4))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = (((n1 * n2) + n3) + n4)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((n1 * n1) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n5 : Nat, (((n2 * n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n2) * (Nat.succ n2))))) → (((∃ n5 : Nat, (((n3 * n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))))) → (((∃ n5 : Nat, (((n4 * n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n4) * (Nat.succ n4))))) → (∃ n5 : Nat, ((n0 + n5) = (((n1 * n2) + n3) + n4)))))))))))) :=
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
