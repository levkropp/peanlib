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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
* 0 0
+ 9 1
v n4
= 10 11
imp 12 5
all 13
imp 14 5
s 11
+ 16 1
s 0
* 18 18
= 17 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 15 24
imp 25 5
* 3 3
+ 27 1
v n3
= 28 29
imp 30 5
all 31
imp 32 5
s 29
+ 34 1
s 3
* 36 36
= 35 37
imp 38 5
all 39
imp 40 5
imp 41 5
imp 33 42
imp 43 5
imp 44 8
imp 26 45
all 46
all 47
imp 8 48
all 49
all 50"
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
= 2 5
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
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 17
+ 136 1
= 137 6
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 7 5
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 1 0
imp 151 89
s 1
= 5 153
imp 154 89
all 155
imp 156 89
imp 152 157
all 158
imp 98 89
= 8 17
imp 161 89
all 162
imp 163 89
imp 160 164
all 165
all 166
imp 94 89
= 137 5
imp 169 89
all 170
imp 171 89
imp 168 172
imp 98 173
all 174
all 175
= 7 17
imp 177 89
all 178
imp 179 89
imp 160 180
all 181
all 182
imp 172 89
imp 184 164
all 185
all 186
* 17 17
+ 188 1
= 189 102
imp 190 89
all 191
imp 192 89
* 5 5
+ 194 1
= 195 102
imp 196 89
all 197
imp 198 89
s 102
+ 200 1
* 6 6
= 201 202
imp 203 89
all 204
imp 205 89
imp 206 89
imp 199 207
imp 208 89
imp 209 98
imp 193 210
all 211
all 212
all 213
* 102 102
+ 215 1
= 216 117
imp 217 89
all 218
imp 219 89
= 195 117
imp 221 89
all 222
imp 223 89
s 117
+ 225 1
= 226 202
imp 227 89
all 228
imp 229 89
imp 230 89
imp 224 231
imp 232 89
imp 233 111
imp 220 234
v n5
= 189 236
imp 237 89
all 238
imp 239 89
= 195 236
imp 241 89
all 242
imp 243 89
s 236
+ 245 1
= 246 202
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
imp 253 98
imp 240 254
all 255
hyp
spec 213 17 257
spec 256 5 258
spec 235 1 259
= 189 117
imp 261 89
all 262
imp 263 89
= 216 236
imp 265 89
all 266
imp 267 89
+ 236 1
= 269 5
imp 270 89
all 271
imp 272 89
= 216 5
imp 274 89
all 275
imp 276 89
imp 273 277
imp 268 278
* 117 117
+ 280 1
= 281 17
imp 282 89
all 283
imp 284 89
= 281 5
imp 286 89
all 287
imp 288 89
imp 98 289
imp 285 290
all 291
spec 115 194 257
spec 292 102 293
spec 279 17 294
* 136 136
= 226 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 264 301
mp 264 257 257
intro 303
intro 304
mp 302 257 305
intro 306
dne 307
mp 264 295 308
mp 122 309 257
mp 193 260 310
mp 209 311 257
intro 312
intro 313
gen 314
gen 315
intro 316
gen 317
gen 318
intro 319
imp 180 89
spec 186 1 257
spec 185 5 322
= 201 102
imp 324 89
all 325
imp 326 89
spec 149 17 257
+ 202 1
= 329 102
imp 330 89
all 331
imp 332 89
+ 296 1
= 334 5
imp 335 89
all 336
imp 337 89
= 226 5
imp 339 89
all 340
imp 341 89
imp 338 342
imp 300 343
= 246 17
imp 345 89
all 346
imp 347 89
= 246 5
imp 349 89
all 350
imp 351 89
imp 98 352
imp 348 353
all 354
* 153 153
spec 115 136 257
spec 355 356 357
spec 344 17 358
mp 206 257 257
intro 360
intro 361
mp 208 257 362
intro 363
dne 364
mp 206 359 365
= 329 188
imp 367 89
all 368
imp 369 89
= 334 215
imp 371 89
all 372
imp 373 89
imp 277 338
imp 374 375
* 200 200
+ 377 1
= 378 17
imp 379 89
all 380
imp 381 89
= 378 5
imp 383 89
all 384
imp 385 89
imp 98 386
imp 382 387
all 388
spec 115 356 257
spec 389 194 390
spec 376 17 391
= 137 102
imp 393 89
all 394
imp 395 89
= 334 125
imp 397 89
all 398
imp 399 89
imp 172 400
imp 396 401
= 201 117
imp 403 89
all 404
imp 405 89
* 200 17
+ 407 1
* 117 5
= 408 409
imp 410 89
all 411
imp 412 89
imp 98 413
imp 406 414
all 415
= 226 102
imp 417 89
all 418
imp 419 89
* 225 17
+ 421 1
= 422 125
imp 423 89
all 424
imp 425 89
imp 98 426
imp 420 427
all 428
all 429
spec 134 153 257
spec 430 5 431
spec 416 153 432
spec 402 5 433
mp 180 434 257
mp 180 435 257
mp 370 392 436
mp 193 437 257
mp 333 366 438
mp 327 328 439
intro 440
mp 321 323 441
intro 442
intro 443
gen 444
gen 445
gen 446
mp 214 320 447
intro 448
imp 164 89
spec 182 1 257
spec 181 5 451
mp 450 452 257
mp 172 257 453
intro 454
dne 455
intro 456
gen 457
gen 458
mp 187 449 459
intro 460
= 1 5
imp 462 89
spec 175 1 257
spec 174 5 464
imp 111 89
= 8 102
imp 467 89
all 468
imp 469 89
imp 466 470
spec 166 5 257
spec 471 1 472
mp 160 473 257
mp 164 465 474
= 17 1
imp 476 111
spec 100 5 257
spec 477 1 478
refl 1
law 480
subst 462 1 5 257 481
mp 94 479 482
mp 98 257 483
intro 484
mp 463 475 485
intro 486
gen 487
gen 488
mp 183 461 489
intro 490
= 201 17
imp 492 89
all 493
imp 494 89
spec 158 1 257
mp 152 496 257
spec 418 1 257
+ 225 5
= 499 1
+ 102 5
= 1 102
+ 117 17
= 1 503
refl 501
law 505
subst 504 501 17 257 506
refl 17
law 508
subst 502 17 501 507 509
= 499 118
= 1 17
refl 5
law 513
subst 512 5 153 257 514
+ 1 102
+ 51 516
+ 102 153
+ 117 6
= 1 519
= 519 1
+ 51 1
+ 102 522
+ 51 5
+ 117 524
= 525 1
+ 51 103
+ 117 5
+ 51 528
= 529 522
+ 1 117
= 118 531
spec 15 102 257
spec 532 1 533
refl 527
law 535
subst 530 103 516 534 536
+ 117 522
+ 51 118
= 538 539
+ 236 8
+ 5 269
= 541 542
all 543
spec 34 102 257
spec 544 51 545
spec 540 1 546
subst 526 527 517 537 547
= 519 118
= 6 1
+ 1 51
spec 15 1 257
spec 14 51 552
+ 5 51
= 1 554
= 554 1
+ 1 0
s 557
+ 5 0
s 559
= 560 153
add0 1
law 562
refl 558
law 564
subst 561 557 1 563 565
addS 1 0
law 567
subst 556 558 153 566 568
refl 551
law 570
subst 555 551 153 569 571
subst 550 551 522 553 572
refl 518
law 574
subst 549 153 522 573 575
subst 521 523 517 548 576
subst 520 518 517 577 575
+ 51 102
+ 579 1
+ 51 117
+ 581 5
= 582 1
+ 581 1
= 584 539
+ 524 1
+ 51 8
= 586 587
all 588
spec 23 51 257
spec 589 102 590
spec 585 1 591
subst 583 527 517 537 592
= 499 13
= 225 1
+ 102 51
spec 532 51 533
+ 117 51
= 1 598
= 598 1
+ 102 0
s 601
+ 117 0
s 603
= 604 153
add0 102
law 606
refl 602
law 608
subst 605 601 102 607 609
addS 102 0
law 611
subst 600 602 200 610 612
refl 596
law 614
subst 599 596 200 613 615
subst 595 596 579 597 616
refl 201
law 618
subst 594 200 579 617 619
subst 500 580 517 593 620
subst 500 517 518 578 621
subst 511 153 5 515 622
subst 500 501 17 510 623
mp 492 498 624
intro 625
mp 420 257 626
intro 627
gen 628
mp 156 497 629
intro 630
dne 631
mp 495 257 632
intro 633
= 102 1
= 102 103
subst 462 1 0 257 481
= 1 601
+ 17 0
add0 17
law 640
refl 639
law 642
subst 638 639 17 641 643
subst 636 0 1 637 644
subst 635 25 5 257 645
mp 37 257 646
intro 647
dne 648
mp 495 257 649
intro 650
mp 152 634 651
intro 652
dne 653
mp 495 257 654
intro 655
gen 656
mp 97 257 657
intro 658
dne 659
intro 660
intro 661
gen 662
gen 663
mp 176 491 664
intro 665
= 8 136
imp 667 89
all 668
imp 669 89
imp 184 670
all 671
imp 166 672
all 673
imp 92 89
= 8 0
imp 676 89
all 677
imp 678 89
imp 675 679
all 680
ind 166
spec 92 1 257
mp 92 257 683
intro 684
dne 685
intro 686
gen 687
mp 681 682 688
= 25 200
imp 690 89
all 691
imp 692 89
= 8 225
imp 694 89
all 695
imp 696 89
spec 143 1 257
spec 142 17 698
= 118 5
imp 700 89
all 701
imp 702 89
imp 703 89
= 8 117
imp 705 89
all 706
imp 707 89
imp 704 708
spec 709 1 257
= 226 6
imp 711 89
all 712
imp 713 89
imp 703 714
spec 143 17 257
spec 715 1 716
mp 111 717 257
subst 342 153 5 515 718
mp 495 257 719
intro 720
mp 466 710 721
mp 470 699 722
subst 697 153 5 515 723
mp 693 257 724
intro 725
gen 726
mp 156 497 727
intro 728
dne 729
mp 670 257 730
intro 731
= 8 200
imp 733 89
all 734
imp 735 89
spec 92 6 257
subst 736 0 1 637 737
mp 670 257 738
intro 739
mp 152 732 740
intro 741
dne 742
intro 743
gen 744
intro 745
gen 746
mp 674 689 747
mp 167 666 748
intro 749
= 153 0
imp 751 89
= 6 153
imp 753 89
all 754
imp 755 89
imp 752 756
imp 158 757
all 758
= 0 0
imp 760 89
= 0 153
imp 762 89
all 763
imp 764 89
imp 761 765
ind 158
refl 0
law 768
mp 760 257 769
intro 770
dne 771
intro 772
mp 766 767 773
= 153 153
spec 754 1 257
refl 153
law 777
mp 775 776 778
intro 779
intro 780
intro 781
gen 782
mp 759 774 783
mp 159 750 784
intro 785
nz 1
law 787
+ 5 153
= 789 559
+ 1 6
= 791 557
= 6 0
imp 792 793
+ 1 136
= 795 13
= 136 5
imp 796 797
all 798
spec 46 153 257
spec 799 0 800
spec 794 5 801
+ 17 6
= 803 1
+ 136 5
= 805 1
= 1 639
add0 5
law 808
refl 559
law 810
subst 807 559 5 809 811
subst 806 5 559 812 257
+ 51 13
= 1 805
+ 51 17
+ 816 5
= 817 1
+ 51 18
= 819 522
= 25 42
spec 15 5 257
spec 821 1 822
refl 587
law 824
subst 820 8 13 823 825
+ 816 1
+ 51 25
= 827 828
spec 589 5 590
spec 829 1 830
subst 818 587 814 826 831
= 805 13
= 136 1
spec 821 51 822
+ 17 51
= 1 836
= 836 1
s 639
= 839 153
refl 560
law 841
subst 840 559 5 809 842
addS 5 0
law 844
subst 838 560 6 843 845
refl 554
law 847
subst 837 554 6 846 848
subst 834 554 524 835 849
refl 7
law 851
subst 833 6 524 850 852
subst 806 586 814 832 853
subst 815 7 814 854 852
+ 5 522
+ 17 524
= 857 1
+ 17 522
= 859 828
+ 102 8
+ 5 103
= 861 862
all 863
spec 34 5 257
spec 864 51 865
spec 860 1 866
subst 858 587 814 826 867
= 803 25
refl 789
law 870
subst 869 153 522 573 871
subst 804 856 814 868 872
subst 804 814 7 855 873
subst 804 7 559 813 874
mp 790 802 875
mp 751 788 876
mp 89 257 877
intro 878
gen 879
mp 147 257 880
intro 881
dne 882
intro 883
gen 884
mp 150 786 885
intro 886
= 201 136
imp 888 89
all 889
imp 890 89
spec 889 1 257
+ 200 5
= 893 153
= 1 501
refl 25
law 896
subst 895 25 5 257 897
subst 512 5 25 898 514
= 893 1
+ 51 42
s 25
s 501
= 1 903
= 903 1
+ 42 51
+ 5 102
+ 907 51
= 908 1
+ 1 816
= 856 587
spec 34 1 257
spec 33 51 912
spec 911 17 913
+ 1 836
+ 5 596
= 916 8
= 103 516
spec 15 17 257
spec 918 51 919
refl 915
law 921
subst 917 836 816 920 922
+ 907 1
= 924 862
spec 23 1 257
spec 22 17 926
spec 925 51 927
subst 909 915 910 923 928
subst 909 910 901 914 929
s 42
= 1 908
+ 42 0
s 933
+ 907 0
s 935
= 936 153
add0 42
law 938
refl 934
law 940
subst 937 933 42 939 941
addS 42 0
law 943
subst 909 934 931 942 944
refl 906
law 946
subst 932 906 931 945 947
= 903 153
spec 918 1 919
refl 902
law 951
subst 949 25 42 950 952
subst 905 931 906 948 953
subst 905 906 901 930 954
subst 904 902 901 955 952
+ 579 5
= 957 1
+ 51 501
= 959 522
refl 828
law 961
subst 960 25 42 950 962
= 580 527
spec 589 17 590
spec 964 1 965
subst 958 828 901 963 966
= 893 13
= 200 1
= 1 596
= 596 1
= 602 153
refl 839
law 973
subst 972 639 17 641 974
addS 17 0
law 976
subst 971 839 136 975 977
refl 836
law 979
subst 970 836 136 978 980
subst 969 836 816 920 981
refl 137
law 983
subst 968 136 816 982 984
subst 900 827 901 967 985
subst 900 901 902 956 986
subst 894 25 5 899 987
mp 138 892 988
intro 989
mp 891 257 990
intro 991
gen 992
mp 97 257 993
intro 994
dne 995
intro 996
gen 997
gen 998
mp 144 887 999
intro 1000
* 236 102
+ 1002 1
= 1003 123
imp 1004 89
all 1005
imp 1006 89
v n6
* 1008 117
+ 1009 1
= 1010 1002
imp 1011 89
all 1012
imp 1013 89
* 5 102
* 117 1
+ 1015 1016
+ 1002 1017
= 1018 123
spec 1012 1017 257
* 17 117
+ 1021 64
+ 1009 1022
* 1 102
= 1023 1024
+ 236 5
= 1 236
+ 1008 17
= 1 1028
refl 1026
law 1030
subst 1029 1026 117 257 1031
refl 117
law 1033
subst 1027 117 1026 1032 1034
* 1028 5
+ 1021 1036
+ 1009 1037
* 1028 1
= 1038 1039
= 1 528
refl 103
law 1042
subst 1041 103 17 257 1043
subst 502 17 103 1044 509
= 1038 1
* 1 236
* 102 236
+ 1015 1048
+ 1047 1049
+ 64 1050
* 1026 103
* 1028 528
= 1 1053
= 1053 1
+ 5 236
* 1056 516
+ 17 1008
+ 5 117
* 1058 1059
= 1060 1
+ 64 1015
+ 1047 1048
+ 1062 1063
* 5 17
+ 1065 1021
* 5 1008
* 117 1008
+ 1067 1068
+ 1066 1069
= 1070 1
+ 1015 1063
+ 64 1072
+ 1021 1069
+ 1065 1074
+ 1065 1
= 1075 1076
+ 1067 1
+ 1021 1078
+ 1021 1
+ 1067 1080
= 1079 1081
+ 1048 8
+ 1048 1
+ 5 1084
= 1083 1085
all 1086
spec 34 1015 257
spec 1087 1047 1088
spec 1082 1048 1089
refl 1073
law 1091
subst 1077 1072 1050 1090 1092
+ 1066 1
+ 1065 1080
= 1094 1095
* 17 102
+ 1097 5
+ 1098 1
+ 1097 8
= 1099 1100
all 1101
spec 23 64 257
spec 1102 1015 1103
spec 1096 1063 1104
subst 1071 1073 1051 1093 1105
* 5 516
* 236 516
+ 1107 1108
* 17 1059
* 1008 1059
+ 1110 1111
= 1112 1
+ 1062 1108
+ 1066 1111
= 1115 1094
= 1111 1
* 236 1
+ 1118 1002
* 1008 5
+ 1120 1009
= 1121 1
+ 1047 1002
+ 1067 1009
= 1124 1078
* 1008 1
* 1 1008
= 1126 1127
spec 66 236 257
spec 1128 102 1129
refl 1123
law 1131
subst 1125 1002 1048 1130 1132
+ 1 1009
= 1121 1134
spec 1128 1 1129
refl 1119
law 1137
subst 1135 1118 1047 1136 1138
subst 1122 1123 1063 1133 1139
* 1008 8
+ 1120 1126
= 1141 1142
v n7
* 1144 8
* 1144 5
* 1144 1
+ 1146 1147
= 1145 1148
all 1149
spec 74 236 257
spec 1150 1 1151
spec 1143 102 1152
subst 1117 1119 1063 1140 1153
refl 1114
law 1155
subst 1116 1108 1063 1154 1156
+ 1 1111
= 1112 1158
= 1110 1
+ 59 1015
+ 69 1021
+ 1 1021
= 1162 1163
* 1 17
= 70 1165
spec 66 5 257
spec 1166 1 1167
refl 1161
law 1169
subst 1164 59 64 1168 1170
* 102 8
* 102 1
+ 125 1173
= 1172 1174
all 1175
spec 74 5 257
spec 1176 1 1177
spec 72 102 1178
subst 1160 1161 1062 1171 1179
refl 1109
law 1181
subst 1159 1107 1062 1180 1182
subst 1113 1114 1064 1157 1183
* 1058 1
+ 70 1126
= 1185 1186
* 501 1
+ 1173 59
= 1188 1189
all 1190
spec 80 5 257
spec 1191 236 1192
spec 1187 516 1193
subst 1061 1109 1064 1184 1194
subst 1061 1064 1051 1106 1195
* 1056 103
* 1058 528
= 1198 1185
refl 1197
law 1200
subst 1199 103 516 534 1201
* 1 528
= 1053 1203
+ 1008 1
+ 1 1008
= 1205 1206
spec 15 236 257
spec 1207 5 1208
refl 1052
law 1210
subst 1204 1026 1056 1209 1211
subst 1055 1197 1057 1202 1212
subst 1055 1057 1051 1196 1213
subst 1054 1052 1051 1214 1211
+ 1047 1015
+ 64 1216
+ 1048 1217
+ 1067 1021
+ 1065 1219
+ 1068 1220
= 1221 1
+ 1048 1216
+ 64 1223
+ 1068 1219
+ 1065 1225
= 1226 1076
= 1225 1
+ 1048 1015
+ 1047 1229
+ 1068 1021
+ 1067 1231
= 1232 1078
+ 1068 1
+ 1 1068
= 1234 1235
spec 15 1048 257
spec 1236 1015 1237
refl 1230
law 1239
subst 1233 1229 1049 1238 1240
+ 1068 1078
+ 1067 1234
= 1242 1243
* 236 1144
+ 1245 8
+ 1245 1
+ 5 1247
= 1246 1248
all 1249
spec 34 1048 257
spec 1250 1047 1251
spec 1244 1015 1252
subst 1228 1230 1050 1241 1253
refl 1224
law 1255
subst 1227 1223 1050 1254 1256
+ 1068 1076
+ 1065 1234
= 1258 1259
spec 1250 64 1251
spec 1260 1216 1261
subst 1222 1224 1051 1257 1262
* 1026 1
+ 1015 1264
+ 1048 1265
+ 1068 1037
= 1267 1234
= 1037 1
+ 64 1047
+ 1015 1270
+ 1065 1067
+ 1021 1272
= 1273 1
+ 1015 1047
+ 64 1275
+ 1021 1067
+ 1065 1277
= 1278 1076
= 1080 1163
spec 15 1015 257
spec 1280 1047 1281
refl 1276
law 1283
subst 1279 1275 1216 1282 1284
+ 1021 1076
= 1286 1095
spec 1087 64 1088
spec 1287 1047 1288
subst 1274 1276 1217 1285 1289
= 1037 1080
= 1036 1
* 1056 1
* 1058 5
= 1294 1
+ 59 1118
+ 69 1120
= 1297 1
+ 64 1118
+ 1065 1120
= 1300 1076
refl 1299
law 1302
subst 1301 1118 1047 1136 1303
+ 1 1120
= 1297 1305
refl 1296
law 1307
subst 1306 59 64 1168 1308
subst 1298 1299 1270 1304 1309
spec 1187 1 1193
subst 1295 1296 1270 1310 1311
= 1036 64
refl 1264
law 1314
subst 1313 1026 1056 1209 1315
subst 1292 1293 1270 1312 1316
refl 1265
law 1318
subst 1291 1264 1270 1317 1319
subst 1269 1271 1217 1290 1320
refl 1266
law 1322
subst 1268 1265 1217 1321 1323
+ 1 1037
= 1038 1325
+ 1002 1265
refl 1327
law 1328
subst 1326 1002 1048 1130 1329
subst 1046 1266 1218 1324 1330
subst 1046 1218 1051 1263 1331
subst 1046 1051 1052 1215 1332
subst 1040 103 17 1045 1333
subst 1025 1026 117 1035 1334
mp 1019 1020 1335
intro 1336
mp 1014 257 1337
intro 1338
gen 1339
mp 106 257 1340
intro 1341
dne 1342
mp 1007 257 1343
intro 1344
gen 1345
mp 121 257 1346
intro 1347
dne 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
gen 1354
mp 135 1001 1355
intro 1356
= 118 17
imp 1358 89
all 1359
imp 1360 89
= 269 102
imp 1362 89
all 1363
imp 1364 89
+ 117 8
= 1366 17
spec 1363 8 257
+ 236 18
= 1369 1
= 1369 13
= 1 117
+ 236 17
= 1 1373
refl 528
law 1375
subst 1374 528 102 257 1376
refl 102
law 1378
subst 1372 102 528 1377 1379
+ 1 1059
+ 528 1
+ 1373 5
= 1 1383
= 1383 1
+ 1059 1
+ 17 236
+ 1387 5
= 1388 1
+ 5 531
spec 864 1 865
spec 32 117 1391
+ 5 118
+ 17 1026
= 1394 25
+ 1 236
= 269 1396
spec 15 117 257
spec 1397 1 1398
refl 1393
law 1400
subst 1395 118 531 1399 1401
+ 1387 1
+ 17 269
= 1403 1404
+ 501 1
= 1406 861
all 1407
spec 23 5 257
spec 1408 117 1409
spec 1405 1 1410
subst 1389 1393 1390 1402 1411
subst 1389 1390 1381 1392 1412
= 1383 13
spec 1397 5 1398
refl 1382
law 1416
subst 1414 528 1059 1415 1417
subst 1385 1386 1381 1413 1418
subst 1384 1382 1381 1419 1417
+ 117 13
+ 5 17
+ 236 1422
= 1423 1
+ 1 528
+ 5 1373
= 1426 8
refl 1425
law 1428
subst 1427 528 1059 1415 1429
+ 1008 8
+ 5 1205
= 1431 1432
all 1433
spec 34 117 257
spec 1434 1 1435
spec 543 5 1436
subst 1424 1425 1381 1430 1437
= 1369 269
refl 1366
law 1440
subst 1439 8 13 823 1441
subst 1370 1421 1381 1438 1442
subst 1370 1381 1382 1420 1443
subst 1371 528 102 1380 1444
subst 1370 103 17 1045 1445
mp 1367 1368 1446
intro 1447
mp 1365 257 1448
intro 1449
gen 1450
mp 106 257 1451
intro 1452
dne 1453
mp 1361 257 1454
intro 1455
gen 1456
mp 106 257 1457
intro 1458
dne 1459
intro 1460
intro 1461
gen 1462
gen 1463
gen 1464
mp 116 1357 1465
intro 1466
= 559 1
spec 96 0 257
= 639 1
subst 1470 5 1 257 809
mp 1468 1469 1471
intro 1472
intro 1473
gen 1474
gen 1475
mp 101 1467 1476
intro 1477
spec 90 1 257
spec 3 1 257
mp 3 1479 1480
intro 1481
gen 1482
mp 93 1478 1483
intro 1484
* 69 153
* 5 153
* 17 1487
= 1486 1488
imp 84 1489
all 1490
* 59 0
* 1 0
* 5 1493
= 1492 1494
ind 84
* 69 0
= 1497 1
= 0 1
* 5 0
* 17 0
= 1501 70
= 1 1500
mul0 1
law 1504
refl 1493
law 1506
subst 1503 1493 0 1505 1507
refl 1500
law 1509
subst 1502 0 1493 1508 1510
= 1 1501
mul0 5
law 1513
subst 1512 1500 0 1514 1510
subst 1499 1500 1494 1511 1515
mul0 59
law 1517
subst 1498 0 1494 1516 1518
mp 1495 1496 1519
* 102 17
* 1521 6
= 1522 1
+ 82 69
* 1521 5
+ 1525 1521
= 1526 1
+ 83 69
* 102 69
+ 1529 1521
= 1530 1
+ 59 5
* 17 1532
+ 69 17
* 102 1534
= 1535 1173
* 17 6
= 1 1537
mulS 5 1
law 1539
refl 1487
law 1541
subst 1538 1487 1532 1540 1542
refl 1533
law 1544
subst 1536 1532 1487 1543 1545
= 1 1535
+ 69 1
* 102 1548
+ 1529 1173
= 1549 1550
* 117 8
+ 409 1016
= 1552 1553
all 1554
spec 74 17 257
spec 1555 59 1556
spec 1551 5 1557
subst 1547 1533 1528 1558 1545
subst 1531 1533 1488 1546 1559
+ 1 1521
= 1526 1561
refl 1524
law 1563
subst 1562 82 83 257 1564
subst 1527 1528 1488 1560 1565
mulS 69 1
law 1567
subst 1523 1524 1488 1566 1568
intro 1569
gen 1570
mp 1491 1520 1571
gen 1572
gen 1573
mp 87 1485 1574
intro 1575
+ 102 17
* 1577 5
= 1578 1
* 1 18
* 5 1577
= 1581 1
+ 1165 64
+ 1015 1065
= 1584 1
+ 70 64
+ 125 1065
+ 125 1
= 1587 1588
spec 66 1 257
spec 65 5 1590
refl 1586
law 1592
subst 1589 64 59 1591 1593
+ 1 1065
= 1584 1595
spec 65 17 1590
refl 1583
law 1598
subst 1596 1165 70 1597 1599
subst 1585 1586 77 1594 1600
* 5 103
+ 1015 59
= 1602 1603
spec 74 1 257
spec 73 17 1605
spec 1604 5 1606
subst 1582 1583 77 1601 1607
* 1577 1
* 1 1577
= 1609 1610
spec 66 18 257
spec 1611 1 1612
subst 1579 1580 77 1608 1613
gen 1614
gen 1615
gen 1616
mp 81 1576 1617
intro 1618
* 17 789
* 17 153
+ 69 1621
= 1620 1622
imp 72 1623
all 1624
* 5 557
+ 59 1500
= 1626 1627
ind 72
* 17 559
= 1630 1
= 69 1
+ 59 0
+ 69 0
= 1634 1548
refl 1633
law 1636
subst 1635 0 1500 1515 1637
= 1 1634
add0 59
law 1640
subst 1639 1633 59 1641 1637
subst 1632 1633 1627 1638 1642
= 1630 70
refl 1626
law 1645
subst 1644 557 1 563 1646
subst 1631 59 1627 1643 1647
mp 1628 1629 1648
* 102 803
= 1650 1
* 17 9
s 18
* 102 1653
= 1654 1
+ 68 17
* 102 18
+ 1657 102
= 1658 1
+ 71 17
+ 1521 125
+ 1661 102
= 1662 1
+ 70 17
+ 69 1664
+ 125 102
+ 1521 1666
+ 1521 1
= 1667 1668
* 102 6
= 1 1670
mulS 17 1
law 1672
refl 1621
law 1674
subst 1671 1621 1664 1673 1675
refl 1665
law 1677
subst 1669 1664 1621 1676 1678
+ 1661 1
+ 1521 1588
= 1680 1681
* 117 102
+ 1683 5
+ 1684 1
+ 1683 8
= 1685 1686
all 1687
spec 23 69 257
spec 1688 70 1689
spec 1682 17 1690
subst 1663 1665 1622 1679 1691
= 1658 516
refl 1656
law 1694
subst 1693 68 71 257 1695
subst 1659 1660 1622 1692 1696
mulS 17 8
law 1698
subst 1655 1656 1622 1697 1699
= 1650 1173
addS 5 1
law 1702
refl 1620
law 1704
subst 1701 789 9 1703 1705
subst 1651 1652 1622 1700 1706
intro 1707
gen 1708
mp 1625 1649 1709
gen 1710
gen 1711
mp 75 1619 1712
intro 1713
* 153 5
= 1487 1715
imp 65 1716
all 1717
= 1493 48
ind 65
= 1500 1
* 0 5
= 1 1722
spec 49 1 257
refl 48
law 1725
subst 1723 48 0 1724 1726
subst 1721 0 48 1727 1505
mp 1719 1720 1728
= 1537 1
= 1534 1
+ 64 5
* 6 17
= 1 1733
spec 62 1 257
spec 61 5 1735
refl 1715
law 1737
subst 1734 1715 1732 1736 1738
= 1534 42
refl 1532
law 1741
subst 1740 59 64 257 1742
subst 1731 1732 1715 1739 1743
subst 1730 1532 1715 1744 1540
intro 1745
gen 1746
mp 1718 1729 1747
gen 1748
mp 67 1714 1749
intro 1750
* 6 153
+ 1487 153
= 1752 1753
imp 61 1754
all 1755
* 153 0
+ 1493 0
= 1757 1758
ind 61
* 6 0
= 1761 1
+ 1500 0
= 1 1763
add0 1493
law 1765
refl 1758
law 1767
subst 1764 1758 1493 1766 1768
subst 1499 1493 1758 1769 1508
mul0 153
law 1771
subst 1762 0 1758 1770 1772
mp 1759 1760 1773
* 136 6
= 1775 1
+ 58 6
* 136 5
+ 1778 136
= 1779 1
+ 60 6
+ 69 5
+ 1782 136
= 1783 1
+ 60 5
s 1785
+ 1782 17
s 1787
= 1788 1
+ 1532 1
s 1790
+ 1534 5
s 1792
= 1793 1
+ 1532 153
+ 1534 6
= 1796 791
refl 1795
law 1798
subst 1797 1532 1487 1543 1799
= 1 1796
addS 1532 1
law 1802
subst 1801 1795 1791 1803 1799
subst 1794 1795 1753 1800 1804
= 1788 153
+ 1782 1
+ 1548 5
= 1807 1808
+ 1521 5
+ 1810 1
+ 1668 5
= 1811 1812
all 1813
spec 29 59 257
spec 1814 1 1815
spec 1809 5 1816
refl 1786
law 1818
subst 1806 1785 1790 1817 1819
subst 1789 1791 1753 1805 1820
addS 60 5
law 1822
subst 1784 1786 1753 1821 1823
= 1779 795
refl 1777
law 1826
subst 1825 58 60 257 1827
subst 1780 1781 1753 1824 1828
mulS 6 1
law 1830
subst 1776 1777 1753 1829 1831
intro 1832
gen 1833
mp 1756 1774 1834
gen 1835
mp 63 1751 1836
intro 1837
* 51 153
= 1839 153
imp 56 1840
all 1841
* 51 0
= 1843 0
ind 56
mul0 51
law 1846
mp 1844 1845 1847
* 51 6
= 1849 1
+ 55 51
* 51 5
+ 1852 51
= 1853 1
+ 55 0
s 1855
+ 1852 0
s 1857
= 1858 1
s 55
s 1852
= 1861 153
refl 1860
law 1863
subst 1862 55 1 257 1864
= 1858 153
add0 55
law 1867
refl 1856
law 1869
subst 1866 1855 55 1868 1870
subst 1859 1860 153 1865 1871
addS 55 0
law 1873
subst 1854 1856 153 1872 1874
mulS 51 1
law 1876
subst 1850 1851 153 1875 1877
intro 1878
gen 1879
mp 1842 1848 1880
mp 57 1838 1881
intro 1882
* 5 51
= 1884 1
+ 1493 1
+ 1500 5
= 1887 1
= 1887 13
refl 1886
law 1890
subst 1889 1493 0 1505 1891
subst 1888 2 1 1480 1892
mulS 1 0
law 1894
subst 1885 1886 1 1893 1895
gen 1896
mp 54 1883 1897
intro 1898
* 0 153
= 1900 0
imp 49 1901
all 1902
* 0 0
= 1904 0
ind 49
mul0 0
law 1907
mp 1905 1906 1908
* 0 6
= 1910 1
+ 48 0
+ 1722 0
= 1913 1
add0 48
law 1915
subst 1914 48 0 257 1916
mulS 0 1
law 1918
subst 1911 1912 0 1917 1919
intro 1920
gen 1921
mp 1903 1909 1922
mp 50 1899 1923
intro 1924
= 103 25
= 102 17
imp 1926 1927
= 118 8
= 117 5
imp 1929 1930
all 1931
spec 40 17 257
spec 1932 5 1933
spec 1928 1 1934
= 501 1
= 907 1
spec 14 5 552
subst 1937 13 8 1938 257
subst 1936 42 8 1939 950
mp 36 1935 1940
intro 1941
gen 1942
gen 1943
gen 1944
mp 47 1925 1945
intro 1946
+ 17 153
= 1948 789
imp 1949 37
imp 38 1950
all 1951
= 559 557
imp 1953 94
ind 38
subst 1470 557 1 563 257
subst 476 559 1 1956 812
intro 1957
mp 1954 1955 1958
= 902 9
inj 25 8
law 1961
+ 102 6
= 1963 1
subst 1964 789 9 1703 257
= 1 1963
addS 17 1
law 1967
refl 1948
law 1969
subst 1966 1948 902 1968 1970
subst 905 1948 9 1965 1971
mp 1960 1962 1972
mp 36 257 1973
intro 1974
intro 1975
gen 1976
mp 1952 1959 1977
gen 1978
gen 1979
mp 41 1947 1980
intro 1981
+ 102 18
= 1983 1
+ 1577 5
= 1985 1
+ 1422 1
+ 17 102
+ 1988 1
+ 17 103
= 1989 1990
spec 1408 17 1409
spec 1991 1 1992
= 1985 13
spec 918 5 919
refl 19
law 1996
subst 1994 18 1422 1995 1997
subst 1986 1987 31 1993 1998
= 1 1985
+ 1577 1
+ 102 25
= 2001 2002
= 1382 1366
all 2004
spec 23 17 257
spec 2005 5 2006
spec 2003 1 2007
subst 2000 19 20 2008 1997
subst 1984 19 31 1999 2009
gen 2010
gen 2011
gen 2012
mp 35 1982 2013
intro 2014
+ 17 13
+ 501 17
= 1 2017
spec 2005 1 2006
spec 1407 5 2019
refl 26
law 2021
subst 2018 26 2016 2020 2022
= 1983 103
refl 20
law 2025
subst 2024 8 13 823 2026
subst 1984 2016 26 2023 2027
subst 1986 20 26 2028 2008
gen 2029
gen 2030
gen 2031
mp 30 2015 2032
intro 2033
+ 18 153
+ 17 789
= 2035 2036
imp 21 2037
all 2038
+ 8 0
+ 5 557
= 2040 2041
ind 21
+ 18 0
= 2044 1
= 18 25
= 1 559
refl 557
law 2048
subst 2047 557 1 563 2049
refl 8
law 2051
subst 2046 1 557 2050 2052
add0 8
law 2054
subst 2045 8 2041 2053 2055
mp 2042 2043 2056
+ 1577 6
= 2058 1
s 19
s 1985
= 2061 1
s 20
s 1983
= 2064 1
+ 17 9
+ 102 1653
= 2067 103
= 1 803
subst 2069 789 9 1703 871
refl 2066
law 2071
subst 2068 9 789 2070 2072
= 1 2067
addS 17 8
law 2075
subst 2074 2066 2063 2076 2072
subst 2065 2066 2036 2073 2077
= 2061 153
refl 2060
law 2080
subst 2079 19 20 257 2081
subst 2062 2063 2036 2078 2082
addS 18 1
law 2084
subst 2059 2060 2036 2083 2085
intro 2086
gen 2087
mp 2039 2057 2088
gen 2089
gen 2090
mp 24 2034 2091
intro 2092
+ 153 5
= 789 2094
imp 14 2095
all 2096
= 557 2
ind 14
+ 0 5
= 1 2100
refl 2
law 2102
subst 2101 2 1 1480 2103
subst 1468 1 2 2104 563
mp 2098 2099 2105
= 1653 1
s 13
+ 6 17
= 1 2109
spec 11 1 257
spec 10 5 2111
refl 2094
law 2113
subst 2110 2094 2108 2112 2114
= 1653 153
refl 9
law 2117
subst 2116 8 13 257 2118
subst 2107 2108 2094 2115 2119
subst 804 9 2094 2120 1703
intro 2121
gen 2122
mp 2097 2106 2123
gen 2124
mp 16 2093 2125
intro 2126
+ 6 153
s 789
= 2128 2129
imp 10 2130
all 2131
+ 153 0
= 2133 558
ind 10
+ 6 0
= 2136 1
subst 753 1 557 2050 778
add0 153
law 2139
subst 2137 153 558 2138 2140
mp 2134 2135 2141
+ 136 6
= 2143 1
s 7
s 805
= 2146 1
s 9
s 1653
= 2149 153
refl 2148
law 2151
subst 2150 9 789 2070 2152
= 2146 153
refl 2145
law 2155
subst 2154 7 9 257 2156
subst 2147 2148 2129 2153 2157
addS 6 1
law 2159
subst 2144 2145 2129 2158 2160
intro 2161
gen 2162
mp 2132 2142 2163
gen 2164
mp 12 2127 2165
intro 2166
+ 0 153
= 2168 153
imp 3 2169
all 2170
+ 0 0
= 2172 0
ind 3
add0 0
law 2175
mp 2173 2174 2176
+ 0 6
= 2178 1
s 2
s 2100
= 2181 153
refl 2180
law 2183
subst 2182 2 1 257 2184
addS 0 1
law 2186
subst 2179 2180 153 2185 2187
intro 2188
gen 2189
mp 2171 2177 2190
mp 4 2167 2191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((n2 * n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((n3 * n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((n2 * n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = ((Nat.succ n2) * (Nat.succ n2))))) → (((∃ n4 : Nat, (((n3 * n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = ((Nat.succ n3) * (Nat.succ n3))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
