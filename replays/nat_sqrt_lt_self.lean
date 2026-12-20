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
* 5 5
+ 11 3
v n2
= 12 13
imp 14 7
all 15
imp 16 7
s 13
+ 18 3
s 5
* 20 20
= 19 21
imp 22 7
all 23
imp 24 7
imp 25 7
imp 17 26
imp 27 7
+ 20 3
= 29 13
imp 30 7
all 31
imp 32 7
imp 28 33
all 34
imp 10 35
all 36"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
= 7 17
imp 191 80
all 192
imp 193 80
imp 174 194
all 195
all 196
s 118
+ 198 1
= 199 103
imp 200 80
all 201
imp 202 80
+ 51 1
= 204 17
imp 205 80
all 206
imp 207 80
s 137
+ 209 1
= 210 139
imp 211 80
all 212
imp 213 80
imp 99 214
imp 208 215
imp 203 216
all 217
all 218
all 219
all 220
s 51
+ 222 1
= 223 5
imp 224 80
all 225
imp 226 80
* 5 5
= 7 228
imp 229 80
all 230
imp 231 80
imp 227 232
all 233
= 223 17
imp 235 80
all 236
imp 237 80
+ 228 1
= 239 17
imp 240 80
all 241
imp 242 80
* 6 6
= 151 244
imp 245 80
all 246
imp 247 80
imp 248 80
imp 243 249
imp 250 80
imp 251 194
imp 238 252
all 253
all 254
= 223 103
imp 256 80
all 257
imp 258 80
= 239 103
imp 260 80
all 261
imp 262 80
s 103
+ 264 1
= 265 244
imp 266 80
all 267
imp 268 80
imp 269 80
imp 263 270
imp 271 80
= 7 103
imp 273 80
all 274
imp 275 80
imp 272 276
imp 259 277
hyp
spec 254 5 279
spec 278 1 280
mp 238 281 279
mp 251 282 279
intro 283
gen 284
intro 285
gen 286
intro 287
imp 112 80
imp 289 276
spec 196 5 279
spec 290 1 291
= 151 17
imp 293 80
all 294
imp 295 80
spec 163 5 279
* 17 17
+ 298 1
= 299 17
imp 300 80
all 301
imp 302 80
= 151 298
imp 304 80
all 305
imp 306 80
* 103 103
= 265 308
imp 309 80
all 310
imp 311 80
+ 308 1
= 313 5
imp 314 80
all 315
imp 316 80
= 265 5
imp 318 80
all 319
imp 320 80
imp 317 321
imp 312 322
= 199 17
imp 324 80
all 325
imp 326 80
= 199 5
imp 328 80
all 329
imp 330 80
imp 99 331
imp 327 332
all 333
spec 116 6 279
spec 334 228 335
spec 323 5 336
spec 233 5 279
mp 238 338 279
mp 307 337 339
= 299 228
imp 341 80
all 342
imp 343 80
= 313 298
imp 345 80
all 346
imp 347 80
= 299 5
imp 349 80
all 350
imp 351 80
imp 352 317
imp 348 353
* 118 118
+ 355 1
= 356 17
imp 357 80
all 358
imp 359 80
= 356 5
imp 361 80
all 362
imp 363 80
imp 99 364
imp 360 365
all 366
* 1 1
spec 116 228 279
spec 367 368 369
spec 354 5 370
= 313 66
imp 372 80
all 373
imp 374 80
imp 112 375
imp 108 376
v n5
+ 378 1
= 379 103
imp 380 80
all 381
imp 382 80
* 378 17
+ 384 1
= 385 139
imp 386 80
all 387
imp 388 80
imp 99 389
imp 383 390
all 391
all 392
spec 148 5 279
spec 393 1 394
spec 146 5 395
spec 377 1 396
mp 99 397 279
mp 99 398 279
mp 344 371 399
mp 243 279 279
intro 401
intro 402
mp 250 279 403
intro 404
dne 405
mp 243 400 406
mp 303 340 407
mp 296 297 408
intro 409
mp 174 292 410
intro 411
intro 412
gen 413
gen 414
mp 255 288 415
intro 416
* 51 5
s 418
+ 419 1
= 420 228
imp 421 80
all 422
imp 423 80
= 7 419
imp 425 80
all 426
imp 427 80
* 51 17
s 429
= 151 430
imp 431 80
all 432
imp 433 80
+ 430 1
= 435 5
imp 436 80
all 437
imp 438 80
imp 439 186
imp 434 440
= 265 17
imp 442 80
all 443
imp 444 80
imp 99 321
imp 445 446
all 447
s 52
spec 116 167 279
spec 448 449 450
spec 441 368 451
= 167 449
= 6 1
imp 454 186
spec 101 167 279
spec 455 449 456
= 1 419
= 419 1
+ 1 51
spec 15 1 279
spec 14 51 461
+ 5 51
= 1 463
= 463 1
+ 1 0
s 466
+ 5 0
s 468
= 469 167
add0 1
law 471
refl 467
law 473
subst 470 466 1 472 474
addS 1 0
law 476
subst 465 467 167 475 477
refl 460
law 479
subst 464 460 167 478 480
= 419 167
spec 53 1 279
refl 449
law 484
subst 482 52 1 483 485
subst 459 167 460 481 486
subst 459 460 204 462 487
subst 458 449 204 488 485
subst 454 460 204 462 481
subst 454 204 449 489 490
mp 453 457 491
mp 428 452 492
= 239 228
imp 494 80
all 495
imp 496 80
= 435 298
imp 498 80
all 499
imp 500 80
imp 352 439
imp 501 502
* 51 103
s 504
+ 505 1
= 506 17
imp 507 80
all 508
imp 509 80
= 506 5
imp 511 80
all 512
imp 513 80
imp 99 514
imp 510 515
all 516
spec 116 449 279
spec 517 368 518
spec 503 368 519
= 204 5
imp 521 80
all 522
imp 523 80
= 435 66
imp 525 80
all 526
imp 527 80
imp 99 528
imp 208 529
imp 238 530
= 435 139
imp 532 80
all 533
imp 534 80
imp 99 535
imp 208 536
imp 259 537
all 538
all 539
spec 220 51 279
spec 540 1 541
spec 539 1 542
spec 531 1 543
mp 227 544 279
= 204 222
imp 546 80
all 547
imp 548 80
imp 227 524
imp 549 550
imp 99 524
imp 208 552
all 553
spec 116 51 279
spec 554 222 555
spec 551 1 556
spec 93 51 279
mp 549 557 558
mp 227 559 279
mp 524 545 560
spec 83 1 279
mp 83 561 562
mp 424 520 563
= 368 368
= 228 1
imp 566 352
spec 101 368 279
spec 567 368 568
refl 368
law 570
mp 565 569 571
mp 497 564 572
mp 424 493 573
intro 574
gen 575
mp 234 417 576
intro 577
* 198 17
+ 579 1
= 580 139
imp 581 80
all 582
imp 583 80
= 210 579
imp 585 80
all 586
imp 587 80
* 378 103
s 589
+ 590 1
s 378
* 592 103
= 591 593
imp 594 80
all 595
imp 596 80
+ 593 1
= 598 5
imp 599 80
all 600
imp 601 80
= 591 5
imp 603 80
all 604
imp 605 80
imp 602 606
imp 597 607
v n6
* 609 118
s 610
+ 611 1
= 612 17
imp 613 80
all 614
imp 615 80
= 612 5
imp 617 80
all 618
imp 619 80
imp 99 620
imp 616 621
all 622
* 264 5
s 139
spec 116 625 279
spec 623 624 626
spec 608 67 627
+ 137 51
+ 629 1
= 630 579
imp 631 80
all 632
imp 633 80
= 210 629
imp 635 80
all 636
imp 637 80
+ 589 51
= 591 639
imp 640 80
all 641
imp 642 80
+ 639 1
= 644 5
imp 645 80
all 646
imp 647 80
imp 648 606
imp 643 649
+ 139 51
spec 623 651 626
spec 650 624 652
= 625 651
= 209 1
imp 655 606
spec 101 625 279
spec 656 651 657
* 5 103
+ 51 659
= 1 629
= 629 1
+ 659 51
* 17 118
+ 664 1
+ 1 664
= 665 666
spec 15 659 279
spec 667 51 668
= 629 460
* 118 1
* 1 118
= 671 672
spec 63 103 279
spec 673 5 674
refl 651
law 676
subst 670 139 659 675 677
subst 662 663 660 669 678
subst 661 651 660 679 677
s 659
+ 664 51
= 1 682
= 682 1
+ 659 0
s 685
+ 664 0
s 687
= 688 167
add0 659
law 690
refl 686
law 692
subst 689 685 659 691 693
addS 659 0
law 695
subst 684 686 681 694 696
refl 663
law 698
subst 683 663 681 697 699
= 209 167
refl 625
law 702
subst 701 139 659 675 703
subst 655 681 663 700 704
subst 655 663 660 669 705
subst 655 660 651 680 706
mp 654 658 707
mp 638 653 708
+ 137 17
+ 710 1
= 711 579
imp 712 80
all 713
imp 714 80
= 630 710
imp 716 80
all 717
imp 718 80
+ 589 103
= 644 720
imp 721 80
all 722
imp 723 80
+ 720 1
= 725 5
imp 726 80
all 727
imp 728 80
imp 729 648
imp 724 730
+ 610 51
+ 732 1
= 733 17
imp 734 80
all 735
imp 736 80
= 733 5
imp 738 80
all 739
imp 740 80
imp 99 741
imp 737 742
all 743
+ 139 5
spec 116 651 279
spec 744 745 746
spec 731 624 747
= 138 137
imp 749 80
all 750
imp 751 80
+ 589 1
= 753 589
imp 754 80
all 755
imp 756 80
+ 589 5
= 644 758
imp 759 80
all 760
imp 761 80
imp 524 762
imp 757 763
+ 610 1
= 765 610
imp 766 80
all 767
imp 768 80
+ 610 17
+ 770 1
+ 610 5
= 771 772
imp 773 80
all 774
imp 775 80
imp 99 776
imp 769 777
all 778
v n7
* 780 378
+ 781 1
= 782 103
imp 783 80
all 784
imp 785 80
+ 781 17
+ 787 1
= 788 126
imp 789 80
all 790
imp 791 80
imp 99 792
imp 786 793
all 794
all 795
spec 135 139 279
spec 796 139 797
spec 779 51 798
spec 764 5 799
spec 83 139 279
mp 752 800 801
mp 208 802 279
mp 719 748 803
= 745 624
= 710 1
imp 806 729
spec 101 745 279
spec 807 624 808
+ 5 659
= 1 579
= 579 1
+ 51 103
* 813 5
+ 51 118
* 815 17
= 816 1
+ 418 139
+ 429 137
= 819 1
+ 5 139
+ 17 137
= 822 25
refl 821
law 824
subst 823 139 659 675 825
+ 1 137
= 819 827
spec 53 5 279
refl 818
law 830
subst 828 418 5 829 831
subst 820 821 810 826 832
* 815 1
+ 52 671
= 834 835
+ 51 5
* 837 1
+ 52 56
= 838 839
all 840
spec 77 51 279
spec 841 103 842
spec 836 5 843
subst 817 818 810 833 844
* 1 17
= 579 846
= 198 1
+ 103 51
+ 1 118
= 119 850
spec 15 103 279
spec 851 51 852
+ 118 51
= 1 854
= 854 1
+ 103 0
s 857
+ 118 0
s 859
= 860 167
add0 103
law 862
refl 858
law 864
subst 861 857 103 863 865
addS 103 0
law 867
subst 856 858 264 866 868
refl 849
law 870
subst 855 849 264 869 871
subst 848 849 813 853 872
refl 624
law 874
subst 847 264 813 873 875
subst 812 814 810 845 876
subst 811 624 810 877 875
+ 659 5
spec 667 5 668
= 710 42
refl 745
law 882
subst 881 139 659 675 883
subst 806 879 810 880 884
subst 806 810 624 878 885
mp 805 809 886
mp 715 804 887
mp 634 709 888
mp 588 628 889
+ 592 1
= 891 118
imp 892 80
all 893
imp 894 80
* 118 5
= 598 896
imp 897 80
all 898
imp 899 80
imp 112 900
imp 895 901
s 609
+ 903 1
= 904 378
imp 905 80
all 906
imp 907 80
* 903 17
+ 909 1
* 378 5
= 910 911
imp 912 80
all 913
imp 914 80
imp 99 915
imp 908 916
all 917
s 780
+ 919 1
= 920 103
imp 921 80
all 922
imp 923 80
* 919 17
+ 925 1
= 926 139
imp 927 80
all 928
imp 929 80
imp 99 930
imp 924 931
all 932
all 933
spec 148 264 279
spec 934 17 935
spec 918 5 936
spec 902 1 937
mp 203 938 279
mp 99 939 279
mp 584 890 940
intro 941
intro 942
intro 943
gen 944
gen 945
gen 946
gen 947
mp 221 578 948
intro 949
= 1 5
imp 951 80
spec 189 1 279
spec 188 5 953
= 8 103
imp 955 80
all 956
imp 957 80
imp 289 958
spec 180 5 279
spec 959 1 960
mp 174 961 279
mp 178 954 962
= 17 1
imp 964 112
spec 101 5 279
spec 965 1 966
refl 1
law 968
subst 951 1 5 279 969
mp 95 967 970
mp 99 279 971
intro 972
mp 952 963 973
intro 974
gen 975
gen 976
mp 197 950 977
intro 978
spec 172 1 279
mp 166 980 279
spec 201 1 279
+ 198 5
= 983 1
= 1 103
= 1 124
refl 126
law 987
subst 986 126 17 279 988
refl 17
law 990
subst 985 17 126 989 991
= 983 119
= 1 17
refl 5
law 995
subst 994 5 167 279 996
+ 1 103
+ 51 998
+ 103 167
+ 118 6
= 1 1001
= 1001 1
+ 103 204
+ 118 837
= 1005 1
+ 51 104
+ 118 5
+ 51 1008
= 1009 204
spec 851 1 852
refl 1007
law 1012
subst 1010 104 998 1011 1013
+ 118 204
+ 51 119
= 1015 1016
+ 378 8
+ 5 379
= 1018 1019
all 1020
spec 34 103 279
spec 1021 51 1022
spec 1017 1 1023
subst 1006 1007 999 1014 1024
= 1001 119
refl 1000
law 1027
subst 1026 167 204 490 1028
subst 1003 1004 999 1025 1029
subst 1002 1000 999 1030 1028
+ 813 1
+ 815 5
= 1033 1
+ 815 1
= 1035 1016
+ 837 1
+ 51 8
= 1037 1038
all 1039
spec 23 51 279
spec 1040 103 1041
spec 1036 1 1042
subst 1034 1007 999 1014 1043
= 983 13
refl 265
law 1046
subst 1045 264 813 873 1047
subst 984 1032 999 1044 1048
subst 984 999 1000 1031 1049
subst 993 167 5 997 1050
subst 984 126 17 992 1051
mp 442 982 1052
intro 1053
mp 203 279 1054
intro 1055
gen 1056
mp 170 981 1057
intro 1058
dne 1059
mp 445 279 1060
intro 1061
= 103 1
= 103 104
subst 951 1 0 279 969
= 1 857
+ 17 0
add0 17
law 1068
refl 1067
law 1070
subst 1066 1067 17 1069 1071
subst 1064 0 1 1065 1072
subst 1063 25 5 279 1073
mp 37 279 1074
intro 1075
dne 1076
mp 445 279 1077
intro 1078
mp 166 1062 1079
intro 1080
dne 1081
mp 445 279 1082
intro 1083
gen 1084
mp 98 279 1085
intro 1086
dne 1087
intro 1088
intro 1089
gen 1090
gen 1091
mp 190 979 1092
intro 1093
imp 186 80
= 8 150
imp 1096 80
all 1097
imp 1098 80
imp 1095 1099
all 1100
imp 180 1101
all 1102
imp 88 80
= 8 0
imp 1105 80
all 1106
imp 1107 80
imp 1104 1108
all 1109
ind 180
spec 88 1 279
mp 88 279 1112
intro 1113
dne 1114
intro 1115
gen 1116
mp 1110 1111 1117
= 25 264
imp 1119 80
all 1120
imp 1121 80
= 8 198
imp 1123 80
all 1124
imp 1125 80
spec 157 1 279
spec 156 17 1127
= 119 5
imp 1129 80
all 1130
imp 1131 80
imp 1132 80
= 8 118
imp 1134 80
all 1135
imp 1136 80
imp 1133 1137
spec 1138 1 279
= 199 6
imp 1140 80
all 1141
imp 1142 80
imp 1132 1143
spec 157 17 279
spec 1144 1 1145
mp 112 1146 279
subst 331 167 5 997 1147
mp 445 279 1148
intro 1149
mp 289 1139 1150
mp 958 1128 1151
subst 1126 167 5 997 1152
mp 1122 279 1153
intro 1154
gen 1155
mp 170 981 1156
intro 1157
dne 1158
mp 1099 279 1159
intro 1160
= 8 264
imp 1162 80
all 1163
imp 1164 80
spec 88 6 279
subst 1165 0 1 1065 1166
mp 1099 279 1167
intro 1168
mp 166 1161 1169
intro 1170
dne 1171
intro 1172
gen 1173
intro 1174
gen 1175
mp 1103 1118 1176
mp 181 1094 1177
intro 1178
= 167 0
imp 1180 80
= 6 167
imp 1182 80
all 1183
imp 1184 80
imp 1181 1185
imp 172 1186
all 1187
= 0 0
imp 1189 80
= 0 167
imp 1191 80
all 1192
imp 1193 80
imp 1190 1194
ind 172
refl 0
law 1197
mp 1189 279 1198
intro 1199
dne 1200
intro 1201
mp 1195 1196 1202
= 167 167
spec 1183 1 279
refl 167
law 1206
mp 1204 1205 1207
intro 1208
intro 1209
intro 1210
gen 1211
mp 1188 1203 1212
mp 173 1179 1213
intro 1214
nz 1
law 1216
+ 5 167
= 1218 468
+ 1 6
= 1220 466
= 6 0
imp 1221 1222
+ 1 150
= 1224 13
= 150 5
imp 1225 1226
all 1227
spec 46 167 279
spec 1228 0 1229
spec 1223 5 1230
+ 17 6
= 1232 1
+ 150 5
= 1234 1
= 1 1067
add0 5
law 1237
refl 468
law 1239
subst 1236 468 5 1238 1240
subst 1235 5 468 1241 279
+ 51 13
= 1 1234
+ 51 17
+ 1245 5
= 1246 1
+ 51 18
= 1248 204
= 25 42
spec 15 5 279
spec 1250 1 1251
refl 1038
law 1253
subst 1249 8 13 1252 1254
+ 1245 1
+ 51 25
= 1256 1257
spec 1040 5 1041
spec 1258 1 1259
subst 1247 1038 1243 1255 1260
= 1234 13
= 150 1
spec 1250 51 1251
+ 17 51
= 1 1265
= 1265 1
s 1067
= 1268 167
refl 469
law 1270
subst 1269 468 5 1238 1271
addS 5 0
law 1273
subst 1267 469 6 1272 1274
refl 463
law 1276
subst 1266 463 6 1275 1277
subst 1263 463 837 1264 1278
refl 7
law 1280
subst 1262 6 837 1279 1281
subst 1235 1037 1243 1261 1282
subst 1244 7 1243 1283 1281
+ 5 204
+ 17 837
= 1286 1
+ 17 204
= 1288 1257
+ 103 8
+ 5 104
= 1290 1291
all 1292
spec 34 5 279
spec 1293 51 1294
spec 1289 1 1295
subst 1287 1038 1243 1255 1296
= 1232 25
refl 1218
law 1299
subst 1298 167 204 490 1300
subst 1233 1285 1243 1297 1301
subst 1233 1243 7 1284 1302
subst 1233 7 468 1242 1303
mp 1219 1231 1304
mp 1180 1217 1305
mp 80 279 1306
intro 1307
gen 1308
mp 161 279 1309
intro 1310
dne 1311
intro 1312
gen 1313
mp 164 1215 1314
intro 1315
= 265 150
imp 1317 80
all 1318
imp 1319 80
spec 1318 1 279
+ 264 5
= 1322 167
= 1 126
refl 25
law 1325
subst 1324 25 5 279 1326
subst 994 5 25 1327 996
= 1322 1
+ 51 42
s 25
s 126
= 1 1332
= 1332 1
+ 42 51
+ 5 103
+ 1336 51
= 1337 1
+ 1 1245
= 1285 1038
spec 34 1 279
spec 33 51 1341
spec 1340 17 1342
+ 1 1265
+ 5 849
= 1345 8
= 104 998
spec 15 17 279
spec 1347 51 1348
refl 1344
law 1350
subst 1346 1265 1245 1349 1351
+ 1336 1
= 1353 1291
spec 23 1 279
spec 22 17 1355
spec 1354 51 1356
subst 1338 1344 1339 1352 1357
subst 1338 1339 1330 1343 1358
s 42
= 1 1337
+ 42 0
s 1362
+ 1336 0
s 1364
= 1365 167
add0 42
law 1367
refl 1363
law 1369
subst 1366 1362 42 1368 1370
addS 42 0
law 1372
subst 1338 1363 1360 1371 1373
refl 1335
law 1375
subst 1361 1335 1360 1374 1376
= 1332 167
spec 1347 1 1348
refl 1331
law 1380
subst 1378 25 42 1379 1381
subst 1334 1360 1335 1377 1382
subst 1334 1335 1330 1359 1383
subst 1333 1331 1330 1384 1381
+ 813 5
= 1386 1
+ 51 126
= 1388 204
refl 1257
law 1390
subst 1389 25 42 1379 1391
= 1032 1007
spec 1040 17 1041
spec 1393 1 1394
subst 1387 1257 1330 1392 1395
= 1322 13
= 264 1
= 1 849
= 849 1
= 858 167
refl 1268
law 1402
subst 1401 1067 17 1069 1403
addS 17 0
law 1405
subst 1400 1268 150 1404 1406
refl 1265
law 1408
subst 1399 1265 150 1407 1409
subst 1398 1265 1245 1349 1410
refl 151
law 1412
subst 1397 150 1245 1411 1413
subst 1329 1256 1330 1396 1414
subst 1329 1330 1331 1385 1415
subst 1323 25 5 1328 1416
mp 152 1321 1417
intro 1418
mp 1320 279 1419
intro 1420
gen 1421
mp 98 279 1422
intro 1423
dne 1424
intro 1425
gen 1426
gen 1427
mp 158 1316 1428
intro 1429
= 753 137
imp 1431 80
all 1432
imp 1433 80
= 765 589
imp 1435 80
all 1436
imp 1437 80
+ 659 671
+ 589 1439
= 1440 137
spec 1436 1439 279
+ 664 61
+ 610 1443
* 1 103
= 1444 1445
+ 378 5
= 1 378
+ 609 17
= 1 1449
refl 1447
law 1451
subst 1450 1447 118 279 1452
refl 118
law 1454
subst 1448 118 1447 1453 1455
* 1449 5
+ 664 1457
+ 610 1458
* 1449 1
= 1459 1460
= 1 1008
refl 104
law 1463
subst 1462 104 17 279 1464
subst 985 17 104 1465 991
= 1459 1
* 1 378
* 103 378
+ 659 1469
+ 1468 1470
+ 61 1471
* 1447 104
* 1449 1008
= 1 1474
= 1474 1
+ 5 378
* 1477 998
+ 17 609
+ 5 118
* 1479 1480
= 1481 1
+ 61 659
+ 1468 1469
+ 1483 1484
* 5 17
+ 1486 664
* 5 609
* 118 609
+ 1488 1489
+ 1487 1490
= 1491 1
+ 659 1484
+ 61 1493
+ 664 1490
+ 1486 1495
+ 1486 1
= 1496 1497
+ 1488 1
+ 664 1499
+ 1488 665
= 1500 1501
+ 1469 8
+ 1469 1
+ 5 1504
= 1503 1505
all 1506
spec 34 659 279
spec 1507 1468 1508
spec 1502 1469 1509
refl 1494
law 1511
subst 1498 1493 1471 1510 1512
+ 1487 1
+ 1486 665
= 1514 1515
* 17 103
+ 1517 5
+ 1518 1
+ 1517 8
= 1519 1520
all 1521
spec 23 61 279
spec 1522 659 1523
spec 1516 1484 1524
subst 1492 1494 1472 1513 1525
* 5 998
* 378 998
+ 1527 1528
* 17 1480
* 609 1480
+ 1530 1531
= 1532 1
+ 1483 1528
+ 1487 1531
= 1535 1514
= 1531 1
* 378 1
+ 1538 589
* 609 5
+ 1540 610
= 1541 1
+ 1468 589
+ 1488 610
= 1544 1499
* 609 1
* 1 609
= 1546 1547
spec 63 378 279
spec 1548 103 1549
refl 1543
law 1551
subst 1545 589 1469 1550 1552
+ 1 610
= 1541 1554
spec 1548 1 1549
refl 1539
law 1557
subst 1555 1538 1468 1556 1558
subst 1542 1543 1484 1553 1559
* 609 8
+ 1540 1546
= 1561 1562
* 780 8
* 780 5
* 780 1
+ 1565 1566
= 1564 1567
all 1568
spec 71 378 279
spec 1569 1 1570
spec 1563 103 1571
subst 1537 1539 1484 1560 1572
refl 1534
law 1574
subst 1536 1528 1484 1573 1575
+ 1 1531
= 1532 1577
= 1530 1
+ 56 659
+ 66 664
= 1581 666
= 67 846
spec 63 5 279
spec 1583 1 1584
refl 1580
law 1586
subst 1582 56 61 1585 1587
* 103 8
* 103 1
+ 139 1590
= 1589 1591
all 1592
spec 71 5 279
spec 1593 1 1594
spec 69 103 1595
subst 1579 1580 1483 1588 1596
refl 1529
law 1598
subst 1578 1527 1483 1597 1599
subst 1533 1534 1485 1576 1600
* 1479 1
+ 67 1546
= 1602 1603
* 126 1
+ 1590 56
= 1605 1606
all 1607
spec 77 5 279
spec 1608 378 1609
spec 1604 998 1610
subst 1482 1529 1485 1601 1611
subst 1482 1485 1472 1526 1612
* 1477 104
* 1479 1008
= 1615 1602
refl 1614
law 1617
subst 1616 104 998 1011 1618
* 1 1008
= 1474 1620
+ 609 1
+ 1 609
= 1622 1623
spec 15 378 279
spec 1624 5 1625
refl 1473
law 1627
subst 1621 1447 1477 1626 1628
subst 1476 1614 1478 1619 1629
subst 1476 1478 1472 1613 1630
subst 1475 1473 1472 1631 1628
+ 1468 659
+ 61 1633
+ 1469 1634
+ 1488 664
+ 1486 1636
+ 1489 1637
= 1638 1
+ 1469 1633
+ 61 1640
+ 1489 1636
+ 1486 1642
= 1643 1497
= 1642 1
+ 1469 659
+ 1468 1646
+ 1489 664
+ 1488 1648
= 1649 1499
+ 1489 1
+ 1 1489
= 1651 1652
spec 15 1469 279
spec 1653 659 1654
refl 1647
law 1656
subst 1650 1646 1470 1655 1657
+ 1489 1499
+ 1488 1651
= 1659 1660
* 378 780
+ 1662 8
+ 1662 1
+ 5 1664
= 1663 1665
all 1666
spec 34 1469 279
spec 1667 1468 1668
spec 1661 659 1669
subst 1645 1647 1471 1658 1670
refl 1641
law 1672
subst 1644 1640 1471 1671 1673
+ 1489 1497
+ 1486 1651
= 1675 1676
spec 1667 61 1668
spec 1677 1633 1678
subst 1639 1641 1472 1674 1679
* 1447 1
+ 659 1681
+ 1469 1682
+ 1489 1458
= 1684 1651
= 1458 1
+ 61 1468
+ 659 1687
+ 1486 1488
+ 664 1689
= 1690 1
+ 659 1468
+ 61 1692
+ 664 1488
+ 1486 1694
= 1695 1497
spec 667 1468 668
refl 1693
law 1698
subst 1696 1692 1633 1697 1699
+ 664 1497
= 1701 1515
spec 1507 61 1508
spec 1702 1468 1703
subst 1691 1693 1634 1700 1704
= 1458 665
= 1457 1
* 1477 1
* 1479 5
= 1709 1
+ 56 1538
+ 66 1540
= 1712 1
+ 61 1538
+ 1486 1540
= 1715 1497
refl 1714
law 1717
subst 1716 1538 1468 1556 1718
+ 1 1540
= 1712 1720
refl 1711
law 1722
subst 1721 56 61 1585 1723
subst 1713 1714 1687 1719 1724
spec 1604 1 1610
subst 1710 1711 1687 1725 1726
= 1457 61
refl 1681
law 1729
subst 1728 1447 1477 1626 1730
subst 1707 1708 1687 1727 1731
refl 1682
law 1733
subst 1706 1681 1687 1732 1734
subst 1686 1688 1634 1705 1735
refl 1683
law 1737
subst 1685 1682 1634 1736 1738
+ 1 1458
= 1459 1740
+ 589 1682
refl 1742
law 1743
subst 1741 589 1469 1550 1744
subst 1467 1683 1635 1739 1745
subst 1467 1635 1472 1680 1746
subst 1467 1472 1473 1632 1747
subst 1461 104 17 1466 1748
subst 1446 1447 118 1456 1749
mp 1441 1442 1750
intro 1751
mp 1438 279 1752
intro 1753
gen 1754
mp 107 279 1755
intro 1756
dne 1757
mp 1434 279 1758
intro 1759
gen 1760
mp 122 279 1761
intro 1762
dne 1763
intro 1764
intro 1765
gen 1766
gen 1767
gen 1768
gen 1769
mp 149 1430 1770
intro 1771
+ 378 103
+ 1773 1
= 1774 124
imp 1775 80
all 1776
imp 1777 80
+ 609 118
+ 1779 1
= 1780 1773
imp 1781 80
all 1782
imp 1783 80
+ 1773 8
= 1785 124
spec 1782 8 279
+ 1779 18
= 1788 998
+ 1449 1
= 1788 1790
= 1788 1
+ 103 378
+ 5 1793
+ 1 1794
+ 1447 104
+ 1449 1008
= 1 1797
= 1797 1
+ 1477 998
+ 1479 1480
= 1801 1
+ 1 1793
+ 5 1803
spec 1293 1 1294
spec 32 1793 1805
+ 378 998
+ 5 1807
+ 609 1480
+ 17 1809
= 1810 25
= 1809 1
+ 1 1773
+ 5 1779
= 1814 8
spec 1624 103 1625
refl 1813
law 1817
subst 1815 1773 1793 1816 1818
+ 609 8
+ 5 1622
= 1820 1821
+ 780 8
+ 780 1
+ 5 1824
= 1823 1825
all 1826
spec 34 378 279
spec 1827 1 1828
spec 1822 103 1829
subst 1812 1813 1803 1819 1830
refl 1808
law 1832
subst 1811 1807 1803 1831 1833
+ 1479 1
+ 17 1622
= 1835 1836
+ 126 1
= 1838 1290
all 1839
spec 23 5 279
spec 1840 378 1841
spec 1837 998 1842
subst 1802 1808 1804 1834 1843
subst 1802 1804 1795 1806 1844
+ 1477 104
+ 1479 1008
= 1847 1835
refl 1846
law 1849
subst 1848 104 998 1011 1850
+ 1 1008
= 1797 1852
refl 1796
law 1854
subst 1853 1447 1477 1626 1855
subst 1799 1846 1800 1851 1856
subst 1799 1800 1795 1845 1857
subst 1798 1796 1795 1858 1855
+ 1793 13
+ 118 609
+ 5 17
+ 1861 1862
= 1863 1
+ 1 1477
+ 103 1865
+ 5 1479
+ 118 1867
= 1868 1
+ 103 1477
+ 1 1870
+ 118 1479
+ 5 1872
= 1873 8
+ 118 25
+ 17 119
= 1875 1876
spec 1021 5 1022
spec 1877 378 1878
refl 1871
law 1880
subst 1874 1870 1794 1879 1881
+ 118 8
+ 5 119
= 1883 1884
spec 1021 1 1022
spec 1885 1477 1886
subst 1869 1871 1795 1882 1887
+ 378 13
+ 103 1889
+ 609 1862
+ 118 1891
= 1892 119
= 1891 1
+ 1 1447
+ 5 1449
= 1896 8
refl 1895
law 1898
subst 1897 1447 1477 1626 1899
spec 1822 5 1829
subst 1894 1895 1865 1900 1901
refl 1890
law 1903
subst 1893 1889 1865 1902 1904
+ 1861 1
+ 118 1622
= 1906 1907
+ 1447 1
= 1909 1018
all 1910
spec 23 103 279
spec 1911 378 1912
spec 1908 13 1913
subst 1864 1890 1866 1905 1914
subst 1864 1866 1795 1888 1915
+ 1793 8
+ 1861 18
= 1918 1906
refl 1917
law 1920
subst 1919 8 13 1252 1921
+ 1 18
= 1788 1923
refl 1785
law 1925
subst 1924 1773 1793 1816 1926
subst 1792 1917 1860 1922 1927
subst 1792 1860 1795 1916 1928
subst 1792 1795 1796 1859 1929
subst 1791 104 17 1466 1930
subst 1789 1447 118 1456 1931
mp 1786 1787 1932
intro 1933
mp 1784 279 1934
intro 1935
gen 1936
mp 107 279 1937
intro 1938
dne 1939
mp 1778 279 1940
intro 1941
gen 1942
mp 122 279 1943
intro 1944
dne 1945
intro 1946
intro 1947
gen 1948
gen 1949
gen 1950
gen 1951
mp 136 1772 1952
intro 1953
= 119 17
imp 1955 80
all 1956
imp 1957 80
= 1883 17
spec 381 8 279
+ 378 18
= 1961 1
= 1961 13
= 1 118
+ 378 17
= 1 1965
refl 1008
law 1967
subst 1966 1008 103 279 1968
refl 103
law 1970
subst 1964 103 1008 1969 1971
+ 1 1480
+ 1008 1
+ 1965 5
= 1 1975
= 1975 1
+ 1480 1
+ 17 378
+ 1979 5
= 1980 1
+ 5 850
spec 32 118 1805
+ 17 1447
= 1984 25
+ 1 378
= 379 1986
spec 15 118 279
spec 1987 1 1988
refl 1884
law 1990
subst 1985 119 850 1989 1991
+ 1979 1
+ 17 379
= 1993 1994
spec 1840 118 1841
spec 1995 1 1996
subst 1981 1884 1982 1992 1997
subst 1981 1982 1973 1983 1998
= 1975 13
spec 1987 5 1988
refl 1974
law 2002
subst 2000 1008 1480 2001 2003
subst 1977 1978 1973 1999 2004
subst 1976 1974 1973 2005 2003
+ 118 13
+ 378 1862
= 2008 1
+ 5 1965
= 2010 8
refl 1852
law 2012
subst 2011 1008 1480 2001 2013
all 1822
spec 34 118 279
spec 2015 1 2016
spec 1020 5 2017
subst 2009 1852 1973 2014 2018
= 1961 379
refl 1883
law 2021
subst 2020 8 13 1252 2022
subst 1962 2007 1973 2019 2023
subst 1962 1973 1974 2006 2024
subst 1963 1008 103 1972 2025
subst 1962 104 17 1466 2026
mp 1959 1960 2027
intro 2028
mp 383 279 2029
intro 2030
gen 2031
mp 107 279 2032
intro 2033
dne 2034
mp 1958 279 2035
intro 2036
gen 2037
mp 107 279 2038
intro 2039
dne 2040
intro 2041
intro 2042
gen 2043
gen 2044
gen 2045
mp 117 1954 2046
intro 2047
= 468 1
spec 97 0 279
= 1067 1
subst 2051 5 1 279 1238
mp 2049 2050 2052
intro 2053
intro 2054
gen 2055
gen 2056
mp 102 2048 2057
intro 2058
= 460 167
spec 91 51 279
= 1 6
subst 2062 167 204 490 1207
subst 465 204 167 2063 462
mp 2060 2061 2064
intro 2065
gen 2066
mp 94 2059 2067
intro 2068
spec 86 1 279
spec 3 1 279
mp 3 2070 2071
intro 2072
gen 2073
mp 89 2069 2074
intro 2075
= 466 1
spec 81 0 279
mp 2077 2078 472
intro 2079
gen 2080
mp 84 2076 2081
intro 2082
+ 103 17
* 2084 5
= 2085 1
* 1 18
* 5 2084
= 2088 1
+ 846 61
+ 659 1486
= 2091 1
+ 67 61
+ 139 1486
+ 139 1
= 2094 2095
spec 63 1 279
spec 62 5 2097
refl 2093
law 2099
subst 2096 61 56 2098 2100
+ 1 1486
= 2091 2102
spec 62 17 2097
refl 2090
law 2105
subst 2103 846 67 2104 2106
subst 2092 2093 74 2101 2107
* 5 104
+ 659 56
= 2109 2110
spec 71 1 279
spec 70 17 2112
spec 2111 5 2113
subst 2089 2090 74 2108 2114
* 2084 1
* 1 2084
= 2116 2117
spec 63 18 279
spec 2118 1 2119
subst 2086 2087 74 2115 2120
gen 2121
gen 2122
gen 2123
mp 78 2083 2124
intro 2125
* 17 1218
* 17 167
+ 66 2128
= 2127 2129
imp 69 2130
all 2131
* 5 466
* 5 0
+ 56 2134
= 2133 2135
ind 69
* 17 468
= 2138 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2142 2143
* 17 0
= 1 2145
mul0 5
law 2147
refl 2134
law 2149
subst 2146 2134 0 2148 2150
refl 2141
law 2152
subst 2144 0 2134 2151 2153
= 1 2142
add0 56
law 2156
subst 2155 2141 56 2157 2153
subst 2140 2141 2135 2154 2158
= 2138 67
refl 2133
law 2161
subst 2160 466 1 472 2162
subst 2139 56 2135 2159 2163
mp 2136 2137 2164
* 103 1232
= 2166 1
* 17 9
s 18
* 103 2169
= 2170 1
+ 65 17
* 103 18
+ 2173 103
= 2174 1
+ 68 17
* 103 17
+ 2177 139
+ 2178 103
= 2179 1
+ 67 17
+ 66 2181
+ 139 103
+ 2177 2183
+ 2177 1
= 2184 2185
* 103 6
= 1 2187
mulS 17 1
law 2189
refl 2128
law 2191
subst 2188 2128 2181 2190 2192
refl 2182
law 2194
subst 2186 2181 2128 2193 2195
+ 2178 1
+ 2177 2095
= 2197 2198
* 118 103
+ 2200 5
+ 2201 1
+ 2200 8
= 2202 2203
all 2204
spec 23 66 279
spec 2205 67 2206
spec 2199 17 2207
subst 2180 2182 2129 2196 2208
= 2174 998
refl 2172
law 2211
subst 2210 65 68 279 2212
subst 2175 2176 2129 2209 2213
mulS 17 8
law 2215
subst 2171 2172 2129 2214 2216
= 2166 1590
addS 5 1
law 2219
refl 2127
law 2221
subst 2218 1218 9 2220 2222
subst 2167 2168 2129 2217 2223
intro 2224
gen 2225
mp 2132 2165 2226
gen 2227
gen 2228
mp 72 2126 2229
intro 2230
* 5 167
* 167 5
= 2232 2233
imp 62 2234
all 2235
* 1 0
= 2237 48
ind 62
= 2134 1
* 0 5
= 1 2241
spec 49 1 279
refl 48
law 2244
subst 2242 48 0 2243 2245
mul0 1
law 2247
subst 2240 0 48 2246 2248
mp 2238 2239 2249
* 17 6
= 2251 1
+ 56 5
+ 66 17
= 2254 1
+ 61 5
* 6 17
= 1 2257
spec 59 1 279
spec 58 5 2259
refl 2233
law 2261
subst 2258 2233 2256 2260 2262
= 2254 42
refl 2253
law 2265
subst 2264 56 61 279 2266
subst 2255 2256 2233 2263 2267
mulS 5 1
law 2269
subst 2252 2253 2233 2268 2270
intro 2271
gen 2272
mp 2236 2250 2273
gen 2274
mp 64 2231 2275
intro 2276
* 6 167
+ 2232 167
= 2278 2279
imp 58 2280
all 2281
* 167 0
+ 2237 0
= 2283 2284
ind 58
* 6 0
= 2287 1
= 0 1
+ 2134 0
= 1 2290
add0 2237
law 2292
refl 2284
law 2294
subst 2291 2284 2237 2293 2295
= 1 2134
refl 2237
law 2298
subst 2297 2237 0 2248 2299
subst 2289 2237 2284 2296 2300
mul0 167
law 2302
subst 2288 0 2284 2301 2303
mp 2285 2286 2304
* 150 6
= 2306 1
+ 55 6
* 150 5
+ 2309 150
= 2310 1
+ 57 6
+ 66 5
+ 2313 150
= 2314 1
+ 57 5
s 2316
+ 2313 17
s 2318
= 2319 1
+ 2253 1
s 2321
+ 2254 5
s 2323
= 2324 1
+ 2253 167
+ 2254 6
= 2327 1220
= 1 2251
refl 2232
law 2330
subst 2329 2232 2253 2270 2331
refl 2326
law 2333
subst 2328 2253 2232 2332 2334
= 1 2327
addS 2253 1
law 2337
subst 2336 2326 2322 2338 2334
subst 2325 2326 2279 2335 2339
= 2319 167
+ 2313 1
+ 2143 5
= 2342 2343
+ 2177 5
+ 2345 1
+ 2185 5
= 2346 2347
all 2348
spec 29 56 279
spec 2349 1 2350
spec 2344 5 2351
refl 2317
law 2353
subst 2341 2316 2321 2352 2354
subst 2320 2322 2279 2340 2355
addS 57 5
law 2357
subst 2315 2317 2279 2356 2358
= 2310 1224
refl 2308
law 2361
subst 2360 55 57 279 2362
subst 2311 2312 2279 2359 2363
mulS 6 1
law 2365
subst 2307 2308 2279 2364 2366
intro 2367
gen 2368
mp 2282 2305 2369
gen 2370
mp 60 2277 2371
intro 2372
* 51 167
= 2374 167
imp 53 2375
all 2376
* 51 0
= 2378 0
ind 53
mul0 51
law 2381
mp 2379 2380 2382
* 51 6
= 2384 1
+ 52 51
+ 418 51
= 2387 1
+ 52 0
s 2389
+ 418 0
s 2391
= 2392 1
subst 482 52 1 279 485
= 2392 167
add0 52
law 2396
refl 2390
law 2398
subst 2395 2389 52 2397 2399
subst 2393 449 167 2394 2400
addS 52 0
law 2402
subst 2388 2390 167 2401 2403
mulS 51 1
law 2405
subst 2385 2386 167 2404 2406
intro 2407
gen 2408
mp 2377 2383 2409
mp 54 2373 2410
intro 2411
* 0 167
= 2413 0
imp 49 2414
all 2415
* 0 0
= 2417 0
ind 49
mul0 0
law 2420
mp 2418 2419 2421
* 0 6
= 2423 1
+ 48 0
+ 2241 0
= 2426 1
add0 48
law 2428
subst 2427 48 0 279 2429
mulS 0 1
law 2431
subst 2424 2425 0 2430 2432
intro 2433
gen 2434
mp 2416 2422 2435
mp 50 2412 2436
intro 2437
= 104 25
= 103 17
imp 2439 2440
= 119 8
= 118 5
imp 2442 2443
all 2444
spec 40 17 279
spec 2445 5 2446
spec 2441 1 2447
= 126 1
= 1336 1
spec 14 5 461
subst 2450 13 8 2451 279
subst 2449 42 8 2452 1379
mp 36 2448 2453
intro 2454
gen 2455
gen 2456
gen 2457
mp 47 2438 2458
intro 2459
+ 17 167
= 2461 1218
imp 2462 37
imp 38 2463
all 2464
= 468 466
imp 2466 95
ind 38
subst 2051 466 1 472 279
subst 964 468 1 2469 1241
intro 2470
mp 2467 2468 2471
= 1331 9
inj 25 8
law 2474
+ 103 6
= 2476 1
subst 2477 1218 9 2220 279
= 1 2476
addS 17 1
law 2480
refl 2461
law 2482
subst 2479 2461 1331 2481 2483
subst 1334 2461 9 2478 2484
mp 2473 2475 2485
mp 36 279 2486
intro 2487
intro 2488
gen 2489
mp 2465 2472 2490
gen 2491
gen 2492
mp 41 2460 2493
intro 2494
+ 103 18
= 2496 1
+ 2084 5
= 2498 1
+ 1862 1
+ 17 103
+ 2501 1
+ 17 104
= 2502 2503
spec 1840 17 1841
spec 2504 1 2505
= 2498 13
spec 1347 5 1348
refl 19
law 2509
subst 2507 18 1862 2508 2510
subst 2499 2500 31 2506 2511
= 1 2498
+ 2084 1
+ 103 25
= 2514 2515
= 1974 1883
all 2517
spec 23 17 279
spec 2518 5 2519
spec 2516 1 2520
subst 2513 19 20 2521 2510
subst 2497 19 31 2512 2522
gen 2523
gen 2524
gen 2525
mp 35 2495 2526
intro 2527
+ 17 13
+ 126 17
= 1 2530
spec 2518 1 2519
spec 1839 5 2532
refl 26
law 2534
subst 2531 26 2529 2533 2535
= 2496 104
refl 20
law 2538
subst 2537 8 13 1252 2539
subst 2497 2529 26 2536 2540
subst 2499 20 26 2541 2521
gen 2542
gen 2543
gen 2544
mp 30 2528 2545
intro 2546
+ 18 167
+ 17 1218
= 2548 2549
imp 21 2550
all 2551
+ 8 0
+ 5 466
= 2553 2554
ind 21
+ 18 0
= 2557 1
= 18 25
= 1 468
refl 466
law 2561
subst 2560 466 1 472 2562
refl 8
law 2564
subst 2559 1 466 2563 2565
add0 8
law 2567
subst 2558 8 2554 2566 2568
mp 2555 2556 2569
+ 2084 6
= 2571 1
s 19
s 2498
= 2574 1
s 20
s 2496
= 2577 1
+ 17 9
+ 103 2169
= 2580 104
= 1 1232
subst 2582 1218 9 2220 1300
refl 2579
law 2584
subst 2581 9 1218 2583 2585
= 1 2580
addS 17 8
law 2588
subst 2587 2579 2576 2589 2585
subst 2578 2579 2549 2586 2590
= 2574 167
refl 2573
law 2593
subst 2592 19 20 279 2594
subst 2575 2576 2549 2591 2595
addS 18 1
law 2597
subst 2572 2573 2549 2596 2598
intro 2599
gen 2600
mp 2552 2570 2601
gen 2602
gen 2603
mp 24 2547 2604
intro 2605
+ 167 5
= 1218 2607
imp 14 2608
all 2609
= 466 2
ind 14
+ 0 5
= 1 2613
refl 2
law 2615
subst 2614 2 1 2071 2616
subst 2049 1 2 2617 472
mp 2611 2612 2618
= 2169 1
s 13
+ 6 17
= 1 2622
spec 11 1 279
spec 10 5 2624
refl 2607
law 2626
subst 2623 2607 2621 2625 2627
= 2169 167
refl 9
law 2630
subst 2629 8 13 279 2631
subst 2620 2621 2607 2628 2632
subst 1233 9 2607 2633 2220
intro 2634
gen 2635
mp 2610 2619 2636
gen 2637
mp 16 2606 2638
intro 2639
+ 6 167
s 1218
= 2641 2642
imp 10 2643
all 2644
+ 167 0
= 2646 467
ind 10
+ 6 0
= 2649 1
subst 1182 1 466 2563 1207
add0 167
law 2652
subst 2650 167 467 2651 2653
mp 2647 2648 2654
+ 150 6
= 2656 1
s 7
s 1234
= 2659 1
s 9
s 2169
= 2662 167
refl 2661
law 2664
subst 2663 9 1218 2583 2665
= 2659 167
refl 2658
law 2668
subst 2667 7 9 279 2669
subst 2660 2661 2642 2666 2670
addS 6 1
law 2672
subst 2657 2658 2642 2671 2673
intro 2674
gen 2675
mp 2645 2655 2676
gen 2677
mp 12 2640 2678
intro 2679
+ 0 167
= 2681 167
imp 3 2682
all 2683
+ 0 0
= 2685 0
ind 3
add0 0
law 2688
mp 2686 2687 2689
+ 0 6
= 2691 1
s 2
s 2613
= 2694 167
refl 2693
law 2696
subst 2695 2 1 279 2697
addS 0 1
law 2699
subst 2692 2693 167 2698 2700
intro 2701
gen 2702
mp 2684 2690 2703
mp 4 2680 2704"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) :=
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
