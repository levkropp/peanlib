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
z
s 4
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
= 2 5
imp 21 22
all 23"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
s 17
+ 127 1
= 128 6
imp 129 80
all 130
imp 131 80
imp 89 132
all 133
all 134
= 7 5
imp 136 80
all 137
imp 138 80
imp 139 80
all 140
= 1 0
imp 142 80
s 1
= 5 144
imp 145 80
all 146
imp 147 80
imp 143 148
all 149
imp 89 80
= 8 17
imp 152 80
all 153
imp 154 80
imp 151 155
all 156
all 157
imp 85 80
= 128 5
imp 160 80
all 161
imp 162 80
imp 159 163
imp 89 164
all 165
all 166
imp 155 85
imp 89 168
all 169
all 170
= 7 17
imp 172 80
all 173
imp 174 80
imp 151 175
all 176
all 177
imp 163 80
imp 179 155
all 180
all 181
* 17 17
+ 183 1
= 184 93
imp 185 80
all 186
imp 187 80
* 5 5
+ 189 1
= 190 93
imp 191 80
all 192
imp 193 80
s 93
+ 195 1
* 6 6
= 196 197
imp 198 80
all 199
imp 200 80
imp 201 80
imp 194 202
imp 203 80
imp 204 89
imp 188 205
all 206
all 207
all 208
* 127 127
= 196 210
imp 211 80
all 212
imp 213 80
imp 214 80
imp 188 215
imp 216 80
imp 204 85
imp 217 218
all 219
all 220
all 221
* 51 51
+ 223 1
= 224 51
imp 225 80
all 226
imp 227 80
s 51
+ 229 1
* 229 229
= 230 231
imp 232 80
all 233
imp 234 80
imp 235 80
imp 228 236
imp 237 80
= 190 51
imp 239 80
all 240
imp 241 80
= 230 197
imp 243 80
all 244
imp 245 80
imp 246 80
imp 242 247
imp 248 80
= 184 51
imp 250 80
all 251
imp 252 80
= 230 210
imp 254 80
all 255
imp 256 80
imp 257 80
imp 253 258
imp 259 80
imp 249 85
imp 260 261
all 262
hyp
spec 221 51 264
spec 263 1 265
spec 262 51 266
mp 249 267 264
+ 223 0
= 269 51
spec 226 0 264
= 269 1
+ 51 0
add0 51
law 274
+ 1 0
= 269 276
spec 53 51 264
refl 269
law 279
subst 277 223 51 278 280
subst 272 273 51 275 281
mp 270 271 282
intro 283
mp 228 264 284
+ 229 229
= 286 231
spec 233 229 264
= 286 1
+ 51 51
+ 51 290
+ 51 291
= 1 231
= 231 1
* 290 290
= 295 1
+ 290 290
+ 290 1
+ 51 1
+ 51 299
= 298 300
+ 51 5
+ 302 1
+ 51 8
= 303 304
all 305
spec 23 51 264
spec 306 51 307
spec 301 290 308
* 51 290
+ 310 310
= 311 1
+ 290 310
= 313 298
= 310 1
+ 223 223
= 316 1
+ 51 223
= 318 299
refl 318
law 320
subst 319 223 51 278 321
+ 1 223
= 316 323
refl 316
law 325
subst 324 223 51 278 326
subst 317 318 290 322 327
* 51 299
+ 223 52
= 329 330
* 51 8
* 51 5
+ 333 52
= 332 334
all 335
spec 71 51 264
spec 336 51 337
spec 331 51 338
subst 315 316 290 328 339
refl 313
law 341
subst 314 310 290 340 342
+ 1 310
= 311 344
refl 311
law 346
subst 345 310 290 340 347
subst 312 313 297 343 348
* 290 1
+ 52 52
= 350 351
* 302 1
+ 52 56
= 353 354
all 355
spec 77 51 264
spec 356 51 357
spec 352 290 358
subst 296 311 297 349 359
subst 296 297 292 309 360
* 290 229
= 362 350
= 1 290
= 290 1
s 273
= 366 144
refl 366
law 368
subst 367 273 51 275 369
addS 51 0
law 371
subst 365 366 229 370 372
refl 290
law 374
subst 364 290 229 373 375
refl 362
law 377
subst 363 229 290 376 378
* 1 229
= 231 380
refl 231
law 382
subst 381 229 290 376 383
subst 294 362 295 379 384
subst 294 295 292 361 385
subst 293 231 292 386 383
+ 290 229
= 388 298
refl 388
law 390
subst 389 229 290 376 391
+ 1 229
= 286 393
refl 286
law 395
subst 394 229 290 376 396
subst 289 388 297 392 397
subst 289 297 292 309 398
subst 289 292 231 387 399
mp 287 288 400
intro 401
mp 235 285 402
intro 403
mp 238 268 404
intro 405
gen 406
intro 407
= 8 93
imp 409 80
all 410
imp 411 80
= 17 1
imp 412 413
imp 102 414
spec 170 5 264
spec 415 1 416
* 93 93
+ 418 1
= 419 108
imp 420 80
all 421
imp 422 80
= 190 108
imp 424 80
all 425
imp 426 80
s 108
+ 428 1
= 429 197
imp 430 80
all 431
imp 432 80
imp 433 80
imp 427 434
imp 435 80
imp 436 102
imp 423 437
v n5
= 184 439
imp 440 80
all 441
imp 442 80
= 190 439
imp 444 80
all 445
imp 446 80
s 439
+ 448 1
= 449 197
imp 450 80
all 451
imp 452 80
imp 453 80
imp 447 454
imp 455 80
imp 456 89
imp 443 457
all 458
spec 208 17 264
spec 459 5 460
spec 438 1 461
mp 188 264 264
intro 463
intro 464
mp 216 264 465
intro 466
dne 467
mp 188 462 468
mp 204 469 264
mp 89 417 470
= 184 108
imp 472 80
all 473
imp 474 80
imp 436 89
imp 475 476
spec 459 1 460
spec 477 5 478
mp 194 264 264
intro 480
intro 481
mp 203 264 482
intro 483
dne 484
mp 194 479 485
mp 217 486 264
mp 155 471 487
intro 488
intro 489
gen 490
gen 491
gen 492
mp 222 408 493
intro 494
imp 175 80
spec 181 1 264
spec 180 5 497
= 196 93
imp 499 80
all 500
imp 501 80
spec 140 17 264
+ 197 1
= 504 93
imp 505 80
all 506
imp 507 80
= 429 210
imp 509 80
all 510
imp 511 80
+ 210 1
= 513 5
imp 514 80
all 515
imp 516 80
= 429 5
imp 518 80
all 519
imp 520 80
imp 517 521
imp 512 522
= 449 17
imp 524 80
all 525
imp 526 80
= 449 5
imp 528 80
all 529
imp 530 80
imp 89 531
imp 527 532
all 533
* 144 144
spec 106 127 264
spec 534 535 536
spec 523 17 537
mp 201 264 264
intro 539
intro 540
mp 203 264 541
intro 542
dne 543
mp 201 538 544
= 504 183
imp 546 80
all 547
imp 548 80
= 513 418
imp 550 80
all 551
imp 552 80
= 419 5
imp 554 80
all 555
imp 556 80
imp 557 517
imp 553 558
* 195 195
+ 560 1
= 561 17
imp 562 80
all 563
imp 564 80
= 561 5
imp 566 80
all 567
imp 568 80
imp 89 569
imp 565 570
all 571
spec 106 535 264
spec 572 189 573
spec 559 17 574
= 128 93
imp 576 80
all 577
imp 578 80
= 513 116
imp 580 80
all 581
imp 582 80
imp 163 583
imp 579 584
= 196 108
imp 586 80
all 587
imp 588 80
* 195 17
+ 590 1
* 108 5
= 591 592
imp 593 80
all 594
imp 595 80
imp 89 596
imp 589 597
all 598
= 429 93
imp 600 80
all 601
imp 602 80
* 428 17
+ 604 1
= 605 116
imp 606 80
all 607
imp 608 80
imp 89 609
imp 603 610
all 611
all 612
spec 125 144 264
spec 613 5 614
spec 599 144 615
spec 585 5 616
mp 175 617 264
mp 175 618 264
mp 549 575 619
mp 188 620 264
mp 508 545 621
mp 502 503 622
intro 623
mp 496 498 624
intro 625
intro 626
gen 627
gen 628
gen 629
mp 209 495 630
intro 631
imp 155 80
spec 177 1 264
spec 176 5 634
mp 633 635 264
mp 163 264 636
intro 637
dne 638
intro 639
gen 640
gen 641
mp 182 632 642
intro 643
= 1 5
imp 645 80
spec 166 1 264
spec 165 5 647
imp 102 80
imp 649 412
spec 157 5 264
spec 650 1 651
mp 151 652 264
mp 155 648 653
imp 413 102
spec 91 5 264
spec 655 1 656
refl 1
law 658
subst 645 1 5 264 659
mp 85 657 660
mp 89 264 661
intro 662
mp 646 654 663
intro 664
gen 665
gen 666
mp 178 644 667
intro 668
= 128 17
imp 670 80
all 671
imp 672 80
spec 140 5 264
= 196 17
imp 675 80
all 676
imp 677 80
= 196 5
imp 679 80
all 680
imp 681 80
imp 89 682
imp 678 683
= 429 17
imp 685 80
all 686
imp 687 80
imp 89 521
imp 688 689
all 690
spec 106 6 264
spec 691 1 692
spec 684 5 693
imp 413 80
imp 695 682
imp 102 696
spec 166 5 264
spec 697 1 698
mp 89 699 264
mp 159 700 264
mp 163 694 701
mp 155 702 264
mp 673 674 703
intro 704
dne 705
intro 706
intro 707
gen 708
gen 709
mp 171 669 710
intro 711
spec 149 1 264
mp 143 713 264
spec 601 1 264
+ 428 5
= 716 1
+ 93 5
= 1 93
+ 108 17
= 1 720
refl 718
law 722
subst 721 718 17 264 723
refl 17
law 725
subst 719 17 718 724 726
= 716 109
= 1 17
refl 5
law 730
subst 729 5 144 264 731
+ 1 93
+ 51 733
+ 93 144
+ 108 6
= 1 736
= 736 1
+ 93 299
+ 108 302
= 740 1
+ 51 94
+ 108 5
+ 51 743
= 744 299
+ 1 108
= 109 746
spec 15 93 264
spec 747 1 748
refl 742
law 750
subst 745 94 733 749 751
+ 108 299
+ 51 109
= 753 754
+ 439 8
+ 439 1
+ 5 757
= 756 758
all 759
spec 34 93 264
spec 760 51 761
spec 755 1 762
subst 741 742 734 752 763
= 736 109
= 6 1
+ 1 51
spec 15 1 264
spec 14 51 768
+ 5 51
= 1 770
= 770 1
s 276
+ 5 0
s 774
= 775 144
add0 1
law 777
refl 773
law 779
subst 776 276 1 778 780
addS 1 0
law 782
subst 772 773 144 781 783
refl 767
law 785
subst 771 767 144 784 786
subst 766 767 299 769 787
refl 735
law 789
subst 765 144 299 788 790
subst 738 739 734 764 791
subst 737 735 734 792 790
+ 51 93
+ 794 1
+ 51 108
+ 796 5
= 797 1
+ 796 1
= 799 754
spec 306 93 307
spec 800 1 801
subst 798 742 734 752 802
= 716 13
= 428 1
+ 93 51
spec 747 51 748
+ 108 51
= 1 808
= 808 1
+ 93 0
s 811
+ 108 0
s 813
= 814 144
add0 93
law 816
refl 812
law 818
subst 815 811 93 817 819
addS 93 0
law 821
subst 810 812 195 820 822
refl 806
law 824
subst 809 806 195 823 825
subst 805 806 794 807 826
refl 196
law 828
subst 804 195 794 827 829
subst 717 795 734 803 830
subst 717 734 735 793 831
subst 728 144 5 732 832
subst 717 718 17 727 833
mp 675 715 834
intro 835
mp 603 264 836
intro 837
gen 838
mp 147 714 839
intro 840
dne 841
mp 678 264 842
intro 843
= 93 1
= 93 94
subst 645 1 0 264 659
= 1 811
+ 17 0
add0 17
law 850
refl 849
law 852
subst 848 849 17 851 853
subst 846 0 1 847 854
subst 845 25 5 264 855
mp 37 264 856
intro 857
dne 858
mp 678 264 859
intro 860
mp 143 844 861
intro 862
dne 863
mp 678 264 864
intro 865
gen 866
mp 88 264 867
intro 868
dne 869
intro 870
intro 871
gen 872
gen 873
mp 167 712 874
intro 875
= 8 127
imp 877 80
all 878
imp 879 80
imp 179 880
all 881
imp 157 882
all 883
imp 83 80
= 8 0
imp 886 80
all 887
imp 888 80
imp 885 889
all 890
ind 157
spec 83 1 264
mp 83 264 893
intro 894
dne 895
intro 896
gen 897
mp 891 892 898
= 25 195
imp 900 80
all 901
imp 902 80
= 8 428
imp 904 80
all 905
imp 906 80
spec 134 1 264
spec 133 17 908
= 109 5
imp 910 80
all 911
imp 912 80
imp 913 80
= 8 108
imp 915 80
all 916
imp 917 80
imp 914 918
spec 919 1 264
= 429 6
imp 921 80
all 922
imp 923 80
imp 913 924
spec 134 17 264
spec 925 1 926
mp 102 927 264
subst 521 144 5 732 928
mp 678 264 929
intro 930
mp 649 920 931
mp 412 909 932
subst 907 144 5 732 933
mp 903 264 934
intro 935
gen 936
mp 147 714 937
intro 938
dne 939
mp 880 264 940
intro 941
= 8 195
imp 943 80
all 944
imp 945 80
spec 83 6 264
subst 946 0 1 847 947
mp 880 264 948
intro 949
mp 143 942 950
intro 951
dne 952
intro 953
gen 954
intro 955
gen 956
mp 884 899 957
mp 158 876 958
intro 959
= 144 0
imp 961 80
= 6 144
imp 963 80
all 964
imp 965 80
imp 962 966
imp 149 967
all 968
= 0 0
imp 970 80
= 0 144
imp 972 80
all 973
imp 974 80
imp 971 975
ind 149
refl 0
law 978
mp 970 264 979
intro 980
dne 981
intro 982
mp 976 977 983
= 144 144
spec 964 1 264
refl 144
law 987
mp 985 986 988
intro 989
intro 990
intro 991
gen 992
mp 969 984 993
mp 150 960 994
intro 995
nz 1
law 997
+ 5 144
= 999 774
+ 1 6
= 1001 276
= 6 0
imp 1002 1003
+ 1 127
= 1005 13
= 127 5
imp 1006 1007
all 1008
spec 46 144 264
spec 1009 0 1010
spec 1004 5 1011
+ 17 6
= 1013 1
+ 127 5
= 1015 1
= 1 849
add0 5
law 1018
refl 774
law 1020
subst 1017 774 5 1019 1021
subst 1016 5 774 1022 264
+ 51 13
= 1 1015
+ 51 17
+ 1026 5
= 1027 1
+ 51 18
= 1029 299
= 25 42
spec 15 5 264
spec 1031 1 1032
refl 304
law 1034
subst 1030 8 13 1033 1035
+ 1026 1
+ 51 25
= 1037 1038
spec 306 5 307
spec 1039 1 1040
subst 1028 304 1024 1036 1041
= 1015 13
= 127 1
spec 1031 51 1032
+ 17 51
= 1 1046
= 1046 1
s 849
= 1049 144
refl 775
law 1051
subst 1050 774 5 1019 1052
addS 5 0
law 1054
subst 1048 775 6 1053 1055
refl 770
law 1057
subst 1047 770 6 1056 1058
subst 1044 770 302 1045 1059
refl 7
law 1061
subst 1043 6 302 1060 1062
subst 1016 303 1024 1042 1063
subst 1025 7 1024 1064 1062
+ 5 299
+ 17 302
= 1067 1
+ 17 299
= 1069 1038
+ 93 8
+ 5 94
= 1071 1072
all 1073
spec 34 5 264
spec 1074 51 1075
spec 1070 1 1076
subst 1068 304 1024 1036 1077
= 1013 25
refl 999
law 1080
subst 1079 144 299 788 1081
subst 1014 1066 1024 1078 1082
subst 1014 1024 7 1065 1083
subst 1014 7 774 1023 1084
mp 1000 1012 1085
mp 961 998 1086
mp 80 264 1087
intro 1088
gen 1089
mp 138 264 1090
intro 1091
dne 1092
intro 1093
gen 1094
mp 141 996 1095
intro 1096
= 196 127
imp 1098 80
all 1099
imp 1100 80
spec 1099 1 264
+ 195 5
= 1103 144
= 1 718
refl 25
law 1106
subst 1105 25 5 264 1107
subst 729 5 25 1108 731
= 1103 1
+ 51 42
s 25
s 718
= 1 1113
= 1113 1
+ 42 51
+ 5 93
+ 1117 51
= 1118 1
+ 1 1026
= 1066 304
spec 34 1 264
spec 33 51 1122
spec 1121 17 1123
+ 1 1046
+ 5 806
= 1126 8
= 94 733
spec 15 17 264
spec 1128 51 1129
refl 1125
law 1131
subst 1127 1046 1026 1130 1132
+ 1117 1
= 1134 1072
spec 23 1 264
spec 22 17 1136
spec 1135 51 1137
subst 1119 1125 1120 1133 1138
subst 1119 1120 1111 1124 1139
s 42
= 1 1118
+ 42 0
s 1143
+ 1117 0
s 1145
= 1146 144
add0 42
law 1148
refl 1144
law 1150
subst 1147 1143 42 1149 1151
addS 42 0
law 1153
subst 1119 1144 1141 1152 1154
refl 1116
law 1156
subst 1142 1116 1141 1155 1157
= 1113 144
spec 1128 1 1129
refl 1112
law 1161
subst 1159 25 42 1160 1162
subst 1115 1141 1116 1158 1163
subst 1115 1116 1111 1140 1164
subst 1114 1112 1111 1165 1162
+ 794 5
= 1167 1
+ 51 718
= 1169 299
refl 1038
law 1171
subst 1170 25 42 1160 1172
= 795 742
spec 306 17 307
spec 1174 1 1175
subst 1168 1038 1111 1173 1176
= 1103 13
= 195 1
= 1 806
= 806 1
= 812 144
refl 1049
law 1183
subst 1182 849 17 851 1184
addS 17 0
law 1186
subst 1181 1049 127 1185 1187
refl 1046
law 1189
subst 1180 1046 127 1188 1190
subst 1179 1046 1026 1130 1191
refl 128
law 1193
subst 1178 127 1026 1192 1194
subst 1110 1037 1111 1177 1195
subst 1110 1111 1112 1166 1196
subst 1104 25 5 1109 1197
mp 129 1102 1198
intro 1199
mp 1101 264 1200
intro 1201
gen 1202
mp 88 264 1203
intro 1204
dne 1205
intro 1206
gen 1207
gen 1208
mp 135 1097 1209
intro 1210
* 439 93
+ 1212 1
= 1213 114
imp 1214 80
all 1215
imp 1216 80
v n6
* 1218 108
+ 1219 1
= 1220 1212
imp 1221 80
all 1222
imp 1223 80
* 5 93
* 108 1
+ 1225 1226
+ 1212 1227
= 1228 114
spec 1222 1227 264
* 17 108
+ 1231 61
+ 1219 1232
* 1 93
= 1233 1234
+ 439 5
= 1 439
+ 1218 17
= 1 1238
refl 1236
law 1240
subst 1239 1236 108 264 1241
refl 108
law 1243
subst 1237 108 1236 1242 1244
* 1238 5
+ 1231 1246
+ 1219 1247
* 1238 1
= 1248 1249
= 1 743
refl 94
law 1252
subst 1251 94 17 264 1253
subst 719 17 94 1254 726
= 1248 1
* 1 439
* 93 439
+ 1225 1258
+ 1257 1259
+ 61 1260
* 1236 94
* 1238 743
= 1 1263
= 1263 1
+ 5 439
* 1266 733
+ 17 1218
+ 5 108
* 1268 1269
= 1270 1
+ 61 1225
+ 1257 1258
+ 1272 1273
* 5 17
+ 1275 1231
* 5 1218
* 108 1218
+ 1277 1278
+ 1276 1279
= 1280 1
+ 1225 1273
+ 61 1282
+ 1231 1279
+ 1275 1284
+ 1275 1
= 1285 1286
+ 1277 1
+ 1231 1288
+ 1231 1
+ 1277 1290
= 1289 1291
+ 1258 8
+ 1258 1
+ 5 1294
= 1293 1295
all 1296
spec 34 1225 264
spec 1297 1257 1298
spec 1292 1258 1299
refl 1283
law 1301
subst 1287 1282 1260 1300 1302
+ 1276 1
+ 1275 1290
= 1304 1305
* 17 93
+ 1307 5
+ 1308 1
+ 1307 8
= 1309 1310
all 1311
spec 23 61 264
spec 1312 1225 1313
spec 1306 1273 1314
subst 1281 1283 1261 1303 1315
* 5 733
* 439 733
+ 1317 1318
* 17 1269
* 1218 1269
+ 1320 1321
= 1322 1
+ 1272 1318
+ 1276 1321
= 1325 1304
= 1321 1
* 439 1
+ 1328 1212
* 1218 5
+ 1330 1219
= 1331 1
+ 1257 1212
+ 1277 1219
= 1334 1288
* 1218 1
* 1 1218
= 1336 1337
spec 63 439 264
spec 1338 93 1339
refl 1333
law 1341
subst 1335 1212 1258 1340 1342
+ 1 1219
= 1331 1344
spec 1338 1 1339
refl 1329
law 1347
subst 1345 1328 1257 1346 1348
subst 1332 1333 1273 1343 1349
* 1218 8
+ 1330 1336
= 1351 1352
v n7
* 1354 8
* 1354 5
* 1354 1
+ 1356 1357
= 1355 1358
all 1359
spec 71 439 264
spec 1360 1 1361
spec 1353 93 1362
subst 1327 1329 1273 1350 1363
refl 1324
law 1365
subst 1326 1318 1273 1364 1366
+ 1 1321
= 1322 1368
= 1320 1
+ 56 1225
+ 66 1231
+ 1 1231
= 1372 1373
* 1 17
= 67 1375
spec 63 5 264
spec 1376 1 1377
refl 1371
law 1379
subst 1374 56 61 1378 1380
* 93 8
* 93 1
+ 116 1383
= 1382 1384
all 1385
spec 71 5 264
spec 1386 1 1387
spec 69 93 1388
subst 1370 1371 1272 1381 1389
refl 1319
law 1391
subst 1369 1317 1272 1390 1392
subst 1323 1324 1274 1367 1393
* 1268 1
+ 67 1336
= 1395 1396
* 718 1
+ 1383 56
= 1398 1399
all 1400
spec 77 5 264
spec 1401 439 1402
spec 1397 733 1403
subst 1271 1319 1274 1394 1404
subst 1271 1274 1261 1316 1405
* 1266 94
* 1268 743
= 1408 1395
refl 1407
law 1410
subst 1409 94 733 749 1411
* 1 743
= 1263 1413
+ 1218 1
+ 1 1218
= 1415 1416
spec 15 439 264
spec 1417 5 1418
refl 1262
law 1420
subst 1414 1236 1266 1419 1421
subst 1265 1407 1267 1412 1422
subst 1265 1267 1261 1406 1423
subst 1264 1262 1261 1424 1421
+ 1257 1225
+ 61 1426
+ 1258 1427
+ 1277 1231
+ 1275 1429
+ 1278 1430
= 1431 1
+ 1258 1426
+ 61 1433
+ 1278 1429
+ 1275 1435
= 1436 1286
= 1435 1
+ 1258 1225
+ 1257 1439
+ 1278 1231
+ 1277 1441
= 1442 1288
+ 1278 1
+ 1 1278
= 1444 1445
spec 15 1258 264
spec 1446 1225 1447
refl 1440
law 1449
subst 1443 1439 1259 1448 1450
+ 1278 1288
+ 1277 1444
= 1452 1453
* 439 1354
+ 1455 8
+ 1455 1
+ 5 1457
= 1456 1458
all 1459
spec 34 1258 264
spec 1460 1257 1461
spec 1454 1225 1462
subst 1438 1440 1260 1451 1463
refl 1434
law 1465
subst 1437 1433 1260 1464 1466
+ 1278 1286
+ 1275 1444
= 1468 1469
spec 1460 61 1461
spec 1470 1426 1471
subst 1432 1434 1261 1467 1472
* 1236 1
+ 1225 1474
+ 1258 1475
+ 1278 1247
= 1477 1444
= 1247 1
+ 61 1257
+ 1225 1480
+ 1275 1277
+ 1231 1482
= 1483 1
+ 1225 1257
+ 61 1485
+ 1231 1277
+ 1275 1487
= 1488 1286
= 1290 1373
spec 15 1225 264
spec 1490 1257 1491
refl 1486
law 1493
subst 1489 1485 1426 1492 1494
+ 1231 1286
= 1496 1305
spec 1297 61 1298
spec 1497 1257 1498
subst 1484 1486 1427 1495 1499
= 1247 1290
= 1246 1
* 1266 1
* 1268 5
= 1504 1
+ 56 1328
+ 66 1330
= 1507 1
+ 61 1328
+ 1275 1330
= 1510 1286
refl 1509
law 1512
subst 1511 1328 1257 1346 1513
+ 1 1330
= 1507 1515
refl 1506
law 1517
subst 1516 56 61 1378 1518
subst 1508 1509 1480 1514 1519
spec 1397 1 1403
subst 1505 1506 1480 1520 1521
= 1246 61
refl 1474
law 1524
subst 1523 1236 1266 1419 1525
subst 1502 1503 1480 1522 1526
refl 1475
law 1528
subst 1501 1474 1480 1527 1529
subst 1479 1481 1427 1500 1530
refl 1476
law 1532
subst 1478 1475 1427 1531 1533
+ 1 1247
= 1248 1535
+ 1212 1475
refl 1537
law 1538
subst 1536 1212 1258 1340 1539
subst 1256 1476 1428 1534 1540
subst 1256 1428 1261 1473 1541
subst 1256 1261 1262 1425 1542
subst 1250 94 17 1255 1543
subst 1235 1236 108 1245 1544
mp 1229 1230 1545
intro 1546
mp 1224 264 1547
intro 1548
gen 1549
mp 97 264 1550
intro 1551
dne 1552
mp 1217 264 1553
intro 1554
gen 1555
mp 112 264 1556
intro 1557
dne 1558
intro 1559
intro 1560
gen 1561
gen 1562
gen 1563
gen 1564
mp 126 1211 1565
intro 1566
= 109 17
imp 1568 80
all 1569
imp 1570 80
= 757 93
imp 1572 80
all 1573
imp 1574 80
+ 108 8
= 1576 17
spec 1573 8 264
+ 439 18
= 1579 1
= 1579 13
= 1 108
+ 439 17
= 1 1583
refl 743
law 1585
subst 1584 743 93 264 1586
refl 93
law 1588
subst 1582 93 743 1587 1589
+ 1 1269
+ 743 1
+ 1583 5
= 1 1593
= 1593 1
+ 1269 1
+ 17 439
+ 1597 5
= 1598 1
+ 5 746
spec 1074 1 1075
spec 32 108 1601
+ 5 109
+ 17 1236
= 1604 25
+ 1 439
= 757 1606
spec 15 108 264
spec 1607 1 1608
refl 1603
law 1610
subst 1605 109 746 1609 1611
+ 1597 1
+ 17 757
= 1613 1614
+ 718 1
= 1616 1071
all 1617
spec 23 5 264
spec 1618 108 1619
spec 1615 1 1620
subst 1599 1603 1600 1612 1621
subst 1599 1600 1591 1602 1622
= 1593 13
spec 1607 5 1608
refl 1592
law 1626
subst 1624 743 1269 1625 1627
subst 1595 1596 1591 1623 1628
subst 1594 1592 1591 1629 1627
+ 108 13
+ 5 17
+ 439 1632
= 1633 1
+ 1 743
+ 5 1583
= 1636 8
refl 1635
law 1638
subst 1637 743 1269 1625 1639
+ 1218 8
+ 5 1415
= 1641 1642
all 1643
spec 34 108 264
spec 1644 1 1645
spec 759 5 1646
subst 1634 1635 1591 1640 1647
= 1579 757
refl 1576
law 1650
subst 1649 8 13 1033 1651
subst 1580 1631 1591 1648 1652
subst 1580 1591 1592 1630 1653
subst 1581 743 93 1590 1654
subst 1580 94 17 1255 1655
mp 1577 1578 1656
intro 1657
mp 1575 264 1658
intro 1659
gen 1660
mp 97 264 1661
intro 1662
dne 1663
mp 1571 264 1664
intro 1665
gen 1666
mp 97 264 1667
intro 1668
dne 1669
intro 1670
intro 1671
gen 1672
gen 1673
gen 1674
mp 107 1567 1675
intro 1676
= 774 1
spec 87 0 264
= 849 1
subst 1680 5 1 264 1019
mp 1678 1679 1681
intro 1682
intro 1683
gen 1684
gen 1685
mp 92 1677 1686
intro 1687
spec 81 1 264
spec 3 1 264
mp 3 1689 1690
intro 1691
gen 1692
mp 84 1688 1693
intro 1694
+ 93 17
* 1696 5
= 1697 1
* 1 18
* 5 1696
= 1700 1
+ 1375 61
+ 1225 1275
= 1703 1
+ 67 61
+ 116 1275
+ 116 1
= 1706 1707
spec 63 1 264
spec 62 5 1709
refl 1705
law 1711
subst 1708 61 56 1710 1712
+ 1 1275
= 1703 1714
spec 62 17 1709
refl 1702
law 1717
subst 1715 1375 67 1716 1718
subst 1704 1705 74 1713 1719
* 5 94
+ 1225 56
= 1721 1722
spec 71 1 264
spec 70 17 1724
spec 1723 5 1725
subst 1701 1702 74 1720 1726
* 1696 1
* 1 1696
= 1728 1729
spec 63 18 264
spec 1730 1 1731
subst 1698 1699 74 1727 1732
gen 1733
gen 1734
gen 1735
mp 78 1695 1736
intro 1737
* 17 999
* 17 144
+ 66 1740
= 1739 1741
imp 69 1742
all 1743
* 5 276
* 5 0
+ 56 1746
= 1745 1747
ind 69
* 17 774
= 1750 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1754 1755
* 17 0
= 1 1757
mul0 5
law 1759
refl 1746
law 1761
subst 1758 1746 0 1760 1762
refl 1753
law 1764
subst 1756 0 1746 1763 1765
= 1 1754
add0 56
law 1768
subst 1767 1753 56 1769 1765
subst 1752 1753 1747 1766 1770
= 1750 67
refl 1745
law 1773
subst 1772 276 1 778 1774
subst 1751 56 1747 1771 1775
mp 1748 1749 1776
* 93 1013
= 1778 1
* 17 9
s 18
* 93 1781
= 1782 1
+ 65 17
* 93 18
+ 1785 93
= 1786 1
+ 68 17
* 93 17
+ 1789 116
+ 1790 93
= 1791 1
+ 67 17
+ 66 1793
+ 116 93
+ 1789 1795
+ 1789 1
= 1796 1797
* 93 6
= 1 1799
mulS 17 1
law 1801
refl 1740
law 1803
subst 1800 1740 1793 1802 1804
refl 1794
law 1806
subst 1798 1793 1740 1805 1807
+ 1790 1
+ 1789 1707
= 1809 1810
* 108 93
+ 1812 5
+ 1813 1
+ 1812 8
= 1814 1815
all 1816
spec 23 66 264
spec 1817 67 1818
spec 1811 17 1819
subst 1792 1794 1741 1808 1820
= 1786 733
refl 1784
law 1823
subst 1822 65 68 264 1824
subst 1787 1788 1741 1821 1825
mulS 17 8
law 1827
subst 1783 1784 1741 1826 1828
= 1778 1383
addS 5 1
law 1831
refl 1739
law 1833
subst 1830 999 9 1832 1834
subst 1779 1780 1741 1829 1835
intro 1836
gen 1837
mp 1744 1777 1838
gen 1839
gen 1840
mp 72 1738 1841
intro 1842
* 5 144
* 144 5
= 1844 1845
imp 62 1846
all 1847
* 1 0
= 1849 48
ind 62
= 1746 1
* 0 5
= 1 1853
spec 49 1 264
refl 48
law 1856
subst 1854 48 0 1855 1857
mul0 1
law 1859
subst 1852 0 48 1858 1860
mp 1850 1851 1861
* 17 6
= 1863 1
+ 56 5
+ 66 17
= 1866 1
+ 61 5
* 6 17
= 1 1869
spec 59 1 264
spec 58 5 1871
refl 1845
law 1873
subst 1870 1845 1868 1872 1874
= 1866 42
refl 1865
law 1877
subst 1876 56 61 264 1878
subst 1867 1868 1845 1875 1879
mulS 5 1
law 1881
subst 1864 1865 1845 1880 1882
intro 1883
gen 1884
mp 1848 1862 1885
gen 1886
mp 64 1843 1887
intro 1888
* 6 144
+ 1844 144
= 1890 1891
imp 58 1892
all 1893
* 144 0
+ 1849 0
= 1895 1896
ind 58
* 6 0
= 1899 1
= 0 1
+ 1746 0
= 1 1902
add0 1849
law 1904
refl 1896
law 1906
subst 1903 1896 1849 1905 1907
= 1 1746
refl 1849
law 1910
subst 1909 1849 0 1860 1911
subst 1901 1849 1896 1908 1912
mul0 144
law 1914
subst 1900 0 1896 1913 1915
mp 1897 1898 1916
* 127 6
= 1918 1
+ 55 6
* 127 5
+ 1921 127
= 1922 1
+ 57 6
+ 66 5
+ 1925 127
= 1926 1
+ 57 5
s 1928
+ 1925 17
s 1930
= 1931 1
+ 1865 1
s 1933
+ 1866 5
s 1935
= 1936 1
+ 1865 144
+ 1866 6
= 1939 1001
= 1 1863
refl 1844
law 1942
subst 1941 1844 1865 1882 1943
refl 1938
law 1945
subst 1940 1865 1844 1944 1946
= 1 1939
addS 1865 1
law 1949
subst 1948 1938 1934 1950 1946
subst 1937 1938 1891 1947 1951
= 1931 144
+ 1925 1
+ 1755 5
= 1954 1955
+ 1789 5
+ 1957 1
+ 1797 5
= 1958 1959
all 1960
spec 29 56 264
spec 1961 1 1962
spec 1956 5 1963
refl 1929
law 1965
subst 1953 1928 1933 1964 1966
subst 1932 1934 1891 1952 1967
addS 57 5
law 1969
subst 1927 1929 1891 1968 1970
= 1922 1005
refl 1920
law 1973
subst 1972 55 57 264 1974
subst 1923 1924 1891 1971 1975
mulS 6 1
law 1977
subst 1919 1920 1891 1976 1978
intro 1979
gen 1980
mp 1894 1917 1981
gen 1982
mp 60 1889 1983
intro 1984
* 51 144
= 1986 144
imp 53 1987
all 1988
* 51 0
= 1990 0
ind 53
mul0 51
law 1993
mp 1991 1992 1994
* 51 6
= 1996 1
+ 52 51
+ 333 51
= 1999 1
+ 52 0
s 2001
+ 333 0
s 2003
= 2004 1
s 52
s 333
= 2007 144
refl 2006
law 2009
subst 2008 52 1 264 2010
= 2004 144
add0 52
law 2013
refl 2002
law 2015
subst 2012 2001 52 2014 2016
subst 2005 2006 144 2011 2017
addS 52 0
law 2019
subst 2000 2002 144 2018 2020
mulS 51 1
law 2022
subst 1997 1998 144 2021 2023
intro 2024
gen 2025
mp 1989 1995 2026
mp 54 1985 2027
intro 2028
* 0 144
= 2030 0
imp 49 2031
all 2032
* 0 0
= 2034 0
ind 49
mul0 0
law 2037
mp 2035 2036 2038
* 0 6
= 2040 1
+ 48 0
+ 1853 0
= 2043 1
add0 48
law 2045
subst 2044 48 0 264 2046
mulS 0 1
law 2048
subst 2041 2042 0 2047 2049
intro 2050
gen 2051
mp 2033 2039 2052
mp 50 2029 2053
intro 2054
= 94 25
= 93 17
imp 2056 2057
= 109 8
= 108 5
imp 2059 2060
all 2061
spec 40 17 264
spec 2062 5 2063
spec 2058 1 2064
= 718 1
= 1117 1
spec 14 5 768
subst 2067 13 8 2068 264
subst 2066 42 8 2069 1160
mp 36 2065 2070
intro 2071
gen 2072
gen 2073
gen 2074
mp 47 2055 2075
intro 2076
+ 17 144
= 2078 999
imp 2079 37
imp 38 2080
all 2081
= 774 276
imp 2083 85
ind 38
subst 1680 276 1 778 264
subst 413 774 1 2086 1022
intro 2087
mp 2084 2085 2088
= 1112 9
inj 25 8
law 2091
+ 93 6
= 2093 1
subst 2094 999 9 1832 264
= 1 2093
addS 17 1
law 2097
refl 2078
law 2099
subst 2096 2078 1112 2098 2100
subst 1115 2078 9 2095 2101
mp 2090 2092 2102
mp 36 264 2103
intro 2104
intro 2105
gen 2106
mp 2082 2089 2107
gen 2108
gen 2109
mp 41 2077 2110
intro 2111
+ 93 18
= 2113 1
+ 1696 5
= 2115 1
+ 1632 1
+ 17 93
+ 2118 1
+ 17 94
= 2119 2120
spec 1618 17 1619
spec 2121 1 2122
= 2115 13
spec 1128 5 1129
refl 19
law 2126
subst 2124 18 1632 2125 2127
subst 2116 2117 31 2123 2128
= 1 2115
+ 1696 1
+ 93 25
= 2131 2132
= 1592 1576
all 2134
spec 23 17 264
spec 2135 5 2136
spec 2133 1 2137
subst 2130 19 20 2138 2127
subst 2114 19 31 2129 2139
gen 2140
gen 2141
gen 2142
mp 35 2112 2143
intro 2144
+ 17 13
+ 718 17
= 1 2147
spec 2135 1 2136
spec 1617 5 2149
refl 26
law 2151
subst 2148 26 2146 2150 2152
= 2113 94
refl 20
law 2155
subst 2154 8 13 1033 2156
subst 2114 2146 26 2153 2157
subst 2116 20 26 2158 2138
gen 2159
gen 2160
gen 2161
mp 30 2145 2162
intro 2163
+ 18 144
+ 17 999
= 2165 2166
imp 21 2167
all 2168
+ 8 0
+ 5 276
= 2170 2171
ind 21
+ 18 0
= 2174 1
= 18 25
= 1 774
refl 276
law 2178
subst 2177 276 1 778 2179
refl 8
law 2181
subst 2176 1 276 2180 2182
add0 8
law 2184
subst 2175 8 2171 2183 2185
mp 2172 2173 2186
+ 1696 6
= 2188 1
s 19
s 2115
= 2191 1
s 20
s 2113
= 2194 1
+ 17 9
+ 93 1781
= 2197 94
= 1 1013
subst 2199 999 9 1832 1081
refl 2196
law 2201
subst 2198 9 999 2200 2202
= 1 2197
addS 17 8
law 2205
subst 2204 2196 2193 2206 2202
subst 2195 2196 2166 2203 2207
= 2191 144
refl 2190
law 2210
subst 2209 19 20 264 2211
subst 2192 2193 2166 2208 2212
addS 18 1
law 2214
subst 2189 2190 2166 2213 2215
intro 2216
gen 2217
mp 2169 2187 2218
gen 2219
gen 2220
mp 24 2164 2221
intro 2222
+ 144 5
= 999 2224
imp 14 2225
all 2226
= 276 2
ind 14
+ 0 5
= 1 2230
refl 2
law 2232
subst 2231 2 1 1690 2233
subst 1678 1 2 2234 778
mp 2228 2229 2235
= 1781 1
s 13
+ 6 17
= 1 2239
spec 11 1 264
spec 10 5 2241
refl 2224
law 2243
subst 2240 2224 2238 2242 2244
= 1781 144
refl 9
law 2247
subst 2246 8 13 264 2248
subst 2237 2238 2224 2245 2249
subst 1014 9 2224 2250 1832
intro 2251
gen 2252
mp 2227 2236 2253
gen 2254
mp 16 2223 2255
intro 2256
+ 6 144
s 999
= 2258 2259
imp 10 2260
all 2261
+ 144 0
= 2263 773
ind 10
+ 6 0
= 2266 1
subst 963 1 276 2180 988
add0 144
law 2269
subst 2267 144 773 2268 2270
mp 2264 2265 2271
+ 127 6
= 2273 1
s 7
s 1015
= 2276 1
s 9
s 1781
= 2279 144
refl 2278
law 2281
subst 2280 9 999 2200 2282
= 2276 144
refl 2275
law 2285
subst 2284 7 9 264 2286
subst 2277 2278 2259 2283 2287
addS 6 1
law 2289
subst 2274 2275 2259 2288 2290
intro 2291
gen 2292
mp 2262 2272 2293
gen 2294
mp 12 2257 2295
intro 2296
+ 0 144
= 2298 144
imp 3 2299
all 2300
+ 0 0
= 2302 0
ind 3
add0 0
law 2305
mp 2303 2304 2306
+ 0 6
= 2308 1
s 2
s 2230
= 2311 144
refl 2310
law 2313
subst 2312 2 1 264 2314
addS 0 1
law 2316
subst 2309 2310 144 2315 2317
intro 2318
gen 2319
mp 2301 2307 2320
mp 4 2297 2321"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((n0 * n0) + n1) = (Nat.succ 0)) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = ((Nat.succ n0) * (Nat.succ n0))) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((n0 * n0) + n1) = (Nat.succ 0))) ∧ (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = ((Nat.succ n0) * (Nat.succ n0))))) → (n0 = (Nat.succ 0)))) :=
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
