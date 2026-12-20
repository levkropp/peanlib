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
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
s 6
+ 12 2
s 0
* 14 14
= 13 15
imp 16 8
all 17
imp 18 8
imp 19 8
imp 11 20
imp 21 8
= 2 5
imp 22 23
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
s 51
= 224 225
imp 226 80
all 227
imp 228 80
s 225
+ 230 1
* 225 225
= 231 232
imp 233 80
all 234
imp 235 80
imp 236 80
imp 229 237
imp 238 80
= 190 225
imp 240 80
all 241
imp 242 80
= 231 197
imp 244 80
all 245
imp 246 80
imp 247 80
imp 243 248
imp 249 80
= 184 225
imp 251 80
all 252
imp 253 80
= 231 210
imp 255 80
all 256
imp 257 80
imp 258 80
imp 254 259
imp 260 80
imp 250 85
imp 261 262
all 263
hyp
spec 221 225 265
spec 264 1 266
spec 263 51 267
mp 250 268 265
+ 223 51
= 270 225
spec 227 51 265
= 270 1
+ 51 51
= 1 225
= 1 274
= 274 1
+ 51 0
s 278
= 279 144
add0 51
law 281
refl 279
law 283
subst 280 278 51 282 284
addS 51 0
law 286
subst 277 279 225 285 287
refl 274
law 289
subst 276 274 225 288 290
refl 225
law 292
subst 275 225 274 291 293
+ 1 51
= 270 295
spec 53 51 265
refl 270
law 298
subst 296 223 51 297 299
subst 273 274 225 294 300
mp 271 272 301
intro 302
mp 229 265 303
+ 230 51
= 305 232
spec 234 51 265
= 305 1
+ 51 274
+ 51 309
= 1 232
= 232 1
* 274 274
= 313 1
+ 274 274
+ 274 1
+ 51 1
+ 51 317
= 316 318
+ 51 5
+ 320 1
+ 51 8
= 321 322
all 323
spec 23 51 265
spec 324 51 325
spec 319 274 326
* 51 274
+ 328 328
= 329 1
+ 274 328
= 331 316
= 328 1
+ 223 223
= 334 1
+ 51 223
= 336 317
refl 336
law 338
subst 337 223 51 297 339
+ 1 223
= 334 341
refl 334
law 343
subst 342 223 51 297 344
subst 335 336 274 340 345
* 51 317
+ 223 52
= 347 348
* 51 8
* 51 5
+ 351 52
= 350 352
all 353
spec 71 51 265
spec 354 51 355
spec 349 51 356
subst 333 334 274 346 357
refl 331
law 359
subst 332 328 274 358 360
+ 1 328
= 329 362
refl 329
law 364
subst 363 328 274 358 365
subst 330 331 315 361 366
* 274 1
+ 52 52
= 368 369
* 320 1
+ 52 56
= 371 372
all 373
spec 77 51 265
spec 374 51 375
spec 370 274 376
subst 314 329 315 367 377
subst 314 315 310 327 378
* 274 225
= 380 368
refl 380
law 382
subst 381 225 274 291 383
* 1 225
= 232 385
refl 232
law 387
subst 386 225 274 291 388
subst 312 380 313 384 389
subst 312 313 310 379 390
subst 311 232 310 391 388
+ 309 51
= 393 1
+ 274 51
+ 51 395
= 396 317
spec 319 51 326
refl 396
law 399
subst 397 395 309 398 400
+ 309 1
+ 51 316
= 402 403
spec 324 274 325
spec 404 51 405
subst 394 396 310 401 406
= 305 295
= 230 1
s 274
= 1 395
= 395 1
+ 274 0
s 413
= 414 144
add0 274
law 416
refl 414
law 418
subst 415 413 274 417 419
addS 274 0
law 421
subst 412 414 410 420 422
refl 395
law 424
subst 411 395 410 423 425
= 230 144
refl 230
law 428
subst 427 225 274 291 429
subst 409 410 395 426 430
subst 409 395 309 398 431
refl 305
law 433
subst 408 230 309 432 434
subst 308 393 310 407 435
subst 308 310 232 392 436
mp 306 307 437
intro 438
mp 236 304 439
intro 440
mp 239 269 441
intro 442
gen 443
intro 444
= 8 93
imp 446 80
all 447
imp 448 80
= 17 1
imp 449 450
imp 102 451
spec 170 5 265
spec 452 1 453
* 93 93
+ 455 1
= 456 108
imp 457 80
all 458
imp 459 80
= 190 108
imp 461 80
all 462
imp 463 80
s 108
+ 465 1
= 466 197
imp 467 80
all 468
imp 469 80
imp 470 80
imp 464 471
imp 472 80
imp 473 102
imp 460 474
v n5
= 184 476
imp 477 80
all 478
imp 479 80
= 190 476
imp 481 80
all 482
imp 483 80
s 476
+ 485 1
= 486 197
imp 487 80
all 488
imp 489 80
imp 490 80
imp 484 491
imp 492 80
imp 493 89
imp 480 494
all 495
spec 208 17 265
spec 496 5 497
spec 475 1 498
mp 188 265 265
intro 500
intro 501
mp 216 265 502
intro 503
dne 504
mp 188 499 505
mp 204 506 265
mp 89 454 507
= 184 108
imp 509 80
all 510
imp 511 80
imp 473 89
imp 512 513
spec 496 1 497
spec 514 5 515
mp 194 265 265
intro 517
intro 518
mp 203 265 519
intro 520
dne 521
mp 194 516 522
mp 217 523 265
mp 155 508 524
intro 525
intro 526
gen 527
gen 528
gen 529
mp 222 445 530
intro 531
imp 175 80
spec 181 1 265
spec 180 5 534
= 196 93
imp 536 80
all 537
imp 538 80
spec 140 17 265
+ 197 1
= 541 93
imp 542 80
all 543
imp 544 80
= 466 210
imp 546 80
all 547
imp 548 80
+ 210 1
= 550 5
imp 551 80
all 552
imp 553 80
= 466 5
imp 555 80
all 556
imp 557 80
imp 554 558
imp 549 559
= 486 17
imp 561 80
all 562
imp 563 80
= 486 5
imp 565 80
all 566
imp 567 80
imp 89 568
imp 564 569
all 570
* 144 144
spec 106 127 265
spec 571 572 573
spec 560 17 574
mp 201 265 265
intro 576
intro 577
mp 203 265 578
intro 579
dne 580
mp 201 575 581
= 541 183
imp 583 80
all 584
imp 585 80
= 550 455
imp 587 80
all 588
imp 589 80
= 456 5
imp 591 80
all 592
imp 593 80
imp 594 554
imp 590 595
* 195 195
+ 597 1
= 598 17
imp 599 80
all 600
imp 601 80
= 598 5
imp 603 80
all 604
imp 605 80
imp 89 606
imp 602 607
all 608
spec 106 572 265
spec 609 189 610
spec 596 17 611
= 128 93
imp 613 80
all 614
imp 615 80
= 550 116
imp 617 80
all 618
imp 619 80
imp 163 620
imp 616 621
= 196 108
imp 623 80
all 624
imp 625 80
* 195 17
+ 627 1
* 108 5
= 628 629
imp 630 80
all 631
imp 632 80
imp 89 633
imp 626 634
all 635
= 466 93
imp 637 80
all 638
imp 639 80
* 465 17
+ 641 1
= 642 116
imp 643 80
all 644
imp 645 80
imp 89 646
imp 640 647
all 648
all 649
spec 125 144 265
spec 650 5 651
spec 636 144 652
spec 622 5 653
mp 175 654 265
mp 175 655 265
mp 586 612 656
mp 188 657 265
mp 545 582 658
mp 539 540 659
intro 660
mp 533 535 661
intro 662
intro 663
gen 664
gen 665
gen 666
mp 209 532 667
intro 668
imp 155 80
spec 177 1 265
spec 176 5 671
mp 670 672 265
mp 163 265 673
intro 674
dne 675
intro 676
gen 677
gen 678
mp 182 669 679
intro 680
= 1 5
imp 682 80
spec 166 1 265
spec 165 5 684
imp 102 80
imp 686 449
spec 157 5 265
spec 687 1 688
mp 151 689 265
mp 155 685 690
imp 450 102
spec 91 5 265
spec 692 1 693
refl 1
law 695
subst 682 1 5 265 696
mp 85 694 697
mp 89 265 698
intro 699
mp 683 691 700
intro 701
gen 702
gen 703
mp 178 681 704
intro 705
= 128 17
imp 707 80
all 708
imp 709 80
spec 140 5 265
= 196 17
imp 712 80
all 713
imp 714 80
= 196 5
imp 716 80
all 717
imp 718 80
imp 89 719
imp 715 720
= 466 17
imp 722 80
all 723
imp 724 80
imp 89 558
imp 725 726
all 727
spec 106 6 265
spec 728 1 729
spec 721 5 730
imp 450 80
imp 732 719
imp 102 733
spec 166 5 265
spec 734 1 735
mp 89 736 265
mp 159 737 265
mp 163 731 738
mp 155 739 265
mp 710 711 740
intro 741
dne 742
intro 743
intro 744
gen 745
gen 746
mp 171 706 747
intro 748
spec 149 1 265
mp 143 750 265
spec 638 1 265
+ 465 5
= 753 1
+ 93 5
= 1 93
+ 108 17
= 1 757
refl 755
law 759
subst 758 755 17 265 760
refl 17
law 762
subst 756 17 755 761 763
= 753 109
= 1 17
refl 5
law 767
subst 766 5 144 265 768
+ 1 93
+ 51 770
+ 93 144
+ 108 6
= 1 773
= 773 1
+ 93 317
+ 108 320
= 777 1
+ 51 94
+ 108 5
+ 51 780
= 781 317
+ 1 108
= 109 783
spec 15 93 265
spec 784 1 785
refl 779
law 787
subst 782 94 770 786 788
+ 108 317
+ 51 109
= 790 791
+ 476 8
+ 476 1
+ 5 794
= 793 795
all 796
spec 34 93 265
spec 797 51 798
spec 792 1 799
subst 778 779 771 789 800
= 773 109
= 6 1
spec 15 1 265
spec 14 51 804
+ 5 51
= 1 806
= 806 1
+ 1 0
s 809
+ 5 0
s 811
= 812 144
add0 1
law 814
refl 810
law 816
subst 813 809 1 815 817
addS 1 0
law 819
subst 808 810 144 818 820
refl 295
law 822
subst 807 295 144 821 823
subst 803 295 317 805 824
refl 772
law 826
subst 802 144 317 825 827
subst 775 776 771 801 828
subst 774 772 771 829 827
+ 51 93
+ 831 1
+ 51 108
+ 833 5
= 834 1
+ 833 1
= 836 791
spec 324 93 325
spec 837 1 838
subst 835 779 771 789 839
= 753 13
= 465 1
+ 93 51
spec 784 51 785
+ 108 51
= 1 845
= 845 1
+ 93 0
s 848
+ 108 0
s 850
= 851 144
add0 93
law 853
refl 849
law 855
subst 852 848 93 854 856
addS 93 0
law 858
subst 847 849 195 857 859
refl 843
law 861
subst 846 843 195 860 862
subst 842 843 831 844 863
refl 196
law 865
subst 841 195 831 864 866
subst 754 832 771 840 867
subst 754 771 772 830 868
subst 765 144 5 769 869
subst 754 755 17 764 870
mp 712 752 871
intro 872
mp 640 265 873
intro 874
gen 875
mp 147 751 876
intro 877
dne 878
mp 715 265 879
intro 880
= 93 1
= 93 94
subst 682 1 0 265 696
= 1 848
+ 17 0
add0 17
law 887
refl 886
law 889
subst 885 886 17 888 890
subst 883 0 1 884 891
subst 882 25 5 265 892
mp 37 265 893
intro 894
dne 895
mp 715 265 896
intro 897
mp 143 881 898
intro 899
dne 900
mp 715 265 901
intro 902
gen 903
mp 88 265 904
intro 905
dne 906
intro 907
intro 908
gen 909
gen 910
mp 167 749 911
intro 912
= 8 127
imp 914 80
all 915
imp 916 80
imp 179 917
all 918
imp 157 919
all 920
imp 83 80
= 8 0
imp 923 80
all 924
imp 925 80
imp 922 926
all 927
ind 157
spec 83 1 265
mp 83 265 930
intro 931
dne 932
intro 933
gen 934
mp 928 929 935
= 25 195
imp 937 80
all 938
imp 939 80
= 8 465
imp 941 80
all 942
imp 943 80
spec 134 1 265
spec 133 17 945
= 109 5
imp 947 80
all 948
imp 949 80
imp 950 80
= 8 108
imp 952 80
all 953
imp 954 80
imp 951 955
spec 956 1 265
= 466 6
imp 958 80
all 959
imp 960 80
imp 950 961
spec 134 17 265
spec 962 1 963
mp 102 964 265
subst 558 144 5 769 965
mp 715 265 966
intro 967
mp 686 957 968
mp 449 946 969
subst 944 144 5 769 970
mp 940 265 971
intro 972
gen 973
mp 147 751 974
intro 975
dne 976
mp 917 265 977
intro 978
= 8 195
imp 980 80
all 981
imp 982 80
spec 83 6 265
subst 983 0 1 884 984
mp 917 265 985
intro 986
mp 143 979 987
intro 988
dne 989
intro 990
gen 991
intro 992
gen 993
mp 921 936 994
mp 158 913 995
intro 996
= 144 0
imp 998 80
= 6 144
imp 1000 80
all 1001
imp 1002 80
imp 999 1003
imp 149 1004
all 1005
= 0 0
imp 1007 80
= 0 144
imp 1009 80
all 1010
imp 1011 80
imp 1008 1012
ind 149
refl 0
law 1015
mp 1007 265 1016
intro 1017
dne 1018
intro 1019
mp 1013 1014 1020
= 144 144
spec 1001 1 265
refl 144
law 1024
mp 1022 1023 1025
intro 1026
intro 1027
intro 1028
gen 1029
mp 1006 1021 1030
mp 150 997 1031
intro 1032
nz 1
law 1034
+ 5 144
= 1036 811
+ 1 6
= 1038 809
= 6 0
imp 1039 1040
+ 1 127
= 1042 13
= 127 5
imp 1043 1044
all 1045
spec 46 144 265
spec 1046 0 1047
spec 1041 5 1048
+ 17 6
= 1050 1
+ 127 5
= 1052 1
= 1 886
add0 5
law 1055
refl 811
law 1057
subst 1054 811 5 1056 1058
subst 1053 5 811 1059 265
+ 51 13
= 1 1052
+ 51 17
+ 1063 5
= 1064 1
+ 51 18
= 1066 317
= 25 42
spec 15 5 265
spec 1068 1 1069
refl 322
law 1071
subst 1067 8 13 1070 1072
+ 1063 1
+ 51 25
= 1074 1075
spec 324 5 325
spec 1076 1 1077
subst 1065 322 1061 1073 1078
= 1052 13
= 127 1
spec 1068 51 1069
+ 17 51
= 1 1083
= 1083 1
s 886
= 1086 144
refl 812
law 1088
subst 1087 811 5 1056 1089
addS 5 0
law 1091
subst 1085 812 6 1090 1092
refl 806
law 1094
subst 1084 806 6 1093 1095
subst 1081 806 320 1082 1096
refl 7
law 1098
subst 1080 6 320 1097 1099
subst 1053 321 1061 1079 1100
subst 1062 7 1061 1101 1099
+ 5 317
+ 17 320
= 1104 1
+ 17 317
= 1106 1075
+ 93 8
+ 5 94
= 1108 1109
all 1110
spec 34 5 265
spec 1111 51 1112
spec 1107 1 1113
subst 1105 322 1061 1073 1114
= 1050 25
refl 1036
law 1117
subst 1116 144 317 825 1118
subst 1051 1103 1061 1115 1119
subst 1051 1061 7 1102 1120
subst 1051 7 811 1060 1121
mp 1037 1049 1122
mp 998 1035 1123
mp 80 265 1124
intro 1125
gen 1126
mp 138 265 1127
intro 1128
dne 1129
intro 1130
gen 1131
mp 141 1033 1132
intro 1133
= 196 127
imp 1135 80
all 1136
imp 1137 80
spec 1136 1 265
+ 195 5
= 1140 144
= 1 755
refl 25
law 1143
subst 1142 25 5 265 1144
subst 766 5 25 1145 768
= 1140 1
+ 51 42
s 25
s 755
= 1 1150
= 1150 1
+ 42 51
+ 5 93
+ 1154 51
= 1155 1
+ 1 1063
= 1103 322
spec 34 1 265
spec 33 51 1159
spec 1158 17 1160
+ 1 1083
+ 5 843
= 1163 8
= 94 770
spec 15 17 265
spec 1165 51 1166
refl 1162
law 1168
subst 1164 1083 1063 1167 1169
+ 1154 1
= 1171 1109
spec 23 1 265
spec 22 17 1173
spec 1172 51 1174
subst 1156 1162 1157 1170 1175
subst 1156 1157 1148 1161 1176
s 42
= 1 1155
+ 42 0
s 1180
+ 1154 0
s 1182
= 1183 144
add0 42
law 1185
refl 1181
law 1187
subst 1184 1180 42 1186 1188
addS 42 0
law 1190
subst 1156 1181 1178 1189 1191
refl 1153
law 1193
subst 1179 1153 1178 1192 1194
= 1150 144
spec 1165 1 1166
refl 1149
law 1198
subst 1196 25 42 1197 1199
subst 1152 1178 1153 1195 1200
subst 1152 1153 1148 1177 1201
subst 1151 1149 1148 1202 1199
+ 831 5
= 1204 1
+ 51 755
= 1206 317
refl 1075
law 1208
subst 1207 25 42 1197 1209
= 832 779
spec 324 17 325
spec 1211 1 1212
subst 1205 1075 1148 1210 1213
= 1140 13
= 195 1
= 1 843
= 843 1
= 849 144
refl 1086
law 1220
subst 1219 886 17 888 1221
addS 17 0
law 1223
subst 1218 1086 127 1222 1224
refl 1083
law 1226
subst 1217 1083 127 1225 1227
subst 1216 1083 1063 1167 1228
refl 128
law 1230
subst 1215 127 1063 1229 1231
subst 1147 1074 1148 1214 1232
subst 1147 1148 1149 1203 1233
subst 1141 25 5 1146 1234
mp 129 1139 1235
intro 1236
mp 1138 265 1237
intro 1238
gen 1239
mp 88 265 1240
intro 1241
dne 1242
intro 1243
gen 1244
gen 1245
mp 135 1134 1246
intro 1247
* 476 93
+ 1249 1
= 1250 114
imp 1251 80
all 1252
imp 1253 80
v n6
* 1255 108
+ 1256 1
= 1257 1249
imp 1258 80
all 1259
imp 1260 80
* 5 93
* 108 1
+ 1262 1263
+ 1249 1264
= 1265 114
spec 1259 1264 265
* 17 108
+ 1268 61
+ 1256 1269
* 1 93
= 1270 1271
+ 476 5
= 1 476
+ 1255 17
= 1 1275
refl 1273
law 1277
subst 1276 1273 108 265 1278
refl 108
law 1280
subst 1274 108 1273 1279 1281
* 1275 5
+ 1268 1283
+ 1256 1284
* 1275 1
= 1285 1286
= 1 780
refl 94
law 1289
subst 1288 94 17 265 1290
subst 756 17 94 1291 763
= 1285 1
* 1 476
* 93 476
+ 1262 1295
+ 1294 1296
+ 61 1297
* 1273 94
* 1275 780
= 1 1300
= 1300 1
+ 5 476
* 1303 770
+ 17 1255
+ 5 108
* 1305 1306
= 1307 1
+ 61 1262
+ 1294 1295
+ 1309 1310
* 5 17
+ 1312 1268
* 5 1255
* 108 1255
+ 1314 1315
+ 1313 1316
= 1317 1
+ 1262 1310
+ 61 1319
+ 1268 1316
+ 1312 1321
+ 1312 1
= 1322 1323
+ 1314 1
+ 1268 1325
+ 1268 1
+ 1314 1327
= 1326 1328
+ 1295 8
+ 1295 1
+ 5 1331
= 1330 1332
all 1333
spec 34 1262 265
spec 1334 1294 1335
spec 1329 1295 1336
refl 1320
law 1338
subst 1324 1319 1297 1337 1339
+ 1313 1
+ 1312 1327
= 1341 1342
* 17 93
+ 1344 5
+ 1345 1
+ 1344 8
= 1346 1347
all 1348
spec 23 61 265
spec 1349 1262 1350
spec 1343 1310 1351
subst 1318 1320 1298 1340 1352
* 5 770
* 476 770
+ 1354 1355
* 17 1306
* 1255 1306
+ 1357 1358
= 1359 1
+ 1309 1355
+ 1313 1358
= 1362 1341
= 1358 1
* 476 1
+ 1365 1249
* 1255 5
+ 1367 1256
= 1368 1
+ 1294 1249
+ 1314 1256
= 1371 1325
* 1255 1
* 1 1255
= 1373 1374
spec 63 476 265
spec 1375 93 1376
refl 1370
law 1378
subst 1372 1249 1295 1377 1379
+ 1 1256
= 1368 1381
spec 1375 1 1376
refl 1366
law 1384
subst 1382 1365 1294 1383 1385
subst 1369 1370 1310 1380 1386
* 1255 8
+ 1367 1373
= 1388 1389
v n7
* 1391 8
* 1391 5
* 1391 1
+ 1393 1394
= 1392 1395
all 1396
spec 71 476 265
spec 1397 1 1398
spec 1390 93 1399
subst 1364 1366 1310 1387 1400
refl 1361
law 1402
subst 1363 1355 1310 1401 1403
+ 1 1358
= 1359 1405
= 1357 1
+ 56 1262
+ 66 1268
+ 1 1268
= 1409 1410
* 1 17
= 67 1412
spec 63 5 265
spec 1413 1 1414
refl 1408
law 1416
subst 1411 56 61 1415 1417
* 93 8
* 93 1
+ 116 1420
= 1419 1421
all 1422
spec 71 5 265
spec 1423 1 1424
spec 69 93 1425
subst 1407 1408 1309 1418 1426
refl 1356
law 1428
subst 1406 1354 1309 1427 1429
subst 1360 1361 1311 1404 1430
* 1305 1
+ 67 1373
= 1432 1433
* 755 1
+ 1420 56
= 1435 1436
all 1437
spec 77 5 265
spec 1438 476 1439
spec 1434 770 1440
subst 1308 1356 1311 1431 1441
subst 1308 1311 1298 1353 1442
* 1303 94
* 1305 780
= 1445 1432
refl 1444
law 1447
subst 1446 94 770 786 1448
* 1 780
= 1300 1450
+ 1255 1
+ 1 1255
= 1452 1453
spec 15 476 265
spec 1454 5 1455
refl 1299
law 1457
subst 1451 1273 1303 1456 1458
subst 1302 1444 1304 1449 1459
subst 1302 1304 1298 1443 1460
subst 1301 1299 1298 1461 1458
+ 1294 1262
+ 61 1463
+ 1295 1464
+ 1314 1268
+ 1312 1466
+ 1315 1467
= 1468 1
+ 1295 1463
+ 61 1470
+ 1315 1466
+ 1312 1472
= 1473 1323
= 1472 1
+ 1295 1262
+ 1294 1476
+ 1315 1268
+ 1314 1478
= 1479 1325
+ 1315 1
+ 1 1315
= 1481 1482
spec 15 1295 265
spec 1483 1262 1484
refl 1477
law 1486
subst 1480 1476 1296 1485 1487
+ 1315 1325
+ 1314 1481
= 1489 1490
* 476 1391
+ 1492 8
+ 1492 1
+ 5 1494
= 1493 1495
all 1496
spec 34 1295 265
spec 1497 1294 1498
spec 1491 1262 1499
subst 1475 1477 1297 1488 1500
refl 1471
law 1502
subst 1474 1470 1297 1501 1503
+ 1315 1323
+ 1312 1481
= 1505 1506
spec 1497 61 1498
spec 1507 1463 1508
subst 1469 1471 1298 1504 1509
* 1273 1
+ 1262 1511
+ 1295 1512
+ 1315 1284
= 1514 1481
= 1284 1
+ 61 1294
+ 1262 1517
+ 1312 1314
+ 1268 1519
= 1520 1
+ 1262 1294
+ 61 1522
+ 1268 1314
+ 1312 1524
= 1525 1323
= 1327 1410
spec 15 1262 265
spec 1527 1294 1528
refl 1523
law 1530
subst 1526 1522 1463 1529 1531
+ 1268 1323
= 1533 1342
spec 1334 61 1335
spec 1534 1294 1535
subst 1521 1523 1464 1532 1536
= 1284 1327
= 1283 1
* 1303 1
* 1305 5
= 1541 1
+ 56 1365
+ 66 1367
= 1544 1
+ 61 1365
+ 1312 1367
= 1547 1323
refl 1546
law 1549
subst 1548 1365 1294 1383 1550
+ 1 1367
= 1544 1552
refl 1543
law 1554
subst 1553 56 61 1415 1555
subst 1545 1546 1517 1551 1556
spec 1434 1 1440
subst 1542 1543 1517 1557 1558
= 1283 61
refl 1511
law 1561
subst 1560 1273 1303 1456 1562
subst 1539 1540 1517 1559 1563
refl 1512
law 1565
subst 1538 1511 1517 1564 1566
subst 1516 1518 1464 1537 1567
refl 1513
law 1569
subst 1515 1512 1464 1568 1570
+ 1 1284
= 1285 1572
+ 1249 1512
refl 1574
law 1575
subst 1573 1249 1295 1377 1576
subst 1293 1513 1465 1571 1577
subst 1293 1465 1298 1510 1578
subst 1293 1298 1299 1462 1579
subst 1287 94 17 1292 1580
subst 1272 1273 108 1282 1581
mp 1266 1267 1582
intro 1583
mp 1261 265 1584
intro 1585
gen 1586
mp 97 265 1587
intro 1588
dne 1589
mp 1254 265 1590
intro 1591
gen 1592
mp 112 265 1593
intro 1594
dne 1595
intro 1596
intro 1597
gen 1598
gen 1599
gen 1600
gen 1601
mp 126 1248 1602
intro 1603
= 109 17
imp 1605 80
all 1606
imp 1607 80
= 794 93
imp 1609 80
all 1610
imp 1611 80
+ 108 8
= 1613 17
spec 1610 8 265
+ 476 18
= 1616 1
= 1616 13
= 1 108
+ 476 17
= 1 1620
refl 780
law 1622
subst 1621 780 93 265 1623
refl 93
law 1625
subst 1619 93 780 1624 1626
+ 1 1306
+ 780 1
+ 1620 5
= 1 1630
= 1630 1
+ 1306 1
+ 17 476
+ 1634 5
= 1635 1
+ 5 783
spec 1111 1 1112
spec 32 108 1638
+ 5 109
+ 17 1273
= 1641 25
+ 1 476
= 794 1643
spec 15 108 265
spec 1644 1 1645
refl 1640
law 1647
subst 1642 109 783 1646 1648
+ 1634 1
+ 17 794
= 1650 1651
+ 755 1
= 1653 1108
all 1654
spec 23 5 265
spec 1655 108 1656
spec 1652 1 1657
subst 1636 1640 1637 1649 1658
subst 1636 1637 1628 1639 1659
= 1630 13
spec 1644 5 1645
refl 1629
law 1663
subst 1661 780 1306 1662 1664
subst 1632 1633 1628 1660 1665
subst 1631 1629 1628 1666 1664
+ 108 13
+ 5 17
+ 476 1669
= 1670 1
+ 1 780
+ 5 1620
= 1673 8
refl 1672
law 1675
subst 1674 780 1306 1662 1676
+ 1255 8
+ 5 1452
= 1678 1679
all 1680
spec 34 108 265
spec 1681 1 1682
spec 796 5 1683
subst 1671 1672 1628 1677 1684
= 1616 794
refl 1613
law 1687
subst 1686 8 13 1070 1688
subst 1617 1668 1628 1685 1689
subst 1617 1628 1629 1667 1690
subst 1618 780 93 1627 1691
subst 1617 94 17 1292 1692
mp 1614 1615 1693
intro 1694
mp 1612 265 1695
intro 1696
gen 1697
mp 97 265 1698
intro 1699
dne 1700
mp 1608 265 1701
intro 1702
gen 1703
mp 97 265 1704
intro 1705
dne 1706
intro 1707
intro 1708
gen 1709
gen 1710
gen 1711
mp 107 1604 1712
intro 1713
= 811 1
spec 87 0 265
= 886 1
subst 1717 5 1 265 1056
mp 1715 1716 1718
intro 1719
intro 1720
gen 1721
gen 1722
mp 92 1714 1723
intro 1724
spec 81 1 265
spec 3 1 265
mp 3 1726 1727
intro 1728
gen 1729
mp 84 1725 1730
intro 1731
+ 93 17
* 1733 5
= 1734 1
* 1 18
* 5 1733
= 1737 1
+ 1412 61
+ 1262 1312
= 1740 1
+ 67 61
+ 116 1312
+ 116 1
= 1743 1744
spec 63 1 265
spec 62 5 1746
refl 1742
law 1748
subst 1745 61 56 1747 1749
+ 1 1312
= 1740 1751
spec 62 17 1746
refl 1739
law 1754
subst 1752 1412 67 1753 1755
subst 1741 1742 74 1750 1756
* 5 94
+ 1262 56
= 1758 1759
spec 71 1 265
spec 70 17 1761
spec 1760 5 1762
subst 1738 1739 74 1757 1763
* 1733 1
* 1 1733
= 1765 1766
spec 63 18 265
spec 1767 1 1768
subst 1735 1736 74 1764 1769
gen 1770
gen 1771
gen 1772
mp 78 1732 1773
intro 1774
* 17 1036
* 17 144
+ 66 1777
= 1776 1778
imp 69 1779
all 1780
* 5 809
* 5 0
+ 56 1783
= 1782 1784
ind 69
* 17 811
= 1787 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1791 1792
* 17 0
= 1 1794
mul0 5
law 1796
refl 1783
law 1798
subst 1795 1783 0 1797 1799
refl 1790
law 1801
subst 1793 0 1783 1800 1802
= 1 1791
add0 56
law 1805
subst 1804 1790 56 1806 1802
subst 1789 1790 1784 1803 1807
= 1787 67
refl 1782
law 1810
subst 1809 809 1 815 1811
subst 1788 56 1784 1808 1812
mp 1785 1786 1813
* 93 1050
= 1815 1
* 17 9
s 18
* 93 1818
= 1819 1
+ 65 17
* 93 18
+ 1822 93
= 1823 1
+ 68 17
* 93 17
+ 1826 116
+ 1827 93
= 1828 1
+ 67 17
+ 66 1830
+ 116 93
+ 1826 1832
+ 1826 1
= 1833 1834
* 93 6
= 1 1836
mulS 17 1
law 1838
refl 1777
law 1840
subst 1837 1777 1830 1839 1841
refl 1831
law 1843
subst 1835 1830 1777 1842 1844
+ 1827 1
+ 1826 1744
= 1846 1847
* 108 93
+ 1849 5
+ 1850 1
+ 1849 8
= 1851 1852
all 1853
spec 23 66 265
spec 1854 67 1855
spec 1848 17 1856
subst 1829 1831 1778 1845 1857
= 1823 770
refl 1821
law 1860
subst 1859 65 68 265 1861
subst 1824 1825 1778 1858 1862
mulS 17 8
law 1864
subst 1820 1821 1778 1863 1865
= 1815 1420
addS 5 1
law 1868
refl 1776
law 1870
subst 1867 1036 9 1869 1871
subst 1816 1817 1778 1866 1872
intro 1873
gen 1874
mp 1781 1814 1875
gen 1876
gen 1877
mp 72 1775 1878
intro 1879
* 5 144
* 144 5
= 1881 1882
imp 62 1883
all 1884
* 1 0
= 1886 48
ind 62
= 1783 1
* 0 5
= 1 1890
spec 49 1 265
refl 48
law 1893
subst 1891 48 0 1892 1894
mul0 1
law 1896
subst 1889 0 48 1895 1897
mp 1887 1888 1898
* 17 6
= 1900 1
+ 56 5
+ 66 17
= 1903 1
+ 61 5
* 6 17
= 1 1906
spec 59 1 265
spec 58 5 1908
refl 1882
law 1910
subst 1907 1882 1905 1909 1911
= 1903 42
refl 1902
law 1914
subst 1913 56 61 265 1915
subst 1904 1905 1882 1912 1916
mulS 5 1
law 1918
subst 1901 1902 1882 1917 1919
intro 1920
gen 1921
mp 1885 1899 1922
gen 1923
mp 64 1880 1924
intro 1925
* 6 144
+ 1881 144
= 1927 1928
imp 58 1929
all 1930
* 144 0
+ 1886 0
= 1932 1933
ind 58
* 6 0
= 1936 1
= 0 1
+ 1783 0
= 1 1939
add0 1886
law 1941
refl 1933
law 1943
subst 1940 1933 1886 1942 1944
= 1 1783
refl 1886
law 1947
subst 1946 1886 0 1897 1948
subst 1938 1886 1933 1945 1949
mul0 144
law 1951
subst 1937 0 1933 1950 1952
mp 1934 1935 1953
* 127 6
= 1955 1
+ 55 6
* 127 5
+ 1958 127
= 1959 1
+ 57 6
+ 66 5
+ 1962 127
= 1963 1
+ 57 5
s 1965
+ 1962 17
s 1967
= 1968 1
+ 1902 1
s 1970
+ 1903 5
s 1972
= 1973 1
+ 1902 144
+ 1903 6
= 1976 1038
= 1 1900
refl 1881
law 1979
subst 1978 1881 1902 1919 1980
refl 1975
law 1982
subst 1977 1902 1881 1981 1983
= 1 1976
addS 1902 1
law 1986
subst 1985 1975 1971 1987 1983
subst 1974 1975 1928 1984 1988
= 1968 144
+ 1962 1
+ 1792 5
= 1991 1992
+ 1826 5
+ 1994 1
+ 1834 5
= 1995 1996
all 1997
spec 29 56 265
spec 1998 1 1999
spec 1993 5 2000
refl 1966
law 2002
subst 1990 1965 1970 2001 2003
subst 1969 1971 1928 1989 2004
addS 57 5
law 2006
subst 1964 1966 1928 2005 2007
= 1959 1042
refl 1957
law 2010
subst 2009 55 57 265 2011
subst 1960 1961 1928 2008 2012
mulS 6 1
law 2014
subst 1956 1957 1928 2013 2015
intro 2016
gen 2017
mp 1931 1954 2018
gen 2019
mp 60 1926 2020
intro 2021
* 51 144
= 2023 144
imp 53 2024
all 2025
* 51 0
= 2027 0
ind 53
mul0 51
law 2030
mp 2028 2029 2031
* 51 6
= 2033 1
+ 52 51
+ 351 51
= 2036 1
+ 52 0
s 2038
+ 351 0
s 2040
= 2041 1
s 52
s 351
= 2044 144
refl 2043
law 2046
subst 2045 52 1 265 2047
= 2041 144
add0 52
law 2050
refl 2039
law 2052
subst 2049 2038 52 2051 2053
subst 2042 2043 144 2048 2054
addS 52 0
law 2056
subst 2037 2039 144 2055 2057
mulS 51 1
law 2059
subst 2034 2035 144 2058 2060
intro 2061
gen 2062
mp 2026 2032 2063
mp 54 2022 2064
intro 2065
* 0 144
= 2067 0
imp 49 2068
all 2069
* 0 0
= 2071 0
ind 49
mul0 0
law 2074
mp 2072 2073 2075
* 0 6
= 2077 1
+ 48 0
+ 1890 0
= 2080 1
add0 48
law 2082
subst 2081 48 0 265 2083
mulS 0 1
law 2085
subst 2078 2079 0 2084 2086
intro 2087
gen 2088
mp 2070 2076 2089
mp 50 2066 2090
intro 2091
= 94 25
= 93 17
imp 2093 2094
= 109 8
= 108 5
imp 2096 2097
all 2098
spec 40 17 265
spec 2099 5 2100
spec 2095 1 2101
= 755 1
= 1154 1
spec 14 5 804
subst 2104 13 8 2105 265
subst 2103 42 8 2106 1197
mp 36 2102 2107
intro 2108
gen 2109
gen 2110
gen 2111
mp 47 2092 2112
intro 2113
+ 17 144
= 2115 1036
imp 2116 37
imp 38 2117
all 2118
= 811 809
imp 2120 85
ind 38
subst 1717 809 1 815 265
subst 450 811 1 2123 1059
intro 2124
mp 2121 2122 2125
= 1149 9
inj 25 8
law 2128
+ 93 6
= 2130 1
subst 2131 1036 9 1869 265
= 1 2130
addS 17 1
law 2134
refl 2115
law 2136
subst 2133 2115 1149 2135 2137
subst 1152 2115 9 2132 2138
mp 2127 2129 2139
mp 36 265 2140
intro 2141
intro 2142
gen 2143
mp 2119 2126 2144
gen 2145
gen 2146
mp 41 2114 2147
intro 2148
+ 93 18
= 2150 1
+ 1733 5
= 2152 1
+ 1669 1
+ 17 93
+ 2155 1
+ 17 94
= 2156 2157
spec 1655 17 1656
spec 2158 1 2159
= 2152 13
spec 1165 5 1166
refl 19
law 2163
subst 2161 18 1669 2162 2164
subst 2153 2154 31 2160 2165
= 1 2152
+ 1733 1
+ 93 25
= 2168 2169
= 1629 1613
all 2171
spec 23 17 265
spec 2172 5 2173
spec 2170 1 2174
subst 2167 19 20 2175 2164
subst 2151 19 31 2166 2176
gen 2177
gen 2178
gen 2179
mp 35 2149 2180
intro 2181
+ 17 13
+ 755 17
= 1 2184
spec 2172 1 2173
spec 1654 5 2186
refl 26
law 2188
subst 2185 26 2183 2187 2189
= 2150 94
refl 20
law 2192
subst 2191 8 13 1070 2193
subst 2151 2183 26 2190 2194
subst 2153 20 26 2195 2175
gen 2196
gen 2197
gen 2198
mp 30 2182 2199
intro 2200
+ 18 144
+ 17 1036
= 2202 2203
imp 21 2204
all 2205
+ 8 0
+ 5 809
= 2207 2208
ind 21
+ 18 0
= 2211 1
= 18 25
= 1 811
refl 809
law 2215
subst 2214 809 1 815 2216
refl 8
law 2218
subst 2213 1 809 2217 2219
add0 8
law 2221
subst 2212 8 2208 2220 2222
mp 2209 2210 2223
+ 1733 6
= 2225 1
s 19
s 2152
= 2228 1
s 20
s 2150
= 2231 1
+ 17 9
+ 93 1818
= 2234 94
= 1 1050
subst 2236 1036 9 1869 1118
refl 2233
law 2238
subst 2235 9 1036 2237 2239
= 1 2234
addS 17 8
law 2242
subst 2241 2233 2230 2243 2239
subst 2232 2233 2203 2240 2244
= 2228 144
refl 2227
law 2247
subst 2246 19 20 265 2248
subst 2229 2230 2203 2245 2249
addS 18 1
law 2251
subst 2226 2227 2203 2250 2252
intro 2253
gen 2254
mp 2206 2224 2255
gen 2256
gen 2257
mp 24 2201 2258
intro 2259
+ 144 5
= 1036 2261
imp 14 2262
all 2263
= 809 2
ind 14
+ 0 5
= 1 2267
refl 2
law 2269
subst 2268 2 1 1727 2270
subst 1715 1 2 2271 815
mp 2265 2266 2272
= 1818 1
s 13
+ 6 17
= 1 2276
spec 11 1 265
spec 10 5 2278
refl 2261
law 2280
subst 2277 2261 2275 2279 2281
= 1818 144
refl 9
law 2284
subst 2283 8 13 265 2285
subst 2274 2275 2261 2282 2286
subst 1051 9 2261 2287 1869
intro 2288
gen 2289
mp 2264 2273 2290
gen 2291
mp 16 2260 2292
intro 2293
+ 6 144
s 1036
= 2295 2296
imp 10 2297
all 2298
+ 144 0
= 2300 810
ind 10
+ 6 0
= 2303 1
subst 1000 1 809 2217 1025
add0 144
law 2306
subst 2304 144 810 2305 2307
mp 2301 2302 2308
+ 127 6
= 2310 1
s 7
s 1052
= 2313 1
s 9
s 1818
= 2316 144
refl 2315
law 2318
subst 2317 9 1036 2237 2319
= 2313 144
refl 2312
law 2322
subst 2321 7 9 265 2323
subst 2314 2315 2296 2320 2324
addS 6 1
law 2326
subst 2311 2312 2296 2325 2327
intro 2328
gen 2329
mp 2299 2309 2330
gen 2331
mp 12 2294 2332
intro 2333
+ 0 144
= 2335 144
imp 3 2336
all 2337
+ 0 0
= 2339 0
ind 3
add0 0
law 2342
mp 2340 2341 2343
+ 0 6
= 2345 1
s 2
s 2267
= 2348 144
refl 2347
law 2350
subst 2349 2 1 265 2351
addS 0 1
law 2353
subst 2346 2347 144 2352 2354
intro 2355
gen 2356
mp 2338 2344 2357
mp 4 2334 2358"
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
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((n0 * n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = ((Nat.succ n0) * (Nat.succ n0))) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((n0 * n0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = ((Nat.succ n0) * (Nat.succ n0))))) → (n0 = (Nat.succ 0)))) :=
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
