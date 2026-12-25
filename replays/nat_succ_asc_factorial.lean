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
v n9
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
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 1 3
v n6
+ 75 104
= 103 105
imp 106 9
all 107
imp 108 9
s 104
v n5
+ 110 111
= 103 112
imp 109 113
+ 105 3
= 115 1
imp 116 9
all 117
imp 118 9
= 3 0
imp 119 120
imp 121 9
imp 114 122
imp 123 9
= 31 104
imp 125 9
all 126
imp 127 9
= 5 0
imp 128 129
+ 104 3
= 131 5
imp 132 9
all 133
imp 134 9
+ 25 32
= 136 39
s 111
+ 138 3
= 139 77
imp 140 9
all 141
imp 142 9
+ 82 111
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 143 149
imp 150 9
imp 151 9
imp 71 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
v n14
= 24 164
imp 165 9
all 166
imp 167 9
imp 168 68
all 169
all 170
v n12
s 172
* 173 5
s 174
= 73 175
imp 176 9
all 177
imp 178 9
* 3 175
+ 180 39
= 13 181
imp 182 9
all 183
imp 184 9
imp 185 9
imp 179 186
imp 187 9
imp 188 9
imp 171 189
imp 190 9
imp 191 9
imp 22 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
v n8
= 24 201
imp 202 9
all 203
imp 204 9
imp 205 68
all 206
all 207
s 32
+ 209 3
* 110 5
s 211
= 210 212
imp 213 9
all 214
imp 215 9
* 3 212
+ 217 32
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 216 223
imp 224 9
imp 225 9
imp 208 226
imp 227 9
imp 228 9
imp 22 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 234 9
all 235
imp 236 9
* 5 3
* 238 111
= 239 13
imp 240 9
imp 237 241
imp 242 9
imp 243 9
imp 200 244
imp 245 9
imp 246 9
imp 163 247
imp 248 9
imp 249 9
imp 137 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 135 264
imp 265 9
imp 130 266
imp 267 9
imp 268 9
imp 124 269
imp 270 9
imp 271 9
all 272
imp 273 9
= 32 238
imp 275 9
imp 274 276
imp 277 9
imp 278 9
imp 102 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
+ 74 104
= 103 288
imp 289 9
all 290
imp 291 9
+ 104 111
= 103 293
imp 292 294
+ 288 3
= 296 1
imp 297 9
all 298
imp 299 9
imp 300 120
imp 301 9
imp 295 302
imp 303 9
imp 304 269
imp 305 9
imp 306 9
all 307
imp 308 9
= 13 238
imp 310 9
imp 309 311
imp 312 9
imp 313 9
imp 102 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 319 9
all 320
imp 321 9
* 32 5
+ 32 13
* 324 3
= 323 325
imp 322 326
imp 287 327
all 328
all 329
all 330
all 331"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
imp 446 201
imp 117 191
imp 891 89
imp 890 892
imp 893 89
imp 894 89
all 895
imp 896 89
all 897
all 898
= 0 0
imp 186 900
+ 127 112
= 902 435
v n10
= 169 904
imp 905 89
all 906
imp 907 89
imp 908 286
all 909
all 910
+ 634 1
s 761
* 913 5
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 435
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 911 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 794
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
s 590
* 948 5
s 949
= 633 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 947 964
imp 965 89
imp 966 89
imp 247 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 169 761
imp 976 89
all 977
imp 978 89
imp 979 286
all 980
all 981
* 844 5
s 983
= 736 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
* 59 0
= 1010 17
imp 1011 89
imp 1009 1012
imp 1013 89
imp 1014 89
imp 975 1015
imp 1016 89
imp 1017 89
imp 940 1018
imp 1019 89
imp 1020 89
imp 903 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 204 1035
imp 1036 89
imp 901 1037
imp 1038 89
imp 186 1039
all 1040
all 1041
+ 435 112
= 1043 583
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 286
all 1050
all 1051
s 794
* 1053 5
s 1054
= 912 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 435
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 247 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 633 915
imp 1081 89
all 1082
imp 1083 89
+ 920 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 911 1093
imp 1094 89
imp 1095 89
imp 247 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 948 1
= 1107 583
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 583 1
= 1114 590
imp 1115 89
all 1116
imp 1117 89
+ 794 112
= 1119 904
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 286
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 912 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 435
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 286
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 633 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 247 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 761
= 1195 17
imp 1196 89
imp 1009 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 1009 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 912 950
imp 1245 89
all 1246
imp 1247 89
+ 955 435
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 947 1257
imp 1258 89
imp 1259 89
imp 247 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 633 234
imp 1269 89
all 1270
imp 1271 89
+ 239 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 289 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 1009 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 736 234
imp 1328 89
all 1329
imp 1330 89
+ 239 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 289 1340
imp 1341 89
imp 1342 89
imp 247 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 736 857
imp 1355 89
all 1356
imp 1357 89
+ 862 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 851 1367
imp 1368 89
imp 1369 89
imp 247 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 590
imp 1379 89
all 1380
imp 1381 89
imp 1382 286
all 1383
all 1384
* 634 5
s 1386
= 736 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 247 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 633 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 247 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 1009 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 369 17
= 1465 127
= 912 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 435
imp 1473 89
all 1474
imp 1475 89
+ 590 112
= 1477 761
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 286
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 912 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 435
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 247 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 286
all 1518
all 1519
s 904
* 1521 5
s 1522
= 633 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 247 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 435
= 1549 17
imp 1550 89
imp 1009 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 912 632
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 633 435
imp 1584 89
all 1585
imp 1586 89
+ 948 112
= 1588 761
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 286
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 633 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 247 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 1009 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 634
+ 1653 1
= 1654 632
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 913
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 286
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 912 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 435
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 247 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 435 127
* 59 1696
= 1697 17
imp 1698 89
imp 1009 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 638 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 843 315
all 1735
all 1736
= 736 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 446 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 633 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 583 112
= 1781 590
= 912 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 435
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 247 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 633 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 247 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 902 127
imp 975 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 633 369
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 736 127
imp 1918 89
all 1919
imp 1920 89
+ 844 112
= 1922 590
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 286
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 633 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 247 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 855 1
= 1983 369
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 736 632
imp 1989 89
all 1990
imp 1991 89
= 1922 948
= 912 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 435
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 247 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 302 902
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 302 2057
imp 2056 2058
+ 902 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 494 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 633 984
imp 2103 89
all 2104
imp 2105 89
+ 989 127
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 982 2115
imp 2116 89
imp 2117 89
imp 247 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
+ 583 435
= 302 2127
imp 2128 89
all 2129
imp 2130 89
= 302 1696
imp 2131 2132
+ 2127 1
= 2134 51
imp 2135 89
all 2136
imp 2137 89
imp 2138 191
imp 2139 89
imp 2133 2140
imp 2141 89
= 7 435
imp 2143 89
all 2144
imp 2145 89
imp 2146 1471
+ 435 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
+ 761 112
= 2153 127
= 633 1488
imp 2155 89
all 2156
imp 2157 89
+ 1493 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 1485 2167
imp 2168 89
imp 2169 89
imp 247 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 1554
imp 2179 89
imp 2180 89
imp 1268 2181
imp 2182 89
imp 2183 89
imp 2154 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2152 2198
imp 2199 89
imp 2147 2200
imp 2201 89
imp 2202 89
imp 2142 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
= 17 59
imp 2209 89
imp 2208 2210
imp 2211 89
imp 2212 89
imp 2126 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
all 2224
all 2225
imp 1111 191
imp 1194 1628
imp 2228 89
imp 2229 89
imp 1157 2230
imp 2231 89
imp 2232 89
imp 1120 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1118 2247
imp 2248 89
imp 2227 2249
imp 2250 89
= 127 59
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
imp 1104 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 1470 191
imp 1548 1628
imp 2266 89
imp 2267 89
imp 1513 2268
imp 2269 89
imp 2270 89
imp 1478 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1476 2285
imp 2286 89
imp 2265 2287
imp 2288 89
imp 2289 2209
imp 2126 2290
imp 2264 2291
all 2292
all 2293
all 2294
all 2295
all 2296
imp 1987 191
imp 2017 1961
imp 2299 89
imp 2300 89
imp 1993 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 1992 2315
imp 2316 89
imp 2298 2317
imp 2318 89
* 369 5
* 1 168
= 2320 2321
imp 2319 2322
imp 1854 2323
all 2324
all 2325
all 2326
all 2327
= 17 0
imp 1470 2329
* 59 583
= 2331 17
imp 2332 89
imp 1009 2333
imp 2334 89
imp 2335 89
imp 1548 2336
imp 2337 89
imp 2338 89
imp 1513 2339
imp 2340 89
imp 2341 89
imp 1478 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 1476 2356
imp 2357 89
imp 2330 2358
imp 2359 89
imp 1582 1471
imp 1624 1554
imp 2362 89
imp 2363 89
imp 1513 2364
imp 2365 89
imp 2366 89
imp 1589 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1587 2381
imp 2382 89
imp 2361 2383
imp 2384 89
imp 1476 1777
= 2148 127
imp 2387 89
all 2388
imp 2389 89
imp 2390 191
imp 2391 89
imp 2386 2392
imp 2393 89
* 5 369
= 2395 70
imp 2394 2396
imp 2385 2397
imp 2360 2398
all 2399
all 2400
all 2401
all 2402
all 2403
+ 904 51
= 169 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 286
all 2410
all 2411
+ 761 51
s 2413
* 2414 5
s 2415
= 633 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2412 2430
imp 2431 89
imp 2432 89
imp 247 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
+ 583 51
= 1107 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 191
+ 2442 1
= 2448 590
imp 2449 89
all 2450
imp 2451 89
+ 794 51
+ 2453 112
= 2454 904
+ 1158 51
= 169 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 286
all 2461
all 2462
+ 1166 51
s 2464
* 2465 5
s 2466
= 633 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 127
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2463 2481
imp 2482 89
imp 2483 89
imp 247 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 1628
imp 2493 89
imp 2494 89
imp 1157 2495
imp 2496 89
imp 2497 89
imp 2455 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2452 2512
imp 2513 89
imp 2447 2514
imp 2515 89
imp 2516 2253
imp 2517 89
imp 2518 89
imp 2441 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
= 135 127
imp 1476 2528
imp 2390 1471
imp 2530 89
imp 2529 2531
imp 2532 89
imp 2251 2210
imp 2534 89
imp 2535 89
imp 1104 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 2209
imp 2533 2545
imp 2527 2546
all 2547
all 2548
all 2549
all 2550
all 2551
= 18 112
imp 1780 2553
imp 132 1471
imp 2555 89
imp 2554 2556
imp 2557 89
imp 1780 443
imp 132 191
imp 2560 89
imp 2559 2561
imp 2562 89
imp 2563 104
imp 2558 2564
all 2565
all 2566
all 2567
all 2568
imp 2132 89
all 2570
imp 2571 89
imp 2572 2053
+ 1696 1
= 2574 51
imp 2575 89
all 2576
imp 2577 89
imp 2578 191
imp 2579 89
imp 2573 2580
imp 2581 89
= 7 127
imp 2583 89
all 2584
imp 2585 89
imp 2586 2329
= 1477 127
imp 1268 2339
imp 2589 89
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 706 2605
imp 2606 89
imp 2587 2607
imp 2608 89
imp 2609 89
imp 2582 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2068 2091
imp 2615 2616
all 2617
all 2618
all 2619
all 2620
imp 2586 1471
imp 1268 1557
imp 2623 89
imp 2624 89
imp 2588 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 706 2639
imp 2640 89
imp 2622 2641
imp 2642 89
imp 2643 89
imp 2582 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 104
imp 2615 2650
all 2651
all 2652
all 2653
all 2654
+ 761 590
= 302 2656
imp 2657 89
all 2658
imp 2659 89
+ 590 583
= 302 2661
imp 2660 2662
+ 2656 1
= 2664 51
imp 2665 89
all 2666
imp 2667 89
imp 2668 191
imp 2669 89
imp 2663 2670
imp 2671 89
= 7 590
imp 2673 89
all 2674
imp 2675 89
imp 2676 1471
+ 590 1
= 2678 5
imp 2679 89
all 2680
imp 2681 89
+ 904 112
= 2683 127
= 633 1132
imp 2685 89
all 2686
imp 2687 89
+ 1137 127
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 1128 2697
imp 2698 89
imp 2699 89
imp 247 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 1554
imp 2709 89
imp 2710 89
imp 1268 2711
imp 2712 89
imp 2713 89
imp 2684 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2682 2728
imp 2729 89
imp 2677 2730
imp 2731 89
imp 2732 89
imp 2672 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 2253
imp 2739 89
imp 2740 89
imp 1104 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2208 2209
imp 2126 2750
imp 2749 2751
all 2752
all 2753
all 2754
all 2755
all 2756
imp 2662 89
all 2758
imp 2759 89
imp 2760 2128
+ 2661 1
= 2762 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 191
imp 2767 89
imp 2761 2768
imp 2769 89
= 7 583
imp 2771 89
all 2772
imp 2773 89
imp 2774 1471
= 1114 5
imp 2776 89
all 2777
imp 2778 89
= 1119 127
imp 1194 1554
imp 2781 89
imp 2782 89
imp 1268 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2779 2800
imp 2801 89
imp 2775 2802
imp 2803 89
imp 2804 89
imp 2770 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 112 59
imp 2811 89
imp 2810 2812
imp 2813 89
imp 2814 89
imp 975 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 736 435
imp 2824 89
all 2825
imp 2826 89
imp 2827 191
= 2148 112
imp 2829 89
all 2830
imp 2831 89
= 2153 583
imp 2178 1628
imp 2834 89
imp 2835 89
imp 1080 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2832 2853
imp 2854 89
imp 2828 2855
imp 2856 89
imp 2857 2812
imp 2858 89
imp 2859 89
imp 975 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2068 2868
imp 2823 2869
all 2870
all 2871
all 2872
all 2873
imp 201 894
all 2875
all 2876
all 2877
= 169 2453
imp 2879 89
all 2880
imp 2881 89
imp 2882 286
all 2883
all 2884
+ 590 51
s 2886
* 2887 5
s 2888
= 633 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 127
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2902 89
imp 2885 2903
imp 2904 89
imp 2905 89
imp 247 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
+ 590 2442
= 302 2915
imp 2916 89
all 2917
imp 2918 89
+ 435 51
+ 583 2920
= 302 2921
imp 2919 2922
+ 2915 1
= 2924 51
imp 2925 89
all 2926
imp 2927 89
imp 2928 191
imp 2929 89
imp 2923 2930
imp 2931 89
= 7 2442
imp 2933 89
all 2934
imp 2935 89
imp 2936 1471
= 2448 5
imp 2938 89
all 2939
imp 2940 89
= 2454 127
imp 2492 1554
imp 2943 89
imp 2944 89
imp 1268 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2941 2962
imp 2963 89
imp 2937 2964
imp 2965 89
imp 2966 89
imp 2932 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 2812
imp 2973 89
imp 2974 89
imp 2914 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
+ 948 583
= 302 2984
imp 2985 89
all 2986
imp 2987 89
+ 844 435
= 302 2989
imp 2988 2990
+ 2984 1
= 2992 51
imp 2993 89
all 2994
imp 2995 89
imp 2996 191
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 2805
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 2210
imp 3006 89
imp 3007 89
imp 975 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 5 324
imp 3016 3017
imp 2983 3018
all 3019
all 3020
all 3021
all 3022
+ 127 51
s 3024
+ 3025 1
+ 112 51
= 3026 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 191
+ 3027 1
= 3033 3024
imp 3034 89
all 3035
imp 3036 89
+ 2442 112
= 3038 2886
= 169 2464
imp 3040 89
all 3041
imp 3042 89
imp 3043 286
all 3044
all 3045
s 2405
* 3047 5
s 3048
= 912 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 435
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3046 3063
imp 3064 89
imp 3065 89
imp 247 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
+ 1045 51
= 169 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 286
all 3080
all 3081
s 2453
* 3083 5
s 3084
= 633 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 127
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 89
imp 3082 3099
imp 3100 89
imp 3101 89
imp 247 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 1628
imp 3111 89
imp 3112 89
imp 3074 3113
imp 3114 89
imp 3115 89
imp 3039 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3037 3130
imp 3131 89
imp 3032 3132
imp 3133 89
* 3027 5
+ 17 51
* 1 3136
= 3135 3137
imp 3134 3138
imp 1854 3139
all 3140
all 3141
all 3142
all 3143
s 2442
+ 3145 1
= 3146 2920
imp 3147 89
all 3148
imp 3149 89
imp 3150 191
+ 2920 1
= 3152 2442
imp 3153 89
all 3154
imp 3155 89
+ 2413 112
= 3157 2453
= 912 2467
imp 3159 89
all 3160
imp 3161 89
+ 2472 435
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 2463 3171
imp 3172 89
imp 3173 89
imp 247 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
+ 1129 51
= 169 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 286
all 3188
all 3189
s 3075
* 3191 5
s 3192
= 633 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3190 3207
imp 3208 89
imp 3209 89
imp 247 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 1628
imp 3219 89
imp 3220 89
imp 3182 3221
imp 3222 89
imp 3223 89
imp 3158 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3156 3238
imp 3239 89
imp 3151 3240
imp 3241 89
imp 3242 2812
imp 3243 89
imp 3244 89
imp 2914 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
+ 844 1
= 3254 435
imp 3255 89
all 3256
imp 3257 89
imp 3258 191
= 2148 583
imp 3260 89
all 3261
imp 3262 89
= 2153 794
= 912 1169
imp 3265 89
all 3266
imp 3267 89
+ 1174 435
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
imp 3276 89
imp 1165 3277
imp 3278 89
imp 3279 89
imp 247 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 2836
imp 3289 89
imp 3290 89
imp 3264 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3263 3305
imp 3306 89
imp 3259 3307
imp 3308 89
imp 3309 2210
imp 3310 89
imp 3311 89
imp 975 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
* 3027 1
= 5 3321
imp 3320 3322
imp 3253 3323
all 3324
all 3325
all 3326
all 3327
imp 2289 2210
imp 3329 89
imp 3330 89
imp 2126 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 191
imp 1741 3340
all 3341
all 3342
all 3343
= 169 1053
imp 3345 89
all 3346
imp 3347 89
imp 3348 286
all 3349
all 3350
s 948
* 3352 5
s 3353
= 633 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 127
= 17 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
imp 3367 89
imp 3351 3368
imp 3369 89
imp 3370 89
imp 247 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
+ 590 844
= 302 3380
imp 3381 89
all 3382
imp 3383 89
+ 583 634
= 302 3385
imp 3384 3386
+ 3380 1
= 3388 51
imp 3389 89
all 3390
imp 3391 89
imp 3392 191
imp 3393 89
imp 3387 3394
imp 3395 89
= 7 844
imp 3397 89
all 3398
imp 3399 89
imp 3400 1471
= 3254 5
imp 3402 89
all 3403
imp 3404 89
+ 1053 112
= 3406 127
s 1158
= 169 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 286
all 3413
all 3414
s 1167
* 3416 5
s 3417
= 633 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3415 3432
imp 3433 89
imp 3434 89
imp 247 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 1554
imp 3444 89
imp 3445 89
imp 1268 3446
imp 3447 89
imp 3448 89
imp 3407 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3405 3463
imp 3464 89
imp 3401 3465
imp 3466 89
imp 3467 89
imp 3396 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 2812
imp 3474 89
imp 3475 89
imp 3379 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 2810 2210
imp 3485 89
imp 3486 89
imp 975 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
* 2057 1
= 5 3496
imp 3495 3497
imp 3484 3498
all 3499
all 3500
all 3501
all 3502
= 169 1521
imp 3504 89
all 3505
imp 3506 89
imp 3507 286
all 3508
all 3509
s 913
* 3511 5
s 3512
= 633 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 127
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
imp 3526 89
imp 3510 3527
imp 3528 89
imp 3529 89
imp 247 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
+ 761 948
= 302 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 3381
+ 3539 1
= 3545 51
imp 3546 89
all 3547
imp 3548 89
imp 3549 191
imp 3550 89
imp 3544 3551
imp 3552 89
= 7 948
imp 3554 89
all 3555
imp 3556 89
imp 3557 1471
= 1107 5
imp 3559 89
all 3560
imp 3561 89
+ 1521 112
= 3563 127
s 1121
= 169 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 286
all 3570
all 3571
s 1130
* 3573 5
s 3574
= 633 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 127
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3572 3589
imp 3590 89
imp 3591 89
imp 247 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 1554
imp 3601 89
imp 3602 89
imp 1268 3603
imp 3604 89
imp 3605 89
imp 3564 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3562 3620
imp 3621 89
imp 3558 3622
imp 3623 89
imp 3624 89
imp 3553 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 2210
imp 3631 89
imp 3632 89
imp 3538 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
+ 794 435
= 302 3644
imp 3645 89
all 3646
imp 3647 89
+ 761 127
= 302 3649
imp 3648 3650
+ 3644 1
= 3652 51
imp 3653 89
all 3654
imp 3655 89
imp 3656 191
imp 3657 89
imp 3651 3658
imp 3659 89
imp 3660 2203
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 2210
imp 3666 89
imp 3667 89
imp 2126 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
hyp
spec 2225 112 3680
spec 3679 168 3681
* 902 5
= 146 3683
* 435 112
= 3685 1
imp 2738 2812
imp 3687 89
imp 3688 89
imp 1104 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
+ 794 913
= 302 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 3540
+ 3698 1
= 3704 51
imp 3705 89
all 3706
imp 3707 89
imp 3708 191
imp 3709 89
imp 3703 3710
imp 3711 89
= 7 913
imp 3713 89
all 3714
imp 3715 89
imp 3716 1471
+ 913 1
= 3718 5
imp 3719 89
all 3720
imp 3721 89
+ 1486 112
= 3723 127
v n16
s 3725
= 169 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 286
all 3731
all 3732
s 3408
* 3734 5
s 3735
= 633 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 127
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
imp 3749 89
imp 3733 3750
imp 3751 89
imp 3752 89
imp 247 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 1554
imp 3762 89
imp 3763 89
imp 1268 3764
imp 3765 89
imp 3766 89
imp 3724 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3722 3781
imp 3782 89
imp 3717 3783
imp 3784 89
imp 3785 89
imp 3712 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 2812
imp 3792 89
imp 3793 89
imp 1958 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
+ 794 761
= 302 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 2657
+ 3803 1
= 3809 51
imp 3810 89
all 3811
imp 3812 89
imp 3813 191
imp 3814 89
imp 3808 3815
imp 3816 89
= 7 761
imp 3818 89
all 3819
imp 3820 89
imp 3821 1471
+ 761 1
= 3823 5
imp 3824 89
all 3825
imp 3826 89
+ 1045 112
= 3828 127
= 169 3725
imp 3830 89
all 3831
imp 3832 89
imp 3833 286
all 3834
all 3835
* 3408 5
s 3837
= 633 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 127
= 17 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
imp 3851 89
imp 3836 3852
imp 3853 89
imp 3854 89
imp 247 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 1554
imp 3864 89
imp 3865 89
imp 1268 3866
imp 3867 89
imp 3868 89
imp 3829 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3827 3883
imp 3884 89
imp 3822 3885
imp 3886 89
imp 3887 89
imp 3817 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 2210
imp 3894 89
imp 3895 89
imp 1830 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
* 1696 1
= 5 3905
imp 3904 3906
imp 3802 3907
+ 904 1053
= 302 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 3699
+ 3909 1
= 3915 51
imp 3916 89
all 3917
imp 3918 89
imp 3919 191
imp 3920 89
imp 3914 3921
imp 3922 89
= 7 1053
imp 3924 89
all 3925
imp 3926 89
imp 3927 1471
+ 1053 1
= 3929 5
imp 3930 89
all 3931
imp 3932 89
+ 1167 112
= 3934 127
v n17
s 3936
= 169 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 286
all 3942
all 3943
s 3565
* 3945 5
s 3946
= 633 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 127
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 89
imp 3944 3961
imp 3962 89
imp 3963 89
imp 247 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 1554
imp 3973 89
imp 3974 89
imp 1268 3975
imp 3976 89
imp 3977 89
imp 3935 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3933 3992
imp 3993 89
imp 3928 3994
imp 3995 89
imp 3996 89
imp 3923 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 2812
imp 4003 89
imp 4004 89
imp 1624 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
+ 904 794
= 302 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 3804
+ 4014 1
= 4020 51
imp 4021 89
all 4022
imp 4023 89
imp 4024 191
imp 4025 89
imp 4019 4026
imp 4027 89
= 7 794
imp 4029 89
all 4030
imp 4031 89
imp 4032 1471
+ 794 1
= 4034 5
imp 4035 89
all 4036
imp 4037 89
+ 1166 112
= 4039 127
= 169 3936
imp 4041 89
all 4042
imp 4043 89
imp 4044 286
all 4045
all 4046
* 3565 5
s 4048
= 633 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 127
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4047 4063
imp 4064 89
imp 4065 89
imp 247 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 1554
imp 4075 89
imp 4076 89
imp 1268 4077
imp 4078 89
imp 4079 89
imp 4040 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4038 4094
imp 4095 89
imp 4033 4096
imp 4097 89
imp 4098 89
imp 4028 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 2210
imp 4105 89
imp 4106 89
imp 1548 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
* 2127 1
= 5 4116
imp 4115 4117
imp 4013 4118
all 4119
+ 1045 844
= 302 4121
imp 4122 89
all 4123
imp 4124 89
+ 904 634
= 302 4126
imp 4125 4127
+ 4121 1
= 4129 51
imp 4130 89
all 4131
imp 4132 89
imp 4133 191
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 3468
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 2812
imp 4143 89
imp 4144 89
imp 3379 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
+ 1045 583
= 302 4154
imp 4155 89
all 4156
imp 4157 89
+ 904 435
= 302 4159
imp 4158 4160
+ 4154 1
= 4162 51
imp 4163 89
all 4164
imp 4165 89
imp 4166 191
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 2805
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 2210
imp 4176 89
imp 4177 89
imp 975 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
+ 590 17
* 4187 1
= 5 4188
imp 4186 4189
imp 4153 4190
all 4191
all 4192
spec 3502 127 3680
spec 4193 112 4194
spec 4120 1 4195
spec 3908 5 4196
mp 3641 4197 3680
mp 3697 4198 3680
= 1 5
+ 913 590
= 302 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 2985
+ 4201 1
= 4207 51
imp 4208 89
all 4209
imp 4210 89
imp 4211 191
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 2733
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 2253
imp 4221 89
imp 4222 89
imp 1104 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
+ 761 2886
= 302 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 2916
+ 4232 1
= 4238 51
imp 4239 89
all 4240
imp 4241 89
imp 4242 191
imp 4243 89
imp 4237 4244
imp 4245 89
= 7 2886
imp 4247 89
all 4248
imp 4249 89
imp 4250 1471
+ 2886 1
= 4252 5
imp 4253 89
all 4254
imp 4255 89
+ 2405 112
= 4257 127
+ 1121 51
= 169 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 286
all 4264
all 4265
s 3183
* 4267 5
s 4268
= 633 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 127
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4266 4283
imp 4284 89
imp 4285 89
imp 247 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 1554
imp 4295 89
imp 4296 89
imp 1268 4297
imp 4298 89
imp 4299 89
imp 4258 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4256 4314
imp 4315 89
imp 4251 4316
imp 4317 89
imp 4318 89
imp 4246 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 2210
imp 4325 89
imp 4326 89
imp 2441 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
+ 794 2413
= 302 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 4233
+ 4336 1
= 4342 51
imp 4343 89
all 4344
imp 4345 89
imp 4346 191
imp 4347 89
imp 4341 4348
imp 4349 89
= 7 2413
imp 4351 89
all 4352
imp 4353 89
imp 4354 1471
+ 2413 1
= 4356 5
imp 4357 89
all 4358
imp 4359 89
+ 3075 112
= 4361 127
+ 3725 51
= 169 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 286
all 4368
all 4369
s 2456
* 4371 5
s 4372
= 633 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 127
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 4386 89
imp 4370 4387
imp 4388 89
imp 4389 89
imp 247 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 1554
imp 4399 89
imp 4400 89
imp 1268 4401
imp 4402 89
imp 4403 89
imp 4362 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4360 4418
imp 4419 89
imp 4355 4420
imp 4421 89
imp 4422 89
imp 4350 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 2812
imp 4429 89
imp 4430 89
imp 3110 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
+ 1053 761
= 302 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 4202
+ 4440 1
= 4446 51
imp 4447 89
all 4448
imp 4449 89
imp 4450 191
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4454 3888
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 2210
imp 4460 89
imp 4461 89
imp 1830 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
* 435 1
= 5 4471
imp 4470 4472
imp 4439 4473
= 633 3049
imp 4475 89
all 4476
imp 4477 89
+ 3054 127
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 3046 4487
imp 4488 89
imp 4489 89
imp 247 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
+ 904 2453
= 302 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 4337
+ 4499 1
= 4505 51
imp 4506 89
all 4507
imp 4508 89
imp 4509 191
imp 4510 89
imp 4504 4511
imp 4512 89
= 7 2453
imp 4514 89
all 4515
imp 4516 89
imp 4517 1471
+ 2453 1
= 4519 5
imp 4520 89
all 4521
imp 4522 89
+ 2464 112
= 4524 127
+ 3936 51
= 169 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 286
all 4531
all 4532
s 4259
* 4534 5
s 4535
= 633 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4533 4550
imp 4551 89
imp 4552 89
imp 247 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 1554
imp 4562 89
imp 4563 89
imp 1268 4564
imp 4565 89
imp 4566 89
imp 4525 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4523 4581
imp 4582 89
imp 4518 4583
imp 4584 89
imp 4585 89
imp 4513 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 2812
imp 4592 89
imp 4593 89
imp 4498 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
+ 1521 794
= 302 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 4441
+ 4603 1
= 4609 51
imp 4610 89
all 4611
imp 4612 89
imp 4613 191
imp 4614 89
imp 4608 4615
imp 4616 89
imp 4617 4099
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 2210
imp 4623 89
imp 4624 89
imp 1548 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 583 1
= 5 4634
imp 4633 4635
imp 4602 4636
all 4637
+ 1045 2442
= 302 4639
imp 4640 89
all 4641
imp 4642 89
+ 904 2920
= 302 4644
imp 4643 4645
+ 4639 1
= 4647 51
imp 4648 89
all 4649
imp 4650 89
imp 4651 191
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4655 2967
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 2812
imp 4661 89
imp 4662 89
imp 2914 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
+ 1486 583
= 302 4672
imp 4673 89
all 4674
imp 4675 89
+ 1521 435
= 302 4677
imp 4676 4678
+ 4672 1
= 4680 51
imp 4681 89
all 4682
imp 4683 89
imp 4684 191
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 2805
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 2210
imp 4694 89
imp 4695 89
imp 975 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
* 590 1
= 5 4705
imp 4704 4706
imp 4671 4707
all 4708
all 4709
spec 3022 127 3680
spec 4710 112 4711
spec 4638 1 4712
spec 4474 17 4713
+ 794 127
= 302 4715
imp 4716 89
all 4717
imp 4718 89
= 302 2153
imp 4719 4720
+ 4715 1
= 4722 51
imp 4723 89
all 4724
imp 4725 89
imp 4726 191
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 2644
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 2812
imp 4736 89
imp 4737 89
imp 1447 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
= 632 1
+ 51 112
= 1 3024
+ 1 127
= 128 4750
spec 15 112 3680
spec 4751 51 4752
refl 3027
law 4754
subst 4749 3027 4748 4753 4755
= 3024 1
+ 112 0
s 4758
+ 127 0
s 4760
= 4761 193
add0 112
law 4763
refl 4759
law 4765
subst 4762 4758 112 4764 4766
addS 112 0
law 4768
subst 4757 4759 369 4767 4769
subst 4749 3027 369 4770 4755
subst 4747 3027 4748 4753 4771
subst 4747 4748 3027 4756 4772
subst 4746 369 3027 4773 3680
mp 4335 4714 4774
mp 4231 4775 3680
refl 1
law 4777
subst 4200 1 146 4776 4778
subst 3686 1 3683 4199 4779
mp 3684 3680 4780
intro 4781
gen 4782
mp 3643 3682 4783
intro 4784
dne 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
intro 4792
= 2057 0
imp 4794 89
= 902 193
imp 4796 89
all 4797
spec 198 2057 3680
mp 4795 4799 3680
= 17 3683
= 112 1
+ 1 51
* 4803 5
* 1696 17
= 1 4805
* 1 17
+ 5 51
* 4808 17
= 4807 4809
= 1 1696
refl 902
law 4812
subst 4811 902 193 3680 4813
* 6 17
= 4815 1
+ 64 5
= 1 4809
= 4809 1
* 302 5
+ 51 5
* 4821 17
= 4822 1
+ 5 64
= 25 42
spec 15 5 3680
spec 4825 64 4826
+ 233 64
* 51 17
* 5 17
+ 4829 4830
+ 1 4830
= 4831 4832
spec 56 5 3680
refl 4828
law 4835
subst 4833 233 5 4834 4836
* 4821 1
+ 55 59
= 4838 4839
all 4840
spec 80 51 3680
spec 4841 1 4842
spec 4840 5 4843
subst 4823 4828 4824 4837 4844
subst 4823 4824 4817 4827 4845
= 4809 4807
spec 15 1 3680
spec 14 51 4848
refl 4804
law 4850
subst 4847 4803 302 4849 4851
subst 4819 4820 4817 4846 4852
subst 4818 4804 4817 4853 4851
= 4815 4807
= 6 1
= 1 4808
= 4808 1
+ 1 0
s 4859
+ 5 0
s 4861
= 4862 193
add0 1
law 4864
refl 4860
law 4866
subst 4863 4859 1 4865 4867
addS 1 0
law 4869
subst 4858 4860 193 4868 4870
refl 4803
law 4872
subst 4857 4803 193 4871 4873
subst 4856 4803 302 4849 4874
* 193 5
refl 4876
law 4877
subst 4855 193 302 4875 4878
subst 4816 4820 4817 4846 4879
subst 4816 4817 4804 4854 4880
subst 4810 193 902 4814 4881
refl 3683
law 4883
subst 4806 3683 4804 4882 4884
= 736 583
imp 4886 89
all 4887
imp 4888 89
imp 4889 191
= 1114 112
imp 4891 89
all 4892
imp 4893 89
= 1119 583
imp 1080 2230
imp 4896 89
imp 4897 89
imp 4895 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4894 4912
imp 4913 89
imp 4890 4914
imp 4915 89
imp 4916 2812
imp 4917 89
imp 4918 89
imp 1104 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
s 3027
+ 4928 1
= 4929 2442
imp 4930 89
all 4931
imp 4932 89
imp 4933 191
= 2448 3027
imp 4935 89
all 4936
imp 4937 89
= 2454 2442
= 912 3085
imp 4940 89
all 4941
imp 4942 89
+ 3090 435
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 89
imp 3082 4952
imp 4953 89
imp 4954 89
imp 247 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 2495
imp 4964 89
imp 4965 89
imp 4939 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4938 4980
imp 4981 89
imp 4934 4982
imp 4983 89
imp 4984 2253
imp 4985 89
imp 4986 89
imp 2441 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
= 3026 2886
imp 4996 89
all 4997
imp 4998 89
imp 4999 191
= 4252 3024
imp 5001 89
all 5002
imp 5003 89
= 4257 2886
imp 4294 1628
imp 5006 89
imp 5007 89
imp 3074 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5004 5025
imp 5026 89
imp 5000 5027
imp 5028 89
= 435 59
imp 5030 89
imp 5029 5031
imp 5032 89
imp 5033 89
imp 3110 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
= 633 590
imp 5043 89
all 5044
imp 5045 89
imp 5046 191
= 2678 127
imp 5048 89
all 5049
imp 5050 89
= 2683 590
imp 2708 1628
imp 5053 89
imp 5054 89
imp 1806 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5051 5072
imp 5073 89
imp 5047 5074
imp 5075 89
imp 5076 2210
imp 5077 89
imp 5078 89
imp 1830 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
* 4808 1
= 112 5088
imp 5087 5089
imp 5042 5090
s 2920
+ 5092 1
= 5093 2413
imp 5094 89
all 5095
imp 5096 89
imp 5097 191
= 4356 2920
imp 5099 89
all 5100
imp 5101 89
= 4361 2413
= 912 3193
imp 5104 89
all 5105
imp 5106 89
+ 3198 435
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 89
imp 3190 5116
imp 5117 89
imp 5118 89
imp 247 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 4398 1628
imp 5128 89
imp 5129 89
imp 5127 5130
imp 5131 89
imp 5132 89
imp 5103 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5102 5147
imp 5148 89
imp 5098 5149
imp 5150 89
imp 5151 2812
imp 5152 89
imp 5153 89
imp 4498 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 912 761
imp 5163 89
all 5164
imp 5165 89
imp 5166 191
= 3823 435
imp 5168 89
all 5169
imp 5170 89
= 3828 761
imp 3863 1628
imp 5173 89
imp 5174 89
imp 1513 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5171 5192
imp 5193 89
imp 5167 5194
imp 5195 89
imp 5196 2210
imp 5197 89
imp 5198 89
imp 1548 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
* 3136 1
= 5 5208
imp 5207 5209
imp 5162 5210
all 5211
spec 3327 1 3680
spec 3326 112 5213
spec 5212 17 5214
spec 5091 5 5215
= 736 2886
imp 5217 89
all 5218
imp 5219 89
imp 5220 191
= 4252 112
imp 5222 89
all 5223
imp 5224 89
= 4257 583
imp 1080 5008
imp 5227 89
imp 5228 89
imp 5226 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5225 5243
imp 5244 89
imp 5221 5245
imp 5246 89
imp 5247 5031
imp 5248 89
imp 5249 89
imp 3110 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
subst 4857 4803 302 4849 4873
subst 4856 302 4803 5259 4875
subst 4857 193 902 4814 5260
s 2656
+ 5262 1
= 5263 112
imp 5264 89
all 5265
imp 5266 89
imp 5267 191
= 113 2656
imp 5269 89
all 5270
imp 5271 89
+ 1045 904
= 1781 5273
+ 3725 1121
= 169 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 286
all 5280
all 5281
+ 1158 1129
s 5283
* 5284 5
s 5285
= 912 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 435
= 17 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 89
imp 5282 5300
imp 5301 89
imp 5302 89
imp 247 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 1858
imp 5312 89
imp 5313 89
imp 5274 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5272 5328
imp 5329 89
imp 5268 5330
imp 5331 89
imp 5332 5031
imp 5333 89
imp 5334 89
imp 1447 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
+ 435 632
= 302 5344
imp 5345 89
all 5346
imp 5347 89
+ 51 902
+ 127 369
= 5349 5350
imp 5348 5351
+ 5344 1
= 5353 51
imp 5354 89
all 5355
imp 5356 89
= 902 0
imp 5357 5358
imp 5359 89
imp 5352 5360
imp 5361 89
imp 3630 2253
imp 5363 89
imp 5364 89
imp 3538 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 3791 5031
imp 5374 89
imp 5375 89
imp 1958 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 3386 89
all 5385
imp 5386 89
imp 5387 5345
+ 3385 1
= 5389 51
imp 5390 89
all 5391
imp 5392 89
imp 5393 191
imp 5394 89
imp 5388 5395
imp 5396 89
= 736 948
imp 5398 89
all 5399
imp 5400 89
imp 5401 191
= 1107 112
imp 5403 89
all 5404
imp 5405 89
= 3563 583
imp 3600 1628
imp 5408 89
imp 5409 89
imp 1080 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5406 5427
imp 5428 89
imp 5402 5429
imp 5430 89
imp 5431 5031
imp 5432 89
imp 5433 89
imp 1958 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5397 5442
imp 5384 5443
= 736 913
imp 5445 89
all 5446
imp 5447 89
imp 5448 191
= 3718 112
imp 5450 89
all 5451
imp 5452 89
= 3723 583
imp 3761 1628
imp 5455 89
imp 5456 89
imp 1080 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5453 5474
imp 5475 89
imp 5449 5476
imp 5477 89
imp 5478 2812
imp 5479 89
imp 5480 89
imp 1624 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 3396 5489
imp 4013 5490
all 5491
imp 4175 2812
imp 5493 89
imp 5494 89
imp 975 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 4720 89
all 5504
imp 5505 89
= 302 4187
imp 5506 5507
+ 2153 1
= 5509 51
imp 5510 89
all 5511
imp 5512 89
imp 5513 191
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 2868
imp 5503 5518
all 5519
all 5520
spec 2873 127 3680
spec 5521 369 5522
spec 5492 17 5523
spec 5444 902 5524
mp 5373 5525 3680
imp 5345 5397
= 8 3385
= 25 3380
imp 5529 89
all 5530
imp 5531 89
imp 5532 5528
= 3388 17
imp 5534 89
all 5535
imp 5536 89
imp 5537 191
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5528 5541
all 5542
spec 2877 5350 3680
spec 5543 51 5544
spec 5527 902 5545
+ 51 1696
= 5547 1
+ 112 127
+ 51 5549
= 1 5344
= 5344 1
+ 127 4748
+ 51 127
+ 435 5554
= 5555 1
= 5547 302
+ 1 435
= 2148 5558
spec 15 127 3680
spec 5559 112 5560
refl 5349
law 5562
subst 5557 902 5549 5561 5563
+ 435 302
+ 51 2148
= 5565 5566
+ 583 8
+ 5 1114
= 5568 5569
all 5570
spec 34 127 3680
spec 5571 51 5572
spec 5567 112 5573
subst 5556 5349 5550 5564 5574
= 5344 2148
refl 5350
law 5577
subst 5576 369 4748 4772 5578
subst 5552 5553 5550 5575 5579
subst 5551 5350 5550 5580 5578
subst 5548 5550 5350 5581 5564
mp 5351 5546 5582
mp 5362 5526 5583
subst 5343 369 3027 4773 5584
subst 5258 902 4803 5261 5585
mp 4995 5216 5586
imp 3893 2253
imp 5588 89
imp 5589 89
imp 1830 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 736 590
imp 5599 89
all 5600
imp 5601 89
imp 5602 191
= 2678 112
imp 5604 89
all 5605
imp 5606 89
= 2683 583
imp 1080 5055
imp 5609 89
imp 5610 89
imp 5608 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5607 5625
imp 5626 89
imp 5603 5627
imp 5628 89
imp 5629 2253
imp 5630 89
imp 5631 89
imp 1830 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 2142 5640
imp 5598 5641
imp 4104 2812
imp 5643 89
imp 5644 89
imp 1548 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 736 761
imp 5654 89
all 5655
imp 5656 89
imp 5657 191
= 3823 112
imp 5659 89
all 5660
imp 5661 89
= 3828 583
imp 1080 5175
imp 5664 89
imp 5665 89
imp 5663 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5662 5680
imp 5681 89
imp 5658 5682
imp 5683 89
imp 5684 2812
imp 5685 89
imp 5686 89
imp 1548 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 2770 5695
imp 5653 5696
all 5697
spec 5521 112 5522
spec 5698 5 5699
spec 5642 1 5700
mp 3697 5701 3680
imp 2132 2142
= 8 2127
= 25 2661
imp 5705 89
all 5706
imp 5707 89
imp 5708 5704
= 2762 17
imp 5710 89
all 5711
imp 5712 89
imp 5713 191
imp 5714 89
imp 5709 5715
imp 5716 89
imp 5704 5717
all 5718
spec 2877 902 3680
spec 5719 51 5720
spec 5703 1 5721
= 4821 1
subst 4811 902 4803 5261 4813
subst 5723 4803 902 5724 5259
mp 2053 5722 5725
mp 2582 5702 5726
mp 4927 5587 5727
subst 4802 4804 3683 4885 5728
mp 4801 3680 5729
intro 5730
gen 5731
mp 4798 4800 5732
intro 5733
dne 5734
mp 3497 3680 5735
intro 5736
= 17 1
= 1 3683
= 64 0
= 1 902
refl 2057
law 5742
subst 5741 2057 0 3680 5743
spec 49 1 3680
subst 5740 0 2057 5744 5745
refl 3496
law 5747
subst 5739 3496 0 5746 5748
s 2127
+ 5750 1
= 5751 634
imp 5752 89
all 5753
imp 5754 89
imp 5755 191
= 912 2127
imp 5757 89
all 5758
imp 5759 89
+ 913 112
= 5761 3803
= 169 5283
imp 5763 89
all 5764
imp 5765 89
imp 5766 286
all 5767
all 5768
+ 1166 1045
s 5770
* 5771 5
s 5772
= 912 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 435
= 17 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
imp 5786 89
imp 5769 5787
imp 5788 89
imp 5789 89
imp 247 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
= 633 1670
imp 5799 89
all 5800
imp 5801 89
+ 1675 127
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
imp 1667 5811
imp 5812 89
imp 5813 89
imp 247 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 1628
imp 5823 89
imp 5824 89
imp 5798 5825
imp 5826 89
imp 5827 89
imp 5762 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5760 5842
imp 5843 89
imp 5756 5844
imp 5845 89
imp 5846 2812
imp 5847 89
imp 5848 89
imp 3379 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
s 902
+ 5858 1
= 5859 369
imp 5860 89
all 5861
imp 5862 89
s 1696
+ 5864 1
= 5865 632
imp 5866 89
all 5867
imp 5868 89
s 2661
+ 5870 1
= 5871 844
imp 5872 89
all 5873
imp 5874 89
imp 5875 191
= 3254 2661
imp 5877 89
all 5878
imp 5879 89
= 3406 4014
+ 1121 1158
= 169 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 286
all 5887
all 5888
+ 1129 1166
s 5890
* 5891 5
s 5892
= 912 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 435
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
imp 5906 89
imp 5889 5907
imp 5908 89
imp 5909 89
imp 247 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 3443 1628
imp 5919 89
imp 5920 89
imp 5918 5921
imp 5922 89
imp 5923 89
imp 5881 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5880 5938
imp 5939 89
imp 5876 5940
imp 5941 89
imp 5942 2210
imp 5943 89
imp 5944 89
imp 3538 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 191
imp 5869 5954
= 5751 17
imp 5956 89
all 5957
imp 5958 89
= 5263 127
imp 5960 89
all 5961
imp 5962 89
imp 5963 191
= 128 2656
imp 5965 89
all 5966
imp 5967 89
= 1477 5273
imp 5311 2268
imp 5970 89
imp 5971 89
imp 5969 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5968 5986
imp 5987 89
imp 5964 5988
imp 5989 89
imp 5990 2210
imp 5991 89
imp 5992 89
imp 2126 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 191
imp 5959 6002
all 6003
spec 3343 2057 3680
spec 6004 168 6005
spec 5955 5 6006
= 7 632
imp 6008 89
all 6009
imp 6010 89
spec 306 17 3680
subst 6011 0 2057 5744 6012
mp 5863 6007 6013
= 302 5350
imp 6015 89
all 6016
imp 6017 89
+ 51 2057
+ 112 168
= 6019 6020
imp 6018 6021
+ 5350 1
= 6023 51
imp 6024 89
all 6025
imp 6026 89
imp 6027 4794
imp 6028 89
imp 6022 6029
imp 6030 89
imp 5348 6015
imp 5357 191
imp 6033 89
imp 6032 6034
imp 6035 89
= 736 844
imp 6037 89
all 6038
imp 6039 89
imp 6040 191
= 3254 112
imp 6042 89
all 6043
imp 6044 89
= 3406 583
imp 1080 5921
imp 6047 89
imp 6048 89
imp 6046 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6045 6063
imp 6064 89
imp 6041 6065
imp 6066 89
imp 6067 2253
imp 6068 89
imp 6069 89
imp 3538 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6036 6078
imp 5373 6079
imp 5431 2812
imp 6081 89
imp 6082 89
imp 1958 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 5397 6091
imp 3802 6092
all 6093
+ 904 583
= 302 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 3645
+ 6095 1
= 6101 51
imp 6102 89
all 6103
imp 6104 89
imp 6105 191
imp 6106 89
imp 6100 6107
imp 6108 89
imp 6109 2805
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 2812
imp 6115 89
imp 6116 89
imp 975 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
= 302 1477
imp 6126 89
all 6127
imp 6128 89
+ 583 17
= 302 6130
imp 6129 6131
+ 1477 1
= 6133 51
imp 6134 89
all 6135
imp 6136 89
imp 6137 191
imp 6138 89
imp 6132 6139
imp 6140 89
imp 6141 2868
imp 6125 6142
all 6143
all 6144
spec 2873 112 3680
spec 6145 168 6146
spec 6094 5 6147
spec 6080 2057 6148
mp 3484 6149 3680
imp 6015 6036
= 8 5344
= 25 3385
imp 6153 89
all 6154
imp 6155 89
imp 6156 6152
= 5389 17
imp 6158 89
all 6159
imp 6160 89
imp 6161 191
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6152 6165
all 6166
spec 2877 6020 3680
spec 6167 51 6168
spec 6151 2057 6169
= 5349 1
+ 17 112
+ 51 6172
= 1 5350
= 5350 1
+ 51 17
+ 112 6176
= 5553 1
= 5349 302
spec 4751 17 4752
refl 6019
law 6181
subst 6179 2057 6172 6180 6182
+ 127 302
+ 51 128
= 6184 6185
+ 435 8
+ 5 2148
= 6187 6188
all 6189
spec 34 112 3680
spec 6190 51 6191
spec 6186 17 6192
subst 6178 6019 6173 6183 6193
= 5350 128
= 369 1
+ 1 112
= 113 6197
spec 15 17 3680
spec 6198 51 6199
= 1 3027
= 3027 1
+ 17 0
s 6203
= 4759 193
add0 17
law 6206
refl 6204
law 6208
subst 6205 6203 17 6207 6209
addS 17 0
law 6211
subst 6202 6204 168 6210 6212
refl 3136
law 6214
subst 6201 3136 168 6213 6215
subst 6196 3136 6176 6200 6216
refl 6020
law 6218
subst 6195 168 6176 6217 6219
subst 6175 6177 6173 6194 6220
subst 6174 6020 6173 6221 6219
subst 6171 6173 6020 6222 6183
mp 6021 6170 6223
mp 6031 6150 6224
mp 5857 6014 6225
subst 5738 0 3496 5749 6226
mp 3497 3680 6227
intro 6228
mp 4795 5737 6229
intro 6230
dne 6231
intro 6232
intro 6233
gen 6234
gen 6235
gen 6236
gen 6237
mp 3503 4793 6238
intro 6239
imp 1412 89
all 6241
spec 888 5 3680
* 1 0
mul0 1
law 6245
imp 1775 900
imp 1830 1015
imp 6248 89
imp 6249 89
imp 1806 6250
imp 6251 89
imp 6252 89
imp 1782 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 1780 6267
imp 6268 89
imp 6247 6269
imp 6270 89
imp 3309 2812
imp 6272 89
imp 6273 89
imp 975 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
= 3718 590
imp 6283 89
all 6284
imp 6285 89
imp 6286 191
= 2678 761
imp 6288 89
all 6289
imp 6290 89
= 2683 1045
= 912 3838
imp 6293 89
all 6294
imp 6295 89
+ 3843 435
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 3836 6305
imp 6306 89
imp 6307 89
imp 247 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 5055
imp 6317 89
imp 6318 89
imp 6292 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6291 6333
imp 6334 89
imp 6287 6335
imp 6336 89
imp 6337 5031
imp 6338 89
imp 6339 89
imp 1830 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 3309 2811
imp 975 6349
imp 6348 6350
all 6351
= 3929 761
imp 6353 89
all 6354
imp 6355 89
imp 6356 191
= 3823 794
imp 6358 89
all 6359
imp 6360 89
= 3828 1166
= 912 4049
imp 6363 89
all 6364
imp 6365 89
+ 4054 435
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 4047 6375
imp 6376 89
imp 6377 89
imp 247 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 5175
imp 6387 89
imp 6388 89
imp 6362 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6361 6403
imp 6404 89
imp 6357 6405
imp 6406 89
imp 6407 2253
imp 6408 89
imp 6409 89
imp 1548 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 2251 2209
imp 1104 6419
imp 6418 6420
all 6421
all 6422
+ 1521 1
= 6424 583
imp 6425 89
all 6426
imp 6427 89
imp 6428 191
= 1114 904
imp 6430 89
all 6431
imp 6432 89
= 1119 1129
v n18
= 169 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 286
all 6440
all 6441
* 3726 5
s 6443
= 912 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 435
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
imp 6457 89
imp 6442 6458
imp 6459 89
imp 6460 89
imp 247 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 2230
imp 6470 89
imp 6471 89
imp 6434 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6433 6486
imp 6487 89
imp 6429 6488
imp 6489 89
imp 6490 2253
imp 6491 89
imp 6492 89
imp 1104 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
= 3718 127
imp 6502 89
all 6503
imp 6504 89
imp 6505 191
= 128 761
imp 6507 89
all 6508
imp 6509 89
= 1477 1045
imp 6316 2268
imp 6512 89
imp 6513 89
imp 6511 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6510 6528
imp 6529 89
imp 6506 6530
imp 6531 89
imp 6532 2209
imp 2126 6533
imp 6501 6534
all 6535
all 6536
all 6537
spec 2296 112 3680
spec 6538 17 6539
spec 6423 5 6540
spec 6352 1 6541
spec 2292 0 6542
mp 6282 6543 3680
mp 1412 6544 3680
= 912 5
imp 6546 89
all 6547
imp 6548 89
imp 6549 900
= 8 435
imp 6551 89
all 6552
imp 6553 89
= 902 761
imp 1513 1018
imp 6556 89
imp 6557 89
imp 6555 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6554 6572
imp 6573 89
imp 6550 6574
imp 6575 89
imp 6549 6576
spec 1041 112 3680
spec 6577 17 6578
mp 1775 6579 3680
mp 6271 6545 6580
subst 5738 6244 0 6246 6581
mp 1471 3680 6582
intro 6583
gen 6584
mp 6242 6243 6585
intro 6586
dne 6587
intro 6588
intro 6589
gen 6590
gen 6591
gen 6592
mp 3344 6240 6593
intro 6594
imp 1009 89
all 6596
spec 888 17 3680
* 3024 5
= 17 6599
imp 3309 89
all 6601
= 1107 17
imp 6603 89
all 6604
imp 6605 89
imp 6606 191
= 25 590
imp 6608 89
all 6609
imp 6610 89
= 1043 904
imp 1157 1745
imp 6613 89
imp 6614 89
imp 6612 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6611 6629
imp 6630 89
imp 6607 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
spec 2051 127 3680
spec 6636 112 6637
* 2920 17
= 112 6639
+ 2887 1
= 6641 2442
imp 6642 89
all 6643
imp 6644 89
imp 6645 191
= 2448 2886
imp 6647 89
all 6648
imp 6649 89
= 2454 2405
= 912 4269
imp 6652 89
all 6653
imp 6654 89
+ 4274 435
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 4266 6664
imp 6665 89
imp 6666 89
imp 247 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 2495
imp 6676 89
imp 6677 89
imp 6651 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6650 6692
imp 6693 89
imp 6646 6694
imp 6695 89
imp 6696 89
all 6697
+ 2414 1
= 6699 17
imp 6700 89
all 6701
imp 6702 89
imp 6703 191
= 25 2413
imp 6705 89
all 6706
imp 6707 89
= 1043 3075
= 912 4373
imp 6710 89
all 6711
imp 6712 89
+ 4378 435
= 17 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 6721 89
imp 4370 6722
imp 6723 89
imp 6724 89
imp 247 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 1745
imp 6734 89
imp 6735 89
imp 6709 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6708 6750
imp 6751 89
imp 6704 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
spec 2051 2920 3680
spec 6757 3024 6758
* 2442 112
= 127 6760
= 435 1
* 634 17
* 6763 1
* 844 112
* 6765 5
= 6766 1
* 1 634
* 17 6768
* 5 844
* 112 6770
= 6771 1
* 5 2442
* 17 6773
* 2886 127
= 1 6775
* 2886 1
* 17 2886
* 112 6778
= 6777 6779
= 1 127
imp 1111 1471
imp 1157 2783
imp 6783 89
imp 6784 89
imp 1120 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 1118 6799
imp 6800 89
imp 6782 6801
imp 6802 89
imp 6407 5031
imp 6804 89
imp 6805 89
imp 1548 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
= 6424 794
imp 6815 89
all 6816
imp 6817 89
imp 6818 191
= 4034 904
imp 6820 89
all 6821
imp 6822 89
= 4039 1129
imp 4074 1628
imp 6825 89
imp 6826 89
imp 6469 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6823 6844
imp 6845 89
imp 6819 6846
imp 6847 89
= 583 59
imp 6849 89
imp 6848 6850
imp 6851 89
imp 6852 89
imp 2178 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
= 3254 1055
imp 6862 89
all 6863
imp 6864 89
+ 1060 583
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 1052 6874
imp 6875 89
imp 6876 89
imp 247 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
= 127 324
imp 6337 6886
imp 6885 6887
imp 6861 6888
+ 1486 1
= 6890 904
imp 6891 89
all 6892
imp 6893 89
imp 6894 191
+ 904 1
= 6896 1045
imp 6897 89
all 6898
imp 6899 89
+ 1129 112
= 6901 1158
v n19
= 169 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 286
all 6908
all 6909
* 3937 5
s 6911
= 912 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 435
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
imp 6925 89
imp 6910 6926
imp 6927 89
imp 6928 89
imp 247 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
= 633 6444
imp 6938 89
all 6939
imp 6940 89
+ 6449 127
= 17 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6941 6947
imp 6948 89
imp 6949 89
imp 6442 6950
imp 6951 89
imp 6952 89
imp 247 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 1628
imp 6962 89
imp 6963 89
imp 6937 6964
imp 6965 89
imp 6966 89
imp 6902 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6900 6981
imp 6982 89
imp 6895 6983
imp 6984 89
= 590 59
imp 6986 89
imp 6985 6987
imp 6988 89
imp 6989 89
imp 1194 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6407 5030
imp 1548 6999
imp 6998 7000
all 7001
+ 1167 1
= 7003 1045
imp 7004 89
all 7005
imp 7006 89
imp 7007 191
+ 1045 1
= 7009 1166
imp 7010 89
all 7011
imp 7012 89
+ 1158 112
= 7014 1121
v n20
= 169 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 286
all 7021
all 7022
s 6435
* 7024 5
s 7025
= 912 7026
imp 7027 89
all 7028
imp 7029 89
* 1 7026
+ 7031 435
= 17 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
imp 7039 89
imp 7023 7040
imp 7041 89
imp 7042 89
imp 247 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
= 633 6912
imp 7052 89
all 7053
imp 7054 89
+ 6917 127
= 17 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
imp 7063 89
imp 6910 7064
imp 7065 89
imp 7066 89
imp 247 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 1628
imp 7076 89
imp 7077 89
imp 7051 7078
imp 7079 89
imp 7080 89
imp 7015 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7013 7095
imp 7096 89
imp 7008 7097
imp 7098 89
imp 7099 2253
imp 7100 89
imp 7101 89
imp 2708 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 6848 2209
imp 2178 7111
imp 7110 7112
all 7113
all 7114
+ 1130 1
= 7116 583
imp 7117 89
all 7118
imp 7119 89
imp 7120 191
= 1114 1129
imp 7122 89
all 7123
imp 7124 89
= 1119 3725
v n21
= 169 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 286
all 7132
all 7133
s 6903
* 7135 5
s 7136
= 912 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 435
= 17 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
imp 7150 89
imp 7134 7151
imp 7152 89
imp 7153 89
imp 247 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 2230
imp 7163 89
imp 7164 89
imp 7126 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7125 7179
imp 7180 89
imp 7121 7181
imp 7182 89
imp 7183 2253
imp 7184 89
imp 7185 89
imp 1104 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
= 6890 127
imp 7195 89
all 7196
imp 7197 89
imp 7198 191
= 128 1045
imp 7200 89
all 7201
imp 7202 89
= 1477 1158
imp 6937 2268
imp 7205 89
imp 7206 89
imp 7204 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7203 7221
imp 7222 89
imp 7199 7223
imp 7224 89
imp 7225 2209
imp 2126 7226
imp 7194 7227
all 7228
all 7229
all 7230
spec 2296 583 3680
spec 7231 435 7232
spec 7115 112 7233
spec 7002 17 7234
spec 6889 5 7235
mp 6814 7236 3680
mp 940 7237 3680
mp 6803 7238 3680
refl 112
law 7240
subst 6781 112 69 7239 7241
* 2886 419
= 7243 1
* 17 583
* 5 7245
+ 4830 7246
= 1 6779
= 6779 1
* 5 583
+ 5 7250
* 17 7251
* 17 590
+ 17 7253
* 112 7254
= 7255 1
* 17 7250
+ 69 7257
* 112 7253
+ 419 7259
= 7260 1
+ 4830 7257
* 17 112
+ 7263 7259
+ 7263 1
= 7264 7265
= 7259 1
* 4830 583
* 7263 1
* 17 324
= 7269 7270
* 148 1
* 112 59
= 7272 7273
all 7274
spec 86 5 3680
spec 7275 17 7276
spec 7271 583 7277
* 69 583
* 419 590
* 1 590
= 7280 7281
* 1 112
= 324 7283
spec 66 17 3680
spec 7284 5 7285
refl 7279
law 7287
subst 7282 69 4830 7286 7288
= 1 7280
* 419 1
* 112 70
= 7291 7292
* 127 5
* 7294 1
* 127 59
= 7295 7296
all 7297
spec 86 17 3680
spec 7298 5 7299
spec 7293 583 7300
subst 7290 7279 7257 7301 7288
subst 7267 7279 7268 7289 7302
subst 7267 7268 7246 7278 7303
refl 7262
law 7305
subst 7266 7257 7246 7304 7306
+ 1 7259
= 7260 7308
refl 7258
law 7310
subst 7309 69 4830 7286 7311
subst 7261 7262 7247 7307 7312
* 112 25
+ 419 324
= 7314 7315
* 127 8
* 127 1
+ 7294 7318
= 7317 7319
all 7320
spec 74 17 3680
spec 7321 5 7322
spec 7316 7250 7323
subst 7256 7258 7247 7313 7324
= 6779 324
= 6778 1
+ 51 583
* 5 7328
+ 51 590
* 17 7330
= 7331 1
* 5 51
+ 7333 7250
* 17 51
+ 7335 7253
+ 1 7253
= 7336 7337
spec 53 5 3680
refl 7334
law 7340
subst 7338 7333 5 7339 7341
* 17 302
+ 7335 70
= 7343 7344
* 112 8
+ 148 324
= 7346 7347
all 7348
spec 74 5 3680
spec 7349 51 7350
spec 7345 583 7351
subst 7332 7334 7251 7342 7352
= 6778 70
+ 1 590
= 2678 7355
spec 15 583 3680
spec 7356 51 7357
refl 6773
law 7359
subst 7354 2442 7328 7358 7360
subst 7327 7329 7251 7353 7361
refl 6774
law 7363
subst 7326 6773 7251 7362 7364
subst 7249 7252 7247 7325 7365
subst 7248 6774 7247 7366 7364
* 7328 4830
* 7330 7263
= 7369 1
* 51 4830
* 583 4830
+ 7371 7372
* 51 7263
* 590 7263
+ 7374 7375
= 7376 1
+ 4830 7372
+ 7263 7375
= 7379 7265
= 7375 1
* 583 17
* 5 7382
* 590 112
* 17 7384
= 7385 70
= 4705 7281
spec 66 583 3680
spec 7387 17 7388
refl 7383
law 7390
subst 7386 7382 7245 7389 7391
* 7250 17
* 7253 1
* 17 4705
= 7394 7395
spec 7275 583 7276
spec 7396 17 7397
* 583 5
* 7399 17
* 590 17
* 7401 112
= 7402 7283
spec 7387 5 7388
refl 7400
law 7405
subst 7403 7399 7250 7404 7406
= 1 7402
* 7401 1
* 590 70
= 7409 7410
* 761 5
* 7412 1
* 761 59
= 7413 7414
all 7415
spec 86 583 3680
spec 7416 5 7417
spec 7411 17 7418
subst 7408 7400 7372 7419 7406
subst 7381 7400 7393 7407 7420
subst 7381 7393 7383 7398 7421
subst 7381 7383 7246 7392 7422
refl 7378
law 7424
subst 7380 7372 7246 7423 7425
+ 1 7375
= 7376 7427
spec 56 4830 3680
refl 7373
law 7430
subst 7428 7371 4830 7429 7431
subst 7377 7378 7247 7426 7432
* 7330 1
+ 55 4705
= 7434 7435
spec 4841 583 4842
spec 7436 4830 7437
subst 7370 7373 7247 7433 7438
* 7328 69
* 7330 419
= 7441 7434
refl 7440
law 7443
subst 7442 69 4830 7286 7444
* 1 419
= 7243 7446
* 2442 69
refl 7448
law 7449
subst 7447 2442 7328 7358 7450
subst 7244 7440 7368 7445 7451
subst 7244 7368 7247 7439 7452
subst 7244 7247 6774 7367 7453
subst 6780 69 112 7242 7454
refl 6760
law 7456
subst 6776 6760 6774 7455 7457
= 6771 324
= 6770 1
* 1 2920
= 6773 1
* 2442 5
* 2886 17
= 7464 1
= 1 6778
subst 7466 6773 7251 7362 7360
* 7328 5
* 7330 17
= 7469 1
+ 233 7399
+ 4829 7401
= 7472 1
+ 5 7399
+ 17 7401
= 7475 25
refl 7474
law 7477
subst 7476 7399 7250 7404 7478
+ 1 7401
= 7472 7480
refl 7471
law 7482
subst 7481 233 5 4834 7483
subst 7473 7474 7251 7479 7484
spec 7436 5 7437
subst 7470 7471 7251 7485 7486
= 7464 4807
refl 7463
law 7489
subst 7488 2442 7328 7358 7490
subst 7465 7468 7251 7487 7491
subst 7465 7251 6773 7467 7492
= 1 7464
imp 6286 2329
imp 2708 2336
imp 7496 89
imp 7497 89
imp 6316 7498
imp 7499 89
imp 7500 89
imp 6292 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 6291 7515
imp 7516 89
imp 7495 7517
imp 7518 89
= 6699 2886
imp 7520 89
all 7521
imp 7522 89
imp 7523 191
= 4252 2413
imp 7525 89
all 7526
imp 7527 89
= 4257 3075
imp 6733 5008
imp 7530 89
imp 7531 89
imp 7529 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7528 7546
imp 7547 89
imp 7524 7548
imp 7549 89
* 1 2442
= 7464 7551
imp 7550 7552
imp 7519 7553
imp 6356 1471
imp 6386 3866
imp 7556 89
imp 7557 89
imp 6362 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 6361 7572
imp 7573 89
imp 7555 7574
imp 7575 89
+ 3083 1
= 7577 2413
imp 7578 89
all 7579
imp 7580 89
imp 7581 191
= 4356 2453
imp 7583 89
all 7584
imp 7585 89
= 4361 2464
= 912 4536
imp 7588 89
all 7589
imp 7590 89
+ 4541 435
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 7599 89
imp 4533 7600
imp 7601 89
imp 7602 89
imp 247 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 5130
imp 7612 89
imp 7613 89
imp 7587 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7586 7628
imp 7629 89
imp 7582 7630
imp 7631 89
* 2413 5
* 1 2886
= 7633 7634
imp 7632 7635
imp 7576 7636
all 7637
= 6424 112
imp 7639 89
all 7640
imp 7641 89
imp 7642 1471
= 113 904
imp 7644 89
all 7645
imp 7646 89
= 1781 1129
imp 6469 1833
imp 7649 89
imp 7650 89
imp 7648 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7647 7665
imp 7666 89
imp 7643 7667
imp 7668 89
+ 3047 1
= 7670 3027
imp 7671 89
all 7672
imp 7673 89
imp 7674 191
= 3033 2405
imp 7676 89
all 7677
imp 7678 89
= 3038 3183
+ 6435 51
= 169 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 286
all 7686
all 7687
s 4363
* 7689 5
s 7690
= 912 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 435
= 17 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
imp 7704 89
imp 7688 7705
imp 7706 89
imp 7707 89
imp 247 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 3113
imp 7717 89
imp 7718 89
imp 7680 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7679 7733
imp 7734 89
imp 7675 7735
imp 7736 89
* 2453 5
= 7738 3137
imp 7737 7739
imp 7669 7740
all 7741
all 7742
spec 3143 583 3680
spec 7743 435 7744
spec 7638 5 7745
spec 7554 1 7746
mp 6803 7747 3680
mp 6696 7748 3680
subst 7494 7463 7461 7749 7490
subst 7462 7463 6773 7493 7750
* 1 435
+ 1 7752
= 1 6773
+ 51 435
* 1 7755
= 7329 1
+ 52 7752
+ 1 7250
= 7334 7759
spec 53 1 3680
refl 7758
law 7762
subst 7760 52 1 7761 7763
* 5 302
+ 7333 59
= 7765 7766
spec 74 1 3680
spec 73 51 7768
spec 7767 435 7769
subst 7757 7758 7753 7764 7770
= 6773 59
+ 1 583
= 1114 7773
spec 15 435 3680
spec 7774 51 7775
refl 7461
law 7777
subst 7772 2920 7755 7776 7778
subst 7462 7756 7753 7771 7779
subst 7754 7461 7753 7780 7778
= 6770 59
= 844 1
= 1 2442
= 2442 1
+ 435 0
s 7786
+ 583 0
s 7788
= 7789 193
add0 435
law 7791
refl 7787
law 7793
subst 7790 7786 435 7792 7794
addS 435 0
law 7796
subst 7785 7787 634 7795 7797
refl 2920
law 7799
subst 7784 2920 634 7798 7800
subst 7783 2920 7755 7776 7801
refl 6768
law 7803
subst 7782 634 7755 7802 7804
subst 7460 7756 7753 7771 7805
subst 7460 7753 7461 7781 7806
subst 7460 7461 6773 7751 7807
refl 6769
law 7809
subst 7459 6768 6773 7808 7810
subst 6772 6774 6760 7458 7811
* 17 435
* 1 7813
+ 4807 7814
= 1 6771
* 17 7753
* 112 7251
= 7818 1
* 17 7752
+ 70 7820
* 112 7250
+ 148 7822
= 7823 1
+ 4807 7820
* 5 112
+ 7826 7822
+ 7826 1
= 7827 7828
= 7822 1
* 4807 435
* 7826 1
* 5 324
= 7832 7833
spec 86 1 3680
spec 85 17 7835
spec 7834 435 7836
* 70 435
* 148 583
* 1 583
= 7839 7840
spec 7284 1 7285
refl 7838
law 7843
subst 7841 70 4807 7842 7844
= 1 7839
spec 7298 1 7299
spec 7274 435 7847
subst 7846 7838 7820 7848 7844
subst 7830 7838 7831 7845 7849
subst 7830 7831 7814 7837 7850
refl 7825
law 7852
subst 7829 7820 7814 7851 7853
+ 1 7822
= 7823 7855
refl 7821
law 7857
subst 7856 70 4807 7842 7858
subst 7824 7825 7815 7854 7859
spec 7321 1 7322
spec 7348 7752 7861
subst 7819 7821 7815 7860 7862
subst 7459 6768 7753 7806 7810
subst 6772 7817 7815 7863 7864
subst 7816 6769 7815 7865 7810
+ 17 7813
* 7867 1
* 112 583
+ 112 7869
* 7870 5
= 7871 1
* 7813 1
+ 70 7873
* 7869 5
+ 148 7875
= 7876 1
+ 4807 7873
+ 7826 7875
= 7879 7828
= 7875 1
* 17 4471
* 112 7399
= 7883 324
= 4634 7840
spec 66 435 3680
spec 7885 1 7886
refl 7882
law 7888
subst 7884 4471 7752 7887 7889
* 7869 1
* 112 4634
= 7891 7892
spec 7298 435 7299
spec 7893 1 7894
subst 7881 7882 7820 7890 7895
subst 7881 7820 7814 7851 7896
refl 7878
law 7898
subst 7880 7873 7814 7897 7899
+ 1 7875
= 7876 7901
refl 7874
law 7903
subst 7902 70 4807 7842 7904
subst 7877 7878 7815 7900 7905
* 7870 1
+ 324 7891
= 7907 7908
+ 127 5
* 7910 1
+ 7318 59
= 7911 7912
all 7913
spec 80 17 3680
spec 7914 7813 7915
spec 7909 1 7916
subst 7872 7874 7815 7906 7917
= 6766 64
= 6765 1
* 7755 17
* 7328 112
= 7922 1
* 435 17
+ 4829 7924
* 51 112
* 583 112
+ 7926 7927
= 7928 1
+ 17 7924
+ 112 7927
= 7931 113
spec 7885 17 7886
refl 7930
law 7934
subst 7932 7924 7813 7933 7935
+ 1 7927
= 7928 7937
spec 56 17 3680
refl 7925
law 7940
subst 7938 4829 17 7939 7941
subst 7929 7930 7867 7936 7942
* 7328 1
+ 55 4634
= 7944 7945
spec 4841 435 4842
spec 7946 17 7947
subst 7923 7925 7867 7943 7948
= 6765 7283
refl 6763
law 7951
subst 7950 634 7755 7802 7952
subst 7920 7921 7867 7949 7953
refl 6764
law 7955
subst 7919 6763 7867 7954 7956
subst 6767 7868 7815 7918 7957
subst 6767 7815 6769 7866 7958
subst 6767 6769 6760 7812 7959
* 913 435
s 7961
+ 7962 1
= 7963 2416
imp 7964 89
all 7965
imp 7966 89
+ 2421 7961
= 17 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
imp 7975 89
imp 2412 7976
imp 7977 89
imp 7978 89
imp 247 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7632 6850
imp 7988 89
imp 7989 89
imp 4498 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
= 7670 2453
imp 7999 89
all 8000
imp 8001 89
imp 8002 191
= 4519 2405
imp 8004 89
all 8005
imp 8006 89
= 4524 3183
imp 4561 1628
imp 8009 89
imp 8010 89
imp 7716 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8007 8028
imp 8029 89
imp 8003 8030
imp 8031 89
imp 8032 6987
imp 8033 89
imp 8034 89
imp 3218 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
* 1053 583
s 8044
+ 8045 1
= 8046 3085
imp 8047 89
all 8048
imp 8049 89
+ 3090 8044
= 17 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8050 8056
imp 8057 89
imp 8058 89
imp 3082 8059
imp 8060 89
imp 8061 89
imp 247 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
* 6765 1
= 435 8071
imp 7550 8072
imp 8070 8073
imp 8043 8074
+ 3191 1
= 8076 2405
imp 8077 89
all 8078
imp 8079 89
imp 8080 191
+ 2405 1
= 8082 3075
imp 8083 89
all 8084
imp 8085 89
+ 3183 112
= 8087 2456
+ 6903 51
= 169 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 286
all 8094
all 8095
s 4526
* 8097 5
s 8098
= 912 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 435
= 17 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
imp 8112 89
imp 8096 8113
imp 8114 89
imp 8115 89
imp 247 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
= 633 7691
imp 8125 89
all 8126
imp 8127 89
+ 7696 127
= 17 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8128 8134
imp 8135 89
imp 8136 89
imp 7688 8137
imp 8138 89
imp 8139 89
imp 247 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 1628
imp 8149 89
imp 8150 89
imp 8124 8151
imp 8152 89
imp 8153 89
imp 8088 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8086 8168
imp 8169 89
imp 8081 8170
imp 8171 89
= 761 59
imp 8173 89
imp 8172 8174
imp 8175 89
imp 8176 89
imp 2492 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 7632 6849
imp 4498 8186
imp 8185 8187
all 8188
+ 2465 1
= 8190 3075
imp 8191 89
all 8192
imp 8193 89
imp 8194 191
+ 3075 1
= 8196 2464
imp 8197 89
all 8198
imp 8199 89
+ 2456 112
= 8201 4259
+ 7016 51
= 169 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 286
all 8208
all 8209
s 7681
* 8211 5
s 8212
= 912 8213
imp 8214 89
all 8215
imp 8216 89
* 1 8213
+ 8218 435
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8217 8224
imp 8225 89
imp 8226 89
imp 8210 8227
imp 8228 89
imp 8229 89
imp 247 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
= 633 8099
imp 8239 89
all 8240
imp 8241 89
+ 8104 127
= 17 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
imp 8250 89
imp 8096 8251
imp 8252 89
imp 8253 89
imp 247 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 1628
imp 8263 89
imp 8264 89
imp 8238 8265
imp 8266 89
imp 8267 89
imp 8202 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8200 8282
imp 8283 89
imp 8195 8284
imp 8285 89
imp 8286 2253
imp 8287 89
imp 8288 89
imp 4294 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8032 2209
imp 3218 8298
imp 8297 8299
all 8300
all 8301
+ 4267 1
= 8303 583
imp 8304 89
all 8305
imp 8306 89
imp 8307 191
= 1114 3183
imp 8309 89
all 8310
imp 8311 89
= 1119 4363
+ 7127 51
= 169 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 286
all 8319
all 8320
s 8089
* 8322 5
s 8323
= 912 8324
imp 8325 89
all 8326
imp 8327 89
* 1 8324
+ 8329 435
= 17 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8328 8335
imp 8336 89
imp 8337 89
imp 8321 8338
imp 8339 89
imp 8340 89
imp 247 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 2230
imp 8350 89
imp 8351 89
imp 8313 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8312 8366
imp 8367 89
imp 8308 8368
imp 8369 89
imp 8370 2253
imp 8371 89
imp 8372 89
imp 1104 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
= 8076 127
imp 8382 89
all 8383
imp 8384 89
imp 8385 191
= 128 3075
imp 8387 89
all 8388
imp 8389 89
= 1477 2456
imp 8124 2268
imp 8392 89
imp 8393 89
imp 8391 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8390 8408
imp 8409 89
imp 8386 8410
imp 8411 89
imp 8412 2209
imp 2126 8413
imp 8381 8414
all 8415
all 8416
all 8417
spec 2296 2442 3680
spec 8418 2920 8419
spec 8302 127 8420
spec 8189 6763 8421
spec 8075 1 8422
mp 7998 8423 3680
imp 582 286
all 8425
all 8426
s 2320
= 8046 8428
imp 8429 89
all 8430
imp 8431 89
* 1 8428
+ 8433 8044
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8432 8439
imp 8440 89
imp 8441 89
imp 8427 8442
imp 8443 89
imp 8444 89
imp 247 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
subst 7784 2920 7755 7776 7800
subst 7783 7755 2920 8454 7802
= 736 1055
imp 8456 89
all 8457
imp 8458 89
+ 1060 112
= 17 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
imp 8467 89
imp 1052 8468
imp 8469 89
imp 8470 89
imp 247 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
* 1053 112
s 8480
+ 8481 1
= 8482 1933
imp 8483 89
all 8484
imp 8485 89
+ 1938 8480
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 1930 8495
imp 8496 89
imp 8497 89
imp 247 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8479 8506
spec 884 435 3680
spec 8507 17 8508
mp 940 8509 3680
subst 8453 634 2920 8455 8510
mp 7987 8424 8511
mp 6696 8512 3680
subst 6762 6764 6760 7960 8513
mp 6761 3680 8514
intro 8515
gen 8516
mp 6698 6759 8517
intro 8518
dne 8519
mp 6640 3680 8520
intro 8521
gen 8522
mp 6602 6638 8523
intro 8524
dne 8525
mp 6600 3680 8526
intro 8527
gen 8528
mp 6597 6598 8529
intro 8530
dne 8531
intro 8532
intro 8533
gen 8534
gen 8535
gen 8536
gen 8537
mp 3328 6595 8538
intro 8539
* 3024 17
= 8541 1
* 632 17
= 8543 1
= 2395 1
+ 1 4807
* 5 3027
= 1 8547
= 8547 1
* 1 6176
* 5 4748
= 8551 1
+ 52 4807
+ 7333 7826
+ 1 7826
= 8554 8555
refl 8553
law 8557
subst 8556 52 1 7761 8558
spec 7767 17 7769
subst 8552 8553 8546 8559 8560
= 8547 59
refl 3137
law 8563
subst 8562 3136 6176 6200 8564
subst 8549 8550 8546 8561 8565
subst 8548 3137 8546 8566 8564
= 2395 59
refl 2321
law 8569
subst 8568 168 6176 6217 8570
subst 8545 8550 8546 8561 8571
subst 8545 8546 3137 8567 8572
imp 1658 191
imp 1695 1631
imp 8575 89
imp 8576 89
imp 1660 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 638 8591
imp 8592 89
imp 8574 8593
imp 8594 89
* 1 369
= 8543 8596
imp 8595 8597
imp 2360 8598
imp 3258 1471
imp 3288 2181
imp 8601 89
imp 8602 89
imp 3264 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 3263 8617
imp 8618 89
imp 8600 8619
imp 8620 89
s 844
+ 8622 1
= 8623 634
imp 8624 89
all 8625
imp 8626 89
imp 8627 191
= 912 844
imp 8629 89
all 8630
imp 8631 89
= 5761 1053
= 912 3418
imp 8634 89
all 8635
imp 8636 89
+ 3423 435
= 17 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8637 8643
imp 8644 89
imp 8645 89
imp 3415 8646
imp 8647 89
imp 8648 89
imp 247 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 5825
imp 8658 89
imp 8659 89
imp 8633 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8632 8674
imp 8675 89
imp 8628 8676
imp 8677 89
* 1 632
= 1386 8679
imp 8678 8680
imp 8621 8681
all 8682
imp 5406 1471
= 113 590
imp 8685 89
all 8686
imp 8687 89
= 1781 904
imp 1157 1833
imp 8690 89
imp 8691 89
imp 8689 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8688 8706
imp 8707 89
imp 8684 8708
imp 8709 89
+ 3352 1
= 8711 369
imp 8712 89
all 8713
imp 8714 89
imp 8715 191
= 1922 1521
= 912 3575
imp 8718 89
all 8719
imp 8720 89
+ 3580 435
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 89
imp 3572 8730
imp 8731 89
imp 8732 89
imp 247 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 1961
imp 8742 89
imp 8743 89
imp 8717 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 5401 8758
imp 8759 89
imp 8716 8760
imp 8761 89
= 983 2321
imp 8762 8763
imp 8710 8764
all 8765
all 8766
spec 2327 112 3680
spec 8767 17 8768
spec 8683 5 8769
spec 8599 1 8770
mp 1854 8771 3680
= 1654 5
imp 8773 89
all 8774
imp 8775 89
imp 8776 1471
= 8 634
imp 8778 89
all 8779
imp 8780 89
= 902 913
imp 975 1554
imp 8783 89
imp 8784 89
imp 1695 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8781 8802
imp 8803 89
imp 8777 8804
imp 8805 89
= 1 369
refl 168
law 8808
subst 8807 168 6176 6217 8809
subst 6202 6176 168 8810 6200
= 7 3024
imp 8812 89
all 8813
imp 8814 89
imp 8815 1471
+ 3024 1
= 8817 5
imp 8818 89
all 8819
imp 8820 89
+ 2886 112
= 8822 127
imp 4498 1554
imp 8824 89
imp 8825 89
imp 1268 8826
imp 8827 89
imp 8828 89
imp 8823 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8821 8843
imp 8844 89
imp 8816 8845
imp 8846 89
= 1 632
refl 369
law 8849
subst 8848 369 4748 4772 8850
subst 4757 4748 369 8851 4753
subst 8847 3027 369 8852 3680
subst 8806 3136 168 8811 8853
mp 2319 8772 8854
subst 8544 2321 3137 8573 8855
+ 5 7826
= 1 8543
* 4748 5
* 5554 17
= 8860 1
+ 233 148
+ 4829 146
= 8863 1
+ 5 148
+ 17 146
= 8866 25
* 1 127
= 7318 8868
spec 66 112 3680
spec 8869 5 8870
refl 8865
law 8872
subst 8867 148 7826 8871 8873
+ 1 146
= 8863 8875
refl 8862
law 8877
subst 8876 233 5 4834 8878
subst 8864 8865 8857 8874 8879
* 5554 1
+ 55 7318
= 8881 8882
spec 4841 112 4842
spec 8883 5 8884
subst 8861 8862 8857 8880 8885
= 8543 4807
refl 2320
law 8888
subst 8887 369 4748 4772 8889
subst 8544 8859 8857 8886 8890
subst 8858 2320 8857 8891 8889
= 8541 4807
refl 3135
law 8894
subst 8893 3027 4748 4753 8895
subst 8542 8859 8857 8886 8896
subst 8542 8857 2320 8892 8897
subst 8542 2320 3137 8856 8898
intro 8899
intro 8900
gen 8901
gen 8902
gen 8903
gen 8904
mp 3144 8540 8905
intro 8906
= 5751 435
imp 8908 89
all 8909
imp 8910 89
imp 8911 191
= 2148 2127
imp 8913 89
all 8914
imp 8915 89
= 2153 3803
imp 5798 2836
imp 8918 89
imp 8919 89
imp 8917 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8916 8934
imp 8935 89
imp 8912 8936
imp 8937 89
imp 8938 2210
imp 8939 89
imp 8940 89
imp 975 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
= 113 902
imp 8950 89
all 8951
imp 8952 89
= 6172 2057
imp 8953 8954
= 2060 112
imp 8956 89
all 8957
imp 8958 89
= 112 0
imp 8959 8960
imp 8961 89
imp 8955 8962
imp 8963 89
= 5751 2920
imp 8965 89
all 8966
imp 8967 89
imp 8968 191
= 3152 2127
imp 8970 89
all 8971
imp 8972 89
= 3157 3803
imp 5798 3221
imp 8975 89
imp 8976 89
imp 8974 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8973 8991
imp 8992 89
imp 8969 8993
imp 8994 89
imp 8995 2812
imp 8996 89
imp 8997 89
imp 2914 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
= 5871 2442
imp 9007 89
all 9008
imp 9009 89
imp 9010 191
= 2448 2661
imp 9012 89
all 9013
imp 9014 89
= 2454 4014
imp 5918 2495
imp 9017 89
imp 9018 89
imp 9016 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9015 9033
imp 9034 89
imp 9011 9035
imp 9036 89
imp 9037 2253
imp 9038 89
imp 9039 89
imp 2441 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
= 128 1696
imp 9049 89
all 9050
imp 9051 89
= 5549 902
imp 9052 9053
= 2574 127
imp 9055 89
all 9056
imp 9057 89
imp 9058 1112
imp 9059 89
imp 9054 9060
imp 9061 89
= 5871 583
imp 9063 89
all 9064
imp 9065 89
imp 9066 191
= 1114 2661
imp 9068 89
all 9069
imp 9070 89
= 1119 4014
imp 5918 2230
imp 9073 89
imp 9074 89
imp 9072 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9071 9089
imp 9090 89
imp 9067 9091
imp 9092 89
imp 9093 2210
imp 9094 89
imp 9095 89
imp 1104 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
= 17 7318
imp 9104 9105
imp 9062 9106
imp 9048 9107
= 5263 2886
imp 9109 89
all 9110
imp 9111 89
imp 9112 191
= 4252 2656
imp 9114 89
all 9115
imp 9116 89
= 4257 5273
imp 5311 5008
imp 9119 89
imp 9120 89
imp 9118 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9117 9135
imp 9136 89
imp 9113 9137
imp 9138 89
imp 9139 5031
imp 9140 89
imp 9141 89
imp 3110 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
= 7910 1696
imp 8916 9151
= 2134 435
imp 9153 89
all 9154
imp 9155 89
imp 9156 1471
imp 9157 89
imp 9152 9158
imp 9159 89
= 5263 590
imp 9161 89
all 9162
imp 9163 89
imp 9164 191
= 2678 2656
imp 9166 89
all 9167
imp 9168 89
= 2683 5273
imp 5311 5055
imp 9171 89
imp 9172 89
imp 9170 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9169 9187
imp 9188 89
imp 9165 9189
imp 9190 89
imp 9191 2210
imp 9192 89
imp 9193 89
imp 1830 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 2811
imp 9160 9203
imp 9150 9204
all 9205
s 3803
+ 9207 1
= 9208 2413
imp 9209 89
all 9210
imp 9211 89
imp 9212 191
= 4356 3803
imp 9214 89
all 9215
imp 9216 89
= 4361 5770
+ 3936 3725
= 169 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 286
all 9224
all 9225
s 5882
* 9227 5
s 9228
= 912 9229
imp 9230 89
all 9231
imp 9232 89
* 1 9229
+ 9234 435
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9233 9240
imp 9241 89
imp 9242 89
imp 9226 9243
imp 9244 89
imp 9245 89
imp 247 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 5130
imp 9255 89
imp 9256 89
imp 9218 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9217 9271
imp 9272 89
imp 9213 9273
imp 9274 89
imp 9275 2253
imp 9276 89
imp 9277 89
imp 4498 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
= 546 2127
imp 9071 9287
= 2762 583
imp 9289 89
all 9290
imp 9291 89
imp 9292 1471
imp 9293 89
imp 9288 9294
imp 9295 89
= 9208 761
imp 9297 89
all 9298
imp 9299 89
imp 9300 191
= 3823 3803
imp 9302 89
all 9303
imp 9304 89
= 3828 5770
imp 9254 5175
imp 9307 89
imp 9308 89
imp 9306 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9305 9323
imp 9324 89
imp 9301 9325
imp 9326 89
imp 9327 2210
imp 9328 89
imp 9329 89
imp 1548 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 2209
imp 9296 9339
imp 9286 9340
all 9341
all 9342
s 4014
+ 9344 1
= 9345 2442
imp 9346 89
all 9347
imp 9348 89
imp 9349 191
= 2448 4014
imp 9351 89
all 9352
imp 9353 89
= 2454 5890
+ 6435 3936
= 169 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 286
all 9361
all 9362
s 5275
* 9364 5
s 9365
= 912 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 435
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
imp 9379 89
imp 9363 9380
imp 9381 89
imp 9382 89
imp 247 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 2495
imp 9392 89
imp 9393 89
imp 9355 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9354 9408
imp 9409 89
imp 9350 9410
imp 9411 89
imp 9412 2253
imp 9413 89
imp 9414 89
imp 2441 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
= 135 2661
imp 5968 9424
= 2664 127
imp 9426 89
all 9427
imp 9428 89
imp 9429 1471
imp 9430 89
imp 9425 9431
imp 9432 89
= 9345 583
imp 9434 89
all 9435
imp 9436 89
imp 9437 191
= 1114 4014
imp 9439 89
all 9440
imp 9441 89
= 1119 5890
imp 9391 2230
imp 9444 89
imp 9445 89
imp 9443 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9442 9460
imp 9461 89
imp 9438 9462
imp 9463 89
imp 9464 2210
imp 9465 89
imp 9466 89
imp 1104 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 2209
imp 9433 9476
imp 9423 9477
all 9478
all 9479
all 9480
spec 2551 2057 3680
spec 9481 17 9482
spec 9343 5 9483
spec 9206 112 9484
spec 9108 1 9485
+ 127 3027
= 302 9487
imp 9488 89
all 9489
imp 9490 89
+ 112 3136
= 6019 9492
imp 9491 9493
+ 9487 1
= 9495 51
imp 9496 89
all 9497
imp 9498 89
imp 9499 4794
imp 9500 89
imp 9494 9501
imp 9502 89
imp 4324 2253
imp 9504 89
imp 9505 89
imp 2441 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
+ 435 3024
= 302 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 9488
+ 9515 1
= 9521 51
imp 9522 89
all 9523
imp 9524 89
imp 9525 191
imp 9526 89
imp 9520 9527
imp 9528 89
= 736 2442
imp 9530 89
all 9531
imp 9532 89
imp 9533 191
= 2448 112
imp 9535 89
all 9536
imp 9537 89
= 2454 583
imp 1080 2495
imp 9540 89
imp 9541 89
imp 9539 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9538 9556
imp 9557 89
imp 9534 9558
imp 9559 89
imp 9560 2253
imp 9561 89
imp 9562 89
imp 2441 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9529 9571
imp 9514 9572
imp 2922 89
all 9574
imp 9575 89
imp 9576 9516
+ 2921 1
= 9578 51
imp 9579 89
all 9580
imp 9581 89
imp 9582 191
imp 9583 89
imp 9577 9584
imp 9585 89
imp 5247 2812
imp 9587 89
imp 9588 89
imp 3110 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9586 9597
imp 4439 9598
all 9599
spec 6145 3136 6146
spec 9600 5 9601
spec 9573 2057 9602
mp 2983 9603 3680
imp 9488 9529
= 8 9515
= 25 2921
imp 9607 89
all 9608
imp 9609 89
imp 9610 9606
= 9578 17
imp 9612 89
all 9613
imp 9614 89
imp 9615 191
imp 9616 89
imp 9611 9617
imp 9618 89
imp 9606 9619
all 9620
spec 2877 9492 3680
spec 9621 51 9622
spec 9605 2057 9623
= 1 9487
= 9487 1
= 9487 128
refl 9492
law 9628
subst 9627 3136 6176 6200 9629
subst 9626 6177 6173 6194 9630
subst 9625 9492 6173 9631 9629
subst 6171 6173 9492 9632 6183
mp 9493 9624 9633
mp 9503 9604 9634
mp 9006 9486 9635
imp 9052 8950
imp 9058 191
imp 9638 89
imp 9637 9639
imp 9640 89
imp 8950 9641
= 8 1696
= 25 2127
imp 9644 89
all 9645
imp 9646 89
imp 9647 9643
= 2134 17
imp 9649 89
all 9650
imp 9651 89
imp 9652 191
imp 9653 89
imp 9648 9654
imp 9655 89
imp 9643 9656
all 9657
spec 2877 2057 3680
spec 9658 17 9659
spec 9642 112 9660
subst 5741 2057 6172 6180 5743
mp 8954 9661 9662
mp 8964 9636 9663
+ 632 112
= 302 9665
imp 9666 89
all 9667
imp 9668 89
= 6019 1465
imp 9669 9670
+ 9665 1
= 9672 51
imp 9673 89
all 9674
imp 9675 89
imp 9676 4794
imp 9677 89
imp 9671 9678
imp 9679 89
imp 4220 2812
imp 9681 89
imp 9682 89
imp 1104 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
+ 634 127
= 302 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 9666
+ 9692 1
= 9698 51
imp 9699 89
all 9700
imp 9701 89
imp 9702 191
imp 9703 89
imp 9697 9704
imp 9705 89
imp 9706 4927
imp 9691 9707
imp 4459 2812
imp 9709 89
imp 9710 89
imp 1830 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 2990 89
all 9720
imp 9721 89
imp 9722 9693
+ 2989 1
= 9724 51
imp 9725 89
all 9726
imp 9727 89
imp 9728 191
imp 9729 89
imp 9723 9730
imp 9731 89
imp 5629 2812
imp 9733 89
imp 9734 89
imp 1830 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9732 9743
imp 9719 9744
all 9745
+ 1521 583
= 302 9747
imp 9748 89
all 9749
imp 9750 89
+ 1053 435
= 302 9752
imp 9751 9753
+ 9747 1
= 9755 51
imp 9756 89
all 9757
imp 9758 89
imp 9759 191
imp 9760 89
imp 9754 9761
imp 9762 89
imp 9763 2805
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 2812
imp 9769 89
imp 9770 89
imp 975 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
= 302 1588
imp 9780 89
all 9781
imp 9782 89
+ 844 17
= 302 9784
imp 9783 9785
+ 1588 1
= 9787 51
imp 9788 89
all 9789
imp 9790 89
imp 9791 191
imp 9792 89
imp 9786 9793
imp 9794 89
imp 9795 2868
imp 9779 9796
all 9797
all 9798
spec 2873 369 3680
spec 9799 17 9800
spec 9746 1 9801
spec 9708 2057 9802
mp 3016 9803 3680
imp 9666 9706
= 8 9692
= 25 2989
imp 9807 89
all 9808
imp 9809 89
imp 9810 9806
= 9724 17
imp 9812 89
all 9813
imp 9814 89
imp 9815 191
imp 9816 89
imp 9811 9817
imp 9818 89
imp 9806 9819
all 9820
spec 2877 1465 3680
spec 9821 51 9822
spec 9805 2057 9823
= 1 9665
= 9665 1
+ 4748 17
+ 5554 112
= 9828 1
+ 5554 1
= 9830 6185
+ 4821 1
+ 51 8
= 9832 9833
all 9834
spec 23 51 3680
spec 9835 112 9836
spec 9831 17 9837
subst 9829 6019 6173 6183 9838
= 9665 6197
refl 1465
law 9841
subst 9840 369 4748 4772 9842
subst 9826 9827 6173 9839 9843
subst 9825 1465 6173 9844 9842
subst 6171 6173 1465 9845 6183
mp 9670 9824 9846
mp 9680 9804 9847
mp 8949 9664 9848
intro 9849
intro 9850
gen 9851
gen 9852
gen 9853
gen 9854
mp 3023 8907 9855
intro 9856
imp 2563 89
all 9858
= 25 435
imp 9860 89
all 9861
imp 9862 89
imp 9863 431
= 2148 17
imp 9865 89
all 9866
imp 9867 89
imp 9868 191
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
spec 898 17 3680
spec 9875 5 9876
= 25 18
= 13 42
= 5 17
imp 9879 9880
spec 46 1 3680
spec 45 5 9882
spec 9881 17 9883
= 135 1
= 1 2057
refl 18
law 9887
subst 9886 18 112 3680 9888
mp 2559 3680 3680
intro 9890
intro 9891
mp 2562 3680 9892
intro 9893
dne 9894
spec 1778 5 3680
mp 2553 9896 3680
intro 9897
mp 1780 9895 9898
subst 9885 112 18 9889 9899
mp 9878 9884 9900
subst 2394 1 5 9901 3680
mp 2558 3680 9902
intro 9903
gen 9904
mp 9859 9877 9905
intro 9906
dne 9907
intro 9908
gen 9909
gen 9910
gen 9911
mp 2878 9857 9912
intro 9913
= 633 583
imp 9915 89
all 9916
imp 9917 89
imp 9918 191
= 1114 127
imp 9920 89
all 9921
imp 9922 89
= 1119 590
imp 1806 2230
imp 9925 89
imp 9926 89
imp 9924 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9923 9941
imp 9942 89
imp 9919 9943
imp 9944 89
imp 9945 2253
imp 9946 89
imp 9947 89
imp 1104 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 2810 89
all 9957
imp 5517 2092
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
spec 2101 127 3680
spec 9966 112 9967
= 912 590
imp 9969 89
all 9970
imp 9971 89
imp 9972 191
= 2678 435
imp 9974 89
all 9975
imp 9976 89
= 2683 761
imp 1513 5055
imp 9979 89
imp 9980 89
imp 9978 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9977 9995
imp 9996 89
imp 9973 9997
imp 9998 89
imp 9999 5031
imp 10000 89
imp 10001 89
imp 1830 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
= 127 70
imp 10011 89
imp 9945 10012
imp 10013 89
imp 10014 89
imp 940 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
spec 10008 5 3680
spec 10018 1 3680
mp 975 3680 3680
= 6176 1696
imp 2131 10024
imp 2138 2329
imp 10026 89
imp 10025 10027
imp 10028 89
imp 2676 2329
imp 1268 7498
imp 10031 89
imp 10032 89
imp 2684 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 2682 10047
imp 10048 89
imp 10030 10049
imp 10050 89
imp 10051 89
imp 2672 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 2770 2804
imp 10057 10058
imp 3821 2329
imp 3863 2336
imp 10061 89
imp 10062 89
imp 1268 10063
imp 10064 89
imp 10065 89
imp 3829 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 3827 10080
imp 10081 89
imp 10060 10082
imp 10083 89
imp 10084 89
imp 3817 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 2672 2732
imp 10090 10091
all 10092
+ 904 127
= 302 10094
imp 10095 89
all 10096
imp 10097 89
= 302 1119
imp 10098 10099
+ 10094 1
= 10101 51
imp 10102 89
all 10103
imp 10104 89
imp 10105 191
imp 10106 89
imp 10100 10107
imp 10108 89
imp 10109 2610
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10099 89
all 10115
imp 10116 89
+ 761 17
= 302 10118
imp 10117 10119
+ 1119 1
= 10121 51
imp 10122 89
all 10123
imp 10124 89
imp 10125 191
imp 10126 89
imp 10120 10127
imp 10128 89
imp 10129 2091
imp 10114 10130
all 10131
all 10132
spec 2620 435 3680
spec 10133 127 10134
spec 10093 1 10135
spec 10059 17 10136
mp 2810 10137 3680
mp 10029 10138 3680
mp 2857 3680 10139
imp 3893 5031
imp 10141 89
imp 10142 89
imp 1830 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 4104 6850
imp 10152 89
imp 10153 89
imp 1548 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 2738 10011
imp 940 10163
imp 10162 10164
= 302 5273
imp 10166 89
all 10167
imp 10168 89
imp 10169 4015
+ 5273 1
= 10171 51
imp 10172 89
all 10173
imp 10174 89
imp 10175 191
imp 10176 89
imp 10170 10177
imp 10178 89
= 7 904
imp 10180 89
all 10181
imp 10182 89
imp 10183 1471
= 6896 5
imp 10185 89
all 10186
imp 10187 89
= 6901 127
imp 6961 1554
imp 10190 89
imp 10191 89
imp 1268 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10188 10209
imp 10210 89
imp 10184 10211
imp 10212 89
imp 10213 89
imp 10179 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 6987
imp 10220 89
imp 10221 89
imp 2178 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 3893 5030
imp 1830 10231
imp 10230 10232
all 10233
= 302 5770
imp 10235 89
all 10236
imp 10237 89
imp 10238 10166
+ 5770 1
= 10240 51
imp 10241 89
all 10242
imp 10243 89
imp 10244 191
imp 10245 89
imp 10239 10246
imp 10247 89
= 7 1045
imp 10249 89
all 10250
imp 10251 89
imp 10252 1471
= 7009 5
imp 10254 89
all 10255
imp 10256 89
= 7014 127
imp 7075 1554
imp 10259 89
imp 10260 89
imp 1268 10261
imp 10262 89
imp 10263 89
imp 10258 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10257 10278
imp 10279 89
imp 10253 10280
imp 10281 89
imp 10282 89
imp 10248 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 2253
imp 10289 89
imp 10290 89
imp 1194 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 4104 2209
imp 1548 10300
imp 10299 10301
all 10302
all 10303
+ 1129 590
= 302 10305
imp 10306 89
all 10307
imp 10308 89
+ 1166 583
= 302 10310
imp 10309 10311
+ 10305 1
= 10313 51
imp 10314 89
all 10315
imp 10316 89
imp 10317 191
imp 10318 89
imp 10312 10319
imp 10320 89
imp 10321 2733
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 2253
imp 10327 89
imp 10328 89
imp 1104 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
+ 1045 435
= 302 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 10095
+ 10338 1
= 10344 51
imp 10345 89
all 10346
imp 10347 89
imp 10348 191
imp 10349 89
imp 10343 10350
imp 10351 89
imp 10352 2203
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 2209
imp 2126 10358
imp 10337 10359
all 10360
all 10361
all 10362
spec 2756 435 3680
spec 10363 127 10364
spec 10304 112 10365
spec 10234 5 10366
spec 10165 1 10367
mp 10151 10368 3680
mp 975 10369 3680
mp 2810 10370 3680
mp 2811 10140 10371
intro 10372
mp 2859 10023 10373
intro 10374
mp 2862 10022 10375
intro 10376
mp 10020 10021 10377
intro 10378
mp 10010 3680 10379
intro 10380
gen 10381
mp 9958 9968 10382
intro 10383
dne 10384
mp 9956 3680 10385
intro 10386
gen 10387
mp 6597 6598 10388
intro 10389
dne 10390
intro 10391
intro 10392
gen 10393
gen 10394
gen 10395
gen 10396
mp 2874 9914 10397
intro 10398
= 112 69
= 127 419
* 127 112
= 64 10402
= 1 17
= 3254 915
imp 10405 89
all 10406
imp 10407 89
+ 920 583
= 17 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
imp 911 10417
imp 10418 89
imp 10419 89
imp 247 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 8479 5738
imp 1080 10429
= 736 1523
imp 10431 89
all 10432
imp 10433 89
+ 1528 112
= 17 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10434 10440
imp 10441 89
imp 10442 89
imp 1520 10443
imp 10444 89
imp 10445 89
imp 247 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 104
imp 1548 10455
all 10456
spec 1451 435 3680
spec 10457 5 10458
spec 10430 112 10459
mp 1104 10460 3680
mp 10428 10461 3680
refl 5
law 10463
subst 10404 5 112 10462 10464
= 7318 10402
imp 2676 8960
* 59 590
= 10468 17
imp 10469 89
imp 1009 10470
imp 10471 89
imp 10472 89
imp 2708 10473
imp 10474 89
imp 10475 89
imp 1268 10476
imp 10477 89
imp 10478 89
imp 2684 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 2682 10493
imp 10494 89
imp 10467 10495
imp 10496 89
imp 10497 89
imp 2672 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 3893 104
imp 10090 10504
imp 4032 2329
imp 4074 2336
imp 10507 89
imp 10508 89
imp 1268 10509
imp 10510 89
imp 10511 89
imp 4040 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 4038 10526
imp 10527 89
imp 10506 10528
imp 10529 89
imp 10530 89
imp 4028 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 4104 104
imp 10536 10537
all 10538
+ 1045 127
= 302 10540
imp 10541 89
all 10542
imp 10543 89
= 302 2683
imp 10544 10545
+ 10540 1
= 10547 51
imp 10548 89
all 10549
imp 10550 89
imp 10551 191
imp 10552 89
imp 10546 10553
imp 10554 89
imp 10555 2610
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10555 2644
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 104
imp 10560 10566
all 10567
all 10568
spec 2654 583 3680
spec 10569 435 10570
spec 10539 1 10571
spec 10505 17 10572
mp 2738 10573 3680
mp 10503 10574 3680
subst 4200 1 17 10575 4778
refl 419
law 10577
subst 10466 17 1 10576 10578
subst 10403 112 5 10465 10579
subst 6762 59 419 10580 3680
intro 10581
mp 2252 3680 3680
intro 10583
intro 10584
mp 2739 3680 10585
intro 10586
dne 10587
mp 2252 10582 10588
intro 10589
mp 2738 3680 3680
intro 10591
intro 10592
mp 2739 3680 10593
intro 10594
dne 10595
mp 2738 10590 10596
intro 10597
mp 2740 3680 3680
intro 10599
intro 10600
mp 2742 3680 10601
intro 10602
dne 10603
mp 2740 10598 10604
intro 10605
mp 1104 3680 3680
intro 10607
intro 10608
mp 2742 3680 10609
intro 10610
dne 10611
mp 1104 10606 10612
intro 10613
mp 2743 10614 3680
mp 10401 3680 10615
intro 10616
gen 10617
mp 2745 3680 10618
intro 10619
dne 10620
mp 10400 3680 10621
intro 10622
gen 10623
mp 2748 3680 10624
intro 10625
dne 10626
intro 10627
intro 10628
intro 10629
gen 10630
gen 10631
gen 10632
gen 10633
gen 10634
mp 2757 10399 10635
intro 10636
imp 582 8960
= 2153 435
imp 2178 10473
imp 10640 89
imp 10641 89
imp 940 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 9868 10659
imp 10660 89
imp 10638 10661
imp 10662 89
imp 582 191
imp 940 2836
imp 10665 89
imp 10666 89
imp 10639 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 9868 10681
imp 10682 89
imp 10664 10683
imp 10684 89
imp 10685 4802
imp 10663 10686
imp 4889 1471
imp 1080 2783
imp 10689 89
imp 10690 89
imp 4895 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 4894 10705
imp 10706 89
imp 10688 10707
imp 10708 89
imp 4916 104
imp 10709 10710
all 10711
spec 1884 1 3680
spec 1883 112 10713
spec 10712 17 10714
spec 10687 5 10715
mp 2609 10716 3680
imp 2146 2329
imp 2178 2336
imp 10719 89
imp 10720 89
imp 1268 10721
imp 10722 89
imp 10723 89
imp 2154 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 2152 10738
imp 10739 89
imp 10718 10740
imp 10741 89
imp 10742 89
imp 2142 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 2774 8960
imp 1194 10473
imp 10750 89
imp 10751 89
imp 1268 10752
imp 10753 89
imp 10754 89
imp 2780 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 2779 10769
imp 10770 89
imp 10749 10771
imp 10772 89
imp 10773 89
imp 2770 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 2142 10742
imp 10779 10780
all 10059
imp 4730 2610
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 5517 2091
imp 10787 10788
all 10789
all 10790
spec 2620 127 3680
spec 10791 112 10792
spec 10782 5 10793
spec 10781 1 10794
mp 10748 10795 3680
mp 2582 10796 3680
mp 2643 10717 10797
intro 10798
mp 2609 3680 3680
intro 10800
intro 10801
mp 2611 3680 10802
intro 10803
dne 10804
mp 2609 10799 10805
intro 10806
mp 2582 3680 3680
intro 10808
intro 10809
mp 2611 3680 10810
intro 10811
dne 10812
mp 2582 10807 10813
intro 10814
mp 2612 10815 3680
mp 37 3680 10816
intro 10817
gen 10818
mp 2614 3680 10819
intro 10820
dne 10821
intro 10822
intro 10823
gen 10824
gen 10825
gen 10826
gen 10827
mp 2655 10637 10828
intro 10829
= 169 127
imp 10831 89
all 10832
imp 10833 89
imp 10834 2329
= 128 17
imp 10836 89
all 10837
imp 10838 89
= 1477 435
imp 940 2339
imp 10841 89
imp 10842 89
imp 10840 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10839 10857
imp 10858 89
imp 10835 10859
imp 10860 89
imp 2146 8960
imp 1268 10642
imp 10863 89
imp 10864 89
imp 2154 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 2152 10879
imp 10880 89
imp 10862 10881
imp 10882 89
= 4821 902
imp 2572 10884
imp 2578 1471
imp 10886 89
imp 10885 10887
imp 10888 89
= 4821 1696
imp 2131 10890
imp 2138 1471
imp 10892 89
imp 10891 10893
imp 10894 89
imp 2142 104
imp 10895 10896
= 4821 2127
imp 2760 10898
imp 2766 1471
imp 10900 89
imp 10899 10901
imp 10902 89
imp 2770 104
imp 10903 10904
all 10905
= 18 2661
imp 5272 10907
= 2664 112
imp 10909 89
all 10910
imp 10911 89
imp 10912 1471
imp 10913 89
imp 10908 10914
imp 10915 89
imp 5272 5705
imp 10912 191
imp 10918 89
imp 10917 10919
imp 10920 89
imp 10921 104
imp 10916 10922
all 10923
all 10924
spec 2568 902 3680
spec 10925 51 10926
spec 10906 1 10927
spec 10897 5 10928
mp 2582 10929 3680
mp 10889 10930 3680
subst 10883 1 5 10931 3680
intro 10932
mp 2609 10933 10805
intro 10934
mp 2582 10935 10813
intro 10936
mp 2612 10937 3680
mp 10861 3680 10938
intro 10939
gen 10940
mp 2614 3680 10941
intro 10942
dne 10943
intro 10944
intro 10945
gen 10946
gen 10947
gen 10948
gen 10949
mp 2621 10830 10950
intro 10951
imp 132 89
= 18 25
= 6197 13
= 112 5
imp 10955 10956
all 10957
spec 46 5 3680
spec 10958 1 10959
spec 44 17 10960
= 2057 1
= 1 135
imp 2152 89
imp 10964 6554
spec 206 112 3680
spec 10965 17 10966
mp 10953 10967 3680
mp 1780 9895 10968
refl 25
law 10970
subst 10963 25 112 10969 10971
mp 2554 3680 3680
intro 10973
intro 10974
mp 2557 3680 10975
intro 10976
dne 10977
mp 1780 10978 10968
subst 10962 112 25 10972 10979
mp 10954 10961 10980
mp 104 3680 10981
intro 10982
mp 2560 3680 3680
intro 10984
intro 10985
mp 2562 3680 10986
intro 10987
dne 10988
mp 132 10989 3680
subst 4200 1 0 10990 4778
mp 2555 3680 3680
intro 10992
intro 10993
mp 2557 3680 10994
intro 10995
dne 10996
mp 132 10997 3680
subst 5738 0 1 10991 10998
mp 104 3680 10999
intro 11000
mp 10953 10983 11001
intro 11002
dne 11003
intro 11004
intro 11005
gen 11006
gen 11007
gen 11008
gen 11009
mp 2569 10952 11010
intro 11011
= 736 950
imp 11013 89
all 11014
imp 11015 89
+ 955 112
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 947 11025
imp 11026 89
imp 11027 89
imp 247 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
spec 888 112 3680
imp 2251 89
all 11040
= 3718 17
imp 11042 89
all 11043
imp 11044 89
imp 11045 191
= 25 761
imp 11047 89
all 11048
imp 11049 89
= 1043 1045
imp 6316 1745
imp 11052 89
imp 11053 89
imp 11051 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11050 11068
imp 11069 89
imp 11046 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
spec 2051 435 3680
spec 11075 127 11076
= 3718 2886
imp 11078 89
all 11079
imp 11080 89
imp 11081 191
= 4252 761
imp 11083 89
all 11084
imp 11085 89
= 4257 1045
imp 6316 5008
imp 11088 89
imp 11089 89
imp 11087 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11086 11104
imp 11105 89
imp 11082 11106
imp 11107 89
imp 11108 89
all 11109
= 3929 17
imp 11111 89
all 11112
imp 11113 89
imp 11114 191
= 25 794
imp 11116 89
all 11117
imp 11118 89
= 1043 1166
imp 6386 1745
imp 11121 89
imp 11122 89
imp 11120 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11119 11137
imp 11138 89
imp 11115 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
spec 2051 583 3680
spec 11144 2920 11145
= 435 10402
= 583 1
* 844 17
* 11149 1
* 948 112
* 11151 5
= 11152 1
* 1 844
* 17 11154
* 5 948
* 112 11156
= 11157 1
* 5 127
* 17 11159
* 435 127
= 1 11161
* 112 7813
= 4471 11163
imp 6286 1471
imp 6316 2711
imp 11166 89
imp 11167 89
imp 6292 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 6291 11182
imp 11183 89
imp 11165 11184
imp 11185 89
imp 6848 5031
imp 11187 89
imp 11188 89
imp 2178 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 6985 6850
imp 11198 89
imp 11199 89
imp 1194 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
= 3254 1523
imp 11209 89
all 11210
imp 11211 89
+ 1528 583
= 17 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
imp 11220 89
imp 1520 11221
imp 11222 89
imp 11223 89
imp 247 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 6407 6886
imp 11232 11233
imp 11208 11234
imp 7099 6987
imp 11236 89
imp 11237 89
imp 2708 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 6848 5030
imp 2178 11247
imp 11246 11248
all 11249
= 7116 1166
imp 11251 89
all 11252
imp 11253 89
imp 11254 191
+ 1166 1
= 11256 1129
imp 11257 89
all 11258
imp 11259 89
+ 1121 112
= 11261 3725
= 633 7026
imp 11263 89
all 11264
imp 11265 89
+ 7031 127
= 17 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 11274 89
imp 7023 11275
imp 11276 89
imp 11277 89
imp 247 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 1628
imp 11287 89
imp 11288 89
imp 7162 11289
imp 11290 89
imp 11291 89
imp 11262 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11260 11306
imp 11307 89
imp 11255 11308
imp 11309 89
imp 11310 2253
imp 11311 89
imp 11312 89
imp 3863 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 6985 2209
imp 1194 11322
imp 11321 11323
all 11324
all 11325
+ 3408 1
= 11327 583
imp 11328 89
all 11329
imp 11330 89
imp 11331 191
= 1114 1158
imp 11333 89
all 11334
imp 11335 89
= 1119 3936
v n22
= 169 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 286
all 11343
all 11344
s 7016
* 11346 5
s 11347
= 912 11348
imp 11349 89
all 11350
imp 11351 89
* 1 11348
+ 11353 435
= 17 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11352 11359
imp 11360 89
imp 11361 89
imp 11345 11362
imp 11363 89
imp 11364 89
imp 247 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 2230
imp 11374 89
imp 11375 89
imp 11337 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11336 11390
imp 11391 89
imp 11332 11392
imp 11393 89
imp 11394 2253
imp 11395 89
imp 11396 89
imp 1104 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
= 7003 127
imp 11406 89
all 11407
imp 11408 89
imp 11409 191
= 128 1166
imp 11411 89
all 11412
imp 11413 89
= 1477 1121
imp 7051 2268
imp 11416 89
imp 11417 89
imp 11415 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11414 11432
imp 11433 89
imp 11410 11434
imp 11435 89
imp 11436 2209
imp 2126 11437
imp 11405 11438
all 11439
all 11440
all 11441
spec 2296 590 3680
spec 11442 583 11443
spec 11326 112 11444
spec 11250 17 11445
spec 11235 5 11446
mp 11197 11447 3680
mp 1080 11448 3680
mp 11186 11449 3680
subst 6781 112 69 11450 7241
* 435 419
= 11452 1
* 17 127
* 5 11454
= 1 11163
= 11163 1
* 4830 127
spec 7271 127 7277
* 69 127
* 419 435
= 11461 7752
refl 11460
law 11463
subst 11462 69 4830 7286 11464
= 1 11461
spec 7293 127 7300
subst 11466 11460 11160 11467 11464
subst 11457 11460 11458 11465 11468
subst 11457 11458 11455 11459 11469
refl 11160
law 11471
subst 11456 11160 11455 11470 11472
* 127 4830
* 435 7263
= 11475 1
* 5 146
* 17 3685
= 11478 70
= 4471 7752
spec 66 127 3680
spec 11480 17 11481
refl 11477
law 11483
subst 11479 146 11454 11482 11484
* 11159 17
= 7873 7882
spec 7275 127 7276
spec 11487 17 11488
* 7294 17
* 7924 112
= 11491 7283
spec 11480 5 11481
refl 11490
law 11494
subst 11492 7294 11159 11493 11495
= 1 11491
* 7924 1
* 435 70
= 11498 11499
* 7399 1
* 583 59
= 11501 11502
all 11503
spec 86 127 3680
spec 11504 5 11505
spec 11500 17 11506
subst 11497 11490 11474 11507 11495
subst 11476 11490 11486 11496 11508
subst 11476 11486 11477 11489 11509
subst 11476 11477 11455 11485 11510
= 11452 4471
* 127 69
refl 11513
law 11514
subst 11512 69 4830 7286 11515
subst 11453 11474 11455 11511 11516
subst 11453 11455 11160 11473 11517
subst 11164 69 112 11451 11518
refl 10402
law 11520
subst 11162 10402 11160 11519 11521
= 11157 324
+ 583 127
= 11524 590
imp 6291 11525
= 3823 590
imp 11527 89
all 11528
imp 11529 89
imp 11530 1112
imp 11531 89
imp 11526 11532
imp 11533 89
= 3718 948
imp 11535 89
all 11536
imp 11537 89
imp 11538 191
= 1107 761
imp 11540 89
all 11541
imp 11542 89
= 3563 1045
imp 6316 5410
imp 11545 89
imp 11546 89
imp 11544 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11543 11561
imp 11562 89
imp 11539 11563
imp 11564 89
imp 6356 2329
imp 6386 10063
imp 11567 89
imp 11568 89
imp 6362 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 6361 11583
imp 11584 89
imp 11566 11585
imp 11586 89
= 3929 913
imp 11588 89
all 11589
imp 11590 89
imp 11591 1471
= 3718 794
imp 11593 89
all 11594
imp 11595 89
= 3723 1166
imp 6386 3764
imp 11598 89
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11596 11614
imp 11615 89
imp 11592 11616
imp 11617 89
imp 6361 6288
= 4034 761
imp 11620 89
all 11621
imp 11622 89
imp 11623 191
imp 11624 89
imp 11619 11625
imp 11626 89
= 11156 70
imp 11627 11628
imp 11618 11629
imp 11587 11630
imp 6818 8960
imp 4074 10473
imp 11633 89
imp 11634 89
imp 6469 11635
imp 11636 89
imp 11637 89
imp 6824 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 6823 11652
imp 11653 89
imp 11632 11654
imp 11655 89
= 6424 1053
imp 11657 89
all 11658
imp 11659 89
imp 11660 1471
= 3929 904
imp 11662 89
all 11663
imp 11664 89
= 3934 1129
imp 6469 3975
imp 11667 89
imp 11668 89
imp 11666 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11665 11683
imp 11684 89
imp 11661 11685
imp 11686 89
imp 6823 6358
= 6896 794
imp 11689 89
all 11690
imp 11691 89
imp 11692 191
imp 11693 89
imp 11688 11694
imp 11695 89
* 5 913
= 11697 324
imp 11696 11698
imp 11687 11699
imp 11656 11700
all 11701
imp 6894 2329
imp 6961 2336
imp 11704 89
imp 11705 89
imp 6937 11706
imp 11707 89
imp 11708 89
imp 6902 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 6900 11723
imp 11724 89
imp 11703 11725
imp 11726 89
= 6890 1521
imp 11728 89
all 11729
imp 11730 89
imp 11731 1471
= 6424 1045
imp 11733 89
all 11734
imp 11735 89
+ 1130 112
= 11737 1158
= 169 7024
imp 11739 89
all 11740
imp 11741 89
imp 11742 286
all 11743
all 11744
s 3726
* 11746 5
s 11747
= 633 11748
imp 11749 89
all 11750
imp 11751 89
* 1 11748
+ 11753 127
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11752 11759
imp 11760 89
imp 11761 89
imp 11745 11762
imp 11763 89
imp 11764 89
imp 247 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 1554
imp 11774 89
imp 11775 89
imp 6937 11776
imp 11777 89
imp 11778 89
imp 11738 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11736 11793
imp 11794 89
imp 11732 11795
imp 11796 89
imp 6900 6820
= 7009 904
imp 11799 89
all 11800
imp 11801 89
imp 11802 191
imp 11803 89
imp 11798 11804
imp 11805 89
* 5 1053
= 11807 70
imp 11806 11808
imp 11797 11809
imp 11727 11810
all 11811
all 11812
imp 11409 2329
imp 7051 2339
imp 11815 89
imp 11816 89
imp 11415 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11414 11831
imp 11832 89
imp 11814 11833
imp 11834 89
= 7003 632
imp 11836 89
all 11837
imp 11838 89
imp 11839 1471
= 633 1166
imp 11841 89
all 11842
imp 11843 89
= 1588 1121
imp 7051 2364
imp 11846 89
imp 11847 89
imp 11845 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11844 11862
imp 11863 89
imp 11840 11864
imp 11865 89
= 113 1045
imp 11414 11867
= 11256 127
imp 11869 89
all 11870
imp 11871 89
imp 11872 191
imp 11873 89
imp 11868 11874
imp 11875 89
imp 11876 2396
imp 11866 11877
imp 11835 11878
all 11879
all 11880
all 11881
spec 2403 590 3680
spec 11882 583 11883
spec 11813 5 11884
spec 11702 1 11885
spec 11631 127 11886
mp 11186 11887 3680
imp 3933 1471
= 8 794
imp 11890 89
all 11891
imp 11892 89
= 902 1166
imp 6386 8785
imp 11895 89
imp 11896 89
imp 11894 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11893 11911
imp 11912 89
imp 11889 11913
imp 11914 89
= 2886 1
= 1 948
= 948 1
= 1 2886
+ 590 0
s 11920
= 11921 193
add0 583
law 11923
refl 7789
law 11925
subst 11922 7788 583 11924 11926
addS 583 0
law 11928
subst 11916 7789 844 11927 11929
refl 2442
law 11931
subst 11919 2442 844 11930 11932
subst 11918 2442 7328 7358 11933
refl 844
law 11935
subst 11917 844 7328 11934 11936
subst 11916 7328 844 11937 7358
subst 11915 2442 844 11938 3680
mp 11565 11888 11939
mp 11534 11940 3680
refl 11155
law 11942
subst 11523 11154 11159 11941 11943
subst 11158 11160 10402 11522 11944
* 1 7245
+ 4807 11946
= 1 11157
+ 1 7840
* 17 11949
* 5 590
+ 5 11951
* 112 11952
= 11953 1
* 17 7840
+ 70 11955
* 112 11951
+ 148 11957
= 11958 1
+ 4807 11955
+ 7826 11957
= 11961 7828
= 11957 1
* 4807 583
spec 7834 583 7836
* 70 583
* 148 590
= 11967 7281
refl 11966
law 11969
subst 11968 70 4807 7842 11970
= 1 11967
spec 7274 583 7847
subst 11972 11966 11955 11973 11970
subst 11963 11966 11964 11971 11974
subst 11963 11964 11946 11965 11975
refl 11960
law 11977
subst 11962 11955 11946 11976 11978
+ 1 11957
= 11958 11980
refl 11956
law 11982
subst 11981 70 4807 7842 11983
subst 11959 11960 11947 11979 11984
spec 7348 7840 7861
subst 11954 11956 11947 11985 11986
= 11156 1
* 1 7328
* 5 7330
= 11990 1
+ 52 7840
+ 7333 11951
+ 1 11951
= 11993 11994
refl 11992
law 11996
subst 11995 52 1 7761 11997
spec 7767 583 7769
subst 11991 11992 11949 11998 11999
= 11156 59
refl 11154
law 12002
subst 12001 844 7328 11934 12003
subst 11988 11989 11949 12000 12004
subst 11523 11154 11949 12005 11943
subst 11158 11950 11947 11987 12006
subst 11948 11155 11947 12007 11943
+ 17 7245
* 12009 1
* 112 590
+ 112 12011
* 12012 5
= 12013 1
* 7245 1
+ 70 12015
* 12011 5
+ 148 12017
= 12018 1
+ 4807 12015
+ 7826 12017
= 12021 7828
= 12017 1
* 17 4634
* 590 5
* 112 12025
= 12026 324
spec 7387 1 7388
refl 12024
law 12029
subst 12027 4634 7840 12028 12030
* 12011 1
* 112 4705
= 12032 12033
spec 7298 583 7299
spec 12034 1 12035
subst 12023 12024 11955 12031 12036
subst 12023 11955 11946 11976 12037
refl 12020
law 12039
subst 12022 12015 11946 12038 12040
+ 1 12017
= 12018 12042
refl 12016
law 12044
subst 12043 70 4807 7842 12045
subst 12019 12020 11947 12041 12046
* 12012 1
+ 324 12032
= 12048 12049
spec 7914 7245 7915
spec 12050 1 12051
subst 12014 12016 11947 12047 12052
= 11152 64
= 11151 1
* 7328 17
* 7330 112
= 12057 1
+ 4829 7382
+ 7926 7384
= 12060 1
+ 17 7382
+ 112 7384
= 12063 113
refl 12062
law 12065
subst 12064 7382 7245 7389 12066
+ 1 7384
= 12060 12068
refl 12059
law 12070
subst 12069 4829 17 7939 12071
subst 12061 12062 12009 12067 12072
spec 7436 17 7437
subst 12058 12059 12009 12073 12074
= 11151 7283
refl 11149
law 12077
subst 12076 844 7328 11934 12078
subst 12055 12056 12009 12075 12079
refl 11150
law 12081
subst 12054 11149 12009 12080 12082
subst 11153 12010 11947 12053 12083
subst 11153 11947 11155 12008 12084
subst 11153 11155 10402 11945 12085
* 1053 435
s 12087
+ 12088 1
= 12089 3085
imp 12090 89
all 12091
imp 12092 89
+ 3090 12087
= 17 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
imp 12101 89
imp 3082 12102
imp 12103 89
imp 12104 89
imp 247 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
= 6424 2453
imp 12114 89
all 12115
imp 12116 89
imp 12117 191
= 4519 904
imp 12119 89
all 12120
imp 12121 89
= 4524 1129
imp 6469 8011
imp 12124 89
imp 12125 89
imp 12123 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12122 12140
imp 12141 89
imp 12118 12142
imp 12143 89
imp 12144 6987
imp 12145 89
imp 12146 89
imp 3218 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
= 6890 2405
imp 12156 89
all 12157
imp 12158 89
imp 12159 191
= 8082 1045
imp 12161 89
all 12162
imp 12163 89
= 8087 1158
imp 6937 8151
imp 12166 89
imp 12167 89
imp 12165 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12164 12182
imp 12183 89
imp 12160 12184
imp 12185 89
imp 12186 8174
imp 12187 89
imp 12188 89
imp 2492 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
* 1521 583
s 12198
+ 12199 1
= 12200 3049
imp 12201 89
all 12202
imp 12203 89
+ 3054 12198
= 17 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 12212 89
imp 3046 12213
imp 12214 89
imp 12215 89
imp 247 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
= 3929 2413
imp 12225 89
all 12226
imp 12227 89
imp 12228 191
= 4356 794
imp 12230 89
all 12231
imp 12232 89
= 4361 1166
imp 6386 5130
imp 12235 89
imp 12236 89
imp 12234 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12233 12251
imp 12252 89
imp 12229 12253
imp 12254 89
* 11151 1
= 583 12256
imp 12255 12257
imp 12224 12258
imp 12197 12259
= 7003 3075
imp 12261 89
all 12262
imp 12263 89
imp 12264 191
= 8196 1166
imp 12266 89
all 12267
imp 12268 89
= 8201 1121
imp 7051 8265
imp 12271 89
imp 12272 89
imp 12270 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12269 12287
imp 12288 89
imp 12265 12289
imp 12290 89
= 794 59
imp 12292 89
imp 12291 12293
imp 12294 89
imp 12295 89
imp 4294 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12144 6986
imp 3218 12305
imp 12304 12306
all 12307
= 7116 2464
imp 12309 89
all 12310
imp 12311 89
imp 12312 191
+ 2464 1
= 12314 1129
imp 12315 89
all 12316
imp 12317 89
+ 4259 112
= 12319 3725
= 633 8213
imp 12321 89
all 12322
imp 12323 89
+ 8218 127
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 89
imp 8210 12333
imp 12334 89
imp 12335 89
imp 247 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 1628
imp 12345 89
imp 12346 89
imp 7162 12347
imp 12348 89
imp 12349 89
imp 12320 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12318 12364
imp 12365 89
imp 12313 12366
imp 12367 89
imp 12368 2253
imp 12369 89
imp 12370 89
imp 4398 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12186 2209
imp 2492 12380
imp 12379 12381
all 12382
all 12383
spec 11442 2442 11443
spec 12384 435 12385
spec 12308 11149 12386
spec 12260 1 12387
mp 12155 12388 3680
= 12200 8428
imp 12390 89
all 12391
imp 12392 89
+ 8433 12198
= 17 12394
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 12393 12399
imp 12400 89
imp 12401 89
imp 8427 12402
imp 12403 89
imp 12404 89
imp 247 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
subst 11919 2442 7328 7358 11932
subst 11918 7328 2442 12414 11934
* 1521 112
s 12416
+ 12417 1
= 12418 1599
imp 12419 89
all 12420
imp 12421 89
+ 1604 12416
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12422 12428
imp 12429 89
imp 12430 89
imp 1596 12431
imp 12432 89
imp 12433 89
imp 247 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 10454 12442
spec 884 583 3680
spec 12443 17 12444
mp 1080 12445 3680
subst 12413 844 2442 12415 12446
mp 12113 12389 12447
mp 11108 12448 3680
subst 11148 11150 10402 12086 12449
mp 11147 3680 12450
intro 12451
gen 12452
mp 11110 11146 12453
intro 12454
dne 12455
mp 10401 3680 12456
intro 12457
gen 12458
mp 11041 11077 12459
intro 12460
dne 12461
mp 10400 3680 12462
intro 12463
gen 12464
mp 11038 11039 12465
intro 12466
dne 12467
intro 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
gen 12475
mp 2552 11012 12476
intro 12477
imp 1470 89
* 17 369
+ 2395 12480
+ 70 12480
= 12481 12482
* 17 632
+ 12484 1
+ 148 1
= 12485 12486
= 12484 148
imp 12487 12488
* 112 634
+ 12490 1
= 12491 8
= 12490 5
imp 12492 12493
all 12494
spec 40 2395 3680
spec 12495 70 12496
spec 12489 12480 12497
* 112 632
+ 12484 12499
= 12500 1
* 18 369
* 2057 632
= 12503 1
* 193 112
+ 148 12499
= 12505 12506
= 1 435
= 1 7910
mp 2386 3680 3680
intro 12510
intro 12511
mp 2393 3680 12512
intro 12513
dne 12514
imp 3405 89
= 8 583
imp 12517 89
all 12518
imp 12519 89
imp 12516 12520
spec 1326 127 3680
spec 12521 112 12522
mp 12479 12523 3680
mp 1476 12515 12524
refl 113
law 12526
subst 12509 113 127 12525 12527
refl 127
law 12529
subst 12508 127 113 12528 12530
s 7910
* 12532 112
= 12533 1
+ 17 7263
+ 4807 12535
= 1 12506
= 12506 1
+ 4807 12480
+ 7826 12499
= 12540 7828
= 12499 1
* 17 4748
* 112 5554
= 12544 1
+ 7335 7263
* 112 51
* 112 127
+ 12547 12548
+ 1 12548
= 12549 12550
spec 53 17 3680
refl 12546
law 12553
subst 12551 7335 17 12552 12554
* 112 302
+ 12547 324
= 12556 12557
spec 7321 51 7322
spec 12558 112 12559
subst 12545 12546 12535 12555 12560
= 12499 324
refl 12480
law 12563
subst 12562 369 4748 4772 12564
subst 12542 12543 12535 12561 12565
refl 12539
law 12567
subst 12541 12480 12535 12566 12568
+ 1 12499
= 12506 12570
refl 12482
law 12572
subst 12571 70 4807 7842 12573
subst 12538 12539 12536 12569 12574
subst 12537 12482 12536 12575 12573
+ 51 6197
* 12577 17
+ 5 127
+ 51 12579
* 12580 112
= 12581 1
+ 4807 7263
+ 17 12583
+ 112 7828
+ 7826 113
= 12585 12586
+ 127 8
+ 5 128
= 12588 12589
all 12590
spec 34 17 3680
spec 12591 4807 12592
spec 12587 7263 12593
* 6197 17
+ 4829 12595
* 12579 112
+ 7926 12597
= 12598 1
+ 17 12595
+ 112 12597
= 12601 113
= 12597 1
+ 4807 419
+ 7826 10402
= 12605 7828
spec 8869 17 8870
refl 12604
law 12608
subst 12606 419 7263 12607 12609
* 12579 1
+ 59 7318
= 12611 12612
spec 80 1 3680
spec 79 112 12614
spec 12613 17 12615
subst 12603 12604 12583 12610 12616
refl 12600
law 12618
subst 12602 12595 12583 12617 12619
+ 1 12597
= 12598 12621
refl 12596
law 12623
subst 12622 4829 17 7939 12624
subst 12599 12600 12584 12620 12625
* 12580 1
+ 55 12611
= 12627 12628
spec 4841 6197 4842
spec 12629 17 12630
subst 12582 12596 12584 12626 12631
subst 12582 12584 12536 12594 12632
= 12533 7283
s 113
= 12532 1
+ 6197 51
+ 12579 51
= 12638 1
+ 1 4748
+ 5 302
= 12641 9833
spec 34 1 3680
spec 33 51 12643
spec 12642 112 12644
+ 1 3027
+ 5 3024
= 12647 8
refl 12646
law 12649
subst 12648 3027 4748 4753 12650
+ 12579 1
= 12652 12589
spec 23 1 3680
spec 22 112 12654
spec 12653 51 12655
subst 12639 12646 12640 12651 12656
subst 12639 12640 12577 12645 12657
s 6197
= 1 12638
+ 6197 0
s 12661
+ 12579 0
s 12663
= 12664 193
add0 6197
law 12666
refl 12662
law 12668
subst 12665 12661 6197 12667 12669
addS 6197 0
law 12671
subst 12639 12662 12659 12670 12672
refl 12637
law 12674
subst 12660 12637 12659 12673 12675
= 12532 193
spec 4751 1 4752
refl 12635
law 12679
subst 12677 113 6197 12678 12680
subst 12636 12659 12637 12676 12681
subst 12636 12637 12577 12658 12682
* 12635 17
refl 12684
law 12685
subst 12634 12635 12577 12683 12686
subst 12534 12578 12536 12633 12687
subst 12534 12536 12482 12576 12688
subst 12507 113 127 12531 12689
* 634 112
= 1 12691
= 18 0
imp 1658 12693
* 59 2127
= 12695 17
imp 12696 89
imp 1009 12697
imp 12698 89
imp 12699 89
imp 1624 12700
imp 12701 89
imp 12702 89
imp 1695 12703
imp 12704 89
imp 12705 89
imp 1660 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 638 12720
imp 12721 89
imp 12694 12722
imp 12723 89
imp 3258 8960
imp 3288 10642
imp 12726 89
imp 12727 89
imp 3264 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 3263 12742
imp 12743 89
imp 12725 12744
imp 12745 89
= 12691 8679
imp 8678 12747
imp 12746 12748
= 8711 844
imp 12750 89
all 12751
imp 12752 89
imp 12753 191
= 3254 948
imp 12755 89
all 12756
imp 12757 89
= 3406 1521
imp 8741 5921
imp 12760 89
imp 12761 89
imp 12759 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12758 12776
imp 12777 89
imp 12754 12778
imp 12779 89
= 983 6768
imp 12780 12781
imp 6803 12782
all 12783
imp 5453 1471
= 113 761
imp 12786 89
all 12787
imp 12788 89
= 1781 1045
imp 6316 1833
imp 12791 89
imp 12792 89
imp 12790 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12789 12807
imp 12808 89
imp 12785 12809
imp 12810 89
+ 3511 1
= 12812 369
imp 12813 89
all 12814
imp 12815 89
imp 12816 191
= 1922 1486
= 912 3736
imp 12819 89
all 12820
imp 12821 89
+ 3741 435
= 17 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12822 12828
imp 12829 89
imp 12830 89
imp 3733 12831
imp 12832 89
imp 12833 89
imp 247 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 1961
imp 12843 89
imp 12844 89
imp 12818 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 5448 12859
imp 12860 89
imp 12817 12861
imp 12862 89
= 949 2321
imp 12863 12864
imp 12811 12865
all 12866
all 12867
spec 2327 127 3680
spec 12868 112 12869
spec 12784 17 12870
spec 12749 18 12871
mp 2360 12872 3680
= 3254 634
imp 12874 89
all 12875
imp 12876 89
imp 12877 191
= 912 583
imp 12879 89
all 12880
imp 12881 89
= 5761 794
imp 3288 5825
imp 12884 89
imp 12885 89
imp 12883 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12882 12900
imp 12901 89
imp 12878 12902
imp 12903 89
= 113 0
imp 8627 12905
+ 590 127
* 59 12907
= 12908 17
imp 12909 89
imp 1009 12910
imp 12911 89
imp 12912 89
imp 5822 12913
imp 12914 89
imp 12915 89
imp 8657 12916
imp 12917 89
imp 12918 89
imp 8633 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 8632 12933
imp 12934 89
imp 12906 12935
imp 12936 89
imp 12904 12937
imp 12746 12938
= 1107 844
imp 12940 89
all 12941
imp 12942 89
imp 12943 191
= 3254 590
imp 12945 89
all 12946
imp 12947 89
= 3406 904
imp 1157 5921
imp 12950 89
imp 12951 89
imp 12949 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12948 12966
imp 12967 89
imp 12944 12968
imp 12969 89
imp 12753 216
imp 3443 1702
imp 12972 89
imp 12973 89
imp 8741 12974
imp 12975 89
imp 12976 89
imp 12759 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12758 12991
imp 12992 89
imp 12971 12993
imp 12994 89
imp 12970 12995
imp 6803 12996
all 12997
= 3718 369
imp 12999 89
all 13000
imp 13001 89
imp 13002 191
= 1922 1045
imp 6316 1961
imp 13005 89
imp 13006 89
imp 13004 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 5657 13021
imp 13022 89
imp 13003 13023
imp 13024 89
imp 12816 216
imp 12842 2020
imp 13027 89
imp 13028 89
imp 12818 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 5448 13043
imp 13044 89
imp 13026 13045
imp 13046 89
imp 13025 13047
imp 12811 13048
all 13049
all 13050
spec 2046 127 3680
spec 13051 112 13052
spec 12998 17 13053
spec 12939 5 13054
mp 2360 13055 3680
mp 2385 13056 3680
mp 12724 12873 13057
refl 8543
law 13059
subst 12692 8543 12502 13058 13060
subst 12504 8543 12482 12690 13061
+ 7826 12535
+ 5 13063
= 1 12503
+ 5 17
* 13066 4748
* 6172 5554
= 13068 1
+ 8857 12535
+ 17 11454
+ 13071 1
+ 11454 1
+ 17 13073
= 13072 13074
+ 112 8
= 159 13076
all 13077
spec 23 5 3680
spec 13078 7826 13079
spec 13075 12535 13080
+ 8551 12543
* 17 5554
+ 13083 12544
= 13084 1
+ 8857 12543
+ 13071 12544
= 13087 13072
refl 13086
law 13089
subst 13088 12543 12535 12561 13090
+ 1 12544
= 13084 13092
= 13083 1
+ 7335 11454
+ 1 11454
= 13095 13096
refl 8554
law 13098
subst 13097 7333 5 7339 13099
spec 7345 112 7351
subst 13094 8554 8857 13100 13101
refl 13082
law 13103
subst 13093 8551 8857 13102 13104
subst 13085 13086 13070 13091 13105
* 6172 1
+ 70 324
= 13107 13108
* 135 1
+ 324 59
= 13110 13111
all 13112
spec 80 5 3680
spec 13113 17 13114
spec 13109 4748 13115
subst 13069 13082 13070 13106 13116
subst 13069 13070 13064 13081 13117
* 13066 369
* 6172 632
= 13120 13107
refl 13119
law 13122
subst 13121 369 4748 4772 13123
= 12503 8679
spec 6198 5 6199
refl 12502
law 13127
subst 13125 18 13066 13126 13128
subst 12504 13119 13067 13124 13129
subst 12504 13067 13064 13118 13130
subst 13065 12502 13064 13131 13128
+ 8857 12480
+ 13071 12499
= 13134 13072
refl 13133
law 13136
subst 13135 12480 12535 12566 13137
= 12500 12570
= 12484 1
= 12484 70
refl 2395
law 13142
subst 13141 369 4748 4772 13143
subst 13140 8551 8857 13102 13144
refl 12481
law 13146
subst 13139 2395 8857 13145 13147
subst 12501 13133 13070 13138 13148
subst 12501 13070 13064 13081 13149
subst 12501 13064 12502 13132 13150
subst 12501 12502 12482 13062 13151
mp 12483 12498 13152
mp 2396 3680 13153
intro 13154
= 12484 64
= 1 112
imp 3309 191
imp 3258 13158
imp 6633 191
imp 6606 13160
all 13161
spec 1770 127 3680
spec 13162 112 13163
spec 13159 17 13164
mp 1470 13165 3680
mp 2360 13166 3680
refl 17
law 13168
subst 13157 17 0 13167 13169
* 0 5
= 8679 13171
imp 12904 191
imp 12877 13173
spec 13162 369 13163
spec 13174 5 13175
= 128 632
imp 13177 89
all 13178
imp 13179 89
imp 2152 3405
imp 3258 13181
imp 108 3562
imp 6606 13183
all 13184
spec 125 632 3680
spec 13185 112 13186
spec 13182 369 13187
mp 1470 13188 3680
spec 102 112 3680
mp 13180 13189 13190
mp 1582 13176 13191
mp 2385 13192 3680
subst 10404 5 0 13193 10464
* 0 632
= 13195 1
= 1 13171
refl 48
law 13198
subst 13197 48 0 5745 13199
* 0 4748
spec 49 4748 3680
= 13195 48
* 0 369
refl 13204
law 13205
subst 13203 369 4748 4772 13206
subst 13196 13201 0 13202 13207
subst 13196 0 48 13200 13208
subst 13172 0 5 13194 13209
subst 13156 0 17 13170 13210
mp 2396 3680 13211
intro 13212
mp 12479 13155 13213
intro 13214
dne 13215
intro 13216
intro 13217
intro 13218
gen 13219
gen 13220
gen 13221
gen 13222
gen 13223
mp 2404 12478 13224
intro 13225
imp 1775 89
imp 6549 89
imp 13228 6554
spec 1326 112 3680
spec 13229 17 13230
mp 13227 13231 3680
= 8543 2395
= 736 915
imp 13234 89
all 13235
imp 13236 89
+ 920 112
= 17 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
imp 911 13246
imp 13247 89
imp 13248 89
imp 247 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
spec 888 127 3680
= 12691 12484
* 844 127
= 13262 12490
* 948 435
* 127 844
= 13264 13265
= 69 193
imp 13267 89
all 13268
= 59 0
imp 13270 89
spec 198 59 3680
= 0 59
= 0 1
imp 13274 89
imp 315 13275
spec 189 0 3680
spec 13276 59 13277
= 302 148
imp 13279 89
all 13280
imp 13281 89
imp 315 13282
imp 564 13283
spec 322 5 3680
spec 13284 1 13285
imp 10454 315
spec 1736 583 3680
spec 13287 5 13288
mp 1830 13289 3680
mp 311 13286 13290
imp 11036 315
spec 1736 112 3680
spec 13292 1 13293
mp 1009 13294 3680
mp 315 13291 13295
mp 319 13278 13296
= 1 69
refl 59
law 13299
subst 13298 59 0 3680 13300
mp 13273 13297 13301
intro 13302
mp 13271 13272 13303
* 913 583
* 435 948
= 13305 13306
* 13305 193
* 13306 193
= 13308 13309
* 1053 590
* 13311 193
* 583 913
* 13313 193
= 13312 13314
= 13311 13313
imp 13315 13316
* 1521 761
* 13318 193
= 13319 221
= 13318 5
imp 13320 13321
all 13322
spec 229 13305 3680
spec 13323 13306 13324
spec 13317 1 13325
* 13311 1
* 13313 1
= 13327 13328
* 13311 419
= 13330 1
* 913 7279
* 13306 69
* 1053 7280
= 13334 1
* 913 112
* 1053 127
= 13337 1
* 948 17
* 13339 5
* 13340 435
* 13336 17
* 13342 583
= 13343 1
* 5 7813
* 435 590
* 17 13346
* 5 13347
+ 13345 13348
* 13313 419
= 1 13350
= 13350 1
+ 435 13346
* 13353 4830
* 583 761
+ 583 13355
* 13356 7263
= 13357 1
* 435 4830
* 13346 4830
+ 13359 13360
* 583 7263
* 13355 7263
+ 13362 13363
= 13364 1
+ 13345 13360
* 17 7869
+ 13367 13363
+ 13367 1
= 13368 13369
= 13363 1
* 5 7253
* 435 13372
* 112 761
* 17 13374
* 583 13375
= 13376 1
* 435 7253
* 5 13378
* 583 13374
* 17 13380
= 13381 70
= 13380 1
* 7813 590
spec 7893 590 7894
* 7924 590
* 7927 761
* 1 761
= 13387 13388
refl 13386
law 13390
subst 13389 7924 7813 7933 13391
= 1 13387
* 7927 1
* 583 324
= 13394 13395
* 12025 1
* 590 59
= 13397 13398
all 13399
spec 86 435 3680
spec 13400 17 13401
spec 13396 590 13402
subst 13393 13386 13378 13403 13391
subst 13383 13386 13384 13392 13404
subst 13383 13384 13347 13385 13405
refl 13379
law 13407
subst 13382 13378 13347 13406 13408
* 5 435
* 13410 7253
= 12015 12024
spec 7275 435 7276
spec 13412 7253 13413
* 435 5
* 13415 7253
* 7382 13374
* 1 13374
= 13417 13418
spec 7885 5 7886
refl 13416
law 13421
subst 13419 13415 13410 13420 13422
= 1 13417
* 7382 1
* 583 70
= 13425 13426
spec 13400 5 13401
spec 13427 7253 13428
subst 13424 13416 13373 13429 13422
subst 13377 13416 13411 13423 13430
subst 13377 13411 13379 13414 13431
subst 13377 13379 13348 13409 13432
* 590 4830
* 435 13434
* 761 7263
* 583 13436
= 13437 4634
= 13436 1
* 5 7401
* 761 112
* 17 13441
= 13442 70
* 761 1
= 13444 13388
spec 66 590 3680
spec 13445 17 13446
refl 13440
law 13448
subst 13443 7401 7253 13447 13449
* 11951 17
* 17 761
* 13452 1
* 17 13444
= 13453 13454
spec 7275 590 7276
spec 13455 17 13456
* 12025 17
* 761 17
* 13459 112
= 13460 7283
spec 13445 5 13446
refl 13458
law 13463
subst 13461 12025 11951 13462 13464
= 1 13460
* 13459 1
* 761 70
= 13467 13468
* 794 5
* 13470 1
* 794 59
= 13471 13472
all 13473
spec 86 590 3680
spec 13474 5 13475
spec 13469 17 13476
subst 13466 13458 13434 13477 13464
subst 13439 13458 13451 13465 13478
subst 13439 13451 13440 13457 13479
subst 13439 13440 13372 13450 13480
refl 13435
law 13482
subst 13438 13434 13372 13481 13483
* 13355 1
* 583 13444
= 13485 13486
spec 13400 590 13401
spec 13487 4830 13488
subst 13371 13435 13373 13484 13489
subst 13371 13373 13348 13433 13490
refl 13366
law 13492
subst 13370 13360 13348 13491 13493
+ 1 13363
= 13364 13495
= 13362 1
* 5 7924
* 17 7927
= 13499 70
refl 13498
law 13501
subst 13500 7924 7813 7933 13502
* 13410 17
spec 13412 17 13413
* 13415 17
* 7382 112
= 13507 7283
refl 13506
law 13509
subst 13508 13415 13410 13420 13510
= 1 13507
spec 13427 17 13428
subst 13512 13506 13359 13513 13510
subst 13497 13506 13504 13511 13514
subst 13497 13504 13498 13505 13515
subst 13497 13498 13345 13503 13516
refl 13361
law 13518
subst 13496 13359 13345 13517 13519
subst 13365 13366 13349 13494 13520
* 13356 1
+ 4634 13485
= 13522 13523
+ 590 5
* 13525 1
+ 4705 59
= 13526 13527
all 13528
spec 80 435 3680
spec 13529 13346 13530
spec 13524 4830 13531
subst 13358 13361 13349 13521 13532
* 13353 69
* 13356 419
= 13535 13522
refl 13534
law 13537
subst 13536 69 4830 7286 13538
= 13350 7446
= 13313 1
* 435 7330
+ 51 761
* 583 13543
= 13544 1
* 435 51
+ 13546 13346
* 583 51
+ 13548 13355
+ 1 13355
= 13549 13550
spec 53 435 3680
refl 13547
law 13553
subst 13551 13546 435 13552 13554
* 583 302
+ 13548 4634
= 13556 13557
* 590 8
+ 12025 4705
= 13559 13560
all 13561
spec 74 435 3680
spec 13562 51 13563
spec 13558 590 13564
subst 13545 13547 13353 13555 13565
= 13313 4634
= 913 1
+ 1 761
= 3823 13569
spec 15 590 3680
spec 13570 51 13571
= 1 2413
= 2413 1
+ 761 0
s 13575
= 13576 193
add0 590
law 13578
refl 11921
law 13580
subst 13577 11920 590 13579 13581
addS 590 0
law 13583
subst 13574 11921 948 13582 13584
refl 2886
law 13586
subst 13573 2886 948 13585 13587
subst 13568 2886 7330 13572 13588
refl 13306
law 13590
subst 13567 948 7330 13589 13591
subst 13541 13542 13353 13566 13592
refl 13333
law 13594
subst 13540 13306 13353 13593 13595
subst 13352 13534 13354 13539 13596
subst 13352 13354 13349 13533 13597
subst 13351 13333 13349 13598 13595
+ 4830 13372
* 13600 435
+ 7263 13375
* 13602 583
= 13603 1
* 4830 435
* 13372 435
+ 13605 13606
* 7263 583
* 13375 583
+ 13608 13609
= 13610 1
+ 13345 13606
+ 13367 13609
= 13613 13369
= 13609 1
* 7253 435
* 5 13616
* 13374 583
* 17 13618
= 13619 70
= 13618 1
* 590 435
* 17 13622
* 761 583
* 112 13624
= 13625 324
spec 13445 435 13446
refl 13623
law 13628
subst 13626 13622 13346 13627 13629
* 13374 1
* 112 13444
= 13631 13632
spec 7298 590 7299
spec 13633 435 13634
subst 13621 13623 13347 13630 13635
refl 13617
law 13637
subst 13620 13616 13347 13636 13638
* 13375 1
* 17 13631
= 13640 13641
spec 7275 7253 7276
spec 13642 435 13643
subst 13615 13617 13348 13639 13644
refl 13612
law 13646
subst 13614 13606 13348 13645 13647
+ 1 13609
= 13610 13649
spec 7271 435 7277
refl 13607
law 13652
subst 13650 13605 13345 13651 13653
subst 13611 13612 13349 13648 13654
* 13602 1
+ 7269 13640
= 13656 13657
+ 12548 5
* 13659 1
* 12548 1
+ 13661 59
= 13660 13662
all 13663
spec 80 4830 3680
spec 13664 13372 13665
spec 13658 435 13666
subst 13604 13607 13349 13655 13667
= 13343 7840
= 13342 1
* 7254 5
+ 112 13374
* 13672 17
= 13673 1
* 7253 5
+ 69 13675
* 13374 17
+ 419 13677
= 13678 1
+ 4830 13675
+ 7263 13677
= 13681 7265
= 13677 1
* 17 11951
* 112 13452
= 13685 1
* 4830 590
spec 7271 590 7277
* 69 590
* 419 761
= 13690 13388
refl 13689
law 13692
subst 13691 69 4830 7286 13693
= 1 13690
spec 7293 590 7300
subst 13695 13689 13684 13696 13693
subst 13686 13689 13687 13694 13697
subst 13686 13687 13372 13688 13698
* 17 12025
* 112 13459
= 13701 324
refl 13700
law 13703
subst 13702 12025 11951 13462 13704
spec 13633 5 13634
subst 13683 13700 13684 13705 13706
subst 13683 13684 13372 13699 13707
refl 13680
law 13709
subst 13682 13675 13372 13708 13710
+ 1 13677
= 13678 13712
refl 13676
law 13714
subst 13713 69 4830 7286 13715
subst 13679 13680 13600 13711 13716
* 13672 1
+ 324 13631
= 13718 13719
spec 7914 7253 7915
spec 13720 5 13721
subst 13674 13676 13600 13717 13722
= 13342 4807
= 13336 1
* 13543 112
= 13726 1
+ 7926 13441
= 13728 1
+ 112 13441
= 13730 113
refl 7475
law 13732
subst 13731 7401 7253 13447 13733
+ 1 13441
= 13728 13735
refl 7472
law 13737
subst 13736 4829 17 7939 13738
subst 13729 7475 7254 13734 13739
* 13543 1
+ 55 13444
= 13741 13742
spec 4841 590 4842
spec 13743 17 13744
subst 13727 7472 7254 13740 13745
= 13336 7283
refl 13339
law 13748
subst 13747 948 7330 13589 13749
subst 13725 7469 7254 13746 13750
refl 13340
law 13752
subst 13724 13339 7254 13751 13753
subst 13670 13671 13600 13723 13754
refl 13341
law 13756
subst 13669 13340 13600 13755 13757
subst 13344 13601 13349 13668 13758
subst 13344 13349 13333 13599 13759
= 1 13343
* 1521 435
s 13762
+ 13763 1
= 13764 1599
imp 13765 89
all 13766
imp 13767 89
+ 1604 13762
= 17 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 13768 13774
imp 13775 89
imp 13776 89
imp 1596 13777
imp 13778 89
imp 13779 89
imp 247 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
* 1486 583
s 13789
+ 13790 1
= 13791 1670
imp 13792 89
all 13793
imp 13794 89
+ 1675 13789
= 17 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
imp 13803 89
imp 1667 13804
imp 13805 89
imp 13806 89
imp 247 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
+ 948 127
= 13816 913
+ 1931 1
= 13818 913
imp 13819 89
all 13820
imp 13821 89
= 435 0
imp 13822 13823
= 3718 1053
imp 13825 89
all 13826
imp 13827 89
= 3723 1167
= 912 3947
imp 13830 89
all 13831
imp 13832 89
+ 3952 435
= 17 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13833 13839
imp 13840 89
imp 13841 89
imp 3944 13842
imp 13843 89
imp 13844 89
imp 247 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
* 59 794
= 13854 17
imp 13855 89
imp 1009 13856
imp 13857 89
imp 13858 89
imp 3761 13859
imp 13860 89
imp 13861 89
imp 13853 13862
imp 13863 89
imp 13864 89
imp 13829 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13828 13879
imp 13880 89
imp 13824 13881
imp 13882 89
+ 1597 1
= 13884 1053
imp 13885 89
all 13886
imp 13887 89
= 583 0
imp 13888 13889
= 3929 1521
imp 13891 89
all 13892
imp 13893 89
= 3934 1130
= 912 11748
imp 13896 89
all 13897
imp 13898 89
+ 11753 435
= 17 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 13899 13905
imp 13906 89
imp 13907 89
imp 11745 13908
imp 13909 89
imp 13910 89
imp 247 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
* 59 904
= 13920 17
imp 13921 89
imp 1009 13922
imp 13923 89
imp 13924 89
imp 3972 13925
imp 13926 89
imp 13927 89
imp 13919 13928
imp 13929 89
imp 13930 89
imp 13895 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13894 13945
imp 13946 89
imp 13890 13947
imp 13948 89
+ 913 435
= 13950 1053
* 1167 590
s 13952
+ 13953 1
= 13954 3418
imp 13955 89
all 13956
imp 13957 89
+ 3423 13952
= 17 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13958 13964
imp 13965 89
imp 13966 89
imp 3415 13967
imp 13968 89
imp 13969 89
imp 247 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
* 13336 1
* 13979 583
= 13980 13337
imp 13257 13981
imp 13815 13982
imp 13978 13983
imp 13951 13984
imp 13949 13985
+ 1668 1
= 13987 1521
imp 13988 89
all 13989
imp 13990 89
= 590 0
imp 13991 13992
= 6424 1486
imp 13994 89
all 13995
imp 13996 89
= 11737 3408
= 169 7135
imp 13999 89
all 14000
imp 14001 89
imp 14002 286
all 14003
all 14004
s 3937
* 14006 5
s 14007
= 912 14008
imp 14009 89
all 14010
imp 14011 89
* 1 14008
+ 14013 435
= 17 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
imp 14021 89
imp 14005 14022
imp 14023 89
imp 14024 89
imp 247 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
* 59 1045
= 14034 17
imp 14035 89
imp 1009 14036
imp 14037 89
imp 14038 89
imp 11773 14039
imp 14040 89
imp 14041 89
imp 14033 14042
imp 14043 89
imp 14044 89
imp 13998 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 13997 14059
imp 14060 89
imp 13993 14061
imp 14062 89
+ 1053 583
= 14064 1521
* 1130 761
s 14066
+ 14067 1
= 14068 3575
imp 14069 89
all 14070
imp 14071 89
+ 3580 14066
= 17 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
imp 14080 89
imp 3572 14081
imp 14082 89
imp 14083 89
imp 247 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
= 10468 13762
imp 8479 14093
imp 3443 14094
imp 14092 14095
imp 14065 14096
imp 14063 14097
all 14098
+ 3416 1
= 14100 1486
imp 14101 89
all 14102
imp 14103 89
= 761 0
imp 14104 14105
= 6890 1167
imp 14107 89
all 14108
imp 14109 89
+ 3408 112
= 14111 3565
= 169 11346
imp 14113 89
all 14114
imp 14115 89
imp 14116 286
all 14117
all 14118
s 7024
* 14120 5
s 14121
= 912 14122
imp 14123 89
all 14124
imp 14125 89
* 1 14122
+ 14127 435
= 17 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14126 14133
imp 14134 89
imp 14135 89
imp 14119 14136
imp 14137 89
imp 14138 89
imp 247 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
= 633 14008
imp 14148 89
all 14149
imp 14150 89
+ 14013 127
= 17 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14151 14157
imp 14158 89
imp 14159 89
imp 14005 14160
imp 14161 89
imp 14162 89
imp 247 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
* 59 1166
= 14172 17
imp 14173 89
imp 1009 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
imp 14179 89
imp 14147 14180
imp 14181 89
imp 14182 89
imp 14112 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14110 14197
imp 14198 89
imp 14106 14199
imp 14200 89
+ 1521 590
= 14202 1486
imp 10454 1196
imp 3600 14204
imp 12842 14205
imp 14203 14206
imp 14201 14207
all 14208
all 14209
+ 3573 1
= 14211 1167
imp 14212 89
all 14213
imp 14214 89
= 794 0
imp 14215 14216
= 7003 1130
imp 14218 89
all 14219
imp 14220 89
+ 3565 112
= 14222 3726
s 7127
= 169 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 286
all 14229
all 14230
s 7135
* 14232 5
s 14233
= 912 14234
imp 14235 89
all 14236
imp 14237 89
* 1 14234
+ 14239 435
= 17 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14238 14245
imp 14246 89
imp 14247 89
imp 14231 14248
imp 14249 89
imp 14250 89
imp 247 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
= 633 14122
imp 14260 89
all 14261
imp 14262 89
+ 14127 127
= 17 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
imp 14271 89
imp 14119 14272
imp 14273 89
imp 14274 89
imp 247 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
* 59 1129
= 14284 17
imp 14285 89
imp 1009 14286
imp 14287 89
imp 14288 89
imp 14283 14289
imp 14290 89
imp 14291 89
imp 14259 14292
imp 14293 89
imp 14294 89
imp 14223 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14221 14309
imp 14310 89
imp 14217 14311
imp 14312 89
imp 1009 13855
imp 3761 14314
imp 13853 14315
imp 13829 14316
imp 14313 14317
all 14318
all 14319
all 14320
+ 3734 1
= 14322 1130
imp 14323 89
all 14324
imp 14325 89
imp 14326 1112
= 7116 3408
imp 14328 89
all 14329
imp 14330 89
+ 3726 112
= 14332 3937
s 11338
= 169 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 286
all 14339
all 14340
s 11346
* 14342 5
s 14343
= 912 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 435
= 17 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
imp 14357 89
imp 14341 14358
imp 14359 89
imp 14360 89
imp 247 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
= 633 14234
imp 14370 89
all 14371
imp 14372 89
+ 14239 127
= 17 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14373 14379
imp 14380 89
imp 14381 89
imp 14231 14382
imp 14383 89
imp 14384 89
imp 247 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 1200
imp 14394 89
imp 14395 89
imp 14369 14396
imp 14397 89
imp 14398 89
imp 14333 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14331 14413
imp 14414 89
imp 14327 14415
imp 14416 89
imp 3972 1453
imp 13919 14418
imp 13895 14419
imp 14417 14420
all 14421
all 14422
all 14423
all 14424
+ 3945 1
= 14426 583
imp 14427 89
all 14428
imp 14429 89
imp 14430 1112
= 1114 3565
imp 14432 89
all 14433
imp 14434 89
= 1119 7024
v n23
s 14437
= 169 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 286
all 14443
all 14444
s 14224
* 14446 5
s 14447
= 912 14448
imp 14449 89
all 14450
imp 14451 89
* 1 14448
+ 14453 435
= 17 14454
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 14452 14459
imp 14460 89
imp 14461 89
imp 14445 14462
imp 14463 89
imp 14464 89
imp 247 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 1203
imp 14474 89
imp 14475 89
imp 14436 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14435 14490
imp 14491 89
imp 14431 14492
imp 14493 89
= 1043 3408
imp 14033 1454
imp 14495 14496
imp 14494 14497
all 14498
all 14499
all 14500
all 14501
all 14502
spec 1463 913 3680
spec 14503 948 14504
spec 14425 435 14505
spec 14321 127 14506
spec 14210 13336 14507
spec 14099 13339 14508
spec 13986 5 14509
mp 13883 14510 3680
= 13950 1
s 12907
+ 761 435
s 14514
= 14515 193
refl 14513
law 14517
subst 14516 12907 761 3680 14518
+ 127 590
+ 51 14520
= 1 14515
= 14515 1
+ 14520 51
+ 435 761
+ 14525 51
= 14526 1
+ 127 7330
spec 5567 590 5573
+ 127 2886
+ 435 2413
= 14531 2148
refl 14530
law 14533
subst 14532 2886 7330 13572 14534
+ 14525 1
+ 435 3823
= 14536 14537
+ 583 5
+ 14539 1
= 14540 5568
all 14541
spec 23 127 3680
spec 14542 590 14543
spec 14538 51 14544
subst 14527 14530 14528 14535 14545
subst 14527 14528 14521 14529 14546
s 14520
= 1 14526
+ 14520 0
s 14550
+ 14525 0
s 14552
= 14553 193
add0 14520
law 14555
refl 14551
law 14557
subst 14554 14550 14520 14556 14558
addS 14520 0
law 14560
subst 14527 14551 14548 14559 14561
refl 14524
law 14563
subst 14549 14524 14548 14562 14564
spec 13570 127 13571
subst 14516 12907 14520 14566 14518
subst 14523 14548 14524 14565 14567
subst 14523 14524 14521 14547 14568
subst 14522 14513 14521 14569 14518
+ 7330 127
+ 13543 435
= 14572 1
+ 51 12907
+ 51 14514
= 14575 302
refl 14574
law 14577
subst 14576 12907 14520 14566 14578
+ 13543 1
+ 51 3823
= 14580 14581
spec 9835 590 9836
spec 14582 127 14583
subst 14573 14574 14521 14579 14584
= 13950 5558
refl 13816
law 14587
subst 14586 948 7330 13589 14588
subst 14512 14571 14521 14585 14589
subst 14512 14521 14513 14570 14590
subst 14512 14513 913 14519 14591
mp 13817 14511 14592
= 3254 1488
imp 14594 89
all 14595
imp 14596 89
+ 1493 583
= 17 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14605 89
imp 1485 14606
imp 14607 89
imp 14608 89
imp 247 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
= 736 1169
imp 14618 89
all 14619
imp 14620 89
+ 1174 112
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 89
imp 1165 14630
imp 14631 89
imp 14632 89
imp 247 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
* 1167 112
s 14642
+ 14643 1
= 14644 3418
imp 14645 89
all 14646
imp 14647 89
+ 3423 14642
= 17 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14648 14654
imp 14655 89
imp 14656 89
imp 3415 14657
imp 14658 89
imp 14659 89
imp 247 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14641 14668
spec 884 761 3680
spec 14669 112 14670
mp 14617 14671 3680
mp 13815 14593 14672
= 736 1488
imp 14674 89
all 14675
imp 14676 89
+ 1493 112
= 17 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14677 14683
imp 14684 89
imp 14685 89
imp 1485 14686
imp 14687 89
imp 14688 89
imp 247 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
* 1486 112
s 14698
+ 14699 1
= 14700 1670
imp 14701 89
all 14702
imp 14703 89
+ 1675 14698
= 17 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14704 14710
imp 14711 89
imp 14712 89
imp 1667 14713
imp 14714 89
imp 14715 89
imp 247 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14697 14724
spec 884 590 3680
spec 14725 17 14726
mp 1806 14727 3680
mp 13788 14673 14728
mp 975 14729 3680
subst 13761 13341 13336 14730 13757
subst 13338 13341 13333 13760 14731
* 1053 1
= 13334 14733
= 12907 761
imp 6356 13889
imp 3863 13925
imp 14737 89
imp 14738 89
imp 6386 14739
imp 14740 89
imp 14741 89
imp 6362 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 6361 14756
imp 14757 89
imp 14736 14758
imp 14759 89
imp 6818 13992
imp 4074 14039
imp 14762 89
imp 14763 89
imp 6469 14764
imp 14765 89
imp 14766 89
imp 6824 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 6823 14781
imp 14782 89
imp 14761 14783
imp 14784 89
= 14514 794
= 1107 1169
imp 14787 89
all 14788
imp 14789 89
+ 1174 590
= 17 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14790 14796
imp 14797 89
imp 14798 89
imp 1165 14799
imp 14800 89
imp 14801 89
imp 247 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
* 324 590
= 14811 127
imp 13257 14812
imp 14617 14813
imp 14810 14814
imp 14786 14815
imp 14785 14816
imp 6894 14105
imp 6961 14177
imp 14819 89
imp 14820 89
imp 6937 14821
imp 14822 89
imp 14823 89
imp 6902 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 6900 14838
imp 14839 89
imp 14818 14840
imp 14841 89
+ 794 583
= 14843 904
= 3718 1132
imp 14845 89
all 14846
imp 14847 89
+ 1137 761
= 17 14849
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 14848 14854
imp 14855 89
imp 14856 89
imp 1128 14857
imp 14858 89
imp 14859 89
imp 247 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
= 1195 435
imp 8479 14869
imp 1194 14870
imp 14868 14871
imp 14844 14872
imp 14842 14873
all 14874
imp 7007 14216
imp 7075 14289
imp 14877 89
imp 14878 89
imp 7051 14879
imp 14880 89
imp 14881 89
imp 7015 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 7013 14896
imp 14897 89
imp 14876 14898
imp 14899 89
+ 904 590
= 14901 1045
imp 10454 13855
imp 2708 14903
imp 6316 14904
imp 14902 14905
imp 14900 14906
all 14907
all 14908
= 904 0
imp 11254 14910
* 59 1158
= 14912 17
imp 14913 89
imp 1009 14914
imp 14915 89
imp 14916 89
imp 11286 14917
imp 14918 89
imp 14919 89
imp 7162 14920
imp 14921 89
imp 14922 89
imp 11262 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 11260 14937
imp 14938 89
imp 14911 14939
imp 14940 89
imp 1009 13921
imp 3863 14942
imp 6386 14943
imp 6362 14944
imp 14941 14945
all 14946
all 14947
all 14948
= 11327 1129
imp 14950 89
all 14951
imp 14952 89
imp 14953 1112
+ 1129 1
= 14955 1158
imp 14956 89
all 14957
imp 14958 89
+ 3725 112
= 14960 3936
= 633 7137
imp 14962 89
all 14963
imp 14964 89
+ 7142 127
= 17 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
imp 14973 89
imp 7134 14974
imp 14975 89
imp 14976 89
imp 247 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 1200
imp 14986 89
imp 14987 89
imp 11373 14988
imp 14989 89
imp 14990 89
imp 14961 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 14959 15005
imp 15006 89
imp 14954 15007
imp 15008 89
imp 4074 1453
imp 6469 15010
imp 6824 15011
imp 15009 15012
all 15013
all 15014
all 15015
all 15016
+ 3565 1
= 15018 583
imp 15019 89
all 15020
imp 15021 89
imp 15022 1112
= 1114 1121
imp 15024 89
all 15025
imp 15026 89
= 1119 6435
= 169 14437
imp 15029 89
all 15030
imp 15031 89
imp 15032 286
all 15033
all 15034
* 14224 5
s 15036
= 912 15037
imp 15038 89
all 15039
imp 15040 89
* 1 15037
+ 15042 435
= 17 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15041 15048
imp 15049 89
imp 15050 89
imp 15035 15051
imp 15052 89
imp 15053 89
imp 247 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 1203
imp 15063 89
imp 15064 89
imp 15028 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15027 15079
imp 15080 89
imp 15023 15081
imp 15082 89
= 1043 1158
imp 6937 1454
imp 15084 15085
imp 15083 15086
all 15087
all 15088
all 15089
all 15090
all 15091
spec 1463 761 3680
spec 15092 590 15093
spec 15017 583 15094
spec 14949 127 15095
spec 14909 112 15096
spec 14875 17 15097
spec 14817 5 15098
mp 14760 15099 3680
mp 14735 15100 3680
mp 14617 15101 3680
mp 1806 15102 3680
mp 975 15103 3680
refl 13332
law 15105
subst 14734 7279 112 15104 15106
subst 13335 13336 13333 14732 15107
* 17 13355
* 5 15109
+ 7246 15110
= 1 13334
* 13543 7246
+ 51 794
* 17 12011
* 15114 15115
= 15116 1
* 51 7246
* 761 7246
+ 15118 15119
* 51 15115
* 794 15115
+ 15121 15122
= 15123 1
+ 7246 15119
+ 15115 15122
+ 15115 1
= 15126 15127
= 15122 1
* 761 7245
* 5 15130
* 794 12011
* 17 15132
= 15133 70
= 15132 1
* 17 13624
* 794 590
* 112 15137
= 15138 324
* 794 1
* 1 794
= 15140 15141
spec 66 761 3680
spec 15142 583 15143
refl 15136
law 15145
subst 15139 13624 13355 15144 15146
* 13452 583
* 112 794
* 15149 1
* 112 15140
= 15150 15151
spec 7298 761 7299
spec 15152 583 15153
* 13459 583
* 794 112
* 15156 590
= 15157 7281
spec 15142 17 15143
refl 15155
law 15160
subst 15158 13459 13452 15159 15161
= 1 15157
* 15156 1
* 794 324
= 15164 15165
* 904 5
* 15167 1
* 904 59
= 15168 15169
all 15170
spec 86 761 3680
spec 15171 17 15172
spec 15166 583 15173
subst 15163 15155 15130 15174 15161
subst 15135 15155 15148 15162 15175
subst 15135 15148 15136 15154 15176
subst 15135 15136 15109 15147 15177
refl 15131
law 15179
subst 15134 15130 15109 15178 15180
* 5 761
* 15182 7245
* 17 794
* 15184 1
* 17 15140
= 15185 15186
spec 7275 761 7276
spec 15187 7245 15188
* 7412 7245
* 794 17
* 15191 12011
* 1 12011
= 15192 15193
spec 15142 5 15143
refl 15190
law 15196
subst 15194 7412 15182 15195 15197
= 1 15192
* 15191 1
* 794 70
= 15200 15201
spec 15171 5 15172
spec 15202 7245 15203
subst 15199 15190 15119 15204 15197
subst 15129 15190 15183 15198 15205
subst 15129 15183 15131 15189 15206
subst 15129 15131 15110 15181 15207
refl 15125
law 15209
subst 15128 15119 15110 15208 15210
+ 1 15122
= 15123 15212
spec 56 7246 3680
refl 15120
law 15215
subst 15213 15118 7246 15214 15216
subst 15124 15125 15111 15211 15217
* 15114 1
+ 55 15140
= 15219 15220
spec 4841 761 4842
spec 15221 7246 15222
subst 15117 15120 15111 15218 15223
* 13543 7279
* 15114 7280
= 15226 15219
= 7280 1
subst 15228 7268 7246 7278 7289
refl 15225
law 15230
subst 15227 7279 7246 15229 15231
* 1 7280
= 13334 15233
= 1053 1
+ 1 794
= 4034 15236
spec 15 761 3680
spec 15237 51 15238
= 1 2453
= 2453 1
+ 794 0
s 15242
= 15243 193
add0 761
law 15245
refl 13576
law 15247
subst 15244 13575 761 15246 15248
addS 761 0
law 15250
subst 15241 13576 913 15249 15251
refl 2413
law 15253
subst 15240 2413 913 15252 15254
subst 15235 2413 13543 15239 15255
subst 15234 913 13543 15256 15106
subst 13335 15225 15113 15232 15257
subst 13335 15113 15111 15224 15258
subst 15112 13332 15111 15259 15106
* 13356 4830
* 590 794
+ 590 15262
* 15263 7263
= 15264 1
* 13355 4830
+ 7372 15266
* 15262 7263
+ 7375 15268
= 15269 1
+ 7246 15266
+ 15115 15268
= 15272 15127
= 15268 1
* 5 13452
* 583 15275
* 17 15149
* 590 15277
= 15278 1
* 583 13452
* 5 15280
* 590 15149
* 17 15282
= 15283 70
= 15282 1
* 7245 761
spec 12034 761 12035
* 7382 761
* 7384 794
= 15289 15141
refl 15288
law 15291
subst 15290 7382 7245 7389 15292
= 1 15289
* 7384 1
* 590 324
= 15295 15296
spec 7416 17 7417
spec 15297 761 15298
subst 15294 15288 15280 15299 15292
subst 15285 15288 15286 15293 15300
subst 15285 15286 15109 15287 15301
refl 15281
law 15303
subst 15284 15280 15109 15302 15304
* 7250 13452
spec 7396 13452 7397
* 7399 13452
* 7401 15149
* 1 15149
= 15309 15310
refl 15308
law 15312
subst 15311 7399 7250 7404 15313
= 1 15309
spec 7411 13452 7418
subst 15315 15308 15276 15316 15313
subst 15279 15308 15306 15314 15317
subst 15279 15306 15281 15307 15318
subst 15279 15281 15110 15305 15319
* 761 4830
* 583 15321
* 794 7263
* 590 15323
= 15324 4705
= 15323 1
* 5 13459
* 17 15156
= 15328 70
refl 15327
law 15330
subst 15329 13459 13452 15159 15331
* 15182 17
spec 15187 17 15188
* 7412 17
* 15191 112
= 15336 7283
refl 15335
law 15338
subst 15337 7412 15182 15195 15339
= 1 15336
spec 15202 17 15203
subst 15341 15335 15321 15342 15339
subst 15326 15335 15333 15340 15343
subst 15326 15333 15327 15334 15344
subst 15326 15327 15275 15332 15345
refl 15322
law 15347
subst 15325 15321 15275 15346 15348
* 15262 1
* 590 15140
= 15350 15351
spec 7416 761 7417
spec 15352 4830 15353
subst 15274 15322 15276 15349 15354
subst 15274 15276 15110 15320 15355
refl 15271
law 15357
subst 15273 15266 15110 15356 15358
+ 1 15268
= 15269 15360
refl 15267
law 15362
subst 15361 7372 7246 7423 15363
subst 15270 15271 15111 15359 15364
* 15263 1
+ 4705 15350
= 15366 15367
+ 761 5
* 15369 1
+ 13444 59
= 15370 15371
all 15372
spec 80 583 3680
spec 15373 13355 15374
spec 15368 4830 15375
subst 15265 15267 15111 15365 15376
* 13356 69
* 15263 419
= 15379 15366
refl 15378
law 15381
subst 15380 69 4830 7286 15382
= 13330 7446
= 13311 1
* 13543 583
* 15114 590
= 15387 1
* 51 583
+ 15389 13624
* 51 590
+ 15391 15137
= 15392 1
+ 583 13624
+ 590 15137
= 15395 2678
refl 15394
law 15397
subst 15396 13624 13355 15144 15398
+ 1 15137
= 15392 15400
spec 56 583 3680
refl 15390
law 15403
subst 15401 15389 583 15402 15404
subst 15393 15394 13356 15399 15405
spec 15221 583 15222
subst 15388 15390 13356 15406 15407
= 13311 7281
refl 13305
law 15410
subst 15409 913 13543 15256 15411
subst 15385 15386 13356 15408 15412
* 13305 69
refl 15414
law 15415
subst 15384 13305 13356 15413 15416
subst 13331 15378 15261 15383 15417
subst 13331 15261 15111 15377 15418
subst 13331 15111 13332 15260 15419
subst 13331 13332 13333 15108 15420
subst 13329 69 193 3680 15421
mp 13310 13326 15422
mp 13307 3680 15423
intro 15424
gen 15425
mp 13269 13304 15426
intro 15427
dne 15428
mp 13266 3680 15429
intro 15430
gen 15431
mp 6597 6598 15432
intro 15433
dne 15434
mp 13263 3680 15435
intro 15436
gen 15437
mp 13259 13260 15438
intro 15439
dne 15440
mp 13261 3680 15441
intro 15442
gen 15443
mp 13259 13260 15444
intro 15445
dne 15446
mp 13233 3680 15447
intro 15448
gen 15449
mp 1779 13232 15450
intro 15451
dne 15452
mp 2322 3680 15453
intro 15454
= 642 2395
imp 2289 191
imp 1470 15457
= 3254 17
imp 15459 89
all 15460
imp 15461 89
imp 15462 191
= 25 583
imp 15464 89
all 15465
imp 15466 89
= 1043 794
imp 3288 1745
imp 15469 89
imp 15470 89
imp 15468 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15467 15485
imp 15486 89
imp 15463 15487
imp 15488 89
imp 15489 191
imp 15462 15490
all 15491
spec 1770 112 3680
spec 15492 17 15493
spec 15458 5 15494
mp 1775 15495 3680
mp 1854 15496 3680
subst 10404 5 0 15497 10464
* 632 0
= 15499 8596
imp 8595 191
imp 1658 15501
= 8623 17
imp 15503 89
all 15504
imp 15505 89
imp 15506 191
= 25 844
imp 15508 89
all 15509
imp 15510 89
= 1043 1053
imp 8657 1745
imp 15513 89
imp 15514 89
imp 15512 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15511 15529
imp 15530 89
imp 15507 15531
imp 15532 89
imp 15533 191
imp 15506 15534
all 15535
spec 1770 369 3680
spec 15536 168 15537
spec 15502 1 15538
= 1654 6
imp 15540 89
all 15541
imp 15542 89
imp 6549 15543
spec 175 369 3680
spec 15544 17 15545
mp 1775 15546 3680
mp 1987 15539 15547
mp 2319 15548 3680
subst 4200 1 0 15549 4778
= 15499 1
* 0 168
= 1 13204
= 13204 1
* 0 6176
spec 49 6176 3680
= 13204 48
refl 15552
law 15558
subst 15557 168 6176 6217 15559
subst 15554 15555 0 15556 15560
subst 15553 15552 0 15561 15559
* 4748 0
mul0 4748
law 15564
= 15499 6244
* 369 0
refl 15567
law 15568
subst 15566 369 4748 4772 15569
subst 15551 15563 0 15565 15570
subst 15551 0 15552 15562 15571
subst 15500 0 1 15550 15572
subst 15456 0 5 15498 15573
mp 2322 3680 15574
intro 15575
mp 13227 15455 15576
intro 15577
dne 15578
intro 15579
intro 15580
gen 15581
gen 15582
gen 15583
gen 15584
mp 2328 13226 15585
intro 15586
imp 1111 2329
imp 1194 2336
imp 15589 89
imp 15590 89
imp 1157 15591
imp 15592 89
imp 15593 89
imp 1120 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 1118 15608
imp 15609 89
imp 15588 15610
imp 15611 89
imp 6337 104
imp 11186 15613
imp 6407 104
imp 7576 15615
all 15616
imp 7642 191
imp 6469 1858
imp 15619 89
imp 15620 89
imp 7648 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 7647 15635
imp 15636 89
imp 15618 15637
imp 15638 89
imp 15639 104
imp 7669 15640
all 15641
all 15642
spec 1884 583 3680
spec 15643 435 15644
spec 15617 1 15645
spec 15614 17 15646
mp 2251 15647 3680
mp 15612 15648 3680
subst 4200 1 17 15649 4778
subst 10466 17 1 15650 10578
subst 10403 112 5 10465 15651
subst 6762 59 419 15652 3680
intro 15653
mp 2254 3680 10585
intro 15655
dne 15656
mp 2252 15654 15657
intro 15658
mp 2251 3680 3680
intro 15660
intro 15661
mp 2254 3680 15662
intro 15663
dne 15664
mp 2251 15659 15665
intro 15666
mp 2255 3680 3680
intro 15668
intro 15669
mp 2257 3680 15670
intro 15671
dne 15672
mp 2255 15667 15673
intro 15674
mp 2257 3680 10609
intro 15676
dne 15677
mp 1104 15675 15678
intro 15679
mp 2258 15680 3680
mp 10401 3680 15681
intro 15682
gen 15683
mp 2260 3680 15684
intro 15685
dne 15686
mp 10400 3680 15687
intro 15688
gen 15689
mp 2263 3680 15690
intro 15691
dne 15692
intro 15693
intro 15694
intro 15695
gen 15696
gen 15697
gen 15698
gen 15699
gen 15700
mp 2297 15587 15701
intro 15702
spec 888 1 3680
imp 3495 89
all 15705
imp 15706 89
imp 2649 89
all 15708
= 302 1781
imp 15710 89
all 15711
imp 15712 89
+ 435 17
= 302 15714
imp 15713 15715
+ 1781 1
= 15717 51
imp 15718 89
all 15719
imp 15720 89
imp 15721 191
imp 15722 89
imp 15716 15723
imp 15724 89
imp 15725 2092
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
spec 2101 17 3680
spec 15733 5 15734
imp 2738 2210
imp 15736 89
imp 15737 89
imp 1104 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
= 419 59
imp 15750 89
imp 2810 15751
imp 15752 89
imp 15753 89
imp 975 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
spec 15747 59 3680
= 912 984
imp 15764 89
all 15765
imp 15766 89
+ 989 435
= 17 15768
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 15767 15773
imp 15774 89
imp 15775 89
imp 982 15776
imp 15777 89
imp 15778 89
imp 247 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
= 69 70
imp 15788 89
imp 2208 15789
imp 15790 89
imp 15791 89
imp 15787 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
spec 15760 5 3680
= 59 59
imp 15799 89
imp 2649 15800
imp 15801 89
imp 15802 89
imp 1447 15803
imp 15804 89
spec 15795 1 3680
mp 1447 3680 3680
mp 2649 3680 3680
mp 15799 15808 13300
intro 15809
mp 15802 15807 15810
intro 15811
mp 15805 15806 15812
intro 15813
mp 15797 15798 15814
intro 15815
mp 15762 15763 15816
intro 15817
mp 15749 3680 15818
intro 15819
gen 15820
mp 15709 15735 15821
intro 15822
dne 15823
mp 15707 3680 15824
intro 15825
gen 15826
mp 887 15704 15827
intro 15828
dne 15829
gen 15830
gen 15831
mp 2226 15703 15832
intro 15833
imp 2058 89
all 15835
imp 15836 89
= 302 18
imp 15837 15838
+ 2057 1
= 15840 51
imp 15841 89
all 15842
imp 15843 89
imp 15844 191
imp 15845 89
imp 15839 15846
imp 15847 89
imp 15848 89
all 15849
= 25 902
imp 15851 89
all 15852
imp 15853 89
= 8 2057
imp 15854 15855
= 2060 17
imp 15857 89
all 15858
imp 15859 89
imp 15860 191
imp 15861 89
imp 15856 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
spec 898 8 3680
spec 15867 51 15868
imp 15709 89
imp 811 191
= 1781 435
imp 940 1858
imp 15873 89
imp 15874 89
imp 15872 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 117 15889
imp 15890 89
imp 15871 15891
imp 15892 89
imp 15893 89
all 15894
spec 2051 1 3680
spec 2050 5 15896
imp 2208 89
all 15898
imp 15899 89
spec 15898 1 3680
= 4821 2057
imp 2056 15902
imp 2064 1471
imp 15904 89
imp 15903 15905
imp 15906 89
imp 15907 15894
imp 15908 89
spec 2647 5 3680
mp 15907 3680 3680
mp 15893 15911 3680
intro 15912
mp 15909 15910 15913
intro 15914
mp 2649 15901 15915
intro 15916
mp 15900 3680 15917
intro 15918
gen 15919
mp 15895 15897 15920
intro 15921
dne 15922
mp 15870 3680 15923
intro 15924
gen 15925
mp 15850 15869 15926
intro 15927
dne 15928
gen 15929
gen 15930
mp 2102 15834 15931
intro 15932
s 369
+ 15934 1
= 15935 17
imp 15936 89
all 15937
imp 15938 89
imp 15939 191
= 25 369
imp 15941 89
all 15942
imp 15943 89
= 1043 844
= 912 1933
imp 15946 89
all 15947
imp 15948 89
+ 1938 435
= 17 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15949 15955
imp 15956 89
imp 15957 89
imp 1930 15958
imp 15959 89
imp 15960 89
imp 247 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 1745
imp 15970 89
imp 15971 89
imp 15945 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15944 15986
imp 15987 89
imp 15940 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
all 15993
imp 2051 15994
all 15995
imp 311 191
= 25 0
imp 15998 89
all 15999
imp 16000 89
= 1043 0
= 912 234
imp 16003 89
all 16004
imp 16005 89
+ 239 435
= 17 16007
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 16006 16012
imp 16013 89
imp 16014 89
imp 289 16015
imp 16016 89
imp 16017 89
imp 247 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 1745
imp 16027 89
imp 16028 89
imp 16002 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16001 16043
imp 16044 89
imp 15997 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
all 16050
ind 2051
imp 315 900
imp 216 89
all 16054
imp 16055 89
imp 16026 1018
imp 16057 89
imp 16058 89
imp 5358 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16056 16073
imp 16074 89
imp 16053 16075
imp 16076 89
spec 16048 0 3680
imp 315 16077
spec 1041 0 3680
spec 16079 1 16080
imp 13275 315
imp 97 16082
spec 210 0 3680
spec 16083 1 16084
spec 97 1 3680
mp 97 16085 16086
refl 0
law 16088
subst 191 0 1 3680 16089
mp 191 3680 16090
intro 16091
mp 13275 16087 16092
mp 315 16081 16093
mp 16077 16078 16094
intro 16095
mp 16050 3680 16096
intro 16097
imp 315 1241
imp 16026 1890
imp 16100 89
imp 16101 89
imp 5358 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16056 16116
imp 16117 89
imp 16099 16118
imp 16119 89
spec 16048 51 3680
subst 4200 1 0 3680 4778
spec 1322 0 3680
subst 16120 0 1 16122 16123
mp 16120 16121 16124
intro 16125
mp 16050 3680 16126
intro 16127
mp 192 16098 16128
intro 16129
dne 16130
gen 16131
mp 16051 16052 16132
spec 198 1 3680
mp 192 16134 3680
= 1983 112
imp 16136 89
all 16137
imp 16138 89
imp 16139 191
= 113 632
imp 16141 89
all 16142
imp 16143 89
= 1781 948
imp 2017 1858
imp 16146 89
imp 16147 89
imp 16145 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16144 16162
imp 16163 89
imp 16140 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
= 633 17
imp 16170 89
all 16171
imp 16172 89
imp 16173 191
= 25 127
imp 16175 89
all 16176
imp 16177 89
= 1043 590
imp 1806 1745
imp 16180 89
imp 16181 89
imp 16179 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16178 16196
imp 16197 89
imp 16174 16198
imp 16199 89
imp 16200 89
all 16201
= 912 17
imp 16203 89
all 16204
imp 16205 89
imp 16206 191
= 1043 761
imp 1513 1745
imp 16209 89
imp 16210 89
imp 16208 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 9863 16225
imp 16226 89
imp 16207 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
spec 16232 1 3680
= 1654 127
imp 16234 89
all 16235
imp 16236 89
imp 16237 191
= 128 634
imp 16239 89
all 16240
imp 16241 89
= 1477 913
imp 1695 2268
imp 16244 89
imp 16245 89
imp 16243 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16242 16260
imp 16261 89
imp 16238 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
= 912 369
imp 16268 89
all 16269
imp 16270 89
imp 16271 191
= 1922 761
imp 1513 1961
imp 16274 89
imp 16275 89
imp 16273 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 2827 16290
imp 16291 89
imp 16272 16292
imp 16293 89
imp 16294 89
all 16295
imp 15489 89
all 16297
imp 16298 89
spec 16299 6 3680
= 8623 435
imp 16301 89
all 16302
imp 16303 89
imp 16304 191
= 2148 844
imp 16306 89
all 16307
imp 16308 89
= 2153 1053
imp 8657 2836
imp 16311 89
imp 16312 89
imp 16310 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16309 16327
imp 16328 89
imp 16305 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16237 216
imp 1548 1702
imp 16336 89
imp 16337 89
imp 1695 16338
imp 16339 89
imp 16340 89
imp 16243 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16242 16355
imp 16356 89
imp 16335 16357
imp 16358 89
spec 16332 8 3680
= 8623 5
imp 16361 89
all 16362
imp 16363 89
imp 16364 12693
= 8 844
imp 16366 89
all 16367
imp 16368 89
= 902 1053
imp 975 12700
imp 16371 89
imp 16372 89
imp 8657 16373
imp 16374 89
imp 16375 89
imp 16370 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16369 16390
imp 16391 89
imp 16365 16392
imp 16393 89
subst 6781 112 168 3680 7241
= 912 112
imp 16396 89
all 16397
imp 16398 89
imp 16399 1471
= 113 435
imp 16401 89
all 16402
imp 16403 89
= 1781 761
imp 1513 1833
imp 16406 89
imp 16407 89
imp 16405 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16404 16422
imp 16423 89
imp 16400 16424
imp 16425 89
= 3254 127
imp 16427 89
all 16428
imp 16429 89
imp 16430 2329
= 128 583
imp 16432 89
all 16433
imp 16434 89
= 1477 794
imp 3288 2339
imp 16437 89
imp 16438 89
imp 16436 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16435 16453
imp 16454 89
imp 16431 16455
imp 16456 89
= 3254 632
imp 16458 89
all 16459
imp 16460 89
imp 16461 191
= 1588 794
imp 3288 1631
imp 16464 89
imp 16465 89
imp 16463 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 9918 16480
imp 16481 89
imp 16462 16482
imp 16483 89
= 8623 632
imp 16485 89
all 16486
imp 16487 89
imp 16488 15998
= 633 844
imp 16490 89
all 16491
imp 16492 89
= 1588 1053
* 59 11524
= 16495 17
imp 16496 89
imp 1009 16497
imp 16498 89
imp 16499 89
imp 1624 16500
imp 16501 89
imp 16502 89
imp 8657 16503
imp 16504 89
imp 16505 89
imp 16494 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16493 16520
imp 16521 89
imp 16489 16522
imp 16523 89
imp 16484 16524
imp 16457 16525
= 1107 435
imp 16527 89
all 16528
imp 16529 89
imp 16530 1471
= 2148 590
imp 16532 89
all 16533
imp 16534 89
= 2153 904
imp 1157 2181
imp 16537 89
imp 16538 89
imp 16536 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16535 16553
imp 16554 89
imp 16531 16555
imp 16556 89
= 1107 634
imp 16558 89
all 16559
imp 16560 89
imp 16561 191
= 5761 904
imp 1157 5825
imp 16564 89
imp 16565 89
imp 16563 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 9972 16580
imp 16581 89
imp 16562 16582
imp 16583 89
= 8711 634
imp 16585 89
all 16586
imp 16587 89
imp 16588 216
= 912 948
imp 16590 89
all 16591
imp 16592 89
= 5761 1521
imp 5822 1702
imp 16595 89
imp 16596 89
imp 8741 16597
imp 16598 89
imp 16599 89
imp 16594 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16593 16614
imp 16615 89
imp 16589 16616
imp 16617 89
imp 16584 16618
imp 16557 16619
all 16620
spec 13051 17 13052
spec 16621 5 16622
spec 16526 1 16623
mp 16426 16624 3680
mp 16294 16625 3680
subst 16394 168 112 16395 16626
mp 16359 16360 16627
intro 16628
mp 16334 3680 16629
intro 16630
gen 16631
mp 16296 16300 16632
intro 16633
dne 16634
mp 16267 3680 16635
intro 16636
gen 16637
mp 16202 16233 16638
intro 16639
dne 16640
mp 16169 3680 16641
intro 16642
gen 16643
mp 196 16135 16644
intro 16645
dne 16646
mp 15993 3680 16647
intro 16648
+ 270 1
= 16650 5
imp 16651 89
all 16652
imp 16653 89
imp 16654 1241
= 8 168
imp 16656 89
all 16657
imp 16658 89
= 902 634
= 912 3513
imp 16661 89
all 16662
imp 16663 89
+ 3518 435
= 17 16665
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
imp 16664 16670
imp 16671 89
imp 16672 89
imp 3510 16673
imp 16674 89
imp 16675 89
imp 247 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16684 1890
imp 16685 89
imp 16686 89
imp 16660 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16659 16701
imp 16702 89
imp 16655 16703
imp 16704 89
spec 15991 51 3680
= 15935 5
imp 16707 89
all 16708
imp 16709 89
imp 16710 1241
= 8 369
imp 16712 89
all 16713
imp 16714 89
= 902 844
imp 15969 1890
imp 16717 89
imp 16718 89
imp 16716 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16715 16733
imp 16734 89
imp 16711 16735
imp 16736 89
spec 1322 6 3680
subst 16737 0 1 16122 16738
mp 16705 16706 16739
intro 16740
mp 15993 3680 16741
intro 16742
mp 192 16649 16743
intro 16744
dne 16745
gen 16746
intro 16747
gen 16748
mp 15996 16133 16749
mp 2052 15933 16750
intro 16751
= 112 17
imp 16753 89
= 17 112
imp 16755 89
imp 4802 89
= 633 5
imp 16758 89
all 16759
imp 16760 89
imp 16757 16761
imp 706 16762
spec 210 17 3680
spec 16763 112 16764
mp 1780 16765 13232
subst 13157 17 112 3680 13169
mp 16753 3680 16767
intro 16768
mp 16756 16766 16769
+ 632 5
= 16771 435
imp 16772 12939
+ 634 17
= 16774 583
imp 16775 12997
all 16776
= 9784 590
= 12812 948
imp 16779 89
all 16780
imp 16781 89
imp 16782 216
= 1107 913
imp 16784 89
all 16785
imp 16786 89
= 3563 1486
imp 3600 1702
imp 16789 89
imp 16790 89
imp 12842 16791
imp 16792 89
imp 16793 89
imp 16788 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16787 16808
imp 16809 89
imp 16783 16810
imp 16811 89
imp 11565 16812
imp 11186 16813
imp 16778 16814
all 16815
all 16816
= 1465 761
= 3929 127
imp 16819 89
all 16820
imp 16821 89
imp 16822 1471
= 128 794
imp 16824 89
all 16825
imp 16826 89
= 1477 1166
imp 6386 1557
imp 16829 89
imp 16830 89
imp 16828 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16827 16845
imp 16846 89
imp 16823 16847
imp 16848 89
= 3929 632
imp 16850 89
all 16851
imp 16852 89
imp 16853 191
= 633 794
imp 16855 89
all 16856
imp 16857 89
= 1588 1166
imp 6386 1631
imp 16860 89
imp 16861 89
imp 16859 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16858 16876
imp 16877 89
imp 16854 16878
imp 16879 89
= 13818 632
imp 16881 89
all 16882
imp 16883 89
imp 16884 216
= 633 1053
imp 16886 89
all 16887
imp 16888 89
= 1588 1167
imp 13853 1705
imp 16891 89
imp 16892 89
imp 16890 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16889 16907
imp 16908 89
imp 16885 16909
imp 16910 89
imp 16880 16911
imp 16849 16912
imp 16818 16913
all 16914
all 16915
all 16916
spec 1733 127 3680
spec 16917 112 16918
spec 16817 1 16919
spec 16777 17 16920
spec 16773 5 16921
mp 1918 16922 3680
mp 2360 16923 3680
mp 2385 16924 3680
mp 12724 3680 16925
intro 16926
gen 16927
mp 1920 16770 16928
intro 16929
dne 16930
mp 2041 3680 16931
intro 16932
= 1 18
= 13 51
= 736 112
imp 16936 89
all 16937
imp 16938 89
imp 16939 1241
= 113 112
imp 16941 89
all 16942
imp 16943 89
= 1781 583
imp 1830 1298
imp 16946 89
imp 16947 89
imp 1080 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16944 16965
imp 16966 89
imp 16940 16967
imp 16968 89
imp 16939 1471
imp 1080 1833
imp 16971 89
imp 16972 89
imp 16945 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16944 16987
imp 16988 89
imp 16970 16989
imp 16990 89
= 633 127
imp 16992 89
all 16993
imp 16994 89
imp 16995 2329
= 128 127
imp 16997 89
all 16998
imp 16999 89
= 1477 590
imp 1806 2339
imp 17002 89
imp 17003 89
imp 17001 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17000 17018
imp 17019 89
imp 16996 17020
imp 17021 89
imp 16995 191
imp 1806 2268
imp 17024 89
imp 17025 89
imp 17001 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17000 17040
imp 17041 89
imp 17023 17042
imp 17043 89
imp 17044 5738
imp 17022 17045
= 912 435
imp 17047 89
all 17048
imp 17049 89
imp 17050 1471
= 2148 435
imp 17052 89
all 17053
imp 17054 89
= 2153 761
imp 1513 2181
imp 17057 89
imp 17058 89
imp 17056 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17055 17073
imp 17074 89
imp 17051 17075
imp 17076 89
imp 17050 191
imp 1513 2836
imp 17079 89
imp 17080 89
imp 17056 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17055 17095
imp 17096 89
imp 17078 17097
imp 17098 89
imp 17099 104
imp 17077 17100
all 17101
imp 6045 1471
= 113 583
imp 17104 89
all 17105
imp 17106 89
= 1781 794
imp 3288 1833
imp 17109 89
imp 17110 89
imp 17108 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17107 17125
imp 17126 89
imp 17103 17127
imp 17128 89
imp 6045 191
imp 3288 1858
imp 17131 89
imp 17132 89
imp 17108 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17107 17147
imp 17148 89
imp 17130 17149
imp 17150 89
imp 17151 104
imp 17129 17152
all 17153
all 17154
spec 1884 17 3680
spec 17155 17 17156
spec 17102 5 17157
spec 17046 51 17158
subst 2609 112 17 3680 3680
mp 16991 17159 17160
spec 1911 17 3680
mp 16969 17161 17162
subst 10404 5 51 17163 10464
= 302 51
imp 1652 191
imp 1582 17166
spec 15492 168 15493
spec 17167 1 17168
subst 6781 112 17 3680 7241
spec 92 168 3680
subst 6011 17 112 17170 17171
mp 1916 17169 17172
mp 1982 17173 3680
subst 4200 1 0 17174 4778
add0 51
law 17176
subst 17165 0 1 17175 17177
subst 16935 51 5 17164 17178
refl 8
law 17180
subst 16934 8 51 17179 17181
imp 6011 1241
= 1588 127
imp 1624 1298
imp 17185 89
imp 17186 89
imp 1268 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 16761 17204
imp 17205 89
imp 17183 17206
imp 17207 89
= 369 193
subst 17209 17 112 17170 8809
spec 1911 168 3680
subst 17208 168 369 17210 17211
subst 8595 51 8 17182 17212
mp 2041 3680 17213
intro 17214
mp 16754 16933 17215
intro 17216
dne 17217
mp 2041 3680 17218
intro 17219
= 13 0
= 2 0
= 113 369
imp 17223 89
all 17224
imp 17225 89
imp 706 6549
imp 1470 17227
imp 108 3405
imp 15462 17229
all 17230
spec 125 369 3680
spec 17231 17 17232
spec 17228 168 17233
mp 1775 17234 3680
spec 102 17 3680
mp 17226 17235 17236
mp 1916 17169 17237
mp 1982 17238 3680
subst 4200 1 0 17239 4778
add0 0
law 17241
subst 17222 0 1 17240 17242
subst 17221 0 5 15498 17243
subst 16934 8 0 17244 17181
imp 8776 900
imp 1695 1018
imp 17247 89
imp 17248 89
imp 8782 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 8781 17263
imp 17264 89
imp 17246 17265
imp 17266 89
imp 8776 17267
spec 1041 369 3680
spec 17268 168 17269
mp 1987 17270 15547
subst 8595 0 8 17245 17271
mp 2041 3680 17272
intro 17273
mp 13227 17220 17274
intro 17275
dne 17276
intro 17277
intro 17278
gen 17279
gen 17280
gen 17281
gen 17282
mp 2047 16752 17283
intro 17284
= 169 17
imp 17286 89
all 17287
imp 17288 89
imp 17289 1241
= 25 17
imp 17291 89
all 17292
imp 17293 89
= 1043 435
imp 1104 1298
imp 17296 89
imp 17297 89
imp 940 17298
imp 17299 89
imp 17300 89
imp 17295 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17294 17315
imp 17316 89
imp 17290 17317
imp 17318 89
* 52 51
= 17320 1
= 4861 5
= 6203 17
= 1293 5
imp 17324 16969
imp 1351 17325
imp 1447 17326
imp 1447 17327
imp 17323 17328
= 4758 112
imp 16995 1241
imp 1548 1298
imp 17332 89
imp 17333 89
imp 1806 17334
imp 17335 89
imp 17336 89
imp 17001 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17000 17351
imp 17352 89
imp 17331 17353
imp 17354 89
imp 1294 17355
imp 1351 17356
imp 2126 17357
imp 15787 17358
imp 17330 17359
all 17360
= 4760 127
imp 17050 1241
imp 2178 1298
imp 17364 89
imp 17365 89
imp 1513 17366
imp 17367 89
imp 17368 89
imp 17056 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17055 17383
imp 17384 89
imp 17363 17385
imp 17386 89
imp 1294 17387
imp 1351 17388
imp 975 17389
imp 1268 17390
imp 17362 17391
all 17392
all 17393
= 3254 583
imp 17395 89
all 17396
imp 17397 89
imp 17398 1241
= 1114 583
imp 17400 89
all 17401
imp 17402 89
= 1119 794
imp 1194 1298
imp 17405 89
imp 17406 89
imp 3288 17407
imp 17408 89
imp 17409 89
imp 17404 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17403 17424
imp 17425 89
imp 17399 17426
imp 17427 89
imp 1294 17428
imp 1009 17429
imp 1104 17430
imp 940 17431
imp 17295 17432
all 17433
all 17434
all 17435
= 1107 590
imp 17437 89
all 17438
imp 17439 89
imp 17440 1112
= 2678 590
imp 17442 89
all 17443
imp 17444 89
= 2683 904
imp 2708 1200
imp 17447 89
imp 17448 89
imp 1157 17449
imp 17450 89
imp 17451 89
imp 17446 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17445 17466
imp 17467 89
imp 17441 17468
imp 17469 89
imp 1106 17470
imp 1009 17471
imp 1830 17472
imp 1080 17473
imp 16945 17474
all 17475
all 17476
all 17477
all 17478
= 3718 583
imp 17480 89
all 17481
imp 17482 89
imp 17483 1112
= 1114 761
imp 17485 89
all 17486
imp 17487 89
= 1119 1045
imp 6316 1203
imp 17490 89
imp 17491 89
imp 17489 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17488 17506
imp 17507 89
imp 17484 17508
imp 17509 89
imp 1106 17510
imp 1009 17511
imp 1104 17512
imp 1806 17513
imp 16179 17514
all 17515
all 17516
all 17517
all 17518
all 17519
spec 1235 5 3680
spec 17520 5 17521
spec 17479 51 17522
spec 17436 0 17523
spec 17394 1 17524
spec 17361 1 17525
spec 17329 51 17526
add0 5
law 17528
mp 17322 17527 17529
mp 843 17530 3680
mp 843 17531 3680
mp 301 17532 3680
* 7333 51
= 17534 1
= 17534 52
refl 17320
law 17537
subst 17536 52 1 7761 17538
subst 17535 52 1 7761 17539
mp 17321 17533 17540
mp 17319 3680 17541
intro 17542
gen 17543
mp 887 15704 17544
intro 17545
dne 17546
gen 17547
mp 1912 17285 17548
intro 17549
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 17554 17555
* 590 193
= 17557 17554
= 590 583
imp 17558 17559
* 761 193
= 17561 221
= 761 5
imp 17562 17563
all 17564
spec 229 583 3680
spec 17565 435 17566
spec 17560 1 17567
= 4705 4634
* 590 419
= 17570 1
* 435 69
= 127 1
* 69 435
* 419 583
= 17575 1
* 583 419
= 1 17577
= 17577 1
= 17577 4634
refl 17572
law 17581
subst 17580 69 4830 7286 17582
subst 17579 13359 13345 13517 17583
subst 17578 17572 13345 17584 17582
= 17575 7840
refl 17574
law 17587
subst 17586 69 4830 7286 17588
subst 17576 13605 13345 13651 17589
subst 17576 13345 17572 17585 17590
= 1 17575
imp 6356 13823
imp 3863 13859
imp 17594 89
imp 17595 89
imp 6386 17596
imp 17597 89
imp 17598 89
imp 6362 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 6361 17613
imp 17614 89
imp 17593 17615
imp 17616 89
imp 6818 13889
imp 4074 13925
imp 17619 89
imp 17620 89
imp 6469 17621
imp 17622 89
imp 17623 89
imp 6824 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 6823 17638
imp 17639 89
imp 17618 17640
imp 17641 89
* 324 583
= 17643 127
imp 13257 17644
imp 14617 17645
imp 14810 17646
imp 14786 17647
imp 17642 17648
imp 6894 13992
imp 6961 14039
imp 17651 89
imp 17652 89
imp 6937 17653
imp 17654 89
imp 17655 89
imp 6902 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 6900 17670
imp 17671 89
imp 17650 17672
imp 17673 89
= 10468 435
imp 8479 17675
imp 1194 17676
imp 14868 17677
imp 14844 17678
imp 17674 17679
all 17680
imp 7007 14105
imp 7075 14177
imp 17683 89
imp 17684 89
imp 7051 17685
imp 17686 89
imp 17687 89
imp 7015 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 7013 17702
imp 17703 89
imp 17682 17704
imp 17705 89
imp 2708 14204
imp 6316 17707
imp 14902 17708
imp 17706 17709
all 17710
all 17711
imp 11254 14216
imp 11286 14289
imp 17714 89
imp 17715 89
imp 7162 17716
imp 17717 89
imp 17718 89
imp 11262 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 11260 17733
imp 17734 89
imp 17713 17735
imp 17736 89
imp 3863 14314
imp 6386 17738
imp 6362 17739
imp 17737 17740
all 17741
all 17742
all 17743
spec 15017 435 15094
spec 17744 127 17745
spec 17712 112 17746
spec 17681 17 17747
spec 17649 5 17748
mp 17617 17749 3680
mp 14735 17750 3680
mp 14617 17751 3680
mp 1806 17752 3680
mp 975 17753 3680
subst 17592 17574 112 17754 17588
subst 17573 17574 17572 17591 17755
subst 15228 112 17572 17756 15104
subst 7290 7279 7246 15229 7288
= 17570 4705
* 583 69
refl 17760
law 17761
subst 17759 69 4830 7286 17762
subst 17571 7372 7246 7423 17763
subst 17571 7246 7279 17758 17764
subst 17571 7279 17572 17757 17765
subst 17569 69 193 3680 17766
mp 17556 17568 17767
mp 17553 3680 17768
intro 17769
gen 17770
mp 13269 13304 17771
intro 17772
dne 17773
mp 17552 3680 17774
intro 17775
gen 17776
mp 6597 6598 17777
intro 17778
dne 17779
mp 17551 3680 17780
intro 17781
gen 17782
mp 13259 13260 17783
intro 17784
dne 17785
mp 16753 3680 17786
intro 17787
gen 17788
mp 13259 13260 17789
intro 17790
dne 17791
mp 37 3680 17792
intro 17793
gen 17794
mp 1779 13232 17795
intro 17796
dne 17797
mp 104 3680 17798
intro 17799
spec 15458 1 15494
mp 1775 17801 3680
mp 1879 17802 3680
subst 4200 1 0 17803 4778
subst 5738 0 1 17804 15497
mp 104 3680 17805
intro 17806
mp 13227 17800 17807
intro 17808
dne 17809
intro 17810
intro 17811
gen 17812
gen 17813
gen 17814
gen 17815
mp 1885 17550 17816
intro 17817
mp 1742 3680 3680
intro 17819
intro 17820
mp 1765 3680 17821
intro 17822
dne 17823
mp 1741 17824 3680
intro 17825
intro 17826
gen 17827
gen 17828
gen 17829
mp 1771 17818 17830
intro 17831
imp 1378 315
all 17833
imp 1736 17834
all 17835
imp 1351 315
all 17837
ind 1736
spec 1353 1 3680
mp 1351 17840 3680
subst 4200 1 51 17841 4778
spec 306 0 3680
subst 315 51 1 17842 17843
intro 17844
gen 17845
mp 17838 17839 17846
= 169 948
imp 17848 89
all 17849
imp 17850 89
imp 17851 286
all 17852
all 17853
* 1653 5
s 17855
= 736 17856
imp 17857 89
all 17858
imp 17859 89
* 1 17856
+ 17861 112
= 17 17862
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 17860 17867
imp 17868 89
imp 17869 89
imp 17854 17870
imp 17871 89
imp 17872 89
imp 247 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
= 5 374
imp 17882 89
imp 1009 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17881 17888
spec 1422 5 3680
spec 17889 1 17890
mp 1378 17891 3680
subst 10404 5 1413 3680 10464
= 302 369
imp 17894 89
all 17895
imp 17896 89
= 302 632
imp 17898 89
all 17899
imp 17900 89
= 302 639
imp 17902 89
all 17903
imp 17904 89
imp 315 17905
imp 17901 17906
spec 322 168 3680
spec 17907 1 17908
mp 17897 17909 6012
imp 1009 315
spec 17911 1 3680
mp 1412 17912 3680
mp 315 17910 17913
subst 315 1413 5 17893 17914
intro 17915
mp 1414 3680 3680
intro 17917
intro 17918
mp 1416 3680 17919
intro 17920
dne 17921
mp 1414 17916 17922
intro 17923
mp 1412 3680 3680
intro 17925
intro 17926
mp 1416 3680 17927
intro 17928
dne 17929
mp 1412 17924 17930
intro 17931
mp 1417 17932 3680
mp 311 3680 17933
intro 17934
gen 17935
mp 1419 17892 17936
intro 17937
dne 17938
intro 17939
gen 17940
intro 17941
gen 17942
mp 17836 17847 17943
mp 1737 17832 17944
intro 17945
imp 8627 12693
imp 5822 12700
imp 17948 89
imp 17949 89
imp 8657 17950
imp 17951 89
imp 17952 89
imp 8633 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 8632 17967
imp 17968 89
imp 17947 17969
imp 17970 89
imp 12753 4794
* 59 2661
= 17973 17
imp 17974 89
imp 1009 17975
imp 17976 89
imp 17977 89
imp 3443 17978
imp 17979 89
imp 17980 89
imp 8741 17981
imp 17982 89
imp 17983 89
imp 12759 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 12758 17998
imp 17999 89
imp 17972 18000
imp 18001 89
imp 16782 5358
* 59 2656
= 18004 17
imp 18005 89
imp 1009 18006
imp 18007 89
imp 18008 89
imp 3600 18009
imp 18010 89
imp 18011 89
imp 12842 18012
imp 18013 89
imp 18014 89
imp 16788 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 16787 18029
imp 18030 89
imp 18003 18031
imp 18032 89
* 634 1
* 983 18034
* 18035 902
= 18036 13339
s 13336
+ 18038 1
= 18039 3513
imp 18040 89
all 18041
imp 18042 89
+ 3518 13336
= 17 18044
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 18043 18049
imp 18050 89
imp 18051 89
imp 3510 18052
imp 18053 89
imp 18054 89
imp 247 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
s 13337
+ 18064 1
= 18065 1933
imp 18066 89
all 18067
imp 18068 89
+ 1938 13337
= 17 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18069 18075
imp 18076 89
imp 18077 89
imp 1930 18078
imp 18079 89
imp 18080 89
imp 247 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
+ 844 634
= 18090 948
+ 948 844
= 18092 913
= 736 1933
imp 18094 89
all 18095
imp 18096 89
+ 1938 112
= 17 18098
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18097 18103
imp 18104 89
imp 18105 89
imp 1930 18106
imp 18107 89
imp 18108 89
imp 247 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
* 13339 1
* 18118 1696
= 18119 13336
= 1696 0
imp 13822 18121
* 59 3803
= 18123 17
imp 18124 89
imp 1009 18125
imp 18126 89
imp 18127 89
imp 3761 18128
imp 18129 89
imp 18130 89
imp 13853 18131
imp 18132 89
imp 18133 89
imp 13829 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 13828 18148
imp 18149 89
imp 18122 18150
imp 18151 89
imp 18120 18152
imp 18117 18153
imp 13788 18154
imp 13815 18155
imp 18093 18156
+ 913 948
= 18158 1053
= 736 1599
imp 18160 89
all 18161
imp 18162 89
+ 1604 112
= 17 18164
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
imp 18163 18169
imp 18170 89
imp 18171 89
imp 1596 18172
imp 18173 89
imp 18174 89
imp 247 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
= 12695 13337
= 2127 0
imp 13888 18185
* 59 4014
= 18187 17
imp 18188 89
imp 1009 18189
imp 18190 89
imp 18191 89
imp 3972 18192
imp 18193 89
imp 18194 89
imp 13919 18195
imp 18196 89
imp 18197 89
imp 13895 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 13894 18212
imp 18213 89
imp 18186 18214
imp 18215 89
imp 18184 18216
imp 18183 18217
imp 5822 18218
imp 13978 18219
imp 18159 18220
all 18221
+ 1053 913
= 18223 1521
= 736 1670
imp 18225 89
all 18226
imp 18227 89
+ 1675 112
= 17 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 18236 89
imp 1667 18237
imp 18238 89
imp 18239 89
imp 247 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
= 2661 0
imp 13991 18249
* 59 5273
= 18251 17
imp 18252 89
imp 1009 18253
imp 18254 89
imp 18255 89
imp 11773 18256
imp 18257 89
imp 18258 89
imp 14033 18259
imp 18260 89
imp 18261 89
imp 13998 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 13997 18276
imp 18277 89
imp 18250 18278
imp 18279 89
imp 17974 18280
imp 18248 18281
imp 3443 18282
imp 8741 18283
imp 18224 18284
all 18285
all 18286
= 2656 0
imp 14104 18288
* 59 5770
= 18290 17
imp 18291 89
imp 1009 18292
imp 18293 89
imp 18294 89
imp 14171 18295
imp 18296 89
imp 18297 89
imp 14147 18298
imp 18299 89
imp 18300 89
imp 14112 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 14110 18315
imp 18316 89
imp 18289 18317
imp 18318 89
imp 18005 18319
imp 1009 18320
imp 3600 18321
imp 12842 18322
imp 16788 18323
all 18324
all 18325
all 18326
imp 14215 1112
imp 14283 1200
imp 18329 89
imp 18330 89
imp 14259 18331
imp 18332 89
imp 18333 89
imp 14223 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 14221 18348
imp 18349 89
imp 18328 18350
imp 18351 89
imp 1106 18352
imp 1009 18353
imp 3761 18354
imp 13853 18355
imp 13829 18356
all 18357
all 18358
all 18359
all 18360
= 1043 1130
= 14322 583
imp 18363 89
all 18364
imp 18365 89
imp 18366 1112
= 1114 3408
imp 18368 89
all 18369
imp 18370 89
= 1119 3937
imp 14369 1203
imp 18373 89
imp 18374 89
imp 18372 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18371 18389
imp 18390 89
imp 18367 18391
imp 18392 89
imp 1106 18393
imp 1009 18394
imp 1104 18395
imp 13919 18396
imp 18362 18397
all 18398
all 18399
all 18400
all 18401
all 18402
spec 1235 948 3680
spec 18403 844 18404
spec 18361 902 18405
spec 18327 634 18406
spec 18287 13339 18407
spec 18222 983 18408
spec 18157 18034 18409
= 18092 1
s 2989
s 2984
= 18413 193
refl 18412
law 18415
subst 18414 2989 590 3680 18416
+ 435 583
+ 51 18418
+ 51 18419
= 1 18413
= 18413 1
+ 18419 51
+ 583 590
+ 51 18424
+ 18425 51
= 18426 1
+ 18418 51
+ 51 18428
+ 18424 51
+ 51 18430
= 18431 302
= 18430 1
+ 435 7328
+ 583 302
+ 51 1114
= 18435 18436
+ 590 8
+ 5 2678
= 18438 18439
all 18440
spec 34 435 3680
spec 18441 51 18442
spec 18437 583 18443
+ 435 2442
+ 583 2886
= 18446 1114
refl 18445
law 18448
subst 18447 2442 7328 7358 18449
+ 18424 1
+ 583 2678
= 18451 18452
+ 13525 1
= 18454 18438
all 18455
spec 23 435 3680
spec 18456 583 18457
spec 18453 51 18458
subst 18433 18445 18434 18450 18459
subst 18433 18434 18419 18444 18460
refl 18429
law 18462
subst 18432 18428 18419 18461 18463
+ 18425 1
+ 51 18451
= 18465 18466
spec 9835 18418 9836
spec 18467 51 18468
subst 18427 18429 18420 18464 18469
s 18419
= 1 18426
+ 18419 0
s 18473
+ 18425 0
s 18475
= 18476 193
add0 18419
law 18478
refl 18474
law 18480
subst 18477 18473 18419 18479 18481
addS 18419 0
law 18483
subst 18427 18474 18471 18482 18484
refl 18423
law 18486
subst 18472 18423 18471 18485 18487
= 2984 1
+ 7328 435
+ 7330 583
= 18491 1
+ 51 2127
+ 51 2661
= 18494 302
spec 7356 435 7357
refl 18493
law 18497
subst 18495 2127 18418 18496 18498
+ 7330 1
+ 51 2678
= 18500 18501
spec 9835 583 9836
spec 18502 435 18503
subst 18492 18493 18419 18499 18504
= 2984 7773
refl 2989
law 18507
subst 18506 844 7328 11934 18508
subst 18489 18490 18419 18505 18509
subst 18414 2989 18419 18510 18416
subst 18422 18471 18423 18488 18511
subst 18422 18423 18420 18470 18512
subst 18421 18412 18420 18513 18416
+ 7328 7755
+ 7330 7328
= 18516 1
+ 583 7755
+ 51 18518
+ 590 7328
+ 51 18520
= 18521 302
= 18520 1
+ 590 302
= 18524 18501
+ 761 8
+ 5 3823
= 18526 18527
all 18528
spec 34 583 3680
spec 18529 51 18530
spec 18525 435 18531
subst 18523 18493 18419 18499 18532
refl 18519
law 18534
subst 18522 18518 18419 18533 18535
spec 18502 7755 18503
subst 18517 18519 18420 18536 18537
+ 7328 634
+ 7330 844
= 18540 18500
refl 18539
law 18542
subst 18541 634 7755 7802 18543
+ 1 844
= 18092 18545
refl 18090
law 18547
subst 18546 844 7328 11934 18548
subst 18411 18539 18515 18544 18549
subst 18411 18515 18420 18538 18550
subst 18411 18420 18412 18514 18551
subst 18411 18412 948 18417 18552
mp 18091 18410 18553
mp 13788 18554 14728
spec 12443 5 12444
mp 1830 18556 3680
mp 18089 18555 18557
spec 8507 1 8508
mp 13257 18559 3680
mp 18063 18558 18560
* 13339 983
* 18562 1696
= 18563 1
* 5 18034
* 18565 127
* 844 18566
* 983 1
* 18568 112
* 634 18569
+ 18567 18570
* 17 983
* 18572 435
* 948 18573
* 13340 127
* 844 18575
+ 18574 18576
= 18577 1
+ 11149 6763
+ 11151 6765
= 18580 12505
= 1 761
= 1 2984
subst 18583 2989 590 3680 18508
refl 590
law 18585
subst 18582 590 2989 18584 18586
= 18580 1
+ 7813 7245
+ 17 18589
+ 17 18590
* 18412 17
* 18413 112
= 1 18593
= 18593 1
* 18420 17
+ 51 18425
* 18597 112
= 18598 1
* 18419 17
+ 4829 18600
* 18425 112
+ 7926 18602
= 18603 1
+ 17 18600
+ 112 18602
= 18606 113
= 18602 1
* 18418 17
+ 4829 18609
* 18424 112
+ 7926 18611
= 18612 1
+ 17 18609
+ 112 18611
= 18615 113
= 18611 1
+ 7924 7382
+ 7927 7384
= 18619 1
+ 7813 7382
+ 7869 7384
+ 7869 1
= 18622 18623
refl 18621
law 18625
subst 18624 7382 7245 7389 18626
= 18619 12068
refl 18618
law 18629
subst 18628 7924 7813 7933 18630
subst 18620 18621 18589 18627 18631
* 18424 1
+ 4634 4705
= 18633 18634
spec 13529 583 13530
spec 18635 17 18636
subst 18617 18618 18589 18632 18637
refl 18614
law 18639
subst 18616 18609 18589 18638 18640
+ 1 18611
= 18612 18642
refl 18610
law 18644
subst 18643 4829 17 7939 18645
subst 18613 18614 18590 18641 18646
* 18425 1
+ 55 18633
= 18648 18649
spec 4841 18418 4842
spec 18650 17 18651
subst 18608 18610 18590 18647 18652
refl 18605
law 18654
subst 18607 18600 18590 18653 18655
+ 1 18602
= 18603 18657
refl 18601
law 18659
subst 18658 4829 17 7939 18660
subst 18604 18605 18591 18656 18661
* 18597 1
+ 55 18648
= 18663 18664
spec 4841 18419 4842
spec 18665 17 18666
subst 18599 18601 18591 18662 18667
= 18593 7283
refl 18592
law 18670
subst 18669 18412 18420 18513 18671
subst 18595 18596 18591 18668 18672
subst 18594 18592 18591 18673 18671
+ 12009 7867
+ 12012 7870
= 18676 1
+ 7245 7867
+ 17 18678
+ 12011 7870
+ 112 18680
= 18681 113
= 18680 1
+ 7245 7813
+ 17 18684
+ 12011 7869
+ 112 18686
= 18687 113
+ 12011 1
+ 1 12011
= 18689 18690
spec 15 7245 3680
spec 18691 7813 18692
refl 18685
law 18694
subst 18688 18684 18589 18693 18695
+ 12011 113
+ 112 18689
= 18697 18698
* 127 761
+ 18700 8
+ 18700 1
+ 5 18702
= 18701 18703
all 18704
spec 34 7245 3680
spec 18705 17 18706
spec 18699 7813 18707
subst 18683 18685 18590 18696 18708
refl 18679
law 18710
subst 18682 18678 18590 18709 18711
+ 12012 1
= 18713 18698
+ 7910 1
= 18715 12588
all 18716
spec 23 17 3680
spec 18717 7245 18718
spec 18714 7867 18719
subst 18677 18679 18591 18712 18720
+ 12009 6763
+ 12012 6765
= 18723 18713
refl 18722
law 18725
subst 18724 6763 7867 7954 18726
+ 1 6765
= 18580 18728
refl 18579
law 18730
subst 18729 11149 12009 12080 18731
subst 18588 18722 18675 18727 18732
subst 18588 18675 18591 18721 18733
subst 18588 18591 18592 18674 18734
subst 18581 2989 590 18587 18735
* 948 1
+ 18737 18576
= 18738 18580
= 1 18573
= 3385 590
imp 6286 1112
imp 6316 17449
imp 18743 89
imp 18744 89
imp 6292 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 6291 18759
imp 18760 89
imp 18742 18761
imp 18762 89
= 3380 761
= 7838 112
imp 18117 18765
imp 1806 18766
imp 14617 18767
imp 18764 18768
imp 17617 18769
= 3539 794
= 2331 127
imp 18183 18772
imp 2178 18773
imp 14810 18774
imp 18771 18775
imp 17642 18776
all 18777
= 3698 904
imp 18248 10469
imp 1194 18780
imp 1157 18781
imp 18779 18782
imp 17674 18783
all 18784
all 18785
imp 1009 1196
imp 2708 18787
imp 6316 18788
imp 6292 18789
imp 17706 18790
all 18791
all 18792
all 18793
imp 11254 1112
imp 11286 1200
imp 18796 89
imp 18797 89
imp 7162 18798
imp 18799 89
imp 18800 89
imp 11262 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 11260 18815
imp 18816 89
imp 18795 18817
imp 18818 89
imp 3863 1453
imp 6386 18820
imp 6362 18821
imp 18819 18822
all 18823
all 18824
all 18825
all 18826
imp 11331 1112
imp 11373 1203
imp 18829 89
imp 18830 89
imp 11337 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 11336 18845
imp 18846 89
imp 18828 18847
imp 18848 89
= 1043 1129
imp 6469 1454
imp 18850 18851
imp 18849 18852
all 18853
all 18854
all 18855
all 18856
all 18857
spec 1463 590 3680
spec 18858 583 18859
spec 18827 127 18860
spec 18794 634 18861
spec 18786 17 18862
spec 18778 5 18863
spec 18770 18034 18864
mp 18763 18865 3680
= 3380 1
subst 18583 2989 18419 18510 18508
= 3380 2678
refl 3385
law 18870
subst 18869 634 7755 7802 18871
subst 18867 18518 18419 18533 18872
subst 18867 18419 2989 18868 18873
subst 18867 2989 590 3680 18874
mp 18741 18866 18875
mp 1806 18876 3680
mp 1830 18877 3680
mp 18063 18878 18560
refl 18566
law 18880
subst 18740 18566 17 18879 18881
* 844 1
+ 11151 18883
= 18884 18580
= 1 18575
= 2989 590
imp 11538 8960
imp 3600 10473
imp 18889 89
imp 18890 89
imp 6316 18891
imp 18892 89
imp 18893 89
imp 11544 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 11543 18908
imp 18909 89
imp 18888 18910
imp 18911 89
imp 11591 1112
imp 3761 1200
imp 18914 89
imp 18915 89
imp 6386 18916
imp 18917 89
imp 18918 89
imp 11597 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 11596 18933
imp 18934 89
imp 18913 18935
imp 18936 89
= 2984 761
* 18118 127
= 18939 112
imp 8479 18940
imp 13788 18941
imp 14617 18942
imp 18938 18943
imp 18937 18944
imp 11660 13823
imp 3972 13859
imp 18947 89
imp 18948 89
imp 6469 18949
imp 18950 89
imp 18951 89
imp 11666 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 11665 18966
imp 18967 89
imp 18946 18968
imp 18969 89
= 4201 794
= 1549 127
imp 10454 18972
imp 5822 18973
imp 14810 18974
imp 18971 18975
imp 18970 18976
all 18977
imp 11731 13889
imp 11773 13925
imp 18980 89
imp 18981 89
imp 6937 18982
imp 18983 89
imp 18984 89
imp 11738 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 11736 18999
imp 19000 89
imp 18979 19001
imp 19002 89
= 4440 904
imp 14697 2332
imp 3443 19005
imp 1157 19006
imp 19004 19007
imp 19003 19008
all 19009
all 19010
= 7003 1486
imp 19012 89
all 19013
imp 19014 89
imp 19015 13992
= 6890 1166
imp 19017 89
all 19018
imp 19019 89
= 14111 1121
imp 14171 14039
imp 19022 89
imp 19023 89
imp 7051 19024
imp 19025 89
imp 19026 89
imp 19021 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19020 19041
imp 19042 89
imp 19016 19043
imp 19044 89
imp 1009 10469
imp 3600 19046
imp 6316 19047
imp 11544 19048
imp 19045 19049
all 19050
all 19051
all 19052
= 7116 1167
imp 19054 89
all 19055
imp 19056 89
imp 19057 1112
= 7003 1129
imp 19059 89
all 19060
imp 19061 89
= 14222 3725
imp 7162 18331
imp 19064 89
imp 19065 89
imp 19063 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 19062 19080
imp 19081 89
imp 19058 19082
imp 19083 89
imp 3761 1453
imp 6386 19085
imp 11597 19086
imp 19084 19087
all 19088
all 19089
all 19090
all 19091
spec 18858 844 18859
spec 19092 112 19093
spec 19053 435 19094
spec 19011 17 19095
spec 18978 983 19096
spec 18945 1 19097
mp 18912 19098 3680
mp 18887 19099 3680
mp 1806 19100 3680
mp 18089 19101 18557
mp 13257 19102 3680
refl 18569
law 19104
subst 18886 18569 17 19103 19105
subst 18885 17 18569 19106 18731
subst 18739 17 18566 18882 19107
subst 18578 18579 13339 18736 19108
* 1 7826
* 112 435
* 5 19111
* 1 19112
* 435 583
* 112 19114
* 5 19115
* 1 19116
* 5 7869
* 1 19118
* 1 11159
* 127 435
* 5 19121
* 1 19122
* 127 19114
* 5 19124
* 1 19125
* 127 583
* 5 19127
* 1 19128
+ 19126 19129
+ 19123 19130
+ 19120 19131
+ 19119 19132
+ 19117 19133
+ 19113 19134
+ 19110 19135
= 1 18577
+ 19117 19119
+ 19113 19138
+ 19110 19139
+ 19132 19140
* 17 19114
* 5 19142
* 583 590
* 435 19144
* 17 19145
* 5 19146
+ 19147 13348
+ 19143 19148
+ 13345 19149
* 17 19127
* 5 19151
* 127 19144
* 17 19153
* 5 19154
* 127 590
* 17 19156
* 5 19157
+ 19155 19158
+ 19152 19159
+ 11455 19160
+ 19150 19161
= 19162 1
+ 19119 19131
+ 19117 19164
+ 19113 19165
+ 19110 19166
+ 19120 19167
+ 19158 19149
+ 19155 19169
+ 19152 19170
+ 11455 19171
+ 13345 19172
= 19173 1
+ 19120 19166
+ 19110 19175
+ 13345 19171
+ 11455 19177
+ 11455 1
= 19178 19179
= 19177 1
+ 19120 19165
+ 19113 19182
+ 13345 19170
+ 19152 19184
+ 19152 1
= 19185 19186
= 19184 1
+ 19120 19164
+ 19117 19189
+ 13345 19169
+ 19155 19191
+ 19155 1
= 19192 19193
+ 19158 1
+ 13345 19195
+ 13345 1
+ 19158 19197
= 19196 19198
+ 13367 8
+ 5 13369
= 19200 19201
all 19202
spec 34 19120 3680
spec 19203 19119 19204
spec 19199 19131 19205
refl 19190
law 19207
subst 19194 19189 19133 19206 19208
+ 13345 19193
+ 19155 19197
= 19210 19211
spec 19203 19117 19204
spec 19212 19164 19213
subst 19188 19190 19134 19209 19214
refl 19183
law 19216
subst 19187 19182 19134 19215 19217
+ 13345 19186
+ 19152 19197
= 19219 19220
spec 19203 19113 19204
spec 19221 19165 19222
subst 19181 19183 19135 19218 19223
refl 19176
law 19225
subst 19180 19175 19135 19224 19226
+ 13345 19179
+ 11455 19197
= 19228 19229
spec 19203 19110 19204
spec 19230 19166 19231
subst 19174 19176 19136 19227 19232
+ 19131 19140
+ 19120 19234
+ 19149 19161
+ 13345 19236
= 19237 19197
= 19236 1
+ 19119 19130
+ 19117 19240
+ 19113 19241
+ 19110 19242
+ 19123 19243
+ 19158 19148
+ 19155 19245
+ 19152 19246
+ 11455 19247
+ 19143 19248
= 19249 1
+ 19123 19242
+ 19110 19251
+ 19143 19247
+ 11455 19253
= 19254 19179
= 19253 1
+ 19123 19241
+ 19113 19257
+ 19143 19246
+ 19152 19259
= 19260 19186
= 19259 1
+ 19123 19240
+ 19117 19263
+ 19143 19245
+ 19155 19265
= 19266 19193
+ 19143 19195
+ 19143 1
+ 19158 19269
= 19268 19270
* 112 19144
* 17 19272
+ 19273 8
+ 19273 1
+ 5 19275
= 19274 19276
all 19277
spec 34 19123 3680
spec 19278 19119 19279
spec 19271 19130 19280
refl 19264
law 19282
subst 19267 19263 19164 19281 19283
+ 19143 19193
+ 19155 19269
= 19285 19286
spec 19278 19117 19279
spec 19287 19240 19288
subst 19262 19264 19165 19284 19289
refl 19258
law 19291
subst 19261 19257 19165 19290 19292
+ 19143 19186
+ 19152 19269
= 19294 19295
spec 19278 19113 19279
spec 19296 19241 19297
subst 19256 19258 19166 19293 19298
refl 19252
law 19300
subst 19255 19251 19166 19299 19301
+ 19143 19179
+ 11455 19269
= 19303 19304
spec 19278 19110 19279
spec 19305 19242 19306
subst 19250 19252 19167 19302 19307
+ 19130 19140
+ 19123 19309
+ 19148 19161
+ 19143 19311
= 19312 19269
= 19311 1
+ 19119 19129
+ 19117 19315
+ 19113 19316
+ 19110 19317
+ 19126 19318
+ 19158 13348
+ 19155 19320
+ 19152 19321
+ 11455 19322
+ 19147 19323
= 19324 1
+ 19126 19317
+ 19110 19326
+ 19147 19322
+ 11455 19328
= 19329 19179
= 19328 1
+ 19126 19316
+ 19113 19332
+ 19147 19321
+ 19152 19334
= 19335 19186
= 19334 1
+ 19126 19315
+ 19117 19338
+ 19147 19320
+ 19155 19340
= 19341 19193
+ 19147 19195
+ 19147 1
+ 19158 19344
= 19343 19345
* 590 761
* 583 19347
* 112 19348
* 17 19349
+ 19350 8
+ 19350 1
+ 5 19352
= 19351 19353
all 19354
spec 34 19126 3680
spec 19355 19119 19356
spec 19346 19129 19357
refl 19339
law 19359
subst 19342 19338 19240 19358 19360
+ 19147 19193
+ 19155 19344
= 19362 19363
spec 19355 19117 19356
spec 19364 19315 19365
subst 19337 19339 19241 19361 19366
refl 19333
law 19368
subst 19336 19332 19241 19367 19369
+ 19147 19186
+ 19152 19344
= 19371 19372
spec 19355 19113 19356
spec 19373 19316 19374
subst 19331 19333 19242 19370 19375
refl 19327
law 19377
subst 19330 19326 19242 19376 19378
+ 19147 19179
+ 11455 19344
= 19380 19381
spec 19355 19110 19356
spec 19382 19317 19383
subst 19325 19327 19243 19379 19384
+ 19129 19140
+ 19126 19386
+ 13348 19161
+ 19147 19388
= 19389 19344
= 19388 1
+ 19129 19139
+ 19110 19392
+ 13348 19160
+ 11455 19394
= 19395 19179
= 19394 1
+ 19129 19138
+ 19113 19398
+ 13348 19159
+ 19152 19400
= 19401 19186
= 19400 1
+ 19129 19119
+ 19117 19404
+ 13348 19158
+ 19155 19406
= 19407 19193
+ 13348 1
+ 1 13348
= 19409 19410
spec 15 19129 3680
spec 19411 19119 19412
refl 19405
law 19414
subst 19408 19404 19315 19413 19415
+ 13348 19193
+ 19155 19409
= 19417 19418
* 112 13355
* 17 19420
+ 19421 8
+ 19421 1
+ 5 19423
= 19422 19424
all 19425
spec 34 19129 3680
spec 19426 19117 19427
spec 19419 19119 19428
subst 19403 19405 19316 19416 19429
refl 19399
law 19431
subst 19402 19398 19316 19430 19432
+ 13348 19186
+ 19152 19409
= 19434 19435
spec 19426 19113 19427
spec 19436 19138 19437
subst 19397 19399 19317 19433 19438
refl 19393
law 19440
subst 19396 19392 19317 19439 19441
+ 13348 19179
+ 11455 19409
= 19443 19444
spec 19426 19110 19427
spec 19445 19139 19446
subst 19391 19393 19318 19442 19447
refl 19387
law 19449
subst 19390 19386 19318 19448 19450
+ 19148 1
+ 19147 19409
= 19452 19453
+ 19350 5
+ 19455 1
= 19456 19351
all 19457
spec 23 19126 3680
spec 19458 19129 19459
spec 19454 19140 19460
subst 19314 19387 19319 19451 19461
subst 19314 19319 19243 19385 19462
refl 19310
law 19464
subst 19313 19309 19243 19463 19465
+ 19149 1
+ 19143 19452
= 19467 19468
+ 19273 5
+ 19470 1
= 19471 19274
all 19472
spec 23 19123 3680
spec 19473 19130 19474
spec 19469 19140 19475
subst 19239 19310 19244 19466 19476
subst 19239 19244 19167 19308 19477
refl 19235
law 19479
subst 19238 19234 19167 19478 19480
+ 19150 1
+ 13345 19467
= 19482 19483
+ 13367 5
+ 19485 1
= 19486 19200
all 19487
spec 23 19120 3680
spec 19488 19131 19489
spec 19484 19140 19490
subst 19163 19235 19168 19481 19491
subst 19163 19168 19136 19233 19492
+ 19132 18570
+ 19150 18576
= 19495 19482
= 18576 1
+ 19110 19119
* 7755 19498
+ 11455 19158
* 7328 19500
= 19501 1
+ 19113 19117
+ 19498 19503
+ 19152 19155
+ 19500 19505
= 19506 1
+ 19119 19503
+ 19110 19508
+ 19158 19505
+ 11455 19510
= 19511 19179
= 19510 1
+ 19119 19117
+ 19113 19514
+ 19158 19155
+ 19152 19516
= 19517 19186
+ 1 19158
= 19195 19519
spec 15 19119 3680
spec 19520 19117 19521
refl 19515
law 19523
subst 19518 19514 19138 19522 19524
+ 19158 19186
+ 19152 19195
= 19526 19527
* 435 761
* 112 19529
* 17 19530
+ 19531 8
+ 19531 1
+ 5 19533
= 19532 19534
all 19535
spec 34 19119 3680
spec 19536 19113 19537
spec 19528 19117 19538
subst 19513 19515 19139 19525 19539
refl 19509
law 19541
subst 19512 19508 19139 19540 19542
+ 19500 1
+ 11455 19195
= 19544 19545
* 17 19111
+ 19547 5
+ 19548 1
+ 19547 8
= 19549 19550
all 19551
spec 23 19110 3680
spec 19552 19119 19553
spec 19546 19503 19554
subst 19507 19509 19140 19543 19555
* 51 19498
* 435 19498
+ 19557 19558
* 51 19500
* 583 19500
+ 19560 19561
= 19562 1
+ 19498 19558
+ 19500 19561
= 19565 19544
= 19561 1
* 435 19110
* 435 19119
+ 19568 19569
* 583 11455
* 583 19158
+ 19571 19572
= 19573 1
+ 19113 19569
+ 19152 19572
= 19576 19186
= 19572 1
* 435 19118
* 1 19579
* 583 19157
* 5 19581
= 19582 59
= 19581 1
* 435 7869
* 5 19585
* 583 19156
* 17 19587
= 19588 70
= 19587 1
* 19111 583
* 19127 1
* 127 4634
= 19592 19593
* 13415 1
* 435 59
= 19595 19596
all 19597
spec 86 112 3680
spec 19598 435 19599
spec 19594 583 19600
* 3685 583
* 583 127
* 19603 590
= 19604 7281
spec 7885 112 7886
refl 19602
law 19607
subst 19605 3685 19111 19606 19608
= 1 19604
* 19603 1
* 583 7318
= 19611 19612
spec 13400 112 13401
spec 19613 583 19614
subst 19610 19602 19585 19615 19608
subst 19590 19602 19591 19609 19616
subst 19590 19591 19115 19601 19617
refl 19586
law 19619
subst 19589 19585 19115 19618 19620
* 13410 7869
spec 13412 7869 13413
* 13415 7869
* 7382 19156
* 1 19156
= 19625 19626
refl 19624
law 19628
subst 19627 13415 13410 13420 19629
= 1 19625
spec 13427 7869 13428
subst 19631 19624 19579 19632 19629
subst 19584 19624 19622 19630 19633
subst 19584 19622 19586 19623 19634
subst 19584 19586 19116 19621 19635
refl 19580
law 19637
subst 19583 19579 19116 19636 19638
* 7752 19118
* 7250 1
* 5 4634
= 19641 19642
spec 85 435 7835
spec 19643 19118 19644
* 4471 19118
* 7399 19157
* 1 19157
= 19647 19648
refl 19646
law 19650
subst 19649 4471 7752 7887 19651
= 1 19647
spec 13400 1 13401
spec 11503 19118 19654
subst 19653 19646 19569 19655 19651
subst 19578 19646 19640 19652 19656
subst 19578 19640 19580 19645 19657
subst 19578 19580 19117 19639 19658
refl 19575
law 19660
subst 19577 19569 19117 19659 19661
+ 1 19572
= 19573 19663
= 19571 1
* 435 7826
* 1 19666
* 583 11454
* 5 19668
= 19669 59
= 19668 1
* 5 3685
* 17 19603
= 19673 70
refl 19672
law 19675
subst 19674 3685 19111 19606 19676
* 13410 112
spec 13412 112 13413
* 13415 112
* 7382 127
= 19681 8868
refl 19680
law 19683
subst 19682 13415 13410 13420 19684
= 1 19681
spec 13427 112 13428
subst 19686 19680 19666 19687 19684
subst 19671 19680 19678 19685 19688
subst 19671 19678 19672 19679 19689
subst 19671 19672 19112 19677 19690
refl 19667
law 19692
subst 19670 19666 19112 19691 19693
* 7752 7826
spec 19643 7826 19644
* 4471 7826
* 7399 11454
* 1 11454
= 19698 19699
refl 19697
law 19701
subst 19700 4471 7752 7887 19702
= 1 19698
spec 11503 7826 19654
subst 19704 19697 19568 19705 19702
subst 19665 19697 19695 19703 19706
subst 19665 19695 19667 19696 19707
subst 19665 19667 19113 19694 19708
refl 19570
law 19710
subst 19664 19568 19113 19709 19711
subst 19574 19575 19503 19662 19712
* 583 19179
+ 19571 4634
= 19714 19715
spec 13562 19110 13563
spec 19716 19119 19717
subst 19567 19570 19503 19713 19718
refl 19564
law 19720
subst 19566 19558 19503 19719 19721
+ 1 19561
= 19562 19723
= 19560 1
* 51 19110
* 51 19119
+ 19726 19727
* 51 11455
* 51 19158
+ 19729 19730
= 19731 1
+ 19110 19727
+ 11455 19730
= 19734 19179
spec 56 19119 3680
refl 19733
law 19737
subst 19735 19727 19119 19736 19738
+ 1 19730
= 19731 19740
spec 56 19110 3680
refl 19728
law 19743
subst 19741 19726 19110 19742 19744
subst 19732 19733 19498 19739 19745
* 51 19179
+ 19729 55
= 19747 19748
* 51 8
+ 233 55
= 19750 19751
all 19752
spec 74 51 3680
spec 19753 19110 19754
spec 19749 19119 19755
subst 19725 19728 19498 19746 19756
refl 19559
law 19758
subst 19724 19557 19498 19757 19759
subst 19563 19564 19504 19722 19760
spec 7946 19498 7947
subst 19502 19559 19504 19761 19762
subst 19502 19504 19140 19556 19763
* 7755 18569
* 7328 18575
= 19766 7944
= 18575 1
* 1 7250
+ 64 19769
* 19770 112
* 13600 127
= 19772 1
* 64 112
* 19769 112
+ 19774 19775
* 13372 127
+ 11458 19777
= 19778 1
+ 19110 19775
+ 11455 19777
= 19781 19179
= 19777 1
* 7250 112
* 1 19784
* 7253 127
* 5 19786
= 19787 59
= 19786 1
* 5 7927
* 590 127
* 17 19791
= 19792 70
spec 7387 112 7388
refl 19790
law 19795
subst 19793 7927 7869 19794 19796
spec 7396 112 7397
subst 19789 19790 19118 19797 19798
refl 19785
law 19800
subst 19788 19784 19118 19799 19801
* 13372 1
* 5 7394
= 19803 19804
spec 85 7250 7835
spec 19805 112 19806
subst 19783 19785 19119 19802 19807
refl 19780
law 19809
subst 19782 19775 19119 19808 19810
+ 1 19777
= 19778 19812
* 4830 1
* 5 70
= 19814 19815
spec 85 5 7835
spec 19816 112 19817
refl 19776
law 19819
subst 19813 19774 19110 19818 19820
subst 19779 19780 19498 19811 19821
* 13600 1
+ 19814 19803
= 19823 19824
+ 7263 5
* 19826 1
+ 7269 59
= 19827 19828
all 19829
spec 80 64 3680
spec 19830 19769 19831
spec 19825 112 19832
subst 19773 19776 19498 19822 19833
= 18575 8868
= 13340 1
* 7251 1
= 13671 1
+ 59 19641
= 13676 1
+ 64 19641
+ 4830 1
= 13680 19842
= 13675 1
* 5 7840
= 13684 1
* 64 583
spec 19816 583 19817
= 13689 7281
= 70 4807
spec 66 5 3680
spec 19850 1 19851
refl 2331
law 19853
subst 19849 59 64 19852 19854
= 1 13689
spec 7275 1 7276
spec 84 583 19857
subst 19856 2331 19845 19858 19854
subst 19846 2331 19847 19855 19859
subst 19846 19847 19769 19848 19860
= 13700 70
refl 19642
law 19863
subst 19862 4634 7840 12028 19864
spec 7396 1 7397
subst 19844 19642 19845 19865 19866
subst 19844 19845 19769 19861 19867
refl 19841
law 19869
subst 19843 19641 19769 19868 19870
+ 1 13675
= 13676 19872
refl 19839
law 19874
subst 19873 59 64 19852 19875
subst 19840 19841 19770 19871 19876
* 7254 1
+ 70 7394
= 19878 19879
spec 13113 7250 13114
spec 19880 1 19881
subst 19838 19839 19770 19877 19882
= 13340 64
= 13339 1
= 13339 4807
refl 983
law 19887
subst 19886 844 7328 11934 19888
subst 19885 7468 7251 7487 19889
refl 18568
law 19891
subst 19884 983 7251 19890 19892
subst 19836 19837 19770 19883 19893
subst 19835 18568 19770 19894 19105
subst 19768 19771 19498 19834 19895
refl 19765
law 19897
subst 19767 18569 19498 19896 19898
* 1 18575
= 18576 19900
refl 18570
law 19902
subst 19901 634 7755 7802 19903
subst 19497 19765 19499 19899 19904
subst 19497 19499 19140 19764 19905
refl 19494
law 19907
subst 19496 18570 19140 19906 19908
+ 1 18576
= 18577 19910
= 18574 1
+ 19120 19123
* 7328 19913
+ 13345 19143
* 7330 19915
= 19916 1
+ 19913 19130
+ 19915 1
+ 13345 19269
= 19919 19920
spec 19488 19123 19489
spec 19921 19130 19922
* 51 19913
* 583 19913
+ 19924 19925
* 51 19915
* 590 19915
+ 19927 19928
= 19929 1
+ 19913 19925
+ 19915 19928
= 19932 19919
= 19928 1
+ 19129 19126
spec 19411 19126 19412
* 583 19120
* 583 19123
+ 19937 19938
* 590 13345
* 590 19143
+ 19940 19941
= 19942 1
+ 19129 19938
+ 13348 19941
= 19945 19409
= 19941 1
* 583 19122
* 1 19948
* 590 19142
* 5 19950
= 19951 59
= 19950 1
* 583 19121
* 5 19954
* 590 19114
* 17 19956
= 19957 70
= 19956 1
* 583 435
* 127 19960
* 590 583
* 435 19962
= 19963 4471
spec 7387 435 7388
refl 19961
law 19966
subst 19964 19960 19114 19965 19967
* 19127 435
* 13346 1
* 435 4705
= 19970 19971
spec 11504 583 11505
spec 19972 435 19973
* 19603 435
* 13622 583
= 19976 7840
spec 7387 127 7388
refl 19975
law 19979
subst 19977 19603 19127 19978 19980
= 1 19976
* 13622 1
* 590 4471
= 19983 19984
spec 7416 127 7417
spec 19985 435 19986
subst 19982 19975 19954 19987 19980
subst 19959 19975 19969 19981 19988
subst 19959 19969 19961 19974 19989
subst 19959 19961 19124 19968 19990
refl 19955
law 19992
subst 19958 19954 19124 19991 19993
* 7250 19121
spec 7396 19121 7397
* 7399 19121
* 7401 19114
* 1 19114
= 19998 19999
refl 19997
law 20001
subst 20000 7399 7250 7404 20002
= 1 19998
spec 7411 19121 7418
subst 20004 19997 19948 20005 20002
subst 19953 19997 19995 20003 20006
subst 19953 19995 19955 19996 20007
subst 19953 19955 19125 19994 20008
refl 19949
law 20010
subst 19952 19948 19125 20009 20011
* 7840 19122
* 11951 1
* 5 4705
= 20014 20015
spec 85 583 7835
spec 20016 19122 20017
* 4634 19122
* 12025 19142
* 1 19142
= 20020 20021
refl 20019
law 20023
subst 20022 4634 7840 12028 20024
= 1 20020
spec 7416 1 7417
spec 13399 19122 20027
subst 20026 20019 19938 20028 20024
subst 19947 20019 20013 20025 20029
subst 19947 20013 19949 20018 20030
subst 19947 19949 19126 20012 20031
refl 19944
law 20033
subst 19946 19938 19126 20032 20034
+ 1 19941
= 19942 20036
= 19940 1
* 583 11159
* 1 20039
* 590 7813
* 5 20041
= 20042 59
= 20041 1
* 5 19603
= 13623 70
refl 20045
law 20047
subst 20046 19603 19127 19978 20048
* 7250 127
spec 7396 127 7397
* 7399 127
* 7401 435
= 20053 7752
refl 20052
law 20055
subst 20054 7399 7250 7404 20056
= 1 20053
spec 7411 127 7418
subst 20058 20052 20039 20059 20056
subst 20044 20052 20050 20057 20060
subst 20044 20050 20045 20051 20061
subst 20044 20045 19128 20049 20062
refl 20040
law 20064
subst 20043 20039 19128 20063 20065
* 7840 11159
spec 20016 11159 20017
* 4634 11159
* 12025 7813
= 20070 7814
refl 20069
law 20072
subst 20071 4634 7840 12028 20073
= 1 20070
spec 13399 11159 20027
subst 20075 20069 19937 20076 20073
subst 20038 20069 20067 20074 20077
subst 20038 20067 20040 20068 20078
subst 20038 20040 19129 20066 20079
refl 19939
law 20081
subst 20037 19937 19129 20080 20082
subst 19943 19944 19935 20035 20083
* 590 19197
+ 19940 4705
= 20085 20086
* 761 8
+ 7412 13444
= 20088 20089
all 20090
spec 74 583 3680
spec 20091 19120 20092
spec 20087 19123 20093
subst 19934 19939 19935 20084 20094
subst 19934 19935 19130 19936 20095
refl 19931
law 20097
subst 19933 19925 19130 20096 20098
+ 1 19928
= 19929 20100
= 19927 1
* 51 19120
* 51 19123
+ 20103 20104
* 51 13345
* 51 19143
+ 20106 20107
= 20108 1
+ 19120 20104
+ 13345 20107
= 20111 19197
spec 56 19123 3680
refl 20110
law 20114
subst 20112 20104 19123 20113 20115
+ 1 20107
= 20108 20117
spec 56 19120 3680
refl 20105
law 20120
subst 20118 20103 19120 20119 20121
subst 20109 20110 19913 20116 20122
* 51 19197
+ 20106 55
= 20124 20125
spec 19753 19120 19754
spec 20126 19123 20127
subst 20102 20105 19913 20123 20128
refl 19926
law 20130
subst 20101 19924 19913 20129 20131
subst 19930 19931 19918 20099 20132
spec 7436 19913 7437
subst 19917 19926 19918 20133 20134
subst 19917 19918 19132 19923 20135
* 7328 18566
* 7330 18573
= 20138 7434
= 18573 1
* 1 13410
+ 64 20141
* 20142 127
* 7247 435
= 20144 1
* 64 127
* 20141 127
+ 20146 20147
* 7246 435
+ 13605 20149
= 20150 1
+ 19120 20147
+ 13345 20149
= 20153 19197
= 20149 1
* 13410 127
* 1 20156
* 7245 435
* 5 20158
= 20159 59
= 20158 1
* 5 11161
* 17 19960
= 20163 70
spec 7885 127 7886
refl 20162
law 20166
subst 20164 11161 19121 20165 20167
spec 13412 127 13413
subst 20161 20162 19122 20168 20169
refl 20157
law 20171
subst 20160 20156 19122 20170 20172
* 7246 1
* 5 12015
= 20174 20175
spec 85 13410 7835
spec 20176 127 20177
subst 20155 20157 19123 20173 20178
refl 20152
law 20180
subst 20154 20147 19123 20179 20181
+ 1 20149
= 20150 20183
spec 19816 127 19817
refl 20148
law 20186
subst 20184 20146 19120 20185 20187
subst 20151 20152 19913 20182 20188
* 7247 1
+ 19814 20174
= 20190 20191
spec 19830 20141 19831
spec 20192 127 20193
subst 20145 20148 19913 20189 20194
= 18573 7752
= 18572 1
* 5 7753
= 7252 1
* 5 7752
+ 59 20200
= 7258 1
+ 64 20200
= 7262 19842
= 7257 1
* 64 435
spec 19816 435 19817
= 7279 7840
refl 1549
law 20209
subst 20208 59 64 19852 20210
= 1 7279
spec 84 435 19857
subst 20212 1549 20200 20213 20210
subst 20205 1549 20206 20211 20214
subst 20205 20206 20141 20207 20215
refl 20203
law 20217
subst 20204 20200 20141 20216 20218
+ 1 7257
= 7258 20220
refl 20201
law 20222
subst 20221 59 64 19852 20223
subst 20202 20203 20142 20219 20224
spec 7349 1 7350
spec 72 7752 20226
subst 20199 20201 20142 20225 20227
= 18572 70
= 983 1
* 7755 1
= 7468 1
+ 55 4471
= 7471 1
+ 1 4471
= 7474 8
refl 20235
law 20237
subst 20236 4471 7752 7887 20238
+ 1 7399
= 7471 20240
spec 56 1 3680
refl 20233
law 20243
subst 20241 55 1 20242 20244
subst 20234 20235 7753 20239 20245
spec 7946 1 7947
subst 20232 20233 7753 20246 20247
= 983 64
refl 18034
law 20250
subst 20249 634 7755 7802 20251
subst 20230 20231 7753 20248 20252
refl 18565
law 20254
subst 20229 18034 7753 20253 20255
subst 20197 20198 20142 20228 20256
subst 20196 18565 20142 20257 18881
subst 20140 20143 19913 20195 20258
refl 20137
law 20260
subst 20139 18566 19913 20259 20261
* 1 18573
= 18574 20263
refl 18567
law 20265
subst 20264 844 7328 11934 20266
subst 19912 20137 19914 20262 20267
subst 19912 19914 19132 20136 20268
refl 18571
law 20270
subst 19911 18567 19132 20269 20271
subst 18578 19494 19141 19909 20272
subst 18578 19141 19136 19493 20273
subst 19137 18571 19136 20274 20271
* 5 19114
* 1 20276
+ 20277 19769
+ 20141 20278
+ 64 20279
* 20280 5549
* 17 19144
* 5 20282
+ 20283 13372
+ 7246 20284
+ 4830 20285
+ 127 435
* 20286 20287
= 20288 1
+ 19110 19120
+ 20290 19166
+ 11455 13345
+ 20292 19171
= 20293 1
+ 20292 1
= 20295 19229
spec 19552 19120 19553
spec 20296 19166 20297
subst 20294 19176 19136 19227 20298
* 64 5549
* 20279 5549
+ 20300 20301
* 4830 20287
* 20285 20287
+ 20303 20304
= 20305 1
+ 20290 20301
+ 20292 20304
= 20308 20295
= 20304 1
+ 19113 19123
+ 20311 19241
+ 19152 19143
+ 20313 19246
= 20314 1
+ 20313 1
= 20316 19295
* 112 13346
* 17 20318
+ 20319 5
+ 20320 1
+ 20319 8
= 20321 20322
all 20323
spec 23 19113 3680
spec 20324 19123 20325
spec 20317 19241 20326
subst 20315 19258 19166 19293 20327
* 20141 5549
* 20278 5549
+ 20329 20330
* 7246 20287
* 20284 20287
+ 20332 20333
= 20334 1
+ 20311 20330
+ 20313 20333
= 20337 20316
= 20333 1
+ 19117 19126
+ 20340 19315
+ 19155 19147
+ 20342 19320
= 20343 1
+ 20342 1
= 20345 19363
* 435 19347
* 112 20347
* 17 20348
+ 20349 5
+ 20350 1
+ 20349 8
= 20351 20352
all 20353
spec 23 19117 3680
spec 20354 19126 20355
spec 20346 19315 20356
subst 20344 19339 19241 19361 20357
* 20277 5549
* 19769 5549
+ 20359 20360
* 20283 20287
* 13372 20287
+ 20362 20363
= 20364 1
+ 20340 20360
+ 20342 20363
= 20367 20345
= 20363 1
* 19769 127
+ 19775 20370
+ 19777 13606
= 20372 1
+ 19119 20370
+ 19158 13606
= 20375 19195
= 13606 1
* 1 20050
= 13617 59
= 13616 1
subst 20380 20045 19128 20049 20051
refl 20378
law 20382
subst 20379 20050 19128 20381 20383
spec 19805 127 19806
subst 20377 20378 19129 20384 20385
refl 20374
law 20387
subst 20376 20370 19129 20386 20388
+ 1 13606
= 20372 20390
refl 20371
law 20392
subst 20391 19775 19119 19808 20393
subst 20373 20374 19315 20389 20394
* 13372 128
+ 19777 19803
= 20396 20397
* 13375 8
* 13375 5
+ 20400 13640
= 20399 20401
all 20402
spec 74 19769 3680
spec 20403 112 20404
spec 20398 127 20405
subst 20369 20371 19315 20395 20406
refl 20366
law 20408
subst 20368 20360 19315 20407 20409
+ 1 20363
= 20364 20411
= 20362 1
* 20277 112
* 20277 127
+ 20414 20415
* 20283 127
* 20283 435
+ 20417 20418
= 20419 1
+ 19117 20415
+ 19155 20418
= 20422 19193
= 20418 1
* 20276 127
* 1 20425
* 20282 435
* 5 20427
= 20428 59
= 20427 1
* 19114 127
* 5 20431
* 19144 435
* 17 20433
= 20434 70
= 20433 1
* 435 19127
* 583 13346
= 20438 1
* 19121 583
* 19114 1
* 435 4634
= 20441 20442
spec 11504 435 11505
spec 20443 583 20444
* 11161 583
* 19960 590
= 20447 7281
refl 20446
law 20449
subst 20448 11161 19121 20165 20450
= 1 20447
* 19960 1
* 583 4471
= 20453 20454
spec 13400 127 13401
spec 20455 583 20456
subst 20452 20446 20437 20457 20450
subst 20439 20446 20440 20451 20458
subst 20439 20440 19124 20445 20459
* 435 19603
* 583 13622
= 20462 4634
refl 20461
law 20464
subst 20463 19603 19127 19978 20465
* 19144 1
* 583 4705
= 20467 20468
spec 13400 583 13401
spec 20469 127 20470
subst 20436 20461 20437 20466 20471
subst 20436 20437 19124 20460 20472
refl 20432
law 20474
subst 20435 20431 19124 20473 20475
* 20282 1
* 17 20467
= 20477 20478
spec 7275 19114 7276
spec 20479 127 20480
subst 20430 20432 19125 20476 20481
refl 20426
law 20483
subst 20429 20425 19125 20482 20484
* 20283 1
* 5 20477
= 20486 20487
spec 85 20276 7835
spec 20488 127 20489
subst 20424 20426 19126 20485 20490
refl 20421
law 20492
subst 20423 20415 19126 20491 20493
+ 1 20418
= 20419 20495
= 20417 1
* 20276 112
* 1 20498
* 20282 127
* 5 20500
= 20501 59
= 20500 1
* 19114 112
* 5 20504
* 19144 127
* 17 20506
= 20507 70
= 20506 1
* 435 7927
* 583 19791
= 20511 4634
refl 20510
law 20513
subst 20512 7927 7869 19794 20514
spec 20469 112 20470
subst 20509 20510 19585 20515 20516
subst 20509 19585 19115 19618 20517
refl 20505
law 20519
subst 20508 20504 19115 20518 20520
spec 20479 112 20480
subst 20503 20505 19116 20521 20522
refl 20499
law 20524
subst 20502 20498 19116 20523 20525
spec 20488 112 20489
subst 20497 20499 19117 20526 20527
refl 20416
law 20529
subst 20496 20414 19117 20528 20530
subst 20420 20421 20340 20494 20531
* 20283 128
+ 20417 20486
= 20533 20534
* 112 19347
* 17 20536
* 20537 8
* 20537 5
* 20537 1
+ 20539 20540
= 20538 20541
all 20542
spec 74 20277 3680
spec 20543 112 20544
spec 20535 127 20545
subst 20413 20416 20340 20532 20546
refl 20361
law 20548
subst 20412 20359 20340 20547 20549
subst 20365 20366 20341 20410 20550
* 20284 1
+ 20486 19803
= 20552 20553
+ 20537 5
* 20555 1
+ 20540 59
= 20556 20557
all 20558
spec 80 20277 3680
spec 20559 19769 20560
spec 20554 5549 20561
subst 20339 20361 20341 20551 20562
subst 20339 20341 19241 20358 20563
refl 20336
law 20565
subst 20338 20330 19241 20564 20566
+ 1 20333
= 20334 20568
= 20332 1
* 20141 112
+ 20571 20147
* 7246 127
+ 20573 20149
= 20574 1
+ 19113 20147
+ 19152 20149
= 20577 19186
refl 20576
law 20579
subst 20578 20147 19123 20179 20580
= 20574 20183
= 20573 1
* 1 19678
* 7245 127
* 5 20585
= 20586 59
= 20585 1
subst 20588 19672 19112 19677 19679
refl 20584
law 20590
subst 20587 19678 19112 20589 20591
spec 20176 112 20177
subst 20583 20584 19113 20592 20593
refl 20572
law 20595
subst 20582 20571 19113 20594 20596
subst 20575 20576 20311 20581 20597
* 7246 128
+ 20573 20174
= 20599 20600
* 15115 8
* 15115 5
* 15115 1
+ 20603 20604
= 20602 20605
all 20606
spec 74 20141 3680
spec 20607 112 20608
spec 20601 127 20609
subst 20570 20572 20311 20598 20610
refl 20331
law 20612
subst 20569 20329 20311 20611 20613
subst 20335 20336 20312 20567 20614
* 20285 1
+ 20174 20552
= 20616 20617
+ 15115 5
* 20619 1
+ 20604 59
= 20620 20621
all 20622
spec 80 20141 3680
spec 20623 20278 20624
spec 20618 5549 20625
subst 20310 20331 20312 20615 20626
subst 20310 20312 19166 20328 20627
refl 20307
law 20629
subst 20309 20301 19166 20628 20630
+ 1 20304
= 20305 20632
= 20303 1
+ 19774 20146
+ 11458 13605
= 20636 1
+ 19110 20146
+ 11455 13605
= 20639 19179
refl 20638
law 20641
subst 20640 20146 19120 20185 20642
+ 1 13605
= 20636 20644
refl 20635
law 20646
subst 20645 19774 19110 19818 20647
subst 20637 20638 20290 20643 20648
* 4830 128
+ 11458 19814
= 20650 20651
* 7263 8
* 7263 5
+ 20654 7269
= 20653 20655
all 20656
spec 74 64 3680
spec 20657 112 20658
spec 20652 127 20659
subst 20634 20635 20290 20649 20660
refl 20302
law 20662
subst 20633 20300 20290 20661 20663
subst 20306 20307 20291 20631 20664
* 20286 1
+ 19814 20616
= 20666 20667
spec 19830 20279 19831
spec 20668 5549 20669
subst 20289 20302 20291 20665 20670
subst 20289 20291 19136 20299 20671
* 20280 902
* 20286 1696
= 20674 20666
refl 20673
law 20676
subst 20675 902 5549 5561 20677
* 1 1696
= 18563 20679
= 18562 1
* 7251 7753
* 7254 7251
= 20683 1
+ 20142 20278
+ 7247 1
+ 7246 1
+ 4830 20687
= 20686 20688
+ 19826 1
+ 7263 8
= 20690 20691
all 20692
spec 23 64 3680
spec 20693 20141 20694
spec 20689 20278 20695
* 7250 7753
+ 20198 20697
* 7253 7251
+ 7252 20699
= 20700 1
+ 20142 20697
+ 7247 20699
= 20703 20686
= 20699 1
+ 19769 20277
+ 13372 1
+ 1 13372
= 20707 20708
spec 15 19769 3680
spec 20709 20277 20710
* 7250 7752
+ 19641 20712
* 7253 7250
+ 13675 20714
= 20715 1
+ 19769 20712
+ 13372 20714
= 20718 20707
= 20714 1
* 5 19999
* 5 19144
* 17 20722
= 20723 1
* 64 19114
spec 19816 19114 19817
* 59 19114
* 69 19144
* 1 19144
= 20728 20729
refl 20727
law 20731
subst 20730 59 64 19852 20732
= 1 20728
spec 84 19114 19857
subst 20734 20727 20721 20735 20732
subst 20724 20727 20725 20733 20736
subst 20724 20725 20277 20726 20737
* 583 7752
* 5 20739
* 590 7250
* 17 20741
= 20742 70
= 20741 1
* 1 19960
* 5 19962
= 20746 59
refl 20745
law 20748
subst 20747 19960 19114 19965 20749
* 7840 435
spec 20016 435 20017
* 4634 435
* 12025 583
= 20754 7840
refl 20753
law 20756
subst 20755 4634 7840 12028 20757
= 1 20754
spec 13399 435 20027
subst 20759 20753 20739 20760 20757
subst 20744 20753 20751 20758 20761
subst 20744 20751 20745 20752 20762
subst 20744 20745 19999 20750 20763
refl 20740
law 20765
subst 20743 20739 19999 20764 20766
spec 7396 7752 7397
subst 20720 20740 20721 20767 20768
subst 20720 20721 20277 20738 20769
refl 20717
law 20771
subst 20719 20712 20277 20770 20772
+ 1 20714
= 20715 20774
refl 20713
law 20776
subst 20775 19641 19769 19868 20777
subst 20716 20717 20706 20773 20778
* 7253 8
+ 13675 7394
= 20780 20781
* 13374 8
* 13374 5
+ 20784 13631
= 20783 20785
all 20786
spec 74 7250 3680
spec 20787 1 20788
spec 20782 7752 20789
subst 20705 20713 20706 20779 20790
subst 20705 20706 20278 20711 20791
refl 20702
law 20793
subst 20704 20697 20278 20792 20794
+ 1 20699
= 20700 20796
refl 20698
law 20798
subst 20797 20198 20142 20228 20799
subst 20701 20702 20685 20795 20800
spec 19880 7753 19881
subst 20684 20698 20685 20801 20802
subst 20684 20685 20280 20696 20803
* 7251 18034
* 7254 983
= 20806 19878
refl 20805
law 20808
subst 20807 18034 7753 20253 20809
* 1 983
= 18562 20811
refl 18035
law 20813
subst 20812 983 7251 19890 20814
subst 20681 20805 20682 20810 20815
subst 20681 20682 20280 20804 20816
refl 18036
law 20818
subst 20680 18035 20280 20817 20819
subst 18564 20673 20281 20678 20820
subst 18564 20281 19136 20672 20821
subst 18564 19136 18571 20275 20822
subst 18564 18571 13339 19109 20823
mp 18037 18561 20824
mp 18033 3680 20825
intro 20826
gen 20827
mp 13259 13260 20828
intro 20829
dne 20830
mp 18002 3680 20831
intro 20832
gen 20833
mp 13259 13260 20834
intro 20835
dne 20836
mp 17971 3680 20837
intro 20838
gen 20839
mp 13259 13260 20840
intro 20841
dne 20842
intro 20843
intro 20844
intro 20845
gen 20846
gen 20847
gen 20848
gen 20849
gen 20850
mp 1734 17946 20851
intro 20852
mp 1221 3680 3680
intro 20854
intro 20855
mp 1223 3680 20856
intro 20857
dne 20858
spec 1116 112 3680
mp 1044 20860 3680
intro 20861
mp 1118 20859 20862
= 17574 112
= 17575 127
* 10402 590
= 20866 435
* 11161 761
= 20868 583
* 19960 794
= 20870 1
= 1 590
= 3929 1132
imp 20873 89
all 20874
imp 20875 89
+ 1137 794
= 17 20877
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
imp 20876 20882
imp 20883 89
imp 20884 89
imp 1128 20885
imp 20886 89
imp 20887 89
imp 247 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
= 6424 3838
imp 20897 89
all 20898
imp 20899 89
+ 3843 904
= 17 20901
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 20900 20906
imp 20907 89
imp 20908 89
imp 3836 20909
imp 20910 89
imp 20911 89
imp 247 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
= 736 3838
imp 20921 89
all 20922
imp 20923 89
+ 3843 112
= 17 20925
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
imp 20924 20930
imp 20931 89
imp 20932 89
imp 3836 20933
imp 20934 89
imp 20935 89
imp 247 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
= 590 1
imp 20944 20945
imp 20920 20946
= 736 4049
imp 20948 89
all 20949
imp 20950 89
+ 4054 112
= 17 20952
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
imp 20951 20957
imp 20958 89
imp 20959 89
imp 4047 20960
imp 20961 89
imp 20962 89
imp 247 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 104
imp 4074 20972
all 20973
spec 1451 904 3680
spec 20974 583 20975
spec 20947 17 20976
mp 20896 20977 3680
mp 1157 20978 3680
refl 583
law 20980
subst 20872 583 17 20979 20981
* 7752 794
= 20983 112
= 1 583
= 3718 1169
imp 20986 89
all 20987
imp 20988 89
+ 1174 761
= 17 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
imp 20997 89
imp 1165 20998
imp 20999 89
imp 21000 89
imp 247 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
= 736 1132
imp 21010 89
all 21011
imp 21012 89
+ 1137 112
= 17 21014
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21013 21019
imp 21020 89
imp 21021 89
imp 1128 21022
imp 21023 89
imp 21024 89
imp 247 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 21033 11148
imp 20896 21034
imp 20944 104
imp 3863 21036
all 21037
spec 1451 794 3680
spec 21038 435 21039
spec 21035 5 21040
mp 21009 21041 3680
mp 1194 21042 3680
refl 435
law 21044
subst 20985 435 5 21043 21045
* 70 794
= 21047 112
= 1107 1523
imp 21049 89
all 21050
imp 21051 89
+ 1528 590
= 17 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 21052 21058
imp 21059 89
imp 21060 89
imp 1520 21061
imp 21062 89
imp 21063 89
imp 247 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
= 3718 1488
imp 21073 89
all 21074
imp 21075 89
+ 1493 761
= 17 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 21076 21082
imp 21083 89
imp 21084 89
imp 1485 21085
imp 21086 89
imp 21087 89
imp 247 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 14697 6762
imp 21096 21097
imp 14641 104
imp 1194 21099
all 21100
spec 1451 590 3680
spec 21101 127 21102
spec 21098 1 21103
mp 21072 21104 3680
= 633 8428
imp 21106 89
all 21107
imp 21108 89
+ 8433 127
= 17 21110
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
imp 21109 21115
imp 21116 89
imp 21117 89
imp 8427 21118
imp 21119 89
imp 21120 89
imp 247 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
+ 794 590
= 1119 21130
= 4750 13569
= 127 761
imp 21132 21133
= 5558 13
= 435 5
imp 21135 21136
all 21137
spec 46 112 3680
spec 21138 590 21139
spec 21134 794 21140
= 10094 1
+ 904 761
= 1 21143
refl 21130
law 21145
subst 21144 21130 904 3680 21146
subst 21142 904 21130 21147 3680
mp 21131 21141 21148
subst 21129 112 590 21149 3680
mp 10454 21105 21150
subst 12508 127 1 21151 12530
subst 21048 1 127 21152 3680
subst 20984 5 435 21046 21153
subst 20871 17 583 20982 21154
intro 21155
mp 1196 3680 3680
intro 21157
intro 21158
mp 1198 3680 21159
intro 21160
dne 21161
mp 1196 21156 21162
intro 21163
mp 1009 3680 3680
intro 21165
intro 21166
mp 1198 3680 21167
intro 21168
dne 21169
mp 1009 21164 21170
intro 21171
mp 1199 3680 3680
intro 21173
intro 21174
mp 1201 3680 21175
intro 21176
dne 21177
mp 1199 21172 21178
intro 21179
mp 1194 3680 3680
intro 21181
intro 21182
mp 1201 3680 21183
intro 21184
dne 21185
mp 1194 21180 21186
intro 21187
mp 1202 3680 3680
intro 21189
intro 21190
mp 1204 3680 21191
intro 21192
dne 21193
mp 1202 21188 21194
intro 21195
mp 1157 3680 3680
intro 21197
intro 21198
mp 1204 3680 21199
intro 21200
dne 21201
mp 1157 21196 21202
intro 21203
mp 1205 3680 3680
intro 21205
intro 21206
mp 1207 3680 21207
intro 21208
dne 21209
mp 1205 21204 21210
intro 21211
mp 1120 3680 3680
intro 21213
intro 21214
mp 1207 3680 21215
intro 21216
dne 21217
mp 1120 21212 21218
intro 21219
mp 1208 21220 3680
mp 20869 3680 21221
intro 21222
gen 21223
mp 1210 3680 21224
intro 21225
dne 21226
mp 20867 3680 21227
intro 21228
gen 21229
mp 1213 3680 21230
intro 21231
dne 21232
mp 20865 3680 21233
intro 21234
gen 21235
mp 1216 3680 21236
intro 21237
dne 21238
mp 20864 3680 21239
intro 21240
gen 21241
mp 1219 20863 21242
intro 21243
dne 21244
intro 21245
intro 21246
intro 21247
intro 21248
intro 21249
gen 21250
gen 21251
gen 21252
gen 21253
gen 21254
gen 21255
gen 21256
mp 1464 20853 21257
intro 21258
= 633 17856
imp 21260 89
all 21261
imp 21262 89
+ 17861 127
= 17 21264
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
imp 21263 21269
imp 21270 89
imp 21271 89
imp 17854 21272
imp 21273 89
imp 21274 89
imp 247 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 17881 104
imp 21283 21284
all 21285
all 21286
imp 1451 21287
all 21288
imp 1351 104
imp 1292 21290
all 21291
all 21292
ind 1451
spec 1353 5 3680
mp 1292 21295 3680
subst 5738 51 1 17842 21296
intro 21297
intro 21298
gen 21299
gen 21300
mp 21293 21294 21301
= 17 374
imp 21303 89
imp 1009 21304
imp 21305 89
imp 21306 89
all 21307
= 169 913
imp 21309 89
all 21310
imp 21311 89
imp 21312 286
all 21313
all 21314
* 8622 5
s 21316
= 736 21317
imp 21318 89
all 21319
imp 21320 89
* 1 21317
+ 21322 112
= 17 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21321 21328
imp 21329 89
imp 21330 89
imp 21315 21331
imp 21332 89
imp 21333 89
imp 247 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
= 5 642
imp 21343 89
imp 11036 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21342 21349
spec 1422 17 3680
spec 21350 5 21351
mp 21283 21352 3680
= 17 642
imp 21354 89
imp 11036 21355
imp 21356 89
imp 21357 89
all 21358
= 633 21317
imp 21360 89
all 21361
imp 21362 89
+ 21322 127
= 17 21364
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
imp 21363 21369
imp 21370 89
imp 21371 89
imp 21315 21372
imp 21373 89
imp 21374 89
imp 247 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
all 21381
imp 21382 89
= 736 3354
imp 21384 89
all 21385
imp 21386 89
+ 3359 112
= 17 21388
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
imp 21387 21393
imp 21394 89
imp 21395 89
imp 3351 21396
imp 21397 89
imp 21398 89
imp 247 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
= 5 18034
imp 21408 89
imp 13257 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 21407 21414
spec 1422 112 3680
spec 21415 5 21416
mp 21383 21417 3680
= 6763 1
mp 21354 3680 3680
intro 21420
intro 21421
mp 21356 3680 21422
intro 21423
dne 21424
subst 13157 17 642 21425 13169
= 6763 18034
imp 13257 5738
imp 940 21428
imp 8479 104
imp 1830 21430
all 21431
spec 21432 5 3680
spec 21429 1 21433
= 112 639
imp 21435 89
imp 975 21436
intro 10023
intro 21438
mp 21437 3680 21439
intro 21440
dne 21441
mp 975 21434 21442
mp 11036 3680 3680
intro 21444
intro 21445
mp 21356 3680 21446
intro 21447
dne 21448
mp 11036 21443 21449
refl 639
law 21451
subst 21427 5 1 21450 21452
subst 21419 642 17 21426 21453
mp 21435 3680 3680
intro 21455
intro 21456
mp 21437 3680 21457
intro 21458
dne 21459
subst 17573 639 17 21454 21460
mp 16753 3680 21461
intro 21462
gen 21463
mp 21359 21418 21464
intro 21465
dne 21466
mp 37 3680 21467
intro 21468
gen 21469
mp 21308 21353 21470
intro 21471
dne 21472
intro 21473
intro 21474
gen 21475
gen 21476
intro 21477
gen 21478
mp 21289 21302 21479
mp 1452 21259 21480
intro 21481
imp 21308 89
= 112 642
imp 21484 89
imp 11036 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
s 6763
= 7 21491
imp 21492 89
all 21493
imp 21494 89
* 1 21491
+ 21496 5
= 112 21497
imp 21498 89
all 21499
imp 21500 89
imp 21501 89
imp 21495 21502
imp 21503 89
imp 21504 89
all 21505
= 435 259
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
imp 257 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
all 21516
spec 406 5 3680
spec 21517 1 21518
spec 404 112 21519
= 127 18034
imp 21521 89
imp 13257 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
spec 21525 1 3680
= 127 240
imp 21529 89
all 21530
imp 21531 89
imp 21532 89
imp 238 21533
imp 21534 89
= 583 259
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 257 21540
imp 21541 89
= 583 278
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
imp 276 21547
imp 21548 89
imp 21542 21549
imp 979 21550
all 21551
all 21552
= 169 984
imp 21554 89
all 21555
imp 21556 89
+ 989 17
= 127 21558
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
imp 21557 21563
imp 21564 89
imp 21565 89
imp 21553 21566
imp 21567 89
imp 21568 89
imp 21535 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
spec 11034 17 3680
s 4829
= 232 21576
imp 21577 89
all 21578
imp 21579 89
* 1 21576
+ 21581 51
= 112 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 21580 21587
imp 21588 89
* 270 127
s 21590
= 269 21591
imp 21592 89
all 21593
imp 21594 89
* 1 21591
+ 21596 267
= 435 21597
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 21595 21602
imp 21603 89
imp 818 21604
imp 1382 21605
all 21606
all 21607
imp 21608 21505
imp 21609 89
imp 21610 89
imp 21589 21611
imp 21612 89
spec 21572 5 3680
mp 21589 3680 3680
= 7 455
imp 21616 89
all 21617
imp 21618 89
* 1 455
+ 21620 5
= 583 21621
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
imp 21619 21626
imp 21627 89
+ 8428 1
* 15934 435
s 21630
= 21629 21631
imp 21632 89
all 21633
imp 21634 89
* 1 21631
+ 21636 2320
= 583 21637
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 21635 21642
imp 21643 89
imp 21628 21644
imp 5448 21645
* 270 583
s 21647
= 269 21648
imp 21649 89
all 21650
imp 21651 89
* 1 21648
+ 21653 267
= 590 21654
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21652 21659
imp 21660 89
imp 599 21661
imp 3348 21662
all 21663
spec 21664 5 3680
spec 21646 1 21665
= 2678 948
imp 21667 89
all 21668
imp 21669 89
= 736 5
imp 21671 89
all 21672
imp 21673 89
imp 3827 21674
imp 5657 21675
imp 108 16761
imp 16173 21677
all 21678
spec 125 6 3680
spec 21679 583 21680
spec 21676 844 21681
mp 1382 21682 3680
spec 102 583 3680
mp 21670 21683 21684
mp 17851 21666 21685
mp 818 21686 3680
intro 21687
intro 21688
gen 21689
gen 21690
mp 21608 3680 21691
mp 21504 21692 3680
intro 21693
mp 21610 21615 21694
intro 21695
mp 21613 21614 21696
intro 21697
mp 21574 21575 21698
intro 21699
mp 11036 3680 21700
+ 1387 1
* 1653 17
s 21703
= 21702 21704
imp 21705 89
all 21706
imp 21707 89
* 1 21704
+ 21709 1386
= 112 21710
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 21708 21715
imp 21716 89
= 633 21704
imp 21718 89
all 21719
imp 21720 89
+ 21709 127
= 112 21722
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
imp 21721 21727
imp 21728 89
* 8622 112
s 21730
= 912 21731
imp 21732 89
all 21733
imp 21734 89
* 1 21731
+ 21736 435
= 127 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21735 21742
imp 21743 89
= 7 21731
imp 21745 89
all 21746
imp 21747 89
+ 21736 5
= 127 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21748 21754
imp 21755 89
imp 21756 17573
imp 21744 21757
* 3352 127
s 21759
= 169 21760
imp 21761 89
all 21762
imp 21763 89
* 1 21760
+ 21765 17
= 435 21766
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
imp 21764 21771
imp 21772 89
= 7 21760
imp 21774 89
all 21775
imp 21776 89
+ 21765 5
= 435 21778
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
imp 21777 21783
imp 21784 89
imp 21785 104
imp 21773 21786
all 21787
= 169 455
imp 21789 89
all 21790
imp 21791 89
+ 21620 17
= 583 21793
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 21792 21798
imp 21799 89
imp 21628 104
imp 21800 21801
all 21802
all 21803
= 590 533
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 531 21809
imp 21810 89
= 590 688
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
imp 687 21816
imp 21817 89
imp 21818 104
imp 21811 21819
all 21820
all 21821
all 21822
spec 701 17 3680
spec 21823 5 21824
spec 21804 632 21825
spec 21788 112 21826
spec 21758 642 21827
mp 21729 21828 3680
= 912 634
imp 21830 89
all 21831
imp 21832 89
= 3254 844
imp 21834 89
all 21835
imp 21836 89
s 6765
= 7 21838
imp 21839 89
all 21840
imp 21841 89
* 1 21838
+ 21843 5
= 127 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 21842 21849
imp 21850 89
+ 984 1
= 21852 21731
imp 21853 89
all 21854
imp 21855 89
+ 21736 983
= 127 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21856 21862
imp 21863 89
imp 21851 21864
imp 21837 21865
imp 17851 21605
all 21867
spec 21868 127 3680
spec 21866 1 21869
spec 92 632 3680
mp 21833 21870 21871
mp 21504 21872 3680
mp 21717 21829 21873
mp 21484 21701 21874
intro 21875
mp 21487 21528 21876
intro 21877
mp 21527 3680 21878
intro 21879
gen 21880
mp 21506 21520 21881
intro 21882
dne 21883
intro 21884
mp 1366 3680 3680
intro 21886
intro 21887
mp 1368 3680 21888
intro 21889
dne 21890
mp 1366 21885 21891
intro 21892
mp 851 3680 3680
intro 21894
intro 21895
mp 1368 3680 21896
intro 21897
dne 21898
mp 851 21893 21899
intro 21900
mp 1369 3680 3680
intro 21902
intro 21903
mp 1371 3680 21904
intro 21905
dne 21906
mp 1369 21901 21907
intro 21908
mp 247 3680 3680
intro 21910
intro 21911
mp 1371 3680 21912
intro 21913
dne 21914
mp 247 21909 21915
intro 21916
mp 1372 21917 3680
mp 21490 3680 21918
intro 21919
gen 21920
mp 1374 3680 21921
intro 21922
dne 21923
mp 21483 3680 21924
intro 21925
gen 21926
mp 1377 3680 21927
intro 21928
dne 21929
intro 21930
gen 21931
gen 21932
mp 1423 21482 21933
intro 21934
= 5 51
= 17 51
= 633 21576
imp 21938 89
all 21939
imp 21940 89
+ 21581 127
= 112 21942
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
imp 21941 21947
imp 21948 89
= 7 21576
imp 21950 89
all 21951
imp 21952 89
+ 21581 5
= 112 21954
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
imp 21953 21959
imp 21960 89
imp 21961 4802
imp 21949 21962
s 7926
= 169 21964
imp 21965 89
all 21966
imp 21967 89
* 1 21964
+ 21969 17
= 127 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21968 21975
imp 21976 89
= 7 21964
imp 21978 89
all 21979
imp 21980 89
+ 21969 5
= 127 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21981 21987
imp 21988 89
imp 21989 104
imp 21977 21990
all 21991
= 583 533
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 531 21997
imp 21998 89
= 583 688
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 687 22004
imp 22005 89
imp 22006 104
imp 21999 22007
all 22008
all 22009
all 22010
spec 701 5 3680
spec 22011 1 22012
spec 699 0 22013
spec 21992 17 22014
spec 21963 51 22015
mp 1339 22016 3680
mp 247 22017 3680
intro 22018
mp 1339 3680 3680
intro 22020
intro 22021
mp 1341 3680 22022
intro 22023
dne 22024
mp 1339 22019 22025
intro 22026
mp 289 3680 3680
intro 22028
intro 22029
mp 1341 3680 22030
intro 22031
dne 22032
mp 289 22027 22033
intro 22034
mp 1342 3680 3680
intro 22036
intro 22037
mp 1344 3680 22038
intro 22039
dne 22040
mp 1342 22035 22041
intro 22042
mp 1344 3680 21912
intro 22044
dne 22045
mp 247 22043 22046
intro 22047
mp 1345 22048 3680
mp 21937 3680 22049
intro 22050
gen 22051
mp 1347 3680 22052
intro 22053
dne 22054
mp 21936 3680 22055
intro 22056
gen 22057
mp 1350 3680 22058
intro 22059
dne 22060
intro 22061
gen 22062
mp 1354 21935 22063
intro 22064
imp 204 89
spec 630 1 3680
spec 629 5 22067
mp 22066 22068 3680
mp 186 3680 22069
intro 22070
dne 22071
intro 22072
gen 22073
gen 22074
mp 1327 22065 22075
intro 22076
imp 251 1241
= 2 17
imp 22079 89
all 22080
imp 22081 89
= 1243 435
imp 940 1301
imp 22084 89
imp 22085 89
imp 22083 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 22082 22100
imp 22101 89
imp 22078 22102
imp 22103 89
* 55 51
= 22105 1
+ 0 5
= 22107 5
+ 0 17
= 22109 17
= 22105 5
= 736 0
imp 22112 89
all 22113
imp 22114 89
imp 22115 1241
= 2 112
imp 22117 89
all 22118
imp 22119 89
= 1243 583
imp 1080 1301
imp 22122 89
imp 22123 89
imp 22121 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 22120 22138
imp 22139 89
imp 22116 22140
imp 22141 89
imp 22111 22142
imp 1412 22143
imp 301 22144
imp 1447 22145
imp 22110 22146
= 1243 112
= 633 0
imp 22149 89
all 22150
imp 22151 89
imp 22152 1241
= 2 127
imp 22154 89
all 22155
imp 22156 89
= 1243 590
imp 1806 1301
imp 22159 89
imp 22160 89
imp 22158 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 22157 22175
imp 22176 89
imp 22153 22177
imp 22178 89
imp 1294 22179
imp 1009 22180
imp 1292 22181
imp 15787 22182
imp 22148 22183
all 22184
+ 0 127
= 22186 127
= 912 0
imp 22188 89
all 22189
imp 22190 89
imp 22191 1241
= 2 435
imp 22193 89
all 22194
imp 22195 89
= 1243 761
imp 1513 1301
imp 22198 89
imp 22199 89
imp 22197 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22196 22214
imp 22215 89
imp 22192 22216
imp 22217 89
imp 1294 22218
imp 11036 22219
imp 1292 22220
imp 1268 22221
imp 22187 22222
all 22223
all 22224
= 3254 0
imp 22226 89
all 22227
imp 22228 89
imp 22229 1241
= 2 583
imp 22231 89
all 22232
imp 22233 89
= 1243 794
imp 3288 1301
imp 22236 89
imp 22237 89
imp 22235 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22234 22252
imp 22253 89
imp 22230 22254
imp 22255 89
imp 1294 22256
imp 1009 22257
imp 1292 22258
imp 940 22259
imp 22083 22260
all 22261
all 22262
all 22263
= 1107 0
imp 22265 89
all 22266
imp 22267 89
imp 22268 1112
= 2 590
imp 22270 89
all 22271
imp 22272 89
= 1243 904
imp 1292 1200
imp 22275 89
imp 22276 89
imp 1157 22277
imp 22278 89
imp 22279 89
imp 22274 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22273 22294
imp 22295 89
imp 22269 22296
imp 22297 89
imp 1106 22298
imp 1009 22299
imp 1292 22300
imp 1080 22301
imp 22121 22302
all 22303
all 22304
all 22305
all 22306
spec 17520 0 17521
spec 22307 51 22308
spec 22264 5 22309
spec 22225 1 22310
spec 22185 51 22311
spec 22147 1 22312
spec 3 5 3680
mp 22108 22313 22314
mp 843 22315 3680
mp 301 22316 3680
mp 843 22317 3680
* 233 51
= 22319 1
= 22319 52
refl 22105
law 22322
subst 22321 55 1 20242 22323
subst 22320 52 1 7761 22324
mp 22106 22318 22325
mp 22104 3680 22326
intro 22327
gen 22328
mp 887 15704 22329
intro 22330
dne 22331
gen 22332
mp 1323 22077 22333
intro 22334
spec 181 583 3680
imp 2682 3722
imp 6286 22337
imp 108 3933
imp 11114 22339
all 22340
spec 125 844 3680
spec 22341 435 22342
spec 22338 583 22343
mp 1111 22344 3680
mp 1118 22345 20862
mp 17440 22336 22346
intro 22347
dne 22348
intro 22349
mp 1113 3680 22350
+ 761 583
= 22352 794
imp 8479 10470
imp 22354 89
imp 22355 89
imp 2178 22356
imp 22357 89
imp 22358 89
imp 3288 22359
imp 22360 89
imp 22361 89
imp 22353 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
spec 1218 112 3680
+ 590 435
= 22375 761
= 1107 1488
imp 22377 89
all 22378
imp 22379 89
+ 1493 590
= 17 22381
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 22380 22386
imp 22387 89
imp 22388 89
imp 1485 22389
imp 22390 89
imp 22391 89
imp 247 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 18772 89
imp 13257 22401
imp 22402 89
imp 22403 89
imp 1548 22404
imp 22405 89
imp 22406 89
imp 22400 22407
imp 22408 89
imp 22409 89
imp 22376 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
imp 22415 89
all 22416
imp 22417 89
spec 22371 17 3680
imp 18765 89
imp 11036 22420
imp 22421 89
imp 22422 89
imp 1080 22423
imp 22424 89
imp 22425 89
imp 11232 22426
imp 22427 89
imp 22428 89
imp 11525 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
spec 22416 5 3680
spec 22432 1 3680
mp 1044 3680 3680
mp 1080 3680 3680
mp 1106 21165 3680
intro 22439
mp 1627 10607 22440
intro 22441
mp 1744 22438 22442
intro 22443
mp 1747 22437 22444
intro 22445
mp 1750 22436 22446
intro 22447
mp 22434 22435 22448
intro 22449
mp 22418 22419 22450
intro 22451
mp 22373 22374 22452
intro 22453
intro 22454
mp 1221 22351 22455
intro 22456
intro 22457
intro 22458
intro 22459
intro 22460
intro 22461
gen 22462
gen 22463
gen 22464
gen 22465
gen 22466
gen 22467
gen 22468
mp 1236 22335 22469
intro 22470
intro 16089
mp 901 3680 22472
spec 181 5 3680
imp 108 21674
imp 1741 22475
spec 21679 1 21680
spec 22476 5 22477
mp 186 22478 3680
mp 204 22479 3680
mp 17289 22474 22480
intro 22481
dne 22482
intro 22483
mp 1036 22473 22484
intro 22485
intro 22486
gen 22487
gen 22488
mp 1042 22471 22489
intro 22490
imp 358 350
spec 206 5 3680
spec 22492 1 22493
mp 200 22494 3680
imp 9859 89
spec 9858 1 3680
intro 3680
mp 890 3680 22498
mp 117 3680 3680
intro 22500
dne 22501
intro 22502
mp 891 22499 22503
intro 22504
mp 894 22497 22505
intro 22506
mp 22496 3680 22507
intro 22508
gen 22509
mp 203 22495 22510
intro 22511
dne 22512
mp 897 3680 22513
intro 22514
= 4859 5
imp 204 22516
imp 108 900
imp 22518 89
imp 22517 22519
imp 22520 89
spec 895 0 3680
= 4861 1
spec 214 1 3680
spec 213 5 22524
mp 204 22525 3680
mp 108 22526 3680
subst 22523 1 5 22527 4865
intro 22528
mp 22517 3680 22529
mp 22518 22530 22472
intro 22531
mp 22521 22522 22532
intro 22533
mp 897 3680 22534
intro 22535
mp 200 22515 22536
intro 22537
dne 22538
gen 22539
gen 22540
mp 899 22491 22541
intro 22542
imp 1378 89
all 22544
imp 22545 89
imp 888 22546
all 22547
imp 1351 89
all 22549
imp 22550 89
ind 888
spec 22549 51 3680
mp 301 22553 3680
intro 22554
mp 22551 22552 22555
imp 17881 89
all 22557
imp 22558 89
spec 22557 58 3680
s 12691
+ 22561 1
= 22562 17856
imp 22563 89
all 22564
imp 22565 89
+ 17861 12691
= 17 22567
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
imp 22566 22572
imp 22573 89
imp 22574 89
imp 17854 22575
imp 22576 89
imp 22577 89
imp 247 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 1412 22586
spec 884 5 3680
spec 22587 1 22588
mp 843 22589 3680
mp 882 22560 22590
intro 22591
mp 22559 3680 22592
intro 22593
gen 22594
mp 887 3680 22595
intro 22596
dne 22597
intro 22598
gen 22599
mp 22548 22556 22600
mp 889 22543 22601
intro 22602
* 634 127
s 22604
+ 22605 1
= 22606 17856
imp 22607 89
all 22608
imp 22609 89
+ 17861 22604
= 17 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22610 22616
imp 22617 89
imp 22618 89
imp 17854 22619
imp 22620 89
imp 22621 89
imp 247 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
* 844 435
s 22631
+ 22632 1
= 22633 21317
imp 22634 89
all 22635
imp 22636 89
+ 21322 22631
= 17 22638
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22637 22643
imp 22644 89
imp 22645 89
imp 21315 22646
imp 22647 89
imp 22648 89
imp 247 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
= 7 452
imp 22658 89
all 22659
imp 22660 89
* 1 452
+ 22662 5
= 583 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 22661 22668
imp 22669 89
imp 22670 266
imp 21312 22671
all 22672
all 22673
imp 22674 89
imp 22645 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
all 22681
imp 599 266
imp 3348 22683
all 22684
all 22685
imp 22686 89
imp 21395 22687
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
* 369 17
= 794 763
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 760 22701
imp 22702 89
imp 22703 266
imp 754 22704
all 22705
all 22706
imp 22707 89
imp 750 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
all 22716
all 22717
spec 786 5 3680
spec 22718 1 22719
spec 784 369 22720
spec 22695 22696 22721
* 948 583
s 22723
+ 22724 1
= 22725 3354
imp 22726 89
all 22727
imp 22728 89
+ 3359 22723
= 17 22730
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 22729 22735
imp 22736 89
imp 22737 89
imp 3351 22738
imp 22739 89
imp 22740 89
imp 247 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
* 913 590
s 22750
+ 22751 1
= 22752 3513
imp 22753 89
all 22754
imp 22755 89
+ 3518 22750
= 17 22757
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
imp 22756 22762
imp 22763 89
imp 22764 89
imp 3510 22765
imp 22766 89
imp 22767 89
imp 247 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
= 112 240
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 238 22781
imp 22782 89
= 435 278
imp 22784 89
all 22785
imp 22786 89
imp 22787 89
imp 276 22788
imp 22789 89
imp 21513 22790
imp 3348 22791
all 22792
all 22793
= 112 22730
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 22729 22799
imp 22800 89
imp 22801 89
imp 22794 22802
imp 22803 89
imp 22804 89
imp 22783 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
spec 22774 5 3680
spec 22808 1 3680
= 232 21964
imp 22813 89
all 22814
imp 22815 89
+ 21969 51
= 127 22817
imp 22818 89
all 22819
imp 22820 89
imp 22821 89
imp 22816 22822
imp 22823 89
= 302 844
imp 22825 89
all 22826
imp 22827 89
= 302 948
imp 22829 89
all 22830
imp 22831 89
* 51 127
s 22833
= 7 22834
imp 22835 89
all 22836
imp 22837 89
* 1 22834
+ 22839 5
= 435 22840
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
imp 22838 22845
imp 22846 89
imp 22847 21961
imp 22832 22848
spec 22673 0 3680
spec 22849 51 22850
spec 306 435 3680
mp 22828 22851 22852
mp 22824 22853 3680
mp 247 3680 22854
= 5 590
imp 22856 89
* 270 435
s 22858
= 269 22859
imp 22860 89
all 22861
imp 22862 89
* 1 22859
+ 22864 267
= 583 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 22863 22870
imp 22871 89
= 16650 913
imp 22873 89
all 22874
imp 22875 89
= 15935 1053
imp 22877 89
all 22878
imp 22879 89
* 15934 583
s 22881
= 7 22882
imp 22883 89
all 22884
imp 22885 89
* 1 22882
+ 22887 5
= 590 22888
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22886 22893
imp 22894 89
* 15934 127
s 22896
= 7 22897
imp 22898 89
all 22899
imp 22900 89
* 1 22897
+ 22902 5
= 435 22903
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 22901 22908
imp 22909 89
imp 22895 22910
imp 22880 22911
imp 770 22670
imp 3507 22913
all 22914
spec 22915 6 3680
spec 22912 58 22916
= 15935 6
imp 22918 89
all 22919
imp 22920 89
imp 21674 22921
spec 175 6 3680
spec 22922 590 22923
mp 979 22924 3680
mp 22876 22917 22925
= 736 794
imp 22927 89
all 22928
imp 22929 89
* 369 583
s 22931
= 7 22932
imp 22933 89
all 22934
imp 22935 89
* 1 22932
+ 22937 5
= 590 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
imp 22936 22943
imp 22944 89
= 21629 22882
imp 22946 89
all 22947
imp 22948 89
+ 22887 2320
= 590 22950
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
imp 22949 22955
imp 22956 89
imp 22945 22957
imp 22930 22958
* 270 590
s 22960
= 269 22961
imp 22962 89
all 22963
imp 22964 89
* 1 22961
+ 22966 267
= 761 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
imp 22965 22972
imp 22973 89
imp 770 22974
imp 908 22975
all 22976
spec 22977 5 3680
spec 22959 1 22978
mp 979 22979 3680
all 22915
imp 1927 804
all 22982
all 22983
= 736 1053
imp 22985 89
all 22986
imp 22987 89
imp 695 22945
imp 22988 22989
imp 22984 22990
* 168 794
s 22992
= 7 22993
imp 22994 89
all 22995
imp 22996 89
* 1 22993
+ 22998 5
= 904 22999
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
imp 22997 23004
imp 23005 89
imp 23006 770
imp 1593 23007
all 23008
all 23009
imp 22670 770
imp 3507 23011
imp 23010 23012
all 23013
* 168 904
s 23015
= 7 23016
imp 23017 89
all 23018
imp 23019 89
* 1 23016
+ 23021 5
= 1045 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 23020 23027
imp 23028 89
imp 23029 803
imp 582 23030
all 23031
all 23032
imp 599 803
imp 811 23034
imp 23033 23035
all 23036
all 23037
* 168 1045
s 23039
= 7 23040
imp 23041 89
all 23042
imp 23043 89
* 1 23040
+ 23045 5
= 1166 23046
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 23044 23051
imp 23052 89
= 904 592
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 589 23058
imp 23059 89
imp 23053 23060
imp 582 23061
all 23062
all 23063
= 761 714
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
imp 712 23069
imp 23070 89
imp 23071 23006
imp 811 23072
imp 23064 23073
all 23074
all 23075
all 23076
* 168 1166
s 23078
= 7 23079
imp 23080 89
all 23081
imp 23082 89
* 1 23079
+ 23084 5
= 1129 23085
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23083 23090
imp 23091 89
imp 23092 599
imp 582 23093
all 23094
all 23095
imp 818 23029
imp 811 23097
imp 23096 23098
all 23099
all 23100
all 23101
all 23102
= 1158 796
imp 23104 89
all 23105
imp 23106 89
imp 23107 89
imp 793 23108
imp 23109 89
imp 23110 599
imp 582 23111
all 23112
all 23113
= 1166 592
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
imp 589 23119
imp 23120 89
imp 818 23121
imp 811 23122
imp 23114 23123
all 23124
all 23125
all 23126
all 23127
all 23128
spec 827 435 3680
spec 23129 127 23130
spec 23103 112 23131
spec 23077 17 23132
spec 23038 948 23133
spec 23014 5 23134
spec 22991 1 23135
mp 22981 23136 3680
mp 21312 23137 3680
mp 266 23138 3680
mp 22670 22980 23139
mp 22872 22926 23140
intro 23141
imp 5738 89
imp 23143 21674
imp 121 23144
spec 210 5 3680
spec 23145 590 23146
= 736 6
imp 23148 89
all 23149
imp 23150 89
imp 23151 121
spec 338 5 3680
spec 23152 590 23153
mp 21312 23154 3680
mp 11050 23147 23155
mp 22857 23156 3680
mp 979 23142 23157
mp 285 3680 23158
intro 23159
s 4815
+ 23161 1
s 6
* 23163 127
s 23164
= 23162 23165
imp 23166 89
all 23167
imp 23168 89
* 1 23165
+ 23170 4815
= 435 23171
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
imp 23169 23176
imp 23177 89
subst 10404 5 590 3680 10464
+ 1055 1
* 1931 127
s 23181
= 23180 23182
imp 23183 89
all 23184
imp 23185 89
* 1 23182
+ 23187 1054
= 435 23188
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 23186 23193
imp 23194 89
= 7 18038
imp 23196 89
all 23197
imp 23198 89
* 1 18038
+ 23200 5
= 127 23201
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
imp 23199 23206
imp 23207 89
= 1107 18038
imp 23209 89
all 23210
imp 23211 89
+ 23200 590
= 127 23213
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
imp 23212 23218
imp 23219 89
= 3718 18064
imp 23221 89
all 23222
imp 23223 89
* 1 18064
+ 23225 761
= 435 23226
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
imp 23224 23231
imp 23232 89
= 7 18064
imp 23234 89
all 23235
imp 23236 89
+ 23225 5
= 435 23238
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
imp 23237 23243
imp 23244 89
imp 23245 20945
imp 23233 23246
= 169 13763
imp 23248 89
all 23249
imp 23250 89
* 1 13763
+ 23252 17
= 583 23253
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
imp 23251 23258
imp 23259 89
= 7 13763
imp 23261 89
all 23262
imp 23263 89
+ 23252 5
= 583 23265
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
imp 23264 23270
imp 23271 89
imp 23272 104
imp 23260 23273
all 23274
= 169 22932
imp 23276 89
all 23277
imp 23278 89
+ 22937 17
= 590 23280
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
imp 23279 23285
imp 23286 89
imp 22945 104
imp 23287 23288
all 23289
all 23290
= 761 533
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
imp 531 23296
imp 23297 89
= 761 688
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 687 23303
imp 23304 89
imp 23305 104
imp 23298 23306
all 23307
all 23308
all 23309
spec 701 112 3680
spec 23310 17 23311
spec 23291 590 23312
spec 23275 583 23313
spec 23247 1 23314
= 1107 7962
imp 23316 89
all 23317
imp 23318 89
* 1 7962
+ 23320 590
= 583 23321
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
imp 23319 23326
imp 23327 89
= 3718 913
imp 23329 89
all 23330
imp 23331 89
= 3929 1053
imp 23333 89
all 23334
imp 23335 89
= 7 8045
imp 23337 89
all 23338
imp 23339 89
* 1 8045
+ 23341 5
= 590 23342
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
imp 23340 23347
imp 23348 89
imp 23349 23245
imp 23336 23350
spec 22915 590 3680
spec 23351 583 23352
spec 92 948 3680
mp 23332 23353 23354
mp 23328 23355 3680
mp 23220 23315 23356
= 169 496
imp 23358 89
all 23359
imp 23360 89
* 1 496
+ 23362 17
= 435 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
imp 23361 23368
imp 23369 89
subst 23370 5 590 3680 3680
mp 23208 23357 23371
subst 23195 583 1 23372 3680
subst 23178 590 5 23179 23373
mp 285 3680 23374
intro 23375
mp 22857 23160 23376
intro 23377
dne 23378
intro 23379
intro 23380
gen 23381
gen 23382
mp 21315 3680 23383
mp 22645 23384 3680
intro 23385
mp 22648 22855 23386
intro 23387
mp 22651 22812 23388
intro 23389
mp 22810 22811 23390
intro 23391
intro 23392
mp 22674 3680 3680
intro 23394
intro 23395
mp 22676 3680 23396
intro 23397
dne 23398
mp 22674 23393 23399
intro 23400
mp 22645 3680 3680
intro 23402
intro 23403
mp 22676 3680 23404
intro 23405
dne 23406
mp 22645 23401 23407
intro 23408
mp 22677 23409 3680
mp 22776 3680 23410
intro 23411
gen 23412
mp 22679 3680 23413
intro 23414
dne 23415
mp 22749 3680 23416
intro 23417
gen 23418
mp 22682 22722 23419
intro 23420
dne 23421
intro 23422
mp 750 3680 3680
intro 23424
intro 23425
mp 833 3680 23426
intro 23427
dne 23428
mp 750 23423 23429
intro 23430
mp 831 3680 3680
intro 23432
intro 23433
mp 833 3680 23434
intro 23435
dne 23436
mp 831 23431 23437
intro 23438
mp 834 3680 3680
intro 23440
intro 23441
mp 836 3680 23442
intro 23443
dne 23444
mp 834 23439 23445
intro 23446
mp 836 3680 21912
intro 23448
dne 23449
mp 247 23447 23450
intro 23451
mp 837 23452 3680
mp 22657 3680 23453
intro 23454
gen 23455
mp 839 3680 23456
intro 23457
dne 23458
mp 22630 3680 23459
intro 23460
gen 23461
mp 842 3680 23462
intro 23463
dne 23464
intro 23465
gen 23466
gen 23467
mp 885 22603 23468
intro 23469
* 369 590
s 23471
= 7 23472
imp 23473 89
all 23474
imp 23475 89
* 1 23472
+ 23477 5
= 761 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23476 23483
imp 23484 89
imp 23485 89
all 23486
imp 803 89
all 23488
imp 23489 89
= 904 259
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 257 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
all 23500
spec 406 583 3680
spec 23501 435 23502
spec 23490 5 23503
= 169 23472
imp 23505 89
all 23506
imp 23507 89
+ 23477 17
= 761 23509
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
imp 23508 23514
imp 23515 89
* 632 761
s 23517
= 7 23518
imp 23519 89
all 23520
imp 23521 89
* 1 23518
+ 23523 5
= 794 23524
imp 23525 89
all 23526
imp 23527 89
imp 23528 89
imp 23522 23529
imp 23530 89
* 632 583
s 23532
= 169 23533
imp 23534 89
all 23535
imp 23536 89
* 1 23533
+ 23538 17
= 590 23539
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
imp 23537 23544
imp 23545 89
= 7 23533
imp 23547 89
all 23548
imp 23549 89
+ 23538 5
= 590 23551
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 23550 23556
imp 23557 89
imp 23558 104
imp 23546 23559
* 634 590
s 23561
= 169 23562
imp 23563 89
all 23564
imp 23565 89
* 1 23562
+ 23567 17
= 761 23568
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23566 23573
imp 23574 89
= 7 23562
imp 23576 89
all 23577
imp 23578 89
+ 23567 5
= 761 23580
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
imp 23579 23585
imp 23586 89
imp 23587 104
imp 23575 23588
all 23589
* 369 761
s 23591
= 169 23592
imp 23593 89
all 23594
imp 23595 89
* 1 23592
+ 23597 17
= 794 23598
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
imp 23596 23603
imp 23604 89
= 7 23592
imp 23606 89
all 23607
imp 23608 89
+ 23597 5
= 794 23610
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 23609 23615
imp 23616 89
imp 23617 104
imp 23605 23618
all 23619
all 23620
= 904 533
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 531 23626
imp 23627 89
= 904 688
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
imp 687 23633
imp 23634 89
imp 23635 104
imp 23628 23636
all 23637
all 23638
all 23639
spec 701 435 3680
spec 23640 127 23641
spec 23621 17 23642
spec 23590 1 23643
spec 23560 5 23644
imp 23531 23558
imp 1587 23646
imp 754 23007
all 23648
spec 23649 17 3680
spec 23647 1 23650
mp 1921 23651 3680
mp 23485 23652 3680
mp 21628 23645 23653
mp 21800 23654 3680
subst 23531 1 5 23655 3680
mp 23516 3680 23656
intro 23657
gen 23658
mp 23487 23504 23659
intro 23660
dne 23661
intro 23662
intro 23663
intro 23664
gen 23665
gen 23666
gen 23667
gen 23668
gen 23669
gen 23670
gen 23671
mp 828 23470 23672
intro 23673
imp 434 354
imp 315 23675
all 23676
+ 15714 1
= 23678 5
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 23677 23683
imp 23684 89
imp 23685 89
imp 315 23686
imp 23687 89
imp 23688 89
all 23689
= 15717 5
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
imp 357 23695
imp 23696 89
imp 23697 89
imp 315 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
spec 367 113 3680
spec 23703 5 23704
imp 803 266
imp 1382 23706
all 23707
all 23708
imp 23709 89
imp 1435 23710
imp 23711 89
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
all 23716
imp 23717 89
imp 770 721
imp 754 23719
all 23720
all 23721
imp 23722 89
all 23723
imp 6554 354
imp 315 23725
all 23726
imp 803 721
imp 1382 23728
all 23729
all 23730
imp 23731 89
all 23732
imp 23733 89
imp 2779 23734
imp 23727 23735
imp 315 23736
imp 23006 721
imp 582 23738
all 23739
all 23740
imp 23741 89
all 23742
imp 23743 89
imp 2682 23744
imp 357 23745
imp 315 23746
all 23747
= 1045 592
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 589 23753
imp 23754 89
imp 23755 721
imp 582 23756
all 23757
all 23758
imp 23759 89
all 23760
imp 23761 89
imp 3827 23762
imp 357 23763
imp 315 23764
all 23765
all 23766
spec 734 127 3680
spec 23767 112 23768
spec 23748 17 23769
spec 23737 1 23770
mp 315 23771 3680
mp 23677 23772 3680
= 2148 15714
imp 23774 89
all 23775
imp 23776 89
= 1114 1781
imp 23778 89
all 23779
imp 23780 89
imp 23694 2779
imp 23781 23782
= 2678 17
imp 23784 89
all 23785
imp 23786 89
imp 108 2682
imp 23787 23788
all 23789
spec 125 127 3680
spec 23790 7910 23791
spec 23783 1 23792
= 7910 7910
spec 23775 5 3680
refl 7910
law 23796
mp 23794 23795 23797
intro 23798
mp 23777 23793 23799
mp 23682 23800 3680
mp 2152 23773 23801
imp 23006 266
imp 979 23803
all 23804
all 23805
imp 23806 89
imp 15775 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
= 633 22561
imp 23816 89
all 23817
imp 23818 89
* 1 22561
+ 23820 127
= 5 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23819 23826
imp 23827 89
= 127 22663
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 22661 23833
imp 23834 89
= 112 22663
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
imp 22661 23840
imp 23841 89
imp 23835 23842
imp 1382 23843
all 23844
all 23845
imp 23846 89
imp 23828 23847
imp 23848 89
imp 23849 89
all 23850
imp 6554 487
imp 315 23852
all 23853
imp 12520 568
imp 315 23855
all 23856
s 13262
= 169 23858
imp 23859 89
all 23860
imp 23861 89
* 1 23858
+ 23863 17
= 5 23864
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
imp 23862 23869
imp 23870 89
= 435 592
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 589 23876
imp 23877 89
imp 23878 606
imp 979 23879
all 23880
all 23881
imp 23882 89
imp 23871 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 350 23888
imp 23857 23889
imp 564 23890
imp 350 439
imp 315 23892
all 23893
= 5 21793
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 21792 23899
imp 23900 89
= 583 763
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
imp 760 23906
imp 23907 89
= 112 763
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
imp 760 23913
imp 23914 89
imp 23908 23915
imp 582 23916
all 23917
all 23918
imp 23919 89
imp 23901 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 434 23925
imp 23894 23926
imp 430 23927
all 23928
spec 622 1 3680
spec 621 5 23930
spec 23929 112 23931
spec 23891 17 23932
mp 311 23933 3680
mp 23854 23934 3680
= 15717 17
imp 23936 89
all 23937
imp 23938 89
= 113 1781
imp 23940 89
all 23941
imp 23942 89
= 128 12907
imp 23944 89
all 23945
imp 23946 89
+ 12907 1
= 23948 5
imp 23949 89
all 23950
imp 23951 89
imp 23952 706
imp 23947 23953
imp 108 2152
imp 9868 23955
all 23956
spec 125 17 3680
spec 23957 15714 23958
spec 23954 5 23959
+ 17 435
= 23961 15714
spec 23941 435 3680
spec 6198 435 6199
mp 23962 23963 23964
intro 23965
mp 23943 23960 23966
mp 23939 23967 3680
mp 117 23935 23968
= 3254 950
imp 23970 89
all 23971
imp 23972 89
+ 955 583
= 17 23974
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
imp 23973 23979
imp 23980 89
imp 23029 266
imp 944 23982
all 23983
all 23984
imp 23985 89
imp 23981 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
spec 23992 1 3680
imp 803 23842
imp 1382 23996
all 23997
all 23998
imp 23999 89
imp 23828 24000
imp 24001 89
spec 23810 17 3680
mp 23828 3680 3680
= 435 22938
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
imp 22936 24009
imp 24010 89
= 127 22938
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
imp 22936 24016
imp 24017 89
imp 24011 24018
imp 5657 24019
= 435 763
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 760 24025
imp 24026 89
imp 23908 24027
imp 944 24028
all 24029
spec 24030 5 3680
spec 24020 1 24031
mp 1382 24032 3680
* 369 794
s 24034
= 7 24035
imp 24036 89
all 24037
imp 24038 89
* 1 24035
+ 24040 5
= 904 24041
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
imp 24039 24046
imp 24047 89
imp 24048 24011
imp 5657 24049
imp 23029 23908
imp 944 24051
all 24052
spec 24053 5 3680
spec 24050 1 24054
mp 1382 24055 3680
mp 803 24056 3680
mp 23835 24033 24057
intro 24058
intro 24059
gen 24060
gen 24061
mp 23999 24004 24062
intro 24063
mp 24002 24003 24064
intro 24065
mp 23812 23995 24066
intro 24067
intro 24068
mp 23846 3680 3680
intro 24070
intro 24071
mp 23848 3680 24072
intro 24073
dne 24074
mp 23846 24069 24075
intro 24076
intro 24004
intro 24078
mp 23848 3680 24079
intro 24080
dne 24081
mp 23828 24077 24082
intro 24083
mp 23849 24084 3680
mp 23994 3680 24085
intro 24086
gen 24087
mp 23851 23969 24088
intro 24089
dne 24090
mp 23815 3680 24091
intro 24092
gen 24093
mp 23724 23802 24094
intro 24095
dne 24096
intro 24097
mp 23682 3680 3680
intro 24099
intro 24100
mp 23684 3680 24101
intro 24102
dne 24103
mp 23682 24098 24104
intro 24105
mp 23677 3680 3680
intro 24107
intro 24108
mp 23684 3680 24109
intro 24110
dne 24111
mp 23677 24106 24112
intro 24113
mp 23685 3680 3680
intro 24115
intro 24116
mp 23687 3680 24117
intro 24118
dne 24119
mp 23685 24114 24120
intro 24121
mp 315 3680 3680
intro 24123
intro 24124
mp 23687 3680 24125
intro 24126
dne 24127
mp 315 24122 24128
intro 24129
mp 23688 24130 3680
mp 23718 3680 24131
intro 24132
gen 24133
mp 23690 23705 24134
intro 24135
dne 24136
gen 24137
gen 24138
gen 24139
gen 24140
mp 787 23674 24141
intro 24142
imp 770 23842
imp 10834 24144
all 24145
all 24146
imp 24147 89
all 24148
imp 24149 89
imp 350 24150
all 24151
spec 24151 5 3680
spec 92 5 3680
mp 17294 24153 24154
intro 24155
= 169 632
imp 24157 89
all 24158
imp 24159 89
imp 24160 24144
all 24161
all 24162
imp 24163 89
all 24164
imp 24165 89
imp 494 24166
imp 24151 24167
all 24168
imp 251 722
all 24170
all 24171
imp 24172 89
all 24173
imp 24174 89
imp 22082 24175
ind 24151
= 0 259
imp 24178 89
all 24179
imp 24180 89
imp 24181 89
imp 257 24182
imp 24183 89
imp 22670 24184
imp 251 24185
all 24186
all 24187
spec 24173 0 3680
imp 97 21674
imp 22115 24190
spec 21679 0 21680
spec 24191 5 24192
mp 251 24193 3680
spec 97 5 3680
mp 22082 24194 24195
mp 17289 22474 24196
intro 24197
dne 24198
intro 24199
intro 24200
gen 24201
gen 24202
mp 24188 24189 24203
intro 24204
intro 24205
mp 24176 24177 24206
mp 350 3680 3680
= 169 634
imp 24209 89
all 24210
imp 24211 89
imp 803 606
imp 24212 24213
all 24214
all 24215
imp 24216 89
all 24217
imp 24218 89
imp 22945 89
all 24220
imp 770 89
all 24222
imp 24223 89
= 794 259
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 257 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
all 24234
spec 406 435 3680
spec 24235 127 24236
spec 24224 5 24237
imp 23006 23915
imp 848 24239
all 24240
all 24241
imp 24242 89
all 24243
imp 24244 89
* 632 435
s 24246
= 169 24247
imp 24248 89
all 24249
imp 24250 89
* 1 24247
+ 24252 17
= 5 24253
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
imp 24251 24258
imp 24259 89
imp 24027 23915
imp 754 24261
all 24262
all 24263
imp 24264 89
imp 24260 24265
imp 24266 89
imp 24267 89
all 24268
= 302 435
imp 24270 89
all 24271
imp 24272 89
= 59 583
imp 24274 89
all 24275
imp 24276 89
imp 6554 24277
imp 315 24278
all 24279
* 634 583
s 24281
= 169 24282
imp 24283 89
all 24284
imp 24285 89
* 1 24282
+ 24287 17
= 5 24288
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 24286 24293
imp 24294 89
= 583 796
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 793 24300
imp 24301 89
= 112 796
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 793 24307
imp 24308 89
imp 24302 24309
imp 1382 24310
all 24311
all 24312
imp 24313 89
imp 24295 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 6554 24319
imp 24280 24320
imp 24273 24321
= 302 583
imp 24323 89
all 24324
imp 24325 89
= 59 590
imp 24327 89
all 24328
imp 24329 89
imp 350 24330
imp 315 24331
all 24332
= 5 23509
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 23508 24338
imp 24339 89
= 590 22999
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 22997 24345
imp 24346 89
= 112 22999
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
imp 22997 24352
imp 24353 89
imp 24347 24354
imp 582 24355
all 24356
all 24357
imp 24358 89
imp 24340 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 12520 24364
imp 24333 24365
imp 24326 24366
all 24367
= 761 592
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 589 24373
imp 24374 89
imp 24375 606
imp 582 24376
all 24377
all 24378
imp 24379 89
imp 578 24380
imp 24381 89
imp 24382 89
all 24383
imp 24384 89
imp 350 24385
imp 571 24386
imp 564 24387
all 24388
all 24389
spec 622 5 3680
spec 24390 112 24391
spec 24368 17 24392
spec 24322 1 24393
mp 430 24394 3680
= 8 590
imp 24396 89
all 24397
imp 24398 89
imp 24399 24277
imp 315 24400
spec 24401 1 3680
mp 315 24402 3680
imp 2152 108
imp 9863 24404
spec 125 1 3680
spec 124 112 24406
spec 24405 435 24407
mp 434 24408 3680
mp 16435 24409 3680
mp 12520 24403 24410
intro 24411
intro 24412
gen 24413
mp 442 24395 24414
imp 3827 108
imp 11050 24416
spec 124 583 24406
spec 24417 112 24418
* 632 590
s 24420
= 7 24421
imp 24422 89
all 24423
imp 24424 89
* 1 24421
+ 24426 5
= 761 24427
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
imp 24425 24432
imp 24433 89
= 8 761
imp 24435 89
all 24436
imp 24437 89
imp 24434 24438
imp 803 11893
all 24440
= 8 904
imp 24442 89
all 24443
imp 24444 89
imp 23497 24445
all 24446
all 24447
spec 627 583 3680
spec 24448 435 24449
spec 24441 17 24450
spec 24439 1 24451
mp 22945 24452 3680
mp 24399 24419 24453
mp 5051 24454 3680
mp 434 24415 24455
imp 23029 24309
imp 17851 24457
all 24458
all 24459
imp 24460 89
all 24461
imp 24462 89
spec 24461 1 3680
= 5 435
imp 24465 89
= 583 23610
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
imp 23609 24471
imp 24472 89
= 127 23610
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
imp 23609 24478
imp 24479 89
imp 24473 24480
imp 5602 24481
= 435 22999
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
imp 22997 24487
imp 24488 89
imp 24347 24489
imp 979 24490
all 24491
spec 24492 5 3680
spec 24482 1 24493
mp 754 24494 3680
* 369 904
s 24496
= 7 24497
imp 24498 89
all 24499
imp 24500 89
* 1 24497
+ 24502 5
= 1045 24503
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 24501 24508
imp 24509 89
imp 24510 24473
imp 5602 24511
imp 23053 24347
imp 979 24513
all 24514
spec 24515 5 3680
spec 24512 1 24516
mp 754 24517 3680
mp 23006 24518 3680
mp 24027 24495 24519
intro 24520
spec 23145 435 23146
spec 23152 435 23153
mp 848 24523 3680
mp 15467 24522 24524
mp 24466 24525 3680
mp 754 24521 24526
mp 23915 3680 24527
intro 24528
* 6 761
s 24530
= 169 24531
imp 24532 89
all 24533
imp 24534 89
* 1 24531
+ 24536 17
= 127 24537
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
imp 24535 24542
imp 24543 89
subst 10404 5 435 3680 10464
* 844 794
s 24546
= 7 24547
imp 24548 89
all 24549
imp 24550 89
* 1 24547
+ 24552 5
= 904 24553
imp 24554 89
all 24555
imp 24556 89
imp 24557 89
imp 24551 24558
imp 24559 89
* 948 761
s 24561
= 7 24562
imp 24563 89
all 24564
imp 24565 89
* 1 24562
+ 24567 5
= 127 24568
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 24566 24573
imp 24574 89
= 633 24547
imp 24576 89
all 24577
imp 24578 89
+ 24552 127
= 904 24580
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
imp 24579 24585
imp 24586 89
* 948 904
s 24588
= 912 24589
imp 24590 89
all 24591
imp 24592 89
* 1 24589
+ 24594 435
= 1045 24595
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
imp 24593 24600
imp 24601 89
= 7 24589
imp 24603 89
all 24604
imp 24605 89
+ 24594 5
= 1045 24607
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
imp 24606 24612
imp 24613 89
imp 24614 17573
imp 24602 24615
* 913 1045
s 24617
= 169 24618
imp 24619 89
all 24620
imp 24621 89
* 1 24618
+ 24623 17
= 1166 24624
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
imp 24622 24629
imp 24630 89
= 7 24618
imp 24632 89
all 24633
imp 24634 89
+ 24623 5
= 1166 24636
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 24635 24641
imp 24642 89
imp 24643 104
imp 24631 24644
all 24645
* 369 1166
s 24647
= 169 24648
imp 24649 89
all 24650
imp 24651 89
* 1 24648
+ 24653 17
= 1129 24654
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
imp 24652 24659
imp 24660 89
= 7 24648
imp 24662 89
all 24663
imp 24664 89
+ 24653 5
= 1129 24666
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 24665 24671
imp 24672 89
imp 24673 104
imp 24661 24674
all 24675
all 24676
= 1158 533
imp 24678 89
all 24679
imp 24680 89
imp 24681 89
imp 531 24682
imp 24683 89
= 1158 688
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
imp 687 24689
imp 24690 89
imp 24691 104
imp 24684 24692
all 24693
all 24694
all 24695
spec 701 794 3680
spec 24696 761 24697
spec 24677 435 24698
spec 24646 112 24699
spec 24616 1 24700
mp 24587 24701 3680
mp 24560 24702 3680
subst 24575 112 1 24703 3680
intro 24704
* 6 904
s 24706
= 169 24707
imp 24708 89
all 24709
imp 24710 89
* 1 24707
+ 24712 17
= 1045 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24711 24718
imp 24719 89
subst 20985 435 5 24545 21045
subst 24720 5 435 24721 3680
mp 24560 24705 24722
subst 24544 435 5 24545 24723
mp 23915 3680 24724
intro 24725
mp 24466 24529 24726
intro 24727
dne 24728
intro 24729
intro 24730
gen 24731
gen 24732
mp 24242 24464 24733
intro 24734
intro 24735
mp 24264 3680 3680
intro 24737
intro 24738
mp 24266 3680 24739
intro 24740
dne 24741
mp 24264 24736 24742
intro 24743
mp 24260 3680 3680
intro 24745
intro 24746
mp 24266 3680 24747
intro 24748
dne 24749
mp 24260 24744 24750
intro 24751
mp 24267 24752 3680
mp 24463 3680 24753
intro 24754
gen 24755
mp 24269 24456 24756
intro 24757
dne 24758
mp 24245 3680 24759
intro 24760
gen 24761
mp 24221 24238 24762
intro 24763
dne 24764
mp 24219 3680 24765
intro 24766
gen 24767
mp 24149 24208 24768
intro 24769
dne 24770
intro 24771
= 25 168
imp 24773 89
all 24774
imp 24775 89
imp 186 108
imp 24776 24777
spec 124 193 24406
spec 24778 17 24779
spec 102 1 3680
mp 102 24780 24781
mp 494 24782 3680
mp 350 24772 24783
intro 24784
intro 24785
gen 24786
mp 24169 24207 24787
mp 24152 24156 24788
intro 24789
intro 24790
intro 24791
gen 24792
gen 24793
gen 24794
gen 24795
mp 735 24143 24796
intro 24797
+ 541 5
= 24799 435
imp 24800 89
all 24801
imp 24802 89
imp 24803 89
imp 687 24804
imp 24805 89
+ 541 17
= 24807 435
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 531 24812
imp 24813 89
= 736 24247
imp 24815 89
all 24816
imp 24817 89
* 24247 1
+ 24819 112
= 24820 583
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
imp 24818 24825
imp 24826 89
= 7 24247
imp 24828 89
all 24829
imp 24830 89
+ 24819 5
= 24832 583
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 24831 24837
imp 24838 89
imp 24839 5738
imp 24827 24840
* 24282 1
+ 24842 17
= 24843 590
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
imp 24286 24848
imp 24849 89
= 7 24282
imp 24851 89
all 24852
imp 24853 89
+ 24842 5
= 24855 590
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
imp 24854 24860
imp 24861 89
imp 24862 104
imp 24850 24863
all 24864
= 658 761
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
imp 657 24870
imp 24871 89
= 375 761
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
imp 373 24877
imp 24878 89
imp 24879 104
imp 24872 24880
all 24881
all 24882
spec 677 127 3680
spec 24883 252 24884
spec 24865 5 24885
spec 24841 1 24886
+ 24252 5
= 583 24888
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
imp 24831 24893
imp 24894 89
imp 24895 24839
* 585 1
+ 24897 5
= 24898 590
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 589 24903
imp 24904 89
imp 599 24905
all 24906
= 761 259
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
imp 257 24912
imp 24913 89
= 389 761
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 257 24919
imp 24920 89
imp 24914 24921
all 24922
all 24923
spec 682 127 3680
spec 24924 112 24925
spec 24907 17 24926
spec 24896 5 24927
mp 540 24928 3680
mp 24814 24887 24929
spec 24896 1 24927
mp 695 24931 3680
mp 24806 24930 24932
intro 24933
intro 24934
gen 24935
gen 24936
gen 24937
gen 24938
gen 24939
mp 702 24798 24940
intro 24941
mp 257 3680 3680
intro 24943
intro 24944
mp 265 3680 24945
intro 24946
dne 24947
mp 257 3680 24948
mp 263 3680 3680
intro 24950
intro 24951
mp 265 3680 24952
intro 24953
dne 24954
spec 24809 1 3680
* 499 5
+ 24957 17
= 24958 1
subst 12508 127 259 3680 12530
= 24958 42
= 541 532
spec 66 253 3680
spec 24962 1 24963
refl 389
law 24965
subst 24961 388 258 24964 24966
subst 24959 259 127 24960 24967
mp 390 24956 24968
intro 24969
mp 24811 3680 24970
intro 24971
gen 24972
mp 262 24955 24973
intro 24974
dne 24975
mp 393 24949 24976
intro 24977
intro 24978
gen 24979
gen 24980
gen 24981
gen 24982
mp 683 24942 24983
intro 24984
imp 644 89
all 24986
+ 639 17
= 640 24988
= 4750 6197
imp 24990 17551
spec 21138 17 21139
spec 24991 639 24992
+ 6763 127
= 24994 1
+ 18034 112
+ 6763 112
= 24996 24997
imp 350 5738
imp 121 24999
spec 214 5 3680
spec 25000 1 25001
= 736 634
imp 25003 89
all 25004
imp 25005 89
+ 1386 112
= 25007 583
+ 18034 127
= 25009 583
imp 25010 204
imp 25008 25011
imp 16493 25012
+ 983 127
= 25014 590
+ 18883 435
= 25016 590
imp 25017 204
imp 25015 25018
imp 16593 25019
all 25020
= 3254 913
imp 25022 89
all 25023
imp 25024 89
+ 949 435
= 25026 761
+ 18737 17
= 25028 761
imp 25029 204
imp 25027 25030
imp 25025 25031
all 25032
all 25033
+ 914 112
= 25035 794
* 913 1
+ 25037 17
= 25038 794
imp 25039 204
imp 25036 25040
imp 16889 25041
all 25042
all 25043
all 25044
= 640 904
= 643 904
imp 25047 204
imp 25046 25048
imp 638 25049
all 25050
all 25051
all 25052
all 25053
spec 652 435 3680
spec 25054 127 25055
spec 25045 17 25056
spec 25034 112 25057
spec 25021 1 25058
spec 25013 5 25059
mp 25006 25060 3680
mp 644 25061 3680
mp 641 25062 3680
mp 108 25002 25063
= 24994 583
= 24996 583
imp 25066 350
imp 25065 25067
imp 8632 25068
+ 983 435
= 25070 590
+ 18883 127
= 25072 590
imp 25073 204
imp 25071 25074
imp 12758 25075
all 25076
+ 949 583
= 25078 761
imp 25079 25030
imp 16787 25080
all 25081
all 25082
spec 25045 112 25056
spec 25083 17 25084
spec 25077 5 25085
spec 25069 1 25086
mp 638 25087 3680
mp 641 25088 3680
mp 644 25089 3680
mp 204 25064 25090
subst 10404 5 1 25091 10464
subst 4200 1 5 25092 4778
refl 24988
law 25094
subst 24998 5 1 25093 25095
= 1 25007
refl 643
law 25098
subst 25097 643 435 3680 25099
subst 11148 643 24988 25096 25100
subst 24995 435 24988 25101 3680
mp 24989 24993 25102
mp 16753 3680 25103
intro 25104
gen 25105
mp 24987 3680 25106
intro 25107
dne 25108
mp 37 3680 25109
intro 25110
gen 25111
mp 661 3680 25112
intro 25113
dne 25114
intro 25115
mp 669 3680 3680
intro 25117
intro 25118
mp 671 3680 25119
intro 25120
dne 25121
mp 669 25116 25122
intro 25123
mp 373 3680 3680
intro 25125
intro 25126
mp 671 3680 25127
intro 25128
dne 25129
mp 373 25124 25130
intro 25131
mp 672 25132 3680
intro 25133
mp 662 3680 3680
intro 25135
intro 25136
mp 664 3680 25137
intro 25138
dne 25139
mp 662 25134 25140
intro 25141
mp 657 3680 3680
intro 25143
intro 25144
mp 664 3680 25145
intro 25146
dne 25147
mp 657 25142 25148
intro 25149
mp 665 25150 3680
intro 25151
intro 25152
gen 25153
gen 25154
gen 25155
gen 25156
mp 678 24985 25157
intro 25158
s 24994
+ 25160 1
= 25161 24994
imp 25162 89
all 25163
imp 25164 89
spec 181 640 3680
+ 25007 1
= 25167 24994
imp 25168 89
all 25169
imp 25170 89
= 25161 25007
imp 25172 89
all 25173
imp 25174 89
+ 6765 435
s 25176
+ 25177 1
+ 11149 127
= 25178 25179
imp 25180 89
all 25181
imp 25182 89
+ 25179 1
= 25184 5
imp 25185 89
all 25186
imp 25187 89
= 25178 5
imp 25189 89
all 25190
imp 25191 89
imp 25188 25192
imp 25183 25193
* 948 127
+ 25195 583
s 25196
+ 25197 1
= 25198 17
imp 25199 89
all 25200
imp 25201 89
= 25198 5
imp 25203 89
all 25204
imp 25205 89
imp 108 25206
imp 25202 25207
all 25208
s 640
spec 125 25210 3680
spec 25209 643 25211
spec 25194 640 25212
+ 6763 634
+ 25214 1
= 25215 25007
imp 25216 89
all 25217
imp 25218 89
= 25161 25214
imp 25220 89
all 25221
imp 25222 89
+ 6765 844
= 25178 25224
imp 25225 89
all 25226
imp 25227 89
+ 25224 1
= 25229 5
imp 25230 89
all 25231
imp 25232 89
imp 25233 25192
imp 25228 25234
+ 639 632
spec 25209 25236 25211
spec 25235 643 25237
+ 6763 632
+ 25239 1
= 25240 25214
imp 25241 89
all 25242
imp 25243 89
= 25161 25239
imp 25245 89
all 25246
imp 25247 89
+ 6765 634
= 25178 25249
imp 25250 89
all 25251
imp 25252 89
+ 25249 1
= 25254 5
imp 25255 89
all 25256
imp 25257 89
imp 25258 25192
imp 25253 25259
+ 639 369
spec 25209 25261 25211
spec 25260 25236 25262
= 25210 25261
= 25160 1
imp 25265 25192
spec 110 25210 3680
spec 25266 25261 25267
= 1 25239
addS 639 112
law 25270
refl 25261
law 25272
subst 25269 25261 25210 25271 25273
mp 25264 25268 25274
mp 25248 25263 25275
+ 6763 1
= 25277 6763
imp 25278 89
all 25279
imp 25280 89
+ 6765 1
= 25282 6765
imp 25283 89
all 25284
imp 25285 89
+ 6765 5
= 25254 25287
imp 25288 89
all 25289
imp 25290 89
imp 6549 25291
imp 25286 25292
+ 25195 1
= 25294 25195
imp 25295 89
all 25296
imp 25297 89
+ 25195 17
+ 25299 1
+ 25195 5
= 25300 25301
imp 25302 89
all 25303
imp 25304 89
imp 108 25305
imp 25298 25306
all 25307
+ 7961 1
= 25309 112
imp 25310 89
all 25311
imp 25312 89
+ 7961 17
+ 25314 1
= 25315 135
imp 25316 89
all 25317
imp 25318 89
imp 108 25319
imp 25313 25320
all 25321
all 25322
spec 144 639 3680
spec 25323 639 25324
spec 25308 369 25325
spec 25293 632 25326
spec 92 639 3680
mp 25281 25327 25328
mp 638 25329 3680
mp 25244 25276 25330
mp 25223 25238 25331
+ 1386 1
= 25333 25007
imp 25334 89
all 25335
imp 25336 89
= 25215 1386
imp 25338 89
all 25339
imp 25340 89
= 25229 11149
imp 25342 89
all 25343
imp 25344 89
+ 11149 1
= 25346 5
imp 25347 89
all 25348
imp 25349 89
imp 25350 25233
imp 25345 25351
+ 25195 948
+ 25353 1
= 25354 17
imp 25355 89
all 25356
imp 25357 89
= 25354 5
imp 25359 89
all 25360
imp 25361 89
imp 108 25362
imp 25358 25363
all 25364
spec 125 25236 3680
spec 25365 642 25366
spec 25352 643 25367
* 634 168
+ 25369 1
= 25370 1386
imp 25371 89
all 25372
imp 25373 89
= 25215 25369
imp 25375 89
all 25376
imp 25377 89
* 844 369
= 25229 25379
imp 25380 89
all 25381
imp 25382 89
+ 25379 1
= 25384 5
imp 25385 89
all 25386
imp 25387 89
imp 25388 25233
imp 25383 25389
* 632 6
spec 25365 25391 25366
spec 25390 642 25392
= 25236 25391
= 25214 1
imp 25395 25233
spec 110 25236 3680
spec 25396 25391 25397
= 1 25369
mulS 632 5
law 25400
refl 25391
law 25402
subst 25399 25391 25236 25401 25403
mp 25394 25398 25404
mp 25378 25393 25405
= 25384 983
imp 25407 89
all 25408
imp 25409 89
imp 21674 25410
imp 21837 25411
= 1107 948
imp 25413 89
all 25414
imp 25415 89
+ 13339 1
= 25417 949
imp 25418 89
all 25419
imp 25420 89
imp 108 25421
imp 25416 25422
all 25423
* 913 17
+ 25425 1
= 25426 148
imp 25427 89
all 25428
imp 25429 89
imp 108 25430
imp 5453 25431
all 25432
all 25433
spec 157 632 3680
spec 25434 632 25435
spec 25424 6 25436
spec 25412 1 25437
mp 21833 25438 21871
mp 186 25439 3680
mp 25374 25406 25440
mp 25341 25368 25441
= 643 643
spec 25335 17 3680
mp 25443 25444 25099
intro 25445
mp 25337 25442 25446
mp 25219 25332 25447
mp 25175 25213 25448
= 643 640
= 25007 1
imp 25451 25188
spec 110 643 3680
spec 25452 640 25453
= 1 24994
refl 640
law 25456
subst 25455 640 435 3680 25457
subst 25451 435 640 25458 3680
mp 25450 25454 25459
mp 25171 25449 25460
mp 25165 25166 25461
intro 25462
mp 186 25463 22069
intro 25464
dne 25465
intro 25466
intro 25467
intro 25468
gen 25469
gen 25470
gen 25471
gen 25472
gen 25473
gen 25474
mp 653 25159 25475
intro 25476
imp 4200 89
spec 210 1 3680
spec 209 5 25479
mp 204 25480 22495
imp 5738 121
spec 110 5 3680
spec 25482 1 25483
subst 4200 1 5 3680 4778
mp 104 25484 25485
mp 108 3680 25486
intro 25487
mp 25478 25481 25488
intro 25489
gen 25490
gen 25491
mp 631 25477 25492
intro 25493
+ 5 258
= 25495 127
spec 9861 258 3680
* 5 499
+ 17 25498
= 25499 1
spec 4825 258 4826
subst 25500 259 127 24960 25501
mp 25496 25497 25502
intro 25503
mp 9863 3680 25504
intro 25505
gen 25506
mp 262 24955 25507
intro 25508
dne 25509
intro 25510
gen 25511
gen 25512
gen 25513
gen 25514
mp 628 25494 25515
intro 25516
* 6 435
s 25518
* 25519 1
* 24247 17
s 25521
= 25520 25522
imp 25523 89
all 25524
imp 25525 89
imp 2586 25526
all 25527
imp 25528 89
all 25529
imp 204 439
imp 315 25531
all 25532
* 6 583
s 25534
* 25535 1
* 22932 17
s 25537
= 25536 25538
imp 25539 89
all 25540
imp 25541 89
imp 494 25542
all 25543
imp 25544 89
all 25545
imp 25546 89
imp 25533 25547
imp 430 25548
spec 513 17 3680
spec 25549 5 25550
mp 564 25551 3680
mp 571 25552 3680
+ 24252 112
= 5 25554
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
imp 24818 25559
imp 25560 89
imp 770 23915
imp 754 25562
all 25563
all 25564
imp 25565 89
imp 25561 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
s 24957
* 498 435
+ 25573 17
* 25572 25574
+ 435 25575
= 25576 533
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
imp 531 25581
imp 25582 89
* 24282 112
s 25584
* 24281 590
+ 25586 127
* 25585 25587
+ 590 25588
= 25589 592
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
imp 589 25594
imp 25595 89
imp 599 25596
imp 582 25597
all 25598
all 25599
imp 25600 89
imp 25583 25601
imp 25602 89
s 388
* 252 127
+ 25605 5
* 25604 25606
+ 127 25607
spec 25569 25608 3680
= 25 498
imp 25610 89
all 25611
imp 25612 89
imp 121 23151
spec 175 5 3680
spec 25614 252 25615
= 128 498
imp 25617 89
all 25618
imp 25619 89
imp 2152 121
imp 16404 25621
imp 108 706
imp 10839 25623
all 25624
spec 125 5 3680
spec 25625 112 25626
spec 25622 252 25627
mp 16178 25628 3680
+ 22833 1
= 25630 498
imp 25631 89
all 25632
imp 25633 89
= 128 22833
imp 25635 89
all 25636
imp 25637 89
* 51 435
= 2148 25639
imp 25640 89
all 25641
imp 25642 89
+ 25639 1
= 25644 5
imp 25645 89
all 25646
imp 25647 89
imp 25648 2152
imp 25643 25649
= 1114 17
imp 25651 89
all 25652
imp 25653 89
imp 108 2779
imp 25654 25655
all 25656
spec 125 112 3680
spec 25657 7926 25658
spec 25650 252 25659
= 112 7926
imp 17573 2152
spec 110 112 3680
spec 25662 7926 25663
= 1 22833
spec 56 112 3680
refl 7926
law 25667
subst 25665 7926 112 25666 25668
mp 25661 25664 25669
mp 25638 25660 25670
= 25644 639
imp 25672 89
all 25673
imp 25674 89
imp 2152 25675
imp 17901 25676
= 302 634
imp 25678 89
all 25679
imp 25680 89
+ 4829 1
= 25682 1386
imp 25683 89
all 25684
imp 25685 89
imp 108 25686
imp 25681 25687
all 25688
= 25682 148
imp 25690 89
all 25691
imp 25692 89
imp 108 25693
imp 564 25694
all 25695
all 25696
spec 157 51 3680
spec 25697 168 25698
spec 25689 112 25699
spec 25677 112 25700
mp 17897 25701 6012
spec 92 112 3680
mp 17000 25702 25703
mp 25634 25671 25704
mp 25620 25629 25705
mp 25613 25616 25706
mp 531 3680 25707
* 1 25606
+ 25709 127
* 25710 253
+ 25711 5
= 25608 25712
spec 25578 25710 3680
s 541
* 25715 25574
+ 435 25716
* 1 25574
+ 25718 435
* 25719 499
+ 25720 17
= 25717 25721
s 24819
* 24246 583
+ 25724 5
* 25723 25725
+ 583 25726
* 1 25725
+ 25728 583
* 25729 24247
+ 25730 5
= 25727 25731
all 25732
s 24842
* 24281 17
+ 25735 5
* 25734 25736
+ 17 25737
* 1 25736
+ 25739 17
* 25740 24282
+ 25741 5
= 25738 25742
all 25743
all 25744
spec 526 252 3680
spec 25745 127 25746
spec 25733 5 25747
spec 25722 1 25748
mp 25713 25714 25749
intro 25750
mp 25580 25708 25751
intro 25752
mp 25583 3680 25753
= 24897 25588
imp 25755 89
all 25756
imp 25757 89
* 23472 1
= 25759 5
imp 25760 89
all 25761
imp 25762 89
= 15369 23509
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 23508 25768
imp 25769 89
imp 25763 25770
imp 23516 25771
+ 25724 112
* 25522 25773
= 169 23518
imp 25775 89
all 25776
imp 25777 89
+ 23523 17
= 794 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25778 25784
imp 25785 89
* 23518 1
= 25787 5
imp 25788 89
all 25789
imp 25790 89
+ 794 5
= 25792 25779
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
imp 25778 25797
imp 25798 89
imp 25791 25799
imp 25786 25800
all 25801
= 169 24035
imp 25803 89
all 25804
imp 25805 89
+ 24040 17
= 904 25807
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 25806 25812
imp 25813 89
* 24035 1
= 25815 5
imp 25816 89
all 25817
imp 25818 89
+ 904 5
= 25820 25807
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
imp 25806 25825
imp 25826 89
imp 25819 25827
imp 25814 25828
all 25829
all 25830
= 1045 533
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
imp 531 25836
imp 25837 89
+ 1045 5
= 25839 533
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
imp 531 25844
imp 25845 89
imp 545 25846
imp 25838 25847
all 25848
all 25849
all 25850
spec 559 583 3680
spec 25851 435 25852
spec 25831 5 25853
spec 25802 1 25854
spec 25772 25774 25855
mp 599 25856 3680
= 24897 25585
imp 25858 89
all 25859
imp 25860 89
* 844 590
s 25862
* 25863 127
s 25864
= 25759 25865
imp 25866 89
all 25867
imp 25868 89
* 25865 5
= 25759 25870
imp 25871 89
all 25872
imp 25873 89
imp 25869 25874
= 25787 17
imp 25876 89
all 25877
imp 25878 89
= 25787 69
imp 25880 89
all 25881
imp 25882 89
imp 25879 25883
all 25884
spec 335 25519 3680
spec 25885 25522 25886
spec 25875 25773 25887
* 6 590
s 25889
* 25890 1
= 25891 25865
imp 25892 89
all 25893
imp 25894 89
imp 2774 25895
spec 25896 5 3680
mp 582 25897 3680
mp 25861 25888 25898
mp 25758 25857 25899
intro 25900
intro 25901
gen 25902
gen 25903
mp 25600 25754 25904
intro 25905
mp 25603 25609 25906
intro 25907
mp 25571 3680 25908
intro 25909
gen 25910
mp 25530 25553 25911
intro 25912
dne 25913
intro 25914
intro 25915
intro 25916
gen 25917
gen 25918
gen 25919
gen 25920
mp 623 25517 25921
intro 25922
mp 531 3680 3680
intro 25924
intro 25925
mp 539 3680 25926
intro 25927
dne 25928
mp 531 3680 25929
mp 537 3680 3680
intro 25931
intro 25932
mp 539 3680 25933
intro 25934
dne 25935
= 6130 25554
imp 25937 89
all 25938
imp 25939 89
= 24819 17
imp 25941 89
all 25942
+ 24287 127
= 1477 25944
imp 25945 89
all 25946
imp 25947 89
* 8 24247
+ 25949 112
= 6130 25950
spec 25946 8 3680
* 18 24282
+ 25953 127
= 6197 25954
* 5 24247
+ 25956 112
subst 20872 583 25957 3680 20981
* 17 24282
+ 25959 127
+ 25960 1
= 25961 25954
* 24282 5
= 1 25963
refl 24819
law 25965
subst 25964 24819 17 3680 25966
subst 13157 17 24819 25967 13169
+ 25960 25963
= 25969 1
* 1 19121
+ 13410 112
+ 19122 25972
+ 5 25973
+ 7752 25974
+ 25971 25975
+ 1 25976
= 1 25954
= 25954 1
+ 19122 13410
+ 5 25980
+ 7752 25981
+ 25971 25982
+ 1 25983
+ 25984 112
+ 19142 7245
+ 17 25986
+ 7250 25987
+ 20276 25988
+ 5 25989
+ 25990 127
= 25991 1
+ 25983 112
+ 1 25993
+ 25989 127
+ 5 25995
= 25996 8
= 25995 1
+ 25982 112
+ 25971 25999
+ 25988 127
+ 20276 26001
+ 20276 1
= 26002 26003
= 26001 1
+ 25981 112
+ 7752 26006
+ 25987 127
+ 7250 26008
+ 7250 1
= 26009 26010
= 26008 1
+ 25980 112
+ 5 26013
+ 25986 127
+ 17 26015
= 26016 25
+ 25986 1
+ 7245 1
+ 19142 26019
= 26018 26020
+ 19272 5
+ 26022 1
+ 19272 8
= 26023 26024
all 26025
spec 23 19122 3680
spec 26026 13410 26027
spec 26021 112 26028
refl 26014
law 26030
subst 26017 26013 25973 26029 26031
+ 25987 1
+ 17 26018
= 26033 26034
spec 13078 25980 13079
spec 26035 112 26036
subst 26012 26014 25974 26032 26037
refl 26007
law 26039
subst 26011 26006 25974 26038 26040
+ 25988 1
+ 7250 26033
= 26042 26043
+ 7253 5
+ 26045 1
+ 7253 8
= 26046 26047
all 26048
spec 23 7752 3680
spec 26049 25981 26050
spec 26044 112 26051
subst 26005 26007 25975 26041 26052
refl 26000
law 26054
subst 26004 25999 25975 26053 26055
+ 25989 1
+ 20276 26042
= 26057 26058
+ 20282 5
+ 26060 1
+ 20282 8
= 26061 26062
all 26063
spec 23 25971 3680
spec 26064 25982 26065
spec 26059 112 26066
subst 25998 26000 25976 26056 26067
refl 25994
law 26069
subst 25997 25993 25976 26068 26070
+ 25990 1
+ 5 26057
= 26072 26073
spec 22 25983 12654
spec 26074 112 26075
subst 25992 25994 25977 26071 26076
= 25954 4750
= 25953 1
+ 19121 435
+ 51 26080
* 13 26081
+ 19114 583
+ 51 26083
* 13066 26084
= 26085 1
+ 25971 7752
+ 1 26087
+ 26088 25981
+ 20276 7250
+ 5 26090
+ 26091 25987
= 26092 1
+ 26087 25981
+ 1 26094
+ 26090 25987
+ 5 26096
= 26097 8
+ 26090 1
+ 20276 26010
= 26099 26100
spec 26064 7752 26065
spec 26101 25981 26102
refl 26095
law 26104
subst 26098 26094 25983 26103 26105
+ 26091 1
+ 5 26099
= 26107 26108
spec 22 26087 12654
spec 26109 25981 26110
subst 26093 26095 25984 26106 26111
* 1 26081
* 5 26081
+ 26113 26114
* 5 26084
* 17 26084
+ 26116 26117
= 26118 1
+ 26088 26114
+ 26091 26117
= 26121 26107
= 26117 1
* 5 26080
+ 7333 26124
* 17 26083
+ 7335 26126
= 26127 1
+ 5 26124
+ 17 26126
= 26130 25
+ 19114 1
* 17 26132
+ 19142 70
= 26133 26134
spec 7349 19121 7350
spec 26135 435 26136
refl 26129
law 26138
subst 26131 26124 25980 26137 26139
+ 1 26126
= 26127 26141
refl 26125
law 26143
subst 26142 7333 5 7339 26144
subst 26128 26129 25981 26140 26145
spec 7345 26080 7351
subst 26123 26125 25981 26146 26147
refl 26120
law 26149
subst 26122 26114 25981 26148 26150
+ 1 26117
= 26118 26152
= 26116 1
* 1 26080
+ 52 26155
* 5 26083
+ 7333 26157
= 26158 1
+ 1 26155
+ 5 26157
= 26161 8
* 5 26132
+ 20276 59
= 26163 26164
spec 73 19121 7768
spec 26165 435 26166
refl 26160
law 26168
subst 26162 26155 26087 26167 26169
+ 1 26157
= 26158 26171
refl 26156
law 26173
subst 26172 52 1 7761 26174
subst 26159 26160 26088 26170 26175
spec 7767 26080 7769
subst 26154 26156 26088 26176 26177
refl 26115
law 26179
subst 26153 26113 26088 26178 26180
subst 26119 26120 26089 26151 26181
* 13066 1
+ 59 70
= 26183 26184
spec 79 5 12614
spec 26185 26081 26186
subst 26086 26115 26089 26182 26187
subst 26086 26089 25984 26112 26188
* 13 24247
* 13066 24282
= 26191 26183
= 24282 1
+ 26080 51
+ 26083 51
= 26195 1
+ 19121 7755
+ 19114 302
+ 51 26132
= 26198 26199
+ 19144 8
+ 19144 1
+ 5 26202
= 26201 26203
all 26204
spec 34 19121 3680
spec 26205 51 26206
spec 26200 435 26207
+ 19121 2920
+ 19114 2442
= 26210 26132
refl 26209
law 26212
subst 26211 2920 7755 7776 26213
+ 26083 1
+ 19114 1114
= 26215 26216
+ 19144 5
+ 26218 1
= 26219 26201
all 26220
spec 23 19121 3680
spec 26221 435 26222
spec 26217 51 26223
subst 26196 26209 26197 26214 26224
subst 26196 26197 26081 26208 26225
s 26080
= 1 26195
+ 26080 0
s 26229
+ 26083 0
s 26231
= 26232 193
add0 26080
law 26234
refl 26230
law 26236
subst 26233 26229 26080 26235 26237
addS 26080 0
law 26239
subst 26196 26230 26227 26238 26240
refl 26194
law 26242
subst 26228 26194 26227 26241 26243
= 24282 193
= 24281 1
* 5554 435
* 7755 583
= 26248 1
+ 435 19121
spec 7774 19121 7775
+ 25639 19121
+ 15389 19114
+ 1 19114
= 26253 26254
spec 56 435 3680
refl 26252
law 26257
subst 26255 25639 435 26256 26258
= 20231 20233
spec 4841 127 4842
spec 26260 435 26261
subst 26249 26252 26250 26259 26262
subst 26249 26250 26080 26251 26263
= 24281 7840
= 634 1
spec 5559 51 5560
= 1 2920
= 2920 1
= 7787 193
add0 127
law 26271
refl 4761
law 26273
subst 26270 4760 127 26272 26274
addS 127 0
law 26276
subst 26269 4761 632 26275 26277
refl 3024
law 26279
subst 26268 3024 632 26278 26280
subst 26266 3024 5554 26267 26281
refl 24246
law 26283
subst 26265 632 5554 26282 26284
subst 26246 26247 26080 26264 26285
refl 24247
law 26287
subst 26245 24246 26080 26286 26288
subst 26193 26227 26194 26244 26289
subst 26193 26194 26081 26226 26290
refl 26190
law 26292
subst 26192 24247 26081 26291 26293
= 25953 24287
spec 4825 1 4826
refl 25949
law 26297
subst 26295 8 13 26296 26298
subst 26079 26190 26082 26294 26299
subst 26079 26082 25984 26189 26300
refl 25950
law 26302
subst 26078 25949 25984 26301 26303
subst 25979 25985 25977 26077 26304
subst 25978 25950 25977 26305 26303
+ 25974 26088
+ 7245 127
+ 19142 26308
+ 17 26309
+ 26310 26091
= 26311 1
+ 7752 25973
+ 25971 26313
+ 1 26314
+ 5 26315
+ 7250 26309
+ 20276 26317
+ 5 26318
+ 17 26319
= 26320 1
+ 5 26314
+ 1 26322
+ 17 26318
+ 5 26324
= 26325 8
= 26324 1
+ 5 26313
+ 25971 26328
+ 17 26317
+ 20276 26330
= 26331 26003
+ 17 26010
+ 7250 25
= 26333 26334
+ 5 113
= 13076 26336
all 26337
spec 34 5 3680
spec 26338 7752 26339
spec 26335 25973 26340
refl 26329
law 26342
subst 26332 26328 25975 26341 26343
+ 17 26003
+ 20276 25
= 26345 26346
spec 26338 25971 26339
spec 26347 26313 26348
subst 26327 26329 25976 26344 26349
refl 26323
law 26351
subst 26326 26322 25976 26350 26352
spec 26338 1 26339
spec 32 26314 26354
subst 26321 26323 25977 26353 26355
+ 25973 26088
+ 5 26357
+ 26309 26091
+ 17 26359
= 26360 25
= 26359 1
+ 7752 25972
+ 25971 26363
+ 1 26364
+ 19122 26365
+ 7250 26308
+ 20276 26367
+ 5 26368
+ 19142 26369
= 26370 1
+ 19122 26364
+ 1 26372
+ 19142 26368
+ 5 26374
= 26375 8
= 26374 1
+ 19122 26363
+ 25971 26378
+ 19142 26367
+ 20276 26380
= 26381 26003
+ 19142 26010
+ 19142 1
+ 7250 26384
= 26383 26385
+ 19272 1
+ 5 26387
= 26024 26388
all 26389
spec 34 19122 3680
spec 26390 7752 26391
spec 26386 25972 26392
refl 26379
law 26394
subst 26382 26378 26313 26393 26395
+ 19142 26003
+ 20276 26384
= 26397 26398
spec 26390 25971 26391
spec 26399 26363 26400
subst 26377 26379 26314 26396 26401
refl 26373
law 26403
subst 26376 26372 26314 26402 26404
+ 19142 8
+ 5 26384
= 26406 26407
spec 26390 1 26391
spec 26408 26364 26409
subst 26371 26373 26315 26405 26410
+ 25972 26088
+ 19122 26412
+ 26308 26091
+ 19142 26414
= 26415 26384
= 26414 1
+ 7752 112
+ 25971 26418
+ 1 26419
+ 13410 26420
+ 7250 127
+ 20276 26422
+ 5 26423
+ 7245 26424
= 26425 1
+ 13410 26419
+ 1 26427
+ 7245 26423
+ 5 26429
= 26430 8
= 26429 1
+ 13410 26418
+ 25971 26433
+ 7245 26422
+ 20276 26435
= 26436 26003
+ 7245 26010
+ 7250 26019
= 26438 26439
+ 12011 8
+ 5 18689
= 26441 26442
all 26443
spec 34 13410 3680
spec 26444 7752 26445
spec 26440 112 26446
refl 26434
law 26448
subst 26437 26433 26363 26447 26449
+ 7245 26003
+ 20276 26019
= 26451 26452
spec 26444 25971 26445
spec 26453 26418 26454
subst 26432 26434 26364 26450 26455
refl 26428
law 26457
subst 26431 26427 26364 26456 26458
+ 7245 8
+ 5 26019
= 26460 26461
spec 26444 1 26445
spec 26462 26419 26463
subst 26426 26428 26365 26459 26464
+ 112 26088
+ 13410 26466
+ 127 26091
+ 7245 26468
= 26469 26019
= 26468 1
+ 112 26087
+ 1 26472
+ 127 26090
+ 5 26474
= 26475 8
= 26474 1
+ 112 7752
+ 25971 26478
+ 127 7250
+ 20276 26480
= 26481 26003
spec 4751 7752 4752
refl 26479
law 26484
subst 26482 26478 26418 26483 26485
+ 127 26003
+ 20276 128
= 26487 26488
spec 6190 25971 6191
spec 26489 7752 26490
subst 26477 26479 26419 26486 26491
refl 26473
law 26493
subst 26476 26472 26419 26492 26494
spec 6190 1 6191
spec 12590 26087 26496
subst 26471 26473 26420 26495 26497
refl 26467
law 26499
subst 26470 26466 26420 26498 26500
+ 26308 1
+ 7245 128
= 26502 26503
+ 12011 5
+ 26505 1
= 26506 26441
all 26507
spec 23 13410 3680
spec 26508 112 26509
spec 26504 26088 26510
subst 26417 26467 26421 26501 26511
subst 26417 26421 26365 26465 26512
refl 26413
law 26514
subst 26416 26412 26365 26513 26515
+ 26309 1
+ 19142 26502
= 26517 26518
spec 26026 25972 26027
spec 26519 26088 26520
subst 26362 26413 26366 26516 26521
subst 26362 26366 26315 26411 26522
refl 26358
law 26524
subst 26361 26357 26315 26523 26525
+ 26310 1
+ 17 26517
= 26527 26528
spec 13078 25973 13079
spec 26529 26088 26530
subst 26312 26358 26316 26526 26531
subst 26312 26316 25977 26356 26532
+ 25974 24819
+ 26310 25963
= 26535 26527
= 25963 1
* 26081 1
* 26084 5
= 26539 1
* 26080 1
+ 55 26541
* 26083 5
+ 233 26543
= 26544 1
+ 1 26541
+ 5 26543
= 26547 8
= 26543 1
* 19121 1
+ 26550 4471
* 19114 5
+ 26552 7399
= 26553 1
+ 25971 4471
+ 20276 7399
= 26556 26003
refl 26555
law 26558
subst 26557 4471 7752 7887 26559
= 26553 20240
= 26552 1
* 127 7752
* 435 7250
= 26564 1
* 8868 435
* 13410 1
* 5 4471
= 26567 26568
spec 85 127 7835
spec 26569 435 26570
* 7318 435
* 13415 583
= 26573 7840
spec 11480 1 11481
refl 26572
law 26576
subst 26574 7318 8868 26575 26577
= 1 26573
spec 11504 1 11505
spec 19597 435 26580
subst 26579 26572 26563 26581 26577
subst 26565 26572 26566 26578 26582
subst 26565 26566 25971 26571 26583
* 127 4471
* 435 7399
= 26586 4471
refl 26585
law 26588
subst 26587 4471 7752 7887 26589
spec 20443 1 20444
subst 26562 26585 26563 26590 26591
subst 26562 26563 25971 26584 26592
refl 26551
law 26594
subst 26561 26550 25971 26593 26595
subst 26554 26555 26087 26560 26596
* 26083 1
+ 20441 4634
= 26598 26599
* 26218 1
+ 20467 59
= 26601 26602
all 26603
spec 80 19121 3680
spec 26604 435 26605
spec 26600 1 26606
subst 26549 26551 26087 26597 26607
refl 26546
law 26609
subst 26548 26541 26087 26608 26610
+ 1 26543
= 26544 26612
refl 26542
law 26614
subst 26613 55 1 20242 26615
subst 26545 26546 26088 26611 26616
* 26084 1
+ 55 26598
= 26618 26619
spec 4841 26080 4842
spec 26620 1 26621
subst 26540 26542 26088 26617 26622
= 25963 64
subst 26624 24247 26081 26291 25966
subst 26537 26538 26088 26623 26625
refl 26534
law 26627
subst 26536 24819 26088 26626 26628
+ 1 25963
= 25969 26630
= 25960 1
= 25960 4750
= 25959 1
= 25959 70
refl 25956
law 26636
subst 26635 24247 26081 26291 26637
subst 26634 26114 25981 26148 26638
refl 25957
law 26640
subst 26633 25956 25981 26639 26641
subst 26632 26006 25974 26038 26642
+ 25957 24819
refl 26644
law 26645
subst 26631 25957 25974 26643 26646
subst 25970 26534 26307 26629 26647
subst 25970 26307 25977 26533 26648
subst 25970 25977 25950 26306 26649
subst 25962 24819 17 25968 26650
subst 25955 25957 583 25958 26651
mp 25951 25952 26652
intro 26653
mp 25948 3680 26654
intro 26655
gen 26656
mp 25943 3680 26657
intro 26658
dne 26659
mp 25940 3680 26660
intro 26661
gen 26662
mp 536 25936 26663
intro 26664
dne 26665
mp 550 25930 26666
intro 26667
intro 26668
intro 26669
gen 26670
gen 26671
gen 26672
gen 26673
gen 26674
mp 560 25923 26675
intro 26676
+ 10402 17
* 737 26678
+ 112 26679
= 26680 1
* 1 7263
* 112 112
* 17 26683
* 1 26684
+ 5 12535
+ 26685 26686
+ 26682 26687
+ 19110 26688
+ 64 26689
* 5 26678
+ 26691 112
* 26692 632
+ 26693 17
= 1 26694
= 26694 1
+ 26685 12535
+ 26682 26697
+ 19110 26698
+ 64 26699
+ 26700 5
* 5 12548
* 127 127
* 112 26703
* 5 26704
+ 112 12548
+ 26705 26706
+ 26702 26707
+ 11455 26708
+ 4830 26709
+ 26710 17
= 26711 1
+ 26699 5
+ 64 26713
+ 26709 17
+ 4830 26715
= 26716 19842
= 26715 1
+ 26698 5
+ 19110 26719
+ 26708 17
+ 11455 26721
= 26722 19179
= 26721 1
+ 26697 5
+ 26682 26725
+ 26707 17
+ 26702 26727
+ 26702 1
= 26728 26729
= 26727 1
+ 12535 5
+ 26685 26732
+ 26706 17
+ 26705 26734
+ 26705 1
= 26735 26736
= 26734 1
+ 5 7263
+ 17 26739
+ 112 25
+ 17 113
= 26741 26742
spec 12591 5 12592
spec 26743 7263 26744
+ 17 19826
+ 12548 17
+ 112 26747
= 26748 113
+ 12548 1
= 26750 12550
spec 15 7263 3680
spec 26751 5 26752
refl 26746
law 26754
subst 26749 19826 26739 26753 26755
+ 26706 1
+ 112 26750
= 26757 26758
spec 18717 7263 18718
spec 26759 5 26760
subst 26738 26746 26740 26756 26761
subst 26738 26740 26686 26745 26762
refl 26733
law 26764
subst 26737 26732 26686 26763 26765
+ 26707 1
+ 26705 26757
= 26767 26768
* 435 435
* 127 26770
* 17 26771
+ 26772 5
+ 26773 1
+ 26772 8
= 26774 26775
all 26776
spec 23 26685 3680
spec 26777 12535 26778
spec 26769 5 26779
subst 26731 26733 26687 26766 26780
refl 26726
law 26782
subst 26730 26725 26687 26781 26783
+ 26708 1
+ 26702 26767
= 26785 26786
* 17 19121
+ 26788 5
+ 26789 1
+ 26788 8
= 26790 26791
all 26792
spec 23 26682 3680
spec 26793 26697 26794
spec 26787 5 26795
subst 26724 26726 26688 26784 26796
refl 26720
law 26798
subst 26723 26719 26688 26797 26799
+ 26709 1
+ 11455 26785
= 26801 26802
spec 19552 26698 19553
spec 26803 5 26804
subst 26718 26720 26689 26800 26805
refl 26714
law 26807
subst 26717 26713 26689 26806 26808
+ 26710 1
+ 4830 26801
= 26810 26811
spec 20693 26699 20694
spec 26812 5 26813
subst 26712 26714 26690 26809 26814
= 26694 42
= 26693 1
+ 26682 17
+ 64 26818
* 26819 4748
+ 26702 112
+ 4830 26821
* 26822 5554
= 26823 1
+ 64 19110
+ 26825 26698
+ 4830 11455
+ 26827 1
+ 4830 19179
= 26828 26829
spec 20693 19110 20694
spec 26830 26698 26831
* 64 4748
* 26818 4748
+ 26833 26834
* 4830 5554
* 26821 5554
+ 26836 26837
= 26838 1
+ 26825 26834
+ 26827 26837
= 26841 26828
= 26837 1
+ 26682 26685
+ 26844 12535
+ 26702 26705
+ 26846 1
+ 26702 26736
= 26847 26848
spec 26793 26685 26794
spec 26849 12535 26850
* 26682 4748
+ 26852 12543
* 26702 5554
+ 26854 12544
= 26855 1
+ 26844 12543
+ 26846 12544
= 26858 26847
refl 26857
law 26860
subst 26859 12543 12535 12561 26861
= 26855 13092
= 26854 1
* 26682 51
* 26682 112
+ 26865 26866
* 26702 51
* 26702 127
+ 26868 26869
= 26870 1
+ 26682 26866
+ 26702 26869
= 26873 26729
= 26869 1
* 7263 112
* 1 26876
* 12548 127
* 5 26878
= 26879 59
* 112 7318
= 13661 26881
spec 7298 112 7299
spec 26882 112 26883
refl 26877
law 26885
subst 26880 26876 26684 26884 26886
* 26702 1
* 5 13661
= 26888 26889
spec 85 7263 7835
spec 26890 112 26891
subst 26875 26877 26685 26887 26892
refl 26872
law 26894
subst 26874 26866 26685 26893 26895
+ 1 26869
= 26870 26897
spec 53 26682 3680
refl 26867
law 26900
subst 26898 26865 26682 26899 26901
subst 26871 26872 26844 26896 26902
* 26702 302
+ 26868 26888
= 26904 26905
* 26788 8
* 26788 5
* 26788 1
+ 26908 26909
= 26907 26910
all 26911
spec 74 26682 3680
spec 26912 51 26913
spec 26906 112 26914
subst 26864 26867 26844 26903 26915
refl 26853
law 26917
subst 26863 26852 26844 26916 26918
subst 26856 26857 26845 26862 26919
* 26821 1
+ 26888 324
= 26921 26922
* 26789 1
+ 26909 59
= 26924 26925
all 26926
spec 80 26682 3680
spec 26927 17 26928
spec 26923 4748 26929
subst 26843 26853 26845 26920 26930
subst 26843 26845 26698 26851 26931
refl 26840
law 26933
subst 26842 26834 26698 26932 26934
+ 1 26837
= 26838 26936
= 26836 1
* 64 51
+ 26939 19774
* 4830 51
+ 26941 11458
= 26942 1
+ 64 19774
+ 4830 11458
= 26945 19842
refl 26944
law 26947
subst 26946 19774 19110 19818 26948
+ 1 11458
= 26942 26950
spec 53 64 3680
refl 26940
law 26953
subst 26951 26939 64 26952 26954
subst 26943 26944 26825 26949 26955
* 4830 302
+ 26941 19814
= 26957 26958
spec 20657 51 20658
spec 26959 112 26960
subst 26938 26940 26825 26956 26961
refl 26835
law 26963
subst 26937 26833 26825 26962 26964
subst 26839 26840 26826 26935 26965
* 26822 1
+ 19814 26921
= 26967 26968
spec 19830 26818 19831
spec 26969 4748 26970
subst 26824 26835 26826 26966 26971
subst 26824 26826 26700 26832 26972
* 26819 369
* 26822 632
= 26975 26967
refl 26974
law 26977
subst 26976 369 4748 4772 26978
= 26693 8679
= 26692 1
+ 64 26682
+ 26982 17
+ 4830 26702
+ 26984 1
+ 4830 26729
= 26985 26986
spec 20693 26682 20694
spec 26987 17 26988
= 26692 6197
= 26691 1
* 1 26739
* 5 25
+ 4830 59
= 26993 26994
spec 73 5 7768
spec 26995 7263 26996
= 26691 59
= 26678 1
= 26678 42
refl 516
law 27001
subst 27000 419 7263 12607 27002
subst 26999 19826 26739 26753 27003
refl 519
law 27005
subst 26998 516 26739 27004 27006
subst 26991 26992 26982 26997 27007
refl 520
law 27009
subst 26990 519 26982 27008 27010
subst 26981 26983 26819 26989 27011
refl 521
law 27013
subst 26980 520 26819 27012 27014
subst 26817 26974 26820 26979 27015
subst 26817 26820 26700 26973 27016
refl 522
law 27018
subst 26816 521 26700 27017 27019
subst 26696 26701 26690 26815 27020
subst 26695 522 26690 27021 27019
+ 26685 26739
+ 26682 27023
+ 19110 27024
+ 64 27025
+ 17 27026
+ 17 12548
+ 26705 27028
+ 26702 27029
+ 11455 27030
+ 4830 27031
+ 112 27032
= 27033 1
+ 17 27025
+ 64 27035
+ 112 27031
+ 4830 27037
= 27038 19842
= 27037 1
+ 17 27024
+ 19110 27041
+ 112 27030
+ 11455 27043
= 27044 19179
= 27043 1
+ 17 27023
+ 26682 27047
+ 112 27029
+ 26702 27049
= 27050 26729
= 27049 1
+ 26685 26740
+ 112 27028
+ 26705 27054
= 27055 26736
refl 27053
law 27057
subst 27056 26740 26686 26745 27058
+ 112 26736
+ 26705 113
= 27060 27061
spec 12591 26685 12592
spec 27062 26739 27063
subst 27052 27053 26687 27059 27064
refl 27048
law 27066
subst 27051 27047 26687 27065 27067
+ 112 26729
+ 26702 113
= 27069 27070
spec 12591 26682 12592
spec 27071 27023 27072
subst 27046 27048 26688 27068 27073
refl 27042
law 27075
subst 27045 27041 26688 27074 27076
+ 112 19179
+ 11455 113
= 27078 27079
spec 12591 19110 12592
spec 27080 27024 27081
subst 27040 27042 26689 27077 27082
refl 27036
law 27084
subst 27039 27035 26689 27083 27085
+ 112 19842
+ 4830 113
= 27087 27088
spec 12591 64 12592
spec 27089 27025 27090
subst 27034 27036 26690 27086 27091
= 26680 113
= 26679 1
+ 1 7283
+ 51 27095
* 27096 26739
+ 5 11159
+ 51 27098
* 27099 27028
= 27100 1
+ 19110 26844
+ 64 27102
+ 26739 27103
+ 11455 26846
+ 4830 27105
+ 27028 27106
= 27107 1
+ 26685 7263
+ 26682 27109
+ 19110 27110
+ 64 27111
+ 5 27112
+ 26705 12548
+ 26702 27114
+ 11455 27115
+ 4830 27116
+ 17 27117
= 27118 1
+ 5 27111
+ 64 27120
+ 17 27116
+ 4830 27122
= 27123 19842
= 27122 1
+ 5 27110
+ 19110 27126
+ 17 27115
+ 11455 27128
= 27129 19179
= 27128 1
+ 5 27109
+ 26682 27132
+ 17 27114
+ 26702 27134
= 27135 26729
+ 17 26736
+ 26705 25
= 27137 27138
spec 26338 26685 26339
spec 27139 7263 27140
refl 27133
law 27142
subst 27136 27132 27023 27141 27143
+ 17 26729
+ 26702 25
= 27145 27146
spec 26338 26682 26339
spec 27147 27109 27148
subst 27131 27133 27024 27144 27149
refl 27127
law 27151
subst 27130 27126 27024 27150 27152
+ 17 19179
+ 11455 25
= 27154 27155
spec 26338 19110 26339
spec 27156 27110 27157
subst 27125 27127 27025 27153 27158
refl 27121
law 27160
subst 27124 27120 27025 27159 27161
+ 17 19842
+ 4830 25
= 27163 27164
spec 26338 64 26339
spec 27165 27111 27166
subst 27119 27121 27026 27162 27167
+ 7263 27103
+ 5 27169
+ 12548 27106
+ 17 27171
= 27172 25
= 27171 1
+ 7263 27102
+ 64 27175
+ 12548 27105
+ 4830 27177
= 27178 19842
= 27177 1
+ 7263 26844
+ 19110 27181
+ 12548 26846
+ 11455 27183
= 27184 19179
= 27183 1
+ 7263 26685
+ 26682 27187
+ 12548 26705
+ 26702 27189
= 27190 26729
spec 26751 26685 26752
refl 27188
law 27193
subst 27191 27187 27109 27192 27194
+ 12548 26729
+ 26702 26750
= 27196 27197
+ 19121 8
+ 19121 1
+ 5 27200
= 27199 27201
all 27202
spec 34 7263 3680
spec 27203 26682 27204
spec 27198 26685 27205
subst 27186 27188 27110 27195 27206
refl 27182
law 27208
subst 27185 27181 27110 27207 27209
+ 12548 19179
+ 11455 26750
= 27211 27212
spec 27203 19110 27204
spec 27213 26844 27214
subst 27180 27182 27111 27210 27215
refl 27176
law 27217
subst 27179 27175 27111 27216 27218
+ 12548 19842
+ 4830 26750
= 27220 27221
spec 27203 64 27204
spec 27222 27102 27223
subst 27174 27176 27112 27219 27224
refl 27170
law 27226
subst 27173 27169 27112 27225 27227
+ 27028 1
+ 17 26750
= 27229 27230
spec 13078 7263 13079
spec 27231 27103 27232
subst 27108 27170 27113 27228 27233
subst 27108 27113 27026 27168 27234
* 51 26739
* 27095 26739
+ 27236 27237
* 51 27028
* 27098 27028
+ 27239 27240
= 27241 1
+ 26739 27237
+ 27028 27240
= 27244 27229
= 27240 1
+ 19110 26685
+ 26982 27247
+ 11455 26705
+ 26984 27249
= 27250 1
+ 26682 27247
+ 64 27252
+ 26702 27249
+ 4830 27254
= 27255 19842
+ 26702 19179
+ 11455 26729
= 27257 27258
+ 26788 1
+ 5 27260
= 26791 27261
all 27262
spec 34 26682 3680
spec 27263 19110 27264
spec 27259 26685 27265
refl 27253
law 27267
subst 27256 27252 27102 27266 27268
spec 26987 27247 26988
subst 27251 27253 27103 27269 27270
* 7283 26739
+ 26992 27272
* 5 27028
* 11159 27028
+ 27274 27275
= 27276 1
+ 26982 27272
+ 26984 27275
= 27279 26985
= 27275 1
* 7283 5
* 7283 7263
+ 27282 27283
* 11159 12548
+ 11486 27285
= 27286 1
+ 19110 27283
+ 11455 27285
= 27289 19179
= 27285 1
* 112 7263
* 1 27292
* 127 12548
* 5 27294
= 27295 59
= 27294 1
* 419 112
* 10402 127
= 27299 8868
refl 27298
law 27301
subst 27300 419 7263 12607 27302
= 1 27299
* 10402 1
* 127 324
= 27305 27306
spec 19598 17 19599
spec 27307 112 27308
subst 27304 27298 27292 27309 27302
subst 27297 27298 26876 27303 27310
subst 27297 26876 26684 26884 27311
refl 27293
law 27313
subst 27296 27292 26684 27312 27314
* 11159 1
* 5 7318
= 27316 27317
spec 85 112 7835
spec 27318 7263 27319
subst 27291 27293 26685 27315 27320
refl 27288
law 27322
subst 27290 27283 26685 27321 27323
+ 1 27285
= 27286 27325
= 11486 1
* 1 148
= 11477 59
refl 27328
law 27330
subst 27329 148 7826 8871 27331
spec 27318 5 27319
subst 27327 27328 19110 27332 27333
refl 27284
law 27335
subst 27326 27282 19110 27334 27336
subst 27287 27288 27247 27324 27337
* 11159 25
+ 11486 27316
= 27339 27340
* 7813 8
* 7813 5
+ 27343 7873
= 27342 27344
all 27345
spec 74 7283 3680
spec 27346 5 27347
spec 27341 7263 27348
subst 27281 27284 27247 27338 27349
refl 27278
law 27351
subst 27280 27272 27247 27350 27352
+ 1 27275
= 27276 27354
refl 27273
law 27356
subst 27355 26992 26982 26997 27357
subst 27277 27278 27248 27353 27358
* 27098 1
+ 59 27316
= 27360 27361
spec 79 7283 12614
spec 27362 26739 27363
subst 27246 27273 27248 27359 27364
subst 27246 27248 27103 27271 27365
refl 27243
law 27367
subst 27245 27237 27103 27366 27368
+ 1 27240
= 27241 27370
= 27239 1
+ 233 7374
* 51 12548
+ 4829 27374
= 27375 1
+ 5 7374
+ 17 27374
= 27378 25
spec 56 7263 3680
refl 27377
law 27381
subst 27379 7374 7263 27380 27382
+ 1 27374
= 27375 27384
refl 27373
law 27386
subst 27385 233 5 4834 27387
subst 27376 27377 26739 27383 27388
* 51 25
+ 4829 55
= 27390 27391
spec 19753 5 19754
spec 27392 7263 27393
subst 27372 27373 26739 27389 27394
refl 27238
law 27396
subst 27371 27236 26739 27395 27397
subst 27242 27243 27104 27369 27398
* 27099 1
+ 55 27360
= 27400 27401
spec 4841 27095 4842
spec 27402 26739 27403
subst 27101 27238 27104 27399 27404
subst 27101 27104 27026 27235 27405
* 27096 516
* 27099 26678
= 27408 27400
refl 27407
law 27410
subst 27409 516 26739 27004 27411
* 1 26678
= 26679 27413
= 737 1
+ 27095 51
+ 27098 51
= 27417 1
+ 51 7283
+ 1 27419
spec 12642 7283 12644
+ 7283 51
+ 1 27422
+ 11159 51
+ 5 27424
= 27425 8
+ 11159 1
+ 1 11159
= 27427 27428
spec 15 7283 3680
spec 27429 51 27430
refl 27423
law 27432
subst 27426 27422 27419 27431 27433
+ 27098 1
+ 5 27427
= 27435 27436
spec 22 7283 12654
spec 27437 51 27438
subst 27418 27423 27420 27434 27439
subst 27418 27420 27096 27421 27440
s 27095
= 1 27417
+ 27095 0
s 27444
+ 27098 0
s 27446
= 27447 193
add0 27095
law 27449
refl 27445
law 27451
subst 27448 27444 27095 27450 27452
addS 27095 0
law 27454
subst 27418 27445 27442 27453 27455
refl 27416
law 27457
subst 27443 27416 27442 27456 27458
= 737 193
= 639 1
* 4748 1
* 5554 5
= 27463 1
+ 55 324
+ 233 7294
= 27466 1
+ 1 324
+ 5 7294
= 27469 8
spec 8869 1 8870
refl 27468
law 27472
subst 27470 324 7283 27471 27473
+ 1 7294
= 27466 27475
refl 27465
law 27477
subst 27476 55 1 20242 27478
subst 27467 27468 27095 27474 27479
spec 8883 1 8884
subst 27464 27465 27095 27480 27481
= 639 64
refl 374
law 27484
subst 27483 369 4748 4772 27485
subst 27461 27462 27095 27482 27486
refl 515
law 27488
subst 27460 374 27095 27487 27489
subst 27415 27442 27416 27459 27490
subst 27415 27416 27096 27441 27491
refl 517
law 27493
subst 27414 515 27096 27492 27494
subst 27094 27407 27097 27412 27495
subst 27094 27097 27026 27406 27496
refl 518
law 27498
subst 27093 517 27026 27497 27499
subst 26681 27027 26690 27092 27500
subst 26681 26690 522 27022 27501
gen 27502
gen 27503
gen 27504
gen 27505
mp 527 26677 27506
intro 27507
imp 494 25526
all 27509
imp 27510 89
all 27511
imp 27512 89
imp 204 27513
all 27514
spec 27514 1 3680
spec 92 1 3680
mp 92 27516 27517
intro 27518
imp 373 25526
all 27520
imp 27521 89
all 27522
imp 27523 89
imp 450 27524
imp 27514 27525
all 27526
imp 1240 505
all 27528
imp 27529 89
all 27530
imp 27531 89
imp 97 27532
ind 27514
* 6 112
s 27535
* 27536 1
* 253 0
s 27538
= 27537 27539
imp 27540 89
all 27541
imp 27542 89
imp 1240 27543
all 27544
spec 27530 0 3680
spec 181 1 3680
imp 97 186
imp 251 27548
all 22476
spec 125 193 3680
spec 27550 0 27551
spec 27549 1 27552
mp 1240 27553 3680
mp 97 27554 16086
mp 180 27547 27555
intro 27556
dne 27557
intro 27558
gen 27559
mp 27545 27546 27560
intro 27561
intro 27562
mp 27533 27534 27563
spec 24778 5 24779
mp 102 27565 24781
mp 450 27566 3680
mp 204 3680 27567
* 24282 17
s 27569
= 25536 27570
imp 27571 89
all 27572
imp 27573 89
imp 6011 27574
all 27575
imp 27576 89
all 27577
imp 27578 89
* 455 5
= 27580 25723
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
all 27585
* 585 5
= 27587 25734
imp 27588 89
all 27589
imp 27590 89
imp 27591 89
all 27592
imp 27593 89
imp 2586 27594
imp 17000 27595
imp 24280 27596
imp 24273 27597
imp 12520 24330
imp 315 27599
all 27600
* 756 5
s 25759
= 27602 27603
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
all 27608
imp 27609 89
imp 450 27610
imp 9863 27611
imp 27601 27612
imp 24326 27613
all 27614
= 302 590
imp 27616 89
all 27617
imp 27618 89
= 59 761
imp 27620 89
all 27621
imp 27622 89
imp 434 27623
imp 315 27624
all 27625
* 789 5
* 23592 1
s 27628
= 27627 27629
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
all 27634
imp 27635 89
imp 450 27636
imp 446 27637
imp 27626 27638
imp 27619 27639
all 27640
all 27641
spec 471 112 3680
spec 27642 17 27643
spec 27615 17 27644
spec 27598 5 27645
mp 430 27646 3680
mp 442 27647 3680
spec 92 17 3680
mp 16944 27648 27649
mp 811 27650 3680
= 7 634
imp 27652 89
all 27653
imp 27654 89
* 25863 17
s 27656
= 25891 27657
imp 27658 89
all 27659
imp 27660 89
imp 27655 27661
all 27662
imp 27663 89
all 27664
imp 27665 89
* 24531 1
* 24562 17
s 27668
= 27667 27669
imp 27670 89
all 27671
imp 27672 89
imp 3400 27673
all 27674
imp 27675 89
all 27676
imp 27677 89
* 127 27657
+ 27679 17
* 25863 27680
s 27681
= 25891 27682
imp 27683 89
all 27684
imp 27685 89
imp 27655 27686
all 27687
* 17 25723
+ 27689 1
spec 27676 27690 3680
* 789 1
= 27692 5
imp 27693 89
all 27694
imp 27695 89
s 25963
* 25585 27697
* 112 27697
+ 27699 5
* 24282 27700
s 27701
= 1 27682
* 25863 1
s 27704
* 127 27705
+ 27706 1
* 25863 27707
s 27708
* 25865 27705
= 27709 27710
* 24562 1
s 27712
* 5 27713
+ 27714 1
* 24562 27715
s 27716
* 24562 5
s 27718
* 27719 27713
= 27717 27720
all 27721
spec 482 24282 3680
spec 27722 112 27723
spec 27711 5 27724
refl 27702
law 27726
subst 27703 27702 27698 27725 27727
imp 6781 89
* 25865 27657
= 25891 27730
imp 27731 89
all 27732
imp 27733 89
* 24562 435
s 27735
= 27692 27736
imp 27737 89
all 27738
imp 27739 89
* 27736 5
= 27692 27741
imp 27742 89
all 27743
imp 27744 89
imp 27740 27745
= 25815 17
imp 27747 89
all 27748
imp 27749 89
= 25815 69
imp 27751 89
all 27752
imp 27753 89
imp 27750 27754
all 27755
* 193 583
s 27757
spec 335 27758 3680
spec 27756 25585 27759
spec 27746 27697 27760
= 27667 27736
imp 27762 89
all 27763
imp 27764 89
imp 2774 27765
spec 27766 1 3680
spec 209 127 25479
spec 338 1 3680
spec 337 127 27769
mp 27655 27770 3680
mp 6554 27768 27771
mp 27729 27772 3680
mp 2146 27767 27773
mp 25895 27761 27774
mp 27734 3680 27775
intro 27776
* 24562 112
s 27778
* 27736 27779
= 27667 27780
imp 27781 89
all 27782
imp 27783 89
subst 4200 1 127 3680 4778
* 844 761
s 27786
* 27787 1
= 27788 5
imp 27789 89
all 27790
imp 27791 89
* 27697 25585
= 1 27730
* 25865 1
* 1 25865
= 27795 27796
spec 66 25585 3680
spec 27797 27697 27798
refl 27698
law 27800
subst 27794 27698 27793 27799 27801
* 23562 1
= 27803 27657
imp 27804 89
all 27805
imp 27806 89
= 27788 27779
imp 27808 89
all 27809
imp 27810 89
* 27779 5
= 27788 27812
imp 27813 89
all 27814
imp 27815 89
imp 27811 27816
* 948 794
s 27818
* 27819 1
= 27820 17
imp 27821 89
all 27822
imp 27823 89
= 27820 69
imp 27825 89
all 27826
imp 27827 89
imp 27824 27828
all 27829
spec 335 23533 3680
spec 27830 27697 27831
spec 27817 25585 27832
* 23533 17
= 27834 27697
spec 27805 17 3680
mp 27835 27836 3680
intro 27837
mp 27807 27833 27838
subst 27792 27793 27698 27802 27839
subst 27784 127 1 27785 27840
mp 27734 3680 27841
intro 27842
mp 27729 27777 27843
intro 27844
dne 27845
subst 27696 27698 27702 27728 27846
intro 27847
gen 27848
mp 27688 27691 27849
intro 27850
mp 27678 3680 27851
intro 27852
gen 27853
mp 27583 3680 27854
intro 27855
dne 27856
mp 27666 3680 27857
intro 27858
gen 27859
mp 27586 27651 27860
intro 27861
dne 27862
mp 27579 3680 27863
intro 27864
gen 27865
mp 27512 27568 27866
intro 27867
dne 27868
intro 27869
intro 27870
gen 27871
mp 27527 27564 27872
mp 27515 27519 27873
intro 27874
intro 27875
gen 27876
gen 27877
mp 514 27508 27878
intro 27879
s 148
* 17 27881
+ 27882 5
* 112 27883
s 27884
= 27885 1
* 17 17
* 5 27887
* 1 27888
+ 4807 4830
+ 27889 27890
+ 51 27891
s 419
* 27893 27881
= 1 27894
= 27894 1
+ 51 4830
+ 51 4807
* 27897 27898
+ 51 7263
+ 51 7826
* 27900 27901
= 27902 1
+ 27889 4830
+ 27898 27904
* 5 26684
+ 27906 7263
+ 27901 27907
= 27908 1
+ 4807 27904
+ 51 27910
+ 7826 27907
+ 51 27912
= 27913 302
+ 27906 1
+ 7826 27915
+ 27906 7828
= 27916 27917
+ 11454 8
+ 5 13073
= 27919 27920
all 27921
spec 34 4807 3680
spec 27922 27889 27923
spec 27918 4830 27924
refl 27911
law 27926
subst 27914 27910 27891 27925 27927
+ 27901 1
+ 51 7828
= 27929 27930
spec 9835 4807 9836
spec 27931 27904 27932
subst 27909 27911 27892 27928 27933
* 51 27898
* 4830 27898
+ 27935 27936
* 51 27901
* 7263 27901
+ 27938 27939
= 27940 1
+ 27898 27936
+ 27901 27939
= 27943 27929
= 27939 1
+ 4830 27889
+ 1 7263
= 7265 27947
spec 15 4830 3680
spec 27948 27889 27949
* 4830 4807
+ 26941 27951
* 7263 51
* 7263 7826
+ 27953 27954
= 27955 1
+ 4830 27951
+ 7263 27954
= 27958 7265
= 27954 1
* 1 27887
* 5 27961
* 5 26683
* 17 27963
= 27964 1
* 64 27887
spec 19816 27887 19817
* 59 27887
* 69 26683
* 1 26683
= 27969 27970
refl 27968
law 27972
subst 27971 59 64 19852 27973
= 1 27969
spec 84 27887 19857
subst 27975 27968 27962 27976 27973
subst 27965 27968 27966 27974 27977
subst 27965 27966 27889 27967 27978
* 17 4807
* 5 27980
* 112 7826
* 17 27982
= 27983 70
= 27982 1
* 4807 17
spec 7834 17 7836
* 70 17
* 148 112
= 27989 7283
refl 27988
law 27991
subst 27990 70 4807 7842 27992
= 1 27989
spec 7274 17 7847
subst 27994 27988 27980 27995 27992
subst 27985 27988 27986 27993 27996
subst 27985 27986 27961 27987 27997
refl 27981
law 27999
subst 27984 27980 27961 27998 28000
spec 7271 4807 7277
subst 27960 27981 27962 28001 28002
subst 27960 27962 27889 27979 28003
refl 27957
law 28005
subst 27959 27951 27889 28004 28006
+ 1 27954
= 27955 28008
spec 53 4830 3680
refl 27952
law 28011
subst 28009 26941 4830 28010 28012
subst 27956 27957 27946 28007 28013
* 7263 302
+ 27953 7269
= 28015 28016
* 12548 8
* 12548 5
+ 28019 13661
= 28018 28020
all 28021
spec 74 4830 3680
spec 28022 51 28023
spec 28017 4807 28024
subst 27945 27952 27946 28014 28025
subst 27945 27946 27904 27950 28026
refl 27942
law 28028
subst 27944 27936 27904 28027 28029
+ 1 27939
= 27940 28031
= 27938 1
* 51 51
* 51 4807
+ 28034 28035
* 51 7826
+ 28034 28037
= 28038 1
+ 51 28035
+ 51 28037
= 28041 302
spec 56 4807 3680
refl 28040
law 28044
subst 28042 28035 4807 28043 28045
+ 1 28037
= 28038 28047
spec 56 51 3680
refl 28036
law 28050
subst 28048 28034 51 28049 28051
subst 28039 28040 27898 28046 28052
* 51 302
+ 28034 55
= 28054 28055
spec 19753 51 19754
spec 28056 4807 28057
subst 28033 28036 27898 28053 28058
refl 27937
law 28060
subst 28032 27935 27898 28059 28061
subst 27941 27942 27905 28030 28062
* 27900 1
+ 55 7269
= 28064 28065
spec 4841 4830 4842
spec 28066 27898 28067
subst 27903 27937 27905 28063 28068
subst 27903 27905 27892 27934 28069
* 27897 473
* 27900 27881
= 28072 28064
= 27881 1
+ 4807 51
= 7828 8555
spec 15 4807 3680
spec 28076 51 28077
s 4807
+ 7826 51
= 1 28080
= 28080 1
+ 4807 0
s 28083
+ 7826 0
s 28085
= 28086 193
add0 4807
law 28088
refl 28084
law 28090
subst 28087 28083 4807 28089 28091
addS 4807 0
law 28093
subst 28082 28084 28079 28092 28094
refl 28075
law 28096
subst 28081 28075 28079 28095 28097
= 27881 193
refl 473
law 28100
subst 28099 70 4807 7842 28101
subst 28074 28079 28075 28098 28102
subst 28074 28075 27898 28078 28103
refl 28071
law 28105
subst 28073 473 27898 28104 28106
* 1 27881
= 27894 28108
= 27893 1
+ 4830 51
spec 27948 51 27949
s 4830
+ 7263 51
= 1 28114
= 28114 1
+ 4830 0
s 28117
+ 7263 0
s 28119
= 28120 193
add0 4830
law 28122
refl 28118
law 28124
subst 28121 28117 4830 28123 28125
addS 4830 0
law 28127
subst 28116 28118 28113 28126 28128
refl 28111
law 28130
subst 28115 28111 28113 28129 28131
= 27893 193
refl 478
law 28134
subst 28133 69 4830 7286 28135
subst 28110 28113 28111 28132 28136
subst 28110 28111 27897 28112 28137
refl 479
law 28139
subst 28109 478 27897 28138 28140
subst 27896 28071 27899 28107 28141
subst 27896 27899 27892 28070 28142
subst 27895 479 27892 28143 28140
+ 27891 51
+ 7826 7263
+ 27906 28146
+ 28147 51
= 28148 1
+ 51 27890
+ 27889 28150
+ 27906 302
+ 51 27915
= 28152 28153
* 17 26704
+ 28155 8
+ 28155 1
+ 5 28157
= 28156 28158
all 28159
spec 34 27889 3680
spec 28160 51 28161
spec 28154 27890 28162
+ 27890 51
+ 27889 28164
+ 28146 51
+ 27906 28166
= 28167 27915
= 28166 1
+ 4807 27897
+ 7826 302
= 28171 27930
spec 27922 51 27923
spec 28172 4830 28173
+ 4807 28111
+ 7826 28114
= 28176 7828
refl 28175
law 28178
subst 28177 28111 27897 28112 28179
+ 28146 1
+ 7826 7265
= 28181 28182
+ 11454 5
+ 28184 1
= 28185 27919
all 28186
spec 23 4807 3680
spec 28187 4830 28188
spec 28183 51 28189
subst 28169 28175 28170 28180 28190
subst 28169 28170 28150 28174 28191
refl 28165
law 28193
subst 28168 28164 28150 28192 28194
+ 28147 1
+ 27906 28181
= 28196 28197
+ 28155 5
+ 28199 1
= 28200 28156
all 28201
spec 23 27889 3680
spec 28202 27890 28203
spec 28198 51 28204
subst 28149 28165 28151 28195 28205
subst 28149 28151 27892 28163 28206
s 27891
= 1 28148
+ 27891 0
s 28210
+ 28147 0
s 28212
= 28213 193
add0 27891
law 28215
refl 28211
law 28217
subst 28214 28210 27891 28216 28218
addS 27891 0
law 28220
subst 28149 28211 28208 28219 28221
refl 28145
law 28223
subst 28209 28145 28208 28222 28224
= 27885 193
= 27884 1
* 1 4830
+ 28228 5
+ 1 28229
* 17 28230
* 5 7263
+ 28232 17
+ 5 28233
* 112 28234
= 28235 1
* 17 28229
+ 70 28237
* 112 28233
+ 148 28239
= 28240 1
+ 4807 28237
+ 7826 28239
= 28243 7828
= 28239 1
* 17 28228
+ 28246 69
* 112 28232
+ 28248 419
= 28249 1
+ 27889 69
+ 27906 419
= 28252 27915
refl 28251
law 28254
subst 28253 69 4830 7286 28255
+ 1 419
= 28249 28257
= 28248 1
* 17 4830
* 1 28260
* 5 27292
= 28262 59
= 27292 1
* 4830 17
spec 7271 17 7277
* 69 17
= 27298 7283
refl 28267
law 28269
subst 28268 69 4830 7286 28270
= 1 27298
spec 7293 17 7300
subst 28272 28267 28260 28273 28270
subst 28264 28267 28265 28271 28274
subst 28264 28265 27888 28266 28275
refl 28261
law 28277
subst 28263 28260 27888 28276 28278
* 4807 4830
spec 7834 4830 7836
* 70 4830
* 148 7263
= 28283 26682
refl 28282
law 28285
subst 28284 70 4807 7842 28286
= 1 28283
spec 7274 4830 7847
subst 28288 28282 28246 28289 28286
subst 28259 28282 28280 28287 28290
subst 28259 28280 28261 28281 28291
subst 28259 28261 27889 28279 28292
refl 28247
law 28294
subst 28258 28246 27889 28293 28295
subst 28250 28251 27904 28256 28296
+ 28232 1
* 112 28298
+ 28248 324
= 28299 28300
spec 7321 28228 7322
spec 28301 5 28302
subst 28245 28247 27904 28297 28303
refl 28242
law 28305
subst 28244 28237 27904 28304 28306
+ 1 28239
= 28240 28308
refl 28238
law 28310
subst 28309 70 4807 7842 28311
subst 28241 28242 27910 28307 28312
spec 7348 28229 7861
subst 28236 28238 27910 28313 28314
subst 28236 27910 27891 27925 28315
= 27884 324
= 27883 1
+ 28229 1
+ 28233 5
= 28320 1
+ 28228 13
+ 28232 8
+ 5 28298
= 28323 28324
* 17 12548
+ 28326 8
+ 28326 1
+ 5 28328
= 28327 28329
all 28330
spec 34 28228 3680
spec 28331 1 28332
spec 28325 5 28333
+ 28228 8
+ 28232 18
= 28336 28298
refl 28335
law 28338
subst 28337 8 13 26296 28339
+ 28233 1
+ 28232 25
= 28341 28342
+ 28326 5
+ 28344 1
= 28345 28327
all 28346
spec 23 28228 3680
spec 28347 5 28348
spec 28343 1 28349
subst 28321 28335 28322 28340 28350
subst 28321 28322 28230 28334 28351
= 27883 13
= 27882 1
* 5 27898
* 17 27901
= 28356 1
+ 5 28228
spec 4825 28228 4826
* 5 4807
+ 7333 28360
* 17 7826
+ 7335 28362
= 28363 1
+ 5 28360
+ 17 28362
= 28366 25
= 28362 1
* 64 17
spec 19816 17 19817
* 59 17
* 69 112
= 28372 7283
refl 28371
law 28374
subst 28373 59 64 19852 28375
= 1 28372
spec 84 17 19857
subst 28377 28371 28360 28378 28375
subst 28368 28371 28369 28376 28379
subst 28368 28369 28228 28370 28380
refl 28365
law 28382
subst 28367 28360 28228 28381 28383
+ 1 28362
= 28363 28385
refl 28361
law 28387
subst 28386 7333 5 7339 28388
subst 28364 28365 28358 28384 28389
spec 7345 4807 7351
subst 28357 28361 28358 28390 28391
subst 28357 28358 28229 28359 28392
= 27882 70
refl 474
law 28395
subst 28394 473 27898 28104 28396
subst 28354 28355 28229 28393 28397
refl 475
law 28399
subst 28353 474 28229 28398 28400
subst 28318 28319 28230 28352 28401
refl 476
law 28403
subst 28317 475 28230 28402 28404
subst 28227 28231 27891 28316 28405
refl 477
law 28407
subst 28226 476 27891 28406 28408
subst 27886 28208 28145 28225 28409
subst 27886 28145 27892 28207 28410
subst 27886 27892 479 28144 28411
gen 28412
gen 28413
gen 28414
mp 483 27880 28415
intro 28416
* 22932 5
* 23533 1
s 28419
= 28418 28420
imp 28421 89
all 28422
imp 28423 89
imp 28424 89
all 28425
imp 28426 89
= 58 435
imp 28428 89
all 28429
spec 24279 193 3680
spec 306 1 3680
mp 306 28431 28432
imp 706 186
imp 10834 28434
spec 27550 17 27551
spec 28435 112 28436
+ 193 5
= 28438 17
spec 492 5 3680
+ 6 17
= 28441 1
+ 51 13
+ 168 5
= 1 28444
= 28444 1
+ 6176 5
= 28447 1
+ 51 18
= 28449 302
refl 9833
law 28451
subst 28450 8 13 26296 28452
+ 6176 1
+ 51 25
= 28454 28455
spec 9835 5 9836
spec 28456 1 28457
subst 28448 9833 28443 28453 28458
= 28444 13
= 168 1
spec 4825 51 4826
= 1 3136
= 3136 1
= 6204 193
refl 4862
law 28466
subst 28465 4861 5 17529 28467
addS 5 0
law 28469
subst 28464 4862 6 28468 28470
refl 4808
law 28472
subst 28463 4808 6 28471 28473
subst 28461 4808 4821 28462 28474
refl 7
law 28476
subst 28460 6 4821 28475 28477
subst 28446 9832 28443 28459 28478
subst 28445 7 28443 28479 28477
+ 302 5
spec 9835 1 9836
spec 9834 5 28482
= 28441 42
refl 28438
law 28485
subst 28484 193 302 4875 28486
subst 28442 28481 28443 28483 28487
subst 28442 28443 7 28480 28488
subst 28442 7 17 3680 28489
mp 28439 28440 28490
intro 28491
mp 494 28437 28492
mp 1780 28493 3680
mp 2586 28433 28494
* 24421 5
s 27803
= 28496 28497
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
* 22932 1
* 22931 22931
* 22931 28506
s 28507
= 28505 28508
imp 28509 89
all 28510
= 302 22931
imp 28512 89
all 28513
imp 28514 89
spec 417 451 3680
spec 17907 435 17908
mp 17897 28517 6012
mp 24326 28518 3680
mp 28515 28516 28519
* 634 761
s 28521
* 28522 5
s 27788
= 28523 28524
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
all 28529
imp 28530 89
* 632 24420
* 8543 28532
+ 28533 5
* 24421 28534
= 28535 28497
imp 28536 89
all 28537
imp 28538 89
* 369 22931
* 2320 28540
+ 28541 1
spec 28529 28542 3680
* 22932 28542
* 23533 28541
s 28545
= 28544 28546
spec 28537 28541 3680
= 28535 1
* 22932 28541
+ 28550 28505
* 24421 28533
+ 28552 28496
= 28553 1
+ 28550 28508
* 24420 24420
* 24420 28556
s 28557
+ 28552 28558
= 28559 1
* 584 28541
s 28561
+ 28550 28562
* 23471 28533
s 28564
+ 28552 28565
= 28566 1
+ 22932 584
* 28568 28541
s 28569
+ 24421 23471
* 28571 28533
s 28572
* 1 28533
s 28574
= 28573 28575
= 1 23562
= 23562 1
+ 369 168
* 28579 583
s 28580
+ 632 369
* 28582 590
s 28583
= 28584 1
+ 22931 584
s 28586
= 1 28571
+ 24421 1
+ 24420 1
s 28590
= 28589 28591
spec 11 22931 3680
spec 28592 584 28593
refl 28568
law 28595
subst 28588 28568 28587 28594 28596
= 28584 193
* 28582 1
+ 642 374
= 28599 28600
+ 634 5
* 28602 1
+ 18034 59
= 28603 28604
all 28605
spec 80 369 3680
spec 28606 168 28607
spec 28601 583 28608
refl 28581
law 28610
subst 28598 28580 28586 28609 28611
subst 28585 28587 28568 28597 28612
s 7281
= 23562 28614
s 1465
= 1 28582
addS 369 17
law 28618
refl 28579
law 28620
subst 28617 28579 28616 28619 28621
= 634 193
subst 9825 1465 127 3680 9842
refl 632
law 28625
subst 28623 127 1465 28624 28626
subst 26266 28616 28579 28622 28627
refl 23533
law 28629
subst 28615 632 28579 28628 28630
subst 28578 28581 28568 28613 28631
subst 28577 23533 28568 28632 28630
refl 28570
law 28634
subst 28576 28568 23533 28633 28635
+ 28550 28561
s 28637
+ 28552 28564
s 28639
= 28640 193
= 1 28572
* 28571 1
* 24421 1
* 23471 1
+ 28644 28645
= 28643 28646
+ 28522 5
* 28648 1
* 28522 1
+ 28650 59
= 28649 28651
all 28652
spec 80 22932 3680
spec 28653 584 28654
spec 28647 28541 28655
refl 28569
law 28657
subst 28642 28569 28637 28656 28658
refl 28638
law 28660
subst 28641 28637 28569 28659 28661
addS 28550 28561
law 28663
subst 28567 28638 28570 28662 28664
subst 28567 28570 28546 28636 28665
+ 28552 193
= 28559 28667
= 1 28564
= 28564 1
* 168 2320
* 583 28540
* 28671 28672
* 590 28532
* 1 28674
= 28675 28557
* 369 8543
= 1 28677
= 28677 1
* 369 267
* 632 22696
= 28681 642
refl 28680
law 28683
subst 28682 267 583 3680 28684
+ 28232 7826
+ 4830 28686
+ 5 28687
= 1 28681
= 28681 1
+ 5 4830
* 4748 28691
* 5554 12535
= 28693 1
+ 28691 28686
+ 12535 1
+ 17 7265
= 28696 28697
spec 13078 4830 13079
spec 28698 28686 28699
* 51 28691
* 112 28691
+ 28701 28702
* 51 12535
* 127 12535
+ 28704 28705
= 28706 1
+ 28691 28702
+ 12535 28705
= 28709 28696
= 28705 1
+ 7826 28232
= 13073 13096
spec 15 7826 3680
spec 28713 28232 28714
* 112 4830
+ 148 28716
* 127 7263
+ 146 28718
= 28719 1
+ 7826 28716
+ 11454 28718
= 28722 13073
= 28718 1
* 5 419
* 17 10402
= 28726 70
refl 28725
law 28728
subst 28727 419 7263 12607 28729
* 7826 17
* 11454 1
* 17 7318
= 28732 28733
spec 7275 112 7276
spec 28734 17 28735
* 148 17
* 146 112
= 28738 7283
refl 28737
law 28740
subst 28739 148 7826 8871 28741
= 1 28738
* 146 1
* 127 70
= 28744 28745
spec 19598 5 19599
spec 28746 17 28747
subst 28743 28737 28716 28748 28741
subst 28724 28737 28731 28742 28749
subst 28724 28731 28725 28736 28750
subst 28724 28725 28232 28730 28751
refl 28721
law 28753
subst 28723 28716 28232 28752 28754
+ 1 28718
= 28719 28756
refl 28717
law 28758
subst 28757 148 7826 8871 28759
subst 28720 28721 28712 28755 28760
* 127 25
+ 146 7318
= 28762 28763
* 435 8
+ 13415 4471
= 28765 28766
all 28767
spec 74 112 3680
spec 28768 5 28769
spec 28764 4830 28770
subst 28711 28717 28712 28761 28771
subst 28711 28712 28686 28715 28772
refl 28708
law 28774
subst 28710 28702 28686 28773 28775
+ 1 28705
= 28706 28777
= 28704 1
+ 233 7371
+ 4829 7374
= 28781 1
+ 5 7371
+ 17 7374
= 28784 25
refl 28783
law 28786
subst 28785 7371 4830 7429 28787
+ 1 7374
= 28781 28789
refl 28780
law 28791
subst 28790 233 5 4834 28792
subst 28782 28783 28691 28788 28793
spec 27392 4830 27393
subst 28779 28780 28691 28794 28795
refl 28703
law 28797
subst 28778 28701 28691 28796 28798
subst 28707 28708 28695 28776 28799
spec 8883 28691 8884
subst 28694 28703 28695 28800 28801
subst 28694 28695 28688 28700 28802
* 4748 267
* 5554 22696
= 28805 8881
= 22696 1
* 6176 5
* 4748 17
= 28809 1
+ 233 69
+ 4829 419
= 28812 1
+ 5 69
+ 17 419
= 28815 25
refl 28814
law 28817
subst 28816 69 4830 7286 28818
= 28812 28257
refl 28811
law 28821
subst 28820 233 5 4834 28822
subst 28813 28814 28691 28819 28823
= 27462 27465
spec 4841 17 4842
spec 28825 5 28826
subst 28810 28811 28691 28824 28827
= 22696 4807
refl 267
law 28830
subst 28829 168 6176 6217 28831
subst 28807 28808 28691 28828 28832
refl 28804
law 28834
subst 28806 267 28691 28833 28835
* 1 22696
= 28681 28837
subst 28838 369 4748 4772 28684
subst 28690 28804 28692 28836 28839
subst 28690 28692 28688 28803 28840
subst 28689 28680 28688 28841 28684
* 6176 8857
* 4748 13071
= 28844 1
+ 4830 28232
+ 8857 28846
+ 7263 28326
+ 13071 28848
= 28849 1
+ 7826 28846
+ 5 28851
+ 11454 28848
+ 17 28853
= 28854 25
= 28853 1
+ 4830 28712
+ 11454 28326
+ 7263 28858
= 28859 7265
refl 28857
law 28861
subst 28860 28712 28686 28715 28862
+ 11454 7265
+ 7263 13073
= 28864 28865
+ 19111 8
+ 19111 1
+ 5 28868
= 28867 28869
all 28870
spec 34 7826 3680
spec 28871 4830 28872
spec 28866 28232 28873
subst 28856 28857 28687 28863 28874
refl 28852
law 28876
subst 28855 28851 28687 28875 28877
spec 13075 28846 13080
subst 28850 28852 28688 28878 28879
* 51 8857
* 17 8857
+ 28881 28882
* 51 13071
* 112 13071
+ 28884 28885
= 28886 1
+ 8857 28882
+ 13071 28885
= 28889 13072
= 28885 1
+ 69 28362
* 112 11454
+ 419 28893
= 28894 1
+ 4830 28362
+ 7263 28893
= 28897 7265
= 28893 1
* 4830 112
spec 7271 112 7277
* 419 127
= 28902 8868
refl 28372
law 28904
subst 28903 69 4830 7286 28905
= 1 28902
spec 7293 112 7300
subst 28907 28372 28362 28908 28905
subst 28899 28372 28900 28906 28909
subst 28899 28900 28232 28901 28910
refl 28896
law 28912
subst 28898 28362 28232 28911 28913
+ 1 28893
= 28894 28915
refl 28892
law 28917
subst 28916 69 4830 7286 28918
subst 28895 28896 28846 28914 28919
spec 7316 7826 7323
subst 28891 28892 28846 28920 28921
refl 28888
law 28923
subst 28890 28882 28846 28922 28924
+ 1 28885
= 28886 28926
= 28884 1
+ 233 28037
* 51 11454
+ 4829 28930
= 28931 1
+ 5 28037
+ 17 28930
= 28934 25
spec 56 7826 3680
refl 28933
law 28937
subst 28935 28037 7826 28936 28938
+ 1 28930
= 28931 28940
refl 28929
law 28942
subst 28941 233 5 4834 28943
subst 28932 28933 8857 28939 28944
spec 27392 7826 27393
subst 28928 28929 8857 28945 28946
refl 28883
law 28948
subst 28927 28881 8857 28947 28949
subst 28887 28888 28847 28925 28950
spec 28825 8857 28826
subst 28845 28883 28847 28951 28952
subst 28845 28847 28688 28880 28953
* 6176 2320
* 4748 8543
= 28956 27462
refl 28955
law 28958
subst 28957 2320 8857 8891 28959
* 1 8543
= 28677 28961
refl 28671
law 28963
subst 28962 168 6176 6217 28964
subst 28679 28955 28843 28960 28965
subst 28679 28843 28688 28954 28966
subst 28679 28688 28680 28842 28967
subst 28679 28680 22931 28685 28968
subst 28678 28671 22931 28969 28964
* 24420 1
= 28971 28557
= 1 28674
= 28674 1
* 583 369
* 28975 22931
* 590 632
* 28977 24420
* 1 24420
= 28978 28979
spec 7387 369 7388
refl 28976
law 28982
subst 28980 28975 22931 28981 28983
= 1 28978
* 28977 1
* 590 642
= 28986 28987
spec 7416 369 7417
spec 28988 22931 28989
subst 28985 28976 28672 28990 28983
subst 28974 28976 28506 28984 28991
refl 28672
law 28993
subst 28973 28672 28506 28992 28994
refl 28507
law 28996
subst 28972 28506 28672 28995 28997
subst 28676 22931 28671 28970 28998
* 8543 1
* 23471 29000
* 28677 4705
= 29001 29002
* 23517 59
* 639 13444
= 29004 29005
all 29006
* 6763 59
* 1386 70
= 29008 29009
all 29010
all 29011
spec 425 168 3680
spec 29012 583 29013
spec 29007 2320 29014
spec 29003 28540 29015
subst 28670 28673 28507 28999 29016
refl 28561
law 29018
subst 28669 28561 28507 29017 29019
refl 28555
law 29021
subst 28668 28507 28561 29020 29022
subst 28560 28563 28546 28666 29023
+ 28552 1
= 28553 29025
refl 28551
law 29027
subst 29026 28505 28508 3680 29028
subst 28554 28555 28546 29024 29029
+ 28533 1
* 24421 29031
+ 28552 28644
= 29032 29033
* 28522 8
+ 28523 28650
= 29035 29036
all 29037
spec 74 22932 3680
spec 29038 28541 29039
spec 29034 1 29040
subst 28549 28551 28546 29030 29041
mp 28547 28548 29042
intro 29043
mp 28539 28543 29044
intro 29045
mp 28531 3680 29046
intro 29047
gen 29048
mp 28511 28520 29049
intro 29050
dne 29051
mp 28504 3680 29052
intro 29053
gen 29054
mp 28430 28495 29055
intro 29056
dne 29057
mp 28427 3680 29058
intro 29059
gen 29060
mp 449 3680 29061
intro 29062
dne 29063
intro 29064
intro 29065
intro 29066
intro 29067
gen 29068
gen 29069
gen 29070
gen 29071
mp 472 28417 29072
intro 29073
* 10402 69
= 29075 1
* 112 83
* 112 69
* 127 29078
= 29079 1
* 112 19815
* 146 148
= 1 29082
spec 28746 70 28747
refl 421
law 29085
subst 29083 421 29081 29084 29086
= 29079 7318
= 29078 1
* 17 148
= 1 29090
= 29090 1
= 29090 70
refl 19815
law 29094
subst 29093 70 4807 7842 29095
subst 29092 28360 28228 28381 29096
subst 29091 19815 28228 29097 29095
* 17 64
= 28716 1
* 1 69
= 28725 59
refl 29101
law 29103
subst 29102 69 4830 7286 29104
* 4807 5
spec 7834 5 7836
* 70 5
= 28737 4807
refl 29108
law 29110
subst 29109 70 4807 7842 29111
= 1 28737
spec 7274 5 7847
subst 29113 29108 29099 29114 29111
subst 29100 29108 29106 29112 29115
subst 29100 29106 29101 29107 29116
subst 29100 29101 28228 29105 29117
= 29078 324
refl 83
law 29120
subst 29119 59 64 19852 29121
subst 29089 29099 28228 29118 29122
subst 29089 28228 19815 29098 29123
refl 29077
law 29125
subst 29088 83 19815 29124 29126
subst 29080 29081 421 29087 29127
spec 27307 59 27308
subst 29076 29077 421 29128 29129
gen 29130
gen 29131
gen 29132
gen 29133
mp 426 29074 29134
intro 29135
spec 408 1 3680
mp 315 29137 3680
* 17 27887
s 29139
= 1413 29140
imp 29141 89
all 29142
imp 29143 89
s 59
* 6 29145
= 29146 412
spec 29142 29145 3680
s 64
* 193 29149
* 1 1
* 1 29151
s 29152
= 29150 29153
subst 10404 5 193 3680 10464
* 6 5
s 29156
* 23163 29157
= 29158 1
+ 29151 29152
+ 29151 29160
+ 29151 29161
+ 1 29162
+ 1 29163
+ 1 29164
+ 51 29165
+ 51 29166
* 193 193
* 193 29168
s 29169
* 6 6
* 6 29171
s 29172
= 1 29173
= 29173 1
+ 29166 51
+ 410 411
+ 410 29177
+ 410 29178
+ 5 29179
+ 5 29180
+ 5 29181
+ 51 29182
+ 29183 51
= 29184 1
+ 29165 51
+ 51 29186
+ 29182 51
+ 51 29188
= 29189 302
= 29188 1
+ 51 29164
+ 1 29192
spec 12642 29164 12644
+ 29164 51
+ 1 29195
+ 29181 51
+ 5 29197
= 29198 8
= 29197 1
+ 51 29163
+ 1 29201
spec 12642 29163 12644
+ 29163 51
+ 1 29204
+ 29180 51
+ 5 29206
= 29207 8
= 29206 1
+ 51 29162
+ 1 29210
spec 12642 29162 12644
+ 29162 51
+ 1 29213
+ 29179 51
+ 5 29215
= 29216 8
= 29215 1
+ 51 29161
+ 29151 29219
+ 410 302
+ 410 1
+ 51 29222
= 29221 29223
+ 27887 8
+ 27887 1
+ 5 29226
= 29225 29227
all 29228
spec 34 29151 3680
spec 29229 51 29230
spec 29224 29161 29231
+ 29161 51
+ 29151 29233
+ 29178 51
+ 410 29235
= 29236 29222
= 29235 1
+ 51 29160
+ 29151 29239
spec 29224 29160 29231
+ 29160 51
+ 29151 29242
+ 29177 51
+ 410 29244
= 29245 29222
= 29244 1
+ 51 29152
+ 29151 29248
spec 29224 29152 29231
+ 29152 51
+ 29151 29251
+ 411 51
+ 410 29253
= 29254 29222
+ 411 1
+ 1 411
= 29256 29257
spec 15 29152 3680
spec 29258 51 29259
refl 29252
law 29261
subst 29255 29251 29248 29260 29262
+ 29177 1
+ 410 29256
= 29264 29265
+ 27887 5
+ 29267 1
= 29268 29225
all 29269
spec 23 29151 3680
spec 29270 29152 29271
spec 29266 51 29272
subst 29247 29252 29249 29263 29273
subst 29247 29249 29239 29250 29274
refl 29243
law 29276
subst 29246 29242 29239 29275 29277
+ 29178 1
+ 410 29264
= 29279 29280
spec 29270 29160 29271
spec 29281 51 29282
subst 29238 29243 29240 29278 29283
subst 29238 29240 29219 29241 29284
refl 29234
law 29286
subst 29237 29233 29219 29285 29287
+ 29179 1
+ 410 29279
= 29289 29290
spec 29270 29161 29271
spec 29291 51 29292
subst 29218 29234 29220 29288 29293
subst 29218 29220 29210 29232 29294
refl 29214
law 29296
subst 29217 29213 29210 29295 29297
+ 29180 1
+ 5 29289
= 29299 29300
spec 22 29162 12654
spec 29301 51 29302
subst 29209 29214 29211 29298 29303
subst 29209 29211 29201 29212 29304
refl 29205
law 29306
subst 29208 29204 29201 29305 29307
+ 29181 1
+ 5 29299
= 29309 29310
spec 22 29163 12654
spec 29311 51 29312
subst 29200 29205 29202 29308 29313
subst 29200 29202 29192 29203 29314
refl 29196
law 29316
subst 29199 29195 29192 29315 29317
+ 29182 1
+ 5 29309
= 29319 29320
spec 22 29164 12654
spec 29321 51 29322
subst 29191 29196 29193 29318 29323
subst 29191 29193 29166 29194 29324
refl 29187
law 29326
subst 29190 29186 29166 29325 29327
+ 29183 1
+ 51 29319
= 29329 29330
spec 9835 29165 9836
spec 29331 51 29332
subst 29185 29187 29167 29328 29333
s 29166
= 1 29184
+ 29166 0
s 29337
+ 29183 0
s 29339
= 29340 193
add0 29166
law 29342
refl 29338
law 29344
subst 29341 29337 29166 29343 29345
addS 29166 0
law 29347
subst 29185 29338 29335 29346 29348
refl 29176
law 29350
subst 29336 29176 29335 29349 29351
= 29173 193
= 29172 1
+ 1 29151
+ 1 29355
+ 51 29356
* 302 29357
+ 5 410
+ 5 29359
+ 51 29360
* 4821 29361
= 29362 1
+ 1 29161
+ 29357 29364
+ 5 29178
+ 29361 29366
= 29367 1
+ 29356 29364
+ 51 29369
+ 29360 29366
+ 51 29371
= 29372 302
= 29371 1
+ 29355 29364
+ 1 29375
+ 29359 29366
+ 5 29377
= 29378 8
= 29377 1
+ 29151 29364
+ 1 29381
+ 410 29366
+ 5 29383
= 29384 8
+ 410 8
+ 5 29222
= 29386 29387
spec 29229 1 29230
spec 29388 29161 29389
refl 29382
law 29391
subst 29385 29381 29163 29390 29392
+ 29359 1
= 29394 29387
spec 22 29151 12654
spec 29395 29364 29396
subst 29380 29382 29164 29393 29397
refl 29376
law 29399
subst 29379 29375 29164 29398 29400
+ 29360 1
+ 5 29394
= 29402 29403
spec 22 29355 12654
spec 29404 29364 29405
subst 29374 29376 29165 29401 29406
refl 29370
law 29408
subst 29373 29369 29165 29407 29409
+ 29361 1
+ 51 29402
= 29411 29412
spec 9835 29356 9836
spec 29413 29364 29414
subst 29368 29370 29166 29410 29415
* 51 29357
* 1 29357
+ 29417 29418
* 51 29361
* 5 29361
+ 29420 29421
= 29422 1
+ 29357 29418
+ 29361 29421
= 29425 29411
= 29421 1
* 1 29356
+ 52 29428
* 5 29360
+ 7333 29430
= 29431 1
+ 1 29428
+ 5 29430
= 29434 8
= 29430 1
* 1 29355
+ 29151 29437
* 5 29359
+ 410 29439
= 29440 29222
* 5 8
+ 410 59
= 29442 29443
spec 73 1 7768
spec 29444 29151 29445
refl 29438
law 29447
subst 29441 29437 29160 29446 29448
spec 29444 29355 29445
subst 29436 29438 29161 29449 29450
refl 29433
law 29452
subst 29435 29428 29161 29451 29453
+ 1 29430
= 29431 29455
refl 29429
law 29457
subst 29456 52 1 7761 29458
subst 29432 29433 29364 29454 29459
spec 7767 29356 7769
subst 29427 29429 29364 29460 29461
refl 29424
law 29463
subst 29426 29418 29364 29462 29464
+ 1 29421
= 29422 29466
= 29420 1
* 51 29356
+ 28034 29469
* 51 29360
+ 28034 29471
= 29472 1
+ 51 29469
+ 51 29471
= 29475 302
= 29471 1
* 51 29355
+ 55 29478
* 51 29359
+ 233 29480
= 29481 1
+ 1 29478
+ 5 29480
= 29484 8
= 29480 1
* 51 29151
+ 55 29487
* 51 410
+ 233 29489
= 29490 1
+ 1 29487
+ 5 29489
= 29493 8
spec 56 29151 3680
refl 29492
law 29496
subst 29494 29487 29151 29495 29497
+ 1 29489
= 29490 29499
refl 29488
law 29501
subst 29500 55 1 20242 29502
subst 29491 29492 29355 29498 29503
spec 19753 1 19754
spec 19752 29151 29505
subst 29486 29488 29355 29504 29506
refl 29483
law 29508
subst 29485 29478 29355 29507 29509
+ 1 29480
= 29481 29511
refl 29479
law 29513
subst 29512 55 1 20242 29514
subst 29482 29483 29356 29510 29515
spec 19752 29355 29505
subst 29477 29479 29356 29516 29517
refl 29474
law 29519
subst 29476 29469 29356 29518 29520
+ 1 29471
= 29472 29522
refl 29470
law 29524
subst 29523 28034 51 28049 29525
subst 29473 29474 29357 29521 29526
spec 28056 29356 28057
subst 29468 29470 29357 29527 29528
refl 29419
law 29530
subst 29467 29417 29357 29529 29531
subst 29423 29424 29365 29465 29532
spec 4840 29357 4843
subst 29363 29419 29365 29533 29534
subst 29363 29365 29166 29416 29535
* 302 29168
* 4821 29171
= 29538 4838
= 29171 1
* 302 302
* 4821 4821
= 29542 1
+ 302 29355
spec 9834 29355 28482
* 1 302
+ 28054 29546
* 51 4821
* 5 4821
+ 29548 29549
= 29550 1
+ 302 29546
+ 4821 29549
= 29553 9832
= 29549 1
+ 52 29151
+ 7333 410
+ 1 410
= 29557 29558
refl 29556
law 29560
subst 29559 52 1 7761 29561
spec 7767 1 7769
subst 29555 29556 29355 29562 29563
refl 29552
law 29565
subst 29554 29546 29355 29564 29566
+ 1 29549
= 29550 29568
= 29548 1
+ 28034 233
= 29571 1
+ 51 55
+ 51 233
= 29574 302
refl 29573
law 29576
subst 29575 55 1 20242 29577
+ 1 233
= 29571 29579
refl 28055
law 29581
subst 29580 28034 51 28049 29582
subst 29572 29573 302 29578 29583
spec 28056 1 28057
subst 29570 28055 302 29584 29585
refl 29547
law 29587
subst 29569 28054 302 29586 29588
subst 29551 29552 29544 29567 29589
spec 4840 302 4843
subst 29543 29547 29544 29590 29591
subst 29543 29544 29357 29545 29592
* 302 193
* 4821 6
= 29595 4838
refl 29594
law 29597
subst 29596 193 302 4875 29598
* 1 6
= 29171 29600
refl 29168
law 29602
subst 29601 193 302 4875 29603
subst 29540 29594 29541 29599 29604
subst 29540 29541 29357 29593 29605
refl 29537
law 29607
subst 29539 29168 29357 29606 29608
* 1 29171
= 29172 29610
refl 29169
law 29612
subst 29611 193 302 4875 29613
subst 29354 29537 29358 29609 29614
subst 29354 29358 29166 29536 29615
refl 29170
law 29617
subst 29353 29169 29166 29616 29618
subst 29175 29335 29176 29352 29619
subst 29175 29176 29167 29334 29620
subst 29174 29170 29167 29621 29618
+ 51 302
+ 51 29355
* 29623 29624
+ 51 4821
+ 51 29359
* 29626 29627
= 29628 1
+ 1 29364
+ 51 29630
+ 29624 29631
+ 5 29366
+ 51 29633
+ 29627 29634
= 29635 1
+ 29355 29631
+ 51 29637
+ 29359 29634
+ 51 29639
= 29640 302
= 29639 1
+ 29151 29631
+ 1 29643
+ 410 29634
+ 5 29645
= 29646 8
= 29645 1
+ 29151 29630
+ 51 29649
+ 410 29633
+ 51 29651
= 29652 302
= 29651 1
spec 29388 29364 29389
subst 29654 29382 29164 29393 29655
refl 29650
law 29657
subst 29653 29649 29164 29656 29658
spec 29224 29630 29231
subst 29648 29650 29192 29659 29660
refl 29644
law 29662
subst 29647 29643 29192 29661 29663
spec 29395 29631 29396
subst 29642 29644 29193 29664 29665
subst 29642 29193 29166 29194 29666
refl 29638
law 29668
subst 29641 29637 29166 29667 29669
+ 29627 1
+ 51 29394
= 29671 29672
spec 9835 29355 9836
spec 29673 29631 29674
subst 29636 29638 29167 29670 29675
* 51 29624
* 302 29624
+ 29677 29678
* 51 29627
* 4821 29627
+ 29680 29681
= 29682 1
+ 29624 29678
+ 29627 29681
= 29685 29671
= 29681 1
+ 1 29160
+ 29624 29688
+ 5 29177
+ 29627 29690
= 29691 1
+ 29355 29688
+ 51 29693
+ 29359 29690
+ 51 29695
= 29696 302
= 29695 1
+ 29151 29688
+ 1 29699
+ 410 29690
+ 5 29701
= 29702 8
spec 29388 29160 29389
refl 29700
law 29705
subst 29703 29699 29364 29704 29706
spec 29395 29688 29396
subst 29698 29700 29630 29707 29708
refl 29694
law 29710
subst 29697 29693 29630 29709 29711
spec 29673 29688 29674
subst 29692 29694 29631 29712 29713
* 1 29624
+ 29677 29715
* 5 29627
+ 29680 29717
= 29718 1
+ 29624 29715
+ 29627 29717
= 29721 29671
= 29717 1
+ 52 29437
+ 7333 29439
= 29725 1
+ 1 29437
+ 5 29439
= 29728 8
refl 29727
law 29730
subst 29729 29437 29160 29446 29731
+ 1 29439
= 29725 29733
refl 29724
law 29735
subst 29734 52 1 7761 29736
subst 29726 29727 29688 29732 29737
spec 7767 29355 7769
subst 29723 29724 29688 29738 29739
refl 29720
law 29741
subst 29722 29715 29688 29740 29742
+ 1 29717
= 29718 29744
= 29680 1
+ 28034 29478
+ 28034 29480
= 29748 1
+ 51 29478
+ 51 29480
= 29751 302
refl 29750
law 29753
subst 29752 29478 29355 29507 29754
= 29748 29511
refl 29747
law 29757
subst 29756 28034 51 28049 29758
subst 29749 29750 29624 29755 29759
spec 28056 29355 28057
subst 29746 29747 29624 29760 29761
refl 29716
law 29763
subst 29745 29677 29624 29762 29764
subst 29719 29720 29689 29743 29765
spec 4840 29624 4843
subst 29687 29716 29689 29766 29767
subst 29687 29689 29631 29714 29768
refl 29684
law 29770
subst 29686 29678 29631 29769 29771
+ 1 29681
= 29682 29773
refl 29679
law 29775
subst 29774 29677 29624 29762 29776
subst 29683 29684 29632 29772 29777
* 29626 1
+ 55 4838
= 29779 29780
spec 4841 302 4842
spec 29781 29624 29782
subst 29629 29679 29632 29778 29783
subst 29629 29632 29167 29676 29784
* 193 1
s 29786
* 29623 29787
* 29626 29157
= 29789 29779
= 29157 1
+ 29355 51
+ 29359 51
= 29793 1
+ 51 29151
+ 1 29795
spec 12642 29151 12644
+ 29151 51
+ 1 29798
+ 410 51
+ 5 29800
= 29801 8
= 29222 29558
spec 15 29151 3680
spec 29803 51 29804
refl 29799
law 29806
subst 29802 29798 29795 29805 29807
spec 29395 51 29396
subst 29794 29799 29796 29808 29809
subst 29794 29796 29624 29797 29810
s 29355
= 1 29793
+ 29355 0
s 29814
+ 29359 0
s 29816
= 29817 193
add0 29355
law 29819
refl 29815
law 29821
subst 29818 29814 29355 29820 29822
addS 29355 0
law 29824
subst 29794 29815 29812 29823 29825
refl 29792
law 29827
subst 29813 29792 29812 29826 29828
= 29157 193
= 29156 1
* 302 1
* 4821 5
= 29833 1
+ 55 29151
+ 233 410
= 29836 29558
refl 29835
law 29838
subst 29837 55 1 20242 29839
spec 4840 1 4843
subst 29834 29835 29355 29840 29841
= 29156 64
refl 29786
law 29844
subst 29843 193 302 4875 29845
subst 29831 29832 29355 29842 29846
refl 29787
law 29848
subst 29830 29786 29355 29847 29849
subst 29791 29812 29792 29829 29850
subst 29791 29792 29624 29811 29851
refl 29788
law 29853
subst 29790 29787 29624 29852 29854
* 1 29157
= 29158 29856
s 193
= 23163 1
+ 302 51
+ 4821 51
= 29861 1
+ 51 4803
+ 51 4808
= 29864 302
refl 29863
law 29866
subst 29865 4803 302 4849 29867
spec 9834 51 28482
subst 29862 29863 29623 29868 29869
s 302
= 1 29861
+ 302 0
s 29873
+ 4821 0
s 29875
= 29876 193
add0 302
law 29878
refl 29874
law 29880
subst 29877 29873 302 29879 29881
addS 302 0
law 29883
subst 29862 29874 29871 29882 29884
refl 29860
law 29886
subst 29872 29860 29871 29885 29887
= 23163 193
refl 29858
law 29890
subst 29889 193 302 4875 29891
subst 29859 29871 29860 29888 29892
subst 29859 29860 29623 29870 29893
* 29858 29787
refl 29895
law 29896
subst 29857 29858 29623 29894 29897
subst 29159 29788 29625 29855 29898
subst 29159 29625 29167 29785 29899
subst 29159 29167 29170 29622 29900
subst 29154 193 5 29155 29901
mp 29147 29148 29902
intro 29903
mp 29144 3680 29904
intro 29905
gen 29906
mp 196 29138 29907
intro 29908
dne 29909
intro 29910
gen 29911
mp 418 29136 29912
intro 29913
spec 13276 1 13277
mp 315 29915 3680
mp 13274 29916 16122
intro 29917
mp 192 16134 29918
intro 29919
gen 29920
mp 409 29914 29921
intro 29922
imp 396 89
all 29924
= 24799 17
imp 29926 89
all 29927
imp 29928 89
imp 29929 89
imp 687 29930
imp 29931 89
imp 29932 89
all 29933
imp 29934 89
spec 386 4876 3680
spec 29935 17 29936
imp 695 89
all 29938
imp 29939 89
spec 29938 1 3680
imp 24806 695
* 452 1
+ 29943 5
= 29944 583
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
imp 22661 29949
imp 29950 89
imp 29951 22670
all 29952
= 389 590
imp 29954 89
all 29955
imp 29956 89
imp 29957 89
imp 257 29958
imp 29959 89
= 590 259
imp 29961 89
all 29962
imp 29963 89
imp 29964 89
imp 257 29965
imp 29966 89
imp 29960 29967
all 29968
all 29969
spec 400 112 3680
spec 29970 17 29971
spec 29953 5 29972
spec 29942 1 29973
mp 396 29974 3680
mp 266 29941 29975
intro 29976
mp 29940 3680 29977
intro 29978
gen 29979
mp 29925 29937 29980
intro 29981
dne 29982
gen 29983
gen 29984
gen 29985
mp 407 29923 29986
intro 29987
mp 395 3680 24945
intro 29989
dne 29990
mp 257 3680 29991
mp 393 3680 3680
intro 29993
intro 29994
mp 395 3680 29995
intro 29996
dne 29997
spec 535 1 3680
= 1 24958
subst 30000 389 127 3680 24966
subst 6762 389 259 24967 30001
mp 260 29999 30002
intro 30003
mp 537 3680 30004
intro 30005
gen 30006
mp 392 29998 30007
intro 30008
dne 30009
mp 263 29992 30010
intro 30011
intro 30012
gen 30013
gen 30014
gen 30015
gen 30016
mp 401 29988 30017
intro 30018
= 375 168
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
imp 373 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
imp 385 30029
all 30030
= 7 168
imp 30032 89
all 30033
imp 30034 89
+ 1413 5
= 30036 0
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
imp 30035 30041
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
ind 385
+ 58 0
= 30048 0
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
imp 306 30053
imp 30054 89
spec 30044 0 3680
mp 306 3680 28432
* 193 0
+ 30058 0
= 30059 0
spec 30050 0 3680
* 6 0
+ 30062 0
= 30063 1
mul0 193
law 30065
add0 30058
law 30067
subst 30064 30058 0 30066 30068
mp 30060 30061 30069
intro 30070
mp 30052 30057 30071
intro 30072
mp 30055 30056 30073
intro 30074
mp 30046 30047 30075
+ 642 5
= 30077 369
imp 30078 89
all 30079
imp 30080 89
imp 30081 89
imp 6011 30082
imp 30083 89
imp 30084 89
all 30085
imp 30086 89
mp 379 3680 3680
intro 30088
intro 30089
mp 381 3680 30090
intro 30091
dne 30092
+ 18034 5
= 30094 632
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 27655 30099
imp 30100 89
imp 30101 89
all 30102
imp 30103 89
= 6 369
imp 30105 89
= 16650 632
imp 30107 89
all 30108
imp 30109 89
+ 642 168
= 30111 369
imp 30112 89
all 30113
imp 30114 89
imp 30115 89
imp 30110 30116
imp 30117 89
spec 30102 6 3680
imp 28461 89
imp 30120 16710
imp 21674 30121
spec 210 6 3680
spec 30122 369 30123
mp 24160 30124 3680
mp 30106 30125 3680
mp 30110 3680 30126
+ 374 6
= 30128 168
spec 30113 1 3680
+ 639 168
= 30131 1
s 375
s 24988
= 30134 193
refl 30133
law 30136
subst 30135 375 17 3680 30137
addS 374 5
law 30139
subst 30132 30133 168 30138 30140
mp 30129 30130 30141
intro 30142
mp 30115 30127 30143
intro 30144
mp 30118 30119 30145
intro 30146
mp 30104 3680 30147
intro 30148
+ 642 0
= 30150 369
imp 30151 89
all 30152
imp 30153 89
imp 30154 89
imp 17901 30155
imp 30156 89
spec 30102 0 3680
spec 306 112 3680
mp 17901 3680 30159
* 369 193
+ 30161 0
= 30162 168
spec 30152 193 3680
+ 25391 0
= 30165 1
+ 374 369
= 25236 1
+ 64 1
+ 64 168
= 30169 30170
= 1 168
refl 6
law 30173
subst 30172 6 369 3680 30174
subst 8848 369 6 30175 8850
+ 58 6
refl 30177
law 30178
subst 30171 6 369 30176 30179
subst 30168 30128 168 30141 30180
mulS 369 1
law 30182
add0 30161
law 30184
subst 30166 30161 30167 30183 30185
subst 30166 30167 168 30181 30186
mp 30163 30164 30187
intro 30188
mp 30154 30160 30189
intro 30190
mp 30157 30158 30191
intro 30192
mp 30104 3680 30193
intro 30194
mp 30106 30149 30195
intro 30196
dne 30197
mp 30104 3680 30198
intro 30199
gen 30200
mp 378 30093 30201
intro 30202
dne 30203
intro 30204
mp 381 3680 25127
intro 30206
dne 30207
mp 373 30205 30208
mp 30087 3680 30209
intro 30210
gen 30211
mp 384 3680 30212
intro 30213
dne 30214
intro 30215
gen 30216
mp 30031 30076 30217
gen 30218
mp 387 30019 30219
intro 30220
imp 16715 354
imp 315 30222
all 30223
imp 30224 358
imp 30225 89
imp 30226 89
imp 315 30227
imp 30228 89
imp 30229 89
all 30230
imp 30231 89
imp 366 30232
all 30233
imp 16056 354
imp 315 30235
all 30236
imp 30237 200
imp 30238 89
imp 30239 89
imp 315 30240
imp 30241 89
imp 30242 89
all 30243
imp 30244 89
ind 366
= 59 168
imp 30247 89
all 30248
imp 30249 89
imp 16056 30250
imp 315 30251
all 30252
imp 102 89
imp 30253 30254
imp 30255 89
imp 30256 89
imp 306 30257
imp 30258 89
spec 30243 193 3680
= 302 0
imp 30261 89
all 30262
imp 30263 89
spec 181 0 3680
imp 108 315
imp 311 30266
all 30267
spec 125 51 3680
spec 30268 1 30269
spec 30267 0 30270
mp 315 30271 3680
mp 16056 30272 3680
mp 30264 30265 30273
intro 30274
dne 30275
intro 30276
intro 30277
gen 30278
mp 30253 3680 30279
mp 102 30280 24781
intro 30281
mp 30256 30057 30282
intro 30283
mp 30259 30260 30284
intro 30285
mp 30245 30246 30286
= 8 632
imp 30288 89
all 30289
imp 30290 89
imp 30291 354
imp 315 30292
all 30293
imp 706 89
imp 30294 30295
imp 30296 89
imp 30297 89
imp 315 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
* 5 168
= 302 30304
imp 30305 89
all 30306
imp 30307 89
= 59 12480
imp 30309 89
all 30310
imp 30311 89
imp 16715 30312
imp 315 30313
all 30314
= 113 30304
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
imp 30315 30320
imp 30321 89
imp 30322 89
imp 30308 30323
imp 30324 89
spec 30301 29600 3680
= 302 168
imp 30327 89
all 30328
imp 30329 89
spec 322 1 3680
spec 321 6 30331
mp 315 30332 3680
spec 306 5 3680
mp 30330 30333 30334
mp 30308 3680 30335
imp 30172 89
= 70 112
imp 30338 89
all 30339
imp 30340 89
= 70 148
imp 30342 89
all 30343
imp 30344 89
imp 30341 30345
spec 335 1 3680
spec 334 5 30347
spec 30346 168 30348
imp 434 487
imp 315 30350
spec 30351 1 3680
mp 315 30352 3680
spec 337 17 27769
spec 209 168 25479
mp 16715 30355 3680
mp 30337 30356 3680
mp 373 30354 30357
mp 350 30353 30358
mp 354 30349 30359
mp 30312 3680 30360
intro 30361
= 64 30304
spec 30310 5 3680
= 4807 12480
subst 4200 1 168 3680 4778
= 374 8596
spec 66 168 3680
spec 30367 5 30368
subst 30365 168 1 30366 30369
mp 30363 30364 30370
intro 30371
mp 30312 3680 30372
intro 30373
mp 30337 30362 30374
intro 30375
dne 30376
intro 30377
intro 30378
gen 30379
mp 30315 3680 30380
= 8 30304
imp 30382 89
all 30383
imp 30384 89
spec 23957 1 23958
spec 25624 29600 30386
mp 121 30387 3680
spec 345 1 3680
spec 344 6 30389
mp 30330 30390 30334
mp 30385 30388 30391
mp 30319 30381 30392
intro 30393
mp 30322 30336 30394
intro 30395
mp 30325 30326 30396
intro 30397
intro 30398
mp 121 3680 3680
intro 30400
intro 30401
mp 359 3680 30402
intro 30403
dne 30404
mp 121 30399 30405
intro 30406
mp 357 3680 3680
intro 30408
intro 30409
mp 359 3680 30410
intro 30411
dne 30412
mp 357 30407 30413
intro 30414
mp 360 3680 3680
intro 30416
intro 30417
mp 362 3680 30418
intro 30419
dne 30420
mp 360 30415 30421
intro 30422
mp 362 3680 24125
intro 30424
dne 30425
mp 315 30423 30426
intro 30427
mp 363 30428 3680
mp 30303 3680 30429
intro 30430
gen 30431
mp 365 3680 30432
intro 30433
dne 30434
intro 30435
gen 30436
mp 30234 30287 30437
gen 30438
mp 368 30221 30439
intro 30440
+ 7335 1
= 30442 69
imp 30443 89
all 30444
imp 30445 89
= 25 7335
imp 30447 89
all 30448
imp 30449 89
= 113 12547
imp 30451 89
all 30452
imp 30453 89
+ 12547 1
= 30455 5
imp 30456 89
all 30457
imp 30458 89
imp 30459 121
imp 30454 30460
spec 25625 7333 25626
spec 30461 59 30462
= 5 7333
spec 25482 7333 25483
= 1 7335
refl 7333
law 30467
subst 30466 7333 5 7339 30468
mp 30464 30465 30469
mp 30450 30463 30470
= 30455 148
imp 30472 89
all 30473
imp 30474 89
imp 315 30475
imp 16944 30476
= 147 7294
imp 30478 89
all 30479
imp 30480 89
imp 108 30481
imp 17000 30482
all 30483
+ 7924 1
= 30485 148
imp 30486 89
all 30487
imp 30488 89
imp 108 30489
imp 2832 30490
all 30491
all 30492
spec 157 5 3680
spec 30493 5 30494
spec 30484 51 30495
spec 30477 1 30496
mp 17294 30497 24154
mp 315 30498 3680
mp 30446 30471 30499
intro 30500
gen 30501
gen 30502
mp 346 30441 30503
intro 30504
+ 3136 1
= 30506 4808
imp 30507 89
all 30508
imp 30509 89
= 18715 18
imp 30511 89
all 30512
imp 30513 89
imp 30514 10839
all 30515
spec 166 5 3680
spec 30516 1 30517
spec 164 51 30518
= 169 4808
imp 30520 89
all 30521
imp 30522 89
= 30506 168
imp 30524 89
all 30525
imp 30526 89
= 3033 369
imp 30528 89
all 30529
imp 30530 89
= 3033 5
imp 30532 89
all 30533
imp 30534 89
imp 21674 30535
imp 30531 30536
= 8817 17
imp 30538 89
all 30539
imp 30540 89
imp 108 8821
imp 30541 30542
all 30543
spec 125 4808 3680
spec 30544 6 30545
spec 30537 4803 30546
= 4808 6
imp 28464 30535
spec 110 4808 3680
spec 30549 6 30550
subst 30172 6 4821 28475 30174
subst 28464 4821 6 30552 28462
mp 30548 30551 30553
mp 30527 30547 30554
= 7 4808
imp 30556 89
all 30557
imp 30558 89
= 736 168
imp 30560 89
all 30561
imp 30562 89
imp 186 21674
imp 30563 30564
spec 21679 193 21680
spec 30565 4803 30566
mp 173 30567 3680
= 193 4803
imp 4856 186
spec 110 193 3680
spec 30570 4803 30571
mp 30569 30572 5260
mp 30559 30568 30573
mp 30523 30555 30574
mp 30510 30519 30575
intro 30576
gen 30577
gen 30578
mp 339 30505 30579
intro 30580
= 7318 419
imp 30582 89
all 30583
imp 30584 89
* 112 64
= 30586 69
spec 30583 64 3680
= 11474 1
* 324 5
= 11490 4807
refl 30590
law 30592
subst 30591 324 17 3680 30593
= 1 11490
spec 19598 1 19599
spec 7297 5 30596
subst 30595 30590 30586 30597 30593
subst 30589 30590 69 30594 30598
mp 30587 30588 30599
intro 30600
mp 30585 3680 30601
intro 30602
gen 30603
mp 327 3680 30604
intro 30605
dne 30606
intro 30607
gen 30608
gen 30609
gen 30610
mp 336 30581 30611
intro 30612
+ 28034 1
= 30614 69
imp 30615 89
all 30616
imp 30617 89
= 302 28034
imp 30619 89
all 30620
imp 30621 89
= 30614 5
imp 30623 89
all 30624
imp 30625 89
imp 30626 315
imp 30622 30627
spec 30268 28034 30269
spec 30628 59 30629
= 51 28034
= 51 1
imp 30632 315
spec 110 51 3680
spec 30633 28034 30634
= 1 28034
refl 28034
law 30637
subst 30636 28034 51 28049 30638
mp 30631 30635 30639
mp 30622 30630 30640
= 30614 148
imp 30642 89
all 30643
imp 30644 89
imp 315 30645
imp 564 30646
= 25682 7294
imp 30648 89
all 30649
imp 30650 89
imp 108 30651
imp 430 30652
all 30653
spec 25697 5 25698
spec 30654 51 30655
spec 30647 1 30656
mp 311 30657 3680
mp 315 30658 3680
mp 30618 30641 30659
intro 30660
intro 30661
gen 30662
gen 30663
mp 323 30613 30664
intro 30665
imp 97 306
spec 175 0 3680
spec 30667 1 30668
mp 97 30669 16086
gen 30670
mp 307 30666 30671
intro 30672
= 51 240
imp 30674 89
all 30675
imp 30676 89
imp 30677 89
imp 238 30678
imp 30679 89
= 51 259
imp 30681 89
all 30682
imp 30683 89
imp 30684 89
imp 257 30685
imp 30686 89
= 51 278
imp 30688 89
all 30689
imp 30690 89
imp 30691 89
imp 276 30692
imp 30693 89
imp 30687 30694
imp 251 30695
all 30696
all 30697
imp 30680 89
imp 30698 30699
imp 30700 89
imp 30701 89
imp 30680 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
spec 299 51 3680
s 28034
= 232 30709
imp 30710 89
all 30711
imp 30712 89
* 1 30709
+ 30714 51
= 51 30715
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
imp 30713 30720
imp 30721 89
* 168 51
s 30723
= 7 30724
imp 30725 89
all 30726
imp 30727 89
* 1 30724
+ 30729 5
= 51 30730
imp 30731 89
all 30732
imp 30733 89
imp 30734 89
imp 30728 30735
imp 30736 89
* 270 51
s 30738
= 269 30739
imp 30740 89
all 30741
imp 30742 89
* 1 30739
+ 30744 267
= 51 30745
imp 30746 89
all 30747
imp 30748 89
imp 30749 89
imp 30743 30750
imp 30751 89
imp 30737 30752
imp 251 30753
all 30754
all 30755
imp 30722 89
imp 30756 30757
imp 30758 89
imp 30759 89
imp 30722 30760
imp 30761 89
spec 30705 51 3680
+ 231 0
= 30764 30709
spec 30711 0 3680
= 30764 1
+ 51 51
= 1 30709
= 30709 1
= 1 30768
= 30768 1
+ 51 0
s 30773
= 30774 193
refl 30774
law 30776
subst 30775 30773 51 17177 30777
addS 51 0
law 30779
subst 30772 30774 231 30778 30780
refl 30768
law 30782
subst 30771 30768 231 30781 30783
= 30709 193
refl 30709
law 30786
subst 30785 28034 51 28049 30787
subst 30770 231 30768 30784 30788
subst 30769 30709 30768 30789 30787
+ 30768 0
add0 30768
law 30792
= 30764 4859
refl 30764
law 30795
subst 30794 231 30768 30784 30796
subst 30767 30791 30768 30793 30797
subst 30767 30768 30709 30790 30798
mp 30765 30766 30799
intro 30800
mp 30713 3680 30801
* 0 30709
+ 30803 51
= 51 30804
spec 30717 0 3680
= 1 30804
= 30804 1
+ 0 51
spec 3 51 3680
= 30804 4803
= 30803 1
* 0 30768
spec 49 30768 3680
= 30803 48
refl 30803
law 30816
subst 30815 30709 30768 30789 30817
subst 30812 30813 0 30814 30818
refl 30804
law 30820
subst 30811 30803 0 30819 30821
subst 30808 30809 51 30810 30822
subst 30807 30804 51 30823 30821
mp 30805 30806 30824
intro 30825
mp 30719 30802 30826
intro 30827
mp 30722 3680 30828
mp 30756 3680 24203
mp 30722 30830 30828
intro 30831
mp 30759 30829 30832
intro 30833
mp 30762 30763 30834
intro 30835
mp 30707 30708 30836
intro 30837
mp 301 30673 30838
intro 30839
imp 117 89
= 221 220
* 112 193
= 220 30843
imp 30844 16755
imp 1780 30845
= 30843 221
imp 30847 10956
imp 10839 30848
all 30849
spec 226 5 3680
spec 30850 17 30851
spec 30846 1 30852
imp 30295 434
spec 206 17 3680
spec 30854 5 30855
mp 30841 30856 3680
mp 446 30853 30857
* 112 6
= 1 30859
refl 220
law 30861
subst 30860 220 221 3680 30862
mp 30842 30858 30863
subst 10404 5 17 30864 10464
mp 37 3680 30865
intro 30866
= 30843 220
imp 30868 16753
imp 132 30869
* 127 193
= 30871 221
= 127 5
imp 30872 30873
imp 9868 30874
all 30875
spec 226 17 3680
spec 30876 5 30877
spec 30870 1 30878
mp 117 30879 3680
mp 222 30880 3680
mp 37 3680 30881
intro 30882
mp 30841 30867 30883
intro 30884
dne 30885
intro 30886
gen 30887
gen 30888
gen 30889
mp 230 30840 30890
intro 30891
= 29600 0
= 127 128
= 1 4760
refl 4758
law 30896
subst 30895 4758 112 4764 30897
subst 30894 0 1 16122 30898
subst 17573 113 17 3680 30899
intro 30900
= 30169 0
= 19842 0
imp 30903 191
spec 218 64 3680
spec 30904 1 30905
+ 4830 5
= 30907 1
= 1 30304
mulS 1 5
law 30910
refl 29600
law 30912
subst 30909 29600 30169 30911 30913
subst 30908 29600 0 3680 30914
mp 30902 30906 30915
mp 191 30901 30916
intro 30917
+ 30859 29600
+ 30859 0
= 30919 30920
+ 1 30304
= 30922 4859
= 30304 0
imp 30923 30924
+ 1 12480
= 30926 13
= 12480 5
imp 30927 30928
all 30929
spec 46 29600 3680
spec 30930 0 30931
spec 30925 30859 30932
* 127 168
+ 30934 30304
= 30935 1
* 113 6
* 7910 168
= 30938 1
* 17 6
* 112 168
= 30941 1
+ 30934 0
= 1 30943
add0 30859
law 30945
refl 30920
law 30947
subst 30944 30920 30859 30946 30948
= 1 30934
refl 30859
law 30951
subst 30950 30859 30940 3680 30952
subst 30942 30859 30920 30949 30953
= 30938 2321
refl 30937
law 30956
subst 30955 113 17 3680 30957
subst 30939 30940 30920 30954 30958
+ 7826 112
+ 64 30960
+ 1 30961
= 1 30938
* 6197 4821
* 12579 6176
= 30965 1
+ 1 64
+ 30967 30960
+ 28691 1
+ 5 19842
= 30969 30970
spec 22 64 12654
spec 30971 30960 30972
* 1 4821
* 112 4821
+ 30974 30975
* 5 6176
* 127 6176
+ 30977 30978
= 30979 1
+ 30967 30975
+ 28691 30978
= 30982 30969
= 30978 1
+ 112 7826
spec 4751 7826 4752
+ 12547 148
* 127 51
+ 30988 146
= 30989 1
+ 112 148
+ 127 146
= 30992 128
refl 30991
law 30994
subst 30993 148 7826 8871 30995
= 30989 8875
spec 53 112 3680
refl 30987
law 30999
subst 30997 12547 112 30998 31000
subst 30990 30991 30985 30996 31001
* 127 302
+ 30988 7318
= 31003 31004
spec 28768 51 28769
spec 31005 5 31006
subst 30984 30987 30985 31002 31007
subst 30984 30985 30960 30986 31008
refl 30981
law 31010
subst 30983 30975 30960 31009 31011
+ 1 30978
= 30979 31013
= 30977 1
+ 52 64
+ 7333 4830
= 31017 4832
refl 31016
law 31019
subst 31018 52 1 7761 31020
spec 7767 5 7769
subst 31015 31016 30967 31021 31022
refl 30976
law 31024
subst 31014 30974 30967 31023 31025
subst 30980 30981 30968 31012 31026
spec 12613 4821 12615
subst 30966 30976 30968 31027 31028
subst 30966 30968 30962 30973 31029
* 6197 6
* 12579 168
= 31032 12611
refl 31031
law 31034
subst 31033 6 4821 28475 31035
subst 30955 113 6197 12678 30957
subst 30939 31031 30964 31036 31037
subst 30939 30964 30962 31030 31038
subst 30963 30937 30962 31039 30957
+ 30960 30967
+ 11454 127
+ 31042 28691
= 31043 1
+ 64 112
+ 1 31045
+ 7826 31046
+ 4830 127
+ 5 31048
+ 11454 31049
= 31050 1
+ 7826 31045
+ 1 31052
+ 11454 31048
+ 5 31054
= 31055 8
+ 11454 19842
+ 4830 13073
= 31057 31058
spec 28871 64 28872
spec 31059 112 31060
refl 31053
law 31062
subst 31056 31052 30961 31061 31063
spec 28871 1 28872
spec 27921 31045 31065
subst 31051 31053 30962 31064 31066
+ 112 30967
+ 7826 31068
+ 127 28691
+ 11454 31070
= 31071 13073
= 31070 1
+ 112 64
+ 1 31074
+ 127 4830
+ 5 31076
= 31077 8
spec 4751 64 4752
refl 31075
law 31080
subst 31078 31074 31045 31079 31081
spec 12590 64 26496
subst 31073 31075 31046 31082 31083
refl 31069
law 31085
subst 31072 31068 31046 31084 31086
+ 31042 1
+ 11454 128
= 31088 31089
+ 19111 5
+ 31091 1
= 31092 28867
all 31093
spec 23 7826 3680
spec 31094 112 31095
spec 31090 30967 31096
subst 31044 31069 31047 31087 31097
subst 31044 31047 30962 31067 31098
+ 30960 29600
+ 31042 30304
= 31101 31088
= 30304 1
= 30304 59
subst 31104 6 4821 28475 30913
subst 31103 30974 30967 31023 31105
refl 31100
law 31107
subst 31102 29600 30967 31106 31108
= 30935 30922
= 30934 1
= 30934 7318
subst 31112 6 4821 28475 30952
subst 31111 30975 30960 31009 31113
refl 30919
law 31115
subst 31110 30859 30960 31114 31116
subst 30936 31100 31041 31109 31117
subst 30936 31041 30962 31099 31118
subst 30936 30962 30937 31040 31119
subst 30936 30937 30920 30959 31120
mp 30921 30933 31121
mp 30893 30918 31122
mp 16753 3680 31123
intro 31124
gen 31125
mp 116 3680 31126
intro 31127
dne 31128
intro 31129
intro 31130
gen 31131
gen 31132
gen 31133
mp 227 30892 31134
intro 31135
+ 5 193
= 31137 0
= 193 0
imp 31138 31139
imp 217 31140
all 31141
= 4859 0
imp 31143 900
ind 217
mp 31144 31145 22472
= 9 0
nz 8
law 31148
s 18
= 31150 1
+ 17 6
= 1 31152
addS 5 1
law 31154
refl 31137
law 31156
subst 31153 31137 9 31155 31157
subst 31151 31137 0 3680 31158
mp 31147 31149 31159
intro 31160
dne 31161
intro 31162
intro 31163
gen 31164
mp 31142 31146 31165
gen 31166
mp 219 31136 31167
intro 31168
spec 23145 1 23146
mp 108 31170 3680
mp 187 31171 3680
mp 186 22478 31172
mp 204 31173 3680
mp 17289 22474 31174
intro 31175
dne 31176
intro 31177
intro 31178
gen 31179
gen 31180
mp 215 31169 31181
intro 31182
spec 1773 1 3680
= 16771 1
= 1 133
refl 135
law 31187
subst 31186 135 17 3680 31188
subst 13157 17 135 31189 13169
= 16771 128
+ 112 193
+ 127 6
= 1 31193
= 31193 1
+ 112 302
+ 127 4821
= 31197 1
+ 51 113
+ 51 7910
= 31200 302
refl 31199
law 31202
subst 31201 113 6197 12678 31203
spec 6186 1 6192
subst 31198 31199 12577 31204 31205
= 31193 128
refl 31192
law 31208
subst 31207 193 302 4875 31209
subst 31195 31196 12577 31206 31210
subst 31194 31192 12577 31211 31209
+ 4748 1
+ 5554 5
= 31214 1
spec 9831 1 9837
subst 31215 31199 12577 31204 31216
= 16771 13
refl 736
law 31219
subst 31218 369 4748 4772 31220
subst 31185 31213 12577 31217 31221
subst 31185 12577 31192 31212 31222
subst 31191 193 5 29155 31223
subst 31185 135 17 31190 31224
mp 1738 31184 31225
intro 31226
mp 1775 3680 31227
intro 31228
gen 31229
mp 196 16135 31230
intro 31231
dne 31232
mp 1741 3680 31233
intro 31234
= 112 113
= 1 4758
refl 6203
law 31238
subst 31237 6203 17 6207 31239
subst 31236 0 1 16122 31240
subst 4802 25 5 3680 31241
mp 37 3680 31242
intro 31243
dne 31244
mp 1741 3680 31245
intro 31246
mp 192 31235 31247
intro 31248
dne 31249
mp 1741 3680 31250
intro 31251
gen 31252
mp 107 3680 31253
intro 31254
dne 31255
intro 31256
intro 31257
gen 31258
gen 31259
mp 211 31183 31260
intro 31261
imp 1324 16659
all 31263
imp 206 31264
all 31265
imp 97 89
imp 31267 16056
all 31268
ind 206
mp 97 3680 16086
intro 31271
dne 31272
intro 31273
gen 31274
mp 31269 31270 31275
spec 175 1 3680
spec 174 17 31277
spec 30854 1 3680
= 633 6
imp 31280 89
all 31281
imp 31282 89
imp 706 31283
spec 175 17 3680
spec 31284 1 31285
mp 121 31286 3680
subst 16761 193 5 29155 31287
mp 1741 3680 31288
intro 31289
mp 358 31279 31290
mp 350 31278 31291
subst 30291 193 5 29155 31292
mp 15944 3680 31293
intro 31294
gen 31295
mp 196 16135 31296
intro 31297
dne 31298
mp 16659 3680 31299
intro 31300
spec 97 6 3680
subst 16715 0 1 16122 31302
mp 16659 3680 31303
intro 31304
mp 192 31301 31305
intro 31306
dne 31307
intro 31308
gen 31309
intro 31310
gen 31311
mp 31266 31276 31312
mp 207 31262 31313
intro 31314
imp 31139 89
= 6 193
imp 31317 89
all 31318
imp 31319 89
imp 31316 31320
imp 198 31321
all 31322
imp 900 89
= 0 193
imp 31325 89
all 31326
imp 31327 89
imp 31324 31328
ind 198
mp 900 3680 16089
intro 31331
dne 31332
intro 31333
mp 31329 31330 31334
= 193 193
spec 31318 1 3680
refl 193
law 31338
mp 31336 31337 31339
intro 31340
intro 31341
intro 31342
gen 31343
mp 31323 31335 31344
mp 199 31315 31345
intro 31346
spec 110 1 3680
spec 109 5 31348
subst 10404 5 1 3680 10464
mp 4200 31349 31350
mp 204 22479 31351
mp 17289 22474 31352
intro 31353
intro 31354
gen 31355
gen 31356
mp 190 31347 31357
intro 31358
nz 1
law 31360
= 31137 4861
+ 1 6
= 31363 4859
= 6 0
imp 31364 31365
+ 1 168
= 31367 13
= 168 5
imp 31368 31369
all 31370
spec 46 193 3680
spec 31371 0 31372
spec 31366 5 31373
= 31152 1
= 1 6203
refl 4861
law 31377
subst 31376 4861 5 17529 31378
subst 28446 5 4861 31379 3680
+ 17 4821
= 31381 1
+ 17 302
= 31383 28455
spec 26338 51 26339
spec 31384 1 31385
subst 31382 9833 28443 28453 31386
= 31152 25
subst 31388 193 302 4875 31157
subst 31375 12641 28443 31387 31389
subst 31375 28443 7 28480 31390
subst 31375 7 4861 31380 31391
mp 31362 31374 31392
mp 31139 31361 31393
mp 89 3680 31394
intro 31395
gen 31396
mp 179 3680 31397
intro 31398
dne 31399
intro 31400
gen 31401
mp 182 31359 31402
intro 31403
spec 30561 1 3680
+ 369 5
= 31406 193
subst 10963 25 5 3680 10971
subst 10404 5 25 31408 10464
= 31406 1
+ 51 42
s 25
s 135
= 1 31413
= 31413 1
+ 42 51
+ 5 112
+ 31417 51
= 31418 1
+ 1 6176
spec 12642 17 12644
+ 1 3136
+ 5 3027
= 31423 8
refl 31422
law 31425
subst 31424 3136 6176 6200 31426
+ 31417 1
= 31428 26336
spec 22 17 12654
spec 31429 51 31430
subst 31419 31422 31420 31427 31431
subst 31419 31420 31411 31421 31432
s 42
= 1 31418
+ 42 0
s 31436
+ 31417 0
s 31438
= 31439 193
add0 42
law 31441
refl 31437
law 31443
subst 31440 31436 42 31442 31444
addS 42 0
law 31446
subst 31419 31437 31434 31445 31447
refl 31416
law 31449
subst 31435 31416 31434 31448 31450
= 31413 193
spec 6198 1 6199
refl 31412
law 31454
subst 31452 25 42 31453 31455
subst 31415 31434 31416 31451 31456
subst 31415 31416 31411 31433 31457
subst 31414 31412 31411 31458 31455
+ 4748 5
= 31460 1
+ 51 135
= 31462 302
refl 28455
law 31464
subst 31463 25 42 31453 31465
= 31213 31199
spec 9835 17 9836
spec 31467 1 31468
subst 31461 28455 31411 31466 31469
= 31406 13
refl 169
law 31472
subst 31471 168 6176 6217 31473
subst 31410 28454 31411 31470 31474
subst 31410 31411 31412 31459 31475
subst 31407 25 5 31409 31476
mp 170 31405 31477
intro 31478
mp 30563 3680 31479
intro 31480
gen 31481
mp 107 3680 31482
intro 31483
dne 31484
intro 31485
gen 31486
gen 31487
mp 176 31404 31488
intro 31489
spec 130 1 3680
+ 113 5
= 31492 18
= 18715 113
= 7910 112
imp 31494 31495
= 23678 8
= 15714 5
imp 31497 31498
all 31499
spec 40 113 3680
spec 31500 17 31501
spec 31496 5 31502
+ 7910 17
= 31504 1
+ 1 31417
+ 133 5
= 1 31507
= 31507 1
+ 17 127
+ 31510 5
= 31511 1
+ 5 6197
spec 32 112 26354
+ 17 7910
= 31515 25
refl 26336
law 31517
subst 31516 113 6197 12678 31518
+ 31510 1
+ 17 128
= 31520 31521
spec 13078 112 13079
spec 31522 1 31523
subst 31512 26336 31513 31519 31524
subst 31512 31513 31506 31514 31525
= 31507 13
spec 4751 5 4752
refl 159
law 31529
subst 31527 135 31417 31528 31530
subst 31509 31428 31506 31526 31531
subst 31508 159 31506 31532 31530
+ 6197 5
+ 12579 17
= 31535 1
+ 1 135
+ 5 133
= 31538 8
refl 31537
law 31540
subst 31539 135 31417 31528 31541
spec 12653 5 12655
subst 31536 31537 31506 31542 31543
= 31504 42
refl 31492
law 31546
subst 31545 113 6197 12678 31547
subst 31505 31534 31506 31544 31548
subst 31505 31506 159 31533 31549
subst 31505 159 18 3680 31550
mp 31493 31503 31551
mp 114 31491 31552
intro 31553
mp 132 3680 31554
intro 31555
gen 31556
mp 162 3680 31557
intro 31558
dne 31559
intro 31560
gen 31561
gen 31562
gen 31563
mp 167 31490 31564
intro 31565
+ 3685 1
= 31567 146
imp 31568 89
all 31569
imp 31570 89
+ 19603 1
= 31572 3685
imp 31573 89
all 31574
imp 31575 89
+ 7826 7318
+ 3685 31577
= 31578 146
spec 31574 31577 3680
+ 11454 64
+ 19603 31581
= 31582 7283
= 1 6130
refl 546
law 31585
subst 31584 546 127 3680 31586
subst 12508 127 546 31587 12530
* 6130 5
+ 11454 31589
+ 19603 31590
* 6130 1
= 31591 31592
subst 12509 113 17 3680 12527
subst 13157 17 113 31594 13169
= 31591 1
+ 7826 19111
+ 7752 31597
+ 64 31598
* 546 113
* 6130 7910
= 1 31601
= 31601 1
+ 5 435
* 31604 6197
+ 17 583
* 31606 12579
= 31607 1
+ 64 7826
+ 7752 19111
+ 31609 31610
+ 4830 11454
+ 7250 19127
+ 31612 31613
= 31614 1
+ 7826 31610
+ 64 31616
+ 11454 31613
+ 4830 31618
= 31619 19842
+ 11454 26010
+ 7250 13073
= 31621 31622
spec 28871 7752 28872
spec 31623 19111 31624
refl 31617
law 31626
subst 31620 31616 31598 31625 31627
+ 31612 1
= 31629 31058
spec 20693 7826 20694
spec 31630 31610 31631
subst 31615 31617 31599 31628 31632
* 5 6197
* 435 6197
+ 31634 31635
* 17 12579
* 583 12579
+ 31637 31638
= 31639 1
+ 31609 31635
+ 31612 31638
= 31642 31629
= 31638 1
+ 4471 3685
+ 7399 19603
= 31646 1
+ 7752 3685
+ 7250 19603
= 31649 26010
refl 31648
law 31651
subst 31650 3685 19111 19606 31652
+ 1 19603
= 31646 31654
refl 31645
law 31656
subst 31655 4471 7752 7887 31657
subst 31647 31648 31610 31653 31658
* 583 8
+ 7399 4634
= 31660 31661
spec 13562 1 13563
spec 31662 112 31663
subst 31644 31645 31610 31659 31664
refl 31641
law 31666
subst 31643 31635 31610 31665 31667
+ 1 31638
= 31639 31669
= 31637 1
+ 59 7826
+ 69 11454
= 31673 13096
refl 31672
law 31675
subst 31674 59 64 19852 31676
spec 72 112 20226
subst 31671 31672 31609 31677 31678
refl 31636
law 31680
subst 31670 31634 31609 31679 31681
subst 31640 31641 31611 31668 31682
* 31606 1
+ 70 4634
= 31684 31685
spec 13113 435 13114
spec 31686 6197 31687
subst 31608 31636 31611 31683 31688
subst 31608 31611 31599 31633 31689
* 31604 113
* 31606 7910
= 31692 31684
refl 31691
law 31694
subst 31693 113 6197 12678 31695
* 1 7910
= 31601 31697
spec 7774 5 7775
refl 31600
law 31700
subst 31698 546 31604 31699 31701
subst 31603 31691 31605 31696 31702
subst 31603 31605 31599 31690 31703
subst 31602 31600 31599 31704 31701
+ 7752 7826
+ 64 31706
+ 19111 31707
+ 7250 11454
+ 4830 31709
+ 19127 31710
= 31711 1
+ 19111 31706
+ 64 31713
+ 19127 31709
+ 4830 31715
= 31716 19842
= 31715 1
+ 19111 7826
+ 7752 31719
+ 19127 11454
+ 7250 31721
= 31722 26010
+ 19127 1
+ 1 19127
= 31724 31725
spec 15 19111 3680
spec 31726 7826 31727
refl 31720
law 31729
subst 31723 31719 31597 31728 31730
+ 19127 26010
+ 7250 31724
= 31732 31733
+ 13346 8
+ 13346 1
+ 5 31736
= 31735 31737
all 31738
spec 34 19111 3680
spec 31739 7752 31740
spec 31734 7826 31741
subst 31718 31720 31598 31731 31742
refl 31714
law 31744
subst 31717 31713 31598 31743 31745
+ 19127 19842
+ 4830 31724
= 31747 31748
spec 31739 64 31740
spec 31749 31706 31750
subst 31712 31714 31599 31746 31751
* 546 1
+ 7826 31753
+ 19111 31754
+ 19127 31590
= 31756 31724
= 31590 1
+ 64 7752
+ 7826 31759
+ 4830 7250
+ 11454 31761
= 31762 1
+ 7826 7752
+ 64 31764
+ 11454 7250
+ 4830 31766
= 31767 19842
spec 28713 7752 28714
refl 31765
law 31770
subst 31768 31764 31706 31769 31771
spec 31059 7752 31060
subst 31763 31765 31707 31772 31773
= 31590 13073
= 31589 1
* 31604 1
* 31606 5
= 31778 1
+ 59 4471
+ 69 7399
= 31781 1
+ 64 4471
+ 4830 7399
= 31784 19842
refl 31783
law 31786
subst 31785 4471 7752 7887 31787
= 31781 20240
refl 31780
law 31790
subst 31789 59 64 19852 31791
subst 31782 31783 31759 31788 31792
spec 31686 1 31687
subst 31779 31780 31759 31793 31794
= 31589 64
refl 31753
law 31797
subst 31796 546 31604 31699 31798
subst 31776 31777 31759 31795 31799
refl 31754
law 31801
subst 31775 31753 31759 31800 31802
subst 31758 31760 31707 31774 31803
refl 31755
law 31805
subst 31757 31754 31707 31804 31806
+ 1 31590
= 31591 31808
+ 3685 31754
refl 31810
law 31811
subst 31809 3685 19111 19606 31812
subst 31596 31755 31708 31807 31813
subst 31596 31708 31599 31752 31814
subst 31596 31599 31600 31705 31815
subst 31593 113 17 31595 31816
subst 31583 546 127 31588 31817
mp 31579 31580 31818
intro 31819
mp 31576 3680 31820
intro 31821
gen 31822
mp 116 3680 31823
intro 31824
dne 31825
mp 31571 3680 31826
intro 31827
gen 31828
mp 131 3680 31829
intro 31830
dne 31831
intro 31832
intro 31833
gen 31834
gen 31835
gen 31836
gen 31837
mp 158 31566 31838
intro 31839
+ 1043 1
= 31841 133
imp 31842 89
all 31843
imp 31844 89
+ 11524 1
= 31846 1043
imp 31847 89
all 31848
imp 31849 89
+ 1043 8
= 31851 133
spec 31848 8 3680
+ 11524 18
= 31854 6197
+ 6130 1
= 31854 31856
= 31854 1
+ 112 435
+ 5 31859
+ 1 31860
+ 546 113
+ 6130 7910
= 1 31863
= 31863 1
+ 31604 6197
+ 31606 12579
= 31867 1
+ 1 31859
+ 5 31869
spec 32 31859 26354
+ 435 6197
+ 5 31872
+ 583 12579
+ 17 31874
= 31875 25
= 31874 1
+ 1 1043
+ 5 11524
= 31879 8
spec 7774 112 7775
refl 31878
law 31882
subst 31880 1043 31859 31881 31883
spec 18441 1 18442
spec 5570 112 31885
subst 31877 31878 31869 31884 31886
refl 31873
law 31888
subst 31876 31872 31869 31887 31889
+ 31606 1
+ 17 1114
= 31891 31892
spec 13078 435 13079
spec 31893 6197 31894
subst 31868 31873 31870 31890 31895
subst 31868 31870 31861 31871 31896
+ 31604 113
+ 31606 7910
= 31899 31891
refl 31898
law 31901
subst 31900 113 6197 12678 31902
+ 1 7910
= 31863 31904
refl 31862
law 31906
subst 31905 546 31604 31699 31907
subst 31865 31898 31866 31903 31908
subst 31865 31866 31861 31897 31909
subst 31864 31862 31861 31910 31907
+ 31859 13
+ 127 583
+ 31913 13066
= 31914 1
+ 1 31604
+ 112 31916
+ 5 31606
+ 127 31918
= 31919 1
+ 112 31604
+ 1 31921
+ 127 31606
+ 5 31923
= 31924 8
+ 127 25
= 31926 31521
spec 6190 5 6191
spec 31927 435 31928
refl 31922
law 31930
subst 31925 31921 31860 31929 31931
spec 12590 31604 26496
subst 31920 31922 31861 31932 31933
+ 435 13
+ 112 31935
+ 583 13066
+ 127 31937
= 31938 128
= 31937 1
+ 1 546
+ 5 6130
= 31942 8
refl 31941
law 31944
subst 31943 546 31604 31699 31945
spec 5570 5 31885
subst 31940 31941 31916 31946 31947
refl 31936
law 31949
subst 31939 31935 31916 31948 31950
+ 31913 1
+ 127 1114
= 31952 31953
+ 546 1
= 31955 6187
all 31956
spec 23 112 3680
spec 31957 435 31958
spec 31954 13 31959
subst 31915 31936 31917 31951 31960
subst 31915 31917 31861 31934 31961
+ 31859 8
+ 31913 18
= 31964 31952
refl 31963
law 31966
subst 31965 8 13 26296 31967
+ 1 18
= 31854 31969
refl 31851
law 31971
subst 31970 1043 31859 31881 31972
subst 31858 31963 31912 31968 31973
subst 31858 31912 31861 31962 31974
subst 31858 31861 31862 31911 31975
subst 31857 113 17 31595 31976
subst 31855 546 127 31588 31977
mp 31852 31853 31978
intro 31979
mp 31850 3680 31980
intro 31981
gen 31982
mp 116 3680 31983
intro 31984
dne 31985
mp 31845 3680 31986
intro 31987
gen 31988
mp 131 3680 31989
intro 31990
dne 31991
intro 31992
intro 31993
gen 31994
gen 31995
gen 31996
gen 31997
mp 145 31840 31998
intro 31999
= 12588 17
spec 2830 8 3680
+ 435 18
= 32003 1
= 32003 13
= 1 15714
subst 32006 7910 112 3680 23797
subst 6781 112 7910 32007 7241
+ 1 12579
+ 15714 5
= 1 32010
= 32010 1
+ 23961 5
= 32013 1
+ 5 4750
spec 32 127 26354
+ 17 546
= 32017 25
spec 5559 1 5560
refl 12589
law 32020
subst 32018 128 4750 32019 32021
+ 23961 1
+ 17 2148
= 32023 32024
spec 13078 127 13079
spec 32025 1 32026
subst 32014 12589 32015 32022 32027
subst 32014 32015 32009 32016 32028
= 32010 13
spec 5559 5 5560
refl 18715
law 32032
subst 32030 7910 12579 32031 32033
subst 32012 12652 32009 32029 32034
subst 32011 18715 32009 32035 32033
+ 127 13
+ 435 13066
= 32038 1
+ 5 15714
= 32040 8
refl 31904
law 32042
subst 32041 7910 12579 32031 32043
spec 5571 1 5572
spec 6189 5 32045
subst 32039 31904 32009 32044 32046
= 32003 2148
refl 12588
law 32049
subst 32048 8 13 26296 32050
subst 32004 32037 32009 32047 32051
subst 32004 32009 18715 32036 32052
subst 32005 7910 112 32008 32053
subst 32004 113 17 31595 32054
mp 32001 32002 32055
intro 32056
mp 2832 3680 32057
intro 32058
gen 32059
mp 116 3680 32060
intro 32061
dne 32062
mp 10839 3680 32063
intro 32064
gen 32065
mp 116 3680 32066
intro 32067
dne 32068
intro 32069
intro 32070
gen 32071
gen 32072
gen 32073
mp 126 32000 32074
intro 32075
spec 106 0 3680
= 6203 1
subst 32078 5 1 3680 17529
mp 22523 32077 32079
intro 32080
intro 32081
gen 32082
gen 32083
mp 111 32076 32084
intro 32085
= 4803 193
spec 100 51 3680
= 1 6
subst 32089 193 302 4875 31339
subst 4858 302 193 32090 4849
mp 32087 32088 32091
intro 32092
gen 32093
mp 103 32086 32094
intro 32095
spec 95 1 3680
spec 3 1 3680
mp 3 32097 32098
intro 32099
gen 32100
mp 98 32096 32101
intro 32102
= 4859 1
spec 90 0 3680
mp 32104 32105 4865
intro 32106
gen 32107
mp 93 32103 32108
intro 32109
* 69 193
* 17 221
= 32111 32112
imp 84 32113
all 32114
* 5 6244
= 1010 32116
ind 84
* 69 0
= 32119 1
* 5 0
* 17 0
= 32122 70
= 1 32121
refl 6244
law 32125
subst 32124 6244 0 6246 32126
refl 32121
law 32128
subst 32123 0 6244 32127 32129
= 1 32122
mul0 5
law 32132
subst 32131 32121 0 32133 32129
subst 13274 32121 32116 32130 32134
mul0 59
law 32136
subst 32120 0 32116 32135 32137
mp 32117 32118 32138
* 419 6
= 32140 1
+ 82 69
* 419 5
+ 32143 419
= 32144 1
+ 83 69
+ 29078 419
= 32147 1
+ 59 5
* 17 32149
+ 69 17
* 112 32151
= 32152 324
= 1 30940
mulS 5 1
law 32155
refl 221
law 32157
subst 32154 221 32149 32156 32158
refl 32150
law 32160
subst 32153 32149 221 32159 32161
= 1 32152
+ 69 1
* 112 32164
+ 29078 324
= 32165 32166
spec 7321 59 7322
spec 32167 5 32168
subst 32163 32150 32146 32169 32161
subst 32148 32150 32112 32162 32170
= 32144 28257
refl 32142
law 32173
subst 32172 82 83 3680 32174
subst 32145 32146 32112 32171 32175
mulS 69 1
law 32177
subst 32141 32142 32112 32176 32178
intro 32179
gen 32180
mp 32115 32139 32181
gen 32182
gen 32183
mp 87 32110 32184
intro 32185
* 2057 5
= 32187 1
* 1 18
* 5 2057
= 32190 1
+ 4807 64
+ 7826 4830
= 32193 1
+ 70 64
+ 148 4830
= 32196 12486
spec 66 1 3680
spec 65 5 32198
refl 32195
law 32200
subst 32197 64 59 32199 32201
= 32193 4832
spec 65 17 32198
refl 32192
law 32205
subst 32203 4807 70 32204 32206
subst 32194 32195 77 32202 32207
* 5 113
+ 7826 59
= 32209 32210
spec 73 17 7768
spec 32211 5 32212
subst 32191 32192 77 32208 32213
* 1 2057
= 3496 32215
spec 66 18 3680
spec 32216 1 32217
subst 32188 32189 77 32214 32218
gen 32219
gen 32220
gen 32221
mp 81 32186 32222
intro 32223
* 17 31137
+ 69 220
= 32225 32226
imp 72 32227
all 32228
* 5 4859
+ 59 32121
= 32230 32231
ind 72
* 17 4861
= 32234 1
= 69 1
+ 59 0
+ 69 0
= 32238 32164
refl 32237
law 32240
subst 32239 0 32121 32134 32241
= 1 32238
add0 59
law 32244
subst 32243 32237 59 32245 32241
subst 32236 32237 32231 32242 32246
= 32234 70
refl 32230
law 32249
subst 32248 4859 1 4865 32250
subst 32235 59 32231 32247 32251
mp 32232 32233 32252
* 112 31152
= 32254 1
* 17 9
* 112 31150
= 32257 1
+ 68 17
* 112 18
+ 32260 112
= 32261 1
+ 71 17
+ 419 148
+ 32264 112
= 32265 1
+ 70 17
+ 69 32267
+ 148 112
+ 419 32269
+ 419 1
= 32270 32271
mulS 17 1
law 32273
subst 30860 220 32267 32274 30862
refl 32268
law 32276
subst 32272 32267 220 32275 32277
+ 32264 1
+ 419 12486
= 32279 32280
+ 10402 5
+ 32282 1
+ 10402 8
= 32283 32284
all 32285
spec 23 69 3680
spec 32286 70 32287
spec 32281 17 32288
subst 32266 32268 32226 32278 32289
= 32261 6197
refl 32259
law 32292
subst 32291 68 71 3680 32293
subst 32262 32263 32226 32290 32294
mulS 17 8
law 32296
subst 32258 32259 32226 32295 32297
= 32254 324
refl 32225
law 32300
subst 32299 31137 9 31155 32301
subst 32255 32256 32226 32298 32302
intro 32303
gen 32304
mp 32229 32253 32305
gen 32306
gen 32307
mp 75 32224 32308
intro 32309
= 221 4876
imp 65 32311
all 32312
= 6244 48
ind 65
= 32121 1
subst 32316 0 48 13200 6246
mp 32314 32315 32317
= 30940 1
= 32151 1
= 1 4815
spec 62 1 3680
spec 61 5 32322
subst 32321 4876 4817 32323 4878
= 32151 42
refl 32149
law 32326
subst 32325 59 64 3680 32327
subst 32320 4817 4876 32324 32328
subst 32319 32149 4876 32329 32156
intro 32330
gen 32331
mp 32313 32318 32332
gen 32333
mp 67 32310 32334
intro 32335
* 6 193
+ 221 193
= 32337 32338
imp 61 32339
all 32340
+ 6244 0
= 30058 32342
ind 61
= 30062 1
+ 32121 0
= 1 32346
add0 6244
law 32348
refl 32342
law 32350
subst 32347 32342 6244 32349 32351
subst 13274 6244 32342 32352 32127
subst 32345 0 32342 32353 30066
mp 32343 32344 32354
* 168 6
= 32356 1
+ 267 168
= 32358 1
+ 60 6
+ 69 5
+ 32361 168
= 32362 1
+ 60 5
s 32364
+ 32361 17
s 32366
= 32367 1
+ 32149 1
s 32369
+ 32151 5
s 32371
= 32372 1
+ 32149 193
+ 32151 6
= 32375 31363
refl 32374
law 32377
subst 32376 32149 221 32159 32378
= 1 32375
addS 32149 1
law 32381
subst 32380 32374 32370 32382 32378
subst 32373 32374 32338 32379 32383
= 32367 193
+ 32361 1
+ 32164 5
= 32386 32387
+ 516 1
+ 32271 5
= 32389 32390
all 32391
spec 29 59 3680
spec 32392 1 32393
spec 32388 5 32394
refl 32365
law 32396
subst 32385 32364 32369 32395 32397
subst 32368 32370 32338 32384 32398
addS 60 5
law 32400
subst 32363 32365 32338 32399 32401
= 32358 31367
subst 32403 58 60 3680 30179
subst 32359 32360 32338 32402 32404
mulS 6 1
law 32406
subst 32357 30177 32338 32405 32407
intro 32408
gen 32409
mp 32341 32355 32410
gen 32411
mp 63 32336 32412
intro 32413
* 51 193
= 32415 193
imp 56 32416
all 32417
* 51 0
= 32419 0
ind 56
mul0 51
law 32422
mp 32420 32421 32423
* 51 6
= 32425 1
+ 55 51
+ 233 51
= 32428 1
+ 55 0
s 32430
+ 233 0
s 32432
= 32433 1
s 55
= 234 193
refl 32435
law 32437
subst 32436 55 1 3680 32438
= 32433 193
add0 55
law 32441
refl 32431
law 32443
subst 32440 32430 55 32442 32444
subst 32434 32435 193 32439 32445
addS 55 0
law 32447
subst 32429 32431 193 32446 32448
mulS 51 1
law 32450
subst 32426 32427 193 32449 32451
intro 32452
gen 32453
mp 32418 32424 32454
mp 57 32414 32455
intro 32456
= 7333 1
+ 6244 1
+ 32121 5
= 32460 1
= 32460 13
refl 32459
law 32463
subst 32462 6244 0 6246 32464
subst 32461 2 1 32098 32465
mulS 1 0
law 32467
subst 32458 32459 1 32466 32468
gen 32469
mp 54 32457 32470
intro 32471
* 0 193
= 32473 0
imp 49 32474
all 32475
* 0 0
= 32477 0
ind 49
mul0 0
law 32480
mp 32478 32479 32481
* 0 6
= 32483 1
+ 48 0
+ 13171 0
= 32486 1
add0 48
law 32488
subst 32487 48 0 3680 32489
mulS 0 1
law 32491
subst 32484 32485 0 32490 32492
intro 32493
gen 32494
mp 32476 32482 32495
mp 50 32472 32496
intro 32497
= 113 25
imp 32499 16753
= 128 8
imp 32501 30873
all 32502
spec 40 17 3680
spec 32503 5 32504
spec 32500 1 32505
= 31417 1
spec 14 5 4848
subst 32507 13 8 32508 3680
subst 9885 42 8 32509 31453
mp 36 32506 32510
intro 32511
gen 32512
gen 32513
gen 32514
mp 47 32498 32515
intro 32516
+ 17 193
= 32518 31137
imp 32519 37
imp 38 32520
all 32521
= 4861 4859
imp 32523 104
ind 38
subst 32078 4859 1 4865 3680
subst 5738 4861 1 32526 31379
intro 32527
mp 32524 32525 32528
= 31412 9
inj 25 8
law 32531
+ 112 6
= 32533 1
subst 32534 31137 9 31155 3680
= 1 32533
addS 17 1
law 32537
refl 32518
law 32539
subst 32536 32518 31412 32538 32540
subst 31415 32518 9 32535 32541
mp 32530 32532 32542
mp 36 3680 32543
intro 32544
intro 32545
gen 32546
mp 32522 32529 32547
gen 32548
gen 32549
mp 41 32517 32550
intro 32551
+ 112 18
= 32553 1
+ 2057 5
= 32555 1
+ 13066 1
+ 6172 1
= 32558 26742
spec 13078 17 13079
spec 32559 1 32560
= 32555 13
refl 19
law 32563
subst 32562 18 13066 13126 32564
subst 32556 32557 31 32561 32565
= 1 32555
= 15840 26741
spec 18717 5 18718
spec 32568 1 32569
subst 32567 19 20 32570 32564
subst 32554 19 31 32566 32571
gen 32572
gen 32573
gen 32574
mp 35 32552 32575
intro 32576
+ 17 13
+ 135 17
= 1 32579
spec 18717 1 18718
spec 13077 5 32581
refl 26
law 32583
subst 32580 26 32578 32582 32584
= 32553 113
refl 20
law 32587
subst 32586 8 13 26296 32588
subst 32554 32578 26 32585 32589
subst 32556 20 26 32590 32570
gen 32591
gen 32592
gen 32593
mp 30 32577 32594
intro 32595
+ 18 193
+ 17 31137
= 32597 32598
imp 21 32599
all 32600
+ 8 0
+ 5 4859
= 32602 32603
ind 21
+ 18 0
= 32606 1
= 1 4861
refl 4859
law 32609
subst 32608 4859 1 4865 32610
subst 10954 1 4859 32611 17181
add0 8
law 32613
subst 32607 8 32603 32612 32614
mp 32604 32605 32615
+ 2057 6
= 32617 1
s 19
s 32555
= 32620 1
s 20
s 32553
= 32623 1
+ 17 9
+ 112 31150
= 32626 113
refl 32625
law 32628
subst 32627 9 31137 31158 32629
= 1 32626
addS 17 8
law 32632
subst 32631 32625 32622 32633 32629
subst 32624 32625 32598 32630 32634
= 32620 193
refl 32619
law 32637
subst 32636 19 20 3680 32638
subst 32621 32622 32598 32635 32639
addS 18 1
law 32641
subst 32618 32619 32598 32640 32642
intro 32643
gen 32644
mp 32601 32616 32645
gen 32646
gen 32647
mp 24 32596 32648
intro 32649
= 31137 28438
imp 14 32651
all 32652
= 4859 2
ind 14
= 1 22107
refl 2
law 32657
subst 32656 2 1 32098 32658
subst 22523 1 2 32659 4865
mp 32654 32655 32660
s 13
= 1 28441
spec 11 1 3680
spec 10 5 32664
subst 32663 28438 32662 32665 28486
= 31150 193
refl 9
law 32668
subst 32667 8 13 3680 32669
subst 31151 32662 28438 32666 32670
subst 31375 9 28438 32671 31155
intro 32672
gen 32673
mp 32653 32661 32674
gen 32675
mp 16 32650 32676
intro 32677
+ 6 193
s 31137
= 32679 32680
imp 10 32681
all 32682
+ 193 0
= 32684 4860
ind 10
+ 6 0
= 32687 1
subst 31317 1 4859 32611 31339
add0 193
law 32690
subst 32688 193 4860 32689 32691
mp 32685 32686 32692
+ 168 6
= 32694 1
s 7
s 28444
= 32697 1
s 9
s 31150
= 32700 193
refl 32699
law 32702
subst 32701 9 31137 31158 32703
= 32697 193
refl 32696
law 32706
subst 32705 7 9 3680 32707
subst 32698 32699 32680 32704 32708
addS 6 1
law 32710
subst 32695 32696 32680 32709 32711
intro 32712
gen 32713
mp 32683 32693 32714
gen 32715
mp 12 32678 32716
intro 32717
+ 0 193
= 32719 193
imp 3 32720
all 32721
+ 0 0
= 32723 0
ind 3
mp 32724 32725 17242
+ 0 6
= 32727 1
s 2
s 22107
= 32730 193
refl 32729
law 32732
subst 32731 2 1 3680 32733
addS 0 1
law 32735
subst 32728 32729 193 32734 32736
intro 32737
gen 32738
mp 32722 32726 32739
mp 4 32718 32740"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 3 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((Nat.succ n0) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((Nat.succ n0) + n1))) → ((((∀ n7 : Nat, (((((Nat.succ n0) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 * n2) = ((n0 + n1) * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((Nat.succ n0) + n1))) → (((Nat.succ 0) + n6) = ((Nat.succ n0) + n1))) ∧ ((∃ n7 : Nat, ((((Nat.succ n0) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → ((n0 * n2) = ((n0 + n1) * n3)))))))) :=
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
