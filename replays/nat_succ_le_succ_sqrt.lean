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
* 0 0
v n0
+ 1 2
v n3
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
v n1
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
z
s 37
+ 4 38
+ 39 2
+ 0 38
+ 21 38
* 41 42
= 40 43
imp 44 6
all 45
imp 46 6
imp 36 47
imp 20 48
all 49
all 50
all 51"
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
s 17
+ 130 1
= 131 6
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 7 5
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 1 0
imp 145 83
s 1
= 5 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 8 17
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 5
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 7 17
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
* 17 17
+ 186 1
= 187 96
imp 188 83
all 189
imp 190 83
* 5 5
+ 192 1
= 193 96
imp 194 83
all 195
imp 196 83
s 96
+ 198 1
* 6 6
= 199 200
imp 201 83
all 202
imp 203 83
imp 204 83
imp 197 205
imp 206 83
imp 207 92
imp 191 208
all 209
all 210
all 211
* 130 130
= 199 213
imp 214 83
all 215
imp 216 83
imp 217 83
imp 191 218
imp 219 83
imp 207 88
imp 220 221
all 222
all 223
all 224
+ 111 51
+ 226 1
+ 96 51
+ 5 51
* 228 229
= 227 230
imp 231 83
all 232
imp 233 83
* 96 96
+ 235 1
= 236 111
imp 237 83
all 238
imp 239 83
s 111
+ 241 1
* 198 198
= 242 243
imp 244 83
all 245
imp 246 83
imp 247 83
imp 240 248
imp 249 83
= 193 111
imp 251 83
all 252
imp 253 83
= 242 200
imp 255 83
all 256
imp 257 83
imp 258 83
imp 254 259
imp 260 83
= 17 1
imp 261 262
imp 250 263
v n5
= 187 265
imp 266 83
all 267
imp 268 83
s 265
+ 270 1
= 271 213
imp 272 83
all 273
imp 274 83
imp 275 83
imp 269 276
imp 277 83
= 193 265
imp 279 83
all 280
imp 281 83
= 271 200
imp 283 83
all 284
imp 285 83
imp 286 83
imp 282 287
imp 288 83
imp 289 88
imp 278 290
all 291
hyp
spec 224 17 293
spec 292 5 294
spec 264 1 295
mp 220 296 293
mp 207 297 293
+ 17 51
* 299 299
= 199 300
imp 301 83
all 302
imp 303 83
+ 228 1
= 305 198
imp 306 83
all 307
imp 308 83
= 227 241
imp 310 83
all 311
imp 312 83
= 242 5
imp 314 83
all 315
imp 316 83
= 227 5
imp 318 83
all 319
imp 320 83
imp 317 321
imp 313 322
* 229 229
+ 265 51
+ 325 1
= 326 17
imp 327 83
all 328
imp 329 83
= 326 5
imp 331 83
all 332
imp 333 83
imp 92 334
imp 330 335
all 336
spec 109 299 293
spec 337 130 338
spec 323 324 339
= 299 130
= 228 1
imp 342 321
spec 94 299 293
spec 343 130 344
+ 51 17
= 1 198
= 198 1
+ 1 96
= 97 349
spec 15 17 293
spec 350 51 351
= 1 228
+ 17 0
s 354
+ 96 0
s 356
= 357 147
add0 17
law 359
refl 355
law 361
subst 358 354 17 360 362
addS 17 0
law 364
subst 342 355 130 363 365
refl 299
law 367
subst 353 299 130 366 368
subst 348 299 346 352 369
refl 130
law 371
subst 347 130 346 370 372
subst 342 346 130 373 352
mp 341 345 374
mp 309 340 375
+ 213 1
= 377 300
imp 378 83
all 379
imp 380 83
+ 243 1
= 382 5
imp 383 83
all 384
imp 385 83
imp 386 317
imp 247 387
= 271 17
imp 389 83
all 390
imp 391 83
= 271 5
imp 393 83
all 394
imp 395 83
imp 92 396
imp 392 397
all 398
spec 109 130 293
spec 399 200 400
spec 388 324 401
mp 217 293 293
intro 403
intro 404
mp 219 293 405
intro 406
dne 407
mp 217 402 408
= 200 324
= 213 1
imp 411 386
spec 94 200 293
spec 412 324 413
+ 5 192
+ 5 415
+ 51 416
= 1 300
= 300 1
+ 51 5
* 420 420
* 346 346
= 422 1
+ 420 415
+ 346 1
+ 51 25
= 425 426
+ 420 1
+ 51 8
= 428 429
all 430
spec 23 51 293
spec 431 5 432
spec 427 415 433
* 51 420
* 5 420
+ 435 436
* 51 346
* 17 346
+ 438 439
= 440 1
+ 420 436
+ 346 439
= 443 425
= 439 1
* 5 51
+ 446 192
* 17 51
+ 448 186
+ 1 186
= 449 450
spec 53 5 293
refl 447
law 453
subst 451 446 5 452 454
+ 51 1
* 17 456
+ 448 70
= 457 458
* 96 8
* 96 1
+ 119 461
= 460 462
all 463
spec 74 5 293
spec 464 51 465
spec 459 5 466
subst 445 447 415 455 467
refl 442
law 469
subst 444 436 415 468 470
+ 1 439
= 440 472
= 438 1
* 51 51
* 51 5
+ 475 476
* 51 17
+ 475 478
= 479 1
+ 51 476
+ 51 478
= 482 456
spec 56 5 293
refl 481
law 485
subst 483 476 5 484 486
+ 1 478
= 479 488
spec 56 51 293
refl 477
law 491
subst 489 475 51 490 492
subst 480 481 420 487 493
* 51 456
+ 475 55
= 495 496
* 51 8
+ 476 55
= 498 499
all 500
spec 74 51 293
spec 501 51 502
spec 497 5 503
subst 474 477 420 494 504
refl 437
law 506
subst 473 435 420 505 507
subst 441 442 424 471 508
* 346 1
+ 55 70
= 510 511
* 420 1
+ 55 59
= 513 514
all 515
spec 80 51 293
spec 516 5 517
spec 512 420 518
subst 423 437 424 509 519
subst 423 424 417 434 520
* 420 229
* 346 299
= 523 510
= 25 42
spec 15 5 293
spec 525 51 526
refl 522
law 528
subst 524 229 420 527 529
* 1 299
= 300 531
refl 324
law 533
subst 532 229 420 527 534
subst 419 522 421 530 535
subst 419 421 417 521 536
subst 418 324 417 537 534
* 420 6
* 346 130
= 540 510
= 130 1
= 1 299
= 299 1
+ 5 0
s 545
= 355 147
add0 5
law 548
refl 546
law 550
subst 547 545 5 549 551
addS 5 0
law 553
subst 544 546 6 552 554
refl 229
law 556
subst 543 229 6 555 557
subst 542 229 420 527 558
refl 539
law 560
subst 541 6 420 559 561
* 1 130
= 213 563
refl 200
law 565
subst 564 6 420 559 566
subst 411 539 421 562 567
subst 411 421 417 521 568
subst 411 417 324 538 569
mp 410 414 570
mp 381 409 571
mp 304 376 572
subst 234 5 1 298 573
intro 574
intro 575
gen 576
gen 577
gen 578
intro 579
= 8 96
imp 581 83
all 582
imp 583 83
imp 584 262
imp 105 585
spec 173 5 293
spec 586 1 587
imp 261 105
imp 240 589
imp 289 92
imp 269 591
all 592
spec 211 17 293
spec 593 5 594
spec 590 1 595
mp 191 293 293
intro 597
intro 598
mp 219 293 599
intro 600
dne 601
mp 191 596 602
mp 207 603 293
mp 92 588 604
= 187 111
imp 606 83
all 607
imp 608 83
imp 261 92
imp 609 610
spec 593 1 594
spec 611 5 612
mp 197 293 293
intro 614
intro 615
mp 206 293 616
intro 617
dne 618
mp 197 613 619
mp 220 620 293
mp 158 605 621
intro 622
intro 623
gen 624
gen 625
gen 626
mp 225 580 627
intro 628
imp 178 83
spec 184 1 293
spec 183 5 631
= 199 96
imp 633 83
all 634
imp 635 83
spec 143 17 293
+ 200 1
= 638 96
imp 639 83
all 640
imp 641 83
= 242 213
imp 643 83
all 644
imp 645 83
= 377 5
imp 647 83
all 648
imp 649 83
imp 650 317
imp 646 651
* 147 147
spec 399 653 400
spec 652 17 654
mp 204 293 293
intro 656
intro 657
mp 206 293 658
intro 659
dne 660
mp 204 655 661
= 638 186
imp 663 83
all 664
imp 665 83
= 377 235
imp 667 83
all 668
imp 669 83
= 236 5
imp 671 83
all 672
imp 673 83
imp 674 650
imp 670 675
= 382 17
imp 677 83
all 678
imp 679 83
imp 92 386
imp 680 681
all 682
spec 109 653 293
spec 683 192 684
spec 676 17 685
= 131 96
imp 687 83
all 688
imp 689 83
= 377 119
imp 691 83
all 692
imp 693 83
imp 166 694
imp 690 695
= 199 111
imp 697 83
all 698
imp 699 83
* 198 17
+ 701 1
* 111 5
= 702 703
imp 704 83
all 705
imp 706 83
imp 92 707
imp 700 708
all 709
= 242 96
imp 711 83
all 712
imp 713 83
* 241 17
+ 715 1
= 716 119
imp 717 83
all 718
imp 719 83
imp 92 720
imp 714 721
all 722
all 723
spec 128 147 293
spec 724 5 725
spec 710 147 726
spec 696 5 727
mp 178 728 293
mp 178 729 293
mp 666 686 730
mp 191 731 293
mp 642 662 732
mp 636 637 733
intro 734
mp 630 632 735
intro 736
intro 737
gen 738
gen 739
gen 740
mp 212 629 741
intro 742
imp 158 83
spec 180 1 293
spec 179 5 745
mp 744 746 293
mp 166 293 747
intro 748
dne 749
intro 750
gen 751
gen 752
mp 185 743 753
intro 754
= 1 5
imp 756 83
spec 169 1 293
spec 168 5 758
imp 105 83
imp 760 584
spec 160 5 293
spec 761 1 762
mp 154 763 293
mp 158 759 764
imp 262 105
spec 94 5 293
spec 766 1 767
refl 1
law 769
subst 756 1 5 293 770
mp 88 768 771
mp 92 293 772
intro 773
mp 757 765 774
intro 775
gen 776
gen 777
mp 181 755 778
intro 779
= 131 17
imp 781 83
all 782
imp 783 83
spec 143 5 293
= 199 17
imp 786 83
all 787
imp 788 83
= 199 5
imp 790 83
all 791
imp 792 83
imp 92 793
imp 789 794
= 242 17
imp 796 83
all 797
imp 798 83
imp 92 317
imp 799 800
all 801
spec 109 6 293
spec 802 1 803
spec 795 5 804
imp 262 83
imp 806 793
imp 105 807
spec 169 5 293
spec 808 1 809
mp 92 810 293
mp 162 811 293
mp 166 805 812
mp 158 813 293
mp 784 785 814
intro 815
dne 816
intro 817
intro 818
gen 819
gen 820
mp 174 780 821
intro 822
spec 152 1 293
mp 146 824 293
spec 712 1 293
+ 241 5
= 827 1
+ 96 5
= 1 96
+ 111 17
= 1 831
refl 829
law 833
subst 832 829 17 293 834
refl 17
law 836
subst 830 17 829 835 837
= 827 112
= 1 17
refl 5
law 841
subst 840 5 147 293 842
+ 51 349
+ 96 147
+ 111 6
= 1 846
= 846 1
+ 96 456
+ 111 420
= 850 1
+ 51 97
+ 111 5
+ 51 853
= 854 456
+ 1 111
= 112 856
spec 15 96 293
spec 857 1 858
refl 852
law 860
subst 855 97 349 859 861
+ 111 456
+ 51 112
= 863 864
+ 265 8
+ 265 1
+ 5 867
= 866 868
all 869
spec 34 96 293
spec 870 51 871
spec 865 1 872
subst 851 852 844 862 873
= 846 112
= 6 1
+ 1 51
spec 15 1 293
spec 14 51 878
= 1 229
= 229 1
+ 1 0
s 882
= 546 147
add0 1
law 885
refl 883
law 887
subst 884 882 1 886 888
addS 1 0
law 890
subst 881 883 147 889 891
refl 877
law 893
subst 880 877 147 892 894
subst 876 877 456 879 895
refl 845
law 897
subst 875 147 456 896 898
subst 848 849 844 874 899
subst 847 845 844 900 898
+ 51 96
+ 902 1
+ 51 111
+ 904 5
= 905 1
+ 904 1
= 907 864
spec 431 96 432
spec 908 1 909
subst 906 852 844 862 910
= 827 13
= 241 1
spec 857 51 858
= 1 226
= 226 1
+ 111 0
s 917
= 918 147
add0 96
law 920
refl 357
law 922
subst 919 356 96 921 923
addS 96 0
law 925
subst 916 357 198 924 926
refl 228
law 928
subst 915 228 198 927 929
subst 913 228 902 914 930
refl 199
law 932
subst 912 198 902 931 933
subst 828 903 844 911 934
subst 828 844 845 901 935
subst 839 147 5 843 936
subst 828 829 17 838 937
mp 786 826 938
intro 939
mp 714 293 940
intro 941
gen 942
mp 150 825 943
intro 944
dne 945
mp 789 293 946
intro 947
= 96 1
= 96 97
subst 756 1 0 293 770
= 1 356
refl 354
law 953
subst 952 354 17 360 954
subst 950 0 1 951 955
subst 949 25 5 293 956
mp 37 293 957
intro 958
dne 959
mp 789 293 960
intro 961
mp 146 948 962
intro 963
dne 964
mp 789 293 965
intro 966
gen 967
mp 91 293 968
intro 969
dne 970
intro 971
intro 972
gen 973
gen 974
mp 170 823 975
intro 976
= 8 130
imp 978 83
all 979
imp 980 83
imp 182 981
all 982
imp 160 983
all 984
imp 86 83
= 8 0
imp 987 83
all 988
imp 989 83
imp 986 990
all 991
ind 160
spec 86 1 293
mp 86 293 994
intro 995
dne 996
intro 997
gen 998
mp 992 993 999
= 25 198
imp 1001 83
all 1002
imp 1003 83
= 8 241
imp 1005 83
all 1006
imp 1007 83
spec 137 1 293
spec 136 17 1009
= 112 5
imp 1011 83
all 1012
imp 1013 83
imp 1014 83
= 8 111
imp 1016 83
all 1017
imp 1018 83
imp 1015 1019
spec 1020 1 293
= 242 6
imp 1022 83
all 1023
imp 1024 83
imp 1014 1025
spec 137 17 293
spec 1026 1 1027
mp 105 1028 293
subst 317 147 5 843 1029
mp 789 293 1030
intro 1031
mp 760 1021 1032
mp 584 1010 1033
subst 1008 147 5 843 1034
mp 1004 293 1035
intro 1036
gen 1037
mp 150 825 1038
intro 1039
dne 1040
mp 981 293 1041
intro 1042
= 8 198
imp 1044 83
all 1045
imp 1046 83
spec 86 6 293
subst 1047 0 1 951 1048
mp 981 293 1049
intro 1050
mp 146 1043 1051
intro 1052
dne 1053
intro 1054
gen 1055
intro 1056
gen 1057
mp 985 1000 1058
mp 161 977 1059
intro 1060
= 147 0
imp 1062 83
= 6 147
imp 1064 83
all 1065
imp 1066 83
imp 1063 1067
imp 152 1068
all 1069
= 0 0
imp 1071 83
= 0 147
imp 1073 83
all 1074
imp 1075 83
imp 1072 1076
ind 152
refl 0
law 1079
mp 1071 293 1080
intro 1081
dne 1082
intro 1083
mp 1077 1078 1084
= 147 147
spec 1065 1 293
refl 147
law 1088
mp 1086 1087 1089
intro 1090
intro 1091
intro 1092
gen 1093
mp 1070 1085 1094
mp 153 1061 1095
intro 1096
nz 1
law 1098
+ 5 147
= 1100 545
+ 1 6
= 1102 882
= 6 0
imp 1103 1104
+ 1 130
= 1106 13
= 130 5
imp 1107 1108
all 1109
spec 46 147 293
spec 1110 0 1111
spec 1105 5 1112
+ 17 6
= 1114 1
+ 130 5
= 1116 1
= 1 354
refl 545
law 1119
subst 1118 545 5 549 1120
subst 1117 5 545 1121 293
+ 51 13
= 1 1116
+ 346 5
= 1125 1
+ 51 18
= 1127 456
spec 525 1 526
refl 429
law 1130
subst 1128 8 13 1129 1131
spec 427 1 433
subst 1126 429 1123 1132 1133
= 1116 13
refl 7
law 1136
subst 1135 6 420 559 1137
subst 1117 428 1123 1134 1138
subst 1124 7 1123 1139 1137
+ 5 456
+ 17 420
= 1142 1
+ 17 456
= 1144 426
+ 96 8
+ 5 97
= 1146 1147
all 1148
spec 34 5 293
spec 1149 51 1150
spec 1145 1 1151
subst 1143 429 1123 1132 1152
= 1114 25
refl 1100
law 1155
subst 1154 147 456 896 1156
subst 1115 1141 1123 1153 1157
subst 1115 1123 7 1140 1158
subst 1115 7 545 1122 1159
mp 1101 1113 1160
mp 1062 1099 1161
mp 83 293 1162
intro 1163
gen 1164
mp 141 293 1165
intro 1166
dne 1167
intro 1168
gen 1169
mp 144 1097 1170
intro 1171
= 199 130
imp 1173 83
all 1174
imp 1175 83
spec 1174 1 293
+ 198 5
= 1178 147
= 1 829
refl 25
law 1181
subst 1180 25 5 293 1182
subst 840 5 25 1183 842
= 1178 1
+ 51 42
s 25
s 829
= 1 1188
= 1188 1
+ 42 51
+ 5 96
+ 1192 51
= 1193 1
+ 1 346
= 1141 429
spec 34 1 293
spec 33 51 1197
spec 1196 17 1198
+ 1 299
+ 5 228
= 1201 8
refl 1200
law 1203
subst 1202 299 346 352 1204
+ 1192 1
= 1206 1147
spec 23 1 293
spec 22 17 1208
spec 1207 51 1209
subst 1194 1200 1195 1205 1210
subst 1194 1195 1186 1199 1211
s 42
= 1 1193
+ 42 0
s 1215
+ 1192 0
s 1217
= 1218 147
add0 42
law 1220
refl 1216
law 1222
subst 1219 1215 42 1221 1223
addS 42 0
law 1225
subst 1194 1216 1213 1224 1226
refl 1191
law 1228
subst 1214 1191 1213 1227 1229
= 1188 147
spec 350 1 351
refl 1187
law 1233
subst 1231 25 42 1232 1234
subst 1190 1213 1191 1230 1235
subst 1190 1191 1186 1212 1236
subst 1189 1187 1186 1237 1234
+ 902 5
= 1239 1
+ 51 829
= 1241 456
refl 426
law 1243
subst 1242 25 42 1232 1244
= 903 852
spec 431 17 432
spec 1246 1 1247
subst 1240 426 1186 1245 1248
= 1178 13
refl 131
law 1251
subst 1250 130 346 370 1252
subst 1185 425 1186 1249 1253
subst 1185 1186 1187 1238 1254
subst 1179 25 5 1184 1255
mp 132 1177 1256
intro 1257
mp 1176 293 1258
intro 1259
gen 1260
mp 91 293 1261
intro 1262
dne 1263
intro 1264
gen 1265
gen 1266
mp 138 1172 1267
intro 1268
* 265 96
+ 1270 1
= 1271 117
imp 1272 83
all 1273
imp 1274 83
v n6
* 1276 111
+ 1277 1
= 1278 1270
imp 1279 83
all 1280
imp 1281 83
* 5 96
* 111 1
+ 1283 1284
+ 1270 1285
= 1286 117
spec 1280 1285 293
* 17 111
+ 1289 64
+ 1277 1290
* 1 96
= 1291 1292
+ 265 5
= 1 265
+ 1276 17
= 1 1296
refl 1294
law 1298
subst 1297 1294 111 293 1299
refl 111
law 1301
subst 1295 111 1294 1300 1302
* 1296 5
+ 1289 1304
+ 1277 1305
* 1296 1
= 1306 1307
= 1 853
refl 97
law 1310
subst 1309 97 17 293 1311
subst 830 17 97 1312 837
= 1306 1
* 1 265
* 96 265
+ 1283 1316
+ 1315 1317
+ 64 1318
* 1294 97
* 1296 853
= 1 1321
= 1321 1
+ 5 265
* 1324 349
+ 17 1276
+ 5 111
* 1326 1327
= 1328 1
+ 64 1283
+ 1315 1316
+ 1330 1331
* 5 17
+ 1333 1289
* 5 1276
* 111 1276
+ 1335 1336
+ 1334 1337
= 1338 1
+ 1283 1331
+ 64 1340
+ 1289 1337
+ 1333 1342
+ 1333 1
= 1343 1344
+ 1335 1
+ 1289 1346
+ 1289 1
+ 1335 1348
= 1347 1349
+ 1316 8
+ 1316 1
+ 5 1352
= 1351 1353
all 1354
spec 34 1283 293
spec 1355 1315 1356
spec 1350 1316 1357
refl 1341
law 1359
subst 1345 1340 1318 1358 1360
+ 1334 1
+ 1333 1348
= 1362 1363
* 17 96
+ 1365 5
+ 1366 1
+ 1365 8
= 1367 1368
all 1369
spec 23 64 293
spec 1370 1283 1371
spec 1364 1331 1372
subst 1339 1341 1319 1361 1373
* 5 349
* 265 349
+ 1375 1376
* 17 1327
* 1276 1327
+ 1378 1379
= 1380 1
+ 1330 1376
+ 1334 1379
= 1383 1362
= 1379 1
* 265 1
+ 1386 1270
* 1276 5
+ 1388 1277
= 1389 1
+ 1315 1270
+ 1335 1277
= 1392 1346
* 1276 1
* 1 1276
= 1394 1395
spec 66 265 293
spec 1396 96 1397
refl 1391
law 1399
subst 1393 1270 1316 1398 1400
+ 1 1277
= 1389 1402
spec 1396 1 1397
refl 1387
law 1405
subst 1403 1386 1315 1404 1406
subst 1390 1391 1331 1401 1407
* 1276 8
+ 1388 1394
= 1409 1410
v n7
* 1412 8
* 1412 5
* 1412 1
+ 1414 1415
= 1413 1416
all 1417
spec 74 265 293
spec 1418 1 1419
spec 1411 96 1420
subst 1385 1387 1331 1408 1421
refl 1382
law 1423
subst 1384 1376 1331 1422 1424
+ 1 1379
= 1380 1426
= 1378 1
+ 59 1283
+ 69 1289
+ 1 1289
= 1430 1431
* 1 17
= 70 1433
spec 66 5 293
spec 1434 1 1435
refl 1429
law 1437
subst 1432 59 64 1436 1438
spec 464 1 465
spec 72 96 1440
subst 1428 1429 1330 1439 1441
refl 1377
law 1443
subst 1427 1375 1330 1442 1444
subst 1381 1382 1332 1425 1445
* 1326 1
+ 70 1394
= 1447 1448
* 829 1
+ 461 59
= 1450 1451
all 1452
spec 80 5 293
spec 1453 265 1454
spec 1449 349 1455
subst 1329 1377 1332 1446 1456
subst 1329 1332 1319 1374 1457
* 1324 97
* 1326 853
= 1460 1447
refl 1459
law 1462
subst 1461 97 349 859 1463
* 1 853
= 1321 1465
+ 1276 1
+ 1 1276
= 1467 1468
spec 15 265 293
spec 1469 5 1470
refl 1320
law 1472
subst 1466 1294 1324 1471 1473
subst 1323 1459 1325 1464 1474
subst 1323 1325 1319 1458 1475
subst 1322 1320 1319 1476 1473
+ 1315 1283
+ 64 1478
+ 1316 1479
+ 1335 1289
+ 1333 1481
+ 1336 1482
= 1483 1
+ 1316 1478
+ 64 1485
+ 1336 1481
+ 1333 1487
= 1488 1344
= 1487 1
+ 1316 1283
+ 1315 1491
+ 1336 1289
+ 1335 1493
= 1494 1346
+ 1336 1
+ 1 1336
= 1496 1497
spec 15 1316 293
spec 1498 1283 1499
refl 1492
law 1501
subst 1495 1491 1317 1500 1502
+ 1336 1346
+ 1335 1496
= 1504 1505
* 265 1412
+ 1507 8
+ 1507 1
+ 5 1509
= 1508 1510
all 1511
spec 34 1316 293
spec 1512 1315 1513
spec 1506 1283 1514
subst 1490 1492 1318 1503 1515
refl 1486
law 1517
subst 1489 1485 1318 1516 1518
+ 1336 1344
+ 1333 1496
= 1520 1521
spec 1512 64 1513
spec 1522 1478 1523
subst 1484 1486 1319 1519 1524
* 1294 1
+ 1283 1526
+ 1316 1527
+ 1336 1305
= 1529 1496
= 1305 1
+ 64 1315
+ 1283 1532
+ 1333 1335
+ 1289 1534
= 1535 1
+ 1283 1315
+ 64 1537
+ 1289 1335
+ 1333 1539
= 1540 1344
= 1348 1431
spec 15 1283 293
spec 1542 1315 1543
refl 1538
law 1545
subst 1541 1537 1478 1544 1546
+ 1289 1344
= 1548 1363
spec 1355 64 1356
spec 1549 1315 1550
subst 1536 1538 1479 1547 1551
= 1305 1348
= 1304 1
* 1324 1
* 1326 5
= 1556 1
+ 59 1386
+ 69 1388
= 1559 1
+ 64 1386
+ 1333 1388
= 1562 1344
refl 1561
law 1564
subst 1563 1386 1315 1404 1565
+ 1 1388
= 1559 1567
refl 1558
law 1569
subst 1568 59 64 1436 1570
subst 1560 1561 1532 1566 1571
spec 1449 1 1455
subst 1557 1558 1532 1572 1573
= 1304 64
refl 1526
law 1576
subst 1575 1294 1324 1471 1577
subst 1554 1555 1532 1574 1578
refl 1527
law 1580
subst 1553 1526 1532 1579 1581
subst 1531 1533 1479 1552 1582
refl 1528
law 1584
subst 1530 1527 1479 1583 1585
+ 1 1305
= 1306 1587
+ 1270 1527
refl 1589
law 1590
subst 1588 1270 1316 1398 1591
subst 1314 1528 1480 1586 1592
subst 1314 1480 1319 1525 1593
subst 1314 1319 1320 1477 1594
subst 1308 97 17 1313 1595
subst 1293 1294 111 1303 1596
mp 1287 1288 1597
intro 1598
mp 1282 293 1599
intro 1600
gen 1601
mp 100 293 1602
intro 1603
dne 1604
mp 1275 293 1605
intro 1606
gen 1607
mp 115 293 1608
intro 1609
dne 1610
intro 1611
intro 1612
gen 1613
gen 1614
gen 1615
gen 1616
mp 129 1269 1617
intro 1618
= 112 17
imp 1620 83
all 1621
imp 1622 83
= 867 96
imp 1624 83
all 1625
imp 1626 83
+ 111 8
= 1628 17
spec 1625 8 293
+ 265 18
= 1631 1
= 1631 13
= 1 111
+ 265 17
= 1 1635
refl 853
law 1637
subst 1636 853 96 293 1638
refl 96
law 1640
subst 1634 96 853 1639 1641
+ 1 1327
+ 853 1
+ 1635 5
= 1 1645
= 1645 1
+ 1327 1
+ 17 265
+ 1649 5
= 1650 1
+ 5 856
spec 1149 1 1150
spec 32 111 1653
+ 5 112
+ 17 1294
= 1656 25
+ 1 265
= 867 1658
spec 15 111 293
spec 1659 1 1660
refl 1655
law 1662
subst 1657 112 856 1661 1663
+ 1649 1
+ 17 867
= 1665 1666
+ 829 1
= 1668 1146
all 1669
spec 23 5 293
spec 1670 111 1671
spec 1667 1 1672
subst 1651 1655 1652 1664 1673
subst 1651 1652 1643 1654 1674
= 1645 13
spec 1659 5 1660
refl 1644
law 1678
subst 1676 853 1327 1677 1679
subst 1647 1648 1643 1675 1680
subst 1646 1644 1643 1681 1679
+ 111 13
+ 5 17
+ 265 1684
= 1685 1
+ 1 853
+ 5 1635
= 1688 8
refl 1687
law 1690
subst 1689 853 1327 1677 1691
+ 1276 8
+ 5 1467
= 1693 1694
all 1695
spec 34 111 293
spec 1696 1 1697
spec 869 5 1698
subst 1686 1687 1643 1692 1699
= 1631 867
refl 1628
law 1702
subst 1701 8 13 1129 1703
subst 1632 1683 1643 1700 1704
subst 1632 1643 1644 1682 1705
subst 1633 853 96 1642 1706
subst 1632 97 17 1313 1707
mp 1629 1630 1708
intro 1709
mp 1627 293 1710
intro 1711
gen 1712
mp 100 293 1713
intro 1714
dne 1715
mp 1623 293 1716
intro 1717
gen 1718
mp 100 293 1719
intro 1720
dne 1721
intro 1722
intro 1723
gen 1724
gen 1725
gen 1726
mp 110 1619 1727
intro 1728
= 545 1
spec 90 0 293
= 354 1
subst 1732 5 1 293 549
mp 1730 1731 1733
intro 1734
intro 1735
gen 1736
gen 1737
mp 95 1729 1738
intro 1739
spec 84 1 293
spec 3 1 293
mp 3 1741 1742
intro 1743
gen 1744
mp 87 1740 1745
intro 1746
+ 96 17
* 1748 5
= 1749 1
* 1 18
* 5 1748
= 1752 1
+ 1433 64
+ 1283 1333
= 1755 1
+ 70 64
+ 119 1333
+ 119 1
= 1758 1759
spec 66 1 293
spec 65 5 1761
refl 1757
law 1763
subst 1760 64 59 1762 1764
+ 1 1333
= 1755 1766
spec 65 17 1761
refl 1754
law 1769
subst 1767 1433 70 1768 1770
subst 1756 1757 77 1765 1771
* 5 97
+ 1283 59
= 1773 1774
spec 74 1 293
spec 73 17 1776
spec 1775 5 1777
subst 1753 1754 77 1772 1778
* 1748 1
* 1 1748
= 1780 1781
spec 66 18 293
spec 1782 1 1783
subst 1750 1751 77 1779 1784
gen 1785
gen 1786
gen 1787
mp 81 1747 1788
intro 1789
* 17 1100
* 17 147
+ 69 1792
= 1791 1793
imp 72 1794
all 1795
* 5 882
* 5 0
+ 59 1798
= 1797 1799
ind 72
* 17 545
= 1802 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1806 1807
* 17 0
= 1 1809
mul0 5
law 1811
refl 1798
law 1813
subst 1810 1798 0 1812 1814
refl 1805
law 1816
subst 1808 0 1798 1815 1817
= 1 1806
add0 59
law 1820
subst 1819 1805 59 1821 1817
subst 1804 1805 1799 1818 1822
= 1802 70
refl 1797
law 1825
subst 1824 882 1 886 1826
subst 1803 59 1799 1823 1827
mp 1800 1801 1828
* 96 1114
= 1830 1
* 17 9
s 18
* 96 1833
= 1834 1
+ 68 17
* 96 18
+ 1837 96
= 1838 1
+ 71 17
* 96 17
+ 1841 119
+ 1842 96
= 1843 1
+ 70 17
+ 69 1845
+ 119 96
+ 1841 1847
+ 1841 1
= 1848 1849
* 96 6
= 1 1851
mulS 17 1
law 1853
refl 1792
law 1855
subst 1852 1792 1845 1854 1856
refl 1846
law 1858
subst 1850 1845 1792 1857 1859
+ 1842 1
+ 1841 1759
= 1861 1862
* 111 96
+ 1864 5
+ 1865 1
+ 1864 8
= 1866 1867
all 1868
spec 23 69 293
spec 1869 70 1870
spec 1863 17 1871
subst 1844 1846 1793 1860 1872
= 1838 349
refl 1836
law 1875
subst 1874 68 71 293 1876
subst 1839 1840 1793 1873 1877
mulS 17 8
law 1879
subst 1835 1836 1793 1878 1880
= 1830 461
addS 5 1
law 1883
refl 1791
law 1885
subst 1882 1100 9 1884 1886
subst 1831 1832 1793 1881 1887
intro 1888
gen 1889
mp 1796 1829 1890
gen 1891
gen 1892
mp 75 1790 1893
intro 1894
* 5 147
* 147 5
= 1896 1897
imp 65 1898
all 1899
* 1 0
= 1901 48
ind 65
= 1798 1
* 0 5
= 1 1905
spec 49 1 293
refl 48
law 1908
subst 1906 48 0 1907 1909
mul0 1
law 1911
subst 1904 0 48 1910 1912
mp 1902 1903 1913
* 17 6
= 1915 1
+ 59 5
+ 69 17
= 1918 1
+ 64 5
* 6 17
= 1 1921
spec 62 1 293
spec 61 5 1923
refl 1897
law 1925
subst 1922 1897 1920 1924 1926
= 1918 42
refl 1917
law 1929
subst 1928 59 64 293 1930
subst 1919 1920 1897 1927 1931
mulS 5 1
law 1933
subst 1916 1917 1897 1932 1934
intro 1935
gen 1936
mp 1900 1914 1937
gen 1938
mp 67 1895 1939
intro 1940
* 6 147
+ 1896 147
= 1942 1943
imp 61 1944
all 1945
* 147 0
+ 1901 0
= 1947 1948
ind 61
* 6 0
= 1951 1
= 0 1
+ 1798 0
= 1 1954
add0 1901
law 1956
refl 1948
law 1958
subst 1955 1948 1901 1957 1959
= 1 1798
refl 1901
law 1962
subst 1961 1901 0 1912 1963
subst 1953 1901 1948 1960 1964
mul0 147
law 1966
subst 1952 0 1948 1965 1967
mp 1949 1950 1968
* 130 6
= 1970 1
+ 58 6
* 130 5
+ 1973 130
= 1974 1
+ 60 6
+ 69 5
+ 1977 130
= 1978 1
+ 60 5
s 1980
+ 1977 17
s 1982
= 1983 1
+ 1917 1
s 1985
+ 1918 5
s 1987
= 1988 1
+ 1917 147
+ 1918 6
= 1991 1102
= 1 1915
refl 1896
law 1994
subst 1993 1896 1917 1934 1995
refl 1990
law 1997
subst 1992 1917 1896 1996 1998
= 1 1991
addS 1917 1
law 2001
subst 2000 1990 1986 2002 1998
subst 1989 1990 1943 1999 2003
= 1983 147
+ 1977 1
+ 1807 5
= 2006 2007
+ 1841 5
+ 2009 1
+ 1849 5
= 2010 2011
all 2012
spec 29 59 293
spec 2013 1 2014
spec 2008 5 2015
refl 1981
law 2017
subst 2005 1980 1985 2016 2018
subst 1984 1986 1943 2004 2019
addS 60 5
law 2021
subst 1979 1981 1943 2020 2022
= 1974 1106
refl 1972
law 2025
subst 2024 58 60 293 2026
subst 1975 1976 1943 2023 2027
mulS 6 1
law 2029
subst 1971 1972 1943 2028 2030
intro 2031
gen 2032
mp 1946 1969 2033
gen 2034
mp 63 1941 2035
intro 2036
* 51 147
= 2038 147
imp 56 2039
all 2040
* 51 0
= 2042 0
ind 56
mul0 51
law 2045
mp 2043 2044 2046
* 51 6
= 2048 1
+ 55 51
+ 476 51
= 2051 1
+ 55 0
s 2053
+ 476 0
s 2055
= 2056 1
s 55
s 476
= 2059 147
refl 2058
law 2061
subst 2060 55 1 293 2062
= 2056 147
add0 55
law 2065
refl 2054
law 2067
subst 2064 2053 55 2066 2068
subst 2057 2058 147 2063 2069
addS 55 0
law 2071
subst 2052 2054 147 2070 2072
mulS 51 1
law 2074
subst 2049 2050 147 2073 2075
intro 2076
gen 2077
mp 2041 2047 2078
mp 57 2037 2079
intro 2080
= 446 1
+ 1901 1
+ 1798 5
= 2084 1
= 2084 13
refl 2083
law 2087
subst 2086 1901 0 1912 2088
subst 2085 2 1 1742 2089
mulS 1 0
law 2091
subst 2082 2083 1 2090 2092
gen 2093
mp 54 2081 2094
intro 2095
* 0 147
= 2097 0
imp 49 2098
all 2099
* 0 0
= 2101 0
ind 49
mul0 0
law 2104
mp 2102 2103 2105
* 0 6
= 2107 1
+ 48 0
+ 1905 0
= 2110 1
add0 48
law 2112
subst 2111 48 0 293 2113
mulS 0 1
law 2115
subst 2108 2109 0 2114 2116
intro 2117
gen 2118
mp 2100 2106 2119
mp 50 2096 2120
intro 2121
= 97 25
= 96 17
imp 2123 2124
= 112 8
= 111 5
imp 2126 2127
all 2128
spec 40 17 293
spec 2129 5 2130
spec 2125 1 2131
= 829 1
= 1192 1
spec 14 5 878
subst 2134 13 8 2135 293
subst 2133 42 8 2136 1232
mp 36 2132 2137
intro 2138
gen 2139
gen 2140
gen 2141
mp 47 2122 2142
intro 2143
+ 17 147
= 2145 1100
imp 2146 37
imp 38 2147
all 2148
= 545 882
imp 2150 88
ind 38
subst 1732 882 1 886 293
subst 262 545 1 2153 1121
intro 2154
mp 2151 2152 2155
= 1187 9
inj 25 8
law 2158
+ 96 6
= 2160 1
subst 2161 1100 9 1884 293
= 1 2160
addS 17 1
law 2164
refl 2145
law 2166
subst 2163 2145 1187 2165 2167
subst 1190 2145 9 2162 2168
mp 2157 2159 2169
mp 36 293 2170
intro 2171
intro 2172
gen 2173
mp 2149 2156 2174
gen 2175
gen 2176
mp 41 2144 2177
intro 2178
+ 96 18
= 2180 1
+ 1748 5
= 2182 1
+ 1684 1
+ 17 96
+ 2185 1
+ 17 97
= 2186 2187
spec 1670 17 1671
spec 2188 1 2189
= 2182 13
spec 350 5 351
refl 19
law 2193
subst 2191 18 1684 2192 2194
subst 2183 2184 31 2190 2195
= 1 2182
+ 1748 1
+ 96 25
= 2198 2199
= 1644 1628
all 2201
spec 23 17 293
spec 2202 5 2203
spec 2200 1 2204
subst 2197 19 20 2205 2194
subst 2181 19 31 2196 2206
gen 2207
gen 2208
gen 2209
mp 35 2179 2210
intro 2211
+ 17 13
+ 829 17
= 1 2214
spec 2202 1 2203
spec 1669 5 2216
refl 26
law 2218
subst 2215 26 2213 2217 2219
= 2180 97
refl 20
law 2222
subst 2221 8 13 1129 2223
subst 2181 2213 26 2220 2224
subst 2183 20 26 2225 2205
gen 2226
gen 2227
gen 2228
mp 30 2212 2229
intro 2230
+ 18 147
+ 17 1100
= 2232 2233
imp 21 2234
all 2235
+ 8 0
+ 5 882
= 2237 2238
ind 21
+ 18 0
= 2241 1
= 18 25
= 1 545
refl 882
law 2245
subst 2244 882 1 886 2246
refl 8
law 2248
subst 2243 1 882 2247 2249
add0 8
law 2251
subst 2242 8 2238 2250 2252
mp 2239 2240 2253
+ 1748 6
= 2255 1
s 19
s 2182
= 2258 1
s 20
s 2180
= 2261 1
+ 17 9
+ 96 1833
= 2264 97
= 1 1114
subst 2266 1100 9 1884 1156
refl 2263
law 2268
subst 2265 9 1100 2267 2269
= 1 2264
addS 17 8
law 2272
subst 2271 2263 2260 2273 2269
subst 2262 2263 2233 2270 2274
= 2258 147
refl 2257
law 2277
subst 2276 19 20 293 2278
subst 2259 2260 2233 2275 2279
addS 18 1
law 2281
subst 2256 2257 2233 2280 2282
intro 2283
gen 2284
mp 2236 2254 2285
gen 2286
gen 2287
mp 24 2231 2288
intro 2289
+ 147 5
= 1100 2291
imp 14 2292
all 2293
= 882 2
ind 14
+ 0 5
= 1 2297
refl 2
law 2299
subst 2298 2 1 1742 2300
subst 1730 1 2 2301 886
mp 2295 2296 2302
= 1833 1
s 13
+ 6 17
= 1 2306
spec 11 1 293
spec 10 5 2308
refl 2291
law 2310
subst 2307 2291 2305 2309 2311
= 1833 147
refl 9
law 2314
subst 2313 8 13 293 2315
subst 2304 2305 2291 2312 2316
subst 1115 9 2291 2317 1884
intro 2318
gen 2319
mp 2294 2303 2320
gen 2321
mp 16 2290 2322
intro 2323
+ 6 147
s 1100
= 2325 2326
imp 10 2327
all 2328
+ 147 0
= 2330 883
ind 10
+ 6 0
= 2333 1
subst 1064 1 882 2247 1089
add0 147
law 2336
subst 2334 147 883 2335 2337
mp 2331 2332 2338
+ 130 6
= 2340 1
s 7
s 1116
= 2343 1
s 9
s 1833
= 2346 147
refl 2345
law 2348
subst 2347 9 1100 2267 2349
= 2343 147
refl 2342
law 2352
subst 2351 7 9 293 2353
subst 2344 2345 2326 2350 2354
addS 6 1
law 2356
subst 2341 2342 2326 2355 2357
intro 2358
gen 2359
mp 2329 2339 2360
gen 2361
mp 12 2324 2362
intro 2363
+ 0 147
= 2365 147
imp 3 2366
all 2367
+ 0 0
= 2369 0
ind 3
add0 0
law 2372
mp 2370 2371 2373
+ 0 6
= 2375 1
s 2
s 2297
= 2378 147
refl 2377
law 2380
subst 2379 2 1 293 2381
addS 0 1
law 2383
subst 2376 2377 147 2382 2384
intro 2385
gen 2386
mp 2368 2374 2387
mp 4 2364 2388"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = ((n1 + (Nat.succ 0)) * (n2 + (Nat.succ 0)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = ((n1 + (Nat.succ 0)) * (n2 + (Nat.succ 0)))))))))) :=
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
