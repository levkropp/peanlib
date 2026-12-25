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
v n3
+ 3 1
* 2 4
s 5
v n0
+ 6 7
= 8 4
bot
imp 9 10
all 11
imp 12 10
v n1
= 14 0
imp 13 15
+ 4 7
= 17 5
imp 18 10
all 19
imp 20 10
v n6
+ 22 1
+ 23 3
* 2 23
= 24 25
+ 2 7
* 1 14
s 28
= 27 29
imp 30 10
all 31
imp 32 10
v n2
* 7 29
+ 35 1
= 34 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 33 41
imp 42 10
s 34
+ 44 7
v n11
+ 46 1
* 2 47
= 45 48
imp 49 10
all 50
imp 51 10
s 14
+ 53 7
* 44 3
s 55
= 54 56
imp 57 10
all 58
imp 59 10
v n4
* 7 56
+ 62 14
= 61 63
imp 64 10
all 65
imp 66 10
imp 67 10
imp 60 68
imp 69 10
* 44 14
s 71
+ 72 7
s 44
* 74 3
s 75
= 73 76
imp 77 10
all 78
imp 79 10
* 7 76
+ 81 71
= 61 82
imp 83 10
all 84
imp 85 10
imp 86 10
imp 80 87
imp 88 10
imp 70 89
imp 52 90
all 91
all 92
v n5
s 94
+ 95 7
v n9
+ 97 1
* 2 98
s 99
* 100 14
s 101
= 96 102
imp 103 10
all 104
imp 105 10
* 7 102
+ 107 94
= 34 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
imp 115 10
imp 93 116
imp 117 10
imp 118 10
imp 43 119
imp 120 10
imp 121 10
all 122
imp 123 10
imp 124 10
all 125
imp 126 10
= 45 47
imp 128 10
all 129
imp 130 10
imp 131 90
all 132
all 133
s 61
+ 135 7
s 98
* 137 14
s 138
= 136 139
imp 140 10
all 141
imp 142 10
* 7 139
+ 144 61
= 34 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
imp 152 10
imp 134 153
imp 154 10
imp 155 10
imp 43 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 161 10
all 162
imp 163 10
v n8
= 45 165
imp 166 10
all 167
imp 168 10
imp 169 90
all 170
all 171
s 3
+ 173 7
s 22
* 175 14
s 176
= 174 177
imp 178 10
all 179
imp 180 10
* 7 177
+ 182 3
= 34 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 181 188
imp 189 10
imp 190 10
imp 172 191
imp 192 10
imp 193 10
imp 43 194
imp 195 10
imp 196 10
all 197
imp 198 10
imp 199 10
all 200
imp 201 10
* 14 7
* 203 94
= 204 34
imp 205 10
imp 202 206
imp 207 10
imp 208 10
imp 164 209
imp 210 10
imp 211 10
imp 127 212
imp 213 10
imp 214 10
imp 26 215
imp 216 10
imp 217 10
all 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 21 229
imp 230 10
imp 16 231
imp 232 10
* 2 3
s 234
+ 235 7
= 236 3
imp 237 10
all 238
imp 239 10
= 7 0
imp 240 241
+ 3 7
= 243 234
imp 244 10
all 245
imp 246 10
+ 22 3
* 2 22
= 248 249
* 2 46
= 45 251
imp 252 10
all 253
imp 254 10
imp 255 90
all 256
all 257
* 2 97
s 259
* 260 14
s 261
= 96 262
imp 263 10
all 264
imp 265 10
* 7 262
+ 267 94
= 34 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
imp 275 10
imp 258 276
imp 277 10
imp 278 10
imp 43 279
imp 280 10
imp 281 10
all 282
imp 283 10
imp 284 10
all 285
imp 286 10
= 45 46
imp 288 10
all 289
imp 290 10
imp 291 90
all 292
all 293
s 97
* 295 14
s 296
= 136 297
imp 298 10
all 299
imp 300 10
* 7 297
+ 302 61
= 34 303
imp 304 10
all 305
imp 306 10
imp 307 10
imp 301 308
imp 309 10
imp 310 10
imp 294 311
imp 312 10
imp 313 10
imp 43 314
imp 315 10
imp 316 10
all 317
imp 318 10
imp 319 10
all 320
imp 321 10
* 203 61
= 323 34
imp 324 10
imp 202 325
imp 326 10
imp 327 10
imp 322 328
imp 329 10
imp 330 10
imp 287 331
imp 332 10
imp 333 10
imp 250 334
imp 335 10
imp 336 10
all 337
imp 338 10
imp 339 10
all 340
imp 341 10
imp 342 10
all 343
imp 344 10
imp 345 10
all 346
imp 347 10
imp 247 348
imp 349 10
imp 242 350
imp 351 10
+ 34 1
* 353 14
* 2 34
+ 355 1
* 2 356
* 357 7
= 354 358
imp 352 359
imp 233 360
all 361
all 362
all 363"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 252 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 403 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 403 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 252 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 336 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 252 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 403 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 252 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 785 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 987 469
all 1725
all 1726
= 374 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 252 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 233 127
imp 365 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 252 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 252 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 17 0
imp 1648 2043
* 59 375
= 2045 17
imp 2046 89
imp 403 2047
imp 2048 89
imp 2049 89
imp 1614 2050
imp 2051 89
imp 2052 89
imp 1685 2053
imp 2054 89
imp 2055 89
imp 1650 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 785 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1642 2075
imp 1568 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 18 112
= 336 17
imp 2085 89
all 2086
imp 2087 89
imp 2088 191
= 25 127
imp 2090 89
all 2091
imp 2092 89
= 1033 337
imp 1796 1735
imp 2095 89
imp 2096 89
imp 2094 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2093 2111
imp 2112 89
imp 2089 2113
imp 2114 89
imp 1869 2115
imp 2084 2116
all 2117
all 2118
all 2119
all 2120
* 236 112
s 2122
s 2123
+ 2124 1
= 2125 373
imp 2126 89
all 2127
imp 2128 89
imp 2129 1461
= 374 2123
imp 2131 89
all 2132
imp 2133 89
* 236 375
s 2135
= 1912 2136
* 236 1035
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 292
all 2144
all 2145
* 236 327
s 2147
s 2148
* 2149 5
s 2150
= 297 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 234
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2146 2165
imp 2166 89
imp 2167 89
imp 252 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1948 1544
imp 2177 89
imp 2178 89
imp 2176 2179
imp 2180 89
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2134 2196
imp 2197 89
imp 2130 2198
imp 2199 89
+ 112 51
* 236 2201
s 2202
+ 2203 1
= 2204 2201
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
+ 2201 1
= 2210 2202
imp 2211 89
all 2212
imp 2213 89
+ 375 51
+ 2215 112
* 236 2215
= 2216 2217
+ 1035 51
* 236 2219
= 169 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 292
all 2225
all 2226
+ 327 51
* 236 2228
s 2229
* 2230 5
s 2231
= 297 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 234
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2227 2246
imp 2247 89
imp 2248 89
imp 252 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 169 2219
imp 2258 89
all 2259
imp 2260 89
imp 2261 292
all 2262
all 2263
s 2228
* 2265 5
s 2266
= 336 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 127
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 252 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1618
imp 2293 89
imp 2294 89
imp 2257 2295
imp 2296 89
imp 2297 89
imp 2218 2298
imp 2299 89
imp 2300 89
all 2301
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
imp 2214 2312
imp 2313 89
imp 2209 2314
imp 2315 89
* 236 5
= 1 2317
imp 2316 2318
imp 2200 2319
all 2320
all 2321
all 2322
imp 1977 191
imp 2007 1951
imp 2325 89
imp 2326 89
imp 1983 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1982 2341
imp 2342 89
imp 2324 2343
imp 2344 89
* 373 5
* 1 168
= 2346 2347
imp 2345 2348
imp 1844 2349
all 2350
all 2351
all 2352
all 2353
* 236 127
s 2355
s 2356
+ 2357 1
= 2358 335
imp 2359 89
all 2360
imp 2361 89
imp 2362 191
= 336 2356
imp 2364 89
all 2365
imp 2366 89
* 236 337
s 2368
= 1578 2369
* 236 1156
s 2371
= 169 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 292
all 2377
all 2378
* 236 253
s 2380
s 2381
* 2382 5
s 2383
= 297 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 234
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2379 2398
imp 2399 89
imp 2400 89
imp 252 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 1621
imp 2410 89
imp 2411 89
imp 2370 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2367 2426
imp 2427 89
imp 2363 2428
imp 2429 89
imp 2430 89
all 2431
* 236 234
s 2433
s 2434
+ 2435 1
= 2436 17
imp 2437 89
all 2438
imp 2439 89
imp 2440 191
= 25 2434
imp 2442 89
all 2443
imp 2444 89
* 236 298
s 2446
= 1033 2447
* 236 1119
s 2449
= 169 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 292
all 2455
all 2456
s 2139
* 2458 5
s 2459
= 297 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 234
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2457 2474
imp 2475 89
imp 2476 89
imp 252 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 1735
imp 2486 89
imp 2487 89
imp 2448 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2445 2502
imp 2503 89
imp 2441 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
* 236 17
s 2510
hyp
spec 2041 2511 2512
spec 2509 168 2513
* 2201 17
+ 2122 51
* 236 2516
* 2517 5
= 2515 2518
+ 127 51
* 2520 112
= 2521 1
* 236 1
* 2201 2523
* 2520 2317
= 2525 1
* 1 373
* 236 2527
* 5 335
* 236 2529
= 2530 1
* 2123 5
* 236 2532
* 2356 17
* 236 2534
= 2535 1
* 5 112
+ 2537 2537
+ 2537 2538
+ 2537 2539
+ 5 2540
+ 5 2541
+ 2355 51
* 236 2543
* 2544 17
= 1 2545
= 2545 1
+ 112 112
+ 112 2548
+ 112 2549
+ 51 2550
+ 51 2551
* 2552 5
+ 127 127
+ 127 2554
+ 127 2555
+ 51 2556
+ 51 2557
* 2558 17
= 2559 1
* 2551 5
+ 238 2561
* 51 17
* 2557 17
+ 2563 2564
= 2565 1
+ 5 2561
+ 17 2564
= 2568 25
= 2564 1
* 2550 5
+ 238 2571
* 2556 17
+ 2563 2573
= 2574 1
+ 5 2571
+ 17 2573
= 2577 25
= 2573 1
* 2549 5
+ 148 2580
* 2555 17
+ 146 2582
= 2583 1
+ 2537 2580
* 17 127
+ 2586 2582
+ 2586 1
= 2587 2588
= 2582 1
* 2548 5
+ 148 2591
* 2554 17
+ 146 2593
= 2594 1
+ 2537 2591
+ 2586 2593
= 2597 2588
= 2593 1
+ 148 148
+ 146 146
= 2601 1
+ 2537 148
+ 2586 146
= 2604 2588
* 127 1
* 1 127
= 2606 2607
spec 66 112 2512
spec 2608 5 2609
refl 2603
law 2611
subst 2605 148 2537 2610 2612
+ 1 146
= 2601 2614
refl 2600
law 2616
subst 2615 148 2537 2610 2617
subst 2602 2603 2538 2613 2618
* 2554 1
+ 2606 2606
= 2620 2621
* 698 1
* 234 1
+ 2624 59
= 2623 2625
all 2626
spec 80 112 2512
spec 2627 112 2628
spec 2622 5 2629
subst 2599 2600 2538 2619 2630
refl 2596
law 2632
subst 2598 2591 2538 2631 2633
+ 1 2593
= 2594 2635
refl 2592
law 2637
subst 2636 148 2537 2610 2638
subst 2595 2596 2539 2634 2639
* 2555 1
+ 2606 2620
= 2641 2642
spec 2627 2548 2628
spec 2643 5 2644
subst 2590 2592 2539 2640 2645
refl 2585
law 2647
subst 2589 2580 2539 2646 2648
+ 1 2582
= 2583 2650
refl 2581
law 2652
subst 2651 148 2537 2610 2653
subst 2584 2585 2540 2649 2654
* 2556 1
+ 2606 2641
= 2656 2657
spec 2627 2549 2628
spec 2658 5 2659
subst 2579 2581 2540 2655 2660
refl 2576
law 2662
subst 2578 2571 2540 2661 2663
+ 1 2573
= 2574 2665
spec 56 5 2512
refl 2572
law 2668
subst 2666 238 5 2667 2669
subst 2575 2576 2541 2664 2670
* 2557 1
+ 55 2656
= 2672 2673
+ 51 5
* 2675 1
+ 55 59
= 2676 2677
all 2678
spec 80 51 2512
spec 2679 2550 2680
spec 2674 5 2681
subst 2570 2572 2541 2671 2682
refl 2567
law 2684
subst 2569 2561 2541 2683 2685
+ 1 2564
= 2565 2687
refl 2562
law 2689
subst 2688 238 5 2667 2690
subst 2566 2567 2542 2686 2691
* 2558 1
+ 55 2672
= 2693 2694
spec 2679 2551 2680
spec 2695 5 2696
subst 2560 2562 2542 2692 2697
* 1 17
= 2545 2699
= 2544 1
+ 51 51
+ 51 2548
* 2702 2703
+ 51 2554
* 2702 2705
= 2706 1
+ 2703 2703
+ 2705 2705
= 2709 1
+ 2548 2703
+ 51 2711
+ 2554 2705
+ 51 2713
= 2714 456
= 2713 1
+ 51 2549
+ 112 2717
+ 127 456
+ 51 128
= 2719 2720
+ 234 8
+ 234 1
+ 5 2723
= 2722 2724
all 2725
spec 34 112 2512
spec 2726 51 2727
spec 2721 2549 2728
+ 112 2703
+ 112 2730
+ 127 2705
+ 127 2732
= 2733 128
spec 2721 2548 2728
refl 2731
law 2736
subst 2734 2730 2717 2735 2737
+ 2554 1
+ 127 128
= 2739 2740
+ 698 1
= 2742 2722
all 2743
spec 23 112 2512
spec 2744 112 2745
spec 2741 2703 2746
subst 2716 2731 2718 2738 2747
subst 2716 2718 2551 2729 2748
refl 2712
law 2750
subst 2715 2711 2551 2749 2751
+ 2705 1
+ 51 2739
= 2753 2754
+ 2675 1
+ 51 8
= 2756 2757
all 2758
spec 23 51 2512
spec 2759 2548 2760
spec 2755 2703 2761
subst 2710 2712 2552 2752 2762
* 51 2703
+ 2764 2764
* 51 2705
+ 2766 2766
= 2767 1
+ 2703 2764
+ 2705 2766
= 2770 2753
= 2766 1
* 51 51
* 51 2548
+ 2773 2774
* 51 2554
+ 2773 2776
= 2777 1
+ 51 2774
+ 51 2776
= 2780 456
= 2776 1
* 51 112
+ 2783 2783
* 51 127
+ 2785 2785
= 2786 1
+ 112 2783
+ 127 2785
= 2789 128
spec 56 112 2512
refl 2788
law 2792
subst 2790 2783 112 2791 2793
+ 1 2785
= 2786 2795
refl 2784
law 2797
subst 2796 2783 112 2791 2798
subst 2787 2788 2548 2794 2799
* 51 128
+ 2785 55
= 2801 2802
* 51 8
+ 238 55
= 2804 2805
all 2806
spec 74 51 2512
spec 2807 112 2808
spec 2803 112 2809
subst 2782 2784 2548 2800 2810
refl 2779
law 2812
subst 2781 2774 2548 2811 2813
+ 1 2776
= 2777 2815
spec 56 51 2512
refl 2775
law 2818
subst 2816 2773 51 2817 2819
subst 2778 2779 2703 2814 2820
* 51 456
+ 2773 55
= 2822 2823
spec 2807 51 2808
spec 2824 2548 2825
subst 2772 2775 2703 2821 2826
refl 2769
law 2828
subst 2771 2764 2703 2827 2829
+ 1 2766
= 2767 2831
refl 2765
law 2833
subst 2832 2764 2703 2827 2834
subst 2768 2769 2708 2830 2835
* 2702 1
+ 55 55
= 2837 2838
spec 2679 51 2680
spec 2839 2703 2840
subst 2707 2765 2708 2836 2841
subst 2707 2708 2552 2763 2842
* 2702 2516
* 2702 2543
= 2845 2837
= 2543 1
+ 2548 51
+ 2554 51
= 2849 1
+ 51 112
+ 112 2851
spec 2721 112 2728
+ 112 2201
+ 127 2520
= 2855 128
+ 1 127
= 128 2857
spec 15 112 2512
spec 2858 51 2859
refl 2854
law 2861
subst 2856 2201 2851 2860 2862
spec 2741 51 2746
subst 2850 2854 2852 2863 2864
subst 2850 2852 2703 2853 2865
+ 1 51
= 2543 2867
= 2355 1
* 2702 112
* 2702 127
= 2871 1
spec 2839 112 2840
subst 2872 2784 2548 2800 2873
= 2355 2607
= 1 2702
= 2702 1
+ 51 0
s 2878
= 2879 193
add0 51
law 2881
refl 2879
law 2883
subst 2880 2878 51 2882 2884
addS 51 0
law 2886
subst 2877 2879 236 2885 2887
refl 2702
law 2889
subst 2876 2702 236 2888 2890
refl 2122
law 2892
subst 2875 236 2702 2891 2893
subst 2869 2870 2548 2874 2894
refl 2516
law 2896
subst 2868 2122 2548 2895 2897
subst 2847 2848 2703 2866 2898
refl 2844
law 2900
subst 2846 2516 2703 2899 2901
* 1 2543
= 2544 2903
refl 2517
law 2905
subst 2904 236 2702 2891 2906
subst 2701 2844 2704 2902 2907
subst 2701 2704 2552 2843 2908
refl 2518
law 2910
subst 2700 2517 2552 2909 2911
subst 2547 2553 2542 2698 2912
subst 2546 2518 2542 2913 2911
+ 5 2538
* 2702 2915
+ 2586 2586
+ 17 2917
* 2702 2918
= 2919 1
+ 2915 2915
+ 2918 2918
= 2922 1
+ 2538 2915
+ 5 2924
+ 2917 2918
+ 17 2926
= 2927 25
= 2926 1
+ 5 2539
+ 2537 2930
+ 2586 25
+ 17 2588
= 2932 2933
* 112 234
+ 2935 8
+ 2935 1
+ 5 2937
= 2936 2938
all 2939
spec 34 2537 2512
spec 2940 5 2941
spec 2934 2539 2942
+ 2537 2915
+ 2537 2944
+ 2586 2918
+ 2586 2946
= 2947 2588
spec 2934 2538 2942
refl 2945
law 2950
subst 2948 2944 2930 2949 2951
+ 2917 1
+ 2586 2588
= 2953 2954
+ 2935 5
+ 2956 1
= 2957 2936
all 2958
spec 23 2537 2512
spec 2959 2537 2960
spec 2955 2915 2961
subst 2929 2945 2931 2952 2962
subst 2929 2931 2541 2943 2963
refl 2925
law 2965
subst 2928 2924 2541 2964 2966
+ 2918 1
+ 17 2953
= 2968 2969
+ 112 8
= 159 2971
all 2972
spec 23 5 2512
spec 2973 2538 2974
spec 2970 2915 2975
subst 2923 2925 2542 2967 2976
* 51 2915
+ 2978 2978
* 51 2918
+ 2980 2980
= 2981 1
+ 2915 2978
+ 2918 2980
= 2984 2968
= 2980 1
* 51 2538
+ 238 2987
* 51 2917
+ 2563 2989
= 2990 1
+ 5 2987
+ 17 2989
= 2993 25
= 2989 1
* 51 2537
+ 2996 2996
* 51 2586
+ 2998 2998
= 2999 1
+ 2537 2996
+ 2586 2998
= 3002 2588
spec 56 2537 2512
refl 3001
law 3005
subst 3003 2996 2537 3004 3006
+ 1 2998
= 2999 3008
refl 2997
law 3010
subst 3009 2996 2537 3004 3011
subst 3000 3001 2538 3007 3012
* 51 2588
+ 2998 55
= 3014 3015
spec 2807 2537 2808
spec 3016 2537 3017
subst 2995 2997 2538 3013 3018
refl 2992
law 3020
subst 2994 2987 2538 3019 3021
+ 1 2989
= 2990 3023
refl 2988
law 3025
subst 3024 238 5 2667 3026
subst 2991 2992 2915 3022 3027
* 51 25
+ 2563 55
= 3029 3030
spec 2807 5 2808
spec 3031 2538 3032
subst 2986 2988 2915 3028 3033
refl 2983
law 3035
subst 2985 2978 2915 3034 3036
+ 1 2980
= 2981 3038
refl 2979
law 3040
subst 3039 2978 2915 3034 3041
subst 2982 2983 2921 3037 3042
spec 2839 2915 2840
subst 2920 2979 2921 3043 3044
subst 2920 2921 2542 2977 3045
* 2702 2532
* 2702 2534
= 3048 2837
= 2534 1
* 2703 5
* 2705 17
= 3052 1
+ 238 2591
+ 2563 2593
= 3055 1
+ 5 2591
+ 17 2593
= 3058 25
refl 3057
law 3060
subst 3059 2591 2538 2631 3061
= 3055 2635
refl 3054
law 3064
subst 3063 238 5 2667 3065
subst 3056 3057 2915 3062 3066
* 2705 1
+ 55 2620
= 3068 3069
spec 2679 2548 2680
spec 3070 5 3071
subst 3053 3054 2915 3067 3072
= 2534 2699
= 2356 1
s 2548
= 1 2849
+ 2548 0
s 3078
+ 2554 0
s 3080
= 3081 193
add0 2548
law 3083
refl 3079
law 3085
subst 3082 3078 2548 3084 3086
addS 2548 0
law 3088
subst 2850 3079 3076 3087 3089
refl 2848
law 3091
subst 3077 2848 3076 3090 3092
= 2356 193
refl 2123
law 3095
subst 3094 2122 2548 2895 3096
subst 3075 3076 2848 3093 3097
subst 3075 2848 2703 2866 3098
refl 2532
law 3100
subst 3074 2123 2703 3099 3101
subst 3050 3051 2915 3073 3102
refl 3047
law 3104
subst 3049 2532 2915 3103 3105
* 1 2534
= 2535 3107
refl 2533
law 3109
subst 3108 236 2702 2891 3110
subst 2536 3047 2916 3106 3111
subst 2536 2916 2542 3046 3112
subst 2536 2542 2518 2914 3113
= 2530 2523
= 1 2534
+ 2356 1
= 3117 127
imp 3118 89
all 3119
imp 3120 89
imp 3121 1461
= 128 2355
imp 3123 89
all 3124
imp 3125 89
= 1467 2368
= 169 2371
imp 3128 89
all 3129
imp 3130 89
imp 3131 292
all 3132
all 3133
* 2381 5
s 3135
= 297 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 234
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 89
imp 3134 3150
imp 3151 89
imp 3152 89
imp 252 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 1547
imp 3162 89
imp 3163 89
imp 3127 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3126 3178
imp 3179 89
imp 3122 3180
imp 3181 89
+ 2434 1
= 3183 234
imp 3184 89
all 3185
imp 3186 89
imp 3187 2043
= 2723 2433
imp 3189 89
all 3190
imp 3191 89
+ 298 112
= 3193 2446
= 169 2449
imp 3195 89
all 3196
imp 3197 89
imp 3198 292
all 3199
all 3200
* 2139 5
s 3202
= 297 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 234
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
imp 3216 89
imp 3201 3217
imp 3218 89
imp 3219 89
imp 252 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 336 1478
imp 3229 89
all 3230
imp 3231 89
+ 1483 127
= 17 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 89
imp 1475 3241
imp 3242 89
imp 3243 89
imp 252 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 2050
imp 3253 89
imp 3254 89
imp 3228 3255
imp 3256 89
imp 3257 89
imp 3194 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3192 3272
imp 3273 89
imp 3188 3274
imp 3275 89
= 2436 296
imp 3277 89
all 3278
imp 3279 89
imp 3280 191
= 297 2434
imp 3282 89
all 3283
imp 3284 89
+ 299 112
= 3286 2447
= 336 1660
imp 3288 89
all 3289
imp 3290 89
+ 1665 127
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 1657 3300
imp 3301 89
imp 3302 89
imp 252 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 1618
imp 3312 89
imp 3313 89
imp 2485 3314
imp 3315 89
imp 3316 89
imp 3287 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3285 3331
imp 3332 89
imp 3281 3333
imp 3334 89
* 1 335
= 2534 3336
imp 3335 3337
imp 3276 3338
+ 2136 1
= 3340 375
imp 3341 89
all 3342
imp 3343 89
imp 3344 1461
= 1104 2135
imp 3346 89
all 3347
imp 3348 89
= 1109 2147
* 236 1148
= 169 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 292
all 3356
all 3357
* 2372 5
s 3359
= 297 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 234
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3358 3374
imp 3375 89
imp 3376 89
imp 252 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 1184 1544
imp 3386 89
imp 3387 89
imp 3385 3388
imp 3389 89
imp 3390 89
imp 3350 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3349 3405
imp 3406 89
imp 3345 3407
imp 3408 89
s 2136
+ 3410 1
= 3411 376
imp 3412 89
all 3413
imp 3414 89
imp 3415 191
+ 376 1
= 3417 2136
imp 3418 89
all 3419
imp 3420 89
+ 1043 112
= 3422 2148
s 3351
= 169 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 292
all 3429
all 3430
s 2372
* 3432 5
s 3433
= 297 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 234
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 252 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
s 1148
= 169 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 292
all 3465
all 3466
s 1157
* 3468 5
s 3469
= 336 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 127
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
imp 3467 3484
imp 3485 89
imp 3486 89
imp 252 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 1618
imp 3496 89
imp 3497 89
imp 3459 3498
imp 3499 89
imp 3500 89
imp 3423 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3421 3515
imp 3516 89
imp 3416 3517
imp 3518 89
* 2434 5
* 1 296
= 3520 3521
imp 3519 3522
imp 3409 3523
all 3524
+ 2369 1
= 3526 112
imp 3527 89
all 3528
imp 3529 89
imp 3530 1461
= 113 2368
imp 3532 89
all 3533
imp 3534 89
= 1771 2380
* 236 1111
= 169 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 292
all 3542
all 3543
* 2450 5
s 3545
= 297 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 234
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
imp 3544 3560
imp 3561 89
imp 3562 89
imp 252 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 1823
imp 3572 89
imp 3573 89
imp 3536 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3535 3588
imp 3589 89
imp 3531 3590
imp 3591 89
s 2369
+ 3593 1
= 3594 373
imp 3595 89
all 3596
imp 3597 89
imp 3598 191
= 374 2369
imp 3600 89
all 3601
imp 3602 89
= 1912 2381
s 3537
= 169 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 292
all 3610
all 3611
s 2450
* 3613 5
s 3614
= 297 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 234
= 17 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
imp 3628 89
imp 3612 3629
imp 3630 89
imp 3631 89
imp 252 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 1951
imp 3641 89
imp 3642 89
imp 3604 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3603 3657
imp 3658 89
imp 3599 3659
imp 3660 89
* 2136 5
= 3662 2347
imp 3661 3663
imp 3592 3664
all 3665
all 3666
spec 2353 2122 2512
spec 3667 112 3668
spec 3525 5 3669
spec 3339 1 3670
mp 3182 3671 2512
mp 2430 3672 2512
subst 3116 2532 2527 3673 3101
refl 2528
law 3675
subst 3115 2527 2532 3674 3676
subst 2531 2533 2518 3114 3677
* 1 112
+ 3679 3679
+ 1 3680
+ 1 3681
= 1 2530
+ 1 3679
* 2702 3684
* 5 127
+ 5 3686
* 2702 3687
= 3688 1
+ 3684 3684
+ 3687 3687
= 3691 1
+ 3679 3684
+ 1 3693
+ 3686 3687
+ 5 3695
= 3696 8
+ 3686 8
+ 3686 1
+ 5 3699
= 3698 3700
* 17 234
+ 3702 8
+ 3702 1
+ 5 3704
= 3703 3705
all 3706
spec 34 3679 2512
spec 3707 1 3708
spec 3701 3679 3709
refl 3694
law 3711
subst 3697 3693 3681 3710 3712
+ 3687 1
= 3714 3700
spec 23 1 2512
spec 22 3679 3716
spec 3715 3684 3717
subst 3692 3694 3682 3713 3718
* 51 3684
+ 3720 3720
* 51 3687
+ 3722 3722
= 3723 1
+ 3684 3720
+ 3687 3722
= 3726 3714
= 3722 1
* 51 3679
+ 55 3729
* 51 3686
+ 238 3731
= 3732 1
+ 1 3729
+ 5 3731
= 3735 8
spec 56 3679 2512
refl 3734
law 3738
subst 3736 3729 3679 3737 3739
+ 1 3731
= 3732 3741
spec 56 1 2512
refl 3730
law 3744
subst 3742 55 1 3743 3745
subst 3733 3734 3684 3740 3746
spec 2807 1 2808
spec 2806 3679 3748
subst 3728 3730 3684 3747 3749
refl 3725
law 3751
subst 3727 3720 3684 3750 3752
+ 1 3722
= 3723 3754
refl 3721
law 3756
subst 3755 3720 3684 3750 3757
subst 3724 3725 3690 3753 3758
spec 2839 3684 2840
subst 3689 3721 3690 3759 3760
subst 3689 3690 3682 3719 3761
* 2702 2527
* 2702 2529
= 3764 2837
= 2529 1
* 1 2851
+ 51 127
* 5 3768
= 3769 1
+ 52 3679
* 5 51
+ 3772 3686
+ 1 3686
= 3773 3774
spec 53 1 2512
refl 3771
law 3777
subst 3775 52 1 3776 3778
* 5 456
+ 3772 59
= 3780 3781
spec 74 1 2512
spec 73 51 3783
spec 3782 112 3784
subst 3770 3771 3684 3779 3785
= 2529 59
= 335 1
= 1 2520
= 2520 1
+ 112 0
s 3791
+ 127 0
s 3793
= 3794 193
add0 112
law 3796
refl 3792
law 3798
subst 3795 3791 112 3797 3799
addS 112 0
law 3801
subst 3790 3792 373 3800 3802
refl 2201
law 3804
subst 3789 2201 373 3803 3805
subst 3788 2201 2851 2860 3806
refl 2527
law 3808
subst 3787 373 2851 3807 3809
subst 3766 3767 3684 3786 3810
refl 3763
law 3812
subst 3765 2527 3684 3811 3813
* 1 2529
= 2530 3815
subst 3816 236 2702 2891 3676
subst 2531 3763 3685 3814 3817
subst 2531 3685 3682 3762 3818
subst 3683 2528 3682 3819 3676
+ 1 1
* 2851 3821
+ 5 5
* 3768 3823
= 3824 1
+ 3821 3680
+ 3823 1
+ 5 8
= 3827 3828
spec 22 1 3716
spec 3829 3680 3830
* 51 3821
* 112 3821
+ 3832 3833
* 51 3823
* 127 3823
+ 3835 3836
= 3837 1
+ 3821 3833
+ 3823 3836
= 3840 3827
= 3836 1
+ 478 478
* 127 5
+ 3844 3844
= 3845 1
+ 3679 478
+ 3686 3844
= 3848 3699
spec 2608 1 2609
refl 3847
law 3851
subst 3849 478 3679 3850 3852
+ 1 3844
= 3845 3854
refl 3843
law 3856
subst 3855 478 3679 3850 3857
subst 3846 3847 3680 3853 3858
* 127 8
+ 3844 2606
= 3860 3861
* 234 8
* 234 5
+ 3864 2624
= 3863 3865
all 3866
spec 74 112 2512
spec 3867 1 3868
spec 3862 1 3869
subst 3842 3843 3680 3859 3870
refl 3839
law 3872
subst 3841 3833 3680 3871 3873
+ 1 3836
= 3837 3875
= 3835 1
+ 238 238
= 3878 1
+ 1 55
+ 5 238
= 3881 8
refl 3880
law 3883
subst 3882 55 1 3743 3884
+ 1 238
= 3878 3886
refl 2838
law 3888
subst 3887 55 1 3743 3889
subst 3879 3880 3821 3885 3890
spec 2806 1 3748
subst 3877 2838 3821 3891 3892
refl 3834
law 3894
subst 3876 3832 3821 3893 3895
subst 3838 3839 3826 3874 3896
* 3768 1
+ 55 2606
= 3898 3899
spec 2679 112 2680
spec 3900 3821 3901
subst 3825 3834 3826 3897 3902
subst 3825 3826 3682 3831 3903
* 2851 2523
* 3768 2317
= 3906 3898
= 2317 1
* 2702 5
= 3909 1
spec 2839 1 2840
subst 3910 2838 3821 3891 3911
= 2317 64
refl 2523
law 3914
subst 3913 236 2702 2891 3915
subst 3908 2837 3821 3912 3916
refl 3905
law 3918
subst 3907 2523 3821 3917 3919
* 1 2317
= 2525 3921
refl 2524
law 3923
subst 3922 2201 2851 2860 3924
subst 2526 3905 3822 3920 3925
subst 2526 3822 3682 3904 3926
subst 2526 3682 2528 3820 3927
subst 2526 2528 2518 3678 3928
* 2520 1
= 3930 2525
= 1 112
* 236 2520
s 3933
+ 3934 1
= 3935 2520
imp 3936 89
all 3937
imp 3938 89
imp 3939 2043
+ 2520 1
= 3941 3933
imp 3942 89
all 3943
imp 3944 89
+ 337 51
+ 3946 112
* 236 3946
= 3947 3948
+ 1156 51
* 236 3950
= 169 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 292
all 3956
all 3957
+ 253 51
* 236 3959
s 3960
* 3961 5
s 3962
= 297 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 234
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3976 89
imp 3958 3977
imp 3978 89
imp 3979 89
imp 252 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 169 3950
imp 3989 89
all 3990
imp 3991 89
imp 3992 292
all 3993
all 3994
s 3959
* 3996 5
s 3997
= 336 3998
imp 3999 89
all 4000
imp 4001 89
* 1 3998
+ 4003 127
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4002 4009
imp 4010 89
imp 4011 89
imp 3995 4012
imp 4013 89
imp 4014 89
imp 252 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 2050
imp 4024 89
imp 4025 89
imp 3988 4026
imp 4027 89
imp 4028 89
imp 3949 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3945 4043
imp 4044 89
imp 3940 4045
imp 4046 89
imp 3280 1461
imp 3311 1544
imp 4049 89
imp 4050 89
imp 2485 4051
imp 4052 89
imp 4053 89
imp 3287 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 3285 4068
imp 4069 89
imp 4048 4070
imp 4071 89
+ 234 51
* 236 4073
s 4074
+ 4075 1
= 4076 4073
imp 4077 89
all 4078
imp 4079 89
imp 4080 191
+ 4073 1
= 4082 4074
imp 4083 89
all 4084
imp 4085 89
+ 298 51
+ 4087 112
* 236 4087
= 4088 4089
+ 1119 51
* 236 4091
= 169 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 292
all 4097
all 4098
s 2220
* 4100 5
s 4101
= 297 4102
imp 4103 89
all 4104
imp 4105 89
* 1 4102
+ 4107 234
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4106 4113
imp 4114 89
imp 4115 89
imp 4099 4116
imp 4117 89
imp 4118 89
imp 252 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
= 169 4091
imp 4128 89
all 4129
imp 4130 89
imp 4131 292
all 4132
all 4133
s 2219
* 4135 5
s 4136
= 336 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 127
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4134 4151
imp 4152 89
imp 4153 89
imp 252 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 1618
imp 4163 89
imp 4164 89
imp 4127 4165
imp 4166 89
imp 4167 89
imp 4090 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4086 4182
imp 4183 89
imp 4081 4184
imp 4185 89
imp 4186 2318
imp 4072 4187
imp 3415 1461
imp 3495 1544
imp 4190 89
imp 4191 89
imp 3459 4192
imp 4193 89
imp 4194 89
imp 3423 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 3421 4209
imp 4210 89
imp 4189 4211
imp 4212 89
s 2217
+ 4214 1
= 4215 2215
imp 4216 89
all 4217
imp 4218 89
imp 4219 191
+ 2215 1
= 4221 2217
imp 4222 89
all 4223
imp 4224 89
+ 2228 112
= 4226 2229
+ 1148 51
* 236 4228
= 169 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 292
all 4234
all 4235
s 3951
* 4237 5
s 4238
= 297 4239
imp 4240 89
all 4241
imp 4242 89
* 1 4239
+ 4244 234
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4252 89
imp 4236 4253
imp 4254 89
imp 4255 89
imp 252 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
= 169 4228
imp 4265 89
all 4266
imp 4267 89
imp 4268 292
all 4269
all 4270
s 3950
* 4272 5
s 4273
= 336 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 127
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4271 4288
imp 4289 89
imp 4290 89
imp 252 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 1618
imp 4300 89
imp 4301 89
imp 4264 4302
imp 4303 89
imp 4304 89
imp 4227 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4225 4319
imp 4320 89
imp 4220 4321
imp 4322 89
imp 4323 2318
imp 4213 4324
all 4325
spec 2322 112 2512
spec 4326 1 4327
spec 4188 17 4328
mp 2430 4329 2512
mp 4047 4330 2512
refl 17
law 4332
subst 3932 17 2523 4331 4333
subst 3931 2523 17 4334 3924
subst 2522 2524 2518 3929 4335
mp 2519 2512 4336
intro 4337
gen 4338
mp 2432 2514 4339
intro 4340
dne 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
intro 4347
imp 1765 89
= 297 5
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
= 8 234
imp 4355 89
all 4356
imp 4357 89
imp 4354 4358
spec 1316 112 2512
spec 4359 17 4360
mp 4349 4361 2512
* 335 17
* 5 373
= 4363 4364
= 374 301
imp 4366 89
all 4367
imp 4368 89
+ 306 112
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4369 4375
imp 4376 89
imp 4377 89
imp 295 4378
imp 4379 89
imp 4380 89
imp 252 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
spec 1031 127 2512
* 296 112
* 17 335
= 4393 4394
* 376 127
* 112 296
= 4396 4397
imp 403 89
all 4399
spec 1031 17 2512
* 338 234
* 127 376
= 4402 4403
= 69 193
imp 4405 89
all 4406
= 59 0
imp 4408 89
spec 198 59 2512
= 0 59
= 0 1
imp 4412 89
imp 469 4413
spec 189 0 2512
spec 4414 59 4415
= 456 148
imp 4417 89
all 4418
imp 4419 89
imp 469 4420
imp 716 4421
spec 476 5 2512
spec 4422 1 4423
= 374 1513
imp 4425 89
all 4426
imp 4427 89
+ 1518 112
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
imp 4436 89
imp 1510 4437
imp 4438 89
imp 4439 89
imp 252 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 469
spec 1726 375 2512
spec 4449 5 4450
mp 1820 4451 2512
mp 465 4424 4452
= 374 340
imp 4454 89
all 4455
imp 4456 89
+ 345 112
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 334 4466
imp 4467 89
imp 4468 89
imp 252 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 469
spec 1726 112 2512
spec 4478 1 4479
mp 403 4480 2512
mp 469 4453 4481
mp 473 4416 4482
= 1 69
refl 59
law 4485
subst 4484 59 0 2512 4486
mp 4411 4483 4487
intro 4488
mp 4409 4410 4489
* 299 375
* 234 338
= 4491 4492
* 4491 193
* 4492 193
= 4494 4495
* 1043 337
* 4497 193
* 375 299
* 4499 193
= 4498 4500
= 4497 4499
imp 4501 4502
* 1511 298
* 4504 193
= 4505 221
= 4504 5
imp 4506 4507
all 4508
spec 229 4491 2512
spec 4509 4492 4510
spec 4503 1 4511
* 4497 1
* 4499 1
= 4513 4514
* 4497 572
= 4516 1
* 69 375
* 299 4518
* 4492 69
* 572 337
* 1043 4521
= 4522 1
* 299 112
* 1043 127
= 4525 1
* 338 17
* 4527 5
* 4528 234
* 4524 17
* 4530 375
= 4531 1
* 5 3702
* 234 337
* 17 4534
* 5 4535
+ 4533 4536
* 4499 572
= 1 4538
= 4538 1
+ 234 4534
* 5 17
* 4541 4542
* 375 298
+ 375 4544
* 17 112
* 4545 4546
= 4547 1
* 234 4542
* 4534 4542
+ 4549 4550
* 375 4546
* 4544 4546
+ 4552 4553
= 4554 1
+ 4533 4550
* 112 375
* 17 4557
+ 4558 4553
+ 4558 1
= 4559 4560
= 4553 1
* 17 337
* 5 4563
* 234 4564
* 112 298
* 17 4566
* 375 4567
= 4568 1
* 234 4563
* 5 4570
* 375 4566
* 17 4572
= 4573 70
= 4572 1
* 3702 337
* 4557 1
* 375 1
* 112 4578
= 4577 4579
* 3844 1
* 127 59
= 4581 4582
all 4583
spec 86 17 2512
spec 4584 234 4585
spec 4580 337 4586
* 234 17
* 4588 337
* 375 112
* 4590 298
* 1 298
= 4591 4592
* 1 375
= 4578 4594
spec 66 234 2512
spec 4595 17 4596
refl 4589
law 4598
subst 4593 4588 3702 4597 4599
= 1 4591
* 4590 1
* 375 478
= 4602 4603
* 337 5
* 4605 1
* 337 59
= 4606 4607
all 4608
spec 86 234 2512
spec 4609 17 4610
spec 4604 337 4611
subst 4601 4589 4570 4612 4599
subst 4575 4589 4576 4600 4613
subst 4575 4576 4535 4587 4614
refl 4571
law 4616
subst 4574 4570 4535 4615 4617
* 5 234
* 4619 4563
* 17 375
* 4621 1
* 17 4578
= 4622 4623
* 148 1
* 112 59
= 4625 4626
all 4627
spec 86 5 2512
spec 4628 234 4629
spec 4624 4563 4630
* 3864 4563
* 375 17
* 4633 4566
* 1 4566
= 4634 4635
spec 4595 5 4596
refl 4632
law 4638
subst 4636 3864 4619 4637 4639
= 1 4634
* 4633 1
* 375 70
= 4642 4643
spec 4609 5 4610
spec 4644 4563 4645
subst 4641 4632 4565 4646 4639
subst 4569 4632 4620 4640 4647
subst 4569 4620 4571 4631 4648
subst 4569 4571 4536 4618 4649
* 337 4542
* 234 4651
* 298 4546
* 375 4653
= 4654 4578
= 4653 1
* 337 17
* 5 4657
* 298 112
* 17 4659
= 4660 70
* 298 1
= 4662 4592
spec 66 337 2512
spec 4663 17 4664
refl 4658
law 4666
subst 4661 4657 4563 4665 4667
* 5 337
* 4669 17
* 17 298
* 4671 1
* 17 4662
= 4672 4673
spec 4628 337 4629
spec 4674 17 4675
* 4605 17
* 298 17
* 4678 112
= 4679 3679
spec 4663 5 4664
refl 4677
law 4682
subst 4680 4605 4669 4681 4683
= 1 4679
* 4678 1
* 298 70
= 4686 4687
* 327 5
* 4689 1
* 327 59
= 4690 4691
all 4692
spec 86 337 2512
spec 4693 5 4694
spec 4688 17 4695
subst 4685 4677 4651 4696 4683
subst 4656 4677 4670 4684 4697
subst 4656 4670 4658 4676 4698
subst 4656 4658 4564 4668 4699
refl 4652
law 4701
subst 4655 4651 4564 4700 4702
* 4544 1
* 375 4662
= 4704 4705
spec 4609 337 4610
spec 4706 4542 4707
subst 4562 4652 4565 4703 4708
subst 4562 4565 4536 4650 4709
refl 4556
law 4711
subst 4561 4550 4536 4710 4712
+ 1 4553
= 4554 4714
= 4552 1
* 5 4588
* 17 4590
= 4718 70
refl 4717
law 4720
subst 4719 4588 3702 4597 4721
* 4619 17
spec 4624 17 4630
* 3864 17
* 4633 112
= 4726 3679
refl 4725
law 4728
subst 4727 3864 4619 4637 4729
= 1 4726
spec 4644 17 4645
subst 4731 4725 4549 4732 4729
subst 4716 4725 4723 4730 4733
subst 4716 4723 4717 4724 4734
subst 4716 4717 4533 4722 4735
refl 4551
law 4737
subst 4715 4549 4533 4736 4738
subst 4555 4556 4537 4713 4739
* 4545 1
+ 4578 4704
= 4741 4742
+ 337 5
* 4744 1
* 337 1
+ 4746 59
= 4745 4747
all 4748
spec 80 234 2512
spec 4749 4534 4750
spec 4743 4542 4751
subst 4548 4551 4537 4740 4752
* 4541 69
* 4545 572
= 4755 4741
= 478 3679
spec 66 17 2512
spec 4757 5 4758
refl 4754
law 4760
subst 4756 69 4542 4759 4761
* 1 572
= 4538 4763
= 4499 1
+ 51 337
* 234 4766
+ 51 298
* 375 4768
= 4769 1
* 234 51
+ 4771 4534
* 375 51
+ 4773 4544
+ 1 4544
= 4774 4775
spec 53 234 2512
refl 4772
law 4778
subst 4776 4771 234 4777 4779
* 375 456
+ 4773 4578
= 4781 4782
* 337 8
+ 4605 4746
= 4784 4785
all 4786
spec 74 234 2512
spec 4787 51 4788
spec 4783 337 4789
subst 4770 4772 4541 4780 4790
= 4499 4578
= 299 1
+ 298 1
+ 1 298
= 4794 4795
spec 15 337 2512
spec 4796 51 4797
= 1 4087
= 4087 1
+ 337 0
s 4801
+ 298 0
s 4803
= 4804 193
add0 337
law 4806
refl 4802
law 4808
subst 4805 4801 337 4807 4809
addS 337 0
law 4811
subst 4800 4802 338 4810 4812
refl 3946
law 4814
subst 4799 3946 338 4813 4815
subst 4793 3946 4766 4798 4816
refl 4492
law 4818
subst 4792 338 4766 4817 4819
subst 4765 4767 4541 4791 4820
refl 4520
law 4822
subst 4764 4492 4541 4821 4823
subst 4540 4754 4543 4762 4824
subst 4540 4543 4537 4753 4825
subst 4539 4520 4537 4826 4823
+ 4542 4564
* 4828 234
+ 4546 4567
* 4830 375
= 4831 1
* 4542 234
* 4564 234
+ 4833 4834
* 4546 375
* 4567 375
+ 4836 4837
= 4838 1
+ 4533 4834
+ 4558 4837
= 4841 4560
= 4837 1
* 4563 234
* 5 4844
* 4566 375
* 17 4846
= 4847 70
= 4846 1
* 337 234
* 17 4850
* 298 375
* 112 4852
= 4853 478
spec 4663 234 4664
refl 4851
law 4856
subst 4854 4850 4534 4855 4857
* 4566 1
* 112 4662
= 4859 4860
spec 4584 337 4585
spec 4861 234 4862
subst 4849 4851 4535 4858 4863
refl 4845
law 4865
subst 4848 4844 4535 4864 4866
* 4567 1
* 17 4859
= 4868 4869
spec 4628 4563 4629
spec 4870 234 4871
subst 4843 4845 4536 4867 4872
refl 4840
law 4874
subst 4842 4834 4536 4873 4875
+ 1 4837
= 4838 4877
* 4546 1
* 17 478
= 4879 4880
spec 4628 17 4629
spec 4881 234 4882
refl 4835
law 4884
subst 4878 4833 4533 4883 4885
subst 4839 4840 4537 4876 4886
* 4830 1
+ 4879 4868
= 4888 4889
* 112 127
+ 4891 5
* 4892 1
* 4891 1
+ 4894 59
= 4893 4895
all 4896
spec 80 4542 2512
spec 4897 4564 4898
spec 4890 234 4899
subst 4832 4835 4537 4887 4900
= 4531 4594
= 4530 1
+ 17 4563
* 4904 5
+ 112 4566
* 4906 17
= 4907 1
* 4563 5
+ 69 4909
* 4566 17
+ 572 4911
= 4912 1
+ 4542 4909
+ 4546 4911
+ 4546 1
= 4915 4916
= 4911 1
* 17 4669
* 112 4671
= 4920 1
* 4542 337
spec 4881 337 4882
* 69 337
* 572 298
= 4925 4592
refl 4924
law 4927
subst 4926 69 4542 4759 4928
= 1 4925
* 572 1
* 112 70
= 4931 4932
spec 4584 5 4585
spec 4933 337 4934
subst 4930 4924 4919 4935 4928
subst 4921 4924 4922 4929 4936
subst 4921 4922 4564 4923 4937
* 17 4605
* 112 4678
= 4940 478
refl 4939
law 4942
subst 4941 4605 4669 4681 4943
spec 4861 5 4862
subst 4918 4939 4919 4944 4945
subst 4918 4919 4564 4938 4946
refl 4914
law 4948
subst 4917 4909 4564 4947 4949
+ 1 4911
= 4912 4951
refl 4910
law 4953
subst 4952 69 4542 4759 4954
subst 4913 4914 4828 4950 4955
* 4906 1
+ 478 4859
= 4957 4958
+ 127 5
* 4960 1
+ 2606 59
= 4961 4962
all 4963
spec 80 17 2512
spec 4964 4563 4965
spec 4959 5 4966
subst 4908 4910 4828 4956 4967
= 4530 2699
= 4524 1
* 4766 17
* 4768 112
= 4972 1
+ 2563 4657
+ 2783 4659
= 4975 1
+ 17 4657
+ 112 4659
= 4978 113
refl 4977
law 4980
subst 4979 4657 4563 4665 4981
+ 1 4659
= 4975 4983
spec 56 17 2512
refl 4974
law 4986
subst 4984 2563 17 4985 4987
subst 4976 4977 4904 4982 4988
* 4768 1
+ 55 4662
= 4990 4991
spec 2679 337 2680
spec 4992 17 4993
subst 4973 4974 4904 4989 4994
= 4524 3679
refl 4527
law 4997
subst 4996 338 4766 4817 4998
subst 4970 4971 4904 4995 4999
refl 4528
law 5001
subst 4969 4527 4904 5000 5002
subst 4903 4905 4828 4968 5003
refl 4529
law 5005
subst 4902 4528 4828 5004 5006
subst 4532 4829 4537 4901 5007
subst 4532 4537 4520 4827 5008
= 1 4531
* 1511 234
s 5011
+ 5012 1
= 5013 1589
imp 5014 89
all 5015
imp 5016 89
+ 1594 5011
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 1586 5026
imp 5027 89
imp 5028 89
imp 252 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
* 1476 375
s 5038
+ 5039 1
= 5040 1660
imp 5041 89
all 5042
imp 5043 89
+ 1665 5038
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 1657 5053
imp 5054 89
imp 5055 89
imp 252 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
+ 338 127
= 5065 299
+ 1921 1
= 5067 299
imp 5068 89
all 5069
imp 5070 89
= 234 0
imp 5071 5072
+ 299 1
= 5074 1043
imp 5075 89
all 5076
imp 5077 89
+ 1476 112
= 5079 1157
v n17
s 5081
= 169 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 292
all 5087
all 5088
s 1111
s 5090
* 5091 5
s 5092
= 297 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 234
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5089 5107
imp 5108 89
imp 5109 89
imp 252 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
v n16
s 5119
= 169 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 292
all 5125
all 5126
s 3460
* 5128 5
s 5129
= 336 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 127
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
imp 5143 89
imp 5127 5144
imp 5145 89
imp 5146 89
imp 252 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
* 59 327
= 5156 17
imp 5157 89
imp 403 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 5118 5164
imp 5165 89
imp 5166 89
imp 5080 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5078 5181
imp 5182 89
imp 5073 5183
imp 5184 89
+ 1587 1
= 5186 1043
imp 5187 89
all 5188
imp 5189 89
= 375 0
imp 5190 5191
+ 1043 1
= 5193 1511
imp 5194 89
all 5195
imp 5196 89
+ 1157 112
= 5198 1120
v n18
s 5200
= 169 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 292
all 5206
all 5207
s 5120
* 5209 5
s 5210
= 297 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 234
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 89
imp 5208 5225
imp 5226 89
imp 5227 89
imp 252 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
= 336 5093
imp 5237 89
all 5238
imp 5239 89
+ 5098 127
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 89
imp 5089 5249
imp 5250 89
imp 5251 89
imp 252 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
* 59 253
= 5261 17
imp 5262 89
imp 403 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
imp 5268 89
imp 5236 5269
imp 5270 89
imp 5271 89
imp 5199 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5197 5286
imp 5287 89
imp 5192 5288
imp 5289 89
+ 299 234
= 5291 1043
* 1157 337
s 5293
+ 5294 1
= 5295 3470
imp 5296 89
all 5297
imp 5298 89
+ 3475 5293
= 17 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 89
imp 3467 5308
imp 5309 89
imp 5310 89
imp 252 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
* 4524 1
* 5320 375
= 5321 4525
imp 4389 5322
imp 5064 5323
imp 5319 5324
imp 5292 5325
imp 5290 5326
+ 1658 1
= 5328 1511
imp 5329 89
all 5330
imp 5331 89
= 337 0
imp 5332 5333
+ 1511 1
= 5335 1476
imp 5336 89
all 5337
imp 5338 89
+ 1120 112
= 5340 3460
v n19
s 5342
= 169 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 292
all 5348
all 5349
s 5082
* 5351 5
s 5352
= 297 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 234
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 89
imp 5350 5367
imp 5368 89
imp 5369 89
imp 252 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
= 336 5211
imp 5379 89
all 5380
imp 5381 89
+ 5216 127
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
imp 5390 89
imp 5208 5391
imp 5392 89
imp 5393 89
imp 252 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
* 59 1035
= 5403 17
imp 5404 89
imp 403 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 5378 5411
imp 5412 89
imp 5413 89
imp 5341 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5339 5428
imp 5429 89
imp 5334 5430
imp 5431 89
+ 1043 375
= 5433 1511
= 169 5090
imp 5435 89
all 5436
imp 5437 89
imp 5438 292
all 5439
all 5440
* 1120 298
s 5442
+ 5443 1
s 1120
* 5445 5
s 5446
= 5444 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 5442
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5441 5461
imp 5462 89
imp 5463 89
imp 252 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
= 374 1045
imp 5473 89
all 5474
imp 5475 89
+ 1050 112
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5476 5482
imp 5483 89
imp 5484 89
imp 1042 5485
imp 5486 89
imp 5487 89
imp 252 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
* 59 337
= 5497 5011
imp 5496 5498
imp 3495 5499
imp 5472 5500
imp 5434 5501
imp 5432 5502
all 5503
+ 3468 1
= 5505 1476
imp 5506 89
all 5507
imp 5508 89
= 298 0
imp 5509 5510
+ 1476 1
= 5512 1157
imp 5513 89
all 5514
imp 5515 89
+ 3460 112
= 5517 5090
v n20
s 5519
= 169 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 292
all 5525
all 5526
s 5201
* 5528 5
s 5529
= 297 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 234
= 17 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
imp 5543 89
imp 5527 5544
imp 5545 89
imp 5546 89
imp 252 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
= 336 5353
imp 5556 89
all 5557
imp 5558 89
+ 5358 127
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 89
imp 5350 5568
imp 5569 89
imp 5570 89
imp 252 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
* 59 1156
= 5580 17
imp 5581 89
imp 403 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 89
imp 5555 5588
imp 5589 89
imp 5590 89
imp 5518 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5516 5605
imp 5606 89
imp 5511 5607
imp 5608 89
+ 1511 337
= 5610 1476
= 297 5130
imp 5612 89
all 5613
imp 5614 89
+ 5135 234
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 5127 5624
imp 5625 89
imp 5626 89
imp 252 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 336 5447
imp 5636 89
all 5637
imp 5638 89
+ 5452 127
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5647 89
imp 5441 5648
imp 5649 89
imp 5650 89
imp 252 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 4448 1186
imp 5659 5660
imp 5635 5661
imp 5611 5662
imp 5609 5663
all 5664
all 5665
+ 5445 1
= 5667 1157
imp 5668 89
all 5669
imp 5670 89
= 327 0
imp 5671 5672
+ 1157 1
= 5674 1120
imp 5675 89
all 5676
imp 5677 89
+ 5090 112
= 5679 5120
v n21
s 5681
= 169 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 292
all 5687
all 5688
s 5343
* 5690 5
s 5691
= 297 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 234
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 89
imp 5689 5706
imp 5707 89
imp 5708 89
imp 252 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
= 336 5530
imp 5718 89
all 5719
imp 5720 89
+ 5535 127
= 17 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 89
imp 5527 5730
imp 5731 89
imp 5732 89
imp 252 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
* 59 1119
= 5742 17
imp 5743 89
imp 403 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 89
imp 5717 5750
imp 5751 89
imp 5752 89
imp 5680 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5678 5767
imp 5768 89
imp 5673 5769
imp 5770 89
imp 403 5157
imp 5155 5772
imp 5118 5773
imp 5080 5774
imp 5771 5775
all 5776
all 5777
all 5778
+ 5128 1
= 5780 1120
imp 5781 89
all 5782
imp 5783 89
imp 5784 1102
+ 1120 1
= 5786 3460
imp 5787 89
all 5788
imp 5789 89
+ 5120 112
= 5791 5082
v n22
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 292
all 5799
all 5800
s 5520
* 5802 5
s 5803
= 297 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 234
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 89
imp 5801 5818
imp 5819 89
imp 5820 89
imp 252 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
= 336 5692
imp 5830 89
all 5831
imp 5832 89
+ 5697 127
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 5689 5842
imp 5843 89
imp 5844 89
imp 252 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 1190
imp 5854 89
imp 5855 89
imp 5829 5856
imp 5857 89
imp 5858 89
imp 5792 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5790 5873
imp 5874 89
imp 5785 5875
imp 5876 89
imp 5260 1443
imp 5236 5878
imp 5199 5879
imp 5877 5880
all 5881
all 5882
all 5883
all 5884
+ 5091 1
= 5886 375
imp 5887 89
all 5888
imp 5889 89
imp 5890 1102
= 1104 5090
imp 5892 89
all 5893
imp 5894 89
= 1109 5201
v n23
s 5897
= 169 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 292
all 5903
all 5904
s 5682
* 5906 5
s 5907
= 297 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 234
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
imp 5921 89
imp 5905 5922
imp 5923 89
imp 5924 89
imp 252 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 1193
imp 5934 89
imp 5935 89
imp 5896 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5895 5950
imp 5951 89
imp 5891 5952
imp 5953 89
= 1033 3460
imp 5378 1444
imp 5955 5956
imp 5954 5957
all 5958
all 5959
all 5960
all 5961
all 5962
spec 1453 299 2512
spec 5963 338 5964
spec 5885 234 5965
spec 5779 127 5966
spec 5666 4524 5967
spec 5504 4527 5968
spec 5327 5 5969
mp 5185 5970 2512
= 5291 1
+ 337 127
s 5973
+ 298 234
s 5975
= 5976 193
refl 5974
law 5978
subst 5977 5973 298 2512 5979
+ 127 337
+ 51 5981
= 1 5976
= 5976 1
+ 5981 51
+ 234 298
+ 5986 51
= 5987 1
+ 127 4766
+ 234 456
+ 51 2723
= 5990 5991
+ 375 8
+ 5 1104
= 5993 5994
all 5995
spec 34 127 2512
spec 5996 51 5997
spec 5992 337 5998
+ 127 3946
+ 234 4087
= 6001 2723
refl 6000
law 6003
subst 6002 3946 4766 4798 6004
+ 5986 1
+ 234 4794
= 6006 6007
+ 375 5
+ 6009 1
= 6010 5993
all 6011
spec 23 127 2512
spec 6012 337 6013
spec 6008 51 6014
subst 5988 6000 5989 6005 6015
subst 5988 5989 5982 5999 6016
s 5981
= 1 5987
+ 5981 0
s 6020
+ 5986 0
s 6022
= 6023 193
add0 5981
law 6025
refl 6021
law 6027
subst 6024 6020 5981 6026 6028
addS 5981 0
law 6030
subst 5988 6021 6018 6029 6031
refl 5985
law 6033
subst 6019 5985 6018 6032 6034
spec 4796 127 4797
subst 5977 5973 5981 6036 5979
subst 5984 6018 5985 6035 6037
subst 5984 5985 5982 6017 6038
subst 5983 5974 5982 6039 5979
+ 4766 127
+ 4768 234
= 6042 1
+ 51 5973
+ 51 5975
= 6045 456
refl 6044
law 6047
subst 6046 5973 5981 6036 6048
+ 4768 1
+ 51 4794
= 6050 6051
spec 2759 337 2760
spec 6052 127 6053
subst 6043 6044 5982 6049 6054
+ 1 234
= 5291 6056
refl 5065
law 6058
subst 6057 338 4766 4817 6059
subst 5972 6041 5982 6055 6060
subst 5972 5982 5974 6040 6061
subst 5972 5974 299 5980 6062
mp 5066 5971 6063
= 3417 1478
imp 6065 89
all 6066
imp 6067 89
+ 1483 375
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6068 6074
imp 6075 89
imp 6076 89
imp 1475 6077
imp 6078 89
imp 6079 89
imp 252 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
= 374 1159
imp 6089 89
all 6090
imp 6091 89
+ 1164 112
= 17 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
imp 6100 89
imp 1155 6101
imp 6102 89
imp 6103 89
imp 252 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
* 1157 112
s 6113
+ 6114 1
= 6115 3470
imp 6116 89
all 6117
imp 6118 89
+ 3475 6113
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 3467 6128
imp 6129 89
imp 6130 89
imp 252 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6112 6139
spec 1027 298 2512
spec 6140 112 6141
mp 6088 6142 2512
mp 5064 6064 6143
= 374 1478
imp 6145 89
all 6146
imp 6147 89
+ 1483 112
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 89
imp 1475 6157
imp 6158 89
imp 6159 89
imp 252 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
* 1476 112
s 6169
+ 6170 1
= 6171 1660
imp 6172 89
all 6173
imp 6174 89
+ 1665 6169
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 89
imp 1657 6184
imp 6185 89
imp 6186 89
imp 252 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6168 6195
spec 1027 337 2512
spec 6196 17 6197
mp 1796 6198 2512
mp 5037 6144 6199
mp 365 6200 2512
subst 5010 4529 4524 6201 5006
subst 4526 4529 4520 5009 6202
* 1043 1
= 4522 6204
= 5973 298
= 5193 298
imp 6207 89
all 6208
imp 6209 89
imp 6210 5191
= 4794 327
imp 6212 89
all 6213
imp 6214 89
+ 1035 112
= 6216 1156
= 169 5081
imp 6218 89
all 6219
imp 6220 89
imp 6221 292
all 6222
all 6223
* 5090 5
s 6225
= 297 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 234
= 17 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 89
imp 6224 6240
imp 6241 89
imp 6242 89
imp 252 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
= 169 5119
imp 6252 89
all 6253
imp 6254 89
imp 6255 292
all 6256
all 6257
* 3460 5
s 6259
= 336 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 127
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
imp 6273 89
imp 6258 6274
imp 6275 89
imp 6276 89
imp 252 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 5266
imp 6286 89
imp 6287 89
imp 6251 6288
imp 6289 89
imp 6290 89
imp 6217 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6215 6305
imp 6306 89
imp 6211 6307
imp 6308 89
= 5335 327
imp 6310 89
all 6311
imp 6312 89
imp 6313 5333
+ 327 1
= 6315 253
imp 6316 89
all 6317
imp 6318 89
+ 1156 112
= 6320 1119
= 169 5200
imp 6322 89
all 6323
imp 6324 89
imp 6325 292
all 6326
all 6327
* 5120 5
s 6329
= 297 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 234
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 89
imp 6328 6344
imp 6345 89
imp 6346 89
imp 252 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
= 336 6226
imp 6356 89
all 6357
imp 6358 89
+ 6231 127
= 17 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6359 6365
imp 6366 89
imp 6367 89
imp 6224 6368
imp 6369 89
imp 6370 89
imp 252 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 5408
imp 6380 89
imp 6381 89
imp 6355 6382
imp 6383 89
imp 6384 89
imp 6321 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6319 6399
imp 6400 89
imp 6314 6401
imp 6402 89
= 5975 327
= 1097 1159
imp 6405 89
all 6406
imp 6407 89
+ 1164 337
= 17 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 1155 6417
imp 6418 89
imp 6419 89
imp 252 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
* 478 337
= 6429 127
imp 4389 6430
imp 6088 6431
imp 6428 6432
imp 6404 6433
imp 6403 6434
= 5512 253
imp 6436 89
all 6437
imp 6438 89
imp 6439 5510
+ 253 1
= 6441 1035
imp 6442 89
all 6443
imp 6444 89
+ 1119 112
= 6446 1148
= 169 5342
imp 6448 89
all 6449
imp 6450 89
imp 6451 292
all 6452
all 6453
* 5082 5
s 6455
= 297 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 234
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
imp 6469 89
imp 6454 6470
imp 6471 89
imp 6472 89
imp 252 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
= 336 6330
imp 6482 89
all 6483
imp 6484 89
+ 6335 127
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6485 6491
imp 6492 89
imp 6493 89
imp 6328 6494
imp 6495 89
imp 6496 89
imp 252 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 5585
imp 6506 89
imp 6507 89
imp 6481 6508
imp 6509 89
imp 6510 89
imp 6447 6511
imp 6512 89
imp 6513 89
all 6514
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
imp 6445 6525
imp 6526 89
imp 6440 6527
imp 6528 89
+ 327 375
= 6530 253
= 5074 1122
imp 6532 89
all 6533
imp 6534 89
+ 1127 298
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 1118 6544
imp 6545 89
imp 6546 89
imp 252 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
= 1185 234
imp 5496 6556
imp 1184 6557
imp 6555 6558
imp 6531 6559
imp 6529 6560
all 6561
= 5674 1035
imp 6563 89
all 6564
imp 6565 89
imp 6566 5672
+ 1035 1
= 6568 1156
imp 6569 89
all 6570
imp 6571 89
+ 1148 112
= 6573 1111
= 169 5519
imp 6575 89
all 6576
imp 6577 89
imp 6578 292
all 6579
all 6580
* 5201 5
s 6582
= 297 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 234
= 17 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
imp 6596 89
imp 6581 6597
imp 6598 89
imp 6599 89
imp 252 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
= 336 6456
imp 6609 89
all 6610
imp 6611 89
+ 6461 127
= 17 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 6620 89
imp 6454 6621
imp 6622 89
imp 6623 89
imp 252 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 5747
imp 6633 89
imp 6634 89
imp 6608 6635
imp 6636 89
imp 6637 89
imp 6574 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6572 6652
imp 6653 89
imp 6567 6654
imp 6655 89
+ 253 337
= 6657 1035
= 297 6260
imp 6659 89
all 6660
imp 6661 89
+ 6265 234
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 89
imp 6258 6671
imp 6672 89
imp 6673 89
imp 252 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
= 336 1122
imp 6683 89
all 6684
imp 6685 89
+ 1127 127
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
imp 6694 89
imp 1118 6695
imp 6696 89
imp 6697 89
imp 252 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 4448 5157
imp 6706 6707
imp 6682 6708
imp 6658 6709
imp 6656 6710
all 6711
all 6712
= 5786 1156
imp 6714 89
all 6715
imp 6716 89
= 253 0
imp 6717 6718
+ 1156 1
= 6720 1119
imp 6721 89
all 6722
imp 6723 89
+ 1111 112
= 6725 5119
= 169 5681
imp 6727 89
all 6728
imp 6729 89
imp 6730 292
all 6731
all 6732
* 5343 5
s 6734
= 297 6735
imp 6736 89
all 6737
imp 6738 89
* 1 6735
+ 6740 234
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6739 6746
imp 6747 89
imp 6748 89
imp 6733 6749
imp 6750 89
imp 6751 89
imp 252 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
= 336 6583
imp 6761 89
all 6762
imp 6763 89
+ 6588 127
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 6581 6773
imp 6774 89
imp 6775 89
imp 252 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
* 59 1148
= 6785 17
imp 6786 89
imp 403 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 6792 89
imp 6760 6793
imp 6794 89
imp 6795 89
imp 6726 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6724 6810
imp 6811 89
imp 6719 6812
imp 6813 89
imp 403 5262
imp 6285 6815
imp 6251 6816
imp 6217 6817
imp 6814 6818
all 6819
all 6820
all 6821
+ 3460 1
= 6823 1119
imp 6824 89
all 6825
imp 6826 89
imp 6827 1102
+ 1119 1
= 6829 1148
imp 6830 89
all 6831
imp 6832 89
+ 5119 112
= 6834 5081
= 169 5793
imp 6836 89
all 6837
imp 6838 89
imp 6839 292
all 6840
all 6841
* 5520 5
s 6843
= 297 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 234
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 89
imp 6842 6858
imp 6859 89
imp 6860 89
imp 252 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
= 336 6735
imp 6870 89
all 6871
imp 6872 89
+ 6740 127
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 89
imp 6733 6882
imp 6883 89
imp 6884 89
imp 252 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 1190
imp 6894 89
imp 6895 89
imp 6869 6896
imp 6897 89
imp 6898 89
imp 6835 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6833 6913
imp 6914 89
imp 6828 6915
imp 6916 89
imp 6379 1443
imp 6355 6918
imp 6321 6919
imp 6917 6920
all 6921
all 6922
all 6923
all 6924
+ 5090 1
= 6926 375
imp 6927 89
all 6928
imp 6929 89
imp 6930 1102
= 1104 1111
imp 6932 89
all 6933
imp 6934 89
= 1109 5200
= 169 5897
imp 6937 89
all 6938
imp 6939 89
imp 6940 292
all 6941
all 6942
* 5682 5
s 6944
= 297 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 234
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
imp 6958 89
imp 6943 6959
imp 6960 89
imp 6961 89
imp 252 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 1193
imp 6971 89
imp 6972 89
imp 6936 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6935 6987
imp 6988 89
imp 6931 6989
imp 6990 89
= 1033 1148
imp 6481 1444
imp 6992 6993
imp 6991 6994
all 6995
all 6996
all 6997
all 6998
all 6999
spec 1453 298 2512
spec 7000 337 7001
spec 6925 375 7002
spec 6822 127 7003
spec 6713 112 7004
spec 6562 17 7005
spec 6435 5 7006
mp 6309 7007 2512
mp 6206 7008 2512
mp 6088 7009 2512
mp 1796 7010 2512
mp 365 7011 2512
refl 4519
law 7013
subst 6205 4518 112 7012 7014
subst 4523 4524 4520 6203 7015
* 5 4621
* 17 4544
* 5 7018
+ 7017 7019
= 1 4522
* 4768 7017
+ 51 327
* 112 337
* 17 7024
* 7023 7025
= 7026 1
* 51 7017
* 298 7017
+ 7028 7029
* 51 7025
* 327 7025
+ 7031 7032
= 7033 1
+ 7017 7029
+ 7025 7032
+ 7025 1
= 7036 7037
= 7032 1
* 298 4621
* 5 7040
* 327 7024
* 17 7042
= 7043 70
= 7042 1
* 17 4852
* 327 337
* 112 7047
= 7048 478
* 327 1
* 1 327
= 7050 7051
spec 66 298 2512
spec 7052 375 7053
refl 7046
law 7055
subst 7049 4852 4544 7054 7056
* 4671 375
* 112 327
* 7059 1
* 112 7050
= 7060 7061
spec 4584 298 4585
spec 7062 375 7063
* 4678 375
* 327 112
* 7066 337
* 1 337
= 7067 7068
spec 7052 17 7053
refl 7065
law 7071
subst 7069 4678 4671 7070 7072
= 1 7067
* 7066 1
* 327 478
= 7075 7076
* 253 5
* 7078 1
* 253 59
= 7079 7080
all 7081
spec 86 298 2512
spec 7082 17 7083
spec 7077 375 7084
subst 7074 7065 7040 7085 7072
subst 7045 7065 7058 7073 7086
subst 7045 7058 7046 7064 7087
subst 7045 7046 7018 7057 7088
refl 7041
law 7090
subst 7044 7040 7018 7089 7091
* 5 298
* 7093 4621
* 17 327
* 7095 1
* 17 7050
= 7096 7097
spec 4628 298 4629
spec 7098 4621 7099
* 298 5
* 7101 4621
* 327 17
* 7103 7024
* 1 7024
= 7104 7105
spec 7052 5 7053
refl 7102
law 7108
subst 7106 7101 7093 7107 7109
= 1 7104
* 7103 1
* 327 70
= 7112 7113
spec 7082 5 7083
spec 7114 4621 7115
subst 7111 7102 7029 7116 7109
subst 7039 7102 7094 7110 7117
subst 7039 7094 7041 7100 7118
subst 7039 7041 7019 7092 7119
refl 7035
law 7121
subst 7038 7029 7019 7120 7122
+ 1 7032
= 7033 7124
spec 56 7017 2512
refl 7030
law 7127
subst 7125 7028 7017 7126 7128
subst 7034 7035 7020 7123 7129
* 7023 1
+ 55 7050
= 7131 7132
spec 2679 298 2680
spec 7133 7017 7134
subst 7027 7030 7020 7130 7135
* 4768 4518
* 7023 4521
= 7138 7131
= 4521 1
* 4542 375
spec 4881 375 4882
= 4521 7068
refl 4518
law 7144
subst 7143 69 4542 4759 7145
subst 7140 7141 7017 7142 7146
refl 7137
law 7148
subst 7139 4518 7017 7147 7149
* 1 4521
= 4522 7151
= 1043 1
+ 1 327
= 6315 7154
spec 15 298 2512
spec 7155 51 7156
= 1 2228
= 2228 1
+ 327 0
s 7160
= 7161 193
add0 298
law 7163
refl 4804
law 7165
subst 7162 4803 298 7164 7166
addS 298 0
law 7168
subst 7159 4804 299 7167 7169
refl 4087
law 7171
subst 7158 4087 299 7170 7172
subst 7153 4087 4768 7157 7173
subst 7152 299 4768 7174 7014
subst 4523 7137 7022 7150 7175
subst 4523 7022 7020 7136 7176
subst 7021 4519 7020 7177 7014
* 4545 4542
* 337 327
+ 337 7180
* 7181 4546
= 7182 1
* 375 4542
* 4544 4542
+ 7184 7185
* 337 4546
* 7180 4546
+ 7187 7188
= 7189 1
+ 7017 7185
+ 7025 7188
= 7192 7037
= 7188 1
* 5 4671
* 375 7195
* 17 7059
* 337 7197
= 7198 1
* 375 4671
* 5 7200
* 337 7059
* 17 7202
= 7203 70
= 7202 1
* 4621 298
* 7024 1
* 112 4746
= 7207 7208
spec 4584 375 4585
spec 7209 298 7210
* 4633 298
* 337 112
* 7213 327
= 7214 7051
= 4746 7068
spec 66 375 2512
spec 7216 17 7217
refl 7212
law 7219
subst 7215 4633 4621 7218 7220
= 1 7214
* 7213 1
* 337 478
= 7223 7224
* 7101 1
* 298 59
= 7226 7227
all 7228
spec 86 375 2512
spec 7229 17 7230
spec 7225 298 7231
subst 7222 7212 7200 7232 7220
subst 7205 7212 7206 7221 7233
subst 7205 7206 7018 7211 7234
refl 7201
law 7236
subst 7204 7200 7018 7235 7237
* 5 375
* 7239 4671
* 4563 1
* 17 4746
= 7241 7242
spec 4628 375 4629
spec 7243 4671 7244
* 375 5
* 7246 4671
* 4657 7059
* 1 7059
= 7248 7249
spec 7216 5 7217
refl 7247
law 7252
subst 7250 7246 7239 7251 7253
= 1 7248
* 4657 1
* 337 70
= 7256 7257
spec 7229 5 7230
spec 7258 4671 7259
subst 7255 7247 7196 7260 7253
subst 7199 7247 7240 7254 7261
subst 7199 7240 7201 7245 7262
subst 7199 7201 7019 7238 7263
* 298 4542
* 375 7265
* 327 4546
* 337 7267
= 7268 4746
= 7267 1
* 5 4678
* 17 7066
= 7272 70
refl 7271
law 7274
subst 7273 4678 4671 7070 7275
* 7093 17
spec 7098 17 7099
* 7101 17
* 7103 112
= 7280 3679
refl 7279
law 7282
subst 7281 7101 7093 7107 7283
= 1 7280
spec 7114 17 7115
subst 7285 7279 7265 7286 7283
subst 7270 7279 7277 7284 7287
subst 7270 7277 7271 7278 7288
subst 7270 7271 7195 7276 7289
refl 7266
law 7291
subst 7269 7265 7195 7290 7292
* 7180 1
* 337 7050
= 7294 7295
spec 7229 298 7230
spec 7296 4542 7297
subst 7194 7266 7196 7293 7298
subst 7194 7196 7019 7264 7299
refl 7191
law 7301
subst 7193 7185 7019 7300 7302
+ 1 7188
= 7189 7304
= 7187 1
* 5 4633
* 17 7213
= 7308 70
refl 7307
law 7310
subst 7309 4633 4621 7218 7311
* 7239 17
spec 7243 17 7244
* 7246 17
* 4657 112
= 7316 3679
refl 7315
law 7318
subst 7317 7246 7239 7251 7319
= 1 7316
spec 7258 17 7259
subst 7321 7315 7184 7322 7319
subst 7306 7315 7313 7320 7323
subst 7306 7313 7307 7314 7324
subst 7306 7307 7017 7312 7325
refl 7186
law 7327
subst 7305 7184 7017 7326 7328
subst 7190 7191 7020 7303 7329
* 7181 1
+ 4746 7294
= 7331 7332
+ 298 5
* 7334 1
+ 4662 59
= 7335 7336
all 7337
spec 80 375 2512
spec 7338 4544 7339
spec 7333 4542 7340
subst 7183 7186 7020 7330 7341
* 4545 69
* 7181 572
= 7344 7331
refl 7343
law 7346
subst 7345 69 4542 4759 7347
= 4516 4763
= 4497 1
* 4768 375
* 7023 337
= 7352 1
* 51 375
+ 7354 4852
* 51 337
+ 7356 7047
= 7357 1
+ 375 4852
+ 337 7047
+ 337 1
= 7360 7361
refl 7359
law 7363
subst 7362 4852 4544 7054 7364
+ 1 7047
= 7357 7366
spec 56 375 2512
refl 7355
law 7369
subst 7367 7354 375 7368 7370
subst 7358 7359 4545 7365 7371
spec 7133 375 7134
subst 7353 7355 4545 7372 7373
= 4497 7068
refl 4491
law 7376
subst 7375 299 4768 7174 7377
subst 7350 7351 4545 7374 7378
* 4491 69
refl 7380
law 7381
subst 7349 4491 4545 7379 7382
subst 4517 7343 7179 7348 7383
subst 4517 7179 7020 7342 7384
subst 4517 7020 4519 7178 7385
subst 4517 4519 4520 7016 7386
subst 4515 69 193 2512 7387
mp 4496 4512 7388
mp 4493 2512 7389
intro 7390
gen 7391
mp 4407 4490 7392
intro 7393
dne 7394
mp 4404 2512 7395
intro 7396
gen 7397
mp 4400 4401 7398
intro 7399
dne 7400
mp 4398 2512 7401
intro 7402
gen 7403
mp 4391 4392 7404
intro 7405
dne 7406
mp 4395 2512 7407
intro 7408
gen 7409
mp 4391 4392 7410
intro 7411
dne 7412
mp 4365 2512 7413
intro 7414
gen 7415
mp 1769 4362 7416
intro 7417
dne 7418
mp 2348 2512 7419
intro 7420
= 789 4364
= 1 17
imp 1460 191
imp 1538 1618
imp 7425 89
imp 7426 89
imp 1503 7427
imp 7428 89
imp 7429 89
imp 1468 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 1466 7444
imp 7445 89
imp 7424 7446
imp 7447 89
imp 7448 191
imp 1460 7449
= 3417 17
imp 7451 89
all 7452
imp 7453 89
imp 7454 191
= 25 375
imp 7456 89
all 7457
imp 7458 89
= 1033 327
= 297 1159
imp 7461 89
all 7462
imp 7463 89
+ 1164 234
= 17 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
imp 7472 89
imp 1155 7473
imp 7474 89
imp 7475 89
imp 252 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 1735
imp 7485 89
imp 7486 89
imp 7460 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7459 7501
imp 7502 89
imp 7455 7503
imp 7504 89
imp 7505 191
imp 7454 7506
all 7507
spec 1760 112 2512
spec 7508 17 7509
spec 7450 5 7510
mp 1765 7511 2512
mp 1844 7512 2512
refl 5
law 7514
subst 7423 5 0 7513 7515
* 335 0
= 7517 2527
= 1 5
imp 1648 191
imp 1685 1621
imp 7521 89
imp 7522 89
imp 1650 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 785 7537
imp 7538 89
imp 7520 7539
imp 7540 89
imp 7541 191
imp 1648 7542
s 376
+ 7544 1
= 7545 17
imp 7546 89
all 7547
imp 7548 89
imp 7549 191
= 25 376
imp 7551 89
all 7552
imp 7553 89
= 1033 1043
= 297 3470
imp 7556 89
all 7557
imp 7558 89
+ 3475 234
= 17 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7559 7565
imp 7566 89
imp 7567 89
imp 3467 7568
imp 7569 89
imp 7570 89
imp 252 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 1735
imp 7580 89
imp 7581 89
imp 7555 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7554 7596
imp 7597 89
imp 7550 7598
imp 7599 89
imp 7600 191
imp 7549 7601
all 7602
spec 1760 373 2512
spec 7603 168 7604
spec 7543 1 7605
= 1644 6
imp 7607 89
all 7608
imp 7609 89
imp 4353 7610
spec 175 373 2512
spec 7611 17 7612
mp 1765 7613 2512
mp 1977 7606 7614
mp 2345 7615 2512
refl 1
law 7617
subst 7519 1 0 7616 7618
= 7517 1
* 0 168
* 0 373
= 1 7622
= 7622 1
+ 51 17
* 0 7625
spec 49 7625 2512
= 7622 48
= 373 1
+ 17 51
+ 1 112
= 113 7631
spec 15 17 2512
spec 7632 51 7633
= 1 2201
= 2201 1
+ 17 0
s 7637
= 3792 193
add0 17
law 7640
refl 7638
law 7642
subst 7639 7637 17 7641 7643
addS 17 0
law 7645
subst 7636 7638 168 7644 7646
refl 7630
law 7648
subst 7635 7630 168 7647 7649
subst 7629 7630 7625 7634 7650
refl 7621
law 7652
subst 7628 168 7625 7651 7653
subst 7624 7626 0 7627 7654
subst 7623 7621 0 7655 7653
* 2851 0
mul0 2851
law 7658
* 1 0
= 7517 7660
* 373 0
refl 7662
law 7663
subst 7661 373 2851 3807 7664
subst 7620 7657 0 7659 7665
subst 7620 0 7621 7656 7666
subst 7518 0 1 7619 7667
subst 7422 0 5 7516 7668
mp 2348 2512 7669
intro 7670
mp 4349 7421 7671
intro 7672
dne 7673
intro 7674
intro 7675
gen 7676
gen 7677
gen 7678
gen 7679
mp 2354 4348 7680
intro 7681
= 1 2510
= 2510 1
* 2702 17
= 7685 1
+ 2563 2563
= 7687 1
+ 17 2563
= 7689 25
refl 3881
law 7691
subst 7690 238 5 2667 7692
+ 1 2563
= 7687 7694
refl 3878
law 7696
subst 7695 238 5 2667 7697
subst 7688 3881 3823 7693 7698
spec 2839 5 2840
subst 7686 3878 3823 7699 7700
= 2510 2699
refl 2317
law 7703
subst 7702 236 2702 2891 7704
subst 7684 3909 3823 7701 7705
subst 7683 2317 3823 7706 7704
= 2125 112
imp 7708 89
all 7709
imp 7710 89
imp 7711 1461
= 113 2123
imp 7713 89
all 7714
imp 7715 89
= 1771 2136
imp 2176 1823
imp 7718 89
imp 7719 89
imp 7717 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7716 7734
imp 7735 89
imp 7712 7736
imp 7737 89
s 2124
+ 7739 1
= 7740 373
imp 7741 89
all 7742
imp 7743 89
imp 7744 191
= 374 2124
imp 7746 89
all 7747
imp 7748 89
= 1912 3410
= 169 2458
imp 7751 89
all 7752
imp 7753 89
imp 7754 292
all 7755
all 7756
s 2149
* 7758 5
s 7759
= 297 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 234
= 17 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7773 89
imp 7757 7774
imp 7775 89
imp 7776 89
imp 252 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 1951
imp 7786 89
imp 7787 89
imp 7750 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7749 7802
imp 7803 89
imp 7745 7804
imp 7805 89
s 2357
+ 7807 1
= 7808 335
imp 7809 89
all 7810
imp 7811 89
imp 7812 1461
= 336 2357
imp 7814 89
all 7815
imp 7816 89
= 1578 3593
= 169 3432
imp 7819 89
all 7820
imp 7821 89
imp 7822 292
all 7823
all 7824
s 2382
* 7826 5
s 7827
= 297 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 234
= 17 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7841 89
imp 7825 7842
imp 7843 89
imp 7844 89
imp 252 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 1614 1544
imp 7854 89
imp 7855 89
imp 7853 7856
imp 7857 89
imp 7858 89
imp 7818 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7817 7873
imp 7874 89
imp 7813 7875
imp 7876 89
= 2358 127
imp 7878 89
all 7879
imp 7880 89
imp 7881 2043
= 128 2356
imp 7883 89
all 7884
imp 7885 89
= 1467 2369
imp 1538 2050
imp 7888 89
imp 7889 89
imp 2409 7890
imp 7891 89
imp 7892 89
imp 7887 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7886 7907
imp 7908 89
imp 7882 7909
imp 7910 89
= 5 25
imp 2430 7912
imp 7911 7913
imp 7877 7914
s 2435
+ 7916 1
= 7917 296
imp 7918 89
all 7919
imp 7920 89
imp 7921 2043
= 297 2435
imp 7923 89
all 7924
imp 7925 89
s 2447
= 3286 7927
= 169 3613
imp 7929 89
all 7930
imp 7931 89
imp 7932 292
all 7933
all 7934
s 2458
* 7936 5
s 7937
= 297 7938
imp 7939 89
all 7940
imp 7941 89
* 1 7938
+ 7943 234
= 17 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7942 7949
imp 7950 89
imp 7951 89
imp 7935 7952
imp 7953 89
imp 7954 89
imp 252 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 3311 2050
imp 7964 89
imp 7965 89
imp 7963 7966
imp 7967 89
imp 7968 89
imp 7928 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7926 7983
imp 7984 89
imp 7922 7985
imp 7986 89
= 2436 234
imp 7988 89
all 7989
imp 7990 89
imp 7991 1461
= 2723 2434
imp 7993 89
all 7994
imp 7995 89
= 3193 2447
imp 3252 1544
imp 7998 89
imp 7999 89
imp 2485 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 7996 8017
imp 8018 89
imp 7992 8019
imp 8020 89
imp 3335 2075
imp 8021 8022
imp 7987 8023
all 8024
s 3410
+ 8026 1
= 8027 376
imp 8028 89
all 8029
imp 8030 89
imp 8031 2043
= 3417 3410
imp 8033 89
all 8034
imp 8035 89
= 3422 2149
s 3424
= 169 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 292
all 8043
all 8044
s 3432
* 8046 5
s 8047
= 297 8048
imp 8049 89
all 8050
imp 8051 89
* 1 8048
+ 8053 234
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
imp 8061 89
imp 8045 8062
imp 8063 89
imp 8064 89
imp 252 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 3495 2050
imp 8074 89
imp 8075 89
imp 8073 8076
imp 8077 89
imp 8078 89
imp 8037 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8036 8093
imp 8094 89
imp 8032 8095
imp 8096 89
= 3411 375
imp 8098 89
all 8099
imp 8100 89
imp 8101 1461
= 1104 2136
imp 8103 89
all 8104
imp 8105 89
= 1109 2148
imp 3459 3388
imp 8108 89
imp 8109 89
imp 8107 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8106 8124
imp 8125 89
imp 8102 8126
imp 8127 89
imp 3519 2075
imp 8128 8129
imp 8097 8130
all 8131
all 8132
s 3593
+ 8134 1
= 8135 335
imp 8136 89
all 8137
imp 8138 89
imp 8139 2043
= 336 3593
imp 8141 89
all 8142
imp 8143 89
= 1578 2382
s 3605
= 169 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 292
all 8151
all 8152
s 3613
* 8154 5
s 8155
= 297 8156
imp 8157 89
all 8158
imp 8159 89
* 1 8156
+ 8161 234
= 17 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8160 8167
imp 8168 89
imp 8169 89
imp 8153 8170
imp 8171 89
imp 8172 89
imp 252 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 2053
imp 8182 89
imp 8183 89
imp 8145 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8144 8198
imp 8199 89
imp 8140 8200
imp 8201 89
= 3594 127
imp 8203 89
all 8204
imp 8205 89
imp 8206 1461
= 128 2369
imp 8208 89
all 8209
imp 8210 89
= 1467 2381
imp 3640 1547
imp 8213 89
imp 8214 89
imp 8212 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8211 8229
imp 8230 89
imp 8207 8231
imp 8232 89
= 3594 335
imp 8234 89
all 8235
imp 8236 89
imp 8237 191
= 336 2369
imp 8239 89
all 8240
imp 8241 89
= 1578 2381
imp 3640 1621
imp 8244 89
imp 8245 89
imp 8243 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8242 8260
imp 8261 89
imp 8238 8262
imp 8263 89
imp 8264 2075
imp 8233 8265
imp 8202 8266
all 8267
all 8268
all 8269
spec 2082 2511 2512
spec 8270 17 8271
spec 8133 1 8272
spec 8025 5 8273
spec 7915 5 8274
= 7808 5
imp 8276 89
all 8277
imp 8278 89
imp 8279 1461
= 8 2357
imp 8281 89
all 8282
imp 8283 89
= 233 3593
imp 365 1544
imp 8286 89
imp 8287 89
imp 7853 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8284 8305
imp 8306 89
imp 8280 8307
imp 8308 89
= 1 373
refl 168
law 8311
subst 8310 168 7625 7651 8312
subst 7636 7625 168 8313 7634
= 7 2520
imp 8315 89
all 8316
imp 8317 89
imp 8318 1461
= 3941 5
imp 8320 89
all 8321
imp 8322 89
= 3947 127
imp 4023 1544
imp 8325 89
imp 8326 89
imp 1258 8327
imp 8328 89
imp 8329 89
imp 8324 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8323 8344
imp 8345 89
imp 8319 8346
imp 8347 89
* 236 7630
s 2511
= 2202 1
+ 17 17
+ 51 8352
+ 51 8353
= 1 2124
= 2124 1
+ 8353 51
+ 2703 51
= 8358 1
+ 8352 51
+ 51 8360
+ 51 2848
= 8362 456
= 2848 1
+ 17 7625
+ 112 456
+ 51 113
= 8366 8367
+ 127 8
+ 5 128
= 8369 8370
all 8371
spec 34 17 2512
spec 8372 51 8373
spec 8368 17 8374
+ 17 7630
= 2854 113
refl 8376
law 8378
subst 8377 7630 7625 7634 8379
+ 2548 1
+ 112 113
= 8381 8382
+ 4960 1
= 8384 8369
all 8385
spec 23 17 2512
spec 8386 17 8387
spec 8383 51 8388
subst 8364 8376 8365 8380 8389
subst 8364 8365 8353 8375 8390
refl 8361
law 8392
subst 8363 8360 8353 8391 8393
+ 2703 1
+ 51 8381
= 8395 8396
spec 2759 8352 2760
spec 8397 51 8398
subst 8359 8361 8354 8394 8399
s 8353
= 1 8358
+ 8353 0
s 8403
+ 2703 0
s 8405
= 8406 193
add0 8353
law 8408
refl 8404
law 8410
subst 8407 8403 8353 8409 8411
addS 8353 0
law 8413
subst 8359 8404 8401 8412 8414
refl 8357
law 8416
subst 8402 8357 8401 8415 8417
= 2124 193
= 2123 1
s 8352
= 1 2848
+ 8352 0
s 8423
= 3079 193
add0 8352
law 8426
refl 8424
law 8428
subst 8425 8423 8352 8427 8429
addS 8352 0
law 8431
subst 8364 8424 8421 8430 8432
refl 8360
law 8434
subst 8422 8360 8421 8433 8435
= 2123 193
= 2122 1
= 2870 1
= 2784 1
= 2788 113
refl 7689
law 8442
subst 8441 2563 17 4985 8443
+ 1 2783
= 2784 8445
refl 7687
law 8447
subst 8446 2563 17 4985 8448
subst 8440 7689 8352 8444 8449
spec 2839 17 2840
subst 8439 7687 8352 8450 8451
= 2122 3679
refl 2510
law 8454
subst 8453 236 2702 2891 8455
subst 8438 7685 8352 8452 8456
refl 2511
law 8458
subst 8437 2510 8352 8457 8459
subst 8420 8421 8360 8436 8460
subst 8420 8360 8353 8391 8461
refl 8350
law 8463
subst 8419 2511 8353 8462 8464
subst 8356 8401 8357 8418 8465
subst 8356 8357 8354 8400 8466
subst 8355 8350 8354 8467 8464
* 2702 7625
* 2702 2851
= 8470 1
+ 7625 7625
+ 2851 2851
= 8473 1
+ 51 8365
+ 51 2852
= 8476 456
refl 8475
law 8478
subst 8477 8365 8353 8375 8479
+ 2851 1
= 8481 8367
spec 2759 17 2760
spec 8482 7625 8483
subst 8474 8475 8354 8480 8484
* 51 7625
+ 8486 8486
* 51 2851
+ 8488 8488
= 8489 1
+ 7625 8486
+ 2851 8488
= 8492 8481
= 8488 1
+ 2773 2563
+ 2773 2783
= 8496 1
+ 51 2563
+ 51 2783
= 8499 456
refl 8498
law 8501
subst 8500 2563 17 4985 8502
= 8496 8445
refl 8495
law 8505
subst 8504 2773 51 2817 8506
subst 8497 8498 7625 8503 8507
spec 2824 17 2825
subst 8494 8495 7625 8508 8509
refl 8491
law 8511
subst 8493 8486 7625 8510 8512
+ 1 8488
= 8489 8514
refl 8487
law 8516
subst 8515 8486 7625 8510 8517
subst 8490 8491 8472 8513 8518
spec 2839 7625 2840
subst 8471 8487 8472 8519 8520
subst 8471 8472 8354 8485 8521
* 2702 7630
* 2702 2201
= 8524 2837
refl 8523
law 8526
subst 8525 7630 7625 7634 8527
* 1 2201
= 2202 8529
refl 8349
law 8531
subst 8530 236 2702 2891 8532
subst 8351 8523 8469 8528 8533
subst 8351 8469 8354 8522 8534
subst 8351 8354 8350 8468 8535
subst 8348 8349 8350 8536 2512
subst 8309 7630 168 8314 8537
mp 7806 8275 8538
+ 168 17
= 8540 2511
+ 373 112
= 8542 2123
imp 7881 191
imp 2409 7427
imp 8545 89
imp 8546 89
imp 7887 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 7886 8561
imp 8562 89
imp 8544 8563
imp 8564 89
imp 2430 8565
imp 8543 8566
+ 335 5
= 8568 2356
imp 3335 2506
imp 8569 8570
all 8571
= 18 2434
= 3411 112
imp 8574 89
all 8575
imp 8576 89
imp 8577 191
= 113 2136
imp 8579 89
all 8580
imp 8581 89
= 1771 2148
imp 3459 1848
imp 8584 89
imp 8585 89
imp 8583 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8582 8600
imp 8601 89
imp 8578 8602
imp 8603 89
= 3411 17
imp 8605 89
all 8606
imp 8607 89
imp 8608 191
= 25 2136
imp 8610 89
all 8611
imp 8612 89
= 1033 2148
imp 3459 1735
imp 8615 89
imp 8616 89
imp 8614 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8613 8631
imp 8632 89
imp 8609 8633
imp 8634 89
imp 8604 8635
imp 8573 8636
all 8637
all 8638
spec 2120 2511 2512
spec 8639 168 8640
spec 8572 17 8641
spec 8567 5 8642
= 8542 1
= 1 2123
subst 8645 2511 8353 8462 8459
+ 7625 17
spec 8482 17 8483
= 8542 7631
refl 8540
law 8650
subst 8649 168 7625 7651 8651
subst 8644 8647 8353 8648 8652
subst 8644 8353 2511 8646 8653
mp 8541 8643 8654
mp 2200 8655 2512
mp 7738 8539 8656
mp 2200 8657 2512
subst 104 3823 2317 7707 8658
intro 8659
intro 8660
gen 8661
gen 8662
gen 8663
mp 2323 7682 8664
intro 8665
imp 4477 89
all 8667
spec 1031 112 2512
= 297 112
imp 8670 89
all 8671
imp 8672 89
imp 8673 1461
= 113 234
imp 8675 89
all 8676
imp 8677 89
= 1771 298
imp 1503 1823
imp 8680 89
imp 8681 89
imp 8679 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8678 8696
imp 8697 89
imp 8674 8698
imp 8699 89
= 3417 127
imp 8701 89
all 8702
imp 8703 89
imp 8704 2043
= 128 375
imp 8706 89
all 8707
imp 8708 89
= 1467 327
imp 7484 7890
imp 8711 89
imp 8712 89
imp 8710 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8709 8727
imp 8728 89
imp 8705 8729
imp 8730 89
= 1097 234
imp 8732 89
all 8733
imp 8734 89
= 112 0
imp 8735 8736
= 2723 337
imp 8738 89
all 8739
imp 8740 89
= 3193 253
= 5497 17
imp 8743 89
imp 403 8744
imp 8745 89
imp 8746 89
imp 3252 8747
imp 8748 89
imp 8749 89
imp 1147 8750
imp 8751 89
imp 8752 89
imp 8742 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8741 8767
imp 8768 89
imp 8737 8769
imp 8770 89
* 64 112
= 8772 17
+ 127 234
= 8774 375
+ 234 375
= 8776 337
= 3417 1513
imp 8778 89
all 8779
imp 8780 89
+ 1518 375
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 89
imp 1510 8790
imp 8791 89
imp 8792 89
imp 252 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
= 1095 112
= 5074 375
imp 8803 89
all 8804
imp 8805 89
imp 8806 1102
= 1104 298
imp 8808 89
all 8809
imp 8810 89
= 1109 1035
imp 6682 1193
imp 8813 89
imp 8814 89
imp 8812 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8811 8829
imp 8830 89
imp 8807 8831
imp 8832 89
imp 8802 8833
imp 5496 8834
imp 1094 8835
imp 8801 8836
imp 8777 8837
+ 375 337
= 8839 298
= 1097 1478
imp 8841 89
all 8842
imp 8843 89
+ 1483 337
= 17 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8844 8850
imp 8851 89
imp 8852 89
imp 1475 8853
imp 8854 89
imp 8855 89
imp 252 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
= 1539 127
= 5193 337
imp 8866 89
all 8867
imp 8868 89
imp 8869 5072
= 7361 327
imp 8871 89
all 8872
imp 8873 89
+ 253 112
= 8875 1156
imp 6706 5161
imp 8877 89
imp 8878 89
imp 6251 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8874 8896
imp 8897 89
imp 8870 8898
imp 8899 89
imp 8865 8900
imp 4448 8901
imp 1820 8902
imp 8864 8903
imp 8840 8904
all 8905
+ 337 298
= 8907 327
= 5335 298
imp 8909 89
all 8910
imp 8911 89
imp 8912 5191
= 4794 253
imp 8914 89
all 8915
imp 8916 89
= 6216 1119
imp 6355 6288
imp 8919 89
imp 8920 89
imp 8918 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8917 8935
imp 8936 89
imp 8913 8937
imp 8938 89
imp 2046 8939
imp 6168 8940
imp 1538 8941
imp 7484 8942
imp 8908 8943
all 8944
all 8945
= 5512 327
imp 8947 89
all 8948
imp 8949 89
imp 8950 5333
= 6315 1035
imp 8952 89
all 8953
imp 8954 89
= 6320 1148
imp 6481 6382
imp 8957 89
imp 8958 89
imp 8956 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8955 8973
imp 8974 89
imp 8951 8975
imp 8976 89
imp 8743 8977
imp 403 8978
imp 3252 8979
imp 1147 8980
imp 8742 8981
all 8982
all 8983
all 8984
= 5674 253
imp 8986 89
all 8987
imp 8988 89
imp 8989 1102
= 6441 1156
imp 8991 89
all 8992
imp 8993 89
= 6446 1111
imp 6505 1190
imp 8996 89
imp 8997 89
imp 6608 8998
imp 8999 89
imp 9000 89
imp 8995 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 8994 9015
imp 9016 89
imp 8990 9017
imp 9018 89
imp 1096 9019
imp 403 9020
imp 1184 9021
imp 6682 9022
imp 8812 9023
all 9024
all 9025
all 9026
all 9027
= 1033 1156
= 5786 375
imp 9030 89
all 9031
imp 9032 89
imp 9033 1102
= 1104 1119
imp 9035 89
all 9036
imp 9037 89
= 1109 5119
imp 6760 1193
imp 9040 89
imp 9041 89
imp 9039 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9038 9056
imp 9057 89
imp 9034 9058
imp 9059 89
imp 1096 9060
imp 403 9061
imp 1094 9062
imp 6251 9063
imp 9029 9064
all 9065
all 9066
all 9067
all 9068
all 9069
spec 1225 375 2512
spec 9070 127 9071
spec 9028 112 9072
spec 8985 234 9073
spec 8946 17 9074
spec 8906 1 9075
spec 8838 5 9076
= 8776 1
+ 375 234
= 1 9079
+ 1 375
= 1104 9081
spec 15 234 2512
spec 9082 127 9083
refl 1686
law 9085
subst 9080 1686 8774 9084 9086
subst 9078 1686 375 2512 9087
mp 8775 9077 9088
mp 1070 9089 2512
mp 4477 9090 2512
mp 1094 9091 2512
* 4542 127
= 9093 1
* 59 112
= 1686 375
imp 1101 8736
imp 1184 8747
imp 9098 89
imp 9099 89
imp 1147 9100
imp 9101 89
imp 9102 89
imp 1110 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 1108 9117
imp 9118 89
imp 9097 9119
imp 9120 89
= 5074 337
imp 9122 89
all 9123
imp 9124 89
imp 9125 1102
= 7361 298
imp 9127 89
all 9128
imp 9129 89
= 8875 1035
imp 6706 1190
imp 9132 89
imp 9133 89
imp 6682 9134
imp 9135 89
imp 9136 89
imp 9131 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9130 9151
imp 9152 89
imp 9126 9153
imp 9154 89
= 9079 337
* 70 127
= 9157 112
imp 4389 9158
imp 1070 9159
imp 8801 9160
imp 9156 9161
imp 9155 9162
imp 6210 5072
imp 6285 5161
imp 9165 89
imp 9166 89
imp 6251 9167
imp 9168 89
imp 9169 89
imp 6217 9170
imp 9171 89
imp 9172 89
all 9173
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
imp 6215 9184
imp 9185 89
imp 9164 9186
imp 9187 89
+ 337 375
= 9189 298
imp 5496 8865
imp 1538 9191
imp 8864 9192
imp 9190 9193
imp 9188 9194
all 9195
imp 6313 5191
imp 6379 5266
imp 9198 89
imp 9199 89
imp 6355 9200
imp 9201 89
imp 9202 89
imp 6321 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 6319 9217
imp 9218 89
imp 9197 9219
imp 9220 89
+ 298 337
= 9222 327
imp 4448 2046
imp 3252 9224
imp 7484 9225
imp 9223 9226
imp 9221 9227
all 9228
all 9229
imp 6439 5333
imp 6505 5408
imp 9232 89
imp 9233 89
imp 6481 9234
imp 9235 89
imp 9236 89
imp 6447 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 6445 9251
imp 9252 89
imp 9231 9253
imp 9254 89
imp 403 8743
imp 1184 9256
imp 1147 9257
imp 1110 9258
imp 9255 9259
all 9260
all 9261
all 9262
imp 6566 1102
imp 6632 1190
imp 9265 89
imp 9266 89
imp 6608 9267
imp 9268 89
imp 9269 89
imp 6574 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 6572 9284
imp 9285 89
imp 9264 9286
imp 9287 89
imp 6706 1443
imp 6682 9289
imp 9131 9290
imp 9288 9291
all 9292
all 9293
all 9294
all 9295
imp 6251 1444
imp 9029 9297
imp 9060 9298
all 9299
all 9300
all 9301
all 9302
all 9303
spec 1453 375 2512
spec 9304 234 9305
spec 9296 112 9306
spec 9263 127 9307
spec 9230 17 9308
spec 9196 5 9309
spec 9163 1 9310
mp 9121 9311 2512
mp 9096 9312 2512
mp 1070 9313 2512
mp 1094 9314 2512
mp 4477 9315 2512
* 1 2537
* 69 127
= 1 9318
= 9318 1
* 4542 1
* 5 70
= 9321 9322
spec 86 1 2512
spec 85 5 9324
spec 9323 112 9325
= 9318 2607
= 70 2699
spec 66 5 2512
spec 9328 1 9329
refl 9095
law 9331
subst 9327 59 64 9330 9332
subst 9320 8772 9317 9326 9333
subst 9319 9095 9317 9334 9332
subst 9094 9317 9095 9335 9326
subst 9094 9095 17 9316 9336
mp 8773 9092 9337
mp 8771 2512 9338
intro 9339
gen 9340
mp 8668 8669 9341
intro 9342
dne 9343
mp 8731 2512 9344
intro 9345
gen 9346
mp 8668 8669 9347
intro 9348
dne 9349
mp 8700 2512 9350
intro 9351
gen 9352
mp 8668 8669 9353
intro 9354
dne 9355
intro 9356
intro 9357
gen 9358
gen 9359
gen 9360
gen 9361
mp 2121 8666 9362
intro 9363
= 7545 296
imp 9365 89
all 9366
imp 9367 89
imp 9368 8736
= 297 376
imp 9370 89
all 9371
imp 9372 89
= 3286 1043
imp 3311 8747
imp 9375 89
imp 9376 89
imp 7579 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9373 9394
imp 9395 89
imp 9369 9396
imp 9397 89
imp 9368 191
imp 7579 3314
imp 9400 89
imp 9401 89
imp 9374 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9373 9416
imp 9417 89
imp 9399 9418
imp 9419 89
= 112 1
imp 9420 9421
imp 9398 9422
s 338
+ 9424 1
= 9425 376
imp 9426 89
all 9427
imp 9428 89
imp 9429 1461
= 3417 338
imp 9431 89
all 9432
imp 9433 89
= 3422 1511
= 297 5447
imp 9436 89
all 9437
imp 9438 89
+ 5452 234
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9439 9445
imp 9446 89
imp 9447 89
imp 5441 9448
imp 9449 89
imp 9450 89
imp 252 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 4192
imp 9460 89
imp 9461 89
imp 9435 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9434 9476
imp 9477 89
imp 9430 9478
imp 9479 89
imp 9429 191
imp 9459 3498
imp 9482 89
imp 9483 89
imp 9435 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9434 9498
imp 9499 89
imp 9481 9500
imp 9501 89
imp 9502 104
imp 9480 9503
all 9504
s 299
+ 9506 1
= 9507 112
imp 9508 89
all 9509
imp 9510 89
imp 9511 1461
= 113 299
imp 9513 89
all 9514
imp 9515 89
= 1771 1476
imp 5635 1823
imp 9518 89
imp 9519 89
imp 9517 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9516 9534
imp 9535 89
imp 9512 9536
imp 9537 89
imp 9511 191
imp 5635 1848
imp 9540 89
imp 9541 89
imp 9517 9542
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
imp 9516 9556
imp 9557 89
imp 9539 9558
imp 9559 89
imp 9560 104
imp 9538 9561
all 9562
all 9563
spec 1874 335 2512
spec 9564 373 9565
spec 9505 17 9566
spec 9423 8 9567
mp 2074 9568 2512
= 3417 234
imp 9570 89
all 9571
imp 9572 89
imp 9573 2043
= 2723 375
imp 9575 89
all 9576
imp 9577 89
= 3193 327
imp 7484 3255
imp 9580 89
imp 9581 89
imp 9579 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9578 9596
imp 9597 89
imp 9574 9598
imp 9599 89
= 3417 296
imp 9601 89
all 9602
imp 9603 89
imp 9604 191
= 297 375
imp 9606 89
all 9607
imp 9608 89
= 3286 327
imp 7484 3314
imp 9611 89
imp 9612 89
imp 9610 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9609 9627
imp 9628 89
imp 9605 9629
imp 9630 89
= 25 0
imp 9368 9632
+ 375 127
* 59 9634
= 9635 17
imp 9636 89
imp 403 9637
imp 9638 89
imp 9639 89
imp 3311 9640
imp 9641 89
imp 9642 89
imp 7579 9643
imp 9644 89
imp 9645 89
imp 9374 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9373 9660
imp 9661 89
imp 9633 9662
imp 9663 89
imp 9631 9664
imp 9600 9665
imp 1101 1461
imp 1147 3388
imp 9668 89
imp 9669 89
imp 1110 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 1108 9684
imp 9685 89
imp 9667 9686
imp 9687 89
= 1097 376
imp 9689 89
all 9690
imp 9691 89
imp 9692 191
= 3417 337
imp 9694 89
all 9695
imp 9696 89
= 3422 253
imp 1147 3498
imp 9699 89
imp 9700 89
imp 9698 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9697 9715
imp 9716 89
imp 9693 9717
imp 9718 89
imp 9429 216
imp 3495 1692
imp 9721 89
imp 9722 89
imp 9459 9723
imp 9724 89
imp 9725 89
imp 9435 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9434 9740
imp 9741 89
imp 9720 9742
imp 9743 89
imp 9719 9744
imp 9688 9745
all 9746
= 5074 112
imp 9748 89
all 9749
imp 9750 89
imp 9751 1461
= 113 298
imp 9753 89
all 9754
imp 9755 89
= 1771 1035
imp 6682 1823
imp 9758 89
imp 9759 89
imp 9757 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9756 9774
imp 9775 89
imp 9752 9776
imp 9777 89
= 5074 373
imp 9779 89
all 9780
imp 9781 89
imp 9782 191
= 374 298
imp 9784 89
all 9785
imp 9786 89
= 1912 1035
imp 6682 1951
imp 9789 89
imp 9790 89
imp 9788 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9787 9805
imp 9806 89
imp 9783 9807
imp 9808 89
= 9507 373
imp 9810 89
all 9811
imp 9812 89
imp 9813 216
= 374 299
imp 9815 89
all 9816
imp 9817 89
= 1912 1476
imp 5635 2010
imp 9820 89
imp 9821 89
imp 9819 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9818 9836
imp 9837 89
imp 9814 9838
imp 9839 89
imp 9809 9840
imp 9778 9841
all 9842
all 9843
spec 2036 127 2512
spec 9844 112 9845
spec 9747 5 9846
spec 9666 1 9847
mp 1568 9848 2512
mp 1642 9849 2512
mp 1716 9569 9850
intro 9851
intro 9852
intro 9853
gen 9854
gen 9855
gen 9856
gen 9857
gen 9858
mp 2083 9364 9859
intro 9860
s 373
+ 9862 1
= 9863 17
imp 9864 89
all 9865
imp 9866 89
imp 9867 191
= 25 373
imp 9869 89
all 9870
imp 9871 89
= 1033 376
= 297 1923
imp 9874 89
all 9875
imp 9876 89
+ 1928 234
= 17 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 9885 89
imp 1920 9886
imp 9887 89
imp 9888 89
imp 252 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 1735
imp 9898 89
imp 9899 89
imp 9873 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9872 9914
imp 9915 89
imp 9868 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
all 9921
imp 2041 9922
all 9923
imp 465 191
imp 9632 89
all 9926
imp 9927 89
= 1033 0
= 297 239
imp 9930 89
all 9931
imp 9932 89
+ 244 234
= 17 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9933 9939
imp 9940 89
imp 9941 89
imp 443 9942
imp 9943 89
imp 9944 89
imp 252 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 1735
imp 9954 89
imp 9955 89
imp 9929 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9928 9970
imp 9971 89
imp 9925 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
all 9977
ind 2041
imp 469 231
imp 216 89
all 9981
imp 9982 89
= 233 0
imp 9953 412
imp 9985 89
imp 9986 89
imp 9984 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 9983 10001
imp 10002 89
imp 9980 10003
imp 10004 89
spec 9975 0 2512
imp 469 10005
spec 435 0 2512
spec 10007 1 10008
imp 4413 469
imp 97 10010
spec 210 0 2512
spec 10011 1 10012
spec 97 1 2512
mp 97 10013 10014
refl 0
law 10016
subst 191 0 1 2512 10017
mp 191 2512 10018
intro 10019
mp 4413 10015 10020
mp 469 10009 10021
mp 10005 10006 10022
intro 10023
mp 9977 2512 10024
intro 10025
imp 469 1231
imp 9953 1880
imp 10028 89
imp 10029 89
imp 9984 10030
imp 10031 89
imp 10032 89
all 10033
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
imp 9983 10044
imp 10045 89
imp 10027 10046
imp 10047 89
spec 9975 51 2512
subst 7519 1 0 2512 7618
spec 1312 0 2512
subst 10048 0 1 10050 10051
mp 10048 10049 10052
intro 10053
mp 9977 2512 10054
intro 10055
mp 192 10026 10056
intro 10057
dne 10058
gen 10059
mp 9978 9979 10060
spec 198 1 2512
mp 192 10062 2512
= 1973 112
imp 10064 89
all 10065
imp 10066 89
imp 10067 191
= 113 335
imp 10069 89
all 10070
imp 10071 89
= 1771 338
imp 2007 1848
imp 10074 89
imp 10075 89
imp 10073 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10072 10090
imp 10091 89
imp 10068 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 2115 89
all 10098
= 297 17
imp 10100 89
all 10101
imp 10102 89
imp 10103 191
= 25 234
imp 10105 89
all 10106
imp 10107 89
= 1033 298
imp 1503 1735
imp 10110 89
imp 10111 89
imp 10109 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10108 10126
imp 10127 89
imp 10104 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
spec 10133 1 2512
= 1644 127
imp 10135 89
all 10136
imp 10137 89
imp 10138 191
= 128 296
imp 10140 89
all 10141
imp 10142 89
= 1467 299
imp 1685 7427
imp 10145 89
imp 10146 89
imp 10144 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10143 10161
imp 10162 89
imp 10139 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
= 297 373
imp 10169 89
all 10170
imp 10171 89
imp 10172 191
= 374 234
imp 10174 89
all 10175
imp 10176 89
= 1912 298
imp 1503 1951
imp 10179 89
imp 10180 89
imp 10178 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10177 10195
imp 10196 89
imp 10173 10197
imp 10198 89
imp 10199 89
all 10200
imp 7505 89
all 10202
imp 10203 89
spec 10204 6 2512
= 7545 234
imp 10206 89
all 10207
imp 10208 89
imp 10209 191
= 2723 376
imp 10211 89
all 10212
imp 10213 89
= 3193 1043
imp 3252 1618
imp 10216 89
imp 10217 89
imp 7579 10218
imp 10219 89
imp 10220 89
imp 10215 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10214 10235
imp 10236 89
imp 10210 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10138 216
imp 1538 1692
imp 10244 89
imp 10245 89
imp 1685 10246
imp 10247 89
imp 10248 89
imp 10144 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10143 10263
imp 10264 89
imp 10243 10265
imp 10266 89
spec 10240 8 2512
= 7545 5
imp 10269 89
all 10270
imp 10271 89
= 18 0
imp 10272 10273
= 8 376
imp 10275 89
all 10276
imp 10277 89
= 233 1043
* 59 9079
= 10280 17
imp 10281 89
imp 403 10282
imp 10283 89
imp 10284 89
imp 365 10285
imp 10286 89
imp 10287 89
imp 7579 10288
imp 10289 89
imp 10290 89
imp 10279 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10278 10305
imp 10306 89
imp 10274 10307
imp 10308 89
= 1 127
refl 112
law 10311
subst 10310 112 168 2512 10312
= 3417 335
imp 10314 89
all 10315
imp 10316 89
imp 10317 191
= 336 375
imp 10319 89
all 10320
imp 10321 89
= 1578 327
imp 7484 1621
imp 10324 89
imp 10325 89
imp 10323 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10322 10340
imp 10341 89
imp 10318 10342
imp 10343 89
= 7545 335
imp 10345 89
all 10346
imp 10347 89
imp 10348 9632
= 336 376
imp 10350 89
all 10351
imp 10352 89
= 1578 1043
imp 1614 9640
imp 10355 89
imp 10356 89
imp 7579 10357
imp 10358 89
imp 10359 89
imp 10354 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10353 10374
imp 10375 89
imp 10349 10376
imp 10377 89
imp 10344 10378
imp 8731 10379
imp 8735 1461
imp 1147 8000
imp 10382 89
imp 10383 89
imp 8742 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 8741 10398
imp 10399 89
imp 10381 10400
imp 10401 89
= 1097 296
imp 10403 89
all 10404
imp 10405 89
imp 10406 191
= 297 337
imp 10408 89
all 10409
imp 10410 89
= 3286 253
imp 1147 3314
imp 10413 89
imp 10414 89
imp 10412 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10411 10429
imp 10430 89
imp 10407 10431
imp 10432 89
= 9425 296
imp 10434 89
all 10435
imp 10436 89
imp 10437 216
= 297 338
imp 10439 89
all 10440
imp 10441 89
= 3286 1511
imp 3311 1692
imp 10444 89
imp 10445 89
imp 9459 10446
imp 10447 89
imp 10448 89
imp 10443 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10442 10463
imp 10464 89
imp 10438 10465
imp 10466 89
imp 10433 10467
imp 10402 10468
all 10469
spec 9844 17 9845
spec 10470 5 10471
spec 10380 1 10472
mp 8700 10473 2512
mp 10199 10474 2512
subst 10309 168 112 10313 10475
mp 10267 10268 10476
intro 10477
mp 10242 2512 10478
intro 10479
gen 10480
mp 10201 10205 10481
intro 10482
dne 10483
mp 10168 2512 10484
intro 10485
gen 10486
mp 10099 10134 10487
intro 10488
dne 10489
mp 10097 2512 10490
intro 10491
gen 10492
mp 196 10063 10493
intro 10494
dne 10495
mp 9921 2512 10496
intro 10497
+ 276 1
= 10499 5
imp 10500 89
all 10501
imp 10502 89
imp 10503 1231
= 8 168
imp 10505 89
all 10506
imp 10507 89
= 233 296
= 169 1511
imp 10510 89
all 10511
imp 10512 89
imp 10513 292
all 10514
all 10515
* 9506 5
s 10517
= 297 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 234
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10516 10532
imp 10533 89
imp 10534 89
imp 252 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 1880
imp 10544 89
imp 10545 89
imp 10509 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10508 10560
imp 10561 89
imp 10504 10562
imp 10563 89
spec 9919 51 2512
= 9863 5
imp 10566 89
all 10567
imp 10568 89
imp 10569 1231
= 8 373
imp 10571 89
all 10572
imp 10573 89
= 233 376
imp 9897 1880
imp 10576 89
imp 10577 89
imp 10575 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10574 10592
imp 10593 89
imp 10570 10594
imp 10595 89
spec 1312 6 2512
subst 10596 0 1 10050 10597
mp 10564 10565 10598
intro 10599
mp 9921 2512 10600
intro 10601
mp 192 10498 10602
intro 10603
dne 10604
gen 10605
intro 10606
gen 10607
mp 9924 10061 10608
mp 2042 9861 10609
intro 10610
= 112 17
imp 10612 89
= 17 112
imp 10614 89
imp 9421 89
= 336 5
imp 10617 89
all 10618
imp 10619 89
imp 10616 10620
imp 853 10621
spec 210 17 2512
spec 10622 112 10623
mp 1770 10624 4362
subst 3932 17 112 2512 4333
mp 10612 2512 10626
intro 10627
mp 10615 10625 10628
imp 1648 10273
imp 1614 10285
imp 10631 89
imp 10632 89
imp 1685 10633
imp 10634 89
imp 10635 89
imp 1650 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 785 10650
imp 10651 89
imp 10630 10652
imp 10653 89
imp 1572 1461
imp 1503 7856
imp 10656 89
imp 10657 89
imp 1579 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 1577 10672
imp 10673 89
imp 10655 10674
imp 10675 89
imp 1460 2043
imp 1503 7890
imp 10678 89
imp 10679 89
imp 1468 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 1466 10694
imp 10695 89
imp 10677 10696
imp 10697 89
= 8568 234
imp 9573 8736
imp 7484 8750
imp 10701 89
imp 10702 89
imp 9579 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 9578 10717
imp 10718 89
imp 10700 10719
imp 10720 89
= 113 0
imp 9368 10722
* 59 5973
= 10724 17
imp 10725 89
imp 403 10726
imp 10727 89
imp 10728 89
imp 3311 10729
imp 10730 89
imp 10731 89
imp 7579 10732
imp 10733 89
imp 10734 89
imp 9374 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 9373 10749
imp 10750 89
imp 10723 10751
imp 10752 89
imp 9631 10753
imp 10721 10754
imp 10699 10755
+ 296 17
= 10757 375
imp 10758 9746
all 10759
+ 376 17
= 10761 337
imp 9125 1461
imp 6706 1544
imp 10764 89
imp 10765 89
imp 6682 10766
imp 10767 89
imp 10768 89
imp 9131 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 9130 10783
imp 10784 89
imp 10763 10785
imp 10786 89
= 5074 338
imp 10788 89
all 10789
imp 10790 89
imp 10791 191
= 1097 298
imp 10793 89
all 10794
imp 10795 89
+ 1511 112
= 10797 1035
imp 5659 1618
imp 10799 89
imp 10800 89
imp 6682 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10796 10818
imp 10819 89
imp 10792 10820
imp 10821 89
= 9507 338
imp 10823 89
all 10824
imp 10825 89
imp 10826 216
= 1097 299
imp 10828 89
all 10829
imp 10830 89
= 10797 1476
imp 5659 1692
imp 10833 89
imp 10834 89
imp 5635 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10831 10852
imp 10853 89
imp 10827 10854
imp 10855 89
imp 10822 10856
imp 10787 10857
imp 10762 10858
all 10859
all 10860
= 1455 298
= 5193 127
imp 10863 89
all 10864
imp 10865 89
imp 10866 1461
= 128 327
imp 10868 89
all 10869
imp 10870 89
= 1467 1156
imp 6251 1547
imp 10873 89
imp 10874 89
imp 10872 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10871 10889
imp 10890 89
imp 10867 10891
imp 10892 89
= 5193 335
imp 10894 89
all 10895
imp 10896 89
imp 10897 191
= 336 327
imp 10899 89
all 10900
imp 10901 89
= 1578 1156
imp 6251 1621
imp 10904 89
imp 10905 89
imp 10903 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10902 10920
imp 10921 89
imp 10898 10922
imp 10923 89
= 5067 335
imp 10925 89
all 10926
imp 10927 89
imp 10928 216
= 336 1043
imp 10930 89
all 10931
imp 10932 89
= 1578 1157
imp 5118 1695
imp 10935 89
imp 10936 89
imp 10934 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10933 10951
imp 10952 89
imp 10929 10953
imp 10954 89
imp 10924 10955
imp 10893 10956
imp 10862 10957
all 10958
all 10959
all 10960
spec 1723 127 2512
spec 10961 112 10962
spec 10861 1 10963
spec 10760 17 10964
spec 10756 5 10965
mp 1908 10966 2512
mp 10698 10967 2512
mp 10676 10968 2512
mp 10654 2512 10969
intro 10970
gen 10971
mp 1910 10629 10972
intro 10973
dne 10974
mp 2031 2512 10975
intro 10976
= 1 18
= 13 51
= 374 112
imp 10980 89
all 10981
imp 10982 89
imp 10983 1231
= 113 112
imp 10985 89
all 10986
imp 10987 89
= 1771 375
imp 1820 1288
imp 10990 89
imp 10991 89
imp 1070 10992
imp 10993 89
imp 10994 89
imp 10989 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 10988 11009
imp 11010 89
imp 10984 11011
imp 11012 89
imp 10983 1461
imp 1070 1823
imp 11015 89
imp 11016 89
imp 10989 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 10988 11031
imp 11032 89
imp 11014 11033
imp 11034 89
= 336 127
imp 11036 89
all 11037
imp 11038 89
imp 11039 2043
= 128 127
imp 11041 89
all 11042
imp 11043 89
= 1467 337
imp 1796 7890
imp 11046 89
imp 11047 89
imp 11045 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11044 11062
imp 11063 89
imp 11040 11064
imp 11065 89
imp 11039 191
imp 1796 7427
imp 11068 89
imp 11069 89
imp 11045 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11044 11084
imp 11085 89
imp 11067 11086
imp 11087 89
= 17 1
imp 11088 11089
imp 11066 11090
= 297 234
imp 11092 89
all 11093
imp 11094 89
imp 11095 1461
= 2723 234
imp 11097 89
all 11098
imp 11099 89
= 3193 298
imp 1503 8000
imp 11102 89
imp 11103 89
imp 11101 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11100 11118
imp 11119 89
imp 11096 11120
imp 11121 89
imp 11095 191
imp 1503 10218
imp 11124 89
imp 11125 89
imp 11101 11126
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
imp 11137 89
all 11138
imp 11139 89
imp 11100 11140
imp 11141 89
imp 11123 11142
imp 11143 89
imp 11144 104
imp 11122 11145
all 11146
= 3417 112
imp 11148 89
all 11149
imp 11150 89
imp 11151 1461
= 113 375
imp 11153 89
all 11154
imp 11155 89
= 1771 327
imp 7484 1823
imp 11158 89
imp 11159 89
imp 11157 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11156 11174
imp 11175 89
imp 11152 11176
imp 11177 89
imp 11151 191
imp 7484 1848
imp 11180 89
imp 11181 89
imp 11157 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11156 11196
imp 11197 89
imp 11179 11198
imp 11199 89
imp 11200 104
imp 11178 11201
all 11202
all 11203
spec 1874 17 2512
spec 11204 17 11205
spec 11147 5 11206
spec 11091 51 11207
= 7 127
imp 11209 89
all 11210
imp 11211 89
imp 11212 2043
= 1467 127
imp 1258 7890
imp 11215 89
imp 11216 89
imp 11214 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 853 11231
imp 11232 89
imp 11213 11233
imp 11234 89
subst 11235 112 17 2512 2512
mp 11035 11208 11236
spec 1901 17 2512
mp 11013 11237 11238
subst 7423 5 51 11239 7515
= 456 51
imp 1642 191
imp 1572 11242
spec 7508 168 7509
spec 11243 1 11244
= 7 335
imp 11246 89
all 11247
imp 11248 89
subst 10310 112 17 2512 10312
spec 92 168 2512
subst 11249 17 112 11250 11251
mp 1906 11245 11252
mp 1972 11253 2512
subst 7519 1 0 11254 7618
subst 11241 0 1 11255 2882
subst 10979 51 5 11240 11256
refl 8
law 11258
subst 10978 8 51 11257 11259
imp 11249 1231
= 1578 127
imp 1614 1288
imp 11263 89
imp 11264 89
imp 1258 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 10620 11282
imp 11283 89
imp 11261 11284
imp 11285 89
= 373 193
subst 11287 17 112 11250 8312
spec 1901 168 2512
subst 11286 168 373 11288 11289
subst 7541 51 8 11260 11290
mp 2031 2512 11291
intro 11292
mp 10613 10977 11293
intro 11294
dne 11295
mp 2031 2512 11296
intro 11297
= 13 0
= 2 0
= 113 373
imp 11301 89
all 11302
imp 11303 89
imp 853 4353
imp 1460 11305
= 3417 5
imp 11307 89
all 11308
imp 11309 89
imp 108 11310
imp 7454 11311
all 11312
spec 125 373 2512
spec 11313 17 11314
spec 11306 168 11315
mp 1765 11316 2512
spec 102 17 2512
mp 11304 11317 11318
mp 1906 11245 11319
mp 1972 11320 2512
subst 7519 1 0 11321 7618
add0 0
law 11323
subst 11300 0 1 11322 11324
subst 11299 0 5 7516 11325
subst 10978 8 0 11326 11259
= 1644 5
imp 11328 89
all 11329
imp 11330 89
imp 11331 231
= 8 296
imp 11333 89
all 11334
imp 11335 89
= 233 299
imp 1685 412
imp 11338 89
imp 11339 89
imp 11337 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11336 11354
imp 11355 89
imp 11332 11356
imp 11357 89
imp 11331 11358
spec 435 373 2512
spec 11359 168 11360
mp 1977 11361 7614
subst 7541 0 8 11327 11362
mp 2031 2512 11363
intro 11364
mp 4349 11298 11365
intro 11366
dne 11367
intro 11368
intro 11369
gen 11370
gen 11371
gen 11372
gen 11373
mp 2037 10611 11374
intro 11375
spec 1031 1 2512
= 169 17
imp 11378 89
all 11379
imp 11380 89
imp 11381 1231
= 25 17
imp 11383 89
all 11384
imp 11385 89
= 1033 234
imp 1094 1288
imp 11388 89
imp 11389 89
imp 326 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11386 11407
imp 11408 89
imp 11382 11409
imp 11410 89
* 52 51
= 11412 1
+ 5 0
= 11414 5
= 7637 17
= 1283 5
imp 11417 11013
imp 1341 11418
imp 1437 11419
imp 1437 11420
imp 11416 11421
= 3791 112
= 297 378
imp 11424 89
all 11425
imp 11426 89
+ 383 234
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 372 11436
imp 11437 89
imp 11438 89
imp 252 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
= 336 378
imp 11448 89
all 11449
imp 11450 89
+ 383 127
= 17 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 89
imp 372 11460
imp 11461 89
imp 11462 89
imp 252 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11039 1231
imp 1538 1288
imp 11473 89
imp 11474 89
imp 1796 11475
imp 11476 89
imp 11477 89
imp 11045 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11044 11492
imp 11493 89
imp 11472 11494
imp 11495 89
imp 1284 11496
imp 1341 11497
imp 11471 11498
imp 11447 11499
imp 11423 11500
all 11501
= 3793 127
imp 11095 1231
imp 3252 1288
imp 11505 89
imp 11506 89
imp 1503 11507
imp 11508 89
imp 11509 89
imp 11101 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11100 11524
imp 11525 89
imp 11504 11526
imp 11527 89
imp 1284 11528
imp 1341 11529
imp 365 11530
imp 1258 11531
imp 11503 11532
all 11533
all 11534
= 3417 375
imp 11536 89
all 11537
imp 11538 89
imp 11539 1231
= 1104 375
imp 11541 89
all 11542
imp 11543 89
= 1109 327
imp 1184 1288
imp 11546 89
imp 11547 89
imp 7484 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11544 11565
imp 11566 89
imp 11540 11567
imp 11568 89
imp 1284 11569
imp 403 11570
imp 1094 11571
imp 326 11572
imp 11387 11573
all 11574
all 11575
all 11576
= 1097 337
imp 11578 89
all 11579
imp 11580 89
imp 11581 1102
= 7361 337
imp 11583 89
all 11584
imp 11585 89
= 8875 253
imp 1147 9134
imp 11588 89
imp 11589 89
imp 11587 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11586 11604
imp 11605 89
imp 11582 11606
imp 11607 89
imp 1096 11608
imp 403 11609
imp 1820 11610
imp 1070 11611
imp 10989 11612
all 11613
all 11614
all 11615
all 11616
imp 1096 8833
imp 403 11618
imp 1094 11619
imp 1796 11620
imp 2094 11621
all 11622
all 11623
all 11624
all 11625
all 11626
spec 1225 5 2512
spec 11627 5 11628
spec 11617 51 11629
spec 11577 0 11630
spec 11535 1 11631
spec 11502 1 11632
spec 11422 51 11633
add0 5
law 11635
mp 11415 11634 11636
mp 987 11637 2512
mp 987 11638 2512
mp 455 11639 2512
* 3772 51
= 11641 1
= 11641 52
refl 11412
law 11644
subst 11643 52 1 3776 11645
subst 11642 52 1 3776 11646
mp 11413 11640 11647
mp 11411 2512 11648
intro 11649
gen 11650
mp 1030 11377 11651
intro 11652
dne 11653
gen 11654
mp 1902 11376 11655
intro 11656
= 127 112
= 234 127
= 375 234
* 375 193
* 234 193
= 11661 11662
* 337 193
= 11664 11661
= 337 375
imp 11665 11666
* 298 193
= 11668 221
= 298 5
imp 11669 11670
all 11671
spec 229 375 2512
spec 11672 234 11673
spec 11667 1 11674
= 4746 4578
* 337 572
= 11677 1
* 234 69
= 127 1
* 69 234
* 572 375
= 11682 1
* 375 572
= 1 11684
= 11684 1
= 11684 4578
refl 11679
law 11688
subst 11687 69 4542 4759 11689
subst 11686 4549 4533 4736 11690
subst 11685 11679 4533 11691 11689
= 11682 4594
refl 11681
law 11694
subst 11693 69 4542 4759 11695
subst 11683 4833 4533 4883 11696
subst 11683 4533 11679 11692 11697
= 1 11682
* 478 375
= 11700 127
imp 4389 11701
imp 6088 11702
imp 6428 11703
imp 6404 11704
imp 9221 11705
= 5497 234
imp 5496 11707
imp 1184 11708
imp 6555 11709
imp 6531 11710
imp 9255 11711
all 11712
imp 6566 5510
imp 6632 5585
imp 11715 89
imp 11716 89
imp 6608 11717
imp 11718 89
imp 11719 89
imp 6574 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 6572 11734
imp 11735 89
imp 11714 11736
imp 11737 89
imp 6706 5660
imp 6682 11739
imp 6658 11740
imp 11738 11741
all 11742
all 11743
imp 6717 5672
imp 6784 5747
imp 11746 89
imp 11747 89
imp 6760 11748
imp 11749 89
imp 11750 89
imp 6726 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 6724 11765
imp 11766 89
imp 11745 11767
imp 11768 89
imp 6285 5772
imp 6251 11770
imp 6217 11771
imp 11769 11772
all 11773
all 11774
all 11775
spec 6925 234 7002
spec 11776 127 11777
spec 11744 112 11778
spec 11713 17 11779
spec 11706 5 11780
mp 9188 11781 2512
mp 6206 11782 2512
mp 6088 11783 2512
mp 1796 11784 2512
mp 365 11785 2512
subst 11699 11681 112 11786 11695
subst 11680 11681 11679 11698 11787
subst 7140 112 11679 11788 7012
= 1 4521
subst 11790 4518 7017 7147 7145
= 11677 4746
* 375 69
refl 11793
law 11794
subst 11792 69 4542 4759 11795
subst 11678 7184 7017 7326 11796
subst 11678 7017 4518 11791 11797
subst 11678 4518 11679 11789 11798
subst 11676 69 193 2512 11799
mp 11663 11675 11800
mp 11660 2512 11801
intro 11802
gen 11803
mp 4407 4490 11804
intro 11805
dne 11806
mp 11659 2512 11807
intro 11808
gen 11809
mp 4400 4401 11810
intro 11811
dne 11812
mp 11658 2512 11813
intro 11814
gen 11815
mp 4391 4392 11816
intro 11817
dne 11818
mp 10612 2512 11819
intro 11820
gen 11821
mp 4391 4392 11822
intro 11823
dne 11824
mp 37 2512 11825
intro 11826
gen 11827
mp 1769 4362 11828
intro 11829
dne 11830
mp 104 2512 11831
intro 11832
spec 7450 1 7510
mp 1765 11834 2512
mp 1869 11835 2512
subst 7519 1 0 11836 7618
subst 11089 0 1 11837 7513
mp 104 2512 11838
intro 11839
mp 4349 11833 11840
intro 11841
dne 11842
intro 11843
intro 11844
gen 11845
gen 11846
gen 11847
gen 11848
mp 1875 11657 11849
intro 11850
mp 1732 2512 2512
intro 11852
intro 11853
mp 1755 2512 11854
intro 11855
dne 11856
mp 1731 11857 2512
intro 11858
intro 11859
gen 11860
gen 11861
gen 11862
mp 1761 11851 11863
intro 11864
imp 1368 469
all 11866
imp 1726 11867
all 11868
imp 1341 469
all 11870
ind 1726
spec 1343 1 2512
mp 1341 11873 2512
subst 7519 1 51 11874 7618
spec 460 0 2512
subst 469 51 1 11875 11876
intro 11877
gen 11878
mp 11871 11872 11879
= 169 338
imp 11881 89
all 11882
imp 11883 89
imp 11884 292
all 11885
all 11886
* 1643 5
s 11888
= 374 11889
imp 11890 89
all 11891
imp 11892 89
* 1 11889
+ 11894 112
= 17 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11893 11900
imp 11901 89
imp 11902 89
imp 11887 11903
imp 11904 89
imp 11905 89
imp 252 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
= 5 527
imp 11915 89
imp 403 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11914 11921
spec 1412 5 2512
spec 11922 1 11923
mp 1368 11924 2512
subst 7423 5 1403 2512 7515
= 456 373
imp 11927 89
all 11928
imp 11929 89
= 456 335
imp 11931 89
all 11932
imp 11933 89
= 456 786
imp 11935 89
all 11936
imp 11937 89
imp 469 11938
imp 11934 11939
spec 476 168 2512
spec 11940 1 11941
spec 460 17 2512
mp 11930 11942 11943
imp 403 469
spec 11945 1 2512
mp 1402 11946 2512
mp 469 11944 11947
subst 469 1403 5 11926 11948
intro 11949
mp 1404 2512 2512
intro 11951
intro 11952
mp 1406 2512 11953
intro 11954
dne 11955
mp 1404 11950 11956
intro 11957
mp 1402 2512 2512
intro 11959
intro 11960
mp 1406 2512 11961
intro 11962
dne 11963
mp 1402 11958 11964
intro 11965
mp 1407 11966 2512
mp 465 2512 11967
intro 11968
gen 11969
mp 1409 11925 11970
intro 11971
dne 11972
intro 11973
gen 11974
intro 11975
gen 11976
mp 11869 11880 11977
mp 1727 11865 11978
intro 11979
imp 9368 10273
imp 3311 10285
imp 11982 89
imp 11983 89
imp 7579 11984
imp 11985 89
imp 11986 89
imp 9374 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 9373 12001
imp 12002 89
imp 11981 12003
imp 12004 89
+ 112 17
= 12006 0
imp 9429 12007
* 59 9189
= 12009 17
imp 12010 89
imp 403 12011
imp 12012 89
imp 12013 89
imp 3495 12014
imp 12015 89
imp 12016 89
imp 9459 12017
imp 12018 89
imp 12019 89
imp 9435 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 9434 12034
imp 12035 89
imp 12008 12036
imp 12037 89
imp 10826 9984
* 59 9222
= 12040 17
imp 12041 89
imp 403 12042
imp 12043 89
imp 12044 89
imp 5659 12045
imp 12046 89
imp 12047 89
imp 5635 12048
imp 12049 89
imp 12050 89
imp 10832 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 10831 12065
imp 12066 89
imp 12039 12067
imp 12068 89
* 296 1
* 377 12070
* 12071 233
= 12072 4527
s 4524
+ 12074 1
= 12075 10518
imp 12076 89
all 12077
imp 12078 89
+ 10523 4524
= 17 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12079 12085
imp 12086 89
imp 12087 89
imp 10516 12088
imp 12089 89
imp 12090 89
imp 252 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
s 4525
+ 12100 1
= 12101 1923
imp 12102 89
all 12103
imp 12104 89
+ 1928 4525
= 17 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12105 12111
imp 12112 89
imp 12113 89
imp 1920 12114
imp 12115 89
imp 12116 89
imp 252 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
+ 376 296
= 12126 338
+ 338 376
= 12128 299
= 374 1923
imp 12130 89
all 12131
imp 12132 89
+ 1928 112
= 17 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 12141 89
imp 1920 12142
imp 12143 89
imp 12144 89
imp 252 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
* 4527 1
* 12154 1686
= 12155 4524
= 1686 0
imp 5071 12157
+ 327 298
* 59 12159
= 12160 17
imp 12161 89
imp 403 12162
imp 12163 89
imp 12164 89
imp 5155 12165
imp 12166 89
imp 12167 89
imp 5118 12168
imp 12169 89
imp 12170 89
imp 5080 12171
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
imp 12182 89
all 12183
imp 12184 89
imp 5078 12185
imp 12186 89
imp 12158 12187
imp 12188 89
imp 12156 12189
imp 12153 12190
imp 5037 12191
imp 5064 12192
imp 12129 12193
+ 299 338
= 12195 1043
= 374 1589
imp 12197 89
all 12198
imp 12199 89
+ 1594 112
= 17 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12200 12206
imp 12207 89
imp 12208 89
imp 1586 12209
imp 12210 89
imp 12211 89
imp 252 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
= 10280 4525
= 9079 0
imp 5190 12222
+ 253 327
* 59 12224
= 12225 17
imp 12226 89
imp 403 12227
imp 12228 89
imp 12229 89
imp 5260 12230
imp 12231 89
imp 12232 89
imp 5236 12233
imp 12234 89
imp 12235 89
imp 5199 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 5197 12250
imp 12251 89
imp 12223 12252
imp 12253 89
imp 12221 12254
imp 12220 12255
imp 3311 12256
imp 5319 12257
imp 12196 12258
all 12259
+ 1043 299
= 12261 1511
= 374 1660
imp 12263 89
all 12264
imp 12265 89
+ 1665 112
= 17 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12266 12272
imp 12273 89
imp 12274 89
imp 1657 12275
imp 12276 89
imp 12277 89
imp 252 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
= 9189 0
imp 5332 12287
+ 1035 253
* 59 12289
= 12290 17
imp 12291 89
imp 403 12292
imp 12293 89
imp 12294 89
imp 5402 12295
imp 12296 89
imp 12297 89
imp 5378 12298
imp 12299 89
imp 12300 89
imp 5341 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 5339 12315
imp 12316 89
imp 12288 12317
imp 12318 89
imp 12010 12319
imp 12286 12320
imp 3495 12321
imp 9459 12322
imp 12262 12323
all 12324
all 12325
= 9222 0
imp 5509 12327
+ 1156 1035
* 59 12329
= 12330 17
imp 12331 89
imp 403 12332
imp 12333 89
imp 12334 89
imp 5579 12335
imp 12336 89
imp 12337 89
imp 5555 12338
imp 12339 89
imp 12340 89
imp 5518 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 5516 12355
imp 12356 89
imp 12328 12357
imp 12358 89
imp 12041 12359
imp 403 12360
imp 5659 12361
imp 5635 12362
imp 10832 12363
all 12364
all 12365
all 12366
imp 5671 1102
imp 5741 1190
imp 12369 89
imp 12370 89
imp 5717 12371
imp 12372 89
imp 12373 89
imp 5680 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 5678 12388
imp 12389 89
imp 12368 12390
imp 12391 89
imp 1096 12392
imp 403 12393
imp 5155 12394
imp 5118 12395
imp 5080 12396
all 12397
all 12398
all 12399
all 12400
= 1033 1120
= 5780 375
imp 12403 89
all 12404
imp 12405 89
imp 12406 1102
= 1104 3460
imp 12408 89
all 12409
imp 12410 89
= 1109 5082
imp 5829 1193
imp 12413 89
imp 12414 89
imp 12412 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12411 12429
imp 12430 89
imp 12407 12431
imp 12432 89
imp 1096 12433
imp 403 12434
imp 1094 12435
imp 5236 12436
imp 12402 12437
all 12438
all 12439
all 12440
all 12441
all 12442
spec 1225 338 2512
spec 12443 376 12444
spec 12401 233 12445
spec 12367 296 12446
spec 12326 4527 12447
spec 12260 377 12448
spec 12194 12070 12449
= 12128 1
+ 376 234
s 12452
+ 338 375
s 12454
= 12455 193
refl 12453
law 12457
subst 12456 12452 337 2512 12458
+ 51 8776
+ 51 12460
= 1 12455
= 12455 1
+ 12460 51
+ 51 8839
+ 12465 51
= 12466 1
+ 8776 51
+ 51 12468
+ 8839 51
+ 51 12470
= 12471 456
= 12470 1
+ 51 375
+ 234 12474
+ 375 456
+ 51 1104
= 12476 12477
+ 337 8
+ 5 7361
= 12479 12480
all 12481
spec 34 234 2512
spec 12482 51 12483
spec 12478 375 12484
+ 234 2215
+ 375 3946
= 12487 1104
+ 1 337
= 7361 12489
spec 15 375 2512
spec 12490 51 12491
refl 12486
law 12493
subst 12488 2215 12474 12492 12494
+ 8839 1
+ 375 7361
= 12496 12497
+ 4744 1
= 12499 12479
all 12500
spec 23 234 2512
spec 12501 375 12502
spec 12498 51 12503
subst 12473 12486 12475 12495 12504
subst 12473 12475 12460 12485 12505
refl 12469
law 12507
subst 12472 12468 12460 12506 12508
+ 12465 1
+ 51 12496
= 12510 12511
spec 2759 8776 2760
spec 12512 51 12513
subst 12467 12469 12461 12509 12514
s 12460
= 1 12466
+ 12460 0
s 12518
+ 12465 0
s 12520
= 12521 193
add0 12460
law 12523
refl 12519
law 12525
subst 12522 12518 12460 12524 12526
addS 12460 0
law 12528
subst 12467 12519 12516 12527 12529
refl 12464
law 12531
subst 12517 12464 12516 12530 12532
= 12454 1
+ 12474 234
+ 4766 375
= 12536 1
+ 51 9079
+ 51 9189
= 12539 456
spec 12490 234 12491
refl 12538
law 12542
subst 12540 9079 8776 12541 12543
+ 4766 1
+ 51 7361
= 12545 12546
spec 2759 375 2760
spec 12547 234 12548
subst 12537 12538 12460 12544 12549
= 12454 9081
= 338 1
= 1 3946
= 3946 1
+ 375 0
s 12555
= 4802 193
add0 375
law 12558
refl 12556
law 12560
subst 12557 12555 375 12559 12561
addS 375 0
law 12563
subst 12554 12556 376 12562 12564
refl 2215
law 12566
subst 12553 2215 376 12565 12567
subst 12552 2215 12474 12492 12568
refl 12452
law 12570
subst 12551 376 12474 12569 12571
subst 12534 12535 12460 12550 12572
subst 12456 12452 12460 12573 12458
subst 12463 12516 12464 12533 12574
subst 12463 12464 12461 12515 12575
subst 12462 12453 12461 12576 12458
+ 51 234
+ 12474 12578
+ 4766 12474
= 12580 1
+ 375 12578
+ 51 12582
+ 337 12474
+ 51 12584
= 12585 456
= 12584 1
+ 337 456
= 12588 12546
+ 298 8
+ 5 4794
= 12590 12591
all 12592
spec 34 375 2512
spec 12593 51 12594
spec 12589 234 12595
subst 12587 12538 12460 12544 12596
refl 12583
law 12598
subst 12586 12582 12460 12597 12599
spec 12547 12578 12548
subst 12581 12583 12461 12600 12601
+ 12474 296
+ 4766 376
= 12604 12545
= 376 1
spec 9082 51 9083
= 1 2215
= 2215 1
+ 234 0
s 12610
= 12556 193
add0 234
law 12613
refl 12611
law 12615
subst 12612 12610 234 12614 12616
addS 234 0
law 12618
subst 12609 12611 296 12617 12619
refl 4073
law 12621
subst 12608 4073 296 12620 12622
subst 12606 4073 12578 12607 12623
refl 12603
law 12625
subst 12605 296 12578 12624 12626
+ 1 376
= 12128 12628
refl 12126
law 12630
subst 12629 376 12474 12569 12631
subst 12451 12603 12579 12627 12632
subst 12451 12579 12461 12602 12633
subst 12451 12461 12453 12577 12634
subst 12451 12453 338 12459 12635
mp 12127 12450 12636
mp 5037 12637 6199
* 1511 112
s 12639
+ 12640 1
= 12641 1589
imp 12642 89
all 12643
imp 12644 89
+ 1594 12639
= 17 12646
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 12645 12651
imp 12652 89
imp 12653 89
imp 1586 12654
imp 12655 89
imp 12656 89
imp 252 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 4448 12665
spec 1027 375 2512
spec 12666 5 12667
mp 1820 12668 2512
mp 12125 12638 12669
* 1043 112
s 12671
+ 12672 1
= 12673 1923
imp 12674 89
all 12675
imp 12676 89
+ 1928 12671
= 17 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 89
imp 1920 12686
imp 12687 89
imp 12688 89
imp 252 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 5496 12697
spec 1027 234 2512
spec 12698 1 12699
mp 4389 12700 2512
mp 12099 12670 12701
* 4527 377
* 12703 1686
= 12704 1
* 5 12070
* 12706 127
* 376 12707
* 377 1
* 12709 112
* 296 12710
+ 12708 12711
* 17 377
* 12713 234
* 338 12714
* 4528 127
* 376 12716
+ 12715 12717
= 12718 1
* 376 17
* 296 17
+ 12720 12721
* 338 112
* 376 112
+ 12723 12724
* 193 112
= 12725 12726
= 1 298
= 1 12454
subst 12729 12452 337 2512 12571
refl 337
law 12731
subst 12728 337 12452 12730 12732
= 12725 1
+ 3702 4621
+ 17 12735
+ 17 12736
* 12453 17
* 12455 112
= 1 12739
= 12739 1
* 12461 17
+ 51 12465
* 12743 112
= 12744 1
* 12460 17
+ 2563 12746
* 12465 112
+ 2783 12748
= 12749 1
+ 17 12746
+ 112 12748
= 12752 113
= 12748 1
* 8776 17
+ 2563 12755
* 8839 112
+ 2783 12757
= 12758 1
+ 17 12755
+ 112 12757
= 12761 113
= 12757 1
+ 4588 4633
+ 4590 7213
= 12765 1
+ 3702 4633
+ 4557 7213
+ 4557 1
= 12768 12769
refl 12767
law 12771
subst 12770 4633 4621 7218 12772
+ 1 7213
= 12765 12774
refl 12764
law 12776
subst 12775 4588 3702 4597 12777
subst 12766 12767 12735 12773 12778
* 8839 1
+ 4578 4746
= 12780 12781
spec 4749 375 4750
spec 12782 17 12783
subst 12763 12764 12735 12779 12784
refl 12760
law 12786
subst 12762 12755 12735 12785 12787
+ 1 12757
= 12758 12789
refl 12756
law 12791
subst 12790 2563 17 4985 12792
subst 12759 12760 12736 12788 12793
* 12465 1
+ 55 12780
= 12795 12796
spec 2679 8776 2680
spec 12797 17 12798
subst 12754 12756 12736 12794 12799
refl 12751
law 12801
subst 12753 12746 12736 12800 12802
+ 1 12748
= 12749 12804
refl 12747
law 12806
subst 12805 2563 17 4985 12807
subst 12750 12751 12737 12803 12808
* 12743 1
+ 55 12795
= 12810 12811
spec 2679 12460 2680
spec 12812 17 12813
subst 12745 12747 12737 12809 12814
= 12739 3679
refl 12738
law 12817
subst 12816 12453 12461 12576 12818
subst 12741 12742 12737 12815 12819
subst 12740 12738 12737 12820 12818
+ 17 4621
+ 17 3702
+ 12822 12823
+ 112 7024
+ 112 4557
+ 12825 12826
= 12827 1
+ 4621 12823
+ 17 12829
+ 7024 12826
+ 112 12831
= 12832 113
= 12831 1
+ 4621 3702
+ 17 12835
+ 7024 4557
+ 112 12837
= 12838 113
+ 7024 1
+ 1 7024
= 12840 12841
spec 15 4621 2512
spec 12842 3702 12843
refl 12836
law 12845
subst 12839 12835 12735 12844 12846
+ 7024 113
+ 112 12840
= 12848 12849
* 127 298
+ 12851 8
+ 12851 1
+ 5 12853
= 12852 12854
all 12855
spec 34 4621 2512
spec 12856 17 12857
spec 12850 3702 12858
subst 12834 12836 12736 12847 12859
refl 12830
law 12861
subst 12833 12829 12736 12860 12862
+ 12825 1
= 12864 12849
spec 8386 4621 8387
spec 12865 12823 12866
subst 12828 12830 12737 12863 12867
+ 12822 12721
+ 12825 12724
= 12870 12864
= 12724 1
* 12578 17
* 12474 112
= 12874 1
+ 2563 4588
+ 2783 4590
= 12877 1
+ 17 4588
+ 112 4590
= 12880 113
refl 12879
law 12882
subst 12881 4588 3702 4597 12883
+ 1 4590
= 12877 12885
refl 12876
law 12887
subst 12886 2563 17 4985 12888
subst 12878 12879 12823 12884 12889
* 12474 1
+ 55 4578
= 12891 12892
spec 2679 234 2680
spec 12893 17 12894
subst 12875 12876 12823 12890 12895
= 12724 3679
refl 12721
law 12898
subst 12897 296 12578 12624 12899
subst 12872 12873 12823 12896 12900
refl 12869
law 12902
subst 12871 12721 12823 12901 12903
+ 1 12724
= 12725 12905
= 12723 1
* 12474 17
* 4766 112
= 12909 1
+ 2563 4633
+ 2783 7213
= 12912 1
+ 17 4633
+ 112 7213
= 12915 113
refl 12914
law 12917
subst 12916 4633 4621 7218 12918
= 12912 12774
refl 12911
law 12921
subst 12920 2563 17 4985 12922
subst 12913 12914 12822 12919 12923
* 4766 1
+ 55 4746
= 12925 12926
spec 2679 375 2680
spec 12927 17 12928
subst 12910 12911 12822 12924 12929
= 12723 3679
refl 12720
law 12932
subst 12931 376 12474 12569 12933
subst 12907 12908 12822 12930 12934
refl 12722
law 12936
subst 12906 12720 12822 12935 12937
subst 12734 12869 12824 12904 12938
subst 12734 12824 12737 12868 12939
subst 12734 12737 12738 12821 12940
subst 12727 12452 337 12733 12941
* 338 1
+ 12943 12717
= 12944 12725
= 1 12714
+ 375 296
= 12947 337
+ 337 376
= 12949 298
* 70 234
= 12951 112
imp 12153 12952
imp 1796 12953
imp 6088 12954
imp 12950 12955
imp 9188 12956
+ 298 338
= 12958 327
= 2045 127
imp 12220 12960
imp 3252 12961
imp 6428 12962
imp 12959 12963
imp 9221 12964
all 12965
+ 327 299
= 12967 253
imp 12286 8743
imp 1184 12969
imp 1147 12970
imp 12968 12971
imp 9255 12972
all 12973
all 12974
imp 403 1186
imp 6706 12976
imp 6682 12977
imp 9131 12978
imp 11738 12979
all 12980
all 12981
all 12982
imp 6717 1102
imp 6784 1190
imp 12985 89
imp 12986 89
imp 6760 12987
imp 12988 89
imp 12989 89
imp 6726 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 6724 13004
imp 13005 89
imp 12984 13006
imp 13007 89
imp 6285 1443
imp 6251 13009
imp 6217 13010
imp 13008 13011
all 13012
all 13013
all 13014
all 13015
= 6823 375
imp 13017 89
all 13018
imp 13019 89
imp 13020 1102
= 1104 1148
imp 13022 89
all 13023
imp 13024 89
= 1109 5081
imp 6869 1193
imp 13027 89
imp 13028 89
imp 13026 13029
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
imp 13025 13043
imp 13044 89
imp 13021 13045
imp 13046 89
= 1033 1119
imp 6355 1444
imp 13048 13049
imp 13047 13050
all 13051
all 13052
all 13053
all 13054
all 13055
spec 1453 337 2512
spec 13056 375 13057
spec 13016 127 13058
spec 12983 296 13059
spec 12975 17 13060
spec 12966 5 13061
spec 12957 12070 13062
mp 9155 13063 2512
= 12949 1
subst 12729 12452 12460 12573 12571
= 12949 7361
refl 12947
law 13068
subst 13067 296 12578 12624 13069
subst 13065 12582 12460 12597 13070
subst 13065 12460 12452 13066 13071
subst 13065 12452 337 2512 13072
mp 12948 13064 13073
mp 1796 13074 2512
mp 1820 13075 2512
mp 12099 13076 12701
refl 12707
law 13078
subst 12946 12707 17 13077 13079
* 376 1
+ 12723 13081
= 13082 12725
= 1 12716
= 12452 337
imp 10791 8736
imp 5659 8747
imp 13087 89
imp 13088 89
imp 6682 13089
imp 13090 89
imp 13091 89
imp 10798 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 10796 13106
imp 13107 89
imp 13086 13108
imp 13109 89
= 5193 299
imp 13111 89
all 13112
imp 13113 89
imp 13114 1102
= 5074 327
imp 13116 89
all 13117
imp 13118 89
= 5079 1156
imp 5155 1190
imp 13121 89
imp 13122 89
imp 6251 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13119 13140
imp 13141 89
imp 13115 13142
imp 13143 89
= 12454 298
* 12154 127
= 13146 112
imp 5496 13147
imp 5037 13148
imp 6088 13149
imp 13145 13150
imp 13144 13151
= 5335 1043
imp 13153 89
all 13154
imp 13155 89
imp 13156 5072
= 5193 253
imp 13158 89
all 13159
imp 13160 89
= 5198 1119
imp 5260 5161
imp 13163 89
imp 13164 89
imp 6355 13165
imp 13166 89
imp 13167 89
imp 13162 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13161 13182
imp 13183 89
imp 13157 13184
imp 13185 89
+ 299 337
= 13187 327
imp 4448 8865
imp 3311 13189
imp 6428 13190
imp 13188 13191
imp 13186 13192
all 13193
= 5512 1511
imp 13195 89
all 13196
imp 13197 89
imp 13198 5191
= 5335 1035
imp 13200 89
all 13201
imp 13202 89
= 5340 1148
imp 5402 5266
imp 13205 89
imp 13206 89
imp 6481 13207
imp 13208 89
imp 13209 89
imp 13204 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13203 13224
imp 13225 89
imp 13199 13226
imp 13227 89
+ 1043 298
= 13229 253
imp 6168 2046
imp 3495 13231
imp 1147 13232
imp 13230 13233
imp 13228 13234
all 13235
all 13236
= 5674 1476
imp 13238 89
all 13239
imp 13240 89
imp 13241 5333
= 5512 1156
imp 13243 89
all 13244
imp 13245 89
= 5517 1111
imp 5579 5408
imp 13248 89
imp 13249 89
imp 6608 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13246 13267
imp 13268 89
imp 13242 13269
imp 13270 89
imp 5659 9256
imp 6682 13272
imp 10798 13273
imp 13271 13274
all 13275
all 13276
all 13277
= 5786 1157
imp 13279 89
all 13280
imp 13281 89
imp 13282 1102
= 5674 1119
imp 13284 89
all 13285
imp 13286 89
= 5679 5119
imp 6760 12371
imp 13289 89
imp 13290 89
imp 13288 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13287 13305
imp 13306 89
imp 13283 13307
imp 13308 89
imp 5155 1443
imp 6251 13310
imp 13120 13311
imp 13309 13312
all 13313
all 13314
all 13315
all 13316
spec 13056 376 13057
spec 13317 112 13318
spec 13278 234 13319
spec 13237 17 13320
spec 13194 377 13321
spec 13152 1 13322
mp 13110 13323 2512
mp 13085 13324 2512
mp 1796 13325 2512
mp 12125 13326 12669
mp 4389 13327 2512
refl 12710
law 13329
subst 13084 12710 17 13328 13330
subst 13083 17 12710 13331 12937
subst 12945 17 12707 13080 13332
subst 12719 12722 4527 12942 13333
* 5 2935
* 1 13335
* 234 375
* 112 13337
* 5 13338
* 1 13339
* 5 4557
* 1 13341
* 1 3686
* 127 234
* 5 13344
* 1 13345
* 127 13337
* 5 13347
* 1 13348
* 127 375
* 5 13350
* 1 13351
+ 13349 13352
+ 13346 13353
+ 13343 13354
+ 13342 13355
+ 13340 13356
+ 13336 13357
+ 9317 13358
= 1 12718
+ 13340 13342
+ 13336 13361
+ 9317 13362
+ 13355 13363
* 17 13337
* 5 13365
* 375 337
* 234 13367
* 17 13368
* 5 13369
+ 13370 4536
+ 13366 13371
+ 4533 13372
* 5 2586
* 17 13350
* 5 13375
* 127 13367
* 17 13377
* 5 13378
* 127 337
* 17 13380
* 5 13381
+ 13379 13382
+ 13376 13383
+ 13374 13384
+ 13373 13385
= 13386 1
+ 13342 13354
+ 13340 13388
+ 13336 13389
+ 9317 13390
+ 13343 13391
+ 13382 13372
+ 13379 13393
+ 13376 13394
+ 13374 13395
+ 4533 13396
= 13397 1
+ 13343 13390
+ 9317 13399
+ 4533 13395
+ 13374 13401
+ 13374 1
= 13402 13403
= 13401 1
+ 13343 13389
+ 13336 13406
+ 4533 13394
+ 13376 13408
+ 13376 1
= 13409 13410
= 13408 1
+ 13343 13388
+ 13340 13413
+ 4533 13393
+ 13379 13415
+ 13379 1
= 13416 13417
+ 13382 1
+ 4533 13419
+ 4533 1
+ 13382 13421
= 13420 13422
+ 4558 8
+ 5 4560
= 13424 13425
all 13426
spec 34 13343 2512
spec 13427 13342 13428
spec 13423 13354 13429
refl 13414
law 13431
subst 13418 13413 13356 13430 13432
+ 4533 13417
+ 13379 13421
= 13434 13435
spec 13427 13340 13428
spec 13436 13388 13437
subst 13412 13414 13357 13433 13438
refl 13407
law 13440
subst 13411 13406 13357 13439 13441
+ 4533 13410
+ 13376 13421
= 13443 13444
spec 13427 13336 13428
spec 13445 13389 13446
subst 13405 13407 13358 13442 13447
refl 13400
law 13449
subst 13404 13399 13358 13448 13450
+ 4533 13403
+ 13374 13421
= 13452 13453
spec 13427 9317 13428
spec 13454 13390 13455
subst 13398 13400 13359 13451 13456
+ 13354 13363
+ 13343 13458
+ 13372 13385
+ 4533 13460
= 13461 13421
= 13460 1
+ 13342 13353
+ 13340 13464
+ 13336 13465
+ 9317 13466
+ 13346 13467
+ 13382 13371
+ 13379 13469
+ 13376 13470
+ 13374 13471
+ 13366 13472
= 13473 1
+ 13346 13466
+ 9317 13475
+ 13366 13471
+ 13374 13477
= 13478 13403
= 13477 1
+ 13346 13465
+ 13336 13481
+ 13366 13470
+ 13376 13483
= 13484 13410
= 13483 1
+ 13346 13464
+ 13340 13487
+ 13366 13469
+ 13379 13489
= 13490 13417
+ 13366 13419
+ 13366 1
+ 13382 13493
= 13492 13494
* 112 13367
* 17 13496
+ 13497 8
+ 13497 1
+ 5 13499
= 13498 13500
all 13501
spec 34 13346 2512
spec 13502 13342 13503
spec 13495 13353 13504
refl 13488
law 13506
subst 13491 13487 13388 13505 13507
+ 13366 13417
+ 13379 13493
= 13509 13510
spec 13502 13340 13503
spec 13511 13464 13512
subst 13486 13488 13389 13508 13513
refl 13482
law 13515
subst 13485 13481 13389 13514 13516
+ 13366 13410
+ 13376 13493
= 13518 13519
spec 13502 13336 13503
spec 13520 13465 13521
subst 13480 13482 13390 13517 13522
refl 13476
law 13524
subst 13479 13475 13390 13523 13525
+ 13366 13403
+ 13374 13493
= 13527 13528
spec 13502 9317 13503
spec 13529 13466 13530
subst 13474 13476 13391 13526 13531
+ 13353 13363
+ 13346 13533
+ 13371 13385
+ 13366 13535
= 13536 13493
= 13535 1
+ 13342 13352
+ 13340 13539
+ 13336 13540
+ 9317 13541
+ 13349 13542
+ 13382 4536
+ 13379 13544
+ 13376 13545
+ 13374 13546
+ 13370 13547
= 13548 1
+ 13349 13541
+ 9317 13550
+ 13370 13546
+ 13374 13552
= 13553 13403
= 13552 1
+ 13349 13540
+ 13336 13556
+ 13370 13545
+ 13376 13558
= 13559 13410
= 13558 1
+ 13349 13539
+ 13340 13562
+ 13370 13544
+ 13379 13564
= 13565 13417
+ 13370 13419
+ 13370 1
+ 13382 13568
= 13567 13569
* 337 298
* 375 13571
* 112 13572
* 17 13573
+ 13574 8
+ 13574 1
+ 5 13576
= 13575 13577
all 13578
spec 34 13349 2512
spec 13579 13342 13580
spec 13570 13352 13581
refl 13563
law 13583
subst 13566 13562 13464 13582 13584
+ 13370 13417
+ 13379 13568
= 13586 13587
spec 13579 13340 13580
spec 13588 13539 13589
subst 13561 13563 13465 13585 13590
refl 13557
law 13592
subst 13560 13556 13465 13591 13593
+ 13370 13410
+ 13376 13568
= 13595 13596
spec 13579 13336 13580
spec 13597 13540 13598
subst 13555 13557 13466 13594 13599
refl 13551
law 13601
subst 13554 13550 13466 13600 13602
+ 13370 13403
+ 13374 13568
= 13604 13605
spec 13579 9317 13580
spec 13606 13541 13607
subst 13549 13551 13467 13603 13608
+ 13352 13363
+ 13349 13610
+ 4536 13385
+ 13370 13612
= 13613 13568
= 13612 1
+ 13352 13362
+ 9317 13616
+ 4536 13384
+ 13374 13618
= 13619 13403
= 13618 1
+ 13352 13361
+ 13336 13622
+ 4536 13383
+ 13376 13624
= 13625 13410
= 13624 1
+ 13352 13342
+ 13340 13628
+ 4536 13382
+ 13379 13630
= 13631 13417
+ 4536 1
+ 1 4536
= 13633 13634
spec 15 13352 2512
spec 13635 13342 13636
refl 13629
law 13638
subst 13632 13628 13539 13637 13639
+ 4536 13417
+ 13379 13633
= 13641 13642
* 112 4544
* 17 13644
+ 13645 8
+ 13645 1
+ 5 13647
= 13646 13648
all 13649
spec 34 13352 2512
spec 13650 13340 13651
spec 13643 13342 13652
subst 13627 13629 13540 13640 13653
refl 13623
law 13655
subst 13626 13622 13540 13654 13656
+ 4536 13410
+ 13376 13633
= 13658 13659
spec 13650 13336 13651
spec 13660 13361 13661
subst 13621 13623 13541 13657 13662
refl 13617
law 13664
subst 13620 13616 13541 13663 13665
+ 4536 13403
+ 13374 13633
= 13667 13668
spec 13650 9317 13651
spec 13669 13362 13670
subst 13615 13617 13542 13666 13671
refl 13611
law 13673
subst 13614 13610 13542 13672 13674
+ 13371 1
+ 13370 13633
= 13676 13677
+ 13574 5
+ 13679 1
= 13680 13575
all 13681
spec 23 13349 2512
spec 13682 13352 13683
spec 13678 13363 13684
subst 13538 13611 13543 13675 13685
subst 13538 13543 13467 13609 13686
refl 13534
law 13688
subst 13537 13533 13467 13687 13689
+ 13372 1
+ 13366 13676
= 13691 13692
+ 13497 5
+ 13694 1
= 13695 13498
all 13696
spec 23 13346 2512
spec 13697 13353 13698
spec 13693 13363 13699
subst 13463 13534 13468 13690 13700
subst 13463 13468 13391 13532 13701
refl 13459
law 13703
subst 13462 13458 13391 13702 13704
+ 13373 1
+ 4533 13691
= 13706 13707
+ 4558 5
+ 13709 1
= 13710 13424
all 13711
spec 23 13343 2512
spec 13712 13354 13713
spec 13708 13363 13714
subst 13387 13459 13392 13705 13715
subst 13387 13392 13359 13457 13716
+ 13355 12711
+ 13373 12717
= 13719 13706
= 12717 1
+ 9317 13342
* 12578 13722
+ 13374 13382
* 12474 13724
= 13725 1
+ 13336 13340
+ 13722 13727
+ 13376 13379
+ 13724 13729
= 13730 1
+ 13342 13727
+ 9317 13732
+ 13382 13729
+ 13374 13734
= 13735 13403
= 13734 1
+ 13342 13340
+ 13336 13738
+ 13382 13379
+ 13376 13740
= 13741 13410
+ 1 13382
= 13419 13743
spec 15 13342 2512
spec 13744 13340 13745
refl 13739
law 13747
subst 13742 13738 13361 13746 13748
+ 13382 13410
+ 13376 13419
= 13750 13751
* 234 298
* 112 13753
* 17 13754
+ 13755 8
+ 13755 1
+ 5 13757
= 13756 13758
all 13759
spec 34 13342 2512
spec 13760 13336 13761
spec 13752 13340 13762
subst 13737 13739 13362 13749 13763
refl 13733
law 13765
subst 13736 13732 13362 13764 13766
+ 13724 1
+ 13374 13419
= 13768 13769
* 17 2935
+ 13771 5
+ 13772 1
+ 13771 8
= 13773 13774
all 13775
spec 23 9317 2512
spec 13776 13342 13777
spec 13770 13727 13778
subst 13731 13733 13363 13767 13779
* 51 13722
* 234 13722
+ 13781 13782
* 51 13724
* 375 13724
+ 13784 13785
= 13786 1
+ 13722 13782
+ 13724 13785
= 13789 13768
= 13785 1
* 234 9317
* 234 13342
+ 13792 13793
* 375 13374
* 375 13382
+ 13795 13796
= 13797 1
+ 13336 13793
+ 13376 13796
= 13800 13410
= 13796 1
* 234 13341
* 1 13803
* 375 13381
* 5 13805
= 13806 59
= 13805 1
* 234 4557
* 5 13809
* 375 13380
* 17 13811
= 13812 70
= 13811 1
* 2935 375
* 13350 1
* 127 4578
= 13816 13817
* 3864 1
* 234 59
= 13819 13820
all 13821
spec 86 112 2512
spec 13822 234 13823
spec 13818 375 13824
* 234 112
* 13826 375
* 375 127
* 13828 337
= 13829 7068
spec 4595 112 4596
refl 13827
law 13832
subst 13830 13826 2935 13831 13833
= 1 13829
* 13828 1
* 375 2606
= 13836 13837
spec 4609 112 4610
spec 13838 375 13839
subst 13835 13827 13809 13840 13833
subst 13814 13827 13815 13834 13841
subst 13814 13815 13338 13825 13842
refl 13810
law 13844
subst 13813 13809 13338 13843 13845
* 4619 4557
spec 4624 4557 4630
* 3864 4557
* 4633 13380
* 1 13380
= 13850 13851
refl 13849
law 13853
subst 13852 3864 4619 4637 13854
= 1 13850
spec 4644 4557 4645
subst 13856 13849 13803 13857 13854
subst 13808 13849 13847 13855 13858
subst 13808 13847 13810 13848 13859
subst 13808 13810 13339 13846 13860
refl 13804
law 13862
subst 13807 13803 13339 13861 13863
* 1 234
* 13865 13341
* 7239 1
* 5 4578
= 13867 13868
spec 85 234 9324
spec 13869 13341 13870
* 2624 13341
* 7246 13381
* 1 13381
= 13873 13874
spec 4595 1 4596
refl 13872
law 13877
subst 13875 2624 13865 13876 13878
= 1 13873
* 7246 1
* 375 59
= 13881 13882
spec 4609 1 4610
spec 13883 13341 13884
subst 13880 13872 13793 13885 13878
subst 13802 13872 13866 13879 13886
subst 13802 13866 13804 13871 13887
subst 13802 13804 13340 13864 13888
refl 13799
law 13890
subst 13801 13793 13340 13889 13891
+ 1 13796
= 13797 13893
= 13795 1
* 234 2537
* 1 13896
* 375 2586
* 5 13898
= 13899 59
= 13898 1
* 5 13826
* 17 13828
= 13903 70
refl 13902
law 13905
subst 13904 13826 2935 13831 13906
* 4619 112
spec 4624 112 4630
* 3864 112
* 4633 127
= 13911 2607
refl 13910
law 13913
subst 13912 3864 4619 4637 13914
= 1 13911
spec 4644 112 4645
subst 13916 13910 13896 13917 13914
subst 13901 13910 13908 13915 13918
subst 13901 13908 13902 13909 13919
subst 13901 13902 13335 13907 13920
refl 13897
law 13922
subst 13900 13896 13335 13921 13923
* 13865 2537
spec 13869 2537 13870
* 2624 2537
* 7246 2586
* 1 2586
= 13928 13929
refl 13927
law 13931
subst 13930 2624 13865 13876 13932
= 1 13928
spec 13883 2537 13884
subst 13934 13927 13792 13935 13932
subst 13895 13927 13925 13933 13936
subst 13895 13925 13897 13926 13937
subst 13895 13897 13336 13924 13938
refl 13794
law 13940
subst 13894 13792 13336 13939 13941
subst 13798 13799 13727 13892 13942
* 375 13403
+ 13795 4578
= 13944 13945
spec 4787 9317 4788
spec 13946 13342 13947
subst 13791 13794 13727 13943 13948
refl 13788
law 13950
subst 13790 13782 13727 13949 13951
+ 1 13785
= 13786 13953
= 13784 1
* 51 9317
* 51 13342
+ 13956 13957
* 51 13374
* 51 13382
+ 13959 13960
= 13961 1
+ 9317 13957
+ 13374 13960
= 13964 13403
spec 56 13342 2512
refl 13963
law 13967
subst 13965 13957 13342 13966 13968
+ 1 13960
= 13961 13970
spec 56 9317 2512
refl 13958
law 13973
subst 13971 13956 9317 13972 13974
subst 13962 13963 13722 13969 13975
* 51 13403
+ 13959 55
= 13977 13978
spec 2807 9317 2808
spec 13979 13342 13980
subst 13955 13958 13722 13976 13981
refl 13783
law 13983
subst 13954 13781 13722 13982 13984
subst 13787 13788 13728 13952 13985
spec 12893 13722 12894
subst 13726 13783 13728 13986 13987
subst 13726 13728 13363 13780 13988
* 12578 12710
* 12474 12716
= 13991 12891
= 12716 1
* 1 7239
+ 64 13994
* 13995 112
* 4828 127
= 13997 1
* 13994 112
+ 8772 13999
* 4564 127
+ 9093 14001
= 14002 1
+ 9317 13999
+ 13374 14001
= 14005 13403
= 14001 1
* 7239 112
* 1 14008
* 4563 127
* 5 14010
= 14011 59
= 14010 1
* 5 4590
* 337 127
* 17 14015
= 14016 70
spec 7216 112 7217
refl 14014
law 14019
subst 14017 4590 4557 14018 14020
spec 7243 112 7244
subst 14013 14014 13341 14021 14022
refl 14009
law 14024
subst 14012 14008 13341 14023 14025
* 4564 1
* 5 7241
= 14027 14028
spec 85 7239 9324
spec 14029 112 14030
subst 14007 14009 13342 14026 14031
refl 14004
law 14033
subst 14006 13999 13342 14032 14034
+ 1 14001
= 14002 14036
refl 14000
law 14038
subst 14037 8772 9317 9326 14039
subst 14003 14004 13722 14035 14040
* 4828 1
+ 9321 14027
= 14042 14043
+ 4546 5
* 14045 1
+ 4879 59
= 14046 14047
all 14048
spec 80 64 2512
spec 14049 13994 14050
spec 14044 112 14051
subst 13998 14000 13722 14041 14052
= 12716 2607
= 4528 1
+ 5 7239
* 14056 1
= 4905 1
+ 59 13867
= 4910 1
+ 64 13867
+ 4542 1
= 4914 14062
= 4909 1
* 5 4594
= 4919 1
* 64 375
spec 9323 375 9325
= 4924 7068
refl 2045
law 14070
subst 14069 59 64 9330 14071
= 1 4924
spec 4628 1 4629
spec 84 375 14074
subst 14073 2045 14065 14075 14071
subst 14066 2045 14067 14072 14076
subst 14066 14067 13994 14068 14077
= 4939 70
spec 7216 1 7217
refl 13868
law 14081
subst 14079 4578 4594 14080 14082
spec 7243 1 7244
subst 14064 13868 14065 14083 14084
subst 14064 14065 13994 14078 14085
refl 14061
law 14087
subst 14063 13867 13994 14086 14088
+ 1 4909
= 4910 14090
refl 14059
law 14092
subst 14091 59 64 9330 14093
subst 14060 14061 13995 14089 14094
* 4904 1
+ 70 7241
= 14096 14097
* 135 1
+ 478 59
= 14099 14100
all 14101
spec 80 5 2512
spec 14102 7239 14103
spec 14098 1 14104
subst 14058 14059 13995 14095 14105
= 4528 64
= 4527 1
* 12474 5
= 4971 1
+ 238 7246
= 4974 1
+ 5 7246
= 4977 25
refl 14113
law 14115
subst 14114 7246 7239 7251 14116
+ 1 4657
= 4974 14118
refl 14111
law 14120
subst 14119 238 5 2667 14121
subst 14112 14113 14056 14117 14122
spec 12927 5 12928
subst 14110 14111 14056 14123 14124
= 4527 2699
refl 377
law 14127
subst 14126 376 12474 12569 14128
subst 14108 14109 14056 14125 14129
refl 12709
law 14131
subst 14107 377 14056 14130 14132
subst 14055 14057 13995 14106 14133
subst 14054 12709 13995 14134 13330
subst 13993 13996 13722 14053 14135
refl 13990
law 14137
subst 13992 12710 13722 14136 14138
* 1 12716
= 12717 14140
refl 12711
law 14142
subst 14141 296 12578 12624 14143
subst 13721 13990 13723 14139 14144
subst 13721 13723 13363 13989 14145
refl 13718
law 14147
subst 13720 12711 13363 14146 14148
+ 1 12717
= 12718 14150
= 12715 1
+ 13343 13346
* 12474 14153
+ 4533 13366
* 4766 14155
= 14156 1
+ 14153 13353
+ 14155 1
+ 4533 13493
= 14159 14160
spec 13712 13346 13713
spec 14161 13353 14162
* 51 14153
* 375 14153
+ 14164 14165
* 51 14155
* 337 14155
+ 14167 14168
= 14169 1
+ 14153 14165
+ 14155 14168
= 14172 14159
= 14168 1
+ 13352 13349
spec 13635 13349 13636
* 375 13343
* 375 13346
+ 14177 14178
* 337 4533
* 337 13366
+ 14180 14181
= 14182 1
+ 13352 14178
+ 4536 14181
= 14185 13633
= 14181 1
* 375 13345
* 1 14188
* 337 13365
* 5 14190
= 14191 59
= 14190 1
* 375 13344
* 5 14194
* 337 13337
* 17 14196
= 14197 70
= 14196 1
* 375 234
* 127 14200
* 337 375
* 234 14202
= 14203 2624
spec 7216 234 7217
refl 14201
law 14206
subst 14204 14200 13337 14205 14207
* 13350 234
* 4534 1
* 234 4746
= 14210 14211
all 13883
spec 86 127 2512
spec 14213 375 14214
spec 14212 234 14215
* 13828 234
* 4850 375
= 14218 4594
spec 7216 127 7217
refl 14217
law 14221
subst 14219 13828 13350 14220 14222
= 1 14218
* 4850 1
* 337 2624
= 14225 14226
spec 7229 127 7230
spec 14227 234 14228
subst 14224 14217 14194 14229 14222
subst 14199 14217 14209 14223 14230
subst 14199 14209 14201 14216 14231
subst 14199 14201 13347 14208 14232
refl 14195
law 14234
subst 14198 14194 13347 14233 14235
* 7239 13344
spec 7243 13344 7244
* 7246 13344
* 4657 13337
* 1 13337
= 14240 14241
refl 14239
law 14243
subst 14242 7246 7239 7251 14244
= 1 14240
spec 7258 13344 7259
subst 14246 14239 14188 14247 14244
subst 14193 14239 14237 14245 14248
subst 14193 14237 14195 14238 14249
subst 14193 14195 13348 14236 14250
refl 14189
law 14252
subst 14192 14188 13348 14251 14253
* 4594 13345
* 4669 1
* 5 4746
= 14256 14257
spec 85 375 9324
spec 14258 13345 14259
* 4578 13345
* 4605 13365
* 1 13365
= 14262 14263
refl 14261
law 14265
subst 14264 4578 4594 14080 14266
= 1 14262
spec 7229 1 7230
spec 4608 13345 14269
subst 14268 14261 14178 14270 14266
subst 14187 14261 14255 14267 14271
subst 14187 14255 14189 14260 14272
subst 14187 14189 13349 14254 14273
refl 14184
law 14275
subst 14186 14178 13349 14274 14276
+ 1 14181
= 14182 14278
= 14180 1
* 375 3686
* 1 14281
* 337 3702
* 5 14283
= 14284 59
= 14283 1
* 5 13828
= 4851 70
refl 14287
law 14289
subst 14288 13828 13350 14220 14290
* 7239 127
spec 7243 127 7244
* 7246 127
* 4657 234
= 14295 13865
refl 14294
law 14297
subst 14296 7246 7239 7251 14298
= 1 14295
spec 7258 127 7259
subst 14300 14294 14281 14301 14298
subst 14286 14294 14292 14299 14302
subst 14286 14292 14287 14293 14303
subst 14286 14287 13351 14291 14304
refl 14282
law 14306
subst 14285 14281 13351 14305 14307
* 4594 3686
spec 14258 3686 14259
* 4578 3686
* 4605 3702
* 1 3702
= 14312 14313
refl 14311
law 14315
subst 14314 4578 4594 14080 14316
= 1 14312
spec 4608 3686 14269
subst 14318 14311 14177 14319 14316
subst 14280 14311 14309 14317 14320
subst 14280 14309 14282 14310 14321
subst 14280 14282 13352 14308 14322
refl 14179
law 14324
subst 14279 14177 13352 14323 14325
subst 14183 14184 14175 14277 14326
* 337 13421
+ 14180 4746
= 14328 14329
* 298 8
+ 7101 4662
= 14331 14332
all 14333
spec 74 375 2512
spec 14334 13343 14335
spec 14330 13346 14336
subst 14174 14179 14175 14327 14337
subst 14174 14175 13353 14176 14338
refl 14171
law 14340
subst 14173 14165 13353 14339 14341
+ 1 14168
= 14169 14343
= 14167 1
* 51 13343
* 51 13346
+ 14346 14347
* 51 4533
* 51 13366
+ 14349 14350
= 14351 1
+ 13343 14347
+ 4533 14350
= 14354 13421
spec 56 13346 2512
refl 14353
law 14357
subst 14355 14347 13346 14356 14358
+ 1 14350
= 14351 14360
spec 56 13343 2512
refl 14348
law 14363
subst 14361 14346 13343 14362 14364
subst 14352 14353 14153 14359 14365
* 51 13421
+ 14349 55
= 14367 14368
spec 2807 13343 2808
spec 14369 13346 14370
subst 14345 14348 14153 14366 14371
refl 14166
law 14373
subst 14344 14164 14153 14372 14374
subst 14170 14171 14158 14342 14375
spec 12927 14153 12928
subst 14157 14166 14158 14376 14377
subst 14157 14158 13355 14163 14378
* 12474 12707
* 4766 12714
= 14381 12925
= 12714 1
* 1 4619
+ 64 14384
* 14385 127
+ 4542 7017
* 14387 234
= 14388 1
* 64 127
* 14384 127
+ 14390 14391
* 7017 234
+ 4833 14393
= 14394 1
+ 13343 14391
+ 4533 14393
= 14397 13421
= 14393 1
* 4619 127
* 1 14400
* 4621 234
* 5 14402
= 14403 59
= 14402 1
* 234 127
* 5 14406
* 17 14200
= 14408 70
spec 4595 127 4596
refl 14407
law 14411
subst 14409 14406 13344 14410 14412
spec 4624 127 4630
subst 14405 14407 13345 14413 14414
refl 14401
law 14416
subst 14404 14400 13345 14415 14417
* 7017 1
* 5 4622
= 14419 14420
spec 85 4619 9324
spec 14421 127 14422
subst 14399 14401 13346 14418 14423
refl 14396
law 14425
subst 14398 14391 13346 14424 14426
+ 1 14393
= 14394 14428
spec 9323 127 9325
refl 14392
law 14431
subst 14429 14390 13343 14430 14432
subst 14395 14396 14153 14427 14433
* 14387 1
+ 9321 14419
= 14435 14436
spec 14049 14384 14050
spec 14437 127 14438
subst 14389 14392 14153 14434 14439
= 12714 13865
= 12713 1
+ 1 13865
* 5 14443
* 17 14056
= 14445 1
* 5 13865
+ 59 14447
* 17 7239
+ 69 14449
= 14450 1
+ 64 14447
+ 4542 14449
= 14453 14062
= 14449 1
* 64 234
spec 9323 234 9325
= 4518 4594
refl 1539
law 14459
subst 14458 59 64 9330 14460
= 1 4518
spec 84 234 14074
subst 14462 1539 14447 14463 14460
subst 14455 1539 14456 14461 14464
subst 14455 14456 14384 14457 14465
refl 14452
law 14467
subst 14454 14447 14384 14466 14468
+ 1 14449
= 14450 14470
refl 14448
law 14472
subst 14471 59 64 9330 14473
subst 14451 14452 14385 14469 14474
* 112 8
+ 148 478
= 14476 14477
all 14478
spec 74 5 2512
spec 14479 1 14480
spec 72 13865 14481
subst 14446 14448 14385 14475 14482
= 12713 70
= 377 1
* 12578 1
= 14109 1
+ 55 2624
= 14111 1
+ 1 2624
= 14113 8
refl 14490
law 14492
subst 14491 2624 13865 13876 14493
+ 1 7246
= 14111 14495
refl 14488
law 14497
subst 14496 55 1 3743 14498
subst 14489 14490 14443 14494 14499
spec 12893 1 12894
subst 14487 14488 14443 14500 14501
= 377 64
refl 12070
law 14504
subst 14503 296 12578 12624 14505
subst 14485 14486 14443 14502 14506
refl 12706
law 14508
subst 14484 12070 14443 14507 14509
subst 14442 14444 14385 14483 14510
subst 14441 12706 14385 14511 13079
subst 14383 14386 14153 14440 14512
refl 14380
law 14514
subst 14382 12707 14153 14513 14515
* 1 12714
= 12715 14517
refl 12708
law 14519
subst 14518 376 12474 12569 14520
subst 14152 14380 14154 14516 14521
subst 14152 14154 13355 14379 14522
refl 12712
law 14524
subst 14151 12708 13355 14523 14525
subst 12719 13718 13364 14149 14526
subst 12719 13364 13359 13717 14527
subst 13360 12712 13359 14528 14525
* 5 13337
* 1 14530
+ 14531 13994
+ 14384 14532
+ 64 14533
+ 112 127
* 14534 14535
* 17 13367
* 5 14537
+ 14538 4564
+ 7017 14539
+ 4542 14540
* 14541 8774
= 14542 1
+ 9317 13343
+ 14544 13390
+ 13374 4533
+ 14546 13395
= 14547 1
+ 14546 1
= 14549 13453
spec 13776 13343 13777
spec 14550 13390 14551
subst 14548 13400 13359 13451 14552
* 64 14535
* 14533 14535
+ 14554 14555
* 4542 8774
* 14540 8774
+ 14557 14558
= 14559 1
+ 14544 14555
+ 14546 14558
= 14562 14549
= 14558 1
+ 13336 13346
+ 14565 13465
+ 13376 13366
+ 14567 13470
= 14568 1
+ 14567 1
= 14570 13519
* 112 4534
* 17 14572
+ 14573 5
+ 14574 1
+ 14573 8
= 14575 14576
all 14577
spec 23 13336 2512
spec 14578 13346 14579
spec 14571 13465 14580
subst 14569 13482 13390 13517 14581
* 14384 14535
* 14532 14535
+ 14583 14584
* 7017 8774
* 14539 8774
+ 14586 14587
= 14588 1
+ 14565 14584
+ 14567 14587
= 14591 14570
= 14587 1
+ 13340 13349
+ 14594 13539
+ 13379 13370
+ 14596 13544
= 14597 1
+ 14596 1
= 14599 13587
* 234 13571
* 112 14601
* 17 14602
+ 14603 5
+ 14604 1
+ 14603 8
= 14605 14606
all 14607
spec 23 13340 2512
spec 14608 13349 14609
spec 14600 13539 14610
subst 14598 13563 13465 13585 14611
* 14531 14535
* 13994 14535
+ 14613 14614
* 14538 8774
* 4564 8774
+ 14616 14617
= 14618 1
+ 14594 14614
+ 14596 14617
= 14621 14599
= 14617 1
* 13994 127
+ 13999 14624
+ 14001 4834
= 14626 1
+ 13342 14624
+ 13382 4834
= 14629 13419
= 4834 1
* 1 14292
= 4845 59
= 4844 1
subst 14634 14287 13351 14291 14293
refl 14632
law 14636
subst 14633 14292 13351 14635 14637
spec 14029 127 14030
subst 14631 14632 13352 14638 14639
refl 14628
law 14641
subst 14630 14624 13352 14640 14642
+ 1 4834
= 14626 14644
refl 14625
law 14646
subst 14645 13999 13342 14032 14647
subst 14627 14628 13539 14643 14648
* 4564 128
+ 14001 14027
= 14650 14651
* 4567 8
* 4567 5
+ 14654 4868
= 14653 14655
all 14656
spec 74 13994 2512
spec 14657 112 14658
spec 14652 127 14659
subst 14623 14625 13539 14649 14660
refl 14620
law 14662
subst 14622 14614 13539 14661 14663
+ 1 14617
= 14618 14665
= 14616 1
* 14531 112
* 14531 127
+ 14668 14669
* 14538 127
* 14538 234
+ 14671 14672
= 14673 1
+ 13340 14669
+ 13379 14672
= 14676 13417
= 14672 1
* 14530 127
* 1 14679
* 14537 234
* 5 14681
= 14682 59
= 14681 1
* 13337 127
* 5 14685
* 13367 234
* 17 14687
= 14688 70
= 14687 1
* 234 13350
* 375 4534
= 14692 1
* 13344 375
* 13337 1
* 234 4578
= 14695 14696
spec 14213 234 14214
spec 14697 375 14698
* 14406 375
* 14200 337
= 14701 7068
refl 14700
law 14703
subst 14702 14406 13344 14410 14704
= 1 14701
* 14200 1
* 375 2624
= 14707 14708
spec 4609 127 4610
spec 14709 375 14710
subst 14706 14700 14691 14711 14704
subst 14693 14700 14694 14705 14712
subst 14693 14694 13347 14699 14713
* 234 13828
* 375 4850
= 14716 4578
refl 14715
law 14718
subst 14717 13828 13350 14220 14719
* 13367 1
* 375 4746
= 14721 14722
spec 4609 375 4610
spec 14723 127 14724
subst 14690 14715 14691 14720 14725
subst 14690 14691 13347 14714 14726
refl 14686
law 14728
subst 14689 14685 13347 14727 14729
* 14537 1
* 17 14721
= 14731 14732
spec 4628 13337 4629
spec 14733 127 14734
subst 14684 14686 13348 14730 14735
refl 14680
law 14737
subst 14683 14679 13348 14736 14738
* 14538 1
* 5 14731
= 14740 14741
spec 85 14530 9324
spec 14742 127 14743
subst 14678 14680 13349 14739 14744
refl 14675
law 14746
subst 14677 14669 13349 14745 14747
+ 1 14672
= 14673 14749
= 14671 1
* 14530 112
* 1 14752
* 14537 127
* 5 14754
= 14755 59
= 14754 1
* 13337 112
* 5 14758
* 13367 127
* 17 14760
= 14761 70
= 14760 1
* 234 4590
* 375 14015
= 14765 4578
refl 14764
law 14767
subst 14766 4590 4557 14018 14768
spec 14723 112 14724
subst 14763 14764 13809 14769 14770
subst 14763 13809 13338 13843 14771
refl 14759
law 14773
subst 14762 14758 13338 14772 14774
spec 14733 112 14734
subst 14757 14759 13339 14775 14776
refl 14753
law 14778
subst 14756 14752 13339 14777 14779
spec 14742 112 14743
subst 14751 14753 13340 14780 14781
refl 14670
law 14783
subst 14750 14668 13340 14782 14784
subst 14674 14675 14594 14748 14785
* 14538 128
+ 14671 14740
= 14787 14788
* 112 13571
* 17 14790
* 14791 8
* 14791 5
* 14791 1
+ 14793 14794
= 14792 14795
all 14796
spec 74 14531 2512
spec 14797 112 14798
spec 14789 127 14799
subst 14667 14670 14594 14786 14800
refl 14615
law 14802
subst 14666 14613 14594 14801 14803
subst 14619 14620 14595 14664 14804
* 14539 1
+ 14740 14027
= 14806 14807
+ 14791 5
* 14809 1
+ 14794 59
= 14810 14811
all 14812
spec 80 14531 2512
spec 14813 13994 14814
spec 14808 14535 14815
subst 14593 14615 14595 14805 14816
subst 14593 14595 13465 14612 14817
refl 14590
law 14819
subst 14592 14584 13465 14818 14820
+ 1 14587
= 14588 14822
= 14586 1
* 14384 112
+ 14825 14391
* 7017 127
+ 14827 14393
= 14828 1
+ 13336 14391
+ 13376 14393
= 14831 13410
refl 14830
law 14833
subst 14832 14391 13346 14424 14834
= 14828 14428
= 14827 1
* 1 13908
* 4621 127
* 5 14839
= 14840 59
= 14839 1
subst 14842 13902 13335 13907 13909
refl 14838
law 14844
subst 14841 13908 13335 14843 14845
spec 14421 112 14422
subst 14837 14838 13336 14846 14847
refl 14826
law 14849
subst 14836 14825 13336 14848 14850
subst 14829 14830 14565 14835 14851
* 7017 128
+ 14827 14419
= 14853 14854
* 7025 8
* 7025 5
* 7025 1
+ 14857 14858
= 14856 14859
all 14860
spec 74 14384 2512
spec 14861 112 14862
spec 14855 127 14863
subst 14824 14826 14565 14852 14864
refl 14585
law 14866
subst 14823 14583 14565 14865 14867
subst 14589 14590 14566 14821 14868
* 14540 1
+ 14419 14806
= 14870 14871
+ 7025 5
* 14873 1
+ 14858 59
= 14874 14875
all 14876
spec 80 14384 2512
spec 14877 14532 14878
spec 14872 14535 14879
subst 14564 14585 14566 14869 14880
subst 14564 14566 13390 14582 14881
refl 14561
law 14883
subst 14563 14555 13390 14882 14884
+ 1 14558
= 14559 14886
= 14557 1
+ 8772 14390
+ 9093 4833
= 14890 1
+ 9317 14390
+ 13374 4833
= 14893 13403
refl 14892
law 14895
subst 14894 14390 13343 14430 14896
+ 1 4833
= 14890 14898
refl 14889
law 14900
subst 14899 8772 9317 9326 14901
subst 14891 14892 14544 14897 14902
* 4542 128
+ 9093 9321
= 14904 14905
* 4546 8
* 4546 5
+ 14908 4879
= 14907 14909
all 14910
spec 74 64 2512
spec 14911 112 14912
spec 14906 127 14913
subst 14888 14889 14544 14903 14914
refl 14556
law 14916
subst 14887 14554 14544 14915 14917
subst 14560 14561 14545 14885 14918
* 14541 1
+ 9321 14870
= 14920 14921
spec 14049 14533 14050
spec 14922 14535 14923
subst 14543 14556 14545 14919 14924
subst 14543 14545 13359 14553 14925
* 14534 233
* 14541 1686
= 14928 14920
= 2723 6056
spec 15 127 2512
spec 14930 112 14931
refl 14927
law 14933
subst 14929 233 14535 14932 14934
* 1 1686
= 12704 14936
= 12703 1
* 14056 14443
* 4904 14056
= 14940 1
+ 14385 14532
+ 14387 1
+ 7017 1
+ 4542 14944
= 14943 14945
+ 14045 1
+ 4546 8
= 14947 14948
all 14949
spec 23 64 2512
spec 14950 14384 14951
spec 14946 14532 14952
* 7239 14443
+ 14444 14954
* 4563 14056
+ 14445 14956
= 14957 1
+ 14385 14954
+ 14387 14956
= 14960 14943
= 14956 1
+ 13994 14531
+ 4564 1
+ 1 4564
= 14964 14965
spec 15 13994 2512
spec 14966 14531 14967
* 7239 13865
+ 13867 14969
* 4563 7239
+ 4909 14971
= 14972 1
+ 13994 14969
+ 4564 14971
= 14975 14964
= 14971 1
* 5 14241
* 5 13367
* 17 14979
= 14980 1
* 64 13337
spec 9323 13337 9325
* 59 13337
* 69 13367
* 1 13367
= 14985 14986
refl 14984
law 14988
subst 14987 59 64 9330 14989
= 1 14985
spec 84 13337 14074
subst 14991 14984 14978 14992 14989
subst 14981 14984 14982 14990 14993
subst 14981 14982 14531 14983 14994
* 375 13865
* 5 14996
* 337 7239
* 17 14998
= 14999 70
= 14998 1
* 1 14200
* 5 14202
= 15003 59
refl 15002
law 15005
subst 15004 14200 13337 14205 15006
* 4594 234
spec 14258 234 14259
* 4578 234
* 4605 375
= 15011 4594
refl 15010
law 15013
subst 15012 4578 4594 14080 15014
= 1 15011
spec 4608 234 14269
subst 15016 15010 14996 15017 15014
subst 15001 15010 15008 15015 15018
subst 15001 15008 15002 15009 15019
subst 15001 15002 14241 15007 15020
refl 14997
law 15022
subst 15000 14996 14241 15021 15023
spec 7243 13865 7244
subst 14977 14997 14978 15024 15025
subst 14977 14978 14531 14995 15026
refl 14974
law 15028
subst 14976 14969 14531 15027 15029
+ 1 14971
= 14972 15031
refl 14970
law 15033
subst 15032 13867 13994 14086 15034
subst 14973 14974 14963 15030 15035
* 4563 8
+ 4909 7241
= 15037 15038
* 4566 8
* 4566 5
+ 15041 4859
= 15040 15042
all 15043
spec 74 7239 2512
spec 15044 1 15045
spec 15039 13865 15046
subst 14962 14970 14963 15036 15047
subst 14962 14963 14532 14968 15048
refl 14959
law 15050
subst 14961 14954 14532 15049 15051
+ 1 14956
= 14957 15053
refl 14955
law 15055
subst 15054 14444 14385 14483 15056
subst 14958 14959 14942 15052 15057
spec 14098 14443 14104
subst 14941 14955 14942 15058 15059
subst 14941 14942 14534 14953 15060
* 14056 12070
* 4904 377
= 15063 14096
refl 15062
law 15065
subst 15064 12070 14443 14507 15066
* 1 377
= 12703 15068
refl 12071
law 15070
subst 15069 377 14056 14130 15071
subst 14938 15062 14939 15067 15072
subst 14938 14939 14534 15061 15073
refl 12072
law 15075
subst 14937 12071 14534 15074 15076
subst 12705 14927 14536 14935 15077
subst 12705 14536 13359 14926 15078
subst 12705 13359 12712 14529 15079
subst 12705 12712 4527 13334 15080
mp 12073 12702 15081
mp 12069 2512 15082
intro 15083
gen 15084
mp 4391 4392 15085
intro 15086
dne 15087
mp 12038 2512 15088
intro 15089
gen 15090
mp 4391 4392 15091
intro 15092
dne 15093
mp 12005 2512 15094
intro 15095
gen 15096
mp 4391 4392 15097
intro 15098
dne 15099
intro 15100
intro 15101
intro 15102
gen 15103
gen 15104
gen 15105
gen 15106
gen 15107
mp 1724 11980 15108
intro 15109
mp 1211 2512 2512
intro 15111
intro 15112
mp 1213 2512 15113
intro 15114
dne 15115
spec 1106 112 2512
mp 1034 15117 2512
intro 15118
mp 1108 15116 15119
= 11681 112
= 11682 127
* 127 112
* 15123 337
= 15124 234
* 14406 298
= 15126 375
* 14200 327
= 15128 1
= 1 337
= 5193 1122
imp 15131 89
all 15132
imp 15133 89
+ 1127 327
= 17 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
imp 15142 89
imp 1118 15143
imp 15144 89
imp 15145 89
imp 252 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
= 5335 6260
imp 15155 89
all 15156
imp 15157 89
+ 6265 253
= 17 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15158 15164
imp 15165 89
imp 15166 89
imp 6258 15167
imp 15168 89
imp 15169 89
imp 252 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
= 374 6260
imp 15179 89
all 15180
imp 15181 89
+ 6265 112
= 17 15183
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 15182 15188
imp 15189 89
imp 15190 89
imp 6258 15191
imp 15192 89
imp 15193 89
imp 252 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
= 337 1
imp 15202 15203
imp 15178 15204
= 374 6226
imp 15206 89
all 15207
imp 15208 89
+ 6231 112
= 17 15210
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 15209 15215
imp 15216 89
imp 15217 89
imp 6224 15218
imp 15219 89
imp 15220 89
imp 252 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 104
imp 6379 15230
all 15231
spec 1441 253 2512
spec 15232 375 15233
spec 15205 17 15234
mp 15154 15235 2512
mp 1147 15236 2512
refl 375
law 15238
subst 15130 375 17 15237 15239
* 13865 327
= 15241 112
= 1 375
= 5074 1159
imp 15244 89
all 15245
imp 15246 89
+ 1164 298
= 17 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15247 15253
imp 15254 89
imp 15255 89
imp 1155 15256
imp 15257 89
imp 15258 89
imp 252 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
= 374 1122
imp 15268 89
all 15269
imp 15270 89
+ 1127 112
= 17 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 15271 15277
imp 15278 89
imp 15279 89
imp 1118 15280
imp 15281 89
imp 15282 89
imp 252 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
= 375 1
imp 15291 15292
imp 15154 15293
imp 15202 104
imp 6285 15295
all 15296
spec 1441 327 2512
spec 15297 234 15298
spec 15294 5 15299
mp 15267 15300 2512
mp 1184 15301 2512
refl 234
law 15303
subst 15243 234 5 15302 15304
* 70 327
= 15306 112
= 1 234
= 1097 1513
imp 15309 89
all 15310
imp 15311 89
+ 1518 337
= 17 15313
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 15312 15318
imp 15319 89
imp 15320 89
imp 1510 15321
imp 15322 89
imp 15323 89
imp 252 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
= 5074 1478
imp 15333 89
all 15334
imp 15335 89
+ 1483 298
= 17 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15336 15342
imp 15343 89
imp 15344 89
imp 1475 15345
imp 15346 89
imp 15347 89
imp 252 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
= 234 1
imp 6168 15357
imp 15356 15358
imp 6112 104
imp 1184 15360
all 15361
spec 1441 337 2512
spec 15362 127 15363
spec 15359 1 15364
mp 15332 15365 2512
imp 734 292
all 15367
all 15368
s 2346
= 336 15370
imp 15371 89
all 15372
imp 15373 89
* 1 15370
+ 15375 127
= 17 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
imp 15383 89
imp 15369 15384
imp 15385 89
imp 15386 89
imp 252 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
+ 327 337
= 1109 15396
= 2857 4795
= 127 298
imp 15398 15399
= 6056 13
= 234 5
imp 15401 15402
all 15403
spec 46 112 2512
spec 15404 337 15405
spec 15400 327 15406
+ 253 127
= 15408 1
+ 253 298
= 1 15410
refl 15396
law 15412
subst 15411 15396 253 2512 15413
subst 15409 253 15396 15414 2512
mp 15397 15407 15415
subst 15395 112 337 15416 2512
mp 4448 15366 15417
refl 127
law 15419
subst 15308 127 1 15418 15420
subst 15307 1 127 15421 2512
subst 15242 5 234 15305 15422
subst 15129 17 375 15240 15423
intro 15424
mp 1186 2512 2512
intro 15426
intro 15427
mp 1188 2512 15428
intro 15429
dne 15430
mp 1186 15425 15431
intro 15432
mp 403 2512 2512
intro 15434
intro 15435
mp 1188 2512 15436
intro 15437
dne 15438
mp 403 15433 15439
intro 15440
mp 1189 2512 2512
intro 15442
intro 15443
mp 1191 2512 15444
intro 15445
dne 15446
mp 1189 15441 15447
intro 15448
mp 1184 2512 2512
intro 15450
intro 15451
mp 1191 2512 15452
intro 15453
dne 15454
mp 1184 15449 15455
intro 15456
mp 1192 2512 2512
intro 15458
intro 15459
mp 1194 2512 15460
intro 15461
dne 15462
mp 1192 15457 15463
intro 15464
mp 1147 2512 2512
intro 15466
intro 15467
mp 1194 2512 15468
intro 15469
dne 15470
mp 1147 15465 15471
intro 15472
mp 1195 2512 2512
intro 15474
intro 15475
mp 1197 2512 15476
intro 15477
dne 15478
mp 1195 15473 15479
intro 15480
mp 1110 2512 2512
intro 15482
intro 15483
mp 1197 2512 15484
intro 15485
dne 15486
mp 1110 15481 15487
intro 15488
mp 1198 15489 2512
mp 15127 2512 15490
intro 15491
gen 15492
mp 1200 2512 15493
intro 15494
dne 15495
mp 15125 2512 15496
intro 15497
gen 15498
mp 1203 2512 15499
intro 15500
dne 15501
mp 15122 2512 15502
intro 15503
gen 15504
mp 1206 2512 15505
intro 15506
dne 15507
mp 15121 2512 15508
intro 15509
gen 15510
mp 1209 15120 15511
intro 15512
dne 15513
intro 15514
intro 15515
intro 15516
intro 15517
intro 15518
gen 15519
gen 15520
gen 15521
gen 15522
gen 15523
gen 15524
gen 15525
mp 1454 15110 15526
intro 15527
= 336 11889
imp 15529 89
all 15530
imp 15531 89
+ 11894 127
= 17 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15532 15538
imp 15539 89
imp 15540 89
imp 11887 15541
imp 15542 89
imp 15543 89
imp 252 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 11914 104
imp 15552 15553
all 15554
all 15555
imp 1441 15556
all 15557
imp 1341 104
imp 1282 15559
all 15560
all 15561
ind 1441
spec 1343 5 2512
mp 1282 15564 2512
subst 11089 51 1 11875 15565
intro 15566
intro 15567
gen 15568
gen 15569
mp 15562 15563 15570
= 17 527
imp 15572 89
imp 403 15573
imp 15574 89
imp 15575 89
all 15576
= 169 299
imp 15578 89
all 15579
imp 15580 89
imp 15581 292
all 15582
all 15583
* 7544 5
s 15585
= 374 15586
imp 15587 89
all 15588
imp 15589 89
* 1 15586
+ 15591 112
= 17 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15590 15597
imp 15598 89
imp 15599 89
imp 15584 15600
imp 15601 89
imp 15602 89
imp 252 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
= 5 789
imp 15612 89
imp 4477 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15611 15618
spec 1412 17 2512
spec 15619 5 15620
mp 15552 15621 2512
= 17 789
imp 15623 89
imp 4477 15624
imp 15625 89
imp 15626 89
all 15627
= 336 15586
imp 15629 89
all 15630
imp 15631 89
+ 15591 127
= 17 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15632 15638
imp 15639 89
imp 15640 89
imp 15584 15641
imp 15642 89
imp 15643 89
imp 252 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
= 169 1043
imp 15653 89
all 15654
imp 15655 89
imp 15656 292
all 15657
all 15658
* 9424 5
s 15660
= 374 15661
imp 15662 89
all 15663
imp 15664 89
* 1 15661
+ 15666 112
= 17 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15665 15672
imp 15673 89
imp 15674 89
imp 15659 15675
imp 15676 89
imp 15677 89
imp 252 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
= 5 12070
imp 15687 89
imp 4389 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15686 15693
spec 1412 112 2512
spec 15694 5 15695
mp 15652 15696 2512
= 12721 1
mp 15623 2512 2512
intro 15699
intro 15700
mp 15625 2512 15701
intro 15702
dne 15703
subst 3932 17 789 15704 4333
= 12721 12070
imp 4389 11089
imp 326 15707
imp 5496 104
imp 1820 15709
all 15710
spec 15711 5 2512
spec 15708 1 15712
= 112 786
imp 15714 89
imp 365 15715
mp 365 2512 2512
intro 15717
intro 15718
mp 15716 2512 15719
intro 15720
dne 15721
mp 365 15713 15722
mp 4477 2512 2512
intro 15724
intro 15725
mp 15625 2512 15726
intro 15727
dne 15728
mp 4477 15723 15729
refl 786
law 15731
subst 15706 5 1 15730 15732
subst 15698 789 17 15705 15733
mp 15714 2512 2512
intro 15735
intro 15736
mp 15716 2512 15737
intro 15738
dne 15739
subst 11680 786 17 15734 15740
mp 10612 2512 15741
intro 15742
gen 15743
mp 15628 15697 15744
intro 15745
dne 15746
mp 37 2512 15747
intro 15748
gen 15749
mp 15577 15622 15750
intro 15751
dne 15752
intro 15753
intro 15754
gen 15755
gen 15756
intro 15757
gen 15758
mp 15558 15571 15759
mp 1442 15528 15760
intro 15761
imp 15577 89
= 112 789
imp 15764 89
imp 4477 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
s 12721
= 7 15771
imp 15772 89
all 15773
imp 15774 89
* 1 15771
+ 15776 5
= 112 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 15775 15782
imp 15783 89
imp 15784 89
all 15785
= 234 265
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 263 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
all 15796
spec 559 5 2512
spec 15797 1 15798
spec 557 112 15799
= 127 12070
imp 15801 89
imp 4389 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
spec 15805 1 2512
= 127 245
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 243 15813
imp 15814 89
= 375 265
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 263 15820
imp 15821 89
= 375 284
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 282 15827
imp 15828 89
imp 15822 15829
imp 369 15830
all 15831
all 15832
= 169 378
imp 15834 89
all 15835
imp 15836 89
+ 383 17
= 127 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15837 15843
imp 15844 89
imp 15845 89
imp 15833 15846
imp 15847 89
imp 15848 89
imp 15815 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
spec 4475 17 2512
s 2563
= 237 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 51
= 112 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
* 276 127
s 15870
= 275 15871
imp 15872 89
all 15873
imp 15874 89
* 1 15871
+ 15876 273
= 234 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15875 15882
imp 15883 89
imp 962 15884
imp 1372 15885
all 15886
all 15887
imp 15888 15785
imp 15889 89
imp 15890 89
imp 15869 15891
imp 15892 89
spec 15852 5 2512
mp 15869 2512 2512
= 7 607
imp 15896 89
all 15897
imp 15898 89
* 1 607
+ 15900 5
= 375 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
+ 15370 1
* 9862 234
s 15910
= 15909 15911
imp 15912 89
all 15913
imp 15914 89
* 1 15911
+ 15916 2346
= 375 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15915 15922
imp 15923 89
imp 15908 15924
imp 9818 15925
* 276 375
s 15927
= 275 15928
imp 15929 89
all 15930
imp 15931 89
* 1 15928
+ 15933 273
= 337 15934
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15932 15939
imp 15940 89
imp 749 15941
imp 15656 15942
all 15943
spec 15944 5 2512
spec 15926 1 15945
= 7361 338
imp 15947 89
all 15948
imp 15949 89
= 4794 5
imp 15951 89
all 15952
imp 15953 89
= 374 5
imp 15955 89
all 15956
imp 15957 89
imp 15954 15958
imp 9787 15959
imp 108 10620
imp 2088 15961
all 15962
spec 125 6 2512
spec 15963 375 15964
spec 15960 376 15965
mp 1372 15966 2512
spec 102 375 2512
mp 15950 15967 15968
mp 11884 15946 15969
mp 962 15970 2512
intro 15971
intro 15972
gen 15973
gen 15974
mp 15888 2512 15975
mp 15784 15976 2512
intro 15977
mp 15890 15895 15978
intro 15979
mp 15893 15894 15980
intro 15981
mp 15854 15855 15982
intro 15983
mp 4477 2512 15984
+ 1377 1
* 1643 17
s 15987
= 15986 15988
imp 15989 89
all 15990
imp 15991 89
* 1 15988
+ 15993 1376
= 112 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15992 15999
imp 16000 89
= 336 15988
imp 16002 89
all 16003
imp 16004 89
+ 15993 127
= 112 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 16005 16011
imp 16012 89
* 7544 112
s 16014
= 297 16015
imp 16016 89
all 16017
imp 16018 89
* 1 16015
+ 16020 234
= 127 16021
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 16019 16026
imp 16027 89
= 7 16015
imp 16029 89
all 16030
imp 16031 89
+ 16020 5
= 127 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16032 16038
imp 16039 89
imp 16040 11680
imp 16028 16041
* 9424 127
s 16043
= 169 16044
imp 16045 89
all 16046
imp 16047 89
* 1 16044
+ 16049 17
= 234 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16048 16055
imp 16056 89
= 7 16044
imp 16058 89
all 16059
imp 16060 89
+ 16049 5
= 234 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16061 16067
imp 16068 89
imp 16069 104
imp 16057 16070
all 16071
= 169 607
imp 16073 89
all 16074
imp 16075 89
+ 15900 17
= 375 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16076 16082
imp 16083 89
imp 15908 104
imp 16084 16085
all 16086
all 16087
= 337 685
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 683 16093
imp 16094 89
= 337 835
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 834 16100
imp 16101 89
imp 16102 104
imp 16095 16103
all 16104
all 16105
all 16106
spec 848 17 2512
spec 16107 5 16108
spec 16088 335 16109
spec 16072 112 16110
spec 16042 789 16111
mp 16013 16112 2512
= 297 296
imp 16114 89
all 16115
imp 16116 89
= 3417 376
imp 16118 89
all 16119
imp 16120 89
s 12724
= 7 16122
imp 16123 89
all 16124
imp 16125 89
* 1 16122
+ 16127 5
= 127 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16126 16133
imp 16134 89
+ 378 1
= 16136 16015
imp 16137 89
all 16138
imp 16139 89
+ 16020 377
= 127 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16140 16146
imp 16147 89
imp 16135 16148
imp 16121 16149
imp 11884 15885
all 16151
spec 16152 127 2512
spec 16150 1 16153
spec 92 335 2512
mp 16117 16154 16155
mp 15784 16156 2512
mp 16001 16113 16157
mp 15764 15985 16158
intro 16159
mp 15767 15808 16160
intro 16161
mp 15807 2512 16162
intro 16163
gen 16164
mp 15786 15800 16165
intro 16166
dne 16167
intro 16168
mp 1356 2512 2512
intro 16170
intro 16171
mp 1358 2512 16172
intro 16173
dne 16174
mp 1356 16169 16175
intro 16176
mp 994 2512 2512
intro 16178
intro 16179
mp 1358 2512 16180
intro 16181
dne 16182
mp 994 16177 16183
intro 16184
mp 1359 2512 2512
intro 16186
intro 16187
mp 1361 2512 16188
intro 16189
dne 16190
mp 1359 16185 16191
intro 16192
mp 252 2512 2512
intro 16194
intro 16195
mp 1361 2512 16196
intro 16197
dne 16198
mp 252 16193 16199
intro 16200
mp 1362 16201 2512
mp 15770 2512 16202
intro 16203
gen 16204
mp 1364 2512 16205
intro 16206
dne 16207
mp 15763 2512 16208
intro 16209
gen 16210
mp 1367 2512 16211
intro 16212
dne 16213
intro 16214
gen 16215
gen 16216
mp 1413 15762 16217
intro 16218
= 5 51
= 17 51
= 336 15856
imp 16222 89
all 16223
imp 16224 89
+ 15861 127
= 112 16226
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 16225 16231
imp 16232 89
= 7 15856
imp 16234 89
all 16235
imp 16236 89
+ 15861 5
= 112 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 16237 16243
imp 16244 89
imp 16245 9421
imp 16233 16246
s 2783
= 169 16248
imp 16249 89
all 16250
imp 16251 89
* 1 16248
+ 16253 17
= 127 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16252 16259
imp 16260 89
= 7 16248
imp 16262 89
all 16263
imp 16264 89
+ 16253 5
= 127 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16265 16271
imp 16272 89
imp 16273 104
imp 16261 16274
all 16275
= 375 685
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 683 16281
imp 16282 89
= 375 835
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 834 16288
imp 16289 89
imp 16290 104
imp 16283 16291
all 16292
all 16293
all 16294
spec 848 5 2512
spec 16295 1 16296
spec 846 0 16297
spec 16276 17 16298
spec 16247 51 16299
mp 1329 16300 2512
mp 252 16301 2512
intro 16302
mp 1329 2512 2512
intro 16304
intro 16305
mp 1331 2512 16306
intro 16307
dne 16308
mp 1329 16303 16309
intro 16310
mp 443 2512 2512
intro 16312
intro 16313
mp 1331 2512 16314
intro 16315
dne 16316
mp 443 16311 16317
intro 16318
mp 1332 2512 2512
intro 16320
intro 16321
mp 1334 2512 16322
intro 16323
dne 16324
mp 1332 16319 16325
intro 16326
mp 1334 2512 16196
intro 16328
dne 16329
mp 252 16327 16330
intro 16331
mp 1335 16332 2512
mp 16221 2512 16333
intro 16334
gen 16335
mp 1337 2512 16336
intro 16337
dne 16338
mp 16220 2512 16339
intro 16340
gen 16341
mp 1340 2512 16342
intro 16343
dne 16344
intro 16345
gen 16346
mp 1344 16219 16347
intro 16348
imp 204 89
spec 780 1 2512
spec 779 5 16351
mp 16350 16352 2512
mp 186 2512 16353
intro 16354
dne 16355
intro 16356
gen 16357
gen 16358
mp 1317 16349 16359
intro 16360
imp 440 1231
= 2 17
imp 16363 89
all 16364
imp 16365 89
= 1233 234
imp 326 1291
imp 16368 89
imp 16369 89
imp 16367 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16366 16384
imp 16385 89
imp 16362 16386
imp 16387 89
* 55 51
= 16389 1
+ 0 5
= 16391 5
+ 0 17
= 16393 17
= 16389 5
= 374 0
imp 16396 89
all 16397
imp 16398 89
imp 16399 1231
= 2 112
imp 16401 89
all 16402
imp 16403 89
= 1233 375
imp 1070 1291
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
imp 16395 16426
imp 1402 16427
imp 455 16428
imp 1437 16429
imp 16394 16430
= 1233 112
= 336 0
imp 16433 89
all 16434
imp 16435 89
imp 16436 1231
= 2 127
imp 16438 89
all 16439
imp 16440 89
= 1233 337
imp 1796 1291
imp 16443 89
imp 16444 89
imp 16442 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16441 16459
imp 16460 89
imp 16437 16461
imp 16462 89
imp 1284 16463
imp 403 16464
imp 1282 16465
imp 11447 16466
imp 16432 16467
all 16468
+ 0 127
= 16470 127
= 297 0
imp 16472 89
all 16473
imp 16474 89
imp 16475 1231
= 2 234
imp 16477 89
all 16478
imp 16479 89
= 1233 298
imp 1503 1291
imp 16482 89
imp 16483 89
imp 16481 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16480 16498
imp 16499 89
imp 16476 16500
imp 16501 89
imp 1284 16502
imp 4477 16503
imp 1282 16504
imp 1258 16505
imp 16471 16506
all 16507
all 16508
= 3417 0
imp 16510 89
all 16511
imp 16512 89
imp 16513 1231
= 2 375
imp 16515 89
all 16516
imp 16517 89
= 1233 327
imp 7484 1291
imp 16520 89
imp 16521 89
imp 16519 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16518 16536
imp 16537 89
imp 16514 16538
imp 16539 89
imp 1284 16540
imp 403 16541
imp 1282 16542
imp 326 16543
imp 16367 16544
all 16545
all 16546
all 16547
= 1097 0
imp 16549 89
all 16550
imp 16551 89
imp 16552 1102
= 2 337
imp 16554 89
all 16555
imp 16556 89
= 1233 253
imp 1282 1190
imp 16559 89
imp 16560 89
imp 1147 16561
imp 16562 89
imp 16563 89
imp 16558 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16557 16578
imp 16579 89
imp 16553 16580
imp 16581 89
imp 1096 16582
imp 403 16583
imp 1282 16584
imp 1070 16585
imp 16405 16586
all 16587
all 16588
all 16589
all 16590
spec 11627 0 11628
spec 16591 51 16592
spec 16548 5 16593
spec 16509 1 16594
spec 16469 51 16595
spec 16431 1 16596
spec 3 5 2512
mp 16392 16597 16598
mp 987 16599 2512
mp 455 16600 2512
mp 987 16601 2512
* 238 51
= 16603 1
= 16603 52
refl 16389
law 16606
subst 16605 55 1 3743 16607
subst 16604 52 1 3776 16608
mp 16390 16602 16609
mp 16388 2512 16610
intro 16611
gen 16612
mp 1030 11377 16613
intro 16614
dne 16615
gen 16616
mp 1313 16361 16617
intro 16618
spec 181 375 2512
= 7361 5
imp 16621 89
all 16622
imp 16623 89
= 5074 5
imp 16625 89
all 16626
imp 16627 89
imp 16624 16628
imp 9125 16629
= 5193 17
imp 16631 89
all 16632
imp 16633 89
= 5193 5
imp 16635 89
all 16636
imp 16637 89
imp 108 16638
imp 16634 16639
all 16640
spec 125 376 2512
spec 16641 234 16642
spec 16630 375 16643
mp 1101 16644 2512
mp 1108 16645 15119
mp 11581 16620 16646
intro 16647
dne 16648
intro 16649
mp 1103 2512 16650
+ 298 375
= 16652 327
imp 5496 8744
imp 16654 89
imp 16655 89
imp 3252 16656
imp 16657 89
imp 16658 89
imp 7484 16659
imp 16660 89
imp 16661 89
imp 16653 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
spec 1208 112 2512
+ 337 234
= 16675 298
imp 12960 89
imp 4389 16677
imp 16678 89
imp 16679 89
imp 1538 16680
imp 16681 89
imp 16682 89
imp 8864 16683
imp 16684 89
imp 16685 89
imp 16676 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
spec 16671 17 2512
= 9634 337
imp 12952 89
imp 4477 16697
imp 16698 89
imp 16699 89
imp 1070 16700
imp 16701 89
imp 16702 89
imp 8801 16703
imp 16704 89
imp 16705 89
imp 16696 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
spec 16692 5 2512
spec 16709 1 2512
mp 1034 2512 2512
mp 1070 2512 2512
mp 1094 2512 2512
mp 1096 15434 2512
intro 16717
mp 1617 16716 16718
intro 16719
mp 1734 16715 16720
intro 16721
mp 1737 16714 16722
intro 16723
mp 1740 16713 16724
intro 16725
mp 16711 16712 16726
intro 16727
mp 16694 16695 16728
intro 16729
mp 16673 16674 16730
intro 16731
intro 16732
mp 1211 16651 16733
intro 16734
intro 16735
intro 16736
intro 16737
intro 16738
intro 16739
gen 16740
gen 16741
gen 16742
gen 16743
gen 16744
gen 16745
gen 16746
mp 1226 16619 16747
intro 16748
imp 1368 89
all 16750
imp 16751 89
imp 1031 16752
all 16753
imp 1341 89
all 16755
imp 16756 89
ind 1031
spec 16755 51 2512
mp 455 16759 2512
intro 16760
mp 16757 16758 16761
imp 11914 89
all 16763
imp 16764 89
spec 16763 58 2512
s 4393
+ 16767 1
= 16768 11889
imp 16769 89
all 16770
imp 16771 89
+ 11894 4393
= 17 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16772 16778
imp 16779 89
imp 16780 89
imp 11887 16781
imp 16782 89
imp 16783 89
imp 252 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 1402 16792
spec 1027 5 2512
spec 16793 1 16794
mp 987 16795 2512
mp 1025 16766 16796
intro 16797
mp 16765 2512 16798
intro 16799
gen 16800
mp 1030 2512 16801
intro 16802
dne 16803
intro 16804
gen 16805
mp 16754 16762 16806
mp 1032 16749 16807
intro 16808
* 296 127
s 16810
+ 16811 1
= 16812 11889
imp 16813 89
all 16814
imp 16815 89
+ 11894 16810
= 17 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16816 16822
imp 16823 89
imp 16824 89
imp 11887 16825
imp 16826 89
imp 16827 89
imp 252 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
* 376 234
s 16837
+ 16838 1
= 16839 15586
imp 16840 89
all 16841
imp 16842 89
+ 15591 16837
= 17 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16843 16849
imp 16850 89
imp 16851 89
imp 15584 16852
imp 16853 89
imp 16854 89
imp 252 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
= 7 604
imp 16864 89
all 16865
imp 16866 89
* 1 604
+ 16868 5
= 375 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16867 16874
imp 16875 89
imp 16876 272
imp 15581 16877
all 16878
all 16879
imp 16880 89
imp 16851 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 749 272
imp 15656 16889
all 16890
all 16891
imp 16892 89
imp 15674 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
* 373 17
= 327 908
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 906 16907
imp 16908 89
imp 16909 272
imp 900 16910
all 16911
all 16912
imp 16913 89
imp 896 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
all 16922
all 16923
spec 931 5 2512
spec 16924 1 16925
spec 929 373 16926
spec 16901 16902 16927
* 338 375
s 16929
+ 16930 1
= 16931 15661
imp 16932 89
all 16933
imp 16934 89
+ 15666 16929
= 17 16936
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 16935 16941
imp 16942 89
imp 16943 89
imp 15659 16944
imp 16945 89
imp 16946 89
imp 252 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
* 299 337
s 16956
+ 16957 1
= 16958 10518
imp 16959 89
all 16960
imp 16961 89
+ 10523 16956
= 17 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16962 16968
imp 16969 89
imp 16970 89
imp 10516 16971
imp 16972 89
imp 16973 89
imp 252 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
= 112 245
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 243 16987
imp 16988 89
= 234 284
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 282 16994
imp 16995 89
imp 15793 16996
imp 15656 16997
all 16998
all 16999
= 112 16936
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16935 17005
imp 17006 89
imp 17007 89
imp 17000 17008
imp 17009 89
imp 17010 89
imp 16989 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
spec 16980 5 2512
spec 17014 1 2512
= 237 16248
imp 17019 89
all 17020
imp 17021 89
+ 16253 51
= 127 17023
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
imp 17022 17028
imp 17029 89
= 456 376
imp 17031 89
all 17032
imp 17033 89
= 456 338
imp 17035 89
all 17036
imp 17037 89
s 2785
= 7 17039
imp 17040 89
all 17041
imp 17042 89
* 1 17039
+ 17044 5
= 234 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17043 17050
imp 17051 89
imp 17052 16245
imp 17038 17053
spec 16879 0 2512
spec 17054 51 17055
spec 460 234 2512
mp 17034 17056 17057
mp 17030 17058 2512
mp 252 2512 17059
= 5 337
imp 17061 89
* 276 234
s 17063
= 275 17064
imp 17065 89
all 17066
imp 17067 89
* 1 17064
+ 17069 273
= 375 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17068 17075
imp 17076 89
= 10499 299
imp 17078 89
all 17079
imp 17080 89
= 9863 1043
imp 17082 89
all 17083
imp 17084 89
* 9862 375
s 17086
= 7 17087
imp 17088 89
all 17089
imp 17090 89
* 1 17087
+ 17092 5
= 337 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17091 17098
imp 17099 89
* 9862 127
s 17101
= 7 17102
imp 17103 89
all 17104
imp 17105 89
* 1 17102
+ 17107 5
= 234 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17106 17113
imp 17114 89
imp 17100 17115
imp 17085 17116
imp 915 16876
imp 10513 17118
all 17119
spec 17120 6 2512
spec 17117 58 17121
= 9863 6
imp 17123 89
all 17124
imp 17125 89
imp 15958 17126
spec 175 6 2512
spec 17127 337 17128
mp 369 17129 2512
mp 17081 17122 17130
= 374 327
imp 17132 89
all 17133
imp 17134 89
* 373 375
s 17136
= 7 17137
imp 17138 89
all 17139
imp 17140 89
* 1 17137
+ 17142 5
= 337 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17141 17148
imp 17149 89
= 15909 17087
imp 17151 89
all 17152
imp 17153 89
+ 17092 2346
= 337 17155
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17154 17160
imp 17161 89
imp 17150 17162
imp 17135 17163
* 276 337
s 17165
= 275 17166
imp 17167 89
all 17168
imp 17169 89
* 1 17166
+ 17171 273
= 298 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 17170 17177
imp 17178 89
imp 915 17179
imp 257 17180
all 17181
spec 17182 5 2512
spec 17164 1 17183
mp 369 17184 2512
all 17120
imp 1917 948
all 17187
all 17188
= 374 1043
imp 17190 89
all 17191
imp 17192 89
imp 842 17150
imp 17193 17194
imp 17189 17195
* 168 327
s 17197
= 7 17198
imp 17199 89
all 17200
imp 17201 89
* 1 17198
+ 17203 5
= 253 17204
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
imp 17202 17209
imp 17210 89
imp 17211 915
imp 1583 17212
all 17213
all 17214
imp 16876 915
imp 10513 17216
imp 17215 17217
all 17218
* 168 253
s 17220
= 7 17221
imp 17222 89
all 17223
imp 17224 89
* 1 17221
+ 17226 5
= 1035 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
imp 17225 17232
imp 17233 89
imp 17234 947
imp 734 17235
all 17236
all 17237
imp 749 947
imp 955 17239
imp 17238 17240
all 17241
all 17242
* 168 1035
s 17244
= 7 17245
imp 17246 89
all 17247
imp 17248 89
* 1 17245
+ 17250 5
= 1156 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17249 17256
imp 17257 89
= 253 742
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
imp 740 17263
imp 17264 89
imp 17258 17265
imp 734 17266
all 17267
all 17268
= 298 861
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 859 17274
imp 17275 89
imp 17276 17211
imp 955 17277
imp 17269 17278
all 17279
all 17280
all 17281
* 168 1156
s 17283
= 7 17284
imp 17285 89
all 17286
imp 17287 89
* 1 17284
+ 17289 5
= 1119 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17288 17295
imp 17296 89
imp 17297 749
imp 734 17298
all 17299
all 17300
imp 962 17234
imp 955 17302
imp 17301 17303
all 17304
all 17305
all 17306
all 17307
= 1148 940
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 938 17313
imp 17314 89
imp 17315 749
imp 734 17316
all 17317
all 17318
= 1156 742
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 740 17324
imp 17325 89
imp 962 17326
imp 955 17327
imp 17319 17328
all 17329
all 17330
all 17331
all 17332
all 17333
spec 971 234 2512
spec 17334 127 17335
spec 17308 112 17336
spec 17282 17 17337
spec 17243 338 17338
spec 17219 5 17339
spec 17196 1 17340
mp 17186 17341 2512
mp 15581 17342 2512
mp 272 17343 2512
mp 16876 17185 17344
mp 17077 17131 17345
intro 17346
= 25 298
imp 17348 89
all 17349
imp 17350 89
imp 11089 89
imp 17352 15958
imp 121 17353
spec 210 5 2512
spec 17354 337 17355
= 374 6
imp 17357 89
all 17358
imp 17359 89
imp 17360 121
spec 492 5 2512
spec 17361 337 17362
mp 15581 17363 2512
mp 17351 17356 17364
mp 17062 17365 2512
mp 369 17347 17366
mp 291 2512 17367
intro 17368
* 6 17
s 17370
+ 17371 1
s 6
* 17373 127
s 17374
= 17372 17375
imp 17376 89
all 17377
imp 17378 89
* 1 17375
+ 17380 17370
= 234 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17379 17386
imp 17387 89
subst 7423 5 337 2512 7515
+ 1045 1
* 1921 127
s 17391
= 17390 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 1044
= 234 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
= 7 12074
imp 17406 89
all 17407
imp 17408 89
* 1 12074
+ 17410 5
= 127 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 17409 17416
imp 17417 89
= 1097 12074
imp 17419 89
all 17420
imp 17421 89
+ 17410 337
= 127 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17422 17428
imp 17429 89
= 5074 12100
imp 17431 89
all 17432
imp 17433 89
* 1 12100
+ 17435 298
= 234 17436
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
imp 17434 17441
imp 17442 89
= 7 12100
imp 17444 89
all 17445
imp 17446 89
+ 17435 5
= 234 17448
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
imp 17447 17453
imp 17454 89
imp 17455 15203
imp 17443 17456
= 169 5012
imp 17458 89
all 17459
imp 17460 89
* 1 5012
+ 17462 17
= 375 17463
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 17461 17468
imp 17469 89
= 7 5012
imp 17471 89
all 17472
imp 17473 89
+ 17462 5
= 375 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 17482 104
imp 17470 17483
all 17484
= 169 17137
imp 17486 89
all 17487
imp 17488 89
+ 17142 17
= 337 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 17489 17495
imp 17496 89
imp 17150 104
imp 17497 17498
all 17499
all 17500
= 298 685
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 683 17506
imp 17507 89
= 298 835
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 834 17513
imp 17514 89
imp 17515 104
imp 17508 17516
all 17517
all 17518
all 17519
spec 848 112 2512
spec 17520 17 17521
spec 17501 337 17522
spec 17485 375 17523
spec 17457 1 17524
* 299 234
s 17526
= 1097 17527
imp 17528 89
all 17529
imp 17530 89
* 1 17527
+ 17532 337
= 375 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 17531 17538
imp 17539 89
= 5074 299
imp 17541 89
all 17542
imp 17543 89
= 5193 1043
imp 17545 89
all 17546
imp 17547 89
* 1043 375
s 17549
= 7 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 5
= 337 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
imp 17563 17455
imp 17548 17564
spec 17120 337 2512
spec 17565 375 17566
spec 92 338 2512
mp 17544 17567 17568
mp 17540 17569 2512
mp 17430 17525 17570
= 169 648
imp 17572 89
all 17573
imp 17574 89
* 1 648
+ 17576 17
= 234 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 17575 17582
imp 17583 89
subst 17584 5 337 2512 2512
mp 17418 17571 17585
subst 17405 375 1 17586 2512
subst 17388 337 5 17389 17587
mp 291 2512 17588
intro 17589
mp 17062 17369 17590
intro 17591
dne 17592
intro 17593
intro 17594
gen 17595
gen 17596
mp 15584 2512 17597
mp 16851 17598 2512
intro 17599
mp 16854 17060 17600
intro 17601
mp 16857 17018 17602
intro 17603
mp 17016 17017 17604
intro 17605
intro 17606
mp 16880 2512 2512
intro 17608
intro 17609
mp 16882 2512 17610
intro 17611
dne 17612
mp 16880 17607 17613
intro 17614
mp 16851 2512 2512
intro 17616
intro 17617
mp 16882 2512 17618
intro 17619
dne 17620
mp 16851 17615 17621
intro 17622
mp 16883 17623 2512
mp 16982 2512 17624
intro 17625
gen 17626
mp 16885 2512 17627
intro 17628
dne 17629
mp 16955 2512 17630
intro 17631
gen 17632
mp 16888 16928 17633
intro 17634
dne 17635
intro 17636
mp 896 2512 2512
intro 17638
intro 17639
mp 977 2512 17640
intro 17641
dne 17642
mp 896 17637 17643
intro 17644
mp 975 2512 2512
intro 17646
intro 17647
mp 977 2512 17648
intro 17649
dne 17650
mp 975 17645 17651
intro 17652
mp 978 2512 2512
intro 17654
intro 17655
mp 980 2512 17656
intro 17657
dne 17658
mp 978 17653 17659
intro 17660
mp 980 2512 16196
intro 17662
dne 17663
mp 252 17661 17664
intro 17665
mp 981 17666 2512
mp 16863 2512 17667
intro 17668
gen 17669
mp 983 2512 17670
intro 17671
dne 17672
mp 16836 2512 17673
intro 17674
gen 17675
mp 986 2512 17676
intro 17677
dne 17678
intro 17679
gen 17680
gen 17681
mp 1028 16809 17682
intro 17683
* 373 337
s 17685
= 7 17686
imp 17687 89
all 17688
imp 17689 89
* 1 17686
+ 17691 5
= 298 17692
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 17690 17697
imp 17698 89
imp 17699 89
all 17700
imp 947 89
all 17702
imp 17703 89
= 253 265
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 263 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
all 17714
spec 559 375 2512
spec 17715 234 17716
spec 17704 5 17717
= 169 17686
imp 17719 89
all 17720
imp 17721 89
+ 17691 17
= 298 17723
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 17722 17728
imp 17729 89
* 335 298
s 17731
= 7 17732
imp 17733 89
all 17734
imp 17735 89
* 1 17732
+ 17737 5
= 327 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 17736 17743
imp 17744 89
* 335 375
s 17746
= 169 17747
imp 17748 89
all 17749
imp 17750 89
* 1 17747
+ 17752 17
= 337 17753
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 17751 17758
imp 17759 89
= 7 17747
imp 17761 89
all 17762
imp 17763 89
+ 17752 5
= 337 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17764 17770
imp 17771 89
imp 17772 104
imp 17760 17773
* 296 337
s 17775
= 169 17776
imp 17777 89
all 17778
imp 17779 89
* 1 17776
+ 17781 17
= 298 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 17780 17787
imp 17788 89
= 7 17776
imp 17790 89
all 17791
imp 17792 89
+ 17781 5
= 298 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 104
imp 17789 17802
all 17803
* 373 298
s 17805
= 169 17806
imp 17807 89
all 17808
imp 17809 89
* 1 17806
+ 17811 17
= 327 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 17810 17817
imp 17818 89
= 7 17806
imp 17820 89
all 17821
imp 17822 89
+ 17811 5
= 327 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 17823 17829
imp 17830 89
imp 17831 104
imp 17819 17832
all 17833
all 17834
= 253 685
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 683 17840
imp 17841 89
= 253 835
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 834 17847
imp 17848 89
imp 17849 104
imp 17842 17850
all 17851
all 17852
all 17853
spec 848 234 2512
spec 17854 127 17855
spec 17835 17 17856
spec 17804 1 17857
spec 17774 5 17858
imp 17745 17772
imp 1577 17860
imp 900 17212
all 17862
spec 17863 17 2512
spec 17861 1 17864
mp 1911 17865 2512
mp 17699 17866 2512
mp 15908 17859 17867
mp 16084 17868 2512
subst 17745 1 5 17869 2512
mp 17730 2512 17870
intro 17871
gen 17872
mp 17701 17718 17873
intro 17874
dne 17875
intro 17876
intro 17877
intro 17878
gen 17879
gen 17880
gen 17881
gen 17882
gen 17883
gen 17884
gen 17885
mp 972 17684 17886
intro 17887
imp 587 508
imp 469 17889
all 17890
+ 234 17
+ 17892 1
= 17893 5
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17891 17898
imp 17899 89
imp 17900 89
imp 469 17901
imp 17902 89
imp 17903 89
all 17904
+ 1771 1
= 17906 5
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
imp 511 17911
imp 17912 89
imp 17913 89
imp 469 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
spec 521 113 2512
spec 17919 5 17920
imp 947 272
imp 1372 17922
all 17923
all 17924
imp 17925 89
imp 1425 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 915 868
imp 900 17935
all 17936
all 17937
imp 17938 89
all 17939
= 2723 5
imp 17941 89
all 17942
imp 17943 89
imp 4358 508
imp 469 17945
all 17946
= 1104 5
imp 17948 89
all 17949
imp 17950 89
imp 947 868
imp 1372 17952
all 17953
all 17954
imp 17955 89
all 17956
imp 17957 89
imp 17951 17958
imp 17947 17959
imp 469 17960
imp 17211 868
imp 734 17962
all 17963
all 17964
imp 17965 89
all 17966
imp 17967 89
imp 16624 17968
imp 511 17969
imp 469 17970
all 17971
= 1035 742
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 740 17977
imp 17978 89
imp 17979 868
imp 734 17980
all 17981
all 17982
imp 17983 89
all 17984
imp 17985 89
imp 15954 17986
imp 511 17987
imp 469 17988
all 17989
all 17990
spec 881 127 2512
spec 17991 112 17992
spec 17972 17 17993
spec 17961 1 17994
mp 469 17995 2512
mp 17891 17996 2512
= 2723 17892
imp 17998 89
all 17999
imp 18000 89
= 1104 1771
imp 18002 89
all 18003
imp 18004 89
imp 17910 17951
imp 18005 18006
= 7361 17
imp 18008 89
all 18009
imp 18010 89
imp 108 16624
imp 18011 18012
all 18013
spec 125 127 2512
spec 18014 4960 18015
spec 18007 1 18016
= 4960 4960
spec 17999 5 2512
refl 4960
law 18020
mp 18018 18019 18021
intro 18022
mp 18001 18017 18023
mp 17897 18024 2512
mp 17944 17997 18025
imp 17211 272
imp 369 18027
all 18028
all 18029
imp 18030 89
imp 11435 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
= 336 16767
imp 18040 89
all 18041
imp 18042 89
* 1 16767
+ 18044 127
= 5 18045
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 18043 18050
imp 18051 89
= 127 16869
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 16867 18057
imp 18058 89
= 112 16869
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 16867 18064
imp 18065 89
imp 18059 18066
imp 1372 18067
all 18068
all 18069
imp 18070 89
imp 18052 18071
imp 18072 89
imp 18073 89
all 18074
imp 4358 639
imp 469 18076
all 18077
= 8 375
imp 18079 89
all 18080
imp 18081 89
imp 18082 720
imp 469 18083
all 18084
s 4396
= 169 18086
imp 18087 89
all 18088
imp 18089 89
* 1 18086
+ 18091 17
= 5 18092
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 18090 18097
imp 18098 89
= 234 742
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 740 18104
imp 18105 89
imp 18106 756
imp 369 18107
all 18108
all 18109
imp 18110 89
imp 18099 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 504 18116
imp 18085 18117
imp 716 18118
imp 504 591
imp 469 18120
all 18121
= 5 16077
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 16076 18127
imp 18128 89
= 375 908
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 906 18134
imp 18135 89
= 112 908
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 906 18141
imp 18142 89
imp 18136 18143
imp 734 18144
all 18145
all 18146
imp 18147 89
imp 18129 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 587 18153
imp 18122 18154
imp 583 18155
all 18156
spec 772 1 2512
spec 771 5 18158
spec 18157 112 18159
spec 18119 17 18160
mp 465 18161 2512
mp 18078 18162 2512
= 17906 17
imp 18164 89
all 18165
imp 18166 89
= 113 1771
imp 18168 89
all 18169
imp 18170 89
= 128 5973
imp 18172 89
all 18173
imp 18174 89
+ 5973 1
= 18176 5
imp 18177 89
all 18178
imp 18179 89
imp 18180 853
imp 18175 18181
= 2723 17
imp 18183 89
all 18184
imp 18185 89
imp 108 17944
imp 18186 18187
all 18188
spec 125 17 2512
spec 18189 17892 18190
spec 18182 5 18191
+ 17 234
= 18193 17892
spec 18169 234 2512
spec 7632 234 7633
mp 18194 18195 18196
intro 18197
mp 18171 18192 18198
mp 18167 18199 2512
mp 117 18163 18200
= 3417 340
imp 18202 89
all 18203
imp 18204 89
+ 345 375
= 17 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18205 18211
imp 18212 89
imp 17234 272
imp 331 18214
all 18215
all 18216
imp 18217 89
imp 18213 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
spec 18224 1 2512
imp 947 18066
imp 1372 18228
all 18229
all 18230
imp 18231 89
imp 18052 18232
imp 18233 89
spec 18034 17 2512
mp 18052 2512 2512
= 234 17143
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 17141 18241
imp 18242 89
= 127 17143
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 17141 18248
imp 18249 89
imp 18243 18250
imp 9787 18251
= 234 908
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 906 18257
imp 18258 89
imp 18136 18259
imp 331 18260
all 18261
spec 18262 5 2512
spec 18252 1 18263
mp 1372 18264 2512
* 373 327
s 18266
= 7 18267
imp 18268 89
all 18269
imp 18270 89
* 1 18267
+ 18272 5
= 253 18273
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 18271 18278
imp 18279 89
imp 18280 18243
imp 9787 18281
imp 17234 18136
imp 331 18283
all 18284
spec 18285 5 2512
spec 18282 1 18286
mp 1372 18287 2512
mp 947 18288 2512
mp 18059 18265 18289
intro 18290
intro 18291
gen 18292
gen 18293
mp 18231 18236 18294
intro 18295
mp 18234 18235 18296
intro 18297
mp 18036 18227 18298
intro 18299
intro 18300
mp 18070 2512 2512
intro 18302
intro 18303
mp 18072 2512 18304
intro 18305
dne 18306
mp 18070 18301 18307
intro 18308
intro 18236
intro 18310
mp 18072 2512 18311
intro 18312
dne 18313
mp 18052 18309 18314
intro 18315
mp 18073 18316 2512
mp 18226 2512 18317
intro 18318
gen 18319
mp 18075 18201 18320
intro 18321
dne 18322
mp 18039 2512 18323
intro 18324
gen 18325
mp 17940 18026 18326
intro 18327
dne 18328
intro 18329
mp 17897 2512 2512
intro 18331
intro 18332
mp 17899 2512 18333
intro 18334
dne 18335
mp 17897 18330 18336
intro 18337
mp 17891 2512 2512
intro 18339
intro 18340
mp 17899 2512 18341
intro 18342
dne 18343
mp 17891 18338 18344
intro 18345
mp 17900 2512 2512
intro 18347
intro 18348
mp 17902 2512 18349
intro 18350
dne 18351
mp 17900 18346 18352
intro 18353
mp 469 2512 2512
intro 18355
intro 18356
mp 17902 2512 18357
intro 18358
dne 18359
mp 469 18354 18360
intro 18361
mp 17903 18362 2512
mp 17934 2512 18363
intro 18364
gen 18365
mp 17905 17921 18366
intro 18367
dne 18368
gen 18369
gen 18370
gen 18371
gen 18372
mp 932 17888 18373
intro 18374
= 169 127
imp 18376 89
all 18377
imp 18378 89
imp 915 18066
imp 18379 18380
all 18381
all 18382
imp 18383 89
all 18384
imp 18385 89
imp 504 18386
all 18387
spec 18387 5 2512
spec 92 5 2512
mp 11386 18389 18390
intro 18391
= 169 335
imp 18393 89
all 18394
imp 18395 89
imp 18396 18380
all 18397
all 18398
imp 18399 89
all 18400
imp 18401 89
imp 646 18402
imp 18387 18403
all 18404
imp 440 869
all 18406
all 18407
imp 18408 89
all 18409
imp 18410 89
imp 16366 18411
ind 18387
= 0 265
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
imp 263 18418
imp 18419 89
imp 16876 18420
imp 440 18421
all 18422
all 18423
spec 18409 0 2512
spec 181 5 2512
imp 97 15958
imp 16399 18427
spec 15963 0 15964
spec 18428 5 18429
mp 440 18430 2512
spec 97 5 2512
mp 16366 18431 18432
mp 11381 18426 18433
intro 18434
dne 18435
intro 18436
intro 18437
gen 18438
gen 18439
mp 18424 18425 18440
intro 18441
intro 18442
mp 18412 18413 18443
mp 504 2512 2512
= 169 296
imp 18446 89
all 18447
imp 18448 89
imp 947 756
imp 18449 18450
all 18451
all 18452
imp 18453 89
all 18454
imp 18455 89
imp 17150 89
all 18457
imp 915 89
all 18459
imp 18460 89
= 327 265
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 263 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
all 18471
spec 559 234 2512
spec 18472 127 18473
spec 18461 5 18474
imp 17211 18143
imp 991 18476
all 18477
all 18478
imp 18479 89
all 18480
imp 18481 89
* 335 234
s 18483
= 169 18484
imp 18485 89
all 18486
imp 18487 89
* 1 18484
+ 18489 17
= 5 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 18488 18495
imp 18496 89
imp 18259 18143
imp 900 18498
all 18499
all 18500
imp 18501 89
imp 18497 18502
imp 18503 89
imp 18504 89
all 18505
= 456 234
imp 18507 89
all 18508
imp 18509 89
= 59 375
imp 18511 89
all 18512
imp 18513 89
imp 4358 18514
imp 469 18515
all 18516
* 296 375
s 18518
= 169 18519
imp 18520 89
all 18521
imp 18522 89
* 1 18519
+ 18524 17
= 5 18525
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 18523 18530
imp 18531 89
= 375 940
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 938 18537
imp 18538 89
= 112 940
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
imp 938 18544
imp 18545 89
imp 18539 18546
imp 1372 18547
all 18548
all 18549
imp 18550 89
imp 18532 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 4358 18556
imp 18517 18557
imp 18510 18558
= 456 375
imp 18560 89
all 18561
imp 18562 89
= 59 337
imp 18564 89
all 18565
imp 18566 89
imp 504 18567
imp 469 18568
all 18569
= 5 17723
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 17722 18575
imp 18576 89
= 337 17204
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 17202 18582
imp 18583 89
= 112 17204
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 17202 18589
imp 18590 89
imp 18584 18591
imp 734 18592
all 18593
all 18594
imp 18595 89
imp 18577 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18082 18601
imp 18570 18602
imp 18563 18603
all 18604
= 298 742
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 740 18610
imp 18611 89
imp 18612 756
imp 734 18613
all 18614
all 18615
imp 18616 89
imp 730 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 504 18622
imp 723 18623
imp 716 18624
all 18625
all 18626
spec 772 5 2512
spec 18627 112 18628
spec 18605 17 18629
spec 18559 1 18630
mp 583 18631 2512
= 8 337
imp 18633 89
all 18634
imp 18635 89
imp 18636 18514
imp 469 18637
spec 18638 1 2512
mp 469 18639 2512
imp 17944 108
imp 10108 18641
spec 125 1 2512
spec 124 112 18643
spec 18642 234 18644
mp 587 18645 2512
mp 8709 18646 2512
mp 18082 18640 18647
intro 18648
intro 18649
gen 18650
mp 594 18632 18651
= 7361 127
imp 18653 89
all 18654
imp 18655 89
imp 15954 108
imp 17351 18657
spec 124 375 18643
spec 18658 112 18659
* 335 337
s 18661
= 7 18662
imp 18663 89
all 18664
imp 18665 89
* 1 18662
+ 18667 5
= 298 18668
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 18666 18673
imp 18674 89
= 8 298
imp 18676 89
all 18677
imp 18678 89
imp 18675 18679
= 8 327
imp 18681 89
all 18682
imp 18683 89
imp 947 18684
all 18685
= 8 253
imp 18687 89
all 18688
imp 18689 89
imp 17711 18690
all 18691
all 18692
spec 777 375 2512
spec 18693 234 18694
spec 18686 17 18695
spec 18680 1 18696
mp 17150 18697 2512
mp 18636 18660 18698
mp 18656 18699 2512
mp 587 18652 18700
imp 17234 18546
imp 11884 18702
all 18703
all 18704
imp 18705 89
all 18706
imp 18707 89
spec 18706 1 2512
= 5 234
imp 18710 89
= 374 337
imp 18712 89
all 18713
imp 18714 89
= 375 17824
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
imp 17823 18720
imp 18721 89
= 127 17824
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 17823 18727
imp 18728 89
imp 18722 18729
imp 18715 18730
= 234 17204
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 17202 18736
imp 18737 89
imp 18584 18738
imp 369 18739
all 18740
spec 18741 5 2512
spec 18731 1 18742
mp 900 18743 2512
* 373 253
s 18745
= 7 18746
imp 18747 89
all 18748
imp 18749 89
* 1 18746
+ 18751 5
= 1035 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18750 18757
imp 18758 89
imp 18759 18722
imp 18715 18760
imp 17258 18584
imp 369 18762
all 18763
spec 18764 5 2512
spec 18761 1 18765
mp 900 18766 2512
mp 17211 18767 2512
mp 18259 18744 18768
intro 18769
spec 17354 234 17355
spec 17361 234 17362
mp 991 18772 2512
mp 7459 18771 18773
mp 18711 18774 2512
mp 900 18770 18775
mp 18143 2512 18776
intro 18777
* 6 298
s 18779
= 169 18780
imp 18781 89
all 18782
imp 18783 89
* 1 18780
+ 18785 17
= 127 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18784 18791
imp 18792 89
subst 7423 5 234 2512 7515
* 376 327
s 18795
= 7 18796
imp 18797 89
all 18798
imp 18799 89
* 1 18796
+ 18801 5
= 253 18802
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 18800 18807
imp 18808 89
* 338 298
s 18810
= 7 18811
imp 18812 89
all 18813
imp 18814 89
* 1 18811
+ 18816 5
= 127 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18815 18822
imp 18823 89
= 336 18796
imp 18825 89
all 18826
imp 18827 89
+ 18801 127
= 253 18829
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18828 18834
imp 18835 89
* 338 253
s 18837
= 297 18838
imp 18839 89
all 18840
imp 18841 89
* 1 18838
+ 18843 234
= 1035 18844
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
imp 18842 18849
imp 18850 89
= 7 18838
imp 18852 89
all 18853
imp 18854 89
+ 18843 5
= 1035 18856
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 18855 18861
imp 18862 89
imp 18863 11680
imp 18851 18864
* 299 1035
s 18866
= 169 18867
imp 18868 89
all 18869
imp 18870 89
* 1 18867
+ 18872 17
= 1156 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 18871 18878
imp 18879 89
= 7 18867
imp 18881 89
all 18882
imp 18883 89
+ 18872 5
= 1156 18885
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 18884 18890
imp 18891 89
imp 18892 104
imp 18880 18893
all 18894
* 373 1156
s 18896
= 169 18897
imp 18898 89
all 18899
imp 18900 89
* 1 18897
+ 18902 17
= 1119 18903
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
imp 18901 18908
imp 18909 89
= 7 18897
imp 18911 89
all 18912
imp 18913 89
+ 18902 5
= 1119 18915
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 18914 18920
imp 18921 89
imp 18922 104
imp 18910 18923
all 18924
all 18925
= 1148 685
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 683 18931
imp 18932 89
= 1148 835
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 834 18938
imp 18939 89
imp 18940 104
imp 18933 18941
all 18942
all 18943
all 18944
spec 848 327 2512
spec 18945 298 18946
spec 18926 234 18947
spec 18895 112 18948
spec 18865 1 18949
mp 18836 18950 2512
mp 18809 18951 2512
subst 18824 112 1 18952 2512
intro 18953
* 6 253
s 18955
= 169 18956
imp 18957 89
all 18958
imp 18959 89
* 1 18956
+ 18961 17
= 1035 18962
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
imp 18960 18967
imp 18968 89
subst 15243 234 5 18794 15304
subst 18969 5 234 18970 2512
mp 18809 18954 18971
subst 18793 234 5 18794 18972
mp 18143 2512 18973
intro 18974
mp 18711 18778 18975
intro 18976
dne 18977
intro 18978
intro 18979
gen 18980
gen 18981
mp 18479 18709 18982
intro 18983
intro 18984
mp 18501 2512 2512
intro 18986
intro 18987
mp 18503 2512 18988
intro 18989
dne 18990
mp 18501 18985 18991
intro 18992
mp 18497 2512 2512
intro 18994
intro 18995
mp 18503 2512 18996
intro 18997
dne 18998
mp 18497 18993 18999
intro 19000
mp 18504 19001 2512
mp 18708 2512 19002
intro 19003
gen 19004
mp 18506 18701 19005
intro 19006
dne 19007
mp 18482 2512 19008
intro 19009
gen 19010
mp 18458 18475 19011
intro 19012
dne 19013
mp 18456 2512 19014
intro 19015
gen 19016
mp 18385 18445 19017
intro 19018
dne 19019
intro 19020
= 25 168
imp 19022 89
all 19023
imp 19024 89
imp 186 108
imp 19025 19026
spec 124 193 18643
spec 19027 17 19028
spec 102 1 2512
mp 102 19029 19030
mp 646 19031 2512
mp 504 19021 19032
intro 19033
intro 19034
gen 19035
mp 18405 18444 19036
mp 18388 18392 19037
intro 19038
intro 19039
intro 19040
gen 19041
gen 19042
gen 19043
gen 19044
mp 882 18375 19045
intro 19046
+ 693 5
= 19048 234
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 834 19053
imp 19054 89
+ 693 17
= 19056 234
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 683 19061
imp 19062 89
= 374 18484
imp 19064 89
all 19065
imp 19066 89
* 18484 1
+ 19068 112
= 19069 375
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19067 19074
imp 19075 89
= 7 18484
imp 19077 89
all 19078
imp 19079 89
+ 19068 5
= 19081 375
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19080 19086
imp 19087 89
imp 19088 11089
imp 19076 19089
* 18519 1
+ 19091 17
= 19092 337
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
imp 18523 19097
imp 19098 89
= 7 18519
imp 19100 89
all 19101
imp 19102 89
+ 19091 5
= 19104 337
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
imp 19103 19109
imp 19110 89
imp 19111 104
imp 19099 19112
all 19113
= 805 298
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 804 19119
imp 19120 89
= 528 298
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 526 19126
imp 19127 89
imp 19128 104
imp 19121 19129
all 19130
all 19131
spec 824 127 2512
spec 19132 258 19133
spec 19114 5 19134
spec 19090 1 19135
+ 18489 5
= 375 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
imp 19080 19142
imp 19143 89
imp 19144 19088
* 736 1
+ 19146 5
= 19147 337
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 740 19152
imp 19153 89
imp 749 19154
all 19155
= 298 265
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 263 19161
imp 19162 89
= 542 298
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 263 19168
imp 19169 89
imp 19163 19170
all 19171
all 19172
spec 829 127 2512
spec 19173 112 19174
spec 19156 17 19175
spec 19145 5 19176
mp 692 19177 2512
mp 19063 19136 19178
spec 19145 1 19176
mp 842 19180 2512
mp 19055 19179 19181
intro 19182
intro 19183
gen 19184
gen 19185
gen 19186
gen 19187
gen 19188
mp 849 19047 19189
intro 19190
mp 263 2512 2512
intro 19192
intro 19193
mp 271 2512 19194
intro 19195
dne 19196
mp 263 2512 19197
mp 269 2512 2512
intro 19199
intro 19200
mp 271 2512 19201
intro 19202
dne 19203
spec 19058 1 2512
* 651 5
+ 19206 17
= 19207 1
subst 15308 127 265 2512 15420
= 19207 42
= 693 684
spec 66 259 2512
spec 19211 1 19212
refl 542
law 19214
subst 19210 541 264 19213 19215
subst 19208 265 127 19209 19216
mp 543 19205 19217
intro 19218
mp 19060 2512 19219
intro 19220
gen 19221
mp 268 19204 19222
intro 19223
dne 19224
mp 546 19198 19225
intro 19226
intro 19227
gen 19228
gen 19229
gen 19230
gen 19231
mp 830 19191 19232
intro 19233
imp 791 89
all 19235
+ 786 17
= 787 19237
= 2857 7631
imp 19239 11658
spec 15404 17 15405
spec 19240 786 19241
+ 12721 127
= 19243 1
+ 12070 112
+ 12721 112
= 19245 19246
imp 504 11089
imp 121 19248
spec 214 5 2512
spec 19249 1 19250
= 374 296
imp 19252 89
all 19253
imp 19254 89
+ 1376 112
= 19256 375
+ 12070 127
= 19258 375
imp 19259 204
imp 19257 19260
imp 10353 19261
+ 377 127
= 19263 337
+ 13081 234
= 19265 337
imp 19266 204
imp 19264 19267
imp 10442 19268
all 19269
= 3417 299
imp 19271 89
all 19272
imp 19273 89
+ 339 234
= 19275 298
+ 12943 17
= 19277 298
imp 19278 204
imp 19276 19279
imp 19274 19280
all 19281
all 19282
+ 300 112
= 19284 327
* 299 1
+ 19286 17
= 19287 327
imp 19288 204
imp 19285 19289
imp 10933 19290
all 19291
all 19292
all 19293
= 787 253
= 790 253
imp 19296 204
imp 19295 19297
imp 785 19298
all 19299
all 19300
all 19301
all 19302
spec 799 234 2512
spec 19303 127 19304
spec 19294 17 19305
spec 19283 112 19306
spec 19270 1 19307
spec 19262 5 19308
mp 19255 19309 2512
mp 791 19310 2512
mp 788 19311 2512
mp 108 19251 19312
= 19243 375
= 19245 375
imp 19315 504
imp 19314 19316
imp 9373 19317
+ 377 234
= 19319 337
+ 13081 127
= 19321 337
imp 19322 204
imp 19320 19323
imp 9434 19324
all 19325
+ 339 375
= 19327 298
imp 19328 19279
imp 10831 19329
all 19330
all 19331
spec 19294 112 19305
spec 19332 17 19333
spec 19326 5 19334
spec 19318 1 19335
mp 785 19336 2512
mp 788 19337 2512
mp 791 19338 2512
mp 204 19313 19339
subst 7423 5 1 19340 7515
subst 7519 1 5 19341 7618
refl 19237
law 19343
subst 19247 5 1 19342 19344
= 1 19256
refl 790
law 19347
subst 19346 790 234 2512 19348
subst 15292 790 19237 19345 19349
subst 19244 234 19237 19350 2512
mp 19238 19242 19351
mp 10612 2512 19352
intro 19353
gen 19354
mp 19236 2512 19355
intro 19356
dne 19357
mp 37 2512 19358
intro 19359
gen 19360
mp 808 2512 19361
intro 19362
dne 19363
intro 19364
mp 816 2512 2512
intro 19366
intro 19367
mp 818 2512 19368
intro 19369
dne 19370
mp 816 19365 19371
intro 19372
mp 526 2512 2512
intro 19374
intro 19375
mp 818 2512 19376
intro 19377
dne 19378
mp 526 19373 19379
intro 19380
mp 819 19381 2512
intro 19382
mp 809 2512 2512
intro 19384
intro 19385
mp 811 2512 19386
intro 19387
dne 19388
mp 809 19383 19389
intro 19390
mp 804 2512 2512
intro 19392
intro 19393
mp 811 2512 19394
intro 19395
dne 19396
mp 804 19391 19397
intro 19398
mp 812 19399 2512
intro 19400
intro 19401
gen 19402
gen 19403
gen 19404
gen 19405
mp 825 19234 19406
intro 19407
s 19243
+ 19409 1
= 19410 19243
imp 19411 89
all 19412
imp 19413 89
spec 181 787 2512
+ 19256 1
= 19416 19243
imp 19417 89
all 19418
imp 19419 89
= 19410 19256
imp 19421 89
all 19422
imp 19423 89
+ 12724 234
s 19425
+ 19426 1
+ 12720 127
= 19427 19428
imp 19429 89
all 19430
imp 19431 89
+ 19428 1
= 19433 5
imp 19434 89
all 19435
imp 19436 89
= 19427 5
imp 19438 89
all 19439
imp 19440 89
imp 19437 19441
imp 19432 19442
* 338 127
+ 19444 375
s 19445
+ 19446 1
= 19447 17
imp 19448 89
all 19449
imp 19450 89
= 19447 5
imp 19452 89
all 19453
imp 19454 89
imp 108 19455
imp 19451 19456
all 19457
s 787
spec 125 19459 2512
spec 19458 790 19460
spec 19443 787 19461
+ 12721 296
+ 19463 1
= 19464 19256
imp 19465 89
all 19466
imp 19467 89
= 19410 19463
imp 19469 89
all 19470
imp 19471 89
+ 12724 376
= 19427 19473
imp 19474 89
all 19475
imp 19476 89
+ 19473 1
= 19478 5
imp 19479 89
all 19480
imp 19481 89
imp 19482 19441
imp 19477 19483
+ 786 335
spec 19458 19485 19460
spec 19484 790 19486
+ 12721 335
+ 19488 1
= 19489 19463
imp 19490 89
all 19491
imp 19492 89
= 19410 19488
imp 19494 89
all 19495
imp 19496 89
+ 12724 296
= 19427 19498
imp 19499 89
all 19500
imp 19501 89
+ 19498 1
= 19503 5
imp 19504 89
all 19505
imp 19506 89
imp 19507 19441
imp 19502 19508
+ 786 373
spec 19458 19510 19460
spec 19509 19485 19511
= 19459 19510
= 19409 1
imp 19514 19441
spec 110 19459 2512
spec 19515 19510 19516
= 1 19488
addS 786 112
law 19519
refl 19510
law 19521
subst 19518 19510 19459 19520 19522
mp 19513 19517 19523
mp 19497 19512 19524
+ 12721 1
= 19526 12721
imp 19527 89
all 19528
imp 19529 89
+ 12724 1
= 19531 12724
imp 19532 89
all 19533
imp 19534 89
+ 12724 5
= 19503 19536
imp 19537 89
all 19538
imp 19539 89
imp 4353 19540
imp 19535 19541
+ 19444 1
= 19543 19444
imp 19544 89
all 19545
imp 19546 89
+ 19444 17
+ 19548 1
+ 19444 5
= 19549 19550
imp 19551 89
all 19552
imp 19553 89
imp 108 19554
imp 19547 19555
all 19556
+ 17526 1
= 19558 112
imp 19559 89
all 19560
imp 19561 89
+ 17526 17
+ 19563 1
= 19564 135
imp 19565 89
all 19566
imp 19567 89
imp 108 19568
imp 19562 19569
all 19570
all 19571
spec 144 786 2512
spec 19572 786 19573
spec 19557 373 19574
spec 19542 335 19575
spec 92 786 2512
mp 19530 19576 19577
mp 785 19578 2512
mp 19493 19525 19579
mp 19472 19487 19580
+ 1376 1
= 19582 19256
imp 19583 89
all 19584
imp 19585 89
= 19464 1376
imp 19587 89
all 19588
imp 19589 89
= 19478 12720
imp 19591 89
all 19592
imp 19593 89
+ 12720 1
= 19595 5
imp 19596 89
all 19597
imp 19598 89
imp 19599 19482
imp 19594 19600
+ 19444 338
+ 19602 1
= 19603 17
imp 19604 89
all 19605
imp 19606 89
= 19603 5
imp 19608 89
all 19609
imp 19610 89
imp 108 19611
imp 19607 19612
all 19613
spec 125 19485 2512
spec 19614 789 19615
spec 19601 790 19616
* 296 168
+ 19618 1
= 19619 1376
imp 19620 89
all 19621
imp 19622 89
= 19464 19618
imp 19624 89
all 19625
imp 19626 89
* 376 373
= 19478 19628
imp 19629 89
all 19630
imp 19631 89
+ 19628 1
= 19633 5
imp 19634 89
all 19635
imp 19636 89
imp 19637 19482
imp 19632 19638
* 335 6
spec 19614 19640 19615
spec 19639 789 19641
= 19485 19640
= 19463 1
imp 19644 19482
spec 110 19485 2512
spec 19645 19640 19646
= 1 19618
mulS 335 5
law 19649
refl 19640
law 19651
subst 19648 19640 19485 19650 19652
mp 19643 19647 19653
mp 19627 19642 19654
= 19633 377
imp 19656 89
all 19657
imp 19658 89
imp 15958 19659
imp 16121 19660
= 1097 338
imp 19662 89
all 19663
imp 19664 89
+ 4527 1
= 19666 339
imp 19667 89
all 19668
imp 19669 89
imp 108 19670
imp 19665 19671
all 19672
* 299 17
+ 19674 1
= 19675 148
imp 19676 89
all 19677
imp 19678 89
imp 108 19679
imp 9751 19680
all 19681
all 19682
spec 157 335 2512
spec 19683 335 19684
spec 19673 6 19685
spec 19661 1 19686
mp 16117 19687 16155
mp 186 19688 2512
mp 19623 19655 19689
mp 19590 19617 19690
= 790 790
spec 19584 17 2512
mp 19692 19693 19348
intro 19694
mp 19586 19691 19695
mp 19468 19581 19696
mp 19424 19462 19697
= 790 787
= 19256 1
imp 19700 19437
spec 110 790 2512
spec 19701 787 19702
= 1 19243
refl 787
law 19705
subst 19704 787 234 2512 19706
subst 19700 234 787 19707 2512
mp 19699 19703 19708
mp 19420 19698 19709
mp 19414 19415 19710
intro 19711
mp 186 19712 16353
intro 19713
dne 19714
intro 19715
intro 19716
intro 19717
gen 19718
gen 19719
gen 19720
gen 19721
gen 19722
gen 19723
mp 800 19408 19724
intro 19725
imp 7519 89
spec 210 1 2512
spec 209 5 19728
imp 512 504
spec 206 5 2512
spec 19730 1 19731
mp 200 19732 2512
mp 204 19729 19733
imp 11089 121
spec 110 5 2512
spec 19735 1 19736
subst 7519 1 5 2512 7618
mp 104 19737 19738
mp 108 2512 19739
intro 19740
mp 19727 19734 19741
intro 19742
gen 19743
gen 19744
mp 781 19726 19745
intro 19746
+ 5 264
= 19748 127
spec 10106 264 2512
* 5 651
+ 17 19751
= 19752 1
= 25 42
spec 15 5 2512
spec 19754 264 19755
subst 19753 265 127 19209 19756
mp 19749 19750 19757
intro 19758
mp 10108 2512 19759
intro 19760
gen 19761
mp 268 19204 19762
intro 19763
dne 19764
intro 19765
gen 19766
gen 19767
gen 19768
gen 19769
mp 778 19747 19770
intro 19771
* 6 234
s 19773
* 19774 1
* 18484 17
s 19776
= 19775 19777
imp 19778 89
all 19779
imp 19780 89
imp 11212 19781
all 19782
imp 19783 89
all 19784
imp 204 591
imp 469 19786
all 19787
* 6 375
s 19789
* 19790 1
* 17137 17
s 19792
= 19791 19793
imp 19794 89
all 19795
imp 19796 89
imp 646 19797
all 19798
imp 19799 89
all 19800
imp 19801 89
imp 19788 19802
imp 583 19803
spec 665 17 2512
spec 19804 5 19805
mp 716 19806 2512
mp 723 19807 2512
+ 18489 112
= 5 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19067 19814
imp 19815 89
imp 915 18143
imp 900 19817
all 19818
all 19819
imp 19820 89
imp 19816 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
s 19206
* 650 234
+ 19828 17
* 19827 19829
+ 234 19830
= 19831 685
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 683 19836
imp 19837 89
* 18519 112
s 19839
* 18518 337
+ 19841 127
* 19840 19842
+ 337 19843
= 19844 742
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 740 19849
imp 19850 89
imp 749 19851
imp 734 19852
all 19853
all 19854
imp 19855 89
imp 19838 19856
imp 19857 89
s 541
* 258 127
+ 19860 5
* 19859 19861
+ 127 19862
spec 19824 19863 2512
= 25 650
imp 19865 89
all 19866
imp 19867 89
imp 121 17360
spec 175 5 2512
spec 19869 258 19870
= 128 650
imp 19872 89
all 19873
imp 19874 89
imp 17944 121
imp 8678 19876
= 128 17
imp 19878 89
all 19879
imp 19880 89
imp 108 853
imp 19881 19882
all 19883
spec 125 5 2512
spec 19884 112 19885
spec 19877 258 19886
mp 2093 19887 2512
+ 2785 1
= 19889 650
imp 19890 89
all 19891
imp 19892 89
= 128 2785
imp 19894 89
all 19895
imp 19896 89
* 51 234
= 2723 19898
imp 19899 89
all 19900
imp 19901 89
+ 19898 1
= 19903 5
imp 19904 89
all 19905
imp 19906 89
imp 19907 17944
imp 19902 19908
= 1104 17
imp 19910 89
all 19911
imp 19912 89
imp 108 17951
imp 19913 19914
all 19915
spec 125 112 2512
spec 19916 2783 19917
spec 19909 258 19918
= 112 2783
imp 11680 17944
spec 110 112 2512
spec 19921 2783 19922
= 1 2785
refl 2783
law 19925
subst 19924 2783 112 2791 19926
mp 19920 19923 19927
mp 19897 19919 19928
= 19903 786
imp 19930 89
all 19931
imp 19932 89
imp 17944 19933
imp 11934 19934
= 456 296
imp 19936 89
all 19937
imp 19938 89
+ 2563 1
= 19940 1376
imp 19941 89
all 19942
imp 19943 89
imp 108 19944
imp 19939 19945
all 19946
= 19940 148
imp 19948 89
all 19949
imp 19950 89
imp 108 19951
imp 716 19952
all 19953
all 19954
spec 157 51 2512
spec 19955 168 19956
spec 19947 112 19957
spec 19935 112 19958
mp 11930 19959 11943
spec 92 112 2512
mp 11044 19960 19961
mp 19893 19929 19962
mp 19875 19888 19963
mp 19868 19871 19964
mp 683 2512 19965
* 1 19861
+ 19967 127
* 19968 259
+ 19969 5
= 19863 19970
spec 19833 19968 2512
s 693
* 19973 19829
+ 234 19974
* 1 19829
+ 19976 234
* 19977 651
+ 19978 17
= 19975 19979
s 19068
* 18483 375
+ 19982 5
* 19981 19983
+ 375 19984
* 1 19983
+ 19986 375
* 19987 18484
+ 19988 5
= 19985 19989
all 19990
s 19091
* 18518 17
+ 19993 5
* 19992 19994
+ 17 19995
* 1 19994
+ 19997 17
* 19998 18519
+ 19999 5
= 19996 20000
all 20001
all 20002
spec 678 258 2512
spec 20003 127 20004
spec 19991 5 20005
spec 19980 1 20006
mp 19971 19972 20007
intro 20008
mp 19835 19966 20009
intro 20010
mp 19838 2512 20011
= 19146 19843
imp 20013 89
all 20014
imp 20015 89
* 17686 1
= 20017 5
imp 20018 89
all 20019
imp 20020 89
= 7334 17723
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 17722 20026
imp 20027 89
imp 20021 20028
imp 17730 20029
+ 19982 112
* 19777 20031
= 169 17732
imp 20033 89
all 20034
imp 20035 89
+ 17737 17
= 327 20037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 20036 20042
imp 20043 89
* 17732 1
= 20045 5
imp 20046 89
all 20047
imp 20048 89
+ 327 5
= 20050 20037
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20036 20055
imp 20056 89
imp 20049 20057
imp 20044 20058
all 20059
= 169 18267
imp 20061 89
all 20062
imp 20063 89
+ 18272 17
= 253 20065
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 20064 20070
imp 20071 89
* 18267 1
= 20073 5
imp 20074 89
all 20075
imp 20076 89
+ 253 5
= 20078 20065
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 20064 20083
imp 20084 89
imp 20077 20085
imp 20072 20086
all 20087
all 20088
= 1035 685
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 683 20094
imp 20095 89
+ 1035 5
= 20097 685
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 683 20102
imp 20103 89
imp 697 20104
imp 20096 20105
all 20106
all 20107
all 20108
spec 711 375 2512
spec 20109 234 20110
spec 20089 5 20111
spec 20060 1 20112
spec 20030 20032 20113
mp 749 20114 2512
= 19146 19840
imp 20116 89
all 20117
imp 20118 89
* 376 337
s 20120
* 20121 127
s 20122
= 20017 20123
imp 20124 89
all 20125
imp 20126 89
* 20123 5
= 20017 20128
imp 20129 89
all 20130
imp 20131 89
imp 20127 20132
= 20045 17
imp 20134 89
all 20135
imp 20136 89
= 20045 69
imp 20138 89
all 20139
imp 20140 89
imp 20137 20141
all 20142
spec 489 19774 2512
spec 20143 19777 20144
spec 20133 20031 20145
= 7 375
imp 20147 89
all 20148
imp 20149 89
* 6 337
s 20151
* 20152 1
= 20153 20123
imp 20154 89
all 20155
imp 20156 89
imp 20150 20157
spec 20158 5 2512
mp 734 20159 2512
mp 20119 20146 20160
mp 20016 20115 20161
intro 20162
intro 20163
gen 20164
gen 20165
mp 19855 20012 20166
intro 20167
mp 19858 19864 20168
intro 20169
mp 19826 2512 20170
intro 20171
gen 20172
mp 19785 19808 20173
intro 20174
dne 20175
intro 20176
intro 20177
intro 20178
gen 20179
gen 20180
gen 20181
gen 20182
mp 773 19772 20183
intro 20184
mp 683 2512 2512
intro 20186
intro 20187
mp 691 2512 20188
intro 20189
dne 20190
mp 683 2512 20191
mp 689 2512 2512
intro 20193
intro 20194
mp 691 2512 20195
intro 20196
dne 20197
+ 375 17
= 20199 19809
imp 20200 89
all 20201
imp 20202 89
= 19068 17
imp 20204 89
all 20205
+ 18524 127
= 1467 20207
imp 20208 89
all 20209
imp 20210 89
* 8 18484
+ 20212 112
= 20199 20213
spec 20209 8 2512
* 18 18519
+ 20216 127
= 7631 20217
* 5 18484
+ 20219 112
subst 15130 375 20220 2512 15239
* 17 18519
+ 20222 127
+ 20223 1
= 20224 20217
* 18519 5
= 1 20226
refl 19068
law 20228
subst 20227 19068 17 2512 20229
subst 3932 17 19068 20230 4333
+ 20223 20226
= 20232 1
* 1 13344
+ 4619 112
+ 13345 20235
+ 5 20236
+ 13865 20237
+ 20234 20238
+ 1 20239
= 1 20217
= 20217 1
+ 13345 4619
+ 5 20243
+ 13865 20244
+ 20234 20245
+ 1 20246
+ 20247 112
+ 13365 4621
+ 17 20249
+ 7239 20250
+ 14530 20251
+ 5 20252
+ 20253 127
= 20254 1
+ 20246 112
+ 1 20256
+ 20252 127
+ 5 20258
= 20259 8
= 20258 1
+ 20245 112
+ 20234 20262
+ 20251 127
+ 14530 20264
+ 14530 1
= 20265 20266
= 20264 1
+ 20244 112
+ 13865 20269
+ 20250 127
+ 7239 20271
+ 7239 1
= 20272 20273
= 20271 1
+ 20243 112
+ 5 20276
+ 20249 127
+ 17 20278
= 20279 25
+ 20249 1
+ 4621 1
+ 13365 20282
= 20281 20283
+ 13496 5
+ 20285 1
+ 13496 8
= 20286 20287
all 20288
spec 23 13345 2512
spec 20289 4619 20290
spec 20284 112 20291
refl 20277
law 20293
subst 20280 20276 20236 20292 20294
+ 20250 1
+ 17 20281
= 20296 20297
spec 2973 20243 2974
spec 20298 112 20299
subst 20275 20277 20237 20295 20300
refl 20270
law 20302
subst 20274 20269 20237 20301 20303
+ 20251 1
+ 7239 20296
= 20305 20306
+ 4563 5
+ 20308 1
+ 4563 8
= 20309 20310
all 20311
spec 23 13865 2512
spec 20312 20244 20313
spec 20307 112 20314
subst 20268 20270 20238 20304 20315
refl 20263
law 20317
subst 20267 20262 20238 20316 20318
+ 20252 1
+ 14530 20305
= 20320 20321
+ 14537 5
+ 20323 1
+ 14537 8
= 20324 20325
all 20326
spec 23 20234 2512
spec 20327 20245 20328
spec 20322 112 20329
subst 20261 20263 20239 20319 20330
refl 20257
law 20332
subst 20260 20256 20239 20331 20333
+ 20253 1
+ 5 20320
= 20335 20336
spec 22 20246 3716
spec 20337 112 20338
subst 20255 20257 20240 20334 20339
= 20217 2857
= 20216 1
+ 13344 234
+ 51 20343
* 13 20344
+ 5 17
+ 13337 375
+ 51 20347
* 20346 20348
= 20349 1
+ 20234 13865
+ 1 20351
+ 20352 20244
+ 14530 7239
+ 5 20354
+ 20355 20250
= 20356 1
+ 20351 20244
+ 1 20358
+ 20354 20250
+ 5 20360
= 20361 8
+ 20354 1
+ 14530 20273
= 20363 20364
spec 20327 13865 20328
spec 20365 20244 20366
refl 20359
law 20368
subst 20362 20358 20246 20367 20369
+ 20355 1
+ 5 20363
= 20371 20372
spec 22 20351 3716
spec 20373 20244 20374
subst 20357 20359 20247 20370 20375
* 1 20344
* 5 20344
+ 20377 20378
* 5 20348
* 17 20348
+ 20380 20381
= 20382 1
+ 20352 20378
+ 20355 20381
= 20385 20371
= 20381 1
* 5 20343
+ 3772 20388
* 17 51
* 17 20347
+ 20390 20391
= 20392 1
+ 5 20388
+ 17 20391
= 20395 25
+ 13337 1
* 17 20397
+ 13365 70
= 20398 20399
spec 14479 13344 14480
spec 20400 234 20401
refl 20394
law 20403
subst 20396 20388 20243 20402 20404
+ 1 20391
= 20392 20406
spec 53 5 2512
refl 20389
law 20409
subst 20407 3772 5 20408 20410
subst 20393 20394 20244 20405 20411
* 17 456
+ 20390 70
= 20413 20414
spec 14479 51 14480
spec 20415 20343 20416
subst 20387 20389 20244 20412 20417
refl 20384
law 20419
subst 20386 20378 20244 20418 20420
+ 1 20381
= 20382 20422
= 20380 1
* 1 20343
+ 52 20425
* 5 20347
+ 3772 20427
= 20428 1
+ 1 20425
+ 5 20427
= 20431 8
* 5 20397
+ 14530 59
= 20433 20434
spec 73 13344 3783
spec 20435 234 20436
refl 20430
law 20438
subst 20432 20425 20351 20437 20439
+ 1 20427
= 20428 20441
refl 20426
law 20443
subst 20442 52 1 3776 20444
subst 20429 20430 20352 20440 20445
spec 3782 20343 3784
subst 20424 20426 20352 20446 20447
refl 20379
law 20449
subst 20423 20377 20352 20448 20450
subst 20383 20384 20353 20421 20451
* 20346 1
+ 59 70
= 20453 20454
spec 80 1 2512
spec 79 5 20456
spec 20455 20344 20457
subst 20350 20379 20353 20452 20458
subst 20350 20353 20247 20376 20459
* 13 18484
* 20346 18519
= 20462 20453
= 18519 1
+ 20343 51
+ 20347 51
= 20466 1
+ 13344 12578
+ 13337 456
+ 51 20397
= 20469 20470
+ 13367 8
+ 13367 1
+ 5 20473
= 20472 20474
all 20475
spec 34 13344 2512
spec 20476 51 20477
spec 20471 234 20478
+ 13344 4073
+ 13337 2215
= 20481 20397
refl 20480
law 20483
subst 20482 4073 12578 12607 20484
+ 20347 1
+ 13337 1104
= 20486 20487
+ 13367 5
+ 20489 1
= 20490 20472
all 20491
spec 23 13344 2512
spec 20492 234 20493
spec 20488 51 20494
subst 20467 20480 20468 20485 20495
subst 20467 20468 20344 20479 20496
s 20343
= 1 20466
+ 20343 0
s 20500
+ 20347 0
s 20502
= 20503 193
add0 20343
law 20505
refl 20501
law 20507
subst 20504 20500 20343 20506 20508
addS 20343 0
law 20510
subst 20467 20501 20498 20509 20511
refl 20465
law 20513
subst 20499 20465 20498 20512 20514
= 18519 193
= 18518 1
* 3768 234
* 12578 375
= 20519 1
+ 234 13344
spec 9082 13344 9083
+ 19898 13344
+ 7354 13337
+ 1 13337
= 20524 20525
spec 56 234 2512
refl 20523
law 20528
subst 20526 19898 234 20527 20529
= 14486 14488
spec 2679 127 2680
spec 20531 234 20532
subst 20520 20523 20521 20530 20533
subst 20520 20521 20343 20522 20534
= 18518 4594
= 296 1
spec 14930 51 14931
= 1 4073
= 4073 1
= 12611 193
add0 127
law 20542
refl 3794
law 20544
subst 20541 3793 127 20543 20545
addS 127 0
law 20547
subst 20540 3794 335 20546 20548
refl 2520
law 20550
subst 20539 2520 335 20549 20551
subst 20537 2520 3768 20538 20552
refl 18483
law 20554
subst 20536 335 3768 20553 20555
subst 20517 20518 20343 20535 20556
refl 18484
law 20558
subst 20516 18483 20343 20557 20559
subst 20464 20498 20465 20515 20560
subst 20464 20465 20344 20497 20561
refl 20461
law 20563
subst 20463 18484 20344 20562 20564
= 20216 18524
spec 19754 1 19755
refl 20212
law 20568
subst 20566 8 13 20567 20569
subst 20342 20461 20345 20565 20570
subst 20342 20345 20247 20460 20571
refl 20213
law 20573
subst 20341 20212 20247 20572 20574
subst 20242 20248 20240 20340 20575
subst 20241 20213 20240 20576 20574
+ 20237 20352
+ 4621 127
+ 13365 20579
+ 17 20580
+ 20581 20355
= 20582 1
+ 13865 20236
+ 20234 20584
+ 1 20585
+ 5 20586
+ 7239 20580
+ 14530 20588
+ 5 20589
+ 17 20590
= 20591 1
+ 5 20585
+ 1 20593
+ 17 20589
+ 5 20595
= 20596 8
= 20595 1
+ 5 20584
+ 20234 20599
+ 17 20588
+ 14530 20601
= 20602 20266
+ 17 20273
+ 7239 25
= 20604 20605
+ 5 113
= 2971 20607
all 20608
spec 34 5 2512
spec 20609 13865 20610
spec 20606 20236 20611
refl 20600
law 20613
subst 20603 20599 20238 20612 20614
+ 17 20266
+ 14530 25
= 20616 20617
spec 20609 20234 20610
spec 20618 20584 20619
subst 20598 20600 20239 20615 20620
refl 20594
law 20622
subst 20597 20593 20239 20621 20623
spec 20609 1 20610
spec 32 20585 20625
subst 20592 20594 20240 20624 20626
+ 20236 20352
+ 5 20628
+ 20580 20355
+ 17 20630
= 20631 25
= 20630 1
+ 13865 20235
+ 20234 20634
+ 1 20635
+ 13345 20636
+ 7239 20579
+ 14530 20638
+ 5 20639
+ 13365 20640
= 20641 1
+ 13345 20635
+ 1 20643
+ 13365 20639
+ 5 20645
= 20646 8
= 20645 1
+ 13345 20634
+ 20234 20649
+ 13365 20638
+ 14530 20651
= 20652 20266
+ 13365 20273
+ 13365 1
+ 7239 20655
= 20654 20656
+ 13496 1
+ 5 20658
= 20287 20659
all 20660
spec 34 13345 2512
spec 20661 13865 20662
spec 20657 20235 20663
refl 20650
law 20665
subst 20653 20649 20584 20664 20666
+ 13365 20266
+ 14530 20655
= 20668 20669
spec 20661 20234 20662
spec 20670 20634 20671
subst 20648 20650 20585 20667 20672
refl 20644
law 20674
subst 20647 20643 20585 20673 20675
+ 13365 8
+ 5 20655
= 20677 20678
spec 20661 1 20662
spec 20679 20635 20680
subst 20642 20644 20586 20676 20681
+ 20235 20352
+ 13345 20683
+ 20579 20355
+ 13365 20685
= 20686 20655
= 20685 1
+ 13865 112
+ 20234 20689
+ 1 20690
+ 4619 20691
+ 7239 127
+ 14530 20693
+ 5 20694
+ 4621 20695
= 20696 1
+ 4619 20690
+ 1 20698
+ 4621 20694
+ 5 20700
= 20701 8
= 20700 1
+ 4619 20689
+ 20234 20704
+ 4621 20693
+ 14530 20706
= 20707 20266
+ 4621 20273
+ 7239 20282
= 20709 20710
+ 7024 8
+ 5 12840
= 20712 20713
all 20714
spec 34 4619 2512
spec 20715 13865 20716
spec 20711 112 20717
refl 20705
law 20719
subst 20708 20704 20634 20718 20720
+ 4621 20266
+ 14530 20282
= 20722 20723
spec 20715 20234 20716
spec 20724 20689 20725
subst 20703 20705 20635 20721 20726
refl 20699
law 20728
subst 20702 20698 20635 20727 20729
+ 4621 8
+ 5 20282
= 20731 20732
spec 20715 1 20716
spec 20733 20690 20734
subst 20697 20699 20636 20730 20735
+ 112 20352
+ 4619 20737
+ 127 20355
+ 4621 20739
= 20740 20282
= 20739 1
+ 112 20351
+ 1 20743
+ 127 20354
+ 5 20745
= 20746 8
= 20745 1
+ 112 13865
+ 20234 20749
+ 127 7239
+ 14530 20751
= 20752 20266
spec 2858 13865 2859
refl 20750
law 20755
subst 20753 20749 20689 20754 20756
+ 127 20266
+ 14530 128
= 20758 20759
spec 2726 20234 2727
spec 20760 13865 20761
subst 20748 20750 20690 20757 20762
refl 20744
law 20764
subst 20747 20743 20690 20763 20765
spec 2726 1 2727
spec 8371 20351 20767
subst 20742 20744 20691 20766 20768
refl 20738
law 20770
subst 20741 20737 20691 20769 20771
+ 20579 1
+ 4621 128
= 20773 20774
+ 7024 5
+ 20776 1
= 20777 20712
all 20778
spec 23 4619 2512
spec 20779 112 20780
spec 20775 20352 20781
subst 20688 20738 20692 20772 20782
subst 20688 20692 20636 20736 20783
refl 20684
law 20785
subst 20687 20683 20636 20784 20786
+ 20580 1
+ 13365 20773
= 20788 20789
spec 20289 20235 20290
spec 20790 20352 20791
subst 20633 20684 20637 20787 20792
subst 20633 20637 20586 20682 20793
refl 20629
law 20795
subst 20632 20628 20586 20794 20796
+ 20581 1
+ 17 20788
= 20798 20799
spec 2973 20236 2974
spec 20800 20352 20801
subst 20583 20629 20587 20797 20802
subst 20583 20587 20240 20627 20803
+ 20237 19068
+ 20581 20226
= 20806 20798
= 20226 1
* 20344 1
* 20348 5
= 20810 1
* 20343 1
+ 55 20812
* 20347 5
+ 238 20814
= 20815 1
+ 1 20812
+ 5 20814
= 20818 8
= 20814 1
* 13344 1
+ 20821 2624
* 13337 5
+ 20823 7246
= 20824 1
+ 20234 2624
+ 14530 7246
= 20827 20266
refl 20826
law 20829
subst 20828 2624 13865 13876 20830
= 20824 14495
= 20823 1
* 127 13865
* 234 7239
= 20835 1
* 2607 234
* 4619 1
* 5 2624
= 20838 20839
spec 85 127 9324
spec 20840 234 20841
* 2606 234
* 3864 375
= 20844 4594
= 2624 13865
spec 66 127 2512
spec 20846 1 20847
refl 20843
law 20849
subst 20845 2606 2607 20848 20850
= 1 20844
spec 14213 1 14214
spec 13821 234 20853
subst 20852 20843 20834 20854 20850
subst 20836 20843 20837 20851 20855
subst 20836 20837 20234 20842 20856
* 127 2624
* 234 7246
= 20859 2624
refl 20858
law 20861
subst 20860 2624 13865 13876 20862
spec 14697 1 14698
subst 20833 20858 20834 20863 20864
subst 20833 20834 20234 20857 20865
refl 20822
law 20867
subst 20832 20821 20234 20866 20868
subst 20825 20826 20351 20831 20869
* 20347 1
+ 14695 4578
= 20871 20872
* 20489 1
+ 14721 59
= 20874 20875
all 20876
spec 80 13344 2512
spec 20877 234 20878
spec 20873 1 20879
subst 20820 20822 20351 20870 20880
refl 20817
law 20882
subst 20819 20812 20351 20881 20883
+ 1 20814
= 20815 20885
refl 20813
law 20887
subst 20886 55 1 3743 20888
subst 20816 20817 20352 20884 20889
* 20348 1
+ 55 20871
= 20891 20892
spec 2679 20343 2680
spec 20893 1 20894
subst 20811 20813 20352 20890 20895
= 20226 64
subst 20897 18484 20344 20562 20229
subst 20808 20809 20352 20896 20898
refl 20805
law 20900
subst 20807 19068 20352 20899 20901
+ 1 20226
= 20232 20903
= 20223 1
= 20223 2857
= 20222 1
= 20222 70
refl 20219
law 20909
subst 20908 18484 20344 20562 20910
subst 20907 20378 20244 20418 20911
refl 20220
law 20913
subst 20906 20219 20244 20912 20914
subst 20905 20269 20237 20301 20915
+ 20220 19068
refl 20917
law 20918
subst 20904 20220 20237 20916 20919
subst 20233 20805 20578 20902 20920
subst 20233 20578 20240 20804 20921
subst 20233 20240 20213 20577 20922
subst 20225 19068 17 20231 20923
subst 20218 20220 375 20221 20924
mp 20214 20215 20925
intro 20926
mp 20211 2512 20927
intro 20928
gen 20929
mp 20206 2512 20930
intro 20931
dne 20932
mp 20203 2512 20933
intro 20934
gen 20935
mp 688 20198 20936
intro 20937
dne 20938
mp 702 20192 20939
intro 20940
intro 20941
intro 20942
gen 20943
gen 20944
gen 20945
gen 20946
gen 20947
mp 712 20185 20948
intro 20949
+ 15123 17
* 883 20951
+ 112 20952
= 20953 1
* 1 4546
* 112 112
* 17 20956
* 1 20957
+ 17 4546
+ 5 20959
+ 20958 20960
+ 20955 20961
+ 9317 20962
+ 64 20963
* 5 20951
+ 20965 112
* 20966 335
+ 20967 17
= 1 20968
= 20968 1
+ 20958 20959
+ 20955 20971
+ 9317 20972
+ 64 20973
+ 20974 5
* 5 4891
* 127 127
* 112 20977
* 5 20978
+ 112 4891
+ 20979 20980
+ 20976 20981
+ 13374 20982
+ 4542 20983
+ 20984 17
= 20985 1
+ 20973 5
+ 64 20987
+ 20983 17
+ 4542 20989
= 20990 14062
= 20989 1
+ 20972 5
+ 9317 20993
+ 20982 17
+ 13374 20995
= 20996 13403
= 20995 1
+ 20971 5
+ 20955 20999
+ 20981 17
+ 20976 21001
+ 20976 1
= 21002 21003
= 21001 1
+ 20959 5
+ 20958 21006
+ 20980 17
+ 20979 21008
+ 20979 1
= 21009 21010
= 21008 1
+ 5 4546
+ 17 21013
+ 112 25
+ 17 113
= 21015 21016
spec 8372 5 8373
spec 21017 4546 21018
+ 17 14045
+ 4891 17
+ 112 21021
= 21022 113
+ 4891 1
+ 1 4891
= 21024 21025
spec 15 4546 2512
spec 21026 5 21027
refl 21020
law 21029
subst 21023 14045 21013 21028 21030
+ 20980 1
+ 112 21024
= 21032 21033
spec 8386 4546 8387
spec 21034 5 21035
subst 21012 21020 21014 21031 21036
subst 21012 21014 20960 21019 21037
refl 21007
law 21039
subst 21011 21006 20960 21038 21040
+ 20981 1
+ 20979 21032
= 21042 21043
* 234 234
* 127 21045
* 17 21046
+ 21047 5
+ 21048 1
+ 21047 8
= 21049 21050
all 21051
spec 23 20958 2512
spec 21052 20959 21053
spec 21044 5 21054
subst 21005 21007 20961 21041 21055
refl 21000
law 21057
subst 21004 20999 20961 21056 21058
+ 20982 1
+ 20976 21042
= 21060 21061
* 17 13344
+ 21063 5
+ 21064 1
+ 21063 8
= 21065 21066
all 21067
spec 23 20955 2512
spec 21068 20971 21069
spec 21062 5 21070
subst 20998 21000 20962 21059 21071
refl 20994
law 21073
subst 20997 20993 20962 21072 21074
+ 20983 1
+ 13374 21060
= 21076 21077
spec 13776 20972 13777
spec 21078 5 21079
subst 20992 20994 20963 21075 21080
refl 20988
law 21082
subst 20991 20987 20963 21081 21083
+ 20984 1
+ 4542 21076
= 21085 21086
spec 14950 20973 14951
spec 21087 5 21088
subst 20986 20988 20964 21084 21089
= 20968 42
= 20967 1
+ 20955 17
+ 64 21093
* 21094 2851
+ 20976 112
+ 4542 21096
* 21097 3768
= 21098 1
+ 64 9317
+ 21100 20972
+ 4542 13374
+ 21102 1
+ 4542 13403
= 21103 21104
spec 14950 9317 14951
spec 21105 20972 21106
* 64 2851
* 21093 2851
+ 21108 21109
* 4542 3768
* 21096 3768
+ 21111 21112
= 21113 1
+ 21100 21109
+ 21102 21112
= 21116 21103
= 21112 1
+ 20955 20958
+ 21119 20959
+ 20976 20979
+ 21121 1
+ 20976 21010
= 21122 21123
spec 21068 20958 21069
spec 21124 20959 21125
* 20955 2851
* 17 2851
+ 21127 21128
* 20976 3768
* 112 3768
+ 21130 21131
= 21132 1
+ 21119 21128
+ 21121 21131
= 21135 21122
= 21131 1
+ 20390 4546
* 112 51
+ 21139 4891
= 21140 21025
spec 53 17 2512
refl 21138
law 21143
subst 21141 20390 17 21142 21144
* 112 456
+ 21139 478
= 21146 21147
all 3862
spec 74 17 2512
spec 21149 51 21150
spec 21148 112 21151
subst 21137 21138 20959 21145 21152
refl 21134
law 21154
subst 21136 21128 20959 21153 21155
+ 1 21131
= 21132 21157
= 21130 1
* 20955 51
* 20955 112
+ 21160 21161
* 20976 51
* 20976 127
+ 21163 21164
= 21165 1
+ 20955 21161
+ 20976 21164
= 21168 21003
= 21164 1
* 4546 112
* 1 21171
* 4891 127
* 5 21173
= 21174 59
* 112 2606
= 4894 21176
spec 4584 112 4585
spec 21177 112 21178
refl 21172
law 21180
subst 21175 21171 20957 21179 21181
* 20976 1
* 5 4894
= 21183 21184
spec 85 4546 9324
spec 21185 112 21186
subst 21170 21172 20958 21182 21187
refl 21167
law 21189
subst 21169 21161 20958 21188 21190
+ 1 21164
= 21165 21192
spec 53 20955 2512
refl 21162
law 21195
subst 21193 21160 20955 21194 21196
subst 21166 21167 21119 21191 21197
* 20976 456
+ 21163 21183
= 21199 21200
* 21063 8
* 21063 5
* 21063 1
+ 21203 21204
= 21202 21205
all 21206
spec 74 20955 2512
spec 21207 51 21208
spec 21201 112 21209
subst 21159 21162 21119 21198 21210
refl 21129
law 21212
subst 21158 21127 21119 21211 21213
subst 21133 21134 21120 21156 21214
* 21096 1
+ 21183 478
= 21216 21217
* 21064 1
+ 21204 59
= 21219 21220
all 21221
spec 80 20955 2512
spec 21222 17 21223
spec 21218 2851 21224
subst 21118 21129 21120 21215 21225
subst 21118 21120 20972 21126 21226
refl 21115
law 21228
subst 21117 21109 20972 21227 21229
+ 1 21112
= 21113 21231
= 21111 1
* 64 51
+ 21234 8772
* 4542 51
+ 21236 9093
= 21237 1
+ 64 8772
+ 4542 9093
= 21240 14062
refl 21239
law 21242
subst 21241 8772 9317 9326 21243
+ 1 9093
= 21237 21245
spec 53 64 2512
refl 21235
law 21248
subst 21246 21234 64 21247 21249
subst 21238 21239 21100 21244 21250
* 4542 456
+ 21236 9321
= 21252 21253
spec 14911 51 14912
spec 21254 112 21255
subst 21233 21235 21100 21251 21256
refl 21110
law 21258
subst 21232 21108 21100 21257 21259
subst 21114 21115 21101 21230 21260
* 21097 1
+ 9321 21216
= 21262 21263
spec 14049 21093 14050
spec 21264 2851 21265
subst 21099 21110 21101 21261 21266
subst 21099 21101 20974 21107 21267
* 21094 373
* 21097 335
= 21270 21262
refl 21269
law 21272
subst 21271 373 2851 3807 21273
= 20967 3336
= 20966 1
+ 64 20955
+ 21277 17
+ 4542 20976
+ 21279 1
+ 4542 21003
= 21280 21281
spec 14950 20955 14951
spec 21282 17 21283
= 20966 7631
= 20965 1
* 1 21013
* 5 25
+ 4542 59
= 21288 21289
spec 73 5 3783
spec 21290 4546 21291
= 20965 59
= 20951 1
= 20951 42
spec 2608 17 2609
refl 668
law 21297
subst 21295 572 4546 21296 21298
subst 21294 14045 21013 21028 21299
refl 671
law 21301
subst 21293 668 21013 21300 21302
subst 21286 21287 21277 21292 21303
refl 672
law 21305
subst 21285 671 21277 21304 21306
subst 21276 21278 21094 21284 21307
refl 673
law 21309
subst 21275 672 21094 21308 21310
subst 21092 21269 21095 21274 21311
subst 21092 21095 20974 21268 21312
refl 674
law 21314
subst 21091 673 20974 21313 21315
subst 20970 20975 20964 21090 21316
subst 20969 674 20964 21317 21315
+ 20958 21013
+ 20955 21319
+ 9317 21320
+ 64 21321
+ 17 21322
+ 17 4891
+ 20979 21324
+ 20976 21325
+ 13374 21326
+ 4542 21327
+ 112 21328
= 21329 1
+ 17 21321
+ 64 21331
+ 112 21327
+ 4542 21333
= 21334 14062
= 21333 1
+ 17 21320
+ 9317 21337
+ 112 21326
+ 13374 21339
= 21340 13403
= 21339 1
+ 17 21319
+ 20955 21343
+ 112 21325
+ 20976 21345
= 21346 21003
= 21345 1
+ 20958 21014
+ 112 21324
+ 20979 21350
= 21351 21010
refl 21349
law 21353
subst 21352 21014 20960 21019 21354
+ 112 21010
+ 20979 113
= 21356 21357
spec 8372 20958 8373
spec 21358 21013 21359
subst 21348 21349 20961 21355 21360
refl 21344
law 21362
subst 21347 21343 20961 21361 21363
+ 112 21003
+ 20976 113
= 21365 21366
spec 8372 20955 8373
spec 21367 21319 21368
subst 21342 21344 20962 21364 21369
refl 21338
law 21371
subst 21341 21337 20962 21370 21372
+ 112 13403
+ 13374 113
= 21374 21375
spec 8372 9317 8373
spec 21376 21320 21377
subst 21336 21338 20963 21373 21378
refl 21332
law 21380
subst 21335 21331 20963 21379 21381
+ 112 14062
+ 4542 113
= 21383 21384
spec 8372 64 8373
spec 21385 21321 21386
subst 21330 21332 20964 21382 21387
= 20953 113
= 20952 1
+ 51 3684
* 21391 21013
+ 51 3687
* 21393 21324
= 21394 1
+ 9317 21119
+ 64 21396
+ 21013 21397
+ 13374 21121
+ 4542 21399
+ 21324 21400
= 21401 1
+ 20958 4546
+ 20955 21403
+ 9317 21404
+ 64 21405
+ 5 21406
+ 20979 4891
+ 20976 21408
+ 13374 21409
+ 4542 21410
+ 17 21411
= 21412 1
+ 5 21405
+ 64 21414
+ 17 21410
+ 4542 21416
= 21417 14062
= 21416 1
+ 5 21404
+ 9317 21420
+ 17 21409
+ 13374 21422
= 21423 13403
= 21422 1
+ 5 21403
+ 20955 21426
+ 17 21408
+ 20976 21428
= 21429 21003
+ 17 21010
+ 20979 25
= 21431 21432
spec 20609 20958 20610
spec 21433 4546 21434
refl 21427
law 21436
subst 21430 21426 21319 21435 21437
+ 17 21003
+ 20976 25
= 21439 21440
spec 20609 20955 20610
spec 21441 21403 21442
subst 21425 21427 21320 21438 21443
refl 21421
law 21445
subst 21424 21420 21320 21444 21446
+ 17 13403
+ 13374 25
= 21448 21449
spec 20609 9317 20610
spec 21450 21404 21451
subst 21419 21421 21321 21447 21452
refl 21415
law 21454
subst 21418 21414 21321 21453 21455
+ 17 14062
+ 4542 25
= 21457 21458
spec 20609 64 20610
spec 21459 21405 21460
subst 21413 21415 21322 21456 21461
+ 4546 21397
+ 5 21463
+ 4891 21400
+ 17 21465
= 21466 25
= 21465 1
+ 4546 21396
+ 64 21469
+ 4891 21399
+ 4542 21471
= 21472 14062
= 21471 1
+ 4546 21119
+ 9317 21475
+ 4891 21121
+ 13374 21477
= 21478 13403
= 21477 1
+ 4546 20958
+ 20955 21481
+ 4891 20979
+ 20976 21483
= 21484 21003
spec 21026 20958 21027
refl 21482
law 21487
subst 21485 21481 21403 21486 21488
+ 4891 21003
+ 20976 21024
= 21490 21491
+ 13344 8
+ 13344 1
+ 5 21494
= 21493 21495
all 21496
spec 34 4546 2512
spec 21497 20955 21498
spec 21492 20958 21499
subst 21480 21482 21404 21489 21500
refl 21476
law 21502
subst 21479 21475 21404 21501 21503
+ 4891 13403
+ 13374 21024
= 21505 21506
spec 21497 9317 21498
spec 21507 21119 21508
subst 21474 21476 21405 21504 21509
refl 21470
law 21511
subst 21473 21469 21405 21510 21512
+ 4891 14062
+ 4542 21024
= 21514 21515
spec 21497 64 21498
spec 21516 21396 21517
subst 21468 21470 21406 21513 21518
refl 21464
law 21520
subst 21467 21463 21406 21519 21521
+ 21324 1
+ 17 21024
= 21523 21524
spec 2973 4546 2974
spec 21525 21397 21526
subst 21402 21464 21407 21522 21527
subst 21402 21407 21322 21462 21528
* 51 21013
* 3684 21013
+ 21530 21531
* 51 21324
* 3687 21324
+ 21533 21534
= 21535 1
+ 21013 21531
+ 21324 21534
= 21538 21523
= 21534 1
+ 9317 20958
+ 21277 21541
+ 13374 20979
+ 21279 21543
= 21544 1
+ 20955 21541
+ 64 21546
+ 20976 21543
+ 4542 21548
= 21549 14062
+ 20976 13403
+ 13374 21003
= 21551 21552
+ 21063 1
+ 5 21554
= 21066 21555
all 21556
spec 34 20955 2512
spec 21557 9317 21558
spec 21553 20958 21559
refl 21547
law 21561
subst 21550 21546 21396 21560 21562
spec 21282 21541 21283
subst 21545 21547 21397 21563 21564
* 3679 21013
+ 21287 21566
* 5 21324
* 3686 21324
+ 21568 21569
= 21570 1
+ 21277 21566
+ 21279 21569
= 21573 21280
= 21569 1
* 3679 5
* 3679 4546
+ 21576 21577
* 3686 17
* 3686 4891
+ 21579 21580
= 21581 1
+ 9317 21577
+ 13374 21580
= 21584 13403
= 21580 1
* 112 4546
* 1 21587
* 127 4891
* 5 21589
= 21590 59
= 21589 1
* 572 112
* 15123 127
= 21594 2607
refl 21593
law 21596
subst 21595 572 4546 21296 21597
= 1 21594
* 15123 1
* 127 478
= 21600 21601
spec 13822 17 13823
spec 21602 112 21603
subst 21599 21593 21587 21604 21597
subst 21592 21593 21171 21598 21605
subst 21592 21171 20957 21179 21606
refl 21588
law 21608
subst 21591 21587 20957 21607 21609
* 3686 1
* 5 2606
= 21611 21612
spec 85 112 9324
spec 21613 4546 21614
subst 21586 21588 20958 21610 21615
refl 21583
law 21617
subst 21585 21577 20958 21616 21618
+ 1 21580
= 21581 21620
= 21579 1
* 1 148
* 5 146
= 21624 59
refl 21623
law 21626
subst 21625 148 2537 2610 21627
spec 21613 5 21614
subst 21622 21623 9317 21628 21629
refl 21578
law 21631
subst 21621 21576 9317 21630 21632
subst 21582 21583 21541 21619 21633
* 3686 25
+ 21579 21611
= 21635 21636
* 3702 8
* 3702 5
* 3702 1
+ 21639 21640
= 21638 21641
all 21642
spec 74 3679 2512
spec 21643 5 21644
spec 21637 4546 21645
subst 21575 21578 21541 21634 21646
refl 21572
law 21648
subst 21574 21566 21541 21647 21649
+ 1 21569
= 21570 21651
refl 21567
law 21653
subst 21652 21287 21277 21292 21654
subst 21571 21572 21542 21650 21655
* 3687 1
+ 59 21611
= 21657 21658
spec 79 3679 20456
spec 21659 21013 21660
subst 21540 21567 21542 21656 21661
subst 21540 21542 21397 21565 21662
refl 21537
law 21664
subst 21539 21531 21397 21663 21665
+ 1 21534
= 21535 21667
= 21533 1
* 51 4546
+ 238 21670
* 51 4891
+ 2563 21672
= 21673 1
+ 5 21670
+ 17 21672
= 21676 25
spec 56 4546 2512
refl 21675
law 21679
subst 21677 21670 4546 21678 21680
+ 1 21672
= 21673 21682
refl 21671
law 21684
subst 21683 238 5 2667 21685
subst 21674 21675 21013 21681 21686
spec 3031 4546 3032
subst 21669 21671 21013 21687 21688
refl 21532
law 21690
subst 21668 21530 21013 21689 21691
subst 21536 21537 21398 21666 21692
* 21393 1
+ 55 21657
= 21694 21695
spec 2679 3684 2680
spec 21696 21013 21697
subst 21395 21532 21398 21693 21698
subst 21395 21398 21322 21529 21699
* 21391 668
* 21393 20951
= 21702 21694
refl 21701
law 21704
subst 21703 668 21013 21300 21705
* 1 20951
= 20952 21707
= 883 1
+ 3684 51
+ 3687 51
= 21711 1
+ 51 3679
+ 1 21713
+ 5 456
= 21715 2757
spec 34 1 2512
spec 33 51 21717
spec 21716 3679 21718
+ 3679 51
+ 1 21720
+ 3686 51
+ 5 21722
= 21723 8
= 3699 3774
spec 15 3679 2512
spec 21725 51 21726
refl 21721
law 21728
subst 21724 21720 21713 21727 21729
spec 3715 51 3717
subst 21712 21721 21714 21730 21731
subst 21712 21714 21391 21719 21732
s 3684
= 1 21711
+ 3684 0
s 21736
+ 3687 0
s 21738
= 21739 193
add0 3684
law 21741
refl 21737
law 21743
subst 21740 21736 3684 21742 21744
addS 3684 0
law 21746
subst 21712 21737 21734 21745 21747
refl 21710
law 21749
subst 21735 21710 21734 21748 21750
= 883 193
= 786 1
* 2851 1
* 3768 5
= 21755 1
+ 55 478
+ 238 3844
= 21758 1
+ 1 478
+ 5 3844
= 21761 8
refl 21760
law 21763
subst 21762 478 3679 3850 21764
= 21758 3854
refl 21757
law 21767
subst 21766 55 1 3743 21768
subst 21759 21760 3684 21765 21769
spec 3900 1 3901
subst 21756 21757 3684 21770 21771
= 786 64
refl 527
law 21774
subst 21773 373 2851 3807 21775
subst 21753 21754 3684 21772 21776
refl 667
law 21778
subst 21752 527 3684 21777 21779
subst 21709 21734 21710 21751 21780
subst 21709 21710 21391 21733 21781
refl 669
law 21783
subst 21708 667 21391 21782 21784
subst 21390 21701 21392 21706 21785
subst 21390 21392 21322 21700 21786
refl 670
law 21788
subst 21389 669 21322 21787 21789
subst 20954 21323 20964 21388 21790
subst 20954 20964 674 21318 21791
gen 21792
gen 21793
gen 21794
gen 21795
mp 679 20950 21796
intro 21797
imp 646 19781
all 21799
imp 21800 89
all 21801
imp 21802 89
imp 204 21803
all 21804
spec 21804 1 2512
spec 92 1 2512
mp 92 21806 21807
intro 21808
imp 526 19781
all 21810
imp 21811 89
all 21812
imp 21813 89
imp 602 21814
imp 21804 21815
all 21816
imp 1230 657
all 21818
imp 21819 89
all 21820
imp 21821 89
imp 97 21822
ind 21804
* 6 112
s 21825
* 21826 1
* 259 0
s 21828
= 21827 21829
imp 21830 89
all 21831
imp 21832 89
imp 1230 21833
all 21834
spec 21820 0 2512
spec 181 1 2512
imp 97 186
imp 440 21838
imp 108 15958
imp 1731 21840
all 21841
spec 125 193 2512
spec 21842 0 21843
spec 21839 1 21844
mp 1230 21845 2512
mp 97 21846 10014
mp 180 21837 21847
intro 21848
dne 21849
intro 21850
gen 21851
mp 21835 21836 21852
intro 21853
intro 21854
mp 21823 21824 21855
spec 19027 5 19028
mp 102 21857 19030
mp 602 21858 2512
mp 204 2512 21859
* 18519 17
s 21861
= 19791 21862
imp 21863 89
all 21864
imp 21865 89
imp 11249 21866
all 21867
imp 21868 89
all 21869
imp 21870 89
* 607 5
= 21872 19981
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
* 736 5
= 21879 19992
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 11212 21886
imp 11044 21887
imp 18517 21888
imp 18510 21889
imp 18082 18567
imp 469 21891
all 21892
* 902 5
s 20017
= 21894 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 602 21902
imp 10108 21903
imp 21893 21904
imp 18563 21905
all 21906
= 456 337
imp 21908 89
all 21909
imp 21910 89
= 59 298
imp 21912 89
all 21913
imp 21914 89
imp 587 21915
imp 469 21916
all 21917
* 934 5
* 17806 1
s 21920
= 21919 21921
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 602 21928
imp 598 21929
imp 21918 21930
imp 21911 21931
all 21932
all 21933
spec 623 112 2512
spec 21934 17 21935
spec 21907 17 21936
spec 21890 5 21937
mp 583 21938 2512
mp 594 21939 2512
spec 92 17 2512
mp 10988 21940 21941
mp 955 21942 2512
= 7 296
imp 21944 89
all 21945
imp 21946 89
* 20121 17
s 21948
= 20153 21949
imp 21950 89
all 21951
imp 21952 89
imp 21947 21953
all 21954
imp 21955 89
all 21956
imp 21957 89
= 7 376
imp 21959 89
all 21960
imp 21961 89
* 18780 1
* 18811 17
s 21964
= 21963 21965
imp 21966 89
all 21967
imp 21968 89
imp 21962 21969
all 21970
imp 21971 89
all 21972
imp 21973 89
* 127 21949
+ 21975 17
* 20121 21976
s 21977
= 20153 21978
imp 21979 89
all 21980
imp 21981 89
imp 21947 21982
all 21983
* 17 19981
+ 21985 1
spec 21972 21986 2512
* 934 1
= 21988 5
imp 21989 89
all 21990
imp 21991 89
s 20226
* 19840 21993
* 112 21993
+ 21995 5
* 18519 21996
s 21997
= 1 21978
* 20121 1
s 22000
* 127 22001
+ 22002 1
* 20121 22003
s 22004
* 20123 22001
= 22005 22006
* 18811 1
s 22008
* 5 22009
+ 22010 1
* 18811 22011
s 22012
* 18811 5
s 22014
* 22015 22009
= 22013 22016
all 22017
spec 634 18519 2512
spec 22018 112 22019
spec 22007 5 22020
refl 21998
law 22022
subst 21999 21998 21994 22021 22023
imp 10310 89
* 20123 21949
= 20153 22026
imp 22027 89
all 22028
imp 22029 89
* 18811 234
s 22031
= 21988 22032
imp 22033 89
all 22034
imp 22035 89
* 22032 5
= 21988 22037
imp 22038 89
all 22039
imp 22040 89
imp 22036 22041
= 20073 17
imp 22043 89
all 22044
imp 22045 89
= 20073 69
imp 22047 89
all 22048
imp 22049 89
imp 22046 22050
all 22051
* 193 375
s 22053
spec 489 22054 2512
spec 22052 19840 22055
spec 22042 21993 22056
= 7 234
imp 22058 89
all 22059
imp 22060 89
= 21963 22032
imp 22062 89
all 22063
imp 22064 89
imp 20150 22065
spec 22066 1 2512
spec 209 127 19728
spec 492 1 2512
spec 491 127 22069
mp 21947 22070 2512
mp 4358 22068 22071
mp 22025 22072 2512
mp 22061 22067 22073
mp 20157 22057 22074
mp 22030 2512 22075
intro 22076
* 18811 112
s 22078
* 22032 22079
= 21963 22080
imp 22081 89
all 22082
imp 22083 89
subst 7519 1 127 2512 7618
* 376 298
s 22086
* 22087 1
= 22088 5
imp 22089 89
all 22090
imp 22091 89
* 21993 19840
= 1 22026
* 20123 1
* 1 20123
= 22095 22096
spec 66 19840 2512
spec 22097 21993 22098
refl 21994
law 22100
subst 22094 21994 22093 22099 22101
* 17776 1
= 22103 21949
imp 22104 89
all 22105
imp 22106 89
= 22088 22079
imp 22108 89
all 22109
imp 22110 89
* 22079 5
= 22088 22112
imp 22113 89
all 22114
imp 22115 89
imp 22111 22116
* 338 327
s 22118
* 22119 1
= 22120 17
imp 22121 89
all 22122
imp 22123 89
= 22120 69
imp 22125 89
all 22126
imp 22127 89
imp 22124 22128
all 22129
spec 489 17747 2512
spec 22130 21993 22131
spec 22117 19840 22132
* 17747 17
= 22134 21993
spec 22105 17 2512
mp 22135 22136 2512
intro 22137
mp 22107 22133 22138
subst 22092 22093 21994 22102 22139
subst 22084 127 1 22085 22140
mp 22030 2512 22141
intro 22142
mp 22025 22077 22143
intro 22144
dne 22145
subst 21992 21994 21998 22024 22146
intro 22147
gen 22148
mp 21984 21987 22149
intro 22150
mp 21974 2512 22151
intro 22152
gen 22153
mp 21875 2512 22154
intro 22155
dne 22156
mp 21958 2512 22157
intro 22158
gen 22159
mp 21878 21943 22160
intro 22161
dne 22162
mp 21871 2512 22163
intro 22164
gen 22165
mp 21802 21860 22166
intro 22167
dne 22168
intro 22169
intro 22170
gen 22171
mp 21817 21856 22172
mp 21805 21809 22173
intro 22174
intro 22175
gen 22176
gen 22177
mp 666 21798 22178
intro 22179
s 148
* 17 22181
+ 22182 5
* 112 22183
s 22184
= 22185 1
* 17 17
* 5 22187
* 1 22188
+ 2699 4542
+ 22189 22190
+ 51 22191
s 572
* 22193 22181
= 1 22194
= 22194 1
+ 51 4542
+ 51 2699
* 22197 22198
+ 51 4546
+ 51 2537
* 22200 22201
= 22202 1
+ 22189 4542
+ 22198 22204
* 5 20957
+ 22206 4546
+ 22201 22207
= 22208 1
+ 2699 22204
+ 51 22210
+ 2537 22207
+ 51 22212
= 22213 456
+ 22206 1
+ 2537 22215
+ 2537 1
+ 22206 22217
= 22216 22218
+ 2586 8
+ 5 2588
= 22220 22221
all 22222
spec 34 2699 2512
spec 22223 22189 22224
spec 22219 4542 22225
refl 22211
law 22227
subst 22214 22210 22191 22226 22228
+ 22201 1
+ 51 22217
= 22230 22231
spec 2759 2699 2760
spec 22232 22204 22233
subst 22209 22211 22192 22229 22234
* 51 22198
* 4542 22198
+ 22236 22237
* 51 22201
* 4546 22201
+ 22239 22240
= 22241 1
+ 22198 22237
+ 22201 22240
= 22244 22230
= 22240 1
+ 4542 22189
+ 1 4546
= 4916 22248
spec 15 4542 2512
spec 22249 22189 22250
* 4542 2699
+ 21236 22252
* 4546 51
* 4546 2537
+ 22254 22255
= 22256 1
+ 4542 22252
+ 4546 22255
= 22259 4916
= 22255 1
* 1 22187
* 5 22262
* 5 20956
* 17 22264
= 22265 1
* 64 22187
spec 9323 22187 9325
* 59 22187
* 69 20956
* 1 20956
= 22270 22271
refl 22269
law 22273
subst 22272 59 64 9330 22274
= 1 22270
spec 84 22187 14074
subst 22276 22269 22263 22277 22274
subst 22266 22269 22267 22275 22278
subst 22266 22267 22189 22268 22279
* 17 2699
* 5 22281
* 112 2537
* 17 22283
= 22284 70
= 22283 1
* 2699 17
* 2537 1
* 5 478
= 22288 22289
spec 85 17 9324
spec 22290 17 22291
* 70 17
* 148 112
= 22294 3679
spec 4757 1 4758
refl 22293
law 22297
subst 22295 70 2699 22296 22298
= 1 22294
spec 4584 1 4585
spec 4627 17 22301
subst 22300 22293 22281 22302 22298
subst 22286 22293 22287 22299 22303
subst 22286 22287 22262 22292 22304
refl 22282
law 22306
subst 22285 22281 22262 22305 22307
spec 4881 2699 4882
subst 22261 22282 22263 22308 22309
subst 22261 22263 22189 22280 22310
refl 22258
law 22312
subst 22260 22252 22189 22311 22313
+ 1 22255
= 22256 22315
spec 53 4542 2512
refl 22253
law 22318
subst 22316 21236 4542 22317 22319
subst 22257 22258 22247 22314 22320
* 4546 456
+ 22254 4879
= 22322 22323
* 4891 8
* 4891 5
+ 22326 4894
= 22325 22327
all 22328
spec 74 4542 2512
spec 22329 51 22330
spec 22324 2699 22331
subst 22246 22253 22247 22321 22332
subst 22246 22247 22204 22251 22333
refl 22243
law 22335
subst 22245 22237 22204 22334 22336
+ 1 22240
= 22241 22338
= 22239 1
* 51 2699
+ 2773 22341
+ 2773 2996
= 22343 1
+ 51 22341
+ 51 2996
= 22346 456
spec 56 2699 2512
refl 22345
law 22349
subst 22347 22341 2699 22348 22350
+ 1 2996
= 22343 22352
refl 22342
law 22354
subst 22353 2773 51 2817 22355
subst 22344 22345 22198 22351 22356
spec 2824 2699 2825
subst 22340 22342 22198 22357 22358
refl 22238
law 22360
subst 22339 22236 22198 22359 22361
subst 22242 22243 22205 22337 22362
* 22200 1
+ 55 4879
= 22364 22365
spec 2679 4542 2680
spec 22366 22198 22367
subst 22203 22238 22205 22363 22368
subst 22203 22205 22192 22235 22369
* 22197 625
* 22200 22181
= 22372 22364
= 22181 1
+ 2699 51
+ 1 2537
= 22217 22376
spec 15 2699 2512
spec 22377 51 22378
s 2699
+ 2537 51
= 1 22381
= 22381 1
+ 2699 0
s 22384
+ 2537 0
s 22386
= 22387 193
add0 2699
law 22389
refl 22385
law 22391
subst 22388 22384 2699 22390 22392
addS 2699 0
law 22394
subst 22383 22385 22380 22393 22395
refl 22375
law 22397
subst 22382 22375 22380 22396 22398
= 22181 193
refl 625
law 22401
subst 22400 70 2699 22296 22402
subst 22374 22380 22375 22399 22403
subst 22374 22375 22198 22379 22404
refl 22371
law 22406
subst 22373 625 22198 22405 22407
* 1 22181
= 22194 22409
= 22193 1
+ 4542 51
spec 22249 51 22250
s 4542
+ 4546 51
= 1 22415
= 22415 1
+ 4542 0
s 22418
+ 4546 0
s 22420
= 22421 193
add0 4542
law 22423
refl 22419
law 22425
subst 22422 22418 4542 22424 22426
addS 4542 0
law 22428
subst 22417 22419 22414 22427 22429
refl 22412
law 22431
subst 22416 22412 22414 22430 22432
= 22193 193
refl 630
law 22435
subst 22434 69 4542 4759 22436
subst 22411 22414 22412 22433 22437
subst 22411 22412 22197 22413 22438
refl 631
law 22440
subst 22410 630 22197 22439 22441
subst 22196 22371 22199 22408 22442
subst 22196 22199 22192 22370 22443
subst 22195 631 22192 22444 22441
+ 22191 51
+ 2537 4546
+ 22206 22447
+ 22448 51
= 22449 1
+ 51 22190
+ 22189 22451
+ 22206 456
+ 51 22215
= 22453 22454
* 17 20978
+ 22456 8
+ 22456 1
+ 5 22458
= 22457 22459
all 22460
spec 34 22189 2512
spec 22461 51 22462
spec 22455 22190 22463
+ 22190 51
+ 22189 22465
+ 22447 51
+ 22206 22467
= 22468 22215
= 22467 1
+ 2699 22197
+ 2537 456
= 22472 22231
spec 22223 51 22224
spec 22473 4542 22474
+ 2699 22412
+ 2537 22415
= 22477 22217
refl 22476
law 22479
subst 22478 22412 22197 22413 22480
+ 22447 1
+ 2537 4916
= 22482 22483
+ 2586 5
+ 22485 1
= 22486 22220
all 22487
spec 23 2699 2512
spec 22488 4542 22489
spec 22484 51 22490
subst 22470 22476 22471 22481 22491
subst 22470 22471 22451 22475 22492
refl 22466
law 22494
subst 22469 22465 22451 22493 22495
+ 22448 1
+ 22206 22482
= 22497 22498
+ 22456 5
+ 22500 1
= 22501 22457
all 22502
spec 23 22189 2512
spec 22503 22190 22504
spec 22499 51 22505
subst 22450 22466 22452 22496 22506
subst 22450 22452 22192 22464 22507
s 22191
= 1 22449
+ 22191 0
s 22511
+ 22448 0
s 22513
= 22514 193
add0 22191
law 22516
refl 22512
law 22518
subst 22515 22511 22191 22517 22519
addS 22191 0
law 22521
subst 22450 22512 22509 22520 22522
refl 22446
law 22524
subst 22510 22446 22509 22523 22525
= 22185 193
= 22184 1
* 1 4542
+ 22529 5
+ 1 22530
* 17 22531
* 5 4546
+ 22533 17
+ 5 22534
* 112 22535
= 22536 1
* 17 22530
+ 70 22538
* 112 22534
+ 148 22540
= 22541 1
+ 2699 22538
+ 2537 22540
= 22544 22217
= 22540 1
* 17 22529
+ 22547 69
* 112 22533
+ 22549 572
= 22550 1
+ 22189 69
+ 22206 572
= 22553 22215
refl 22552
law 22555
subst 22554 69 4542 4759 22556
+ 1 572
= 22550 22558
= 22549 1
* 17 4542
* 1 22561
* 5 21587
= 22563 59
= 21587 1
* 4542 17
spec 4881 17 4882
* 69 17
= 21593 3679
refl 22568
law 22570
subst 22569 69 4542 4759 22571
= 1 21593
spec 4933 17 4934
subst 22573 22568 22561 22574 22571
subst 22565 22568 22566 22572 22575
subst 22565 22566 22188 22567 22576
refl 22562
law 22578
subst 22564 22561 22188 22577 22579
* 2699 4542
spec 22290 4542 22291
* 70 4542
* 148 4546
= 22584 20955
refl 22583
law 22586
subst 22585 70 2699 22296 22587
= 1 22584
spec 4627 4542 22301
subst 22589 22583 22547 22590 22587
subst 22560 22583 22581 22588 22591
subst 22560 22581 22562 22582 22592
subst 22560 22562 22189 22580 22593
refl 22548
law 22595
subst 22559 22547 22189 22594 22596
subst 22551 22552 22204 22557 22597
+ 22533 1
* 112 22599
+ 22549 478
= 22600 22601
spec 21149 22529 21150
spec 22602 5 22603
subst 22546 22548 22204 22598 22604
refl 22543
law 22606
subst 22545 22538 22204 22605 22607
+ 1 22540
= 22541 22609
refl 22539
law 22611
subst 22610 70 2699 22296 22612
subst 22542 22543 22210 22608 22613
spec 21149 1 21150
spec 14478 22530 22615
subst 22537 22539 22210 22614 22616
subst 22537 22210 22191 22226 22617
= 22184 478
= 22183 1
+ 22530 1
+ 22534 5
= 22622 1
+ 22529 13
+ 22533 8
+ 5 22599
= 22625 22626
* 17 4891
+ 22628 8
+ 22628 1
+ 5 22630
= 22629 22631
all 22632
spec 34 22529 2512
spec 22633 1 22634
spec 22627 5 22635
+ 22529 8
+ 22533 18
= 22638 22599
refl 22637
law 22640
subst 22639 8 13 20567 22641
+ 22534 1
+ 22533 25
= 22643 22644
+ 22628 5
+ 22646 1
= 22647 22629
all 22648
spec 23 22529 2512
spec 22649 5 22650
spec 22645 1 22651
subst 22623 22637 22624 22642 22652
subst 22623 22624 22531 22636 22653
= 22183 13
= 22182 1
* 5 22198
* 17 22201
= 22658 1
+ 5 22529
spec 19754 22529 19755
* 5 2699
+ 3772 22662
* 17 2537
+ 20390 22664
= 22665 1
+ 5 22662
+ 17 22664
= 22668 25
= 22664 1
* 64 17
spec 9323 17 9325
* 59 17
* 69 112
= 22674 3679
refl 22673
law 22676
subst 22675 59 64 9330 22677
= 1 22674
spec 84 17 14074
subst 22679 22673 22662 22680 22677
subst 22670 22673 22671 22678 22681
subst 22670 22671 22529 22672 22682
refl 22667
law 22684
subst 22669 22662 22529 22683 22685
+ 1 22664
= 22665 22687
refl 22663
law 22689
subst 22688 3772 5 20408 22690
subst 22666 22667 22660 22686 22691
spec 20415 2699 20416
subst 22659 22663 22660 22692 22693
subst 22659 22660 22530 22661 22694
= 22182 70
refl 626
law 22697
subst 22696 625 22198 22405 22698
subst 22656 22657 22530 22695 22699
refl 627
law 22701
subst 22655 626 22530 22700 22702
subst 22620 22621 22531 22654 22703
refl 628
law 22705
subst 22619 627 22531 22704 22706
subst 22528 22532 22191 22618 22707
refl 629
law 22709
subst 22527 628 22191 22708 22710
subst 22186 22509 22446 22526 22711
subst 22186 22446 22192 22508 22712
subst 22186 22192 631 22445 22713
gen 22714
gen 22715
gen 22716
mp 635 22180 22717
intro 22718
* 17137 5
* 17747 1
s 22721
= 22720 22722
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
= 58 234
imp 22730 89
all 22731
spec 18516 193 2512
spec 460 1 2512
mp 460 22733 22734
imp 853 186
imp 18379 22736
spec 21842 17 21843
spec 22737 112 22738
+ 193 5
= 22740 17
spec 644 5 2512
+ 6 17
= 22743 1
+ 51 13
+ 168 5
= 1 22746
= 22746 1
+ 7625 5
= 22749 1
+ 51 18
= 22751 456
refl 2757
law 22753
subst 22752 8 13 20567 22754
+ 7625 1
+ 51 25
= 22756 22757
spec 2759 5 2760
spec 22758 1 22759
subst 22750 2757 22745 22755 22760
= 22746 13
= 168 1
+ 5 51
spec 19754 51 19755
= 1 7630
= 7630 1
s 11414
= 7638 193
refl 22768
law 22770
subst 22769 11414 5 11636 22771
addS 5 0
law 22773
subst 22767 22768 6 22772 22774
refl 22764
law 22776
subst 22766 22764 6 22775 22777
subst 22763 22764 2675 22765 22778
refl 7
law 22780
subst 22762 6 2675 22779 22781
subst 22748 2756 22745 22761 22782
subst 22747 7 22745 22783 22781
+ 456 5
spec 2759 1 2760
spec 2758 5 22786
= 22743 42
= 6 1
spec 15 1 2512
spec 14 51 22790
= 1 22764
= 22764 1
+ 1 0
s 22794
= 22768 193
add0 1
law 22797
refl 22795
law 22799
subst 22796 22794 1 22798 22800
addS 1 0
law 22802
subst 22793 22795 193 22801 22803
refl 2867
law 22805
subst 22792 2867 193 22804 22806
subst 22789 2867 456 22791 22807
refl 22740
law 22809
subst 22788 193 456 22808 22810
subst 22744 22785 22745 22787 22811
subst 22744 22745 7 22784 22812
subst 22744 7 17 2512 22813
mp 22741 22742 22814
intro 22815
mp 646 22739 22816
mp 1770 22817 2512
mp 11212 22735 22818
* 18662 5
s 22103
= 22820 22821
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
* 17137 1
* 17136 17136
* 17136 22830
s 22831
= 22829 22832
imp 22833 89
all 22834
= 456 17136
imp 22836 89
all 22837
imp 22838 89
spec 570 603 2512
spec 11940 234 11941
mp 11930 22841 11943
mp 18563 22842 2512
mp 22839 22840 22843
* 296 298
s 22845
* 22846 5
s 22088
= 22847 22848
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
* 335 18661
* 4363 22856
+ 22857 5
* 18662 22858
= 22859 22821
imp 22860 89
all 22861
imp 22862 89
* 373 17136
* 2346 22864
+ 22865 1
spec 22853 22866 2512
* 17137 22866
* 17747 22865
s 22869
= 22868 22870
spec 22861 22865 2512
= 22859 1
* 17137 22865
+ 22874 22829
* 18662 22857
+ 22876 22820
= 22877 1
+ 22874 22832
* 18661 18661
* 18661 22880
s 22881
+ 22876 22882
= 22883 1
* 735 22865
s 22885
+ 22874 22886
* 17685 22857
s 22888
+ 22876 22889
= 22890 1
+ 17137 735
* 22892 22865
s 22893
+ 18662 17685
* 22895 22857
s 22896
* 1 22857
s 22898
= 22897 22899
= 1 17776
= 17776 1
+ 373 168
* 22903 375
s 22904
+ 335 373
* 22906 337
s 22907
= 22908 1
+ 17136 735
s 22910
= 1 22895
+ 18662 1
+ 18661 1
s 22914
= 22913 22915
spec 11 17136 2512
spec 22916 735 22917
refl 22892
law 22919
subst 22912 22892 22911 22918 22920
= 22908 193
* 22906 1
+ 789 527
= 22923 22924
+ 296 5
* 22926 1
+ 12070 59
= 22927 22928
all 22929
spec 80 373 2512
spec 22930 168 22931
spec 22925 375 22932
refl 22905
law 22934
subst 22922 22904 22910 22933 22935
subst 22909 22911 22892 22921 22936
s 7068
= 17776 22938
s 1455
= 1 22906
addS 373 17
law 22942
refl 22903
law 22944
subst 22941 22903 22940 22943 22945
= 296 193
+ 335 112
= 1 22948
refl 1455
law 22950
subst 22949 1455 127 2512 22951
refl 335
law 22953
subst 22947 127 1455 22952 22954
subst 20537 22940 22903 22946 22955
refl 17747
law 22957
subst 22939 335 22903 22956 22958
subst 22902 22905 22892 22937 22959
subst 22901 17747 22892 22960 22958
refl 22894
law 22962
subst 22900 22892 17747 22961 22963
+ 22874 22885
s 22965
+ 22876 22888
s 22967
= 22968 193
= 1 22896
* 22895 1
* 18662 1
* 17685 1
+ 22972 22973
= 22971 22974
+ 22846 5
* 22976 1
* 22846 1
+ 22978 59
= 22977 22979
all 22980
spec 80 17137 2512
spec 22981 735 22982
spec 22975 22865 22983
refl 22893
law 22985
subst 22970 22893 22965 22984 22986
refl 22966
law 22988
subst 22969 22965 22893 22987 22989
addS 22874 22885
law 22991
subst 22891 22966 22894 22990 22992
subst 22891 22894 22870 22964 22993
+ 22876 193
= 22883 22995
= 1 22888
= 22888 1
* 168 2346
* 375 22864
* 22999 23000
* 337 22856
* 1 23002
= 23003 22881
* 373 4363
= 1 23005
= 23005 1
* 373 273
* 335 16902
= 23009 789
refl 23008
law 23011
subst 23010 273 375 2512 23012
+ 22533 2537
+ 4542 23014
+ 5 23015
= 1 23009
= 23009 1
+ 5 4542
* 2851 23019
* 3768 20959
= 23021 1
+ 23019 23014
+ 20959 1
+ 17 4916
= 23024 23025
spec 2973 4542 2974
spec 23026 23014 23027
* 51 23019
* 112 23019
+ 23029 23030
* 51 20959
* 127 20959
+ 23032 23033
= 23034 1
+ 23019 23030
+ 20959 23033
= 23037 23024
= 23033 1
+ 2537 22533
+ 1 2586
= 2588 23041
spec 15 2537 2512
spec 23042 22533 23043
* 112 4542
+ 148 23045
* 127 4546
+ 146 23047
= 23048 1
+ 2537 23045
+ 2586 23047
= 23051 2588
= 23047 1
* 5 572
* 17 15123
= 23055 70
refl 23054
law 23057
subst 23056 572 4546 21296 23058
* 2537 17
* 2586 1
* 17 2606
= 23061 23062
spec 4628 112 4629
spec 23063 17 23064
* 148 17
* 146 112
= 23067 3679
refl 23066
law 23069
subst 23068 148 2537 2610 23070
= 1 23067
* 146 1
* 127 70
= 23073 23074
spec 13822 5 13823
spec 23075 17 23076
subst 23072 23066 23045 23077 23070
subst 23053 23066 23060 23071 23078
subst 23053 23060 23054 23065 23079
subst 23053 23054 22533 23059 23080
refl 23050
law 23082
subst 23052 23045 22533 23081 23083
+ 1 23047
= 23048 23085
refl 23046
law 23087
subst 23086 148 2537 2610 23088
subst 23049 23050 23040 23084 23089
* 127 25
+ 146 2606
= 23091 23092
spec 3867 5 3868
spec 23093 4542 23094
subst 23039 23046 23040 23090 23095
subst 23039 23040 23014 23044 23096
refl 23036
law 23098
subst 23038 23030 23014 23097 23099
+ 1 23033
= 23034 23101
= 23032 1
* 51 4542
+ 238 23104
+ 2563 21670
= 23106 1
+ 5 23104
+ 17 21670
= 23109 25
spec 56 4542 2512
refl 23108
law 23112
subst 23110 23104 4542 23111 23113
+ 1 21670
= 23106 23115
refl 23105
law 23117
subst 23116 238 5 2667 23118
subst 23107 23108 23019 23114 23119
spec 3031 4542 3032
subst 23103 23105 23019 23120 23121
refl 23031
law 23123
subst 23102 23029 23019 23122 23124
subst 23035 23036 23023 23100 23125
spec 3900 23019 3901
subst 23022 23031 23023 23126 23127
subst 23022 23023 23016 23028 23128
* 2851 273
* 3768 16902
= 23131 3898
= 16902 1
* 7625 5
* 2851 17
= 23135 1
+ 238 69
+ 2563 572
= 23138 1
+ 5 69
+ 17 572
= 23141 25
refl 23140
law 23143
subst 23142 69 4542 4759 23144
= 23138 22558
refl 23137
law 23147
subst 23146 238 5 2667 23148
subst 23139 23140 23019 23145 23149
= 21754 21757
spec 2679 17 2680
spec 23151 5 23152
subst 23136 23137 23019 23150 23153
= 16902 2699
refl 273
law 23156
subst 23155 168 7625 7651 23157
subst 23133 23134 23019 23154 23158
refl 23130
law 23160
subst 23132 273 23019 23159 23161
* 1 16902
= 23009 23163
subst 23164 373 2851 3807 23012
subst 23018 23130 23020 23162 23165
subst 23018 23020 23016 23129 23166
subst 23017 23008 23016 23167 23012
+ 5 2537
* 7625 23169
+ 17 2586
* 2851 23171
= 23172 1
+ 4542 22533
+ 23169 23174
+ 4546 22628
+ 23171 23176
= 23177 1
+ 2537 23174
+ 5 23179
+ 2586 23176
+ 17 23181
= 23182 25
= 23181 1
+ 4542 23040
+ 2586 22628
+ 4546 23186
= 23187 4916
refl 23185
law 23189
subst 23188 23040 23014 23044 23190
+ 2586 4916
+ 4546 2588
= 23192 23193
spec 2940 4542 2941
spec 23194 22533 23195
subst 23184 23185 23015 23191 23196
refl 23180
law 23198
subst 23183 23179 23015 23197 23199
+ 23171 1
= 23201 2933
spec 2973 2537 2974
spec 23202 23174 23203
subst 23178 23180 23016 23200 23204
* 51 23169
* 17 23169
+ 23206 23207
* 51 23171
* 112 23171
+ 23209 23210
= 23211 1
+ 23169 23207
+ 23171 23210
= 23214 23201
= 23210 1
+ 69 22664
* 112 2586
+ 572 23218
= 23219 1
+ 4542 22664
+ 4546 23218
= 23222 4916
= 23218 1
* 4542 112
spec 4881 112 4882
* 572 127
= 23227 2607
refl 22674
law 23229
subst 23228 69 4542 4759 23230
= 1 23227
spec 4933 112 4934
subst 23232 22674 22664 23233 23230
subst 23224 22674 23225 23231 23234
subst 23224 23225 22533 23226 23235
refl 23221
law 23237
subst 23223 22664 22533 23236 23238
+ 1 23218
= 23219 23240
refl 23217
law 23242
subst 23241 69 4542 4759 23243
subst 23220 23221 23174 23239 23244
* 112 25
+ 572 478
= 23246 23247
spec 21149 5 21150
spec 23248 2537 23249
subst 23216 23217 23174 23245 23250
refl 23213
law 23252
subst 23215 23207 23174 23251 23253
+ 1 23210
= 23211 23255
= 23209 1
+ 238 2996
+ 2563 2998
= 23259 1
+ 5 2996
+ 17 2998
= 23262 25
refl 23261
law 23264
subst 23263 2996 2537 3004 23265
= 23259 3008
refl 23258
law 23268
subst 23267 238 5 2667 23269
subst 23260 23261 23169 23266 23270
spec 3031 2537 3032
subst 23257 23258 23169 23271 23272
refl 23208
law 23274
subst 23256 23206 23169 23273 23275
subst 23212 23213 23175 23254 23276
spec 23151 23169 23152
subst 23173 23208 23175 23277 23278
subst 23173 23175 23016 23205 23279
* 7625 2346
* 2851 4363
= 23282 21754
= 4363 1
* 2851 5
* 3768 17
= 23286 1
+ 238 148
+ 2563 146
= 23289 1
+ 5 148
+ 17 146
= 23292 25
refl 23291
law 23294
subst 23293 148 2537 2610 23295
= 23289 2614
refl 23288
law 23298
subst 23297 238 5 2667 23299
subst 23290 23291 23169 23296 23300
spec 3900 5 3901
subst 23287 23288 23169 23301 23302
= 4363 2699
refl 2346
law 23305
subst 23304 373 2851 3807 23306
subst 23284 23285 23169 23303 23307
refl 23281
law 23309
subst 23283 2346 23169 23308 23310
* 1 4363
= 23005 23312
refl 22999
law 23314
subst 23313 168 7625 7651 23315
subst 23007 23281 23170 23311 23316
subst 23007 23170 23016 23280 23317
subst 23007 23016 23008 23168 23318
subst 23007 23008 17136 23013 23319
subst 23006 22999 17136 23320 23315
* 18661 1
= 23322 22881
= 1 23002
= 23002 1
* 375 373
* 23326 17136
* 337 335
* 23328 18661
* 1 18661
= 23329 23330
spec 7216 373 7217
refl 23327
law 23333
subst 23331 23326 17136 23332 23334
= 1 23329
* 23328 1
* 337 789
= 23337 23338
spec 7229 373 7230
spec 23339 17136 23340
subst 23336 23327 23000 23341 23334
subst 23325 23327 22830 23335 23342
refl 23000
law 23344
subst 23324 23000 22830 23343 23345
refl 22831
law 23347
subst 23323 22830 23000 23346 23348
subst 23004 17136 22999 23321 23349
* 4363 1
* 17685 23351
* 23005 4746
= 23352 23353
* 17731 59
* 786 4662
= 23355 23356
all 23357
* 12721 59
* 1376 70
= 23359 23360
all 23361
all 23362
spec 578 168 2512
spec 23363 375 23364
spec 23358 2346 23365
spec 23354 22864 23366
subst 22998 23001 22831 23350 23367
refl 22885
law 23369
subst 22997 22885 22831 23368 23370
refl 22879
law 23372
subst 22996 22831 22885 23371 23373
subst 22884 22887 22870 22994 23374
+ 22876 1
= 22877 23376
refl 22875
law 23378
subst 23377 22829 22832 2512 23379
subst 22878 22879 22870 23375 23380
+ 22857 1
* 18662 23382
+ 22876 22972
= 23383 23384
* 22846 8
+ 22847 22978
= 23386 23387
all 23388
spec 74 17137 2512
spec 23389 22865 23390
spec 23385 1 23391
subst 22873 22875 22870 23381 23392
mp 22871 22872 23393
intro 23394
mp 22863 22867 23395
intro 23396
mp 22855 2512 23397
intro 23398
gen 23399
mp 22835 22844 23400
intro 23401
dne 23402
mp 22828 2512 23403
intro 23404
gen 23405
mp 22732 22819 23406
intro 23407
dne 23408
mp 22729 2512 23409
intro 23410
gen 23411
mp 601 2512 23412
intro 23413
dne 23414
intro 23415
intro 23416
intro 23417
intro 23418
gen 23419
gen 23420
gen 23421
gen 23422
mp 624 22719 23423
intro 23424
* 15123 69
= 23426 1
* 112 83
* 112 69
* 127 23429
= 23430 1
* 112 9322
* 146 148
= 1 23433
spec 23075 70 23076
refl 574
law 23436
subst 23434 574 23432 23435 23437
= 23430 2606
= 23429 1
* 17 148
= 1 23441
= 23441 1
= 23441 70
refl 9322
law 23445
subst 23444 70 2699 22296 23446
subst 23443 22662 22529 22683 23447
subst 23442 9322 22529 23448 23446
* 17 64
= 23045 1
* 1 69
= 23054 59
refl 23452
law 23454
subst 23453 69 4542 4759 23455
* 2699 5
spec 22290 5 22291
* 70 5
= 23066 2699
refl 23459
law 23461
subst 23460 70 2699 22296 23462
= 1 23066
spec 4627 5 22301
subst 23464 23459 23450 23465 23462
subst 23451 23459 23457 23463 23466
subst 23451 23457 23452 23458 23467
subst 23451 23452 22529 23456 23468
= 23429 478
refl 83
law 23471
subst 23470 59 64 9330 23472
subst 23440 23450 22529 23469 23473
subst 23440 22529 9322 23449 23474
refl 23428
law 23476
subst 23439 83 9322 23475 23477
subst 23431 23432 574 23438 23478
spec 21602 59 21603
subst 23427 23428 574 23479 23480
gen 23481
gen 23482
gen 23483
gen 23484
mp 579 23425 23485
intro 23486
spec 561 1 2512
mp 469 23488 2512
* 17 22187
s 23490
= 1403 23491
imp 23492 89
all 23493
imp 23494 89
s 59
* 6 23496
= 23497 565
spec 23493 23496 2512
s 64
* 193 23500
* 1 1
* 1 23502
s 23503
= 23501 23504
subst 7423 5 193 2512 7515
* 6 5
s 23507
* 17373 23508
= 23509 1
+ 23502 23503
+ 23502 23511
+ 23502 23512
+ 1 23513
+ 1 23514
+ 1 23515
+ 51 23516
+ 51 23517
* 193 193
* 193 23519
s 23520
* 6 6
* 6 23522
s 23523
= 1 23524
= 23524 1
+ 23517 51
+ 563 564
+ 563 23528
+ 563 23529
+ 5 23530
+ 5 23531
+ 5 23532
+ 51 23533
+ 23534 51
= 23535 1
+ 23516 51
+ 51 23537
+ 23533 51
+ 51 23539
= 23540 456
= 23539 1
+ 51 23515
+ 1 23543
spec 21716 23515 21718
+ 23515 51
+ 1 23546
+ 23532 51
+ 5 23548
= 23549 8
= 23548 1
+ 51 23514
+ 1 23552
spec 21716 23514 21718
+ 23514 51
+ 1 23555
+ 23531 51
+ 5 23557
= 23558 8
= 23557 1
+ 51 23513
+ 1 23561
spec 21716 23513 21718
+ 23513 51
+ 1 23564
+ 23530 51
+ 5 23566
= 23567 8
= 23566 1
+ 51 23512
+ 23502 23570
+ 563 456
+ 563 1
+ 51 23573
= 23572 23574
+ 22187 8
+ 22187 1
+ 5 23577
= 23576 23578
all 23579
spec 34 23502 2512
spec 23580 51 23581
spec 23575 23512 23582
+ 23512 51
+ 23502 23584
+ 23529 51
+ 563 23586
= 23587 23573
= 23586 1
+ 51 23511
+ 23502 23590
spec 23575 23511 23582
+ 23511 51
+ 23502 23593
+ 23528 51
+ 563 23595
= 23596 23573
= 23595 1
+ 51 23503
+ 23502 23599
spec 23575 23503 23582
+ 23503 51
+ 23502 23602
+ 564 51
+ 563 23604
= 23605 23573
+ 564 1
+ 1 564
= 23607 23608
spec 15 23503 2512
spec 23609 51 23610
refl 23603
law 23612
subst 23606 23602 23599 23611 23613
+ 23528 1
+ 563 23607
= 23615 23616
+ 22187 5
+ 23618 1
= 23619 23576
all 23620
spec 23 23502 2512
spec 23621 23503 23622
spec 23617 51 23623
subst 23598 23603 23600 23614 23624
subst 23598 23600 23590 23601 23625
refl 23594
law 23627
subst 23597 23593 23590 23626 23628
+ 23529 1
+ 563 23615
= 23630 23631
spec 23621 23511 23622
spec 23632 51 23633
subst 23589 23594 23591 23629 23634
subst 23589 23591 23570 23592 23635
refl 23585
law 23637
subst 23588 23584 23570 23636 23638
+ 23530 1
+ 563 23630
= 23640 23641
spec 23621 23512 23622
spec 23642 51 23643
subst 23569 23585 23571 23639 23644
subst 23569 23571 23561 23583 23645
refl 23565
law 23647
subst 23568 23564 23561 23646 23648
+ 23531 1
+ 5 23640
= 23650 23651
spec 22 23513 3716
spec 23652 51 23653
subst 23560 23565 23562 23649 23654
subst 23560 23562 23552 23563 23655
refl 23556
law 23657
subst 23559 23555 23552 23656 23658
+ 23532 1
+ 5 23650
= 23660 23661
spec 22 23514 3716
spec 23662 51 23663
subst 23551 23556 23553 23659 23664
subst 23551 23553 23543 23554 23665
refl 23547
law 23667
subst 23550 23546 23543 23666 23668
+ 23533 1
+ 5 23660
= 23670 23671
spec 22 23515 3716
spec 23672 51 23673
subst 23542 23547 23544 23669 23674
subst 23542 23544 23517 23545 23675
refl 23538
law 23677
subst 23541 23537 23517 23676 23678
+ 23534 1
+ 51 23670
= 23680 23681
spec 2759 23516 2760
spec 23682 51 23683
subst 23536 23538 23518 23679 23684
s 23517
= 1 23535
+ 23517 0
s 23688
+ 23534 0
s 23690
= 23691 193
add0 23517
law 23693
refl 23689
law 23695
subst 23692 23688 23517 23694 23696
addS 23517 0
law 23698
subst 23536 23689 23686 23697 23699
refl 23527
law 23701
subst 23687 23527 23686 23700 23702
= 23524 193
= 23523 1
+ 1 23502
+ 1 23706
+ 51 23707
* 456 23708
+ 5 563
+ 5 23710
+ 51 23711
* 2675 23712
= 23713 1
+ 1 23512
+ 23708 23715
+ 5 23529
+ 23712 23717
= 23718 1
+ 23707 23715
+ 51 23720
+ 23711 23717
+ 51 23722
= 23723 456
= 23722 1
+ 23706 23715
+ 1 23726
+ 23710 23717
+ 5 23728
= 23729 8
= 23728 1
+ 23502 23715
+ 1 23732
+ 563 23717
+ 5 23734
= 23735 8
+ 563 8
+ 5 23573
= 23737 23738
spec 23580 1 23581
spec 23739 23512 23740
refl 23733
law 23742
subst 23736 23732 23514 23741 23743
+ 23710 1
= 23745 23738
spec 22 23502 3716
spec 23746 23715 23747
subst 23731 23733 23515 23744 23748
refl 23727
law 23750
subst 23730 23726 23515 23749 23751
+ 23711 1
+ 5 23745
= 23753 23754
spec 22 23706 3716
spec 23755 23715 23756
subst 23725 23727 23516 23752 23757
refl 23721
law 23759
subst 23724 23720 23516 23758 23760
+ 23712 1
+ 51 23753
= 23762 23763
spec 2759 23707 2760
spec 23764 23715 23765
subst 23719 23721 23517 23761 23766
* 51 23708
* 1 23708
+ 23768 23769
* 51 23712
* 5 23712
+ 23771 23772
= 23773 1
+ 23708 23769
+ 23712 23772
= 23776 23762
= 23772 1
* 1 23707
+ 52 23779
* 5 23711
+ 3772 23781
= 23782 1
+ 1 23779
+ 5 23781
= 23785 8
= 23781 1
* 1 23706
+ 23502 23788
* 5 23710
+ 563 23790
= 23791 23573
* 5 8
+ 563 59
= 23793 23794
spec 73 1 3783
spec 23795 23502 23796
refl 23789
law 23798
subst 23792 23788 23511 23797 23799
spec 23795 23706 23796
subst 23787 23789 23512 23800 23801
refl 23784
law 23803
subst 23786 23779 23512 23802 23804
+ 1 23781
= 23782 23806
refl 23780
law 23808
subst 23807 52 1 3776 23809
subst 23783 23784 23715 23805 23810
spec 3782 23707 3784
subst 23778 23780 23715 23811 23812
refl 23775
law 23814
subst 23777 23769 23715 23813 23815
+ 1 23772
= 23773 23817
= 23771 1
* 51 23707
+ 2773 23820
* 51 23711
+ 2773 23822
= 23823 1
+ 51 23820
+ 51 23822
= 23826 456
= 23822 1
* 51 23706
+ 55 23829
* 51 23710
+ 238 23831
= 23832 1
+ 1 23829
+ 5 23831
= 23835 8
= 23831 1
* 51 23502
+ 55 23838
* 51 563
+ 238 23840
= 23841 1
+ 1 23838
+ 5 23840
= 23844 8
spec 56 23502 2512
refl 23843
law 23847
subst 23845 23838 23502 23846 23848
+ 1 23840
= 23841 23850
refl 23839
law 23852
subst 23851 55 1 3743 23853
subst 23842 23843 23706 23849 23854
spec 2806 23502 3748
subst 23837 23839 23706 23855 23856
refl 23834
law 23858
subst 23836 23829 23706 23857 23859
+ 1 23831
= 23832 23861
refl 23830
law 23863
subst 23862 55 1 3743 23864
subst 23833 23834 23707 23860 23865
spec 2806 23706 3748
subst 23828 23830 23707 23866 23867
refl 23825
law 23869
subst 23827 23820 23707 23868 23870
+ 1 23822
= 23823 23872
refl 23821
law 23874
subst 23873 2773 51 2817 23875
subst 23824 23825 23708 23871 23876
spec 2824 23707 2825
subst 23819 23821 23708 23877 23878
refl 23770
law 23880
subst 23818 23768 23708 23879 23881
subst 23774 23775 23716 23816 23882
spec 2679 1 2680
spec 2678 23708 23884
subst 23714 23770 23716 23883 23885
subst 23714 23716 23517 23767 23886
* 456 23519
* 2675 23522
= 23889 2676
= 23522 1
* 456 456
* 2675 2675
= 23893 1
+ 456 23706
spec 2758 23706 22786
* 1 456
+ 2822 23897
* 51 2675
* 5 2675
+ 23899 23900
= 23901 1
+ 456 23897
+ 2675 23900
= 23904 2756
= 23900 1
+ 52 23502
+ 3772 563
+ 1 563
= 23908 23909
refl 23907
law 23911
subst 23910 52 1 3776 23912
spec 3782 1 3784
subst 23906 23907 23706 23913 23914
refl 23903
law 23916
subst 23905 23897 23706 23915 23917
+ 1 23900
= 23901 23919
= 23899 1
+ 2773 238
= 23922 1
+ 51 55
+ 51 238
= 23925 456
refl 23924
law 23927
subst 23926 55 1 3743 23928
= 23922 3886
refl 2823
law 23931
subst 23930 2773 51 2817 23932
subst 23923 23924 456 23929 23933
spec 2824 1 2825
subst 23921 2823 456 23934 23935
refl 23898
law 23937
subst 23920 2822 456 23936 23938
subst 23902 23903 23895 23918 23939
spec 2678 456 23884
subst 23894 23898 23895 23940 23941
subst 23894 23895 23708 23896 23942
* 456 193
* 2675 6
= 23945 2676
refl 23944
law 23947
subst 23946 193 456 22808 23948
* 1 6
= 23522 23950
refl 23519
law 23952
subst 23951 193 456 22808 23953
subst 23891 23944 23892 23949 23954
subst 23891 23892 23708 23943 23955
refl 23888
law 23957
subst 23890 23519 23708 23956 23958
* 1 23522
= 23523 23960
refl 23520
law 23962
subst 23961 193 456 22808 23963
subst 23705 23888 23709 23959 23964
subst 23705 23709 23517 23887 23965
refl 23521
law 23967
subst 23704 23520 23517 23966 23968
subst 23526 23686 23527 23703 23969
subst 23526 23527 23518 23685 23970
subst 23525 23521 23518 23971 23968
+ 51 456
+ 51 23706
* 23973 23974
+ 51 2675
+ 51 23710
* 23976 23977
= 23978 1
+ 1 23715
+ 51 23980
+ 23974 23981
+ 5 23717
+ 51 23983
+ 23977 23984
= 23985 1
+ 23706 23981
+ 51 23987
+ 23710 23984
+ 51 23989
= 23990 456
= 23989 1
+ 23502 23981
+ 1 23993
+ 563 23984
+ 5 23995
= 23996 8
= 23995 1
+ 23502 23980
+ 51 23999
+ 563 23983
+ 51 24001
= 24002 456
= 24001 1
spec 23739 23715 23740
subst 24004 23733 23515 23744 24005
refl 24000
law 24007
subst 24003 23999 23515 24006 24008
spec 23575 23980 23582
subst 23998 24000 23543 24009 24010
refl 23994
law 24012
subst 23997 23993 23543 24011 24013
spec 23746 23981 23747
subst 23992 23994 23544 24014 24015
subst 23992 23544 23517 23545 24016
refl 23988
law 24018
subst 23991 23987 23517 24017 24019
+ 23977 1
+ 51 23745
= 24021 24022
spec 2759 23706 2760
spec 24023 23981 24024
subst 23986 23988 23518 24020 24025
* 51 23974
* 456 23974
+ 24027 24028
* 51 23977
* 2675 23977
+ 24030 24031
= 24032 1
+ 23974 24028
+ 23977 24031
= 24035 24021
= 24031 1
+ 1 23511
+ 23974 24038
+ 5 23528
+ 23977 24040
= 24041 1
+ 23706 24038
+ 51 24043
+ 23710 24040
+ 51 24045
= 24046 456
= 24045 1
+ 23502 24038
+ 1 24049
+ 563 24040
+ 5 24051
= 24052 8
spec 23739 23511 23740
refl 24050
law 24055
subst 24053 24049 23715 24054 24056
spec 23746 24038 23747
subst 24048 24050 23980 24057 24058
refl 24044
law 24060
subst 24047 24043 23980 24059 24061
spec 24023 24038 24024
subst 24042 24044 23981 24062 24063
* 1 23974
+ 24027 24065
* 5 23977
+ 24030 24067
= 24068 1
+ 23974 24065
+ 23977 24067
= 24071 24021
= 24067 1
+ 52 23788
+ 3772 23790
= 24075 1
+ 1 23788
+ 5 23790
= 24078 8
refl 24077
law 24080
subst 24079 23788 23511 23797 24081
+ 1 23790
= 24075 24083
refl 24074
law 24085
subst 24084 52 1 3776 24086
subst 24076 24077 24038 24082 24087
spec 3782 23706 3784
subst 24073 24074 24038 24088 24089
refl 24070
law 24091
subst 24072 24065 24038 24090 24092
+ 1 24067
= 24068 24094
= 24030 1
+ 2773 23829
+ 2773 23831
= 24098 1
+ 51 23829
+ 51 23831
= 24101 456
refl 24100
law 24103
subst 24102 23829 23706 23857 24104
= 24098 23861
refl 24097
law 24107
subst 24106 2773 51 2817 24108
subst 24099 24100 23974 24105 24109
spec 2824 23706 2825
subst 24096 24097 23974 24110 24111
refl 24066
law 24113
subst 24095 24027 23974 24112 24114
subst 24069 24070 24039 24093 24115
spec 2678 23974 23884
subst 24037 24066 24039 24116 24117
subst 24037 24039 23981 24064 24118
refl 24034
law 24120
subst 24036 24028 23981 24119 24121
+ 1 24031
= 24032 24123
refl 24029
law 24125
subst 24124 24027 23974 24112 24126
subst 24033 24034 23982 24122 24127
* 23976 1
+ 55 2676
= 24129 24130
spec 2679 456 2680
spec 24131 23974 24132
subst 23979 24029 23982 24128 24133
subst 23979 23982 23518 24026 24134
* 193 1
s 24136
* 23973 24137
* 23976 23508
= 24139 24129
= 23508 1
+ 23706 51
+ 23710 51
= 24143 1
+ 51 23502
+ 1 24145
spec 21716 23502 21718
+ 23502 51
+ 1 24148
+ 563 51
+ 5 24150
= 24151 8
= 23573 23909
spec 15 23502 2512
spec 24153 51 24154
refl 24149
law 24156
subst 24152 24148 24145 24155 24157
spec 23746 51 23747
subst 24144 24149 24146 24158 24159
subst 24144 24146 23974 24147 24160
s 23706
= 1 24143
+ 23706 0
s 24164
+ 23710 0
s 24166
= 24167 193
add0 23706
law 24169
refl 24165
law 24171
subst 24168 24164 23706 24170 24172
addS 23706 0
law 24174
subst 24144 24165 24162 24173 24175
refl 24142
law 24177
subst 24163 24142 24162 24176 24178
= 23508 193
= 23507 1
* 456 1
* 2675 5
= 24183 1
+ 55 23502
+ 238 563
= 24186 23909
refl 24185
law 24188
subst 24187 55 1 3743 24189
spec 2678 1 23884
subst 24184 24185 23706 24190 24191
= 23507 64
refl 24136
law 24194
subst 24193 193 456 22808 24195
subst 24181 24182 23706 24192 24196
refl 24137
law 24198
subst 24180 24136 23706 24197 24199
subst 24141 24162 24142 24179 24200
subst 24141 24142 23974 24161 24201
refl 24138
law 24203
subst 24140 24137 23974 24202 24204
* 1 23508
= 23509 24206
s 193
= 17373 1
+ 456 51
+ 2675 51
= 24211 1
+ 51 2867
+ 51 22764
= 24214 456
refl 24213
law 24216
subst 24215 2867 456 22791 24217
spec 2758 51 22786
subst 24212 24213 23973 24218 24219
s 456
= 1 24211
+ 456 0
s 24223
+ 2675 0
s 24225
= 24226 193
add0 456
law 24228
refl 24224
law 24230
subst 24227 24223 456 24229 24231
addS 456 0
law 24233
subst 24212 24224 24221 24232 24234
refl 24210
law 24236
subst 24222 24210 24221 24235 24237
= 17373 193
refl 24208
law 24240
subst 24239 193 456 22808 24241
subst 24209 24221 24210 24238 24242
subst 24209 24210 23973 24220 24243
* 24208 24137
refl 24245
law 24246
subst 24207 24208 23973 24244 24247
subst 23510 24138 23975 24205 24248
subst 23510 23975 23518 24135 24249
subst 23510 23518 23521 23972 24250
subst 23505 193 5 23506 24251
mp 23498 23499 24252
intro 24253
mp 23495 2512 24254
intro 24255
gen 24256
mp 196 23489 24257
intro 24258
dne 24259
intro 24260
gen 24261
mp 571 23487 24262
intro 24263
spec 4414 1 4415
mp 469 24265 2512
mp 4412 24266 10050
intro 24267
mp 192 10062 24268
intro 24269
gen 24270
mp 562 24264 24271
intro 24272
imp 549 89
all 24274
= 19048 17
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
imp 834 24280
imp 24281 89
imp 24282 89
all 24283
imp 24284 89
* 193 5
spec 539 24286 2512
spec 24285 17 24287
imp 842 89
all 24289
imp 24290 89
spec 24289 1 2512
imp 19055 842
* 604 1
+ 24294 5
= 24295 375
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 16867 24300
imp 24301 89
imp 24302 16876
all 24303
= 542 337
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 263 24309
imp 24310 89
= 337 265
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
imp 263 24316
imp 24317 89
imp 24311 24318
all 24319
all 24320
spec 553 112 2512
spec 24321 17 24322
spec 24304 5 24323
spec 24293 1 24324
mp 549 24325 2512
mp 272 24292 24326
intro 24327
mp 24291 2512 24328
intro 24329
gen 24330
mp 24275 24288 24331
intro 24332
dne 24333
gen 24334
gen 24335
gen 24336
mp 560 24273 24337
intro 24338
mp 548 2512 19194
intro 24340
dne 24341
mp 263 2512 24342
mp 546 2512 2512
intro 24344
intro 24345
mp 548 2512 24346
intro 24347
dne 24348
spec 687 1 2512
= 1 19207
subst 24351 542 127 2512 19215
subst 15357 542 265 19216 24352
mp 266 24350 24353
intro 24354
mp 689 2512 24355
intro 24356
gen 24357
mp 545 24349 24358
intro 24359
dne 24360
mp 269 24343 24361
intro 24362
intro 24363
gen 24364
gen 24365
gen 24366
gen 24367
mp 554 24339 24368
intro 24369
= 528 168
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
imp 526 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
imp 538 24380
all 24381
= 7 168
imp 24383 89
all 24384
imp 24385 89
+ 1403 5
= 24387 0
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
imp 24386 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
ind 538
+ 58 0
= 24399 0
imp 24400 89
all 24401
imp 24402 89
imp 24403 89
imp 460 24404
imp 24405 89
spec 24395 0 2512
mp 460 2512 22734
* 193 0
+ 24409 0
= 24410 0
spec 24401 0 2512
* 6 0
+ 24413 0
= 24414 1
mul0 193
law 24416
add0 24409
law 24418
subst 24415 24409 0 24417 24419
mp 24411 24412 24420
intro 24421
mp 24403 24408 24422
intro 24423
mp 24406 24407 24424
intro 24425
mp 24397 24398 24426
+ 789 5
= 24428 373
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
imp 11249 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
mp 532 2512 2512
intro 24439
intro 24440
mp 534 2512 24441
intro 24442
dne 24443
+ 12070 5
= 24445 335
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
imp 21947 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
= 6 373
imp 24456 89
= 10499 335
imp 24458 89
all 24459
imp 24460 89
+ 789 168
= 24462 373
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
imp 24461 24467
imp 24468 89
spec 24453 6 2512
imp 22763 89
imp 24471 10569
imp 15958 24472
spec 210 6 2512
spec 24473 373 24474
mp 18396 24475 2512
mp 24457 24476 2512
mp 24461 2512 24477
+ 527 6
= 24479 168
spec 24464 1 2512
+ 786 168
= 24482 1
s 528
s 19237
= 24485 193
refl 24484
law 24487
subst 24486 528 17 2512 24488
addS 527 5
law 24490
subst 24483 24484 168 24489 24491
mp 24480 24481 24492
intro 24493
mp 24466 24478 24494
intro 24495
mp 24469 24470 24496
intro 24497
mp 24455 2512 24498
intro 24499
+ 789 0
= 24501 373
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
imp 11934 24506
imp 24507 89
spec 24453 0 2512
spec 460 112 2512
mp 11934 2512 24510
* 373 193
+ 24512 0
= 24513 168
spec 24503 193 2512
+ 19640 0
= 24516 1
+ 527 373
= 19485 1
+ 64 1
+ 64 168
= 24520 24521
= 1 335
= 1 168
refl 6
law 24525
subst 24524 6 373 2512 24526
refl 373
law 24528
subst 24523 373 6 24527 24529
+ 58 6
refl 24531
law 24532
subst 24522 6 373 24530 24533
subst 24519 24479 168 24492 24534
mulS 373 1
law 24536
add0 24512
law 24538
subst 24517 24512 24518 24537 24539
subst 24517 24518 168 24535 24540
mp 24514 24515 24541
intro 24542
mp 24505 24511 24543
intro 24544
mp 24508 24509 24545
intro 24546
mp 24455 2512 24547
intro 24548
mp 24457 24500 24549
intro 24550
dne 24551
mp 24455 2512 24552
intro 24553
gen 24554
mp 531 24444 24555
intro 24556
dne 24557
intro 24558
mp 534 2512 19376
intro 24560
dne 24561
mp 526 24559 24562
mp 24438 2512 24563
intro 24564
gen 24565
mp 537 2512 24566
intro 24567
dne 24568
intro 24569
gen 24570
mp 24382 24427 24571
gen 24572
mp 540 24370 24573
intro 24574
imp 10574 508
imp 469 24576
all 24577
imp 24578 512
imp 24579 89
imp 24580 89
imp 469 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
imp 520 24586
all 24587
imp 9983 508
imp 469 24589
all 24590
imp 24591 200
imp 24592 89
imp 24593 89
imp 469 24594
imp 24595 89
imp 24596 89
all 24597
imp 24598 89
ind 520
= 59 168
imp 24601 89
all 24602
imp 24603 89
imp 9983 24604
imp 469 24605
all 24606
imp 102 89
imp 24607 24608
imp 24609 89
imp 24610 89
imp 460 24611
imp 24612 89
spec 24597 193 2512
= 456 0
imp 24615 89
all 24616
imp 24617 89
spec 181 0 2512
imp 108 469
imp 465 24620
all 24621
spec 125 51 2512
spec 24622 1 24623
spec 24621 0 24624
mp 469 24625 2512
mp 9983 24626 2512
mp 24618 24619 24627
intro 24628
dne 24629
intro 24630
intro 24631
gen 24632
mp 24607 2512 24633
mp 102 24634 19030
intro 24635
mp 24610 24408 24636
intro 24637
mp 24613 24614 24638
intro 24639
mp 24599 24600 24640
= 8 335
imp 24642 89
all 24643
imp 24644 89
imp 24645 508
imp 469 24646
all 24647
imp 853 89
imp 24648 24649
imp 24650 89
imp 24651 89
imp 469 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
* 5 168
= 456 24658
imp 24659 89
all 24660
imp 24661 89
* 17 373
= 59 24663
imp 24664 89
all 24665
imp 24666 89
imp 10574 24667
imp 469 24668
all 24669
= 113 24658
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
imp 24670 24675
imp 24676 89
imp 24677 89
imp 24662 24678
imp 24679 89
spec 24655 23950 2512
= 456 168
imp 24682 89
all 24683
imp 24684 89
spec 476 1 2512
spec 475 6 24686
mp 469 24687 2512
spec 460 5 2512
mp 24685 24688 24689
mp 24662 2512 24690
imp 24524 89
= 70 112
imp 24693 89
all 24694
imp 24695 89
= 70 148
imp 24697 89
all 24698
imp 24699 89
imp 24696 24700
spec 489 1 2512
spec 488 5 24702
spec 24701 168 24703
imp 587 639
imp 469 24705
spec 24706 1 2512
mp 469 24707 2512
spec 491 17 22069
spec 209 168 19728
mp 10574 24710 2512
mp 24692 24711 2512
mp 526 24709 24712
mp 504 24708 24713
mp 508 24704 24714
mp 24667 2512 24715
intro 24716
= 64 24658
spec 24665 5 2512
= 2699 24663
subst 7519 1 168 2512 7618
= 527 2527
spec 66 168 2512
spec 24722 5 24723
subst 24720 168 1 24721 24724
mp 24718 24719 24725
intro 24726
mp 24667 2512 24727
intro 24728
mp 24692 24717 24729
intro 24730
dne 24731
intro 24732
intro 24733
gen 24734
mp 24670 2512 24735
= 8 24658
imp 24737 89
all 24738
imp 24739 89
spec 18189 1 18190
spec 19883 23950 24741
mp 121 24742 2512
spec 499 1 2512
spec 498 6 24744
mp 24685 24745 24689
mp 24740 24743 24746
mp 24674 24736 24747
intro 24748
mp 24677 24691 24749
intro 24750
mp 24680 24681 24751
intro 24752
intro 24753
mp 121 2512 2512
intro 24755
intro 24756
mp 513 2512 24757
intro 24758
dne 24759
mp 121 24754 24760
intro 24761
mp 511 2512 2512
intro 24763
intro 24764
mp 513 2512 24765
intro 24766
dne 24767
mp 511 24762 24768
intro 24769
mp 514 2512 2512
intro 24771
intro 24772
mp 516 2512 24773
intro 24774
dne 24775
mp 514 24770 24776
intro 24777
mp 516 2512 18357
intro 24779
dne 24780
mp 469 24778 24781
intro 24782
mp 517 24783 2512
mp 24657 2512 24784
intro 24785
gen 24786
mp 519 2512 24787
intro 24788
dne 24789
intro 24790
gen 24791
mp 24588 24641 24792
gen 24793
mp 522 24575 24794
intro 24795
+ 20390 1
= 24797 69
imp 24798 89
all 24799
imp 24800 89
= 25 20390
imp 24802 89
all 24803
imp 24804 89
= 113 21139
imp 24806 89
all 24807
imp 24808 89
+ 21139 1
= 24810 5
imp 24811 89
all 24812
imp 24813 89
imp 24814 121
imp 24809 24815
spec 19884 3772 19885
spec 24816 59 24817
= 5 3772
spec 19735 3772 19736
= 1 20390
refl 3772
law 24822
subst 24821 3772 5 20408 24823
mp 24819 24820 24824
mp 24805 24818 24825
= 24810 148
imp 24827 89
all 24828
imp 24829 89
imp 469 24830
imp 10988 24831
= 147 3844
imp 24833 89
all 24834
imp 24835 89
imp 108 24836
imp 11044 24837
all 24838
= 2723 112
imp 24840 89
all 24841
imp 24842 89
+ 4588 1
= 24844 148
imp 24845 89
all 24846
imp 24847 89
imp 108 24848
imp 24843 24849
all 24850
all 24851
spec 157 5 2512
spec 24852 5 24853
spec 24839 51 24854
spec 24832 1 24855
mp 11386 24856 18390
mp 469 24857 2512
mp 24801 24826 24858
intro 24859
gen 24860
gen 24861
mp 500 24796 24862
intro 24863
+ 7630 1
= 24865 22764
imp 24866 89
all 24867
imp 24868 89
= 8384 18
imp 24870 89
all 24871
imp 24872 89
imp 24873 19881
all 24874
spec 166 5 2512
spec 24875 1 24876
spec 164 51 24877
= 169 22764
imp 24879 89
all 24880
imp 24881 89
= 24865 168
imp 24883 89
all 24884
imp 24885 89
= 2210 373
imp 24887 89
all 24888
imp 24889 89
= 2210 5
imp 24891 89
all 24892
imp 24893 89
imp 15958 24894
imp 24890 24895
= 3941 17
imp 24897 89
all 24898
imp 24899 89
imp 108 8323
imp 24900 24901
all 24902
spec 125 22764 2512
spec 24903 6 24904
spec 24896 2867 24905
= 22764 6
imp 22767 24894
spec 110 22764 2512
spec 24908 6 24909
subst 24524 6 2675 22779 24526
subst 22767 2675 6 24911 22765
mp 24907 24910 24912
mp 24886 24906 24913
= 7 22764
imp 24915 89
all 24916
imp 24917 89
= 374 168
imp 24919 89
all 24920
imp 24921 89
imp 186 15958
imp 24922 24923
spec 15963 193 15964
spec 24924 2867 24925
mp 173 24926 2512
= 193 2867
imp 22789 186
spec 110 193 2512
spec 24929 2867 24930
subst 22792 2867 456 22791 22806
subst 22789 456 2867 24932 22808
mp 24928 24931 24933
mp 24918 24927 24934
mp 24882 24914 24935
mp 24869 24878 24936
intro 24937
gen 24938
gen 24939
mp 493 24864 24940
intro 24941
= 2606 572
imp 24943 89
all 24944
imp 24945 89
* 112 64
= 24947 69
spec 24944 64 2512
* 127 4542
= 24950 1
* 478 5
* 3844 17
= 24953 2699
refl 24952
law 24955
subst 24954 478 17 2512 24956
= 1 24953
spec 13822 1 13823
spec 4583 5 24959
subst 24958 24952 24947 24960 24956
subst 24951 24952 69 24957 24961
mp 24948 24949 24962
intro 24963
mp 24946 2512 24964
intro 24965
gen 24966
mp 481 2512 24967
intro 24968
dne 24969
intro 24970
gen 24971
gen 24972
gen 24973
mp 490 24942 24974
intro 24975
+ 2773 1
= 24977 69
imp 24978 89
all 24979
imp 24980 89
= 456 2773
imp 24982 89
all 24983
imp 24984 89
= 24977 5
imp 24986 89
all 24987
imp 24988 89
imp 24989 469
imp 24985 24990
spec 24622 2773 24623
spec 24991 59 24992
= 51 2773
= 51 1
imp 24995 469
spec 110 51 2512
spec 24996 2773 24997
= 1 2773
refl 2773
law 25000
subst 24999 2773 51 2817 25001
mp 24994 24998 25002
mp 24985 24993 25003
= 24977 148
imp 25005 89
all 25006
imp 25007 89
imp 469 25008
imp 716 25009
= 19940 3844
imp 25011 89
all 25012
imp 25013 89
imp 108 25014
imp 583 25015
all 25016
spec 19955 5 19956
spec 25017 51 25018
spec 25010 1 25019
mp 465 25020 2512
mp 469 25021 2512
mp 24981 25004 25022
intro 25023
intro 25024
gen 25025
gen 25026
mp 477 24976 25027
intro 25028
imp 97 460
spec 175 0 2512
spec 25030 1 25031
mp 97 25032 10014
gen 25033
mp 461 25029 25034
intro 25035
= 51 245
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
imp 243 25041
imp 25042 89
= 51 265
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 263 25048
imp 25049 89
= 51 284
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
imp 282 25055
imp 25056 89
imp 25050 25057
imp 440 25058
all 25059
all 25060
imp 25043 89
imp 25061 25062
imp 25063 89
imp 25064 89
imp 25043 25065
imp 25066 89
imp 25067 89
all 25068
imp 25069 89
spec 453 51 2512
s 2773
= 237 25072
imp 25073 89
all 25074
imp 25075 89
* 1 25072
+ 25077 51
= 51 25078
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 25076 25083
imp 25084 89
* 168 51
s 25086
= 7 25087
imp 25088 89
all 25089
imp 25090 89
* 1 25087
+ 25092 5
= 51 25093
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 25091 25098
imp 25099 89
* 276 51
s 25101
= 275 25102
imp 25103 89
all 25104
imp 25105 89
* 1 25102
+ 25107 273
= 51 25108
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
imp 25106 25113
imp 25114 89
imp 25100 25115
imp 440 25116
all 25117
all 25118
imp 25085 89
imp 25119 25120
imp 25121 89
imp 25122 89
imp 25085 25123
imp 25124 89
spec 25068 51 2512
+ 236 0
= 25127 25072
spec 25074 0 2512
= 25127 1
= 1 25072
= 25072 1
= 25072 193
refl 25072
law 25134
subst 25133 2773 51 2817 25135
subst 25132 236 2702 2891 25136
subst 25131 25072 2702 25137 25135
+ 2702 0
add0 2702
law 25140
= 25127 22794
refl 25127
law 25143
subst 25142 236 2702 2891 25144
subst 25130 25139 2702 25141 25145
subst 25130 2702 25072 25138 25146
mp 25128 25129 25147
intro 25148
mp 25076 2512 25149
* 0 25072
+ 25151 51
= 51 25152
spec 25080 0 2512
= 1 25152
= 25152 1
+ 0 51
spec 3 51 2512
= 25152 2867
= 25151 1
* 0 2702
spec 49 2702 2512
= 25151 48
refl 25151
law 25164
subst 25163 25072 2702 25137 25165
subst 25160 25161 0 25162 25166
refl 25152
law 25168
subst 25159 25151 0 25167 25169
subst 25156 25157 51 25158 25170
subst 25155 25152 51 25171 25169
mp 25153 25154 25172
intro 25173
mp 25082 25150 25174
intro 25175
mp 25085 2512 25176
mp 25119 2512 18440
mp 25085 25178 25176
intro 25179
mp 25122 25177 25180
intro 25181
mp 25125 25126 25182
intro 25183
mp 25070 25071 25184
intro 25185
mp 455 25036 25186
intro 25187
intro 10017
mp 232 2512 25189
spec 15963 1 15964
spec 21841 5 25191
mp 186 25192 2512
mp 204 25193 2512
mp 11381 18426 25194
intro 25195
dne 25196
intro 25197
mp 430 25190 25198
intro 25199
intro 25200
gen 25201
gen 25202
mp 436 25188 25203
intro 25204
imp 117 89
= 221 220
* 112 193
= 220 25208
imp 25209 10614
imp 1770 25210
= 25208 221
= 112 5
imp 25212 25213
imp 19881 25214
all 25215
spec 226 5 2512
spec 25216 17 25217
spec 25211 1 25218
imp 24649 587
spec 206 17 2512
spec 25220 5 25221
mp 25206 25222 2512
mp 598 25219 25223
* 112 6
= 1 25225
refl 220
law 25227
subst 25226 220 221 2512 25228
mp 25207 25224 25229
subst 7423 5 17 25230 7515
mp 37 2512 25231
intro 25232
= 25208 220
imp 25234 10612
imp 132 25235
* 127 193
= 25237 221
= 127 5
imp 25238 25239
imp 18186 25240
all 25241
spec 226 17 2512
spec 25242 5 25243
spec 25236 1 25244
mp 117 25245 2512
mp 222 25246 2512
mp 37 2512 25247
intro 25248
mp 25206 25233 25249
intro 25250
dne 25251
intro 25252
gen 25253
gen 25254
gen 25255
mp 230 25205 25256
intro 25257
= 23950 0
= 127 128
= 1 3793
refl 3791
law 25262
subst 25261 3791 112 3797 25263
subst 25260 0 1 10050 25264
subst 11680 113 17 2512 25265
intro 25266
= 24520 0
= 14062 0
imp 25269 191
spec 218 64 2512
spec 25270 1 25271
+ 4542 5
= 25273 1
= 1 24658
mulS 1 5
law 25276
refl 23950
law 25278
subst 25275 23950 24520 25277 25279
subst 25274 23950 0 2512 25280
mp 25268 25272 25281
mp 191 25267 25282
intro 25283
+ 25225 23950
+ 25225 0
= 25285 25286
+ 1 24658
= 25288 22794
= 24658 0
imp 25289 25290
+ 1 24663
= 25292 13
= 24663 5
imp 25293 25294
all 25295
spec 46 23950 2512
spec 25296 0 25297
spec 25291 25225 25298
* 127 168
+ 25300 24658
= 25301 1
* 113 6
* 4960 168
= 25304 1
* 17 6
* 112 168
= 25307 1
+ 25300 0
= 1 25309
add0 25225
law 25311
refl 25286
law 25313
subst 25310 25286 25225 25312 25314
= 1 25300
refl 25225
law 25317
subst 25316 25225 25306 2512 25318
subst 25308 25225 25286 25315 25319
= 25304 2347
refl 25303
law 25322
subst 25321 113 17 2512 25323
subst 25305 25306 25286 25320 25324
+ 2537 112
+ 64 25326
+ 1 25327
= 1 25304
* 7631 2675
+ 5 127
* 25331 7625
= 25332 1
+ 1 64
+ 25334 25326
+ 23019 1
+ 5 14062
= 25336 25337
spec 22 64 3716
spec 25338 25326 25339
* 1 2675
* 112 2675
+ 25341 25342
* 5 7625
* 127 7625
+ 25344 25345
= 25346 1
+ 25334 25342
+ 23019 25345
= 25349 25336
= 25345 1
+ 112 2537
spec 2858 2537 2859
+ 21139 148
* 127 51
+ 25355 146
= 25356 1
+ 112 148
+ 127 146
= 25359 128
refl 25358
law 25361
subst 25360 148 2537 2610 25362
= 25356 2614
spec 53 112 2512
refl 25354
law 25366
subst 25364 21139 112 25365 25367
subst 25357 25358 25352 25363 25368
* 127 456
+ 25355 2606
= 25370 25371
spec 3867 51 3868
spec 25372 5 25373
subst 25351 25354 25352 25369 25374
subst 25351 25352 25326 25353 25375
refl 25348
law 25377
subst 25350 25342 25326 25376 25378
+ 1 25345
= 25346 25380
= 25344 1
+ 52 64
+ 3772 4542
+ 1 4542
= 25384 25385
refl 25383
law 25387
subst 25386 52 1 3776 25388
spec 3782 5 3784
subst 25382 25383 25334 25389 25390
refl 25343
law 25392
subst 25381 25341 25334 25391 25393
subst 25347 25348 25335 25379 25394
* 25331 1
+ 59 2606
= 25396 25397
spec 79 112 20456
spec 25398 2675 25399
subst 25333 25343 25335 25395 25400
subst 25333 25335 25328 25340 25401
* 7631 6
* 25331 168
= 25404 25396
refl 25403
law 25406
subst 25405 6 2675 22779 25407
spec 2858 1 2859
subst 25321 113 7631 25409 25323
subst 25305 25403 25330 25408 25410
subst 25305 25330 25328 25402 25411
subst 25329 25303 25328 25412 25323
+ 25326 25334
+ 2586 127
+ 25415 23019
= 25416 1
+ 64 112
+ 1 25418
+ 2537 25419
+ 4542 127
+ 5 25421
+ 2586 25422
= 25423 1
+ 2537 25418
+ 1 25425
+ 2586 25421
+ 5 25427
= 25428 8
+ 2586 14062
+ 4542 2588
= 25430 25431
spec 2940 64 2941
spec 25432 112 25433
refl 25426
law 25435
subst 25429 25425 25327 25434 25436
spec 2940 1 2941
spec 22222 25418 25438
subst 25424 25426 25328 25437 25439
+ 112 25334
+ 2537 25441
+ 127 23019
+ 2586 25443
= 25444 2588
= 25443 1
+ 112 64
+ 1 25447
+ 127 4542
+ 5 25449
= 25450 8
spec 2858 64 2859
refl 25448
law 25453
subst 25451 25447 25418 25452 25454
spec 8371 64 20767
subst 25446 25448 25419 25455 25456
refl 25442
law 25458
subst 25445 25441 25419 25457 25459
+ 25415 1
+ 2586 128
= 25461 25462
spec 2959 112 2960
spec 25463 25334 25464
subst 25417 25442 25420 25460 25465
subst 25417 25420 25328 25440 25466
+ 25326 23950
+ 25415 24658
= 25469 25461
= 24658 1
= 24658 59
subst 25472 6 2675 22779 25279
subst 25471 25341 25334 25391 25473
refl 25468
law 25475
subst 25470 23950 25334 25474 25476
= 25301 25288
= 25300 1
= 25300 2606
subst 25480 6 2675 22779 25318
subst 25479 25342 25326 25376 25481
refl 25285
law 25483
subst 25478 25225 25326 25482 25484
subst 25302 25468 25414 25477 25485
subst 25302 25414 25328 25467 25486
subst 25302 25328 25303 25413 25487
subst 25302 25303 25286 25325 25488
mp 25287 25299 25489
mp 25259 25284 25490
mp 10612 2512 25491
intro 25492
gen 25493
mp 116 2512 25494
intro 25495
dne 25496
intro 25497
intro 25498
gen 25499
gen 25500
gen 25501
mp 227 25258 25502
intro 25503
+ 5 193
= 25505 0
= 193 0
imp 25506 25507
imp 217 25508
all 25509
= 22794 0
imp 25511 231
ind 217
mp 25512 25513 25189
= 9 0
nz 8
law 25516
s 18
= 25518 1
+ 17 6
= 1 25520
addS 5 1
law 25522
refl 25505
law 25524
subst 25521 25505 9 25523 25525
subst 25519 25505 0 2512 25526
mp 25515 25517 25527
intro 25528
dne 25529
intro 25530
intro 25531
gen 25532
mp 25510 25514 25533
gen 25534
mp 219 25504 25535
intro 25536
spec 17354 1 17355
mp 108 25538 2512
mp 187 25539 2512
mp 186 25192 25540
mp 204 25541 2512
mp 11381 18426 25542
intro 25543
dne 25544
intro 25545
intro 25546
gen 25547
gen 25548
mp 215 25537 25549
intro 25550
spec 1763 1 2512
= 8568 1
= 1 133
refl 135
law 25555
subst 25554 135 17 2512 25556
subst 3932 17 135 25557 4333
= 8568 128
+ 51 7631
+ 112 193
+ 127 6
= 1 25562
= 25562 1
+ 127 2675
= 25565 1
+ 51 4960
= 25567 456
refl 8367
law 25569
subst 25568 113 7631 25409 25570
spec 2721 1 2728
subst 25566 8367 25560 25571 25572
= 25562 128
refl 25561
law 25575
subst 25574 193 456 22808 25576
subst 25564 8366 25560 25573 25577
subst 25563 25561 25560 25578 25576
+ 3768 5
= 25580 1
+ 3768 1
= 25582 2720
spec 2759 112 2760
spec 25583 1 25584
subst 25581 8367 25560 25571 25585
= 8568 13
refl 374
law 25588
subst 25587 373 2851 3807 25589
subst 25553 8481 25560 25586 25590
subst 25553 25560 25561 25579 25591
subst 25559 193 5 23506 25592
subst 25553 135 17 25558 25593
mp 1728 25552 25594
intro 25595
mp 1765 2512 25596
intro 25597
gen 25598
mp 196 10063 25599
intro 25600
dne 25601
mp 1731 2512 25602
intro 25603
= 112 113
= 1 3791
refl 7637
law 25607
subst 25606 7637 17 7641 25608
subst 25605 0 1 10050 25609
subst 9421 25 5 2512 25610
mp 37 2512 25611
intro 25612
dne 25613
mp 1731 2512 25614
intro 25615
mp 192 25604 25616
intro 25617
dne 25618
mp 1731 2512 25619
intro 25620
gen 25621
mp 107 2512 25622
intro 25623
dne 25624
intro 25625
intro 25626
gen 25627
gen 25628
mp 211 25551 25629
intro 25630
imp 1314 10508
all 25632
imp 206 25633
all 25634
imp 97 89
imp 25636 9983
all 25637
ind 206
mp 97 2512 10014
intro 25640
dne 25641
intro 25642
gen 25643
mp 25638 25639 25644
spec 175 1 2512
spec 174 17 25646
spec 25220 1 2512
= 336 6
imp 25649 89
all 25650
imp 25651 89
imp 853 25652
spec 175 17 2512
spec 25653 1 25654
mp 121 25655 2512
subst 10620 193 5 23506 25656
mp 1731 2512 25657
intro 25658
mp 512 25648 25659
mp 504 25647 25660
subst 24645 193 5 23506 25661
mp 9872 2512 25662
intro 25663
gen 25664
mp 196 10063 25665
intro 25666
dne 25667
mp 10508 2512 25668
intro 25669
spec 97 6 2512
subst 10574 0 1 10050 25671
mp 10508 2512 25672
intro 25673
mp 192 25670 25674
intro 25675
dne 25676
intro 25677
gen 25678
intro 25679
gen 25680
mp 25635 25645 25681
mp 207 25631 25682
intro 25683
imp 25507 89
= 6 193
imp 25686 89
all 25687
imp 25688 89
imp 25685 25689
imp 198 25690
all 25691
imp 231 89
= 0 193
imp 25694 89
all 25695
imp 25696 89
imp 25693 25697
ind 198
mp 231 2512 10017
intro 25700
dne 25701
intro 25702
mp 25698 25699 25703
= 193 193
spec 25687 1 2512
refl 193
law 25707
mp 25705 25706 25708
intro 25709
intro 25710
intro 25711
gen 25712
mp 25692 25704 25713
mp 199 25684 25714
intro 25715
spec 110 1 2512
spec 109 5 25717
subst 7423 5 1 2512 7515
mp 7519 25718 25719
mp 204 25193 25720
mp 11381 18426 25721
intro 25722
intro 25723
gen 25724
gen 25725
mp 190 25716 25726
intro 25727
nz 1
law 25729
= 25505 11414
+ 1 6
= 25732 22794
= 6 0
imp 25733 25734
+ 1 168
= 25736 13
= 168 5
imp 25737 25738
all 25739
spec 46 193 2512
spec 25740 0 25741
spec 25735 5 25742
= 25520 1
= 1 7637
refl 11414
law 25746
subst 25745 11414 5 11636 25747
subst 22748 5 11414 25748 2512
+ 17 2675
= 25750 1
+ 17 456
= 25752 22757
spec 20609 51 20610
spec 25753 1 25754
subst 25751 2757 22745 22755 25755
= 25520 25
subst 25757 193 456 22808 25525
subst 25744 21715 22745 25756 25758
subst 25744 22745 7 22784 25759
subst 25744 7 11414 25749 25760
mp 25731 25743 25761
mp 25507 25730 25762
mp 89 2512 25763
intro 25764
gen 25765
mp 179 2512 25766
intro 25767
dne 25768
intro 25769
gen 25770
mp 182 25728 25771
intro 25772
spec 24920 1 2512
+ 373 5
= 25775 193
= 1 135
refl 25
law 25778
subst 25777 25 5 2512 25779
subst 7423 5 25 25780 7515
= 25775 1
+ 51 42
s 25
s 135
= 1 25785
= 25785 1
+ 42 51
+ 5 112
+ 25789 51
= 25790 1
+ 1 7625
spec 21716 17 21718
+ 1 7630
+ 5 2201
= 25795 8
refl 25794
law 25797
subst 25796 7630 7625 7634 25798
+ 25789 1
= 25800 20607
spec 22 17 3716
spec 25801 51 25802
subst 25791 25794 25792 25799 25803
subst 25791 25792 25783 25793 25804
s 42
= 1 25790
+ 42 0
s 25808
+ 25789 0
s 25810
= 25811 193
add0 42
law 25813
refl 25809
law 25815
subst 25812 25808 42 25814 25816
addS 42 0
law 25818
subst 25791 25809 25806 25817 25819
refl 25788
law 25821
subst 25807 25788 25806 25820 25822
= 25785 193
spec 7632 1 7633
refl 25784
law 25826
subst 25824 25 42 25825 25827
subst 25787 25806 25788 25823 25828
subst 25787 25788 25783 25805 25829
subst 25786 25784 25783 25830 25827
+ 2851 5
= 25832 1
+ 51 135
= 25834 456
refl 22757
law 25836
subst 25835 25 42 25825 25837
spec 8482 1 8483
subst 25833 22757 25783 25838 25839
= 25775 13
refl 169
law 25842
subst 25841 168 7625 7651 25843
subst 25782 22756 25783 25840 25844
subst 25782 25783 25784 25831 25845
subst 25776 25 5 25781 25846
mp 170 25774 25847
intro 25848
mp 24922 2512 25849
intro 25850
gen 25851
mp 107 2512 25852
intro 25853
dne 25854
intro 25855
gen 25856
gen 25857
mp 176 25773 25858
intro 25859
spec 130 1 2512
+ 113 5
= 25862 18
= 8384 113
= 4960 112
imp 25864 25865
= 17893 8
= 17892 5
imp 25867 25868
all 25869
spec 40 113 2512
spec 25870 17 25871
spec 25866 5 25872
+ 4960 17
= 25874 1
+ 1 25789
+ 133 5
= 1 25877
= 25877 1
+ 17 127
+ 25880 5
= 25881 1
+ 5 7631
spec 32 112 20625
+ 17 4960
= 25885 25
refl 20607
law 25887
subst 25886 113 7631 25409 25888
+ 25880 1
+ 17 128
= 25890 25891
spec 2973 112 2974
spec 25892 1 25893
subst 25882 20607 25883 25889 25894
subst 25882 25883 25876 25884 25895
= 25877 13
spec 2858 5 2859
refl 159
law 25899
subst 25897 135 25789 25898 25900
subst 25879 25800 25876 25896 25901
subst 25878 159 25876 25902 25900
+ 7631 5
+ 25331 17
= 25905 1
+ 1 135
+ 5 133
= 25908 8
refl 25907
law 25910
subst 25909 135 25789 25898 25911
+ 25331 1
= 25913 8370
spec 22 112 3716
spec 25914 5 25915
subst 25906 25907 25876 25912 25916
= 25874 42
refl 25862
law 25919
subst 25918 113 7631 25409 25920
subst 25875 25904 25876 25917 25921
subst 25875 25876 159 25903 25922
subst 25875 159 18 2512 25923
mp 25863 25873 25924
mp 114 25861 25925
intro 25926
mp 132 2512 25927
intro 25928
gen 25929
mp 162 2512 25930
intro 25931
dne 25932
intro 25933
gen 25934
gen 25935
gen 25936
mp 167 25860 25937
intro 25938
+ 13826 1
= 25940 146
imp 25941 89
all 25942
imp 25943 89
+ 13828 1
= 25945 13826
imp 25946 89
all 25947
imp 25948 89
+ 2537 2606
+ 13826 25950
= 25951 146
spec 25947 25950 2512
+ 2586 64
+ 13828 25954
= 25955 3679
= 1 20199
refl 698
law 25958
subst 25957 698 127 2512 25959
subst 15308 127 698 25960 15420
* 20199 5
+ 2586 25962
+ 13828 25963
* 20199 1
= 25964 25965
= 1 4960
refl 113
law 25968
subst 25967 113 17 2512 25969
subst 3932 17 113 25970 4333
= 25964 1
+ 2537 2935
+ 13865 25973
+ 64 25974
* 698 113
* 20199 4960
= 1 25977
= 25977 1
+ 5 234
* 25980 7631
+ 17 375
* 25982 25331
= 25983 1
+ 64 2537
+ 13865 2935
+ 25985 25986
+ 4542 2586
+ 7239 13350
+ 25988 25989
= 25990 1
+ 2537 25986
+ 64 25992
+ 2586 25989
+ 4542 25994
= 25995 14062
+ 2586 20273
+ 7239 2588
= 25997 25998
spec 2940 13865 2941
spec 25999 2935 26000
refl 25993
law 26002
subst 25996 25992 25974 26001 26003
+ 25988 1
= 26005 25431
spec 14950 2537 14951
spec 26006 25986 26007
subst 25991 25993 25975 26004 26008
* 5 7631
* 234 7631
+ 26010 26011
* 17 25331
* 375 25331
+ 26013 26014
= 26015 1
+ 25985 26011
+ 25988 26014
= 26018 26005
= 26014 1
+ 2624 13826
+ 7246 13828
= 26022 1
+ 13865 13826
+ 7239 13828
= 26025 20273
refl 26024
law 26027
subst 26026 13826 2935 13831 26028
+ 1 13828
= 26022 26030
refl 26021
law 26032
subst 26031 2624 13865 13876 26033
subst 26023 26024 25986 26029 26034
* 375 8
+ 7246 4578
= 26036 26037
spec 4787 1 4788
spec 26038 112 26039
subst 26020 26021 25986 26035 26040
refl 26017
law 26042
subst 26019 26011 25986 26041 26043
+ 1 26014
= 26015 26045
= 26013 1
+ 59 2537
+ 69 2586
= 26049 23041
refl 26048
law 26051
subst 26050 59 64 9330 26052
spec 72 112 14481
subst 26047 26048 25985 26053 26054
refl 26012
law 26056
subst 26046 26010 25985 26055 26057
subst 26016 26017 25987 26044 26058
* 25982 1
+ 70 4578
= 26060 26061
spec 14102 234 14103
spec 26062 7631 26063
subst 25984 26012 25987 26059 26064
subst 25984 25987 25975 26009 26065
* 25980 113
* 25982 4960
= 26068 26060
refl 26067
law 26070
subst 26069 113 7631 25409 26071
* 1 4960
= 25977 26073
spec 9082 5 9083
refl 25976
law 26076
subst 26074 698 25980 26075 26077
subst 25979 26067 25981 26072 26078
subst 25979 25981 25975 26066 26079
subst 25978 25976 25975 26080 26077
+ 13865 2537
+ 64 26082
+ 2935 26083
+ 7239 2586
+ 4542 26085
+ 13350 26086
= 26087 1
+ 2935 26082
+ 64 26089
+ 13350 26085
+ 4542 26091
= 26092 14062
= 26091 1
+ 2935 2537
+ 13865 26095
+ 13350 2586
+ 7239 26097
= 26098 20273
+ 13350 1
+ 1 13350
= 26100 26101
spec 15 2935 2512
spec 26102 2537 26103
refl 26096
law 26105
subst 26099 26095 25973 26104 26106
+ 13350 20273
+ 7239 26100
= 26108 26109
+ 4534 8
+ 4534 1
+ 5 26112
= 26111 26113
all 26114
spec 34 2935 2512
spec 26115 13865 26116
spec 26110 2537 26117
subst 26094 26096 25974 26107 26118
refl 26090
law 26120
subst 26093 26089 25974 26119 26121
+ 13350 14062
+ 4542 26100
= 26123 26124
spec 26115 64 26116
spec 26125 26082 26126
subst 26088 26090 25975 26122 26127
+ 2537 2623
+ 2935 26129
+ 13350 25963
= 26131 26100
= 25963 1
+ 64 13865
+ 2537 26134
+ 4542 7239
+ 2586 26136
= 26137 1
+ 2537 13865
+ 64 26139
+ 2586 7239
+ 4542 26141
= 26142 14062
spec 23042 13865 23043
refl 26140
law 26145
subst 26143 26139 26082 26144 26146
spec 25432 13865 25433
subst 26138 26140 26083 26147 26148
= 25963 2588
= 25962 1
* 25980 1
* 25982 5
= 26153 1
+ 59 2624
+ 69 7246
= 26156 1
+ 64 2624
+ 4542 7246
= 26159 14062
refl 26158
law 26161
subst 26160 2624 13865 13876 26162
= 26156 14495
refl 26155
law 26165
subst 26164 59 64 9330 26166
subst 26157 26158 26134 26163 26167
spec 26062 1 26063
subst 26154 26155 26134 26168 26169
= 25962 64
refl 2623
law 26172
subst 26171 698 25980 26075 26173
subst 26151 26152 26134 26170 26174
refl 26129
law 26176
subst 26150 2623 26134 26175 26177
subst 26133 26135 26083 26149 26178
refl 26130
law 26180
subst 26132 26129 26083 26179 26181
+ 1 25963
= 25964 26183
+ 13826 26129
refl 26185
law 26186
subst 26184 13826 2935 13831 26187
subst 25972 26130 26084 26182 26188
subst 25972 26084 25975 26128 26189
subst 25972 25975 25976 26081 26190
subst 25966 113 17 25971 26191
subst 25956 698 127 25961 26192
mp 25952 25953 26193
intro 26194
mp 25949 2512 26195
intro 26196
gen 26197
mp 116 2512 26198
intro 26199
dne 26200
mp 25944 2512 26201
intro 26202
gen 26203
mp 131 2512 26204
intro 26205
dne 26206
intro 26207
intro 26208
gen 26209
gen 26210
gen 26211
gen 26212
mp 158 25939 26213
intro 26214
+ 1033 1
= 26216 133
imp 26217 89
all 26218
imp 26219 89
+ 9634 1
= 26221 1033
imp 26222 89
all 26223
imp 26224 89
+ 1033 8
= 26226 133
spec 26223 8 2512
+ 9634 18
= 26229 7631
+ 20199 1
= 26229 26231
= 26229 1
+ 112 234
+ 5 26234
+ 1 26235
+ 698 113
+ 20199 4960
= 1 26238
= 26238 1
+ 25980 7631
+ 25982 25331
= 26242 1
+ 1 26234
+ 5 26244
spec 32 26234 20625
+ 234 7631
+ 5 26247
+ 375 25331
+ 17 26249
= 26250 25
= 26249 1
+ 1 1033
+ 5 9634
= 26254 8
spec 9082 112 9083
refl 26253
law 26257
subst 26255 1033 26234 26256 26258
spec 12482 1 12483
spec 5995 112 26260
subst 26252 26253 26244 26259 26261
refl 26248
law 26263
subst 26251 26247 26244 26262 26264
+ 25982 1
+ 17 1104
= 26266 26267
spec 2973 234 2974
spec 26268 7631 26269
subst 26243 26248 26245 26265 26270
subst 26243 26245 26236 26246 26271
+ 25980 113
+ 25982 4960
= 26274 26266
refl 26273
law 26276
subst 26275 113 7631 25409 26277
+ 1 4960
= 26238 26279
refl 26237
law 26281
subst 26280 698 25980 26075 26282
subst 26240 26273 26241 26278 26283
subst 26240 26241 26236 26272 26284
subst 26239 26237 26236 26285 26282
+ 26234 13
+ 127 375
+ 26288 20346
= 26289 1
+ 1 25980
+ 112 26291
+ 5 25982
+ 127 26293
= 26294 1
+ 112 25980
+ 1 26296
+ 127 25982
+ 5 26298
= 26299 8
+ 127 25
= 26301 25891
spec 2726 5 2727
spec 26302 234 26303
refl 26297
law 26305
subst 26300 26296 26235 26304 26306
spec 8371 25980 20767
subst 26295 26297 26236 26307 26308
+ 234 13
+ 112 26310
+ 375 20346
+ 127 26312
= 26313 128
= 26312 1
+ 1 698
+ 5 20199
= 26317 8
refl 26316
law 26319
subst 26318 698 25980 26075 26320
spec 5995 5 26260
subst 26315 26316 26291 26321 26322
refl 26311
law 26324
subst 26314 26310 26291 26323 26325
+ 26288 1
+ 127 1104
= 26327 26328
spec 2744 234 2745
spec 26329 13 26330
subst 26290 26311 26292 26326 26331
subst 26290 26292 26236 26309 26332
+ 26234 8
+ 26288 18
= 26335 26327
refl 26334
law 26337
subst 26336 8 13 20567 26338
+ 1 18
= 26229 26340
refl 26226
law 26342
subst 26341 1033 26234 26256 26343
subst 26233 26334 26287 26339 26344
subst 26233 26287 26236 26333 26345
subst 26233 26236 26237 26286 26346
subst 26232 113 17 25971 26347
subst 26230 698 127 25961 26348
mp 26227 26228 26349
intro 26350
mp 26225 2512 26351
intro 26352
gen 26353
mp 116 2512 26354
intro 26355
dne 26356
mp 26220 2512 26357
intro 26358
gen 26359
mp 131 2512 26360
intro 26361
dne 26362
intro 26363
intro 26364
gen 26365
gen 26366
gen 26367
gen 26368
mp 145 26215 26369
intro 26370
= 8369 17
spec 24841 8 2512
+ 234 18
= 26374 1
= 26374 13
= 1 17892
subst 26377 4960 112 2512 18021
subst 10310 112 4960 26378 10312
+ 1 25331
+ 17892 5
= 1 26381
= 26381 1
+ 18193 5
= 26384 1
+ 5 2857
spec 32 127 20625
+ 17 698
= 26388 25
spec 14930 1 14931
refl 8370
law 26391
subst 26389 128 2857 26390 26392
+ 18193 1
+ 17 2723
= 26394 26395
spec 2973 127 2974
spec 26396 1 26397
subst 26385 8370 26386 26393 26398
subst 26385 26386 26380 26387 26399
= 26381 13
spec 14930 5 14931
refl 8384
law 26403
subst 26401 4960 25331 26402 26404
subst 26383 25913 26380 26400 26405
subst 26382 8384 26380 26406 26404
+ 127 13
+ 234 20346
= 26409 1
+ 5 17892
= 26411 8
refl 26279
law 26413
subst 26412 4960 25331 26402 26414
spec 5996 1 5997
spec 2725 5 26416
subst 26410 26279 26380 26415 26417
= 26374 2723
refl 8369
law 26420
subst 26419 8 13 20567 26421
subst 26375 26408 26380 26418 26422
subst 26375 26380 8384 26407 26423
subst 26376 4960 112 26379 26424
subst 26375 113 17 25971 26425
mp 26372 26373 26426
intro 26427
mp 24843 2512 26428
intro 26429
gen 26430
mp 116 2512 26431
intro 26432
dne 26433
mp 19881 2512 26434
intro 26435
gen 26436
mp 116 2512 26437
intro 26438
dne 26439
intro 26440
intro 26441
gen 26442
gen 26443
gen 26444
mp 126 26371 26445
intro 26446
= 11414 1
spec 106 0 2512
= 7637 1
subst 26450 5 1 2512 11636
mp 26448 26449 26451
intro 26452
intro 26453
gen 26454
gen 26455
mp 111 26447 26456
intro 26457
= 2867 193
spec 100 51 2512
= 1 6
subst 26461 193 456 22808 25708
subst 22793 456 193 26462 22791
mp 26459 26460 26463
intro 26464
gen 26465
mp 103 26458 26466
intro 26467
spec 95 1 2512
spec 3 1 2512
mp 3 26469 26470
intro 26471
gen 26472
mp 98 26468 26473
intro 26474
= 22794 1
spec 90 0 2512
mp 26476 26477 22798
intro 26478
gen 26479
mp 93 26475 26480
intro 26481
* 69 193
* 17 221
= 26483 26484
imp 84 26485
all 26486
* 5 7660
= 404 26488
ind 84
* 69 0
= 26491 1
* 5 0
* 17 0
= 26494 70
= 1 26493
mul0 1
law 26497
refl 7660
law 26499
subst 26496 7660 0 26498 26500
refl 26493
law 26502
subst 26495 0 7660 26501 26503
= 1 26494
mul0 5
law 26506
subst 26505 26493 0 26507 26503
subst 4412 26493 26488 26504 26508
mul0 59
law 26510
subst 26492 0 26488 26509 26511
mp 26489 26490 26512
* 572 6
= 26514 1
+ 82 69
* 572 5
+ 26517 572
= 26518 1
+ 83 69
+ 23429 572
= 26521 1
+ 59 5
* 17 26523
+ 69 17
* 112 26525
= 26526 478
= 1 25306
mulS 5 1
law 26529
refl 221
law 26531
subst 26528 221 26523 26530 26532
refl 26524
law 26534
subst 26527 26523 221 26533 26535
= 1 26526
+ 69 1
* 112 26538
+ 23429 478
= 26539 26540
spec 21149 59 21150
spec 26541 5 26542
subst 26537 26524 26520 26543 26535
subst 26522 26524 26484 26536 26544
= 26518 22558
refl 26516
law 26547
subst 26546 82 83 2512 26548
subst 26519 26520 26484 26545 26549
mulS 69 1
law 26551
subst 26515 26516 26484 26550 26552
intro 26553
gen 26554
mp 26487 26513 26555
gen 26556
gen 26557
mp 87 26482 26558
intro 26559
* 12006 5
= 26561 1
* 1 18
* 5 12006
= 26564 1
+ 2699 64
+ 2537 4542
= 26567 1
+ 70 64
+ 148 4542
+ 148 1
= 26570 26571
spec 66 1 2512
spec 65 5 26573
refl 26569
law 26575
subst 26572 64 59 26574 26576
= 26567 25385
spec 65 17 26573
refl 26566
law 26580
subst 26578 2699 70 26579 26581
subst 26568 26569 77 26577 26582
* 5 113
+ 2537 59
= 26584 26585
spec 73 17 3783
spec 26586 5 26587
subst 26565 26566 77 26583 26588
* 12006 1
* 1 12006
= 26590 26591
spec 66 18 2512
spec 26592 1 26593
subst 26562 26563 77 26589 26594
gen 26595
gen 26596
gen 26597
mp 81 26560 26598
intro 26599
* 17 25505
+ 69 220
= 26601 26602
imp 72 26603
all 26604
* 5 22794
+ 59 26493
= 26606 26607
ind 72
* 17 11414
= 26610 1
= 69 1
+ 59 0
+ 69 0
= 26614 26538
refl 26613
law 26616
subst 26615 0 26493 26508 26617
= 1 26614
add0 59
law 26620
subst 26619 26613 59 26621 26617
subst 26612 26613 26607 26618 26622
= 26610 70
refl 26606
law 26625
subst 26624 22794 1 22798 26626
subst 26611 59 26607 26623 26627
mp 26608 26609 26628
* 112 25520
= 26630 1
* 17 9
* 112 25518
= 26633 1
+ 68 17
* 112 18
+ 26636 112
= 26637 1
+ 71 17
+ 572 148
+ 26640 112
= 26641 1
+ 70 17
+ 69 26643
+ 148 112
+ 572 26645
+ 572 1
= 26646 26647
mulS 17 1
law 26649
subst 25226 220 26643 26650 25228
refl 26644
law 26652
subst 26648 26643 220 26651 26653
+ 26640 1
+ 572 26571
= 26655 26656
+ 15123 5
+ 26658 1
+ 15123 8
= 26659 26660
all 26661
spec 23 69 2512
spec 26662 70 26663
spec 26657 17 26664
subst 26642 26644 26602 26654 26665
= 26637 7631
refl 26635
law 26668
subst 26667 68 71 2512 26669
subst 26638 26639 26602 26666 26670
mulS 17 8
law 26672
subst 26634 26635 26602 26671 26673
= 26630 478
refl 26601
law 26676
subst 26675 25505 9 25523 26677
subst 26631 26632 26602 26674 26678
intro 26679
gen 26680
mp 26605 26629 26681
gen 26682
gen 26683
mp 75 26600 26684
intro 26685
= 221 24286
imp 65 26687
all 26688
= 7660 48
ind 65
= 26493 1
* 0 5
= 1 26693
spec 49 1 2512
refl 48
law 26696
subst 26694 48 0 26695 26697
subst 26692 0 48 26698 26498
mp 26690 26691 26699
= 25306 1
= 26525 1
+ 64 5
= 1 17370
spec 62 1 2512
spec 61 5 26705
refl 24286
law 26707
subst 26704 24286 26703 26706 26708
= 26525 42
refl 26523
law 26711
subst 26710 59 64 2512 26712
subst 26702 26703 24286 26709 26713
subst 26701 26523 24286 26714 26530
intro 26715
gen 26716
mp 26689 26700 26717
gen 26718
mp 67 26686 26719
intro 26720
* 6 193
+ 221 193
= 26722 26723
imp 61 26724
all 26725
+ 7660 0
= 24409 26727
ind 61
= 24413 1
+ 26493 0
= 1 26731
add0 7660
law 26733
refl 26727
law 26735
subst 26732 26727 7660 26734 26736
subst 4412 7660 26727 26737 26501
subst 26730 0 26727 26738 24417
mp 26728 26729 26739
* 168 6
= 26741 1
+ 273 168
= 26743 1
+ 60 6
+ 69 5
+ 26746 168
= 26747 1
+ 60 5
s 26749
+ 26746 17
s 26751
= 26752 1
+ 26523 1
s 26754
+ 26525 5
s 26756
= 26757 1
+ 26523 193
+ 26525 6
= 26760 25732
refl 26759
law 26762
subst 26761 26523 221 26533 26763
= 1 26760
addS 26523 1
law 26766
subst 26765 26759 26755 26767 26763
subst 26758 26759 26723 26764 26768
= 26752 193
+ 26746 1
+ 26538 5
= 26771 26772
+ 668 1
+ 26647 5
= 26774 26775
all 26776
spec 29 59 2512
spec 26777 1 26778
spec 26773 5 26779
refl 26750
law 26781
subst 26770 26749 26754 26780 26782
subst 26753 26755 26723 26769 26783
addS 60 5
law 26785
subst 26748 26750 26723 26784 26786
= 26743 25736
subst 26788 58 60 2512 24533
subst 26744 26745 26723 26787 26789
mulS 6 1
law 26791
subst 26742 24531 26723 26790 26792
intro 26793
gen 26794
mp 26726 26740 26795
gen 26796
mp 63 26721 26797
intro 26798
* 51 193
= 26800 193
imp 56 26801
all 26802
* 51 0
= 26804 0
ind 56
mul0 51
law 26807
mp 26805 26806 26808
* 51 6
= 26810 1
+ 55 51
+ 238 51
= 26813 1
+ 55 0
s 26815
+ 238 0
s 26817
= 26818 1
s 55
= 239 193
refl 26820
law 26822
subst 26821 55 1 2512 26823
= 26818 193
add0 55
law 26826
refl 26816
law 26828
subst 26825 26815 55 26827 26829
subst 26819 26820 193 26824 26830
addS 55 0
law 26832
subst 26814 26816 193 26831 26833
mulS 51 1
law 26835
subst 26811 26812 193 26834 26836
intro 26837
gen 26838
mp 26803 26809 26839
mp 57 26799 26840
intro 26841
= 3772 1
+ 7660 1
+ 26493 5
= 26845 1
= 26845 13
refl 26844
law 26848
subst 26847 7660 0 26498 26849
subst 26846 2 1 26470 26850
mulS 1 0
law 26852
subst 26843 26844 1 26851 26853
gen 26854
mp 54 26842 26855
intro 26856
* 0 193
= 26858 0
imp 49 26859
all 26860
* 0 0
= 26862 0
ind 49
mul0 0
law 26865
mp 26863 26864 26866
* 0 6
= 26868 1
+ 48 0
+ 26693 0
= 26871 1
add0 48
law 26873
subst 26872 48 0 2512 26874
mulS 0 1
law 26876
subst 26869 26870 0 26875 26877
intro 26878
gen 26879
mp 26861 26867 26880
mp 50 26857 26881
intro 26882
= 113 25
imp 26884 10612
= 128 8
imp 26886 25239
all 26887
spec 40 17 2512
spec 26888 5 26889
spec 26885 1 26890
= 135 1
= 25789 1
spec 14 5 22790
subst 26893 13 8 26894 2512
subst 26892 42 8 26895 25825
mp 36 26891 26896
intro 26897
gen 26898
gen 26899
gen 26900
mp 47 26883 26901
intro 26902
+ 17 193
= 26904 25505
imp 26905 37
imp 38 26906
all 26907
= 11414 22794
imp 26909 104
ind 38
subst 26450 22794 1 22798 2512
subst 11089 11414 1 26912 25748
intro 26913
mp 26910 26911 26914
= 25784 9
inj 25 8
law 26917
+ 112 6
= 26919 1
subst 26920 25505 9 25523 2512
= 1 26919
addS 17 1
law 26923
refl 26904
law 26925
subst 26922 26904 25784 26924 26926
subst 25787 26904 9 26921 26927
mp 26916 26918 26928
mp 36 2512 26929
intro 26930
intro 26931
gen 26932
mp 26908 26915 26933
gen 26934
gen 26935
mp 41 26903 26936
intro 26937
+ 112 18
= 26939 1
+ 12006 5
= 26941 1
+ 20346 1
+ 17 112
+ 26944 1
= 26945 21016
spec 2973 17 2974
spec 26946 1 26947
= 26941 13
spec 7632 5 7633
refl 19
law 26951
subst 26949 18 20346 26950 26952
subst 26942 26943 31 26948 26953
= 1 26941
+ 12006 1
= 26956 21015
spec 8386 5 8387
spec 26957 1 26958
subst 26955 19 20 26959 26952
subst 26940 19 31 26954 26960
gen 26961
gen 26962
gen 26963
mp 35 26938 26964
intro 26965
+ 17 13
+ 135 17
= 1 26968
spec 8386 1 8387
spec 2972 5 26970
refl 26
law 26972
subst 26969 26 26967 26971 26973
= 26939 113
refl 20
law 26976
subst 26975 8 13 20567 26977
subst 26940 26967 26 26974 26978
subst 26942 20 26 26979 26959
gen 26980
gen 26981
gen 26982
mp 30 26966 26983
intro 26984
+ 18 193
+ 17 25505
= 26986 26987
imp 21 26988
all 26989
+ 8 0
+ 5 22794
= 26991 26992
ind 21
+ 18 0
= 26995 1
= 18 25
= 1 11414
refl 22794
law 26999
subst 26998 22794 1 22798 27000
subst 26997 1 22794 27001 11259
add0 8
law 27003
subst 26996 8 26992 27002 27004
mp 26993 26994 27005
+ 12006 6
= 27007 1
s 19
s 26941
= 27010 1
s 20
s 26939
= 27013 1
+ 17 9
+ 112 25518
= 27016 113
refl 27015
law 27018
subst 27017 9 25505 25526 27019
= 1 27016
addS 17 8
law 27022
subst 27021 27015 27012 27023 27019
subst 27014 27015 26987 27020 27024
= 27010 193
refl 27009
law 27027
subst 27026 19 20 2512 27028
subst 27011 27012 26987 27025 27029
addS 18 1
law 27031
subst 27008 27009 26987 27030 27032
intro 27033
gen 27034
mp 26990 27006 27035
gen 27036
gen 27037
mp 24 26985 27038
intro 27039
= 25505 22740
imp 14 27041
all 27042
= 22794 2
ind 14
= 1 16391
refl 2
law 27047
subst 27046 2 1 26470 27048
subst 26448 1 2 27049 22798
mp 27044 27045 27050
s 13
= 1 22743
spec 11 1 2512
spec 10 5 27054
subst 27053 22740 27052 27055 22810
= 25518 193
refl 9
law 27058
subst 27057 8 13 2512 27059
subst 25519 27052 22740 27056 27060
subst 25744 9 22740 27061 25523
intro 27062
gen 27063
mp 27043 27051 27064
gen 27065
mp 16 27040 27066
intro 27067
+ 6 193
s 25505
= 27069 27070
imp 10 27071
all 27072
+ 193 0
= 27074 22795
ind 10
+ 6 0
= 27077 1
subst 25686 1 22794 27001 25708
add0 193
law 27080
subst 27078 193 22795 27079 27081
mp 27075 27076 27082
+ 168 6
= 27084 1
s 7
s 22746
= 27087 1
s 9
s 25518
= 27090 193
refl 27089
law 27092
subst 27091 9 25505 25526 27093
= 27087 193
refl 27086
law 27096
subst 27095 7 9 2512 27097
subst 27088 27089 27070 27094 27098
addS 6 1
law 27100
subst 27085 27086 27070 27099 27101
intro 27102
gen 27103
mp 27073 27083 27104
gen 27105
mp 12 27068 27106
intro 27107
+ 0 193
= 27109 193
imp 3 27110
all 27111
+ 0 0
= 27113 0
ind 3
mp 27114 27115 11324
+ 0 6
= 27117 1
s 2
s 16391
= 27120 193
refl 27119
law 27122
subst 27121 2 1 2512 27123
addS 0 1
law 27125
subst 27118 27119 193 27124 27126
intro 27127
gen 27128
mp 27112 27116 27129
mp 4 27108 27130"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((n0 + (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n3) = (n0 + (Nat.succ 0)))) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (((n0 + (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n2))))))) :=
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
