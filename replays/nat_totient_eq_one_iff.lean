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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 58
all 132
imp 58 8
s 1
= 2 135
imp 134 136
imp 133 137
imp 137 133
imp 139 8
imp 138 140
imp 141 8
all 142"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
+ 51 1
* 51 5
s 258
= 257 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 0
= 17 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
= 184 0
imp 273 89
all 274
imp 275 89
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 142 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n6
= 59 292
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
= 1 51
imp 300 301
imp 296 302
all 303
s 6
+ 305 1
s 183
* 307 127
s 308
= 306 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 6
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 304 322
imp 304 89
= 7 309
imp 325 89
all 326
imp 327 89
+ 314 5
= 142 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 328 334
imp 335 89
imp 324 336
imp 337 89
imp 323 338
imp 339 89
imp 291 340
imp 276 341
all 342
all 343
imp 272 89
imp 344 345
imp 346 89
imp 347 89
imp 272 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
= 257 6
imp 358 89
all 359
imp 360 89
all 361
= 257 17
imp 363 89
all 364
imp 365 89
= 257 5
imp 367 89
all 368
imp 369 89
= 257 69
imp 371 89
all 372
imp 373 89
imp 370 374
imp 366 375
all 376
all 377
* 127 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 69
imp 384 89
all 385
imp 386 89
imp 383 387
all 388
all 389
all 390
imp 188 123
all 392
all 393
= 25 69
imp 395 89
all 396
imp 397 89
imp 370 398
all 399
all 400
= 8 127
imp 402 89
all 403
imp 404 89
= 59 17
imp 406 89
all 407
imp 408 89
imp 405 409
imp 370 410
all 411
imp 136 89
imp 412 413
imp 414 89
imp 415 89
imp 370 416
imp 417 89
imp 418 89
all 419
imp 420 89
all 421
all 422
s 127
= 7 424
imp 425 89
all 426
imp 427 89
* 424 1
+ 429 5
= 430 17
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
* 278 1
+ 443 5
= 444 142
imp 445 89
all 446
imp 447 89
imp 448 89
imp 282 449
imp 450 89
imp 451 291
all 452
all 453
all 454
all 455
imp 291 89
all 457
imp 458 89
all 459
all 460
all 461
imp 370 212
all 463
* 5 5
* 5 465
s 466
= 58 467
imp 468 89
all 469
imp 470 89
imp 370 471
all 472
* 127 17
* 474 59
* 163 70
= 475 476
all 477
all 478
all 479
all 480
= 257 142
imp 482 89
all 483
imp 484 89
= 8 142
imp 486 89
all 487
imp 488 89
v n5
= 59 490
imp 491 89
all 492
imp 493 89
imp 489 494
imp 370 495
all 496
= 25 127
imp 498 89
all 499
imp 500 89
* 183 490
s 502
* 503 5
* 424 490
s 505
* 506 1
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 249 515
imp 501 516
imp 497 517
imp 485 518
all 519
all 520
all 521
all 522
s 70
* 5 524
+ 525 1
* 17 526
s 527
s 69
* 529 524
= 528 530
all 531
all 532
all 533
imp 219 300
imp 370 535
all 536
= 7 127
imp 538 89
all 539
imp 540 89
* 6 142
s 542
* 543 1
* 424 142
s 545
* 546 17
s 547
= 544 548
imp 549 89
all 550
imp 551 89
imp 541 552
all 553
imp 554 89
all 555
imp 556 89
imp 537 557
imp 366 558
all 559
all 560
s 429
+ 474 5
* 562 563
+ 17 564
* 1 563
+ 566 17
* 567 424
+ 568 5
= 565 569
all 570
all 571
all 572
all 573
= 184 546
imp 575 89
all 576
imp 577 89
* 1 546
+ 579 17
= 490 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
* 546 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 490 5
= 593 580
imp 594 89
all 595
imp 596 89
imp 597 89
imp 578 598
imp 599 89
imp 592 600
imp 587 601
all 602
all 603
all 604
all 605
all 606
= 257 127
imp 608 89
all 609
imp 610 89
= 59 142
imp 612 89
all 613
imp 614 89
imp 405 615
imp 370 616
all 617
= 5 580
imp 619 89
all 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
= 184 490
imp 626 89
all 627
imp 628 89
* 183 292
s 630
= 7 631
imp 632 89
all 633
imp 634 89
v n7
* 1 631
+ 637 5
= 636 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 635 643
imp 644 89
= 127 638
imp 646 89
all 647
imp 648 89
imp 649 89
imp 635 650
imp 651 89
imp 645 652
imp 629 653
all 654
all 655
imp 656 89
imp 625 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 405 662
imp 618 663
imp 611 664
all 665
all 666
all 667
all 668
imp 291 489
all 670
all 671
all 672
all 673
s 142
+ 675 1
s 490
= 676 677
imp 678 89
all 679
imp 680 89
* 675 5
+ 682 127
= 683 490
* 675 1
+ 685 17
= 686 490
imp 687 219
imp 684 688
imp 681 689
all 690
all 691
all 692
all 693
all 694
all 695
= 184 424
imp 697 89
all 698
imp 699 89
+ 429 17
= 701 142
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
= 430 142
imp 709 89
all 710
imp 711 89
imp 712 89
imp 428 713
imp 714 89
imp 715 119
imp 708 716
all 717
all 718
all 719
all 720
imp 291 451
all 722
all 723
all 724
all 725
= 7 546
imp 727 89
all 728
imp 729 89
+ 579 5
= 490 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 738 119
imp 587 739
all 740
all 741
all 742
all 743
all 744
= 143 5
imp 746 89
all 747
imp 748 89
* 183 142
s 750
= 7 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 5
= 127 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
imp 645 764
imp 629 765
all 766
all 767
imp 768 89
all 769
imp 770 89
imp 749 771
imp 412 772
imp 370 773
all 774
all 775
all 776
all 777
+ 424 1
s 682
= 779 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 127
= 17 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
= 184 292
imp 794 89
all 795
imp 796 89
* 183 636
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n8
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
imp 813 291
imp 797 814
all 815
all 816
imp 817 89
imp 793 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
all 826
all 827
all 828
all 829
* 183 804
s 831
= 7 832
imp 833 89
all 834
imp 835 89
v n9
* 1 832
+ 838 5
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 836 844
imp 845 89
imp 846 645
imp 629 847
all 848
all 849
= 184 127
imp 851 89
all 852
imp 853 89
= 490 757
imp 855 89
all 856
imp 857 89
imp 858 89
imp 755 859
imp 860 89
imp 861 645
imp 854 862
imp 850 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
= 59 804
imp 872 89
all 873
imp 874 89
imp 875 302
all 876
imp 877 322
imp 877 89
imp 879 336
imp 880 89
imp 878 881
imp 882 89
imp 291 883
imp 797 884
all 885
all 886
imp 793 89
imp 887 888
imp 889 89
imp 890 89
imp 272 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 615 302
all 900
imp 901 89
s 292
= 184 903
imp 904 89
all 905
imp 906 89
imp 907 884
all 908
all 909
s 675
* 911 5
s 912
= 779 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 127
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 910 927
imp 928 89
imp 929 89
imp 272 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 902 938
imp 899 939
all 940
all 941
all 942
s 424
+ 944 1
= 945 913
imp 946 89
all 947
imp 948 89
+ 918 424
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 910 958
imp 959 89
imp 960 89
imp 272 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 901 969
imp 899 970
all 971
all 972
all 973
imp 899 89
all 975
imp 976 89
all 977
all 978
+ 69 1
= 980 127
imp 981 89
imp 541 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 370 990
all 991
all 992
= 17 0
= 5 0
imp 994 995
= 7 142
imp 997 89
all 998
imp 999 89
+ 474 1
= 1001 142
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 611 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 984 1012
all 1013
all 1014
all 1015
all 1016
imp 995 206
imp 366 987
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
= 1 127
imp 994 1028
+ 379 5
= 1030 142
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 541 1035
imp 1036 89
imp 611 1037
imp 1038 89
imp 1029 1039
imp 1040 89
imp 984 1041
all 1042
all 1043
all 1044
all 1045
= 1 17
imp 995 1047
+ 70 5
= 1049 127
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 249 1054
imp 1055 89
imp 366 1056
imp 1057 89
imp 1048 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
all 1063
all 1064
s 51
= 1066 0
= 1 5
imp 1067 1068
= 257 1066
imp 1070 89
all 1071
imp 1072 89
= 7 1066
imp 1074 89
all 1075
imp 1076 89
* 1066 1
+ 1078 5
= 1079 17
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1069 1088
imp 1089 89
imp 207 301
imp 1090 1091
all 1092
all 1093
+ 1 1
= 5 1095
imp 1096 89
all 1097
imp 1098 89
= 1078 5
imp 1100 89
all 1101
imp 1102 89
imp 1099 1103
imp 1103 1099
imp 1105 89
imp 1104 1106
imp 1107 89
all 1108
imp 231 89
all 1110
imp 1111 89
imp 1112 206
all 1113
= 379 18
imp 1115 89
all 1116
imp 1117 89
= 379 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 383 1123
all 1124
all 1125
all 1126
imp 1118 383
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 163
+ 0 379
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
= 70 5
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
all 1146
all 1147
* 142 5
+ 127 1149
* 142 1
+ 17 1151
= 1150 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
+ 17 1149
+ 127 1151
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1159 1168
all 1169
all 1170
all 1171
= 779 490
imp 1173 89
all 1174
imp 1175 89
* 142 127
+ 1177 17
= 1178 490
imp 1179 89
imp 1176 1180
imp 1181 89
= 7 490
imp 1183 89
all 1184
imp 1185 89
+ 1149 1
= 1187 490
imp 1188 89
imp 1186 1189
imp 1190 89
= 127 5
= 17 1
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1191 1196
imp 1182 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
imp 1041 984
imp 1012 1205
imp 611 1206
all 1207
all 1208
all 1209
all 1210
imp 1041 981
imp 1012 1212
all 1213
all 1214
all 1215
all 1216
+ 142 379
= 1133 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1060 1225
all 1226
all 1227
all 1228
imp 207 123
imp 1145 1230
all 1231
all 1232
+ 17 142
* 490 5
+ 1234 1235
+ 17 127
* 490 1
+ 1237 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 142 1235
+ 127 1238
= 1247 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1246 1255
all 1256
all 1257
all 1258
all 1259
imp 1255 1246
all 1261
all 1262
all 1263
all 1264
imp 1145 1141
all 1266
all 1267
+ 127 17
+ 1269 1151
= 1150 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 1122
imp 1122 1277
imp 1279 89
imp 1278 1280
imp 1281 89
all 1282
all 1283
all 1284
+ 1237 1
= 1286 5
imp 1287 89
all 1288
imp 1289 89
imp 201 1290
imp 1159 1291
all 1292
all 1293
all 1294
+ 5 127
= 184 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 123
imp 1159 1301
all 1302
all 1303
all 1304
imp 541 119
imp 854 1306
imp 1159 1307
all 1308
all 1309
all 1310
+ 127 1235
+ 17 1238
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1247 1313
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1320 1327
imp 1255 1328
all 1329
all 1330
all 1331
all 1332
+ 17 379
= 1133 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
all 1341
all 1342
* 0 5
+ 127 1344
+ 17 48
= 1345 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 119
imp 119 1353
imp 1355 89
imp 1354 1356
imp 1357 89
all 1358
all 1359
= 142 0
= 5 127
imp 1361 1362
= 257 490
imp 1364 89
all 1365
imp 1366 89
+ 1238 17
= 1368 142
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 629 1373
imp 1374 89
imp 1367 1375
imp 1376 89
imp 1363 1377
imp 1378 89
imp 1361 1047
+ 1238 5
= 1381 127
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1186 1386
imp 1387 89
imp 1367 1388
imp 1389 89
imp 1380 1390
imp 1391 89
* 292 5
+ 490 1393
* 292 1
+ 142 1395
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 119
imp 119 1403
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1392 1408
imp 1379 1409
all 1410
all 1411
all 1412
all 1413
all 1414
imp 994 1362
+ 379 17
= 1417 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 854 1422
imp 1423 89
imp 611 1424
imp 1425 89
imp 1416 1426
imp 1427 89
imp 1041 119
imp 1428 1429
all 1430
all 1431
all 1432
all 1433
= 1049 0
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 249 1439
imp 1440 89
imp 366 1441
imp 1442 89
imp 1018 1443
imp 1444 89
imp 1445 206
all 1446
all 1447
= 70 127
imp 1449 89
all 1450
imp 1451 89
imp 206 1452
imp 1452 206
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1060 1457
all 1458
all 1459
all 1460
+ 142 69
+ 127 70
= 1462 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 995 1028
= 1049 142
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 249 1476
imp 1477 89
imp 366 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 1047
all 1483
imp 201 1484
imp 1470 1485
all 1486
all 1487
all 1488
imp 1090 206
all 1490
imp 1099 1491
imp 1491 1099
imp 1493 89
imp 1492 1494
imp 1495 89
all 1496
imp 1099 89
imp 1090 301
all 1499
imp 1498 1500
imp 1500 1498
imp 1502 89
imp 1501 1503
imp 1504 89
all 1505
* 1066 5
+ 1507 51
= 1078 1508
imp 1509 89
all 1510
all 1511
imp 1511 89
imp 1513 89
all 1514
= 1508 1095
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
+ 1078 51
= 5 1522
imp 1523 89
all 1524
imp 1525 89
imp 1498 1526
imp 1526 1498
imp 1528 89
imp 1527 1529
imp 1530 89
all 1531
+ 1066 1
= 1533 5
imp 1534 89
all 1535
imp 1536 89
imp 301 89
imp 1538 1068
imp 409 1539
all 1540
imp 1541 89
imp 1537 1542
imp 1543 89
imp 1544 89
imp 1068 89
imp 1546 89
imp 1538 1547
imp 1548 89
imp 1549 89
imp 409 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1545 1555
imp 1537 1556
all 1557
= 48 5
imp 1559 89
all 1560
imp 1561 89
imp 1562 206
all 1563
imp 995 89
imp 207 1565
imp 1145 1566
all 1567
all 1568
imp 249 89
imp 1537 1570
imp 1571 89
imp 1572 89
imp 409 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1545 1578
imp 1537 1579
all 1580
imp 1145 1122
imp 383 1582
all 1583
all 1584
all 1585
* 0 0
+ 1587 1
= 1588 0
imp 1589 89
all 1590
imp 1591 89
* 51 51
= 257 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
s 465
+ 1601 1
* 6 6
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
all 1607
+ 465 1
= 1609 465
imp 1610 89
all 1611
imp 1612 89
imp 1607 89
imp 1613 1614
imp 1615 89
all 1616
= 1609 17
imp 1618 89
all 1619
imp 1620 89
= 184 1603
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1621 1626
imp 1627 89
= 1609 424
imp 1629 89
all 1630
imp 1631 89
= 945 1603
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1632 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1628 1642
all 1643
all 1644
imp 1628 89
all 1646
imp 1647 89
all 1648
= 5 51
imp 1650 89
imp 202 1545
imp 1651 1652
imp 1145 1653
all 1654
all 1655
= 1533 17
imp 1657 89
all 1658
imp 1659 89
imp 201 1545
imp 1660 1661
imp 1145 1662
all 1663
all 1664
= 676 127
imp 1666 89
all 1667
imp 1668 89
s 161
+ 1670 1
= 1671 163
imp 1672 89
all 1673
imp 1674 89
imp 123 1675
imp 366 1676
imp 1669 1677
all 1678
all 1679
all 1680
all 1681
= 7 465
imp 1683 89
all 1684
imp 1685 89
imp 1537 1686
all 1687
imp 1628 249
imp 1660 1689
all 1690
all 1691
all 1689
imp 1537 1693
all 1694
* 17 17
+ 1696 1
= 1697 127
imp 1698 89
all 1699
imp 1700 89
= 1609 127
imp 1702 89
all 1703
imp 1704 89
= 779 1603
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1705 1710
imp 1711 89
imp 1712 123
imp 1701 1713
all 1714
all 1715
all 1716
all 1713
imp 409 89
imp 1718 1719
imp 1537 1720
all 1721
imp 1722 89
imp 1537 1723
imp 1724 89
imp 1544 1725
imp 1725 1544
imp 1727 89
imp 1726 1728
imp 1729 89
all 1730
imp 300 89
imp 219 1732
imp 1537 1733
all 1734
imp 1538 1047
imp 300 1736
all 1737
imp 1738 89
imp 1660 1739
imp 1740 89
imp 1735 1741
imp 1625 1742
imp 1660 1743
all 1744
all 1745
= 1533 1066
imp 1747 89
all 1748
imp 1749 89
= 59 1066
imp 1751 89
all 1752
imp 1753 89
= 1 1066
imp 1538 1755
imp 1754 1756
all 1757
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1544 1719
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1538 1766
all 1767
imp 1103 89
imp 1526 1769
all 1770
= 17 1522
imp 1772 89
all 1773
imp 1774 89
imp 1145 1775
imp 1526 1776
all 1777
all 1778
imp 1755 89
imp 1780 1526
imp 1544 1781
all 1782
s 1066
+ 1784 1
= 1785 5
imp 1786 89
all 1787
imp 1788 89
s 1784
* 1790 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1526 89
imp 409 1797
imp 1798 89
imp 1799 89
imp 1544 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1796 1805
imp 1789 1806
all 1807
imp 501 216
imp 132 206
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
+ 127 1507
+ 17 1078
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 17 1095
imp 1828 89
all 1829
imp 1830 89
imp 1831 1099
imp 1099 1831
imp 1833 89
imp 1832 1834
imp 1835 89
imp 1827 1836
imp 1836 1827
imp 1838 89
imp 1837 1839
imp 1840 89
all 1841
all 1842
= 1151 5
imp 1844 89
all 1845
imp 1846 89
imp 1255 1847
imp 1847 1255
imp 1849 89
imp 1848 1850
imp 1851 89
imp 120 1852
all 1853
all 1854
all 1855
all 1856
imp 1813 1099
all 1858
imp 1859 1836
imp 1836 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 219 1864
all 1865
all 1866
imp 1797 1099
imp 1099 1797
imp 1869 89
imp 1868 1870
imp 1871 89
all 1872
imp 1775 1526
imp 1526 1775
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1859 1878
imp 1878 1859
imp 1880 89
imp 1879 1881
imp 1882 89
imp 219 1883
all 1884
all 1885
imp 1526 1859
imp 1775 1887
all 1888
all 1889
imp 366 367
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 1099
all 1900
imp 1780 1901
imp 1544 1902
all 1903
= 5 1066
imp 1905 89
imp 1145 1906
imp 1526 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1741 1915
all 1916
all 1917
= 59 636
imp 1919 89
all 1920
imp 1921 89
imp 1922 302
all 1923
imp 1924 322
imp 1924 89
imp 1926 336
imp 1927 89
imp 1925 1928
imp 1929 89
imp 291 1930
imp 276 1931
all 1932
all 1933
= 779 259
imp 1935 89
all 1936
imp 1937 89
+ 264 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 272 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 206
all 1959
all 1960
= 184 636
imp 1962 89
all 1963
imp 1964 89
= 59 837
imp 1966 89
all 1967
imp 1968 89
imp 1969 302
all 1970
imp 1971 322
imp 1971 89
imp 1973 336
imp 1974 89
imp 1972 1975
imp 1976 89
imp 291 1977
imp 1965 1978
all 1979
all 1980
* 677 5
s 1982
= 779 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 272 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 615 301
imp 494 2009
all 2010
imp 2011 209
imp 2011 89
imp 2013 119
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 2008 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 938 2023
all 2024
all 2025
all 2026
= 676 1983
imp 2028 89
all 2029
imp 2030 89
+ 1988 142
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1981 2040
imp 2041 89
imp 2042 89
imp 272 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2008 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
s 636
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 677
* 2066 5
s 2067
= 779 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 272 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1068
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 409 301
imp 300 2106
all 2107
imp 615 2106
all 2109
imp 2108 2110
imp 383 2111
all 2112
all 2113
all 2114
imp 409 302
all 2116
imp 2108 2117
all 2118
all 2119
imp 409 409
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 300 409
imp 615 2131
all 2132
imp 2133 89
imp 409 2134
imp 2135 89
imp 2136 89
imp 300 2137
imp 2138 89
imp 615 409
imp 300 2140
all 2141
imp 2142 89
imp 300 2143
imp 2144 89
imp 2145 89
imp 409 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1151 127
imp 2153 89
all 2154
imp 2155 89
imp 1159 1320
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 494 409
imp 615 2163
all 2164
imp 2165 89
imp 615 2166
imp 2167 89
imp 2168 89
imp 300 2169
imp 2170 89
imp 300 2163
all 2172
imp 2173 89
imp 615 2174
imp 2175 89
imp 2176 89
imp 409 2177
imp 2178 89
imp 2171 2179
imp 1255 2180
all 2181
all 2182
all 2183
all 2184
= 127 0
= 5 17
imp 2186 2187
= 184 142
imp 2189 89
all 2190
imp 2191 89
+ 1151 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 485 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 494 2140
all 2205
imp 2206 89
imp 300 2207
imp 2208 89
imp 2209 89
imp 615 2210
imp 2211 89
imp 2179 2212
imp 2204 2213
all 2214
all 2215
all 2216
all 2217
imp 2139 89
all 2219
imp 2220 89
imp 501 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 474 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1145 2232
all 2233
all 2234
all 2235
imp 994 89
imp 2232 1145
imp 2237 2238
all 2239
all 2240
all 2241
= 379 490
imp 2243 89
all 2244
imp 2245 89
= 379 142
imp 2247 89
all 2248
imp 2249 89
imp 494 615
imp 296 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 490
= 59 2260
imp 2261 89
all 2262
imp 2263 89
* 17 142
= 59 2265
imp 2266 89
all 2267
imp 2268 89
* 17 127
= 59 2270
imp 2271 89
all 2272
imp 2273 89
imp 2269 2274
imp 2264 2275
imp 2259 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 119 1145
all 2283
all 2284
= 55 17
imp 2286 89
all 2287
imp 2288 89
= 59 51
imp 2290 89
all 2291
imp 2292 89
imp 409 2293
imp 300 2294
all 2295
imp 2296 89
imp 97 2297
imp 2298 89
imp 2299 89
imp 2289 2300
imp 2301 89
imp 2108 2302
all 2303
all 2304
= 59 474
imp 2306 89
all 2307
imp 2308 89
imp 2309 300
imp 300 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 409 2009
all 2319
imp 2309 409
imp 409 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1177
imp 2330 89
all 2331
imp 2332 89
imp 2333 2106
all 2334
imp 2108 89
imp 2110 2336
imp 2337 89
imp 2335 2338
imp 2338 2335
imp 2340 89
imp 2339 2341
imp 2342 89
all 2343
all 2344
all 2345
= 1533 127
imp 2347 89
all 2348
imp 2349 89
imp 1538 1028
imp 615 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 383 89
* 837 636
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 837
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 302
all 2369
imp 2370 322
imp 2370 89
imp 2372 336
imp 2373 89
imp 2371 2374
imp 2375 89
imp 291 2376
imp 2362 2377
all 2378
all 2379
* 636 490
s 2381
* 2382 5
s 2383
= 676 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 142
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 272 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2362 1978
all 2410
all 2411
+ 142 127
s 2413
+ 2414 1
= 2415 2384
imp 2416 89
all 2417
imp 2418 89
+ 2389 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 272 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2008 2439
imp 2409 2440
all 2441
all 2442
s 2358
= 184 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 2377
all 2449
all 2450
s 2382
* 2452 5
s 2453
= 676 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2451 2468
imp 2469 89
imp 2470 89
imp 272 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2448 1978
all 2480
all 2481
= 2415 2454
imp 2483 89
all 2484
imp 2485 89
+ 2459 2413
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2482 2495
imp 2496 89
imp 2497 89
imp 272 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2093 2506
imp 2479 2507
all 2508
all 2509
imp 2443 2510
imp 2357 2511
imp 2356 2512
all 2513
all 2514
all 2515
imp 494 302
all 2517
= 184 804
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 302
all 2529
imp 2530 322
imp 2530 89
imp 2532 336
imp 2533 89
imp 2531 2534
imp 2535 89
imp 291 2536
imp 2522 2537
all 2538
all 2539
* 903 5
s 2541
= 676 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 272 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 59 2363
imp 2568 89
all 2569
imp 2570 89
imp 2571 302
all 2572
imp 2573 322
imp 2573 89
imp 2575 336
imp 2576 89
imp 2574 2577
imp 2578 89
imp 291 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 272 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2522 2580
all 2595
all 2596
= 2415 2542
imp 2598 89
all 2599
imp 2600 89
+ 2547 2413
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 272 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2594 2621
imp 2567 2622
all 2623
all 2624
s 804
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 903
* 2634 5
s 2635
= 676 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 142
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 272 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2630 2580
all 2662
all 2663
= 2415 2636
imp 2665 89
all 2666
imp 2667 89
+ 2641 2413
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2679 89
imp 272 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2594 2688
imp 2661 2689
all 2690
all 2691
imp 2625 2692
imp 2518 2693
all 2694
all 2695
all 2696
all 2697
* 2363 804
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 804 292
+ 2708 677
s 2709
* 2710 5
s 2711
= 676 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 142
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2707 2726
imp 2727 89
imp 2728 89
imp 272 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 779 2636
imp 2738 89
all 2739
imp 2740 89
+ 2641 127
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2664 2750
imp 2751 89
imp 2752 89
imp 272 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2704 2580
all 2762
all 2763
= 2415 2712
imp 2765 89
all 2766
imp 2767 89
+ 2717 2413
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 272 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2761 2788
imp 2737 2789
all 2790
all 2791
imp 1000 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1145 89
all 2443
imp 2801 2802
imp 1741 2803
all 2804
all 2805
imp 1122 1118
imp 383 2807
all 2808
all 2809
all 2810
= 59 1269
imp 2812 89
all 2813
imp 2814 89
imp 2815 301
imp 300 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 797 1931
all 2826
all 2827
imp 2828 888
imp 2829 89
imp 2830 89
imp 272 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 797 1978
all 2840
all 2841
imp 2842 888
imp 2843 89
imp 2844 89
imp 272 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 804 292
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 490 127
s 2862
+ 2863 1
+ 292 142
s 2865
* 2866 5
s 2867
= 2864 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2862
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2861 2882
imp 2883 89
imp 2884 89
imp 272 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2853 2893
all 2894
all 2895
imp 2839 2896
all 2897
all 2898
* 490 636
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 884
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 490
s 2911
* 2912 5
s 2913
= 2910 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2908
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2930 89
imp 272 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
all 2939
imp 2839 2940
all 2941
all 2942
= 1533 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1538 2948
imp 494 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 884
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 272 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 804 636
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 837 804
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 302
all 2980
imp 2981 322
imp 2981 89
imp 2983 336
imp 2984 89
imp 2982 2985
imp 2986 89
imp 291 2987
imp 2974 2988
all 2989
all 2990
* 292 490
s 2992
* 2993 5
s 2994
= 779 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 127
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2991 3009
imp 3010 89
imp 3011 89
imp 272 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 13 163
imp 3020 3021
imp 2969 3022
imp 2955 3023
imp 2954 3024
all 3025
all 3026
all 3027
all 3028
= 208 127
= 2910 2995
imp 3031 89
all 3032
imp 3033 89
+ 3000 2908
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2991 3043
imp 3044 89
imp 3045 89
imp 272 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 3054
imp 2969 3055
imp 2955 3056
imp 2954 3057
all 3058
all 3059
all 3060
all 3061
imp 797 2988
all 3063
all 3064
imp 3065 888
imp 3066 89
imp 3067 89
imp 272 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 899 3076
all 3077
all 3078
imp 1145 3079
all 3080
all 3081
imp 102 302
all 3083
imp 3084 322
imp 3084 89
imp 3086 336
imp 3087 89
imp 3085 3088
imp 3089 89
imp 291 3090
imp 276 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 272 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1145
imp 2969 3108
all 3109
all 3110
all 3111
all 3112
imp 2522 1978
all 3114
all 3115
imp 3116 2556
imp 3117 89
imp 3118 89
imp 272 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2958 1997
imp 3128 89
imp 3129 89
imp 272 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1145
imp 3127 3139
all 3140
all 3141
imp 1145 3142
all 3143
all 3144
imp 409 119
imp 1145 3146
all 3147
all 3148
imp 2293 301
all 3150
imp 2293 89
imp 1544 3152
all 3153
imp 2293 2106
all 3155
imp 89 89
imp 3156 3157
imp 3157 3156
imp 3159 89
imp 3158 3160
imp 3161 89
all 3162
imp 409 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 1099
all 3172
imp 1789 3173
all 3174
= 0 1522
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 1066
imp 3181 89
all 3182
imp 3183 89
imp 1754 302
all 3185
imp 3186 322
imp 3186 89
imp 3188 336
imp 3189 89
imp 3187 3190
imp 3191 89
imp 291 3192
imp 3184 3193
all 3194
all 3195
* 1784 5
s 3197
= 779 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3196 3212
imp 3213 89
imp 3214 89
imp 272 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 301
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 302
all 3230
imp 3231 322
imp 3231 89
imp 3233 336
imp 3234 89
imp 3232 3235
imp 3236 89
imp 291 3237
imp 3229 3238
all 3239
all 3240
s 1507
= 779 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3241 3256
imp 3257 89
imp 3258 89
imp 272 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 301
all 3268
imp 1651 1905
imp 2839 301
imp 3270 3271
all 3272
all 3273
imp 2839 1526
all 3275
imp 3276 1756
imp 1756 3276
imp 3278 89
imp 3277 3279
imp 3280 89
all 3281
all 3271
imp 1756 3283
imp 3283 1756
hyp
spec 3281 1 3286
mp 3277 3286 3286
intro 3288
intro 3289
mp 3280 3287 3290
intro 3291
dne 3292
imp 3138 301
spec 3294 1 3286
mp 2839 3295 3286
refl 1
law 3297
subst 1068 1 51 3296 3298
* 1066 0
+ 3300 51
= 51 3301
= 51 1522
imp 3303 89
spec 3304 0 3286
= 1 3301
= 3301 1
+ 0 51
spec 3 51 3286
+ 1 51
= 3301 3310
= 3300 1
+ 51 51
* 3313 0
mul0 3313
law 3315
* 1 0
= 3300 3317
= 1 3313
= 3313 1
+ 51 0
s 3321
= 3322 208
add0 51
law 3324
refl 3322
law 3326
subst 3323 3321 51 3325 3327
addS 51 0
law 3329
subst 3320 3322 1066 3328 3330
refl 3313
law 3332
subst 3319 3313 1066 3331 3333
refl 3300
law 3335
subst 3318 1066 3313 3334 3336
subst 3312 3314 0 3316 3337
refl 3301
law 3339
subst 3311 3300 0 3338 3340
subst 3307 3308 51 3309 3341
subst 3306 3301 51 3342 3340
mp 3302 3305 3343
intro 3344
subst 1526 51 1 3299 3345
intro 3346
gen 3347
mp 3276 3293 3348
intro 3349
mp 3285 3286 3350
= 17 51
imp 3352 89
= 17 1066
imp 3353 3354
imp 3355 3294
spec 3273 5 3286
spec 3356 1 3357
mp 3270 3358 3286
mp 2839 3359 3286
intro 3360
gen 3361
intro 3362
mp 3284 3351 3363
intro 3364
gen 3365
intro 3366
= 8 1066
imp 3368 89
all 3369
imp 3370 89
spec 229 1 3286
spec 228 1066 3372
imp 1789 89
imp 3374 3371
spec 255 1066 3286
spec 3375 1 3376
imp 2839 89
all 3378
spec 978 1 3286
spec 977 1 3380
spec 1531 1 3286
mp 1528 3286 3286
intro 3383
intro 3384
mp 1530 3382 3385
intro 3386
dne 3387
imp 3138 1526
spec 3389 1 3286
mp 2839 3390 3286
mp 1526 3388 3391
imp 3138 1099
= 1785 17
imp 3394 89
all 3395
imp 3396 89
spec 3174 5 3286
mp 3397 3398 3286
spec 3393 1 3399
mp 2839 3400 3286
mp 1099 3392 3401
mp 89 3286 3402
intro 3403
gen 3404
mp 3379 3381 3405
intro 3406
dne 3407
intro 3408
mp 3374 3377 3409
mp 3371 3373 3410
= 51 1
imp 3412 89
imp 3413 1537
imp 370 3414
spec 225 51 3286
spec 3415 1 3416
= 0 1
imp 3418 89
imp 3419 370
imp 112 3420
spec 225 0 3286
spec 3421 1 3422
spec 112 1 3286
mp 112 3423 3424
imp 629 341
all 3426
all 3427
* 424 5
s 3429
= 257 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 0
= 17 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
imp 3443 89
imp 3428 3444
imp 3445 89
imp 3446 89
imp 272 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
spec 3275 0 3286
subst 1068 1 0 3286 3298
spec 356 0 3286
subst 3455 0 1 3457 3458
mp 3455 3456 3459
mp 3179 3286 3460
intro 3461
refl 0
law 3463
subst 206 0 1 3286 3464
mp 206 3462 3465
intro 3466
mp 3419 3425 3467
mp 370 3417 3468
refl 51
law 3470
subst 301 51 1 3286 3471
mp 301 3286 3472
intro 3473
mp 3413 3469 3474
mp 1537 3411 3475
intro 3476
intro 3477
mp 3277 3286 3478
subst 1068 1 51 3360 3298
subst 1526 51 1 3480 3345
intro 3481
gen 3482
intro 3483
mp 3278 3479 3484
intro 3485
gen 3486
mp 3282 3367 3487
intro 3488
spec 3224 1 3286
= 676 3430
imp 3491 89
all 3492
imp 3493 89
+ 3435 142
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 3502 89
imp 3428 3503
imp 3504 89
imp 3505 89
imp 272 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
mp 1651 3286 3286
subst 3514 5 1066 3515 3286
mp 3223 3490 3516
mp 301 3286 3517
intro 3518
spec 3268 1 3286
subst 3514 5 51 3286 3286
mp 3267 3520 3521
mp 301 3286 3522
intro 3523
mp 1651 3519 3524
intro 3525
dne 3526
intro 3527
intro 3528
gen 3529
gen 3530
mp 3274 3489 3531
intro 3532
= 1533 3242
imp 3534 89
all 3535
imp 3536 89
+ 3247 51
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 89
imp 3241 3546
imp 3547 89
imp 3548 89
imp 272 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
= 676 3242
imp 3558 89
all 3559
imp 3560 89
+ 3247 142
= 17 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3561 3567
imp 3568 89
imp 3569 89
imp 3241 3570
imp 3571 89
imp 3572 89
imp 272 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3267 119
imp 3581 3582
all 3583
imp 1965 3238
all 3585
all 3586
imp 3587 2040
imp 3588 89
imp 3589 89
imp 272 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3587 1997
imp 3599 89
imp 3600 89
imp 272 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 119
imp 3598 3610
all 3611
all 3612
spec 2056 51 3286
spec 3613 51 3614
spec 3584 1 3615
spec 3583 51 3616
mp 3267 3617 3286
imp 102 301
imp 2293 3619
all 3620
imp 276 3238
all 3622
all 3623
imp 3624 345
imp 3625 89
imp 3626 89
imp 272 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3624 1947
imp 3636 89
imp 3637 89
imp 272 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
= 945 3242
imp 3647 89
all 3648
imp 3649 89
+ 3247 424
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 89
imp 3241 3659
imp 3660 89
imp 3661 89
imp 272 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3621 3670
imp 3646 3671
imp 797 3238
all 3673
all 3674
imp 3675 888
imp 3676 89
imp 3677 89
imp 272 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 907 3238
all 3687
all 3688
imp 3689 958
imp 3690 89
imp 3691 89
imp 272 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3231 3700
imp 3686 3701
all 3702
spec 973 51 3286
spec 3703 0 3704
spec 3672 0 3705
spec 356 51 3286
mp 3635 3706 3707
imp 3621 3157
imp 3157 3621
imp 3710 89
imp 3709 3711
spec 3162 0 3286
mp 3710 3286 3286
intro 3714
intro 3715
mp 3712 3713 3716
intro 3717
dne 3718
intro 3286
mp 3157 3719 3720
mp 3621 3708 3721
mp 3557 3618 3722
intro 3723
gen 3724
mp 3269 3533 3725
intro 3726
= 1533 3198
imp 3728 89
all 3729
imp 3730 89
+ 3203 51
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 3196 3740
imp 3741 89
imp 3742 89
imp 272 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 676 3198
imp 3752 89
all 3753
imp 3754 89
+ 3203 142
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 89
imp 3196 3764
imp 3765 89
imp 3766 89
imp 272 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3223 119
imp 3775 3776
all 3777
imp 1965 3193
all 3779
all 3780
imp 3781 2040
imp 3782 89
imp 3783 89
imp 272 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3781 1997
imp 3793 89
imp 3794 89
imp 272 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 119
imp 3792 3804
all 3805
all 3806
spec 2056 1066 3286
spec 3807 1066 3808
spec 3778 1 3809
spec 3777 51 3810
mp 3223 3811 3286
imp 1754 3150
all 3813
imp 3229 3193
all 3815
all 3816
= 257 3242
imp 3818 89
all 3819
imp 3820 89
+ 3247 0
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3817 3830
imp 3831 89
imp 3832 89
imp 272 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3817 3256
imp 3842 89
imp 3843 89
imp 272 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
= 945 3198
imp 3853 89
all 3854
imp 3855 89
+ 3203 424
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 3864 89
imp 3196 3865
imp 3866 89
imp 3867 89
imp 272 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3814 3876
imp 3852 3877
imp 797 3193
all 3879
all 3880
imp 3881 888
imp 3882 89
imp 3883 89
imp 272 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 907 3193
all 3893
all 3894
imp 3895 958
imp 3896 89
imp 3897 89
imp 272 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3186 3906
imp 3892 3907
all 3908
spec 973 1066 3286
spec 3909 51 3910
spec 3878 0 3911
imp 1754 3619
all 3913
imp 3914 89
imp 276 3193
all 3916
all 3917
imp 3918 345
imp 3919 89
imp 3920 89
imp 272 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3918 1947
imp 3930 89
imp 3931 89
imp 272 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3915 3852
imp 3940 3941
imp 3895 927
imp 3943 89
imp 3944 89
imp 272 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3188 3953
imp 3892 3954
all 3955
spec 942 1066 3286
spec 3956 0 3957
spec 3942 0 3958
spec 356 1066 3286
mp 3929 3959 3960
= 1066 51
= 51 1066
imp 1537 3413
spec 204 51 3286
spec 3964 1066 3965
spec 107 1066 3286
mp 1750 3966 3967
refl 1066
law 3969
subst 1755 1066 51 3286 3970
mp 3963 3968 3971
intro 3972
= 1078 0
imp 3974 89
all 3975
imp 3976 89
= 1078 1066
imp 3978 89
all 3979
imp 3980 89
spec 3913 1066 3286
spec 92 1066 3286
mp 3981 3982 3983
spec 102 1066 3286
mp 3977 3984 3985
mp 3962 3973 3986
intro 3987
mp 3915 3961 3988
mp 3841 3912 3989
imp 3814 3157
imp 3157 3814
imp 3992 89
imp 3991 3993
spec 3170 1066 3286
mp 3992 3286 3286
intro 3996
intro 3997
mp 3994 3995 3998
intro 3999
dne 4000
mp 3157 4001 3720
mp 3814 3990 4002
mp 3751 3812 4003
intro 4004
gen 4005
mp 3225 3727 4006
intro 4007
= 0 1095
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4013 3179
imp 3179 4013
imp 4015 89
imp 4014 4016
spec 1531 0 3286
mp 4015 3286 3286
intro 4019
intro 4020
mp 4017 4018 4021
intro 4022
dne 4023
mp 3179 4024 3286
+ 0 0
= 0 4026
spec 4010 0 3286
= 1 4026
add0 0
law 4030
refl 4026
law 4032
subst 4029 4026 0 4031 4033
mp 4027 4028 4034
intro 4035
mp 4012 4025 4036
intro 4037
mp 3180 4008 4038
intro 4039
= 1791 17
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 300 1797
imp 4046 89
imp 4047 89
imp 1544 4048
imp 4049 89
imp 4050 89
all 4051
spec 1807 5 3286
mp 3397 4053 3286
mp 4045 4054 3286
imp 1899 89
all 4056
spec 1817 1 3286
spec 1816 51 4058
= 127 1095
imp 4060 89
all 4061
imp 4062 89
= 1078 127
imp 4064 89
all 4065
imp 4066 89
imp 4063 4067
imp 4067 4063
imp 4069 89
imp 4068 4070
spec 1108 17 3286
mp 4069 3286 3286
intro 4073
intro 4074
mp 4071 4072 4075
intro 4076
dne 4077
= 1078 17
imp 4079 89
all 4080
imp 4081 89
imp 1145 1103
imp 4082 4083
all 4084
spec 1585 1066 3286
spec 4085 1 4086
spec 4084 17 4087
spec 1108 1 3286
mp 1104 3286 3286
intro 4090
intro 4091
mp 1107 4089 4092
intro 4093
dne 4094
imp 611 363
= 128 51
imp 4097 89
all 4098
imp 4099 89
imp 4100 206
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 1099
spec 1903 5 3286
mp 1741 4106 3286
= 70 17
imp 4108 89
all 4109
imp 4110 89
imp 3354 89
imp 1122 4112
imp 1526 4113
spec 1909 5 3286
spec 4114 5 4115
mp 1775 4116 3286
spec 92 5 3286
mp 4111 4117 4118
mp 1906 4107 4119
spec 4105 1 4120
mp 1899 4121 3286
mp 1099 4095 4122
mp 1103 4088 4123
+ 677 1
= 4125 2542
imp 4126 89
all 4127
imp 4128 89
+ 2547 490
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 89
imp 3116 4138
imp 4139 89
imp 4140 89
imp 272 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 184 837
imp 4150 89
all 4151
imp 4152 89
imp 4153 2580
all 4154
all 4155
* 2058 5
s 4157
= 779 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 127
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4171 89
imp 4156 4172
imp 4173 89
imp 4174 89
imp 272 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 1145
imp 2969 4184
= 184 2363
imp 4186 89
all 4187
imp 4188 89
= 59 2523
imp 4190 89
all 4191
imp 4192 89
imp 4193 302
all 4194
imp 4195 322
imp 4195 89
imp 4197 336
imp 4198 89
imp 4196 4199
imp 4200 89
imp 291 4201
imp 4189 4202
all 4203
all 4204
* 2626 5
s 4206
= 779 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 127
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
imp 4205 4221
imp 4222 89
imp 4223 89
imp 272 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 1145
imp 3127 4233
all 4234
= 70 142
imp 4236 89
all 4237
imp 4238 89
= 676 4158
imp 4240 89
all 4241
imp 4242 89
+ 4163 142
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 4156 4252
imp 4253 89
imp 4254 89
imp 272 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 3139
all 4264
all 4265
imp 1122 4266
spec 3144 5 3286
spec 4267 127 4268
mp 4239 4269 3286
spec 4235 1 4270
spec 4185 17 4271
* 5 51
spec 53 5 3286
* 636 51
= 184 4275
imp 4276 89
all 4277
imp 4278 89
* 804 51
= 59 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 302
all 4285
imp 4286 322
imp 4286 89
imp 4288 336
imp 4289 89
imp 4287 4290
imp 4291 89
imp 291 4292
imp 4279 4293
all 4294
all 4295
* 490 51
s 4297
* 4298 5
s 4299
= 779 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 127
= 17 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
imp 4313 89
imp 4296 4314
imp 4315 89
imp 4316 89
imp 272 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
spec 53 1 3286
= 208 5
= 70 51
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
= 379 51
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
= 208 17
* 127 51
s 4339
+ 4340 1
= 4341 4300
imp 4342 89
all 4343
imp 4344 89
+ 4305 4339
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4345 4351
imp 4352 89
imp 4353 89
imp 4296 4354
imp 4355 89
imp 4356 89
imp 272 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4338 4365
imp 3557 4366
imp 4337 4367
imp 2356 4368
= 1151 51
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
= 184 4280
imp 4375 89
all 4376
imp 4377 89
* 837 51
= 59 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 302
all 4384
imp 4385 322
imp 4385 89
imp 4387 336
imp 4388 89
imp 4386 4389
imp 4390 89
imp 291 4391
imp 4378 4392
all 4393
all 4394
* 292 51
s 4396
* 4397 5
s 4398
= 2910 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 2908
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
imp 4412 89
imp 4395 4413
imp 4414 89
imp 4415 89
imp 272 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 3030 4424
imp 3581 4425
imp 4374 4426
imp 2954 4427
all 4428
= 1533 490
imp 4430 89
all 4431
imp 4432 89
= 1 490
imp 1538 4434
imp 296 4435
all 4436
imp 4437 89
imp 4433 4438
imp 4439 89
= 1238 127
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
= 208 142
= 59 2699
imp 4447 89
all 4448
imp 4449 89
imp 4450 302
all 4451
imp 4452 322
imp 4452 89
imp 4454 336
imp 4455 89
imp 4453 4456
imp 4457 89
imp 291 4458
imp 2362 4459
all 4460
all 4461
= 2910 2384
imp 4463 89
all 4464
imp 4465 89
+ 2389 2908
= 17 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4466 4472
imp 4473 89
imp 4474 89
imp 4462 4475
imp 4476 89
imp 4477 89
imp 272 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4446 4486
imp 2969 4487
imp 4445 4488
imp 4440 4489
all 4490
all 4491
spec 3061 5 3286
spec 4492 51 4493
spec 4429 51 4494
spec 4369 1 4495
mp 1741 4496 3286
spec 3153 5 3286
mp 1741 4498 3286
mp 4332 4497 4499
mp 3557 4500 3722
= 6 1
mp 1891 3286 3286
intro 4503
intro 4504
mp 1898 3286 4505
intro 4506
dne 4507
imp 1537 370
imp 1073 4509
imp 123 370
imp 366 4511
all 4512
spec 140 51 3286
spec 4513 1066 4514
spec 4510 5 4515
spec 117 51 3286
mp 1073 4516 4517
mp 1660 3286 3286
intro 4519
intro 4520
mp 1740 3286 4521
intro 4522
dne 4523
mp 1660 4518 4524
mp 366 4508 4525
spec 15 1 3286
spec 14 51 4527
+ 5 51
= 1 4529
= 4529 1
+ 1 0
s 4532
+ 5 0
s 4534
= 4535 208
add0 1
law 4537
refl 4533
law 4539
subst 4536 4532 1 4538 4540
addS 1 0
law 4542
subst 4531 4533 208 4541 4543
refl 3310
law 4545
subst 4530 3310 208 4544 4546
subst 4502 3310 257 4528 4547
subst 4502 257 5 4526 4548
mp 4327 4501 4549
subst 4325 52 1 4326 4550
subst 3514 4273 5 4274 4551
mp 2839 4272 4552
mp 4149 4553 3286
mp 300 4124 4554
mp 4067 4078 4555
mp 4063 3286 4556
intro 4557
gen 4558
mp 4057 4059 4559
intro 4560
dne 4561
intro 4562
mp 1526 3286 3286
intro 4564
intro 4565
mp 4046 3286 4566
intro 4567
dne 4568
mp 1526 4563 4569
intro 4570
mp 300 3286 3286
intro 4572
intro 4573
mp 4046 3286 4574
intro 4575
dne 4576
mp 300 4571 4577
intro 4578
mp 4047 3286 3286
intro 4580
intro 4581
mp 4049 3286 4582
intro 4583
dne 4584
mp 4047 4579 4585
intro 4586
mp 1544 3286 3286
intro 4588
intro 4589
mp 4049 3286 4590
intro 4591
dne 4592
mp 1544 4587 4593
intro 4594
mp 4050 4595 3286
mp 1831 3286 4596
intro 4597
gen 4598
mp 4052 4055 4599
intro 4600
dne 4601
mp 1099 3286 4602
intro 4603
mp 1105 3286 3286
intro 4605
intro 4606
mp 1107 4089 4607
intro 4608
dne 4609
= 184 1790
imp 4611 89
all 4612
imp 4613 89
= 59 1790
imp 4615 89
all 4616
imp 4617 89
imp 4618 302
all 4619
imp 4620 322
imp 4620 89
imp 4622 336
imp 4623 89
imp 4621 4624
imp 4625 89
imp 291 4626
imp 4614 4627
all 4628
all 4629
s 1790
* 4631 5
s 4632
= 1785 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 1066
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
imp 4646 89
imp 4630 4647
imp 4648 89
imp 4649 89
imp 272 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 3138 1103
imp 4658 4659
= 676 4633
imp 4661 89
all 4662
imp 4663 89
+ 4638 142
= 17 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 89
imp 4630 4673
imp 4674 89
imp 4675 89
imp 272 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
= 779 2542
imp 4685 89
all 4686
imp 4687 89
+ 2547 127
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 4696 89
imp 3116 4697
imp 4698 89
imp 4699 89
imp 272 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 1145
imp 4684 4709
all 4710
imp 4684 3139
all 4712
all 4713
imp 1795 4714
spec 3144 1790 3286
spec 4715 5 4716
mp 4044 4717 3286
spec 4711 1066 4718
spec 4660 1 4719
= 1785 3430
imp 4721 89
all 4722
imp 4723 89
+ 3435 1066
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4732 89
imp 3428 4733
imp 4734 89
imp 4735 89
imp 272 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
* 1066 1066
= 4745 1
+ 51 3313
+ 51 4747
= 1 1790
= 1790 1
+ 4747 51
= 4751 1
+ 3313 51
+ 51 4753
= 4754 257
+ 3313 1
+ 51 257
= 4756 4757
+ 51 5
+ 4759 1
+ 51 8
= 4760 4761
all 4762
spec 23 51 3286
spec 4763 51 4764
spec 4758 51 4765
refl 4754
law 4767
subst 4755 4753 4747 4766 4768
+ 4747 1
+ 51 4756
= 4770 4771
spec 4763 3313 4764
spec 4772 51 4773
subst 4752 4754 4748 4769 4774
s 4747
= 1 4751
+ 4747 0
s 4778
= 4779 208
add0 4747
law 4781
refl 4779
law 4783
subst 4780 4778 4747 4782 4784
addS 4747 0
law 4786
subst 4752 4779 4776 4785 4787
refl 4751
law 4789
subst 4777 4751 4776 4788 4790
= 1790 208
= 1784 1
s 3313
= 1 4753
= 4753 1
+ 3313 0
s 4797
= 4798 208
add0 3313
law 4800
refl 4798
law 4802
subst 4799 4797 3313 4801 4803
addS 3313 0
law 4805
subst 4796 4798 4794 4804 4806
refl 4753
law 4808
subst 4795 4753 4794 4807 4809
= 1784 208
refl 1784
law 4812
subst 4811 1066 3313 3334 4813
subst 4793 4794 4753 4810 4814
subst 4793 4753 4747 4766 4815
refl 1790
law 4817
subst 4792 1784 4747 4816 4818
subst 4750 4776 4751 4791 4819
subst 4750 4751 4748 4775 4820
subst 4749 1790 4748 4821 4818
* 3313 3313
= 4823 1
+ 3313 3313
spec 4758 3313 4765
* 51 3313
+ 4827 4827
= 4828 1
+ 3313 4827
= 4830 4756
= 4827 1
+ 1593 1593
= 4833 1
+ 51 1593
= 4835 257
spec 56 51 3286
refl 4835
law 4838
subst 4836 1593 51 4837 4839
+ 1 1593
= 4833 4841
refl 4833
law 4843
subst 4842 1593 51 4837 4844
subst 4834 4835 3313 4840 4845
* 51 257
+ 1593 55
= 4847 4848
* 51 8
+ 258 55
= 4850 4851
all 4852
spec 74 51 3286
spec 4853 51 4854
spec 4849 51 4855
subst 4832 4833 3313 4846 4856
refl 4830
law 4858
subst 4831 4827 3313 4857 4859
+ 1 4827
= 4828 4861
refl 4828
law 4863
subst 4862 4827 3313 4857 4864
subst 4829 4830 4825 4860 4865
* 3313 1
+ 55 55
= 4867 4868
* 4759 1
+ 55 59
= 4870 4871
all 4872
spec 80 51 3286
spec 4873 51 4874
spec 4869 3313 4875
subst 4824 4828 4825 4866 4876
subst 4824 4825 4748 4826 4877
* 3313 1066
= 4879 4867
refl 4879
law 4881
subst 4880 1066 3313 3334 4882
* 1 1066
= 4745 4884
refl 4745
law 4886
subst 4885 1066 3313 3334 4887
subst 4746 4879 4823 4883 4888
subst 4746 4823 4748 4878 4889
subst 4746 4748 1790 4822 4890
= 184 4745
imp 4892 89
all 4893
imp 4894 89
= 59 4745
imp 4896 89
all 4897
imp 4898 89
imp 4899 302
all 4900
imp 4901 322
imp 4901 89
imp 4903 336
imp 4904 89
imp 4902 4905
imp 4906 89
imp 291 4907
imp 4895 4908
all 4909
all 4910
s 4745
* 4912 5
s 4913
= 779 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4911 4928
imp 4929 89
imp 4930 89
imp 272 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
* 1066 51
= 4940 1
subst 1755 1066 3313 3334 3970
* 3313 51
= 4943 1
spec 4869 51 4875
subst 4944 4833 3313 4846 4945
= 4940 52
refl 4940
law 4948
subst 4947 1066 3313 3334 4949
subst 4941 4943 3313 4946 4950
subst 4941 3313 1066 4942 4951
imp 4895 3193
all 4953
all 4954
s 4940
+ 4956 1
= 4957 4914
imp 4958 89
all 4959
imp 4960 89
+ 4919 4940
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4955 4970
imp 4971 89
imp 4972 89
imp 272 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4955 4928
imp 4982 89
imp 4983 89
imp 272 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 4939
imp 797 4908
all 4994
all 4995
imp 4996 888
imp 4997 89
imp 4998 89
imp 272 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 3892 5007
all 5008
* 1066 804
= 59 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 302
all 5015
imp 5016 322
imp 5016 89
imp 5018 336
imp 5019 89
imp 5017 5020
imp 5021 89
imp 291 5022
imp 797 5023
all 5024
all 5025
imp 5026 888
imp 5027 89
imp 5028 89
imp 272 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 899 5037
all 5038
all 5039
imp 1103 5040
spec 3081 1066 3286
spec 5041 1066 5042
mp 3981 5043 3983
spec 5009 4745 5044
spec 4993 4940 5045
* 490 1066
= 184 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 3193
all 5052
all 5053
* 127 1066
s 5055
* 5056 5
s 5057
= 4341 5058
imp 5059 89
all 5060
imp 5061 89
* 1 5058
+ 5063 4339
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5062 5069
imp 5070 89
imp 5071 89
imp 5054 5072
imp 5073 89
imp 5074 89
imp 272 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
= 2910 5058
imp 5084 89
all 5085
imp 5086 89
+ 5063 2908
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 89
imp 5054 5096
imp 5097 89
imp 5098 89
imp 272 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
all 5107
imp 3223 5108
spec 2942 1066 3286
spec 5109 51 5110
mp 3751 5111 4003
spec 5083 1066 5112
mp 4981 5046 5113
subst 4939 4940 1066 4952 5114
subst 4744 4745 1790 4891 5115
mp 4658 4720 5116
mp 2839 5117 3286
mp 1103 4610 5118
mp 1099 3286 5119
intro 5120
mp 4045 4604 5121
intro 5122
dne 5123
intro 5124
gen 5125
intro 5126
gen 5127
mp 3175 4040 5128
intro 5129
intro 3720
mp 3166 3286 5131
spec 3150 1 3286
mp 2293 5133 3286
intro 5134
intro 5135
gen 5136
intro 5137
mp 3167 5132 5138
intro 5139
gen 5140
mp 3171 5130 5141
intro 5142
mp 3158 3286 5131
mp 3159 5144 5138
intro 5145
gen 5146
mp 3163 5143 5147
intro 5148
spec 3964 1 3965
mp 1537 3286 3286
intro 5151
intro 5152
mp 1543 3286 5153
intro 5154
dne 5155
mp 1537 5150 5156
subst 1068 1 51 3286 3298
mp 3412 5157 5158
intro 5159
mp 301 5160 5134
intro 5161
intro 5162
gen 5163
mp 3154 5149 5164
intro 5165
spec 3148 1 3286
spec 3147 51 5167
mp 2293 5168 3286
spec 97 1 3286
mp 97 5169 5170
intro 5171
gen 5172
mp 3151 5166 5173
intro 5174
imp 405 1193
imp 136 5176
spec 229 5 3286
spec 5177 1 5178
imp 207 136
imp 1122 5180
spec 1232 5 3286
spec 5181 1 5182
mp 1145 5183 3286
mp 207 5184 3286
mp 123 5179 5185
spec 1232 1 3286
spec 1231 5 5187
mp 409 5188 3286
mp 1565 5189 3286
mp 219 5186 5190
mp 119 3286 5191
intro 5192
refl 5
law 5194
subst 1047 5 0 3286 5195
subst 119 0 5 5196 3286
intro 5197
= 48 17
imp 5199 89
all 5200
imp 5201 89
spec 1563 5 3286
subst 300 1 0 3286 3286
mp 5202 5203 5204
mp 995 5198 5205
subst 1068 1 5 5206 3298
mp 119 3286 5207
intro 5208
mp 207 5193 5209
intro 5210
dne 5211
mp 119 3286 5212
intro 5213
subst 1193 0 1 3457 3286
intro 5215
spec 1563 1 3286
subst 409 5 0 3286 3286
mp 1562 5217 5218
mp 206 5216 5219
mp 119 3286 5220
intro 5221
mp 1565 5214 5222
intro 5223
dne 5224
intro 5225
intro 5226
gen 5227
gen 5228
mp 3149 5175 5229
intro 5230
* 490 837
= 184 5232
imp 5233 89
all 5234
imp 5235 89
* 292 2363
= 59 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 302
all 5242
imp 5243 322
imp 5243 89
imp 5245 336
imp 5246 89
imp 5244 5247
imp 5248 89
imp 291 5249
imp 5236 5250
all 5251
all 5252
* 127 636
s 5254
* 5255 5
s 5256
= 676 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 142
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
imp 5270 89
imp 5253 5271
imp 5272 89
imp 5273 89
imp 272 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 4125 4158
imp 5283 89
all 5284
imp 5285 89
+ 4163 490
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 4156 5295
imp 5296 89
imp 5297 89
imp 272 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
+ 903 1
= 5307 4207
imp 5308 89
all 5309
imp 5310 89
+ 4212 292
= 17 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 89
imp 4205 5320
imp 5321 89
imp 5322 89
imp 272 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
= 184 5237
imp 5332 89
all 5333
imp 5334 89
* 636 2523
= 59 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 302
all 5341
imp 5342 322
imp 5342 89
imp 5344 336
imp 5345 89
imp 5343 5346
imp 5347 89
imp 291 5348
imp 5335 5349
all 5350
all 5351
* 142 804
s 5353
* 5354 5
s 5355
= 779 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 127
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
imp 5369 89
imp 5352 5370
imp 5371 89
imp 5372 89
imp 272 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 1847
imp 5331 5382
= 184 2523
imp 5384 89
all 5385
imp 5386 89
v n12
= 59 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 302
all 5393
imp 5394 322
imp 5394 89
imp 5396 336
imp 5397 89
imp 5395 5398
imp 5399 89
imp 291 5400
imp 5387 5401
all 5402
all 5403
s 837
* 5405 5
s 5406
= 676 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 142
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 5420 89
imp 5404 5421
imp 5422 89
imp 5423 89
imp 272 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
= 184 5336
imp 5433 89
all 5434
imp 5435 89
* 804 5388
= 59 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 302
all 5442
imp 5443 322
imp 5443 89
imp 5445 336
imp 5446 89
imp 5444 5447
imp 5448 89
imp 291 5449
imp 5436 5450
all 5451
all 5452
s 5232
* 5454 5
s 5455
= 779 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 127
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
imp 5469 89
imp 5453 5470
imp 5471 89
imp 5472 89
imp 272 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 1145
imp 5432 5482
all 5483
spec 3112 1 3286
spec 3111 142 5485
spec 5484 17 5486
spec 5383 5 5487
mp 5306 5488 3286
= 4125 3430
imp 5490 89
all 5491
imp 5492 89
+ 3435 490
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 3428 5502
imp 5503 89
imp 5504 89
imp 272 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
* 1 142
= 142 1
* 1 490
= 1238 5516
spec 66 142 3286
spec 5517 1 5518
= 1 1235
refl 1151
law 5521
subst 5520 1151 127 3286 5522
subst 5515 1151 5514 5519 5523
subst 5513 127 5514 5524 3286
mp 5282 5489 5525
mp 383 3286 5526
intro 5527
gen 5528
mp 2155 3286 5529
intro 5530
dne 5531
intro 5532
intro 5533
gen 5534
gen 5535
intro 5536
gen 5537
gen 5538
mp 3145 5231 5539
intro 5540
imp 249 3112
all 5542
all 5543
= 7 6
imp 5545 89
all 5546
imp 5547 89
= 7 183
imp 5549 89
all 5550
imp 5551 89
imp 5552 3112
spec 5543 208 3286
spec 5553 1 5554
spec 107 208 3286
mp 5548 5555 5556
gen 5557
intro 5558
all 5553
imp 5543 5560
all 5561
= 7 0
imp 5563 89
all 5564
imp 5565 89
imp 5566 3112
all 5567
ind 5543
spec 196 1 3286
imp 112 201
imp 276 5571
= 779 17
imp 5573 89
all 5574
imp 5575 89
= 779 5
imp 5577 89
all 5578
imp 5579 89
imp 123 5580
imp 5576 5581
all 5582
spec 140 208 3286
spec 5583 0 5584
spec 5572 1 5585
mp 5566 5586 3286
mp 112 5587 3424
mp 195 5570 5588
intro 5589
dne 5590
intro 5591
gen 5592
mp 5568 5569 5593
spec 1767 1 3286
mp 1538 5595 3286
= 779 2384
imp 5597 89
all 5598
imp 5599 89
+ 2389 127
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 4462 5609
imp 5610 89
imp 5611 89
imp 272 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 1145
imp 2969 5621
all 5622
all 5623
all 5624
* 2363 636
= 184 5626
imp 5627 89
all 5628
imp 5629 89
* 2523 804
= 59 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 302
all 5636
imp 5637 322
imp 5637 89
imp 5639 336
imp 5640 89
imp 5638 5641
imp 5642 89
imp 291 5643
imp 5630 5644
all 5645
all 5646
* 804 490
s 5648
* 5649 5
s 5650
= 779 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 127
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 89
imp 5647 5665
imp 5666 89
imp 5667 89
imp 272 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 1145
imp 2969 5677
all 5678
all 5679
all 5680
= 184 2975
imp 5682 89
all 5683
imp 5684 89
imp 5685 2377
all 5686
all 5687
* 636 292
s 5689
* 5690 5
s 5691
= 779 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 127
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 89
imp 5688 5706
imp 5707 89
imp 5708 89
imp 272 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 797 2537
all 5720
all 5721
imp 5722 888
imp 5723 89
imp 5724 89
imp 272 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
spec 978 474 3286
spec 5736 474 5737
* 490 142
= 1395 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
= 292 208
imp 5745 89
all 5746
= 490 0
imp 5748 89
spec 213 490 3286
= 0 490
= 257 292
imp 5752 89
all 5753
imp 5754 89
imp 370 3419
spec 204 0 3286
spec 5756 490 5757
= 1533 292
imp 5759 89
all 5760
imp 5761 89
spec 4510 490 4515
mp 1073 5763 4517
= 1 292
imp 1538 5765
imp 1922 5766
all 5767
imp 5768 89
imp 5762 5769
mp 5762 3286 3286
intro 5771
intro 5772
mp 5770 3286 5773
intro 5774
dne 5775
mp 5762 5764 5776
mp 5755 5758 5777
refl 490
law 5779
subst 5765 490 0 3286 5780
mp 5751 5778 5781
intro 5782
mp 5749 5750 5783
= 1238 5
imp 5785 89
all 5786
imp 5787 89
* 2523 2364
= 184 5789
imp 5790 89
all 5791
imp 5792 89
* 5388 2524
= 59 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 302
all 5799
imp 5800 322
imp 5800 89
imp 5802 336
imp 5803 89
imp 5801 5804
imp 5805 89
imp 291 5806
imp 5793 5807
all 5808
all 5809
* 837 2970
s 5811
* 5812 5
s 5813
= 4125 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 490
= 17 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 89
imp 5810 5828
imp 5829 89
imp 5830 89
imp 272 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 2910 5814
imp 5840 89
all 5841
imp 5842 89
+ 5819 2908
= 17 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
imp 5851 89
imp 5810 5852
imp 5853 89
imp 5854 89
imp 272 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
= 184 5794
imp 5864 89
all 5865
imp 5866 89
v n13
* 5388 2523
* 5868 5869
= 59 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 302
all 5875
imp 5876 322
imp 5876 89
imp 5878 336
imp 5879 89
imp 5877 5880
imp 5881 89
imp 291 5882
imp 5867 5883
all 5884
all 5885
* 142 490
s 5887
+ 5888 1
* 2363 2975
s 5890
* 5891 5
s 5892
= 5889 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 5887
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
imp 5906 89
imp 5886 5907
imp 5908 89
imp 5909 89
imp 272 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 779 5893
imp 5919 89
all 5920
imp 5921 89
+ 5898 127
= 17 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 89
imp 5886 5931
imp 5932 89
imp 5933 89
imp 272 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
* 5 17
= 5943 1
imp 5942 5944
imp 5918 5945
= 184 5870
imp 5947 89
all 5948
imp 5949 89
v n14
* 5868 5388
* 5951 5952
= 59 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 302
all 5958
imp 5959 322
imp 5959 89
imp 5961 336
imp 5962 89
imp 5960 5963
imp 5964 89
imp 291 5965
imp 5950 5966
all 5967
all 5968
s 5789
* 5970 5
s 5971
= 676 5972
imp 5973 89
all 5974
imp 5975 89
* 1 5972
+ 5977 142
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5976 5983
imp 5984 89
imp 5985 89
imp 5969 5986
imp 5987 89
imp 5988 89
imp 272 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
= 779 5972
imp 5998 89
all 5999
imp 6000 89
+ 5977 127
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 6009 89
imp 5969 6010
imp 6011 89
imp 6012 89
imp 272 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 119
imp 5997 6022
all 6023
v n15
* 5951 5868
* 6025 6026
= 59 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 302
all 6032
imp 6033 322
imp 6033 89
imp 6035 336
imp 6036 89
imp 6034 6037
imp 6038 89
imp 291 6039
imp 1965 6040
all 6041
all 6042
imp 6043 2040
imp 6044 89
imp 6045 89
imp 272 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6043 1997
imp 6055 89
imp 6056 89
imp 272 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 119
imp 6054 6066
all 6067
all 6068
* 292 5739
spec 2056 6070 3286
spec 6069 6070 6071
spec 6024 64 6072
spec 5946 17 6073
= 208 292
= 184 2364
imp 6076 89
all 6077
imp 6078 89
imp 6079 2537
all 6080
all 6081
s 2970
* 6083 5
s 6084
= 676 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 142
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6082 6099
imp 6100 89
imp 6101 89
imp 272 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
* 636 1
= 6111 2992
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
= 1533 636
imp 6117 89
all 6118
imp 6119 89
= 1 636
imp 1538 6121
imp 875 6122
all 6123
imp 6124 89
imp 6120 6125
imp 6126 89
= 1533 804
imp 6128 89
all 6129
imp 6130 89
= 1 804
imp 1538 6132
imp 1969 6133
all 6134
imp 6135 89
imp 6131 6136
imp 6137 89
* 804 1
= 6139 5689
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
= 184 2524
imp 6145 89
all 6146
imp 6147 89
= 59 5869
imp 6149 89
all 6150
imp 6151 89
imp 6152 302
all 6153
imp 6154 322
imp 6154 89
imp 6156 336
imp 6157 89
imp 6155 6158
imp 6159 89
imp 291 6160
imp 6148 6161
all 6162
all 6163
s 2975
* 6165 5
s 6166
= 4125 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 490
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
imp 6180 89
imp 6164 6181
imp 6182 89
imp 6183 89
imp 272 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
= 208 636
+ 2912 1
= 6194 5893
imp 6195 89
all 6196
imp 6197 89
+ 5898 2911
= 17 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6198 6204
imp 6205 89
imp 6206 89
imp 5886 6207
imp 6208 89
imp 6209 89
imp 272 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6193 6218
imp 6192 6219
imp 6144 6220
imp 6138 6221
= 1533 837
imp 6223 89
all 6224
imp 6225 89
= 1 837
imp 1538 6227
imp 2571 6228
all 6229
imp 6230 89
imp 6226 6231
imp 6232 89
* 837 1
= 6234 2970
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
= 184 5869
imp 6240 89
all 6241
imp 6242 89
= 59 5952
imp 6244 89
all 6245
imp 6246 89
imp 6247 302
all 6248
imp 6249 322
imp 6249 89
imp 6251 336
imp 6252 89
imp 6250 6253
imp 6254 89
imp 291 6255
imp 6243 6256
all 6257
all 6258
s 2364
* 6260 5
s 6261
= 676 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 142
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
imp 6275 89
imp 6259 6276
imp 6277 89
imp 6278 89
imp 272 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
= 208 804
= 2910 5972
imp 6289 89
all 6290
imp 6291 89
+ 5977 2908
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
imp 6300 89
imp 5969 6301
imp 6302 89
imp 6303 89
imp 272 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6288 6312
imp 6287 6313
imp 6239 6314
imp 6233 6315
all 6316
= 1533 2363
imp 6318 89
all 6319
imp 6320 89
= 1 2363
imp 1538 6322
imp 4193 6323
all 6324
imp 6325 89
imp 6321 6326
imp 6327 89
* 2363 1
= 6329 127
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
= 208 837
* 5951 636
= 184 6336
imp 6337 89
all 6338
imp 6339 89
* 6025 804
= 59 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 302
all 6346
imp 6347 322
imp 6347 89
imp 6349 336
imp 6350 89
imp 6348 6351
imp 6352 89
imp 291 6353
imp 6340 6354
all 6355
all 6356
* 5388 490
s 6358
* 6359 5
s 6360
= 2910 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 2908
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
imp 6374 89
imp 6357 6375
imp 6376 89
imp 6377 89
imp 272 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6335 6386
imp 2969 6387
imp 6334 6388
imp 6328 6389
all 6390
all 6391
spec 3061 292 3286
spec 6392 5739 6393
spec 6317 5 6394
spec 6222 1 6395
mp 6127 6396 3286
mp 6116 6397 3286
mp 6110 6398 3286
refl 292
law 6400
subst 6121 292 208 3286 6401
mp 6075 6399 6402
mp 5863 6074 6403
= 5307 3430
imp 6405 89
all 6406
imp 6407 89
+ 3435 292
= 17 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 3428 6417
imp 6418 89
imp 6419 89
imp 272 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
* 2992 142
* 5689 490
= 6430 1
* 490 292
* 142 6432
* 636 2992
= 1 6434
= 6434 1
* 292 5887
* 636 6432
= 6438 1
* 142 2992
* 490 5689
= 6441 1238
* 1 636
= 6111 6443
spec 66 292 3286
spec 6444 490 6445
refl 6440
law 6447
subst 6442 2992 6432 6446 6448
* 142 292
* 6450 490
* 2900 1
* 490 6111
= 6452 6453
* 1393 1
* 292 59
= 6455 6456
all 6457
spec 86 142 3286
spec 6458 292 6459
spec 6454 490 6460
* 292 142
* 6462 490
* 2381 292
* 1 292
= 6464 6465
spec 6444 142 6445
refl 6463
law 6468
subst 6466 6462 6450 6467 6469
= 1 6464
* 2381 1
* 636 1238
= 6472 6473
* 804 5
* 6475 1
* 804 59
= 6476 6477
all 6478
spec 86 292 3286
spec 6479 142 6480
spec 6474 490 6481
subst 6471 6463 6437 6482 6469
subst 6439 6463 6451 6470 6483
subst 6439 6451 6440 6461 6484
subst 6439 6440 6433 6449 6485
= 6434 6111
= 1395 6465
spec 66 490 3286
spec 6488 142 6489
refl 6070
law 6491
subst 6487 5739 5887 6490 6492
subst 6436 6437 6433 6486 6493
subst 6435 6070 6433 6494 6492
* 6432 142
* 292 636
* 6497 490
= 6498 1
* 490 6450
* 292 2900
= 6501 1
* 5887 292
* 6432 1
* 490 1395
= 6504 6505
spec 6458 490 6459
spec 6506 292 6507
* 5739 292
* 2992 636
= 6510 6443
refl 6509
law 6512
subst 6511 5739 5887 6490 6513
= 1 6510
* 2992 1
* 292 1238
= 6516 6517
* 636 5
* 6519 1
* 636 59
= 6520 6521
all 6522
spec 86 490 3286
spec 6523 142 6524
spec 6518 292 6525
subst 6515 6509 6500 6526 6513
subst 6502 6509 6503 6514 6527
subst 6502 6503 6433 6508 6528
* 490 6462
* 292 2381
= 6531 1395
refl 6530
law 6533
subst 6532 6462 6450 6467 6534
* 6497 1
* 292 6111
= 6536 6537
spec 6523 292 6524
spec 6538 142 6539
subst 6499 6530 6500 6535 6540
subst 6499 6500 6433 6529 6541
= 6430 5516
refl 6429
law 6544
subst 6543 2992 6432 6446 6545
subst 6431 6496 6433 6542 6546
subst 6431 6433 6070 6495 6547
subst 6428 6429 6070 6548 3286
mp 5839 6404 6549
* 1 17
= 70 6551
spec 66 5 3286
spec 6552 1 6553
= 1151 17
imp 6555 89
all 6556
imp 6557 89
= 1238 163
imp 6559 89
all 6560
imp 6561 89
imp 4444 6562
= 1395 17
imp 6564 89
all 6565
imp 6566 89
= 1395 69
imp 6568 89
all 6569
imp 6570 89
imp 6567 6571
all 6572
spec 390 127 3286
spec 6573 5 6574
spec 6563 1 6575
= 5307 4158
imp 6577 89
all 6578
imp 6579 89
+ 4163 292
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 4156 6589
imp 6590 89
imp 6591 89
imp 272 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
+ 2058 1
= 6601 4207
imp 6602 89
all 6603
imp 6604 89
+ 4212 636
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 4205 6614
imp 6615 89
imp 6616 89
imp 272 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
= 779 6167
imp 6626 89
all 6627
imp 6628 89
+ 6172 127
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 6164 6638
imp 6639 89
imp 6640 89
imp 272 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 5788
imp 6625 6650
= 779 6262
imp 6652 89
all 6653
imp 6654 89
+ 6267 127
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 6259 6664
imp 6665 89
imp 6666 89
imp 272 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 1145
imp 5432 6676
all 6677
* 5868 636
= 184 6679
imp 6680 89
all 6681
imp 6682 89
* 5951 804
= 59 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 302
all 6689
imp 6690 322
imp 6690 89
imp 6692 336
imp 6693 89
imp 6691 6694
imp 6695 89
imp 291 6696
imp 6683 6697
all 6698
all 6699
* 2523 490
s 6701
* 6702 5
s 6703
= 779 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 127
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 6717 89
imp 6700 6718
imp 6719 89
imp 6720 89
imp 272 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 1145
imp 2969 6730
all 6731
all 6732
spec 6733 142 3286
spec 6678 127 6734
spec 6651 5 6735
mp 6600 6736 3286
mp 6110 6737 3286
mp 6558 6576 6738
subst 5788 59 64 6554 6739
subst 5788 64 17 6550 6740
mp 2156 3286 6741
intro 6742
gen 6743
mp 5747 5784 6744
intro 6745
dne 6746
mp 383 3286 6747
intro 6748
= 184 5890
imp 6750 89
all 6751
imp 6752 89
= 59 5789
imp 6754 89
all 6755
imp 6756 89
imp 6757 302
all 6758
imp 6759 322
imp 6759 89
imp 6761 336
imp 6762 89
imp 6760 6763
imp 6764 89
imp 291 6765
imp 6753 6766
all 6767
all 6768
* 804 5689
s 6770
* 6771 5
s 6772
= 676 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 142
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
imp 6786 89
imp 6769 6787
imp 6788 89
imp 6789 89
imp 272 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
* 804 127
s 6799
+ 6800 1
= 6801 6773
imp 6802 89
all 6803
imp 6804 89
+ 6778 6799
= 17 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 89
imp 6769 6814
imp 6815 89
imp 6816 89
imp 272 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
* 837 142
s 6826
+ 6827 1
= 6828 5814
imp 6829 89
all 6830
imp 6831 89
+ 5819 6826
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6832 6838
imp 6839 89
imp 6840 89
imp 5810 6841
imp 6842 89
imp 6843 89
imp 272 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
= 779 5814
imp 6853 89
all 6854
imp 6855 89
+ 5819 127
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 5810 6865
imp 6866 89
imp 6867 89
imp 272 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
= 1393 1
imp 6876 6877
imp 6852 6878
= 676 5893
imp 6880 89
all 6881
imp 6882 89
+ 5898 142
= 17 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
imp 6891 89
imp 5886 6892
imp 6893 89
imp 6894 89
imp 272 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 5942 119
imp 6903 6904
all 6905
imp 1965 5966
all 6907
all 6908
imp 6909 2040
imp 6910 89
imp 6911 89
imp 272 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6909 1997
imp 6921 89
imp 6922 89
imp 272 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 119
imp 6920 6932
all 6933
all 6934
* 490 1177
spec 2056 6936 3286
spec 6935 6936 6937
spec 6906 1238 6938
spec 6879 5 6939
imp 6753 2377
all 6941
all 6942
imp 6943 6814
imp 6944 89
imp 6945 89
imp 272 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 5793 2537
all 6955
all 6956
imp 6957 6865
imp 6958 89
imp 6959 89
imp 272 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 6876
imp 797 6161
all 6970
all 6971
imp 6972 888
imp 6973 89
imp 6974 89
imp 272 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 797 5883
all 6984
all 6985
imp 6986 888
imp 6987 89
imp 6988 89
imp 272 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6983 6997
all 6998
= 6111 5
imp 7000 89
all 7001
imp 7002 89
imp 797 6697
all 7004
all 7005
imp 7006 888
imp 7007 89
imp 7008 89
imp 272 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 899 7017
all 7018
all 7019
imp 7003 7020
spec 3081 490 3286
spec 7021 1177 7022
mp 5743 7023 3286
spec 6999 6936 7024
spec 6969 1238 7025
* 490 2364
= 184 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 2537
all 7032
all 7033
* 127 2970
s 7035
* 7036 5
s 7037
= 2910 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 2908
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
imp 7051 89
imp 7034 7052
imp 7053 89
imp 7054 89
imp 272 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
= 779 6085
imp 7064 89
all 7065
imp 7066 89
+ 6090 127
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
imp 7075 89
imp 6082 7076
imp 7077 89
imp 7078 89
imp 272 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
* 490 2524
= 184 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 6161
all 7093
all 7094
* 127 2975
s 7096
* 7097 5
s 7098
= 2910 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 2908
= 17 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 7112 89
imp 7095 7113
imp 7114 89
imp 7115 89
imp 272 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
all 7124
imp 7087 7125
spec 2942 1177 3286
spec 7126 1 7127
mp 5717 7128 3286
spec 7063 490 7129
mp 6954 7026 7130
mp 6825 6940 7131
* 5739 127
= 6429 1
* 127 5887
= 1 6070
= 6070 1
* 490 2908
= 6437 1
* 127 5739
= 6440 1151
refl 7140
law 7142
subst 7141 5739 5887 6490 7143
* 2911 142
* 6450 1
* 142 1395
= 7146 7147
* 1235 1
* 490 59
= 7149 7150
all 7151
spec 86 127 3286
spec 7152 490 7153
spec 7148 142 7154
* 490 127
* 7156 142
= 6463 5516
spec 6488 127 6489
refl 7157
law 7160
subst 7158 7156 2911 7159 7161
= 1 6463
* 6462 1
* 292 1151
= 7164 7165
spec 6523 127 6524
spec 7166 142 7167
subst 7163 7157 7138 7168 7161
subst 7139 7157 7145 7162 7169
subst 7139 7145 7140 7155 7170
subst 7139 7140 7135 7144 7171
= 6070 1395
spec 5517 127 5518
refl 6936
law 7175
subst 7173 1177 2908 7174 7176
subst 7137 7138 7135 7172 7177
subst 7136 6936 7135 7178 7176
* 5887 127
= 6496 1
* 142 2911
= 6500 1
* 2908 490
* 5887 1
* 142 1238
= 7185 7186
spec 7152 142 7153
spec 7187 490 7188
* 1177 490
= 6509 6465
refl 7190
law 7192
subst 7191 1177 2908 7174 7193
= 1 6509
* 5739 1
* 490 1151
= 7196 7197
spec 6458 127 6459
spec 7198 490 7199
subst 7195 7190 7182 7200 7193
subst 7183 7190 7184 7194 7201
subst 7183 7184 7135 7189 7202
* 142 7156
= 6530 1238
refl 7204
law 7206
subst 7205 7156 2911 7159 7207
spec 6506 127 6507
subst 7181 7204 7182 7208 7209
subst 7181 7182 7135 7203 7210
= 6429 5514
refl 7133
law 7213
subst 7212 5739 5887 6490 7214
subst 7134 7180 7135 7211 7215
subst 7134 7135 6936 7179 7216
subst 5513 7133 6936 7217 3286
mp 6798 7132 7218
= 1 1393
spec 6488 1 6489
refl 1238
law 7222
subst 7220 1238 5516 7221 7223
= 1151 69
imp 7225 89
all 7226
imp 7227 89
imp 6558 7228
= 1238 17
imp 7230 89
all 7231
imp 7232 89
= 1238 69
imp 7234 89
all 7235
imp 7236 89
imp 7233 7237
all 7238
spec 390 17 3286
spec 7239 1 7240
spec 7229 490 7241
imp 7087 1847
imp 6600 7243
= 676 4207
imp 7245 89
all 7246
imp 7247 89
+ 4212 142
= 17 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
imp 7256 89
imp 4205 7257
imp 7258 89
imp 7259 89
imp 272 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 6649 1145
imp 7268 7269
all 7270
* 5388 636
= 184 7272
imp 7273 89
all 7274
imp 7275 89
* 5868 804
= 59 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 302
all 7282
imp 7283 322
imp 7283 89
imp 7285 336
imp 7286 89
imp 7284 7287
imp 7288 89
imp 291 7289
imp 7276 7290
all 7291
all 7292
* 2363 490
s 7294
* 7295 5
s 7296
= 779 7297
imp 7298 89
all 7299
imp 7300 89
* 1 7297
+ 7302 127
= 17 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
imp 7310 89
imp 7293 7311
imp 7312 89
imp 7313 89
imp 272 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 1145
imp 2969 7323
all 7324
all 7325
spec 7326 127 3286
spec 7271 17 7327
spec 7244 1 7328
mp 4149 7329 3286
mp 5717 7330 3286
mp 1122 7242 7331
subst 1847 5516 1238 7224 7332
subst 1847 1238 5 7219 7333
mp 383 3286 7334
intro 7335
mp 5744 6749 7336
intro 7337
dne 7338
mp 383 3286 7339
intro 7340
gen 7341
mp 5719 5738 7342
intro 7343
dne 7344
intro 7345
intro 7346
gen 7347
gen 7348
gen 7349
subst 3112 59 17 3286 7350
intro 7351
imp 1000 3112
spec 7353 1 3286
= 7 163
imp 7355 89
all 7356
imp 7357 89
imp 207 7358
imp 2356 7359
spec 1917 5 3286
spec 7360 1 7361
mp 1741 7362 3286
mp 207 7363 3286
subst 201 59 17 3286 7364
mp 541 7354 7365
mp 3112 7352 7366
intro 7367
spec 1568 1 3286
spec 1567 17 7369
= 64 17
spec 298 5 3286
= 1 69
refl 59
law 7374
subst 7373 59 64 6554 7375
subst 5944 59 17 3286 7376
mp 7371 7372 7377
intro 7378
mp 300 7370 7379
mp 2237 7380 3286
mp 207 7368 7381
mp 5681 3286 7382
intro 7383
gen 7384
mp 408 3286 7385
intro 7386
dne 7387
intro 7388
mp 409 3286 3286
intro 7390
intro 7391
mp 1762 3286 7392
intro 7393
dne 7394
mp 409 7389 7395
intro 7396
mp 1762 3286 4590
intro 7398
dne 7399
mp 1544 7397 7400
intro 7401
mp 1763 7402 3286
mp 5625 3286 7403
intro 7404
gen 7405
mp 1765 5596 7406
intro 7407
dne 7408
mp 3112 3286 7409
intro 7410
imp 4708 1193
imp 4149 7412
imp 4183 119
imp 4263 7414
all 7415
imp 1965 4202
all 7417
all 7418
imp 7419 2040
imp 7420 89
imp 7421 89
imp 272 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7419 1997
imp 7431 89
imp 7432 89
imp 272 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 119
imp 7430 7442
all 7443
all 7444
spec 2056 17 3286
spec 7445 17 7446
spec 7416 5 7447
spec 7413 1 7448
mp 2969 7449 3286
* 51 17
spec 56 17 3286
subst 3514 7451 17 7452 3286
mp 3138 7450 7453
subst 1122 5 1 7454 4118
intro 7455
intro 7456
gen 7457
gen 7458
gen 7459
subst 3112 51 1 5158 7460
mp 3112 3286 7461
intro 7462
mp 1538 7411 7463
intro 7464
dne 7465
mp 3112 3286 7466
intro 7467
spec 3106 1 3286
* 0 17
spec 49 17 3286
subst 3514 7470 0 7471 3286
mp 3105 7469 7472
subst 1068 1 0 7473 3298
spec 102 5 3286
subst 1122 0 1 7474 7475
intro 7476
intro 7477
gen 7478
gen 7479
gen 7480
subst 3112 0 1 3457 7481
mp 3112 3286 7482
intro 7483
mp 207 7468 7484
intro 7485
dne 7486
intro 7487
imp 136 201
imp 854 7489
spec 5583 5 5584
spec 7490 17 7491
mp 249 7492 3286
= 779 6
imp 7494 89
all 7495
imp 7496 89
imp 7497 136
spec 393 5 3286
spec 7498 17 7499
mp 700 7500 3286
mp 501 7493 7501
mp 541 7354 7502
intro 7503
gen 7504
mp 5543 7488 7505
intro 7506
gen 7507
intro 7508
gen 7509
mp 5562 5594 7510
mp 5544 5559 7511
mp 3113 5541 7512
intro 7513
imp 3094 345
imp 7515 89
imp 7516 89
imp 272 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
= 676 259
imp 7526 89
all 7527
imp 7528 89
+ 264 142
= 17 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
imp 7537 89
imp 3094 7538
imp 7539 89
imp 7540 89
imp 272 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 3105 119
imp 7549 7550
all 7551
imp 1965 3091
all 7553
all 7554
imp 7555 2040
imp 7556 89
imp 7557 89
imp 272 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7555 1997
imp 7567 89
imp 7568 89
imp 272 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 119
imp 7566 7578
all 7579
all 7580
spec 2056 0 3286
spec 7581 0 7582
spec 7552 1 7583
spec 7551 0 7584
mp 3105 7585 3286
mp 7525 7586 3458
intro 7587
gen 7588
mp 3107 7514 7589
intro 7590
imp 907 2988
all 7592
all 7593
imp 7594 927
imp 7595 89
imp 7596 89
imp 272 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 938 7605
all 7606
imp 3078 7607
all 7608
= 59 2970
imp 7610 89
all 7611
imp 7612 89
imp 7613 302
all 7614
imp 7615 322
imp 7615 89
imp 7617 336
imp 7618 89
imp 7616 7619
imp 7620 89
imp 291 7621
imp 276 7622
all 7623
all 7624
imp 7625 1947
imp 7626 89
imp 7627 89
imp 272 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 1958 7636
all 7637
ind 3078
imp 276 2988
all 7640
all 7641
imp 7642 1947
imp 7643 89
imp 7644 89
imp 272 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 1934 345
imp 7654 89
imp 7655 89
imp 272 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 276 884
all 7665
all 7666
imp 7667 345
imp 7668 89
imp 7669 89
imp 272 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7667 1947
imp 7679 89
imp 7680 89
imp 272 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 3418
imp 7678 7690
imp 276 1978
all 7692
all 7693
imp 7694 7538
imp 7695 89
imp 7696 89
imp 272 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7694 1947
imp 7706 89
imp 7707 89
imp 272 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 119
imp 7705 7717
all 7718
imp 2583 2040
imp 7720 89
imp 7721 89
imp 272 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 2594 119
imp 7730 7731
all 7732
all 7733
spec 2056 5 3286
spec 7734 0 7735
spec 7719 0 7736
spec 7691 1 7737
spec 356 5 3286
mp 7664 7738 7739
mp 1958 7740 3286
spec 356 69 3286
subst 7653 0 1 7741 7742
intro 7743
gen 7744
mp 7638 7639 7745
imp 2008 89
all 7747
imp 797 2580
all 7749
all 7750
imp 7751 888
imp 7752 89
imp 7753 89
imp 272 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
spec 978 17 3286
spec 7765 5 7766
imp 2062 2377
all 7768
all 7769
= 676 2068
imp 7771 89
all 7772
imp 7773 89
+ 2073 142
= 17 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7774 7780
imp 7781 89
imp 7782 89
imp 7770 7783
imp 7784 89
imp 7785 89
imp 272 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 1965 2377
all 7795
all 7796
imp 7797 1997
imp 7798 89
imp 7799 89
imp 272 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 2633 2750
imp 7809 89
imp 7810 89
imp 272 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 2065 7783
imp 7820 89
imp 7821 89
imp 272 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 2597 2556
imp 7831 89
imp 7832 89
imp 272 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 494 301
imp 296 7842
all 7843
imp 7844 2094
imp 7844 89
imp 7846 1068
imp 7847 89
imp 7845 7848
imp 7849 89
imp 2761 7850
imp 7841 7851
imp 4153 4202
all 7853
all 7854
imp 7855 4252
imp 7856 89
imp 7857 89
imp 272 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
= 184 5405
imp 7867 89
all 7868
imp 7869 89
imp 7870 4202
all 7871
all 7872
s 2058
* 7874 5
s 7875
= 779 7876
imp 7877 89
all 7878
imp 7879 89
* 1 7876
+ 7881 127
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7880 7887
imp 7888 89
imp 7889 89
imp 7873 7890
imp 7891 89
imp 7892 89
imp 272 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 296 301
imp 1922 7902
all 7903
imp 7904 2094
imp 7904 89
imp 7906 1068
imp 7907 89
imp 7905 7908
imp 7909 89
imp 7901 7910
imp 7866 7911
all 7912
imp 1965 5401
all 7914
all 7915
imp 7916 2040
imp 7917 89
imp 7918 89
imp 272 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 2062 5401
all 7928
all 7929
imp 7930 2082
imp 7931 89
imp 7932 89
imp 272 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 875 2009
all 7942
imp 7943 2094
imp 7943 89
imp 7945 1068
imp 7946 89
imp 7944 7947
imp 7948 89
imp 7941 7949
imp 7927 7950
all 7951
all 7952
spec 2104 127 3286
spec 7953 17 7954
spec 7913 1 7955
spec 7852 5 7956
mp 2008 7957 3286
mp 7830 7958 3286
mp 2014 3286 3286
intro 7960
intro 7961
mp 2016 7959 7962
intro 7963
dne 7964
mp 2013 7965 3286
subst 1047 5 1 7966 5195
= 59 2992
imp 7968 89
all 7969
imp 7970 89
imp 7971 2009
all 7972
imp 7973 89
imp 2540 4697
imp 7975 89
imp 7976 89
imp 272 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
= 59 5689
imp 7986 89
all 7987
imp 7988 89
imp 7989 7842
all 7990
imp 7991 89
imp 7992 7819
imp 7985 7993
imp 907 6161
all 7995
all 7996
imp 7997 927
imp 7998 89
imp 7999 89
imp 272 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 7617 8008
imp 6983 8009
all 8010
spec 942 1177 3286
spec 8011 17 8012
spec 7994 1 8013
mp 7808 8014 3286
= 1151 5739
imp 8016 89
all 8017
imp 8018 89
= 1238 2992
imp 8020 89
all 8021
imp 8022 89
imp 7989 2106
all 8024
imp 296 2106
all 8026
imp 8025 8027
imp 8023 8028
imp 1922 2106
all 8030
imp 2108 8031
imp 6567 8032
all 8033
spec 2114 127 3286
spec 8034 1177 8035
spec 8029 17 8036
= 2908 1177
spec 8017 142 3286
= 1 5739
refl 1177
law 8041
subst 8040 1177 2908 7174 8042
mp 8038 8039 8043
intro 8044
mp 8019 8037 8045
mp 7973 8046 3286
mp 2011 3286 8047
intro 8048
mp 7974 8015 8049
subst 7819 1 5 7967 8050
mp 7794 3286 8051
intro 8052
mp 2012 3286 3286
intro 8054
intro 8055
mp 2016 7959 8056
intro 8057
dne 8058
mp 2011 8059 3286
subst 1047 5 208 8060 5195
= 945 2636
imp 8062 89
all 8063
imp 8064 89
+ 2641 424
= 17 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 89
imp 2633 8074
imp 8075 89
imp 8076 89
imp 272 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 7991 8085
imp 7985 8086
imp 7997 958
imp 8088 89
imp 8089 89
imp 272 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 7615 8098
imp 6983 8099
all 8100
spec 973 1177 3286
spec 8101 17 8102
spec 8087 1 8103
mp 7808 8104 3286
imp 296 2009
all 8106
imp 8107 2013
imp 8108 89
imp 7973 8109
imp 8109 7973
imp 8111 89
imp 8110 8112
imp 8027 89
imp 8031 8114
imp 8115 89
imp 8025 8116
imp 8116 8025
imp 8118 89
imp 8117 8119
imp 8120 89
= 59 6799
imp 8122 89
all 8123
imp 8124 89
imp 8125 2106
all 8126
imp 875 2106
all 8128
imp 8129 2336
imp 8130 89
imp 8127 8131
imp 8131 8127
imp 8133 89
imp 8132 8134
imp 8135 89
all 8136
spec 2345 142 3286
spec 8137 127 8138
spec 8121 17 8139
mp 8111 3286 3286
intro 8141
intro 8142
mp 8113 8140 8143
intro 8144
dne 8145
= 1238 142
imp 8147 89
all 8148
imp 8149 89
= 1395 490
imp 8151 89
all 8152
imp 8153 89
imp 8027 8031
imp 8154 8155
= 6111 17
imp 8157 89
all 8158
imp 8159 89
imp 2108 8129
imp 8160 8161
all 8162
spec 2114 142 3286
spec 8163 127 8164
spec 8156 17 8165
mp 8150 8166 3286
mp 2011 8167 3286
mp 8107 3286 8168
mp 2011 8169 3286
intro 8170
mp 8109 8146 8171
mp 7973 8105 8172
subst 7819 208 5 8061 8173
mp 7794 3286 8174
intro 8175
mp 2013 8053 8176
intro 8177
dne 8178
intro 8179
imp 2597 4697
imp 8181 89
imp 8182 89
imp 272 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 7985
spec 8192 1 3286
mp 2008 8193 3286
mp 7808 8180 8194
mp 7794 3286 8195
intro 8196
gen 8197
mp 7748 7767 8198
intro 8199
dne 8200
intro 8201
gen 8202
intro 8203
gen 8204
mp 7609 7746 8205
intro 8206
gen 8207
gen 8208
mp 3082 7591 8209
intro 8210
= 5889 5692
imp 8212 89
all 8213
imp 8214 89
+ 5697 5887
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 89
imp 5688 8224
imp 8225 89
imp 8226 89
imp 272 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
+ 5943 17
= 42 8236
+ 2270 1
= 8 8238
= 5 2270
imp 8239 8240
spec 40 1 3286
spec 39 5943 8242
spec 8241 17 8243
= 1296 1
* 1 127
+ 2270 127
= 8246 8247
= 1 183
refl 6
law 8250
subst 8249 6 142 3286 8251
refl 142
law 8253
subst 4434 142 6 8252 8254
= 277 1
* 4759 17
+ 51 17
* 8258 127
= 8259 1
+ 17 5943
+ 1 127
= 128 8262
spec 15 17 3286
spec 8263 5943 8264
+ 7451 5943
* 51 127
+ 8267 2270
+ 1 2270
= 8268 8269
refl 8266
law 8271
subst 8270 7451 17 7452 8272
* 8258 1
+ 55 70
= 8274 8275
spec 4873 5 4874
spec 8276 17 8277
subst 8260 8266 8261 8273 8278
subst 8260 8261 8236 8265 8279
= 277 8246
= 183 1
= 25 42
spec 15 5 3286
spec 8283 51 8284
+ 17 51
= 1 8286
= 8286 1
+ 17 0
s 8289
= 8290 208
add0 5
law 8292
refl 4535
law 8294
subst 8291 4534 5 8293 8295
addS 5 0
law 8297
subst 8288 4535 6 8296 8298
refl 4529
law 8300
subst 8287 4529 6 8299 8301
subst 8282 4529 4759 8285 8302
* 6 17
refl 8304
law 8305
subst 8281 6 4759 8303 8306
subst 8256 8257 8236 8280 8307
subst 8248 6 142 8255 8308
imp 8150 89
imp 5770 89
imp 8154 89
= 8262 7156
imp 7087 8313
imp 6600 8314
imp 8312 8315
imp 8311 8316
= 6111 292
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
= 13 1393
imp 6649 8323
imp 7268 8324
imp 8322 8325
imp 6127 8326
all 8327
= 6139 127
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
= 13 6519
imp 7322 8334
imp 2969 8335
imp 8333 8336
imp 6138 8337
all 8338
all 8339
spec 3028 142 3286
spec 8340 127 8341
spec 8328 17 8342
spec 8317 1 8343
mp 4440 8344 3286
mp 8310 8345 3286
mp 4149 8346 3286
mp 5717 8347 3286
subst 8245 161 8236 8309 8348
mp 8237 8244 8349
subst 7087 1 5943 8350 3286
mp 8235 3286 8351
intro 8352
gen 8353
mp 5719 5738 8354
intro 8355
dne 8356
intro 8357
intro 8358
intro 8359
intro 8360
gen 8361
gen 8362
gen 8363
gen 8364
mp 3062 8211 8365
intro 8366
imp 2974 884
all 8368
all 8369
s 6462
+ 8371 1
= 8372 2995
imp 8373 89
all 8374
imp 8375 89
+ 3000 6462
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 89
imp 8370 8385
imp 8386 89
imp 8387 89
imp 272 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
+ 127 142
s 8397
+ 8398 1
= 8399 2995
imp 8400 89
all 8401
imp 8402 89
+ 3000 8397
= 17 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8411 89
imp 8370 8412
imp 8413 89
imp 8414 89
imp 272 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 5685 1978
all 8424
all 8425
+ 142 490
s 8427
+ 8428 1
= 8429 5692
imp 8430 89
all 8431
imp 8432 89
+ 5697 8427
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 8441 89
imp 8426 8442
imp 8443 89
imp 8444 89
imp 272 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8426 5706
imp 8454 89
imp 8455 89
imp 272 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
+ 5 17
= 8465 1
imp 8464 8466
imp 8453 8467
imp 6079 2580
all 8469
all 8470
imp 8471 6099
imp 8472 89
imp 8473 89
imp 272 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8471 7076
imp 8483 89
imp 8484 89
imp 272 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 119
imp 8482 8494
all 8495
spec 7445 474 7446
spec 8496 13 8497
spec 8468 163 8498
= 676 5692
imp 8500 89
all 8501
imp 8502 89
+ 5697 142
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
imp 8511 89
imp 5688 8512
imp 8513 89
imp 8514 89
imp 272 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
= 2415 5692
imp 8524 89
all 8525
imp 8526 89
+ 5697 2413
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 8535 89
imp 8426 8536
imp 8537 89
imp 8538 89
imp 272 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 4708 8547
imp 8523 8548
= 2415 6085
imp 8550 89
all 8551
imp 8552 89
+ 6090 2413
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 8471 8562
imp 8563 89
imp 8564 89
imp 272 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 4183 8573
imp 6110 8574
all 8575
* 2523 636
= 184 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 6161
all 8582
all 8583
* 837 490
s 8585
* 8586 5
s 8587
= 676 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 142
= 17 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
imp 8601 89
imp 8584 8602
imp 8603 89
imp 8604 89
imp 272 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8581 4202
all 8614
all 8615
= 2415 8588
imp 8617 89
all 8618
imp 8619 89
+ 8593 2413
= 17 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
imp 8628 89
imp 8616 8629
imp 8630 89
imp 8631 89
imp 272 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 7441 8640
imp 8613 8641
all 8642
all 8643
imp 5788 89
* 5868 837
= 59 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 302
all 8651
imp 8652 322
imp 8652 89
imp 8654 336
imp 8655 89
imp 8653 8656
imp 8657 89
imp 291 8658
imp 7276 8659
all 8660
all 8661
= 676 7297
imp 8663 89
all 8664
imp 8665 89
+ 7302 142
= 17 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8666 8672
imp 8673 89
imp 8674 89
imp 8662 8675
imp 8676 89
imp 8677 89
imp 272 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 7276 1978
all 8687
all 8688
= 2415 7297
imp 8690 89
all 8691
imp 8692 89
+ 7302 2413
= 17 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
imp 8701 89
imp 8689 8702
imp 8703 89
imp 8704 89
imp 272 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 2008 8713
imp 8686 8714
all 8715
all 8716
all 8717
imp 8645 8718
imp 4440 8719
spec 2805 127 3286
spec 8720 17 8721
mp 2954 8722 3286
mp 2955 8723 3286
spec 8644 17 8724
spec 8576 1 8725
spec 8549 5 8726
mp 3020 8727 3286
mp 2969 8728 3286
mp 8423 8499 8729
* 490 804
= 184 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 1978
all 8736
all 8737
* 127 292
s 8739
* 8740 5
s 8741
= 6194 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 2911
= 17 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
imp 8755 89
imp 8738 8756
imp 8757 89
imp 8758 89
imp 272 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 5236 2580
all 8768
all 8769
= 2910 5257
imp 8771 89
all 8772
imp 8773 89
+ 5262 2908
= 17 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
imp 8782 89
imp 8770 8783
imp 8784 89
imp 8785 89
imp 272 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
all 8794
imp 4708 8795
spec 2942 17 3286
spec 8796 5 8797
mp 2969 8798 3286
spec 8767 127 8799
mp 8396 8730 8800
intro 8801
intro 8802
intro 8803
intro 8804
gen 8805
gen 8806
gen 8807
gen 8808
mp 3029 8367 8809
intro 8810
* 677 636
= 184 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 884
all 8817
all 8818
+ 546 1
* 506 5
s 8821
= 8820 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 545
= 17 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
imp 8835 89
imp 8819 8836
imp 8837 89
imp 8838 89
imp 272 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 2939 8847
all 8848
* 0 292
= 184 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 1931
all 8855
all 8856
* 0 127
s 8858
+ 8859 1
* 0 142
s 8861
* 8862 5
s 8863
= 8860 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 8858
= 17 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
imp 8877 89
imp 8857 8878
imp 8879 89
imp 8880 89
imp 272 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
ind 2939
imp 629 884
all 8891
all 8892
+ 8862 1
= 8894 3430
imp 8895 89
all 8896
imp 8897 89
+ 3435 8861
= 17 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8898 8904
imp 8905 89
imp 8906 89
imp 8893 8907
imp 8908 89
imp 8909 89
imp 272 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
= 1 7470
spec 49 5 3286
refl 1344
law 8921
subst 8919 1344 0 8920 8922
= 1 1344
spec 49 1 3286
refl 48
law 8926
subst 8924 48 0 8925 8927
subst 7689 0 48 8928 7739
subst 8918 0 1344 8923 8929
mp 8889 8890 8930
imp 629 1978
all 8932
all 8933
* 675 490
s 8935
+ 8936 1
= 8937 3430
imp 8938 89
all 8939
imp 8940 89
+ 3435 8935
= 17 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
imp 8949 89
imp 8934 8950
imp 8951 89
imp 8952 89
imp 272 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
+ 17 6551
* 208 17
* 5 127
+ 127 8964
= 8965 1
+ 6551 17
* 6 127
= 1 8968
= 8968 1
* 257 17
* 4759 127
= 8972 1
spec 8263 6551 8264
+ 7451 6551
+ 8267 8964
+ 1 8964
= 8976 8977
refl 8975
law 8979
subst 8978 7451 17 7452 8980
spec 4873 1 4874
spec 4872 17 8982
subst 8973 8975 8962 8981 8983
subst 8973 8962 8967 8974 8984
= 8968 8246
refl 8963
law 8987
subst 8986 208 257 4548 8988
subst 8970 8971 8967 8985 8989
subst 8969 8963 8967 8990 8988
subst 8966 8967 8963 8991 8974
* 292 804
+ 804 8993
= 184 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 1978
all 8999
all 9000
+ 292 6450
s 9002
* 9003 5
s 9004
= 779 9005
imp 9006 89
all 9007
imp 9008 89
* 1 9005
+ 9010 127
= 17 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9009 9016
imp 9017 89
imp 9018 89
imp 9001 9019
imp 9020 89
imp 9021 89
imp 272 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
+ 5 64
* 208 5
= 8261 1
+ 64 5
= 1 8304
= 8304 1
* 257 5
= 8257 1
spec 8283 64 8284
+ 258 64
+ 1 5943
= 8266 9041
spec 56 5 3286
refl 9040
law 9044
subst 9042 258 5 9043 9045
spec 4872 5 8982
subst 9038 9040 9031 9046 9047
subst 9038 9031 9034 9039 9048
= 8304 6551
refl 9032
law 9051
subst 9050 208 257 4548 9052
subst 9036 9037 9034 9049 9053
subst 9035 9032 9034 9054 9052
subst 9033 9034 9032 9055 9039
= 184 8993
imp 9057 89
all 9058
imp 9059 89
imp 9060 1978
all 9061
all 9062
s 6450
* 9064 5
s 9065
= 779 9066
imp 9067 89
all 9068
imp 9069 89
* 1 9066
+ 9071 127
= 17 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9070 9077
imp 9078 89
imp 9079 89
imp 9063 9080
imp 9081 89
imp 9082 89
imp 272 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
= 2864 9005
imp 9092 89
all 9093
imp 9094 89
+ 9010 2862
= 17 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9095 9101
imp 9102 89
imp 9103 89
imp 9001 9104
imp 9105 89
imp 9106 89
imp 272 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9091 9115
+ 837 292
= 184 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 2580
all 9122
all 9123
+ 292 127
s 9125
+ 9126 1
+ 636 142
s 9128
* 9129 5
s 9130
= 9127 9131
imp 9132 89
all 9133
imp 9134 89
* 1 9131
+ 9136 9125
= 17 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9135 9142
imp 9143 89
imp 9144 89
imp 9124 9145
imp 9146 89
imp 9147 89
imp 272 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 7762 9156
all 9157
imp 797 4202
all 9159
all 9160
imp 9161 888
imp 9162 89
imp 9163 89
imp 272 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
+ 2363 292
= 184 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 4202
all 9178
all 9179
+ 804 142
s 9181
* 9182 5
s 9183
= 2864 9184
imp 9185 89
all 9186
imp 9187 89
* 1 9184
+ 9189 2862
= 17 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9188 9195
imp 9196 89
imp 9197 89
imp 9180 9198
imp 9199 89
imp 9200 89
imp 272 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9172 9209
all 9210
all 9211
imp 4708 9212
spec 2898 17 3286
spec 9213 5 9214
mp 2969 9215 3286
spec 9158 6551 9216
spec 9116 64 9217
mp 2939 9218 3286
subst 9030 9031 9032 9056 9219
subst 8961 8962 8963 8992 9220
intro 9221
gen 9222
mp 8849 8931 9223
intro 9224
gen 9225
gen 9226
mp 2943 8811 9227
intro 9228
imp 907 1978
all 9230
all 9231
imp 9232 927
imp 9233 89
imp 9234 89
imp 272 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
+ 804 903
= 184 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 1978
all 9249
all 9250
+ 292 675
s 9252
* 9253 5
s 9254
= 2864 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 2862
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 89
imp 9251 9269
imp 9270 89
imp 9271 89
imp 272 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9243 9280
all 9281
imp 2895 9282
all 9283
+ 636 0
= 184 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 884
all 9290
all 9291
+ 490 0
s 9293
* 9294 5
s 9295
= 2415 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 2413
= 17 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 89
imp 9292 9310
imp 9311 89
imp 9312 89
imp 272 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 7689 9321
all 9322
ind 2895
+ 804 0
= 184 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 1978
all 9330
all 9331
+ 292 0
s 9333
* 9334 5
s 9335
= 2864 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 2862
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 89
imp 9332 9350
imp 9351 89
imp 9352 89
imp 272 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 7694 345
imp 9362 89
imp 9363 89
imp 272 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 7716 3418
imp 9372 9373
imp 276 2580
all 9375
all 9376
imp 9377 7538
imp 9378 89
imp 9379 89
imp 272 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9377 1947
imp 9389 89
imp 9390 89
imp 272 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 119
imp 9388 9400
all 9401
spec 7445 0 7446
spec 9402 0 9403
spec 9374 1 9404
spec 356 17 3286
mp 7678 9405 9406
mp 7689 9407 3286
+ 9294 1
= 9409 3430
imp 9410 89
all 9411
imp 9412 89
+ 3435 9293
= 17 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9413 9419
imp 9420 89
imp 9421 89
imp 8934 9422
imp 9423 89
imp 9424 89
imp 272 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
+ 127 0
= 1 9434
add0 17
law 9436
refl 8289
law 9438
subst 9435 8289 17 9437 9439
= 1 8289
refl 4534
law 9442
subst 9441 4534 5 8293 9443
subst 4708 5 4534 9444 3286
subst 9433 17 8289 9440 9445
subst 9361 0 1 9408 9446
intro 9447
gen 9448
mp 9323 9324 9449
imp 2594 89
all 9451
imp 9172 89
all 9453
imp 9454 89
spec 978 127 3286
spec 9455 5 9456
+ 837 2058
= 184 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 2580
all 9463
all 9464
+ 2866 1
+ 636 677
s 9467
* 9468 5
s 9469
= 9466 9470
imp 9471 89
all 9472
imp 9473 89
* 1 9470
+ 9475 2865
= 17 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9474 9481
imp 9482 89
imp 9483 89
imp 9465 9484
imp 9485 89
imp 9486 89
imp 272 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
+ 837 636
= 184 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 2580
all 9501
all 9502
+ 636 490
s 9504
* 9505 5
s 9506
= 9127 9507
imp 9508 89
all 9509
imp 9510 89
* 1 9507
+ 9512 9125
= 17 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9511 9518
imp 9519 89
imp 9520 89
imp 9503 9521
imp 9522 89
imp 9523 89
imp 272 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 8107 89
+ 2363 2626
= 184 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 4202
all 9539
all 9540
+ 636 127
s 9542
+ 9543 1
s 9244
* 9545 5
s 9546
= 9544 9547
imp 9548 89
all 9549
imp 9550 89
* 1 9547
+ 9552 9542
= 17 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9551 9558
imp 9559 89
imp 9560 89
imp 9541 9561
imp 9562 89
imp 9563 89
imp 272 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 8107 209
imp 9533 119
imp 9574 89
imp 9573 9575
imp 2062 2580
all 9577
all 9578
imp 9579 7783
imp 9580 89
imp 9581 89
imp 272 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 2522 4202
all 9591
all 9592
imp 9593 2556
imp 9594 89
imp 9595 89
imp 272 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 2630 4202
all 9605
all 9606
imp 9607 2750
imp 9608 89
imp 9609 89
imp 272 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 1922 7842
all 9619
imp 9620 2094
imp 9620 89
imp 9622 1068
imp 9623 89
imp 9621 9624
imp 9625 89
imp 9618 9626
imp 9604 9627
imp 4153 5401
all 9629
all 9630
imp 9631 4252
imp 9632 89
imp 9633 89
imp 272 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 7870 5401
all 9643
all 9644
imp 9645 7890
imp 9646 89
imp 9647 89
imp 272 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 875 7902
all 9657
imp 9658 2094
imp 9658 89
imp 9660 1068
imp 9661 89
imp 9659 9662
imp 9663 89
imp 9656 9664
imp 9642 9665
all 9666
= 59 5868
imp 9668 89
all 9669
imp 9670 89
imp 9671 302
all 9672
imp 9673 322
imp 9673 89
imp 9675 336
imp 9676 89
imp 9674 9677
imp 9678 89
imp 291 9679
imp 1965 9680
all 9681
all 9682
imp 9683 2040
imp 9684 89
imp 9685 89
imp 272 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 2062 9680
all 9695
all 9696
imp 9697 2082
imp 9698 89
imp 9699 89
imp 272 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 1969 2009
all 9709
imp 9710 2094
imp 9710 89
imp 9712 1068
imp 9713 89
imp 9711 9714
imp 9715 89
imp 9708 9716
imp 9694 9717
all 9718
all 9719
spec 2104 142 3286
spec 9720 17 9721
spec 9667 1 9722
spec 9628 5 9723
mp 2594 9724 3286
mp 9590 9725 3286
mp 9574 3286 3286
intro 9727
intro 9728
mp 9576 9726 9729
intro 9730
dne 9731
mp 9533 9732 3286
subst 1047 5 1 9733 5195
imp 629 4202
all 9735
all 9736
+ 9129 1
= 9738 3430
imp 9739 89
all 9740
imp 9741 89
+ 3435 9128
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
imp 9737 9751
imp 9752 89
imp 9753 89
imp 272 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
s 148
+ 142 183
= 2863 1
+ 51 1234
+ 490 424
= 1 9767
= 9767 1
+ 142 8258
+ 51 127
+ 490 9771
= 9772 1
+ 51 148
+ 51 2862
= 9775 257
+ 490 1
+ 1 490
= 9777 9778
spec 15 142 3286
spec 9779 17 9780
refl 9774
law 9782
subst 9776 148 1234 9781 9783
+ 490 257
+ 51 9777
= 9785 9786
+ 292 8
+ 292 1
+ 5 9789
= 9788 9790
all 9791
spec 34 142 3286
spec 9792 51 9793
spec 9787 17 9794
subst 9773 9774 9766 9784 9795
= 9767 9777
= 424 1
spec 8263 51 8264
+ 127 51
= 1 9800
= 9800 1
s 9434
= 9803 208
refl 8290
law 9805
subst 9804 8289 17 9437 9806
addS 17 0
law 9808
subst 9802 8290 183 9807 9809
refl 8286
law 9811
subst 9801 8286 183 9810 9812
subst 9798 8286 8258 9799 9813
refl 9764
law 9815
subst 9797 183 8258 9814 9816
subst 9769 9770 9766 9796 9817
subst 9768 9764 9766 9818 9816
+ 1234 51
+ 127 490
+ 9821 51
= 9822 1
+ 51 142
+ 17 9824
+ 127 257
+ 51 128
= 9826 9827
+ 142 8
+ 5 143
= 9829 9830
all 9831
spec 34 17 3286
spec 9832 51 9833
spec 9828 142 9834
+ 142 51
+ 17 9836
+ 490 51
+ 127 9838
= 9839 128
spec 9779 51 9780
refl 9837
law 9842
subst 9840 9836 9824 9841 9843
+ 9821 1
+ 127 9777
= 9845 9846
+ 142 5
+ 9848 1
= 9849 9829
all 9850
spec 23 17 3286
spec 9851 142 9852
spec 9847 51 9853
subst 9823 9837 9825 9844 9854
subst 9823 9825 9766 9835 9855
s 1234
= 1 9822
+ 1234 0
s 9859
+ 9821 0
s 9861
= 9862 208
add0 1234
law 9864
refl 9860
law 9866
subst 9863 9859 1234 9865 9867
addS 1234 0
law 9869
subst 9823 9860 9857 9868 9870
refl 9820
law 9872
subst 9858 9820 9857 9871 9873
= 2863 208
refl 9763
law 9876
subst 9875 148 1234 9781 9877
subst 9765 9857 9820 9874 9878
subst 9765 9820 9766 9856 9879
subst 9765 9766 9764 9819 9880
+ 2363 804
s 9882
= 184 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 4202
all 9888
all 9889
s 2854
s 9891
* 9892 5
s 9893
= 779 9894
imp 9895 89
all 9896
imp 9897 89
* 1 9894
+ 9899 127
= 17 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 9898 9905
imp 9906 89
imp 9907 89
imp 9890 9908
imp 9909 89
imp 9910 89
imp 272 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
refl 128
law 9920
= 59 2865
imp 9922 89
all 9923
imp 9924 89
imp 9925 301
imp 296 9926
all 9927
imp 9928 89
= 184 9882
imp 9930 89
all 9931
imp 9932 89
imp 9933 4202
all 9934
all 9935
* 9891 5
s 9937
= 779 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 127
= 17 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
imp 9951 89
imp 9936 9952
imp 9953 89
imp 9954 89
imp 272 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
= 59 9504
imp 9964 89
all 9965
imp 9966 89
imp 9967 301
imp 1922 9968
all 9969
imp 9970 89
imp 9971 9919
imp 9963 9972
imp 797 5401
all 9974
all 9975
imp 9976 888
imp 9977 89
imp 9978 89
imp 272 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 907 5401
all 9988
all 9989
imp 9990 927
imp 9991 89
imp 9992 89
imp 272 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 879 10001
imp 9987 10002
all 10003
spec 942 142 3286
spec 10004 148 10005
spec 9973 128 10006
mp 9532 10007 3286
imp 9928 8107
imp 8107 9928
imp 10010 89
imp 10009 10011
+ 636 17
= 59 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 301
imp 1922 10018
all 10019
imp 10020 8031
imp 8031 10020
imp 10022 89
imp 10021 10023
imp 10024 89
spec 2824 142 3286
spec 10025 17 10026
mp 10009 3286 3286
intro 10028
intro 10029
mp 10012 10027 10030
intro 10031
dne 10032
mp 9928 10033 3286
mp 8107 3286 10034
intro 10035
mp 9929 10008 10036
subst 9919 128 128 9921 10037
subst 9762 9763 9764 9881 10038
subst 9572 1 5 9734 10039
mp 9495 3286 10040
intro 10041
mp 9573 3286 3286
intro 10043
intro 10044
mp 9576 9726 10045
intro 10046
dne 10047
mp 8107 10048 3286
subst 1047 5 208 10049 5195
+ 636 675
s 10051
+ 10052 1
= 10053 3430
imp 10054 89
all 10055
imp 10056 89
+ 3435 10051
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10065 89
imp 9737 10066
imp 10067 89
imp 10068 89
imp 272 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
s 128
+ 127 208
s 9848
= 10080 1
+ 51 8262
+ 142 6
= 1 10083
= 10083 1
+ 142 4759
= 10086 1
+ 51 9848
= 10088 257
+ 1 142
= 143 10090
spec 15 127 3286
spec 10091 1 10092
refl 9827
law 10094
subst 10089 128 8262 10093 10095
+ 142 257
+ 51 143
= 10097 10098
+ 490 8
+ 5 9777
= 10100 10101
all 10102
spec 34 127 3286
spec 10103 51 10104
spec 10099 1 10105
subst 10087 9827 10082 10096 10106
= 10083 143
refl 10079
law 10109
subst 10108 208 257 4548 10110
subst 10085 9826 10082 10107 10111
subst 10084 10079 10082 10112 10110
+ 8262 51
+ 5 142
+ 10115 51
= 10116 1
+ 1 9771
+ 5 257
= 10119 4761
spec 34 1 3286
spec 33 51 10121
spec 10120 127 10122
+ 1 9800
+ 5 9836
= 10125 8
spec 10091 51 10092
refl 10124
law 10128
subst 10126 9800 9771 10127 10129
+ 10115 1
= 10131 9830
spec 23 1 3286
spec 22 127 10133
spec 10132 51 10134
subst 10117 10124 10118 10130 10135
subst 10117 10118 10082 10123 10136
s 8262
= 1 10116
+ 8262 0
s 10140
+ 10115 0
s 10142
= 10143 208
add0 8262
law 10145
refl 10141
law 10147
subst 10144 10140 8262 10146 10148
addS 8262 0
law 10150
subst 10117 10141 10138 10149 10151
refl 10114
law 10153
subst 10139 10114 10138 10152 10154
= 10080 208
refl 10078
law 10157
subst 10156 128 8262 10093 10158
subst 10081 10138 10114 10155 10159
subst 10081 10114 10082 10137 10160
subst 10081 10082 10079 10113 10161
= 945 9894
imp 10163 89
all 10164
imp 10165 89
+ 9899 424
= 17 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10166 10172
imp 10173 89
imp 10174 89
imp 9890 10175
imp 10176 89
imp 10177 89
imp 272 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 9970 10186
imp 9963 10187
imp 9990 958
imp 10189 89
imp 10190 89
imp 272 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 877 10199
imp 9987 10200
all 10201
spec 973 142 3286
spec 10202 148 10203
spec 10188 128 10204
mp 9532 10205 3286
mp 10010 3286 3286
intro 10207
intro 10208
mp 10012 10027 10209
intro 10210
dne 10211
mp 8107 10212 3286
mp 9928 10206 10213
subst 9919 10078 10079 10162 10214
subst 10077 9763 9764 9881 10215
subst 9572 208 5 10050 10216
mp 9495 3286 10217
intro 10218
mp 9533 10042 10219
intro 10220
dne 10221
intro 10222
imp 9593 4697
imp 10224 89
imp 10225 89
imp 272 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
= 9544 9938
imp 10235 89
all 10236
imp 10237 89
+ 9943 9542
= 17 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
imp 10246 89
imp 9936 10247
imp 10248 89
imp 10249 89
imp 272 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10234 10258
spec 10259 1 3286
mp 2594 10260 3286
mp 9532 10223 10261
mp 9495 3286 10262
intro 10263
gen 10264
mp 9452 9457 10265
intro 10266
dne 10267
intro 10268
gen 10269
intro 10270
gen 10271
mp 9284 9450 10272
intro 10273
gen 10274
gen 10275
mp 2899 9229 10276
intro 10277
= 59 2413
imp 10279 89
all 10280
imp 10281 89
imp 10282 301
imp 615 10283
spec 10284 1 3286
mp 300 10285 3286
= 70 9848
imp 10287 89
all 10288
imp 10289 89
imp 1145 10290
imp 4239 10291
spec 2810 1 3286
spec 2809 17 10293
spec 10292 5 10294
mp 300 10295 3286
mp 409 10296 3286
mp 2815 10286 10297
intro 10298
intro 10299
gen 10300
intro 10301
mp 2819 3286 10302
spec 900 1 3286
mp 300 10304 3286
imp 10290 1145
imp 4239 10306
spec 1126 1 3286
spec 1125 17 10308
spec 10307 5 10309
mp 300 10310 3286
mp 2815 10311 3286
mp 409 10305 10312
intro 10313
intro 10314
gen 10315
intro 10316
mp 2820 10303 10317
intro 10318
gen 10319
gen 10320
mp 2825 10278 10321
intro 10322
= 1151 1269
imp 10324 89
all 10325
imp 10326 89
= 1238 2413
imp 10328 89
all 10329
imp 10330 89
* 142 8
= 10332 1269
spec 10329 8 3286
* 490 18
= 10335 1
+ 1149 1151
* 490 17
+ 10338 1235
= 10339 1
= 1247 143
refl 1161
law 10342
subst 10341 1151 17 3286 10343
+ 1 1235
= 10339 10345
refl 10337
law 10347
subst 10346 1149 127 3286 10348
subst 10340 1161 1269 10344 10349
* 490 25
+ 10338 1238
= 10351 10352
* 292 8
+ 1393 1395
= 10354 10355
all 10356
spec 74 142 3286
spec 10357 5 10358
spec 10353 1 10359
subst 10336 10337 1269 10350 10360
mp 10333 10334 10361
intro 10362
mp 10331 3286 10363
intro 10364
gen 10365
mp 6557 3286 10366
intro 10367
dne 10368
mp 10327 3286 10369
intro 10370
gen 10371
mp 382 3286 10372
intro 10373
dne 10374
intro 10375
intro 10376
gen 10377
gen 10378
gen 10379
mp 2811 10323 10380
intro 10381
* 837 2058
= 184 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 2377
all 10388
all 10389
* 636 677
s 10391
* 10392 5
s 10393
= 676 10394
imp 10395 89
all 10396
imp 10397 89
* 1 10394
+ 10399 142
= 17 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10398 10405
imp 10406 89
imp 10407 89
imp 10390 10408
imp 10409 89
imp 10410 89
imp 272 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10387 1978
all 10420
all 10421
= 2415 10394
imp 10423 89
all 10424
imp 10425 89
+ 10399 2413
= 17 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
imp 10434 89
imp 10422 10435
imp 10436 89
imp 10437 89
imp 272 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 2093 10446
imp 10419 10447
all 10448
all 10449
imp 2443 10450
all 10451
* 804 0
= 184 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 2988
all 10458
all 10459
* 292 0
s 10461
* 10462 5
s 10463
= 676 10464
imp 10465 89
all 10466
imp 10467 89
* 1 10464
+ 10469 142
= 17 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10468 10475
imp 10476 89
imp 10477 89
imp 10460 10478
imp 10479 89
imp 10480 89
imp 272 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10457 884
all 10490
all 10491
= 2415 10464
imp 10493 89
all 10494
imp 10495 89
+ 10469 2413
= 17 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10504 89
imp 10492 10505
imp 10506 89
imp 10507 89
imp 272 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 7689 10516
imp 10489 10517
all 10518
all 10519
ind 2443
imp 7797 2040
imp 10522 89
imp 10523 89
imp 272 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 2415 1983
imp 10533 89
all 10534
imp 10535 89
+ 1988 2413
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 1981 10545
imp 10546 89
imp 10547 89
imp 272 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 7716 10556
imp 10532 10557
all 10558
all 10559
* 5 0
* 17 0
= 1 10562
mul0 5
law 10564
refl 10561
law 10566
subst 10563 10561 0 10565 10567
= 1 18
= 13 5
imp 7642 7538
imp 10571 89
imp 10572 89
imp 272 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 276 2377
all 10582
all 10583
imp 10584 1947
imp 10585 89
imp 10586 89
imp 272 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 206
spec 1960 474 3286
spec 10596 5 10597
mp 10581 10598 3286
subst 1047 5 0 10599 5195
spec 3 1 3286
subst 10570 0 5 10600 10601
refl 8
law 10603
subst 10569 8 1 10602 10604
subst 7716 1 8 10605 3286
intro 10606
intro 10607
gen 10608
gen 10609
subst 10560 0 10561 10568 10610
mp 10520 10521 10611
= 127 208
imp 10613 89
all 10614
spec 213 17 3286
= 0 17
spec 5756 17 5757
spec 4510 17 4515
mp 1073 10619 4517
mp 2350 3286 3286
intro 10621
intro 10622
mp 2355 3286 10623
intro 10624
dne 10625
mp 2350 10620 10626
mp 611 10618 10627
refl 17
law 10629
subst 1028 17 0 3286 10630
mp 10617 10628 10631
intro 10632
mp 2237 10616 10633
* 2363 2626
= 184 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 2537
all 10640
all 10641
* 804 903
s 10643
* 10644 5
s 10645
= 676 10646
imp 10647 89
all 10648
imp 10649 89
* 1 10646
+ 10651 142
= 17 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10650 10657
imp 10658 89
imp 10659 89
imp 10642 10660
imp 10661 89
imp 10662 89
imp 272 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10639 2580
all 10672
all 10673
= 2415 10646
imp 10675 89
all 10676
imp 10677 89
+ 10651 2413
= 17 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
imp 10686 89
imp 10674 10687
imp 10688 89
imp 10689 89
imp 272 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 2761 10698
imp 10671 10699
all 10700
all 10701
imp 1965 6161
all 10703
all 10704
imp 10705 2040
imp 10706 89
imp 10707 89
imp 272 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 7419 10545
imp 10717 89
imp 10718 89
imp 272 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 7901 10727
imp 10716 10728
all 10729
all 10730
+ 163 208
* 127 6
+ 6551 6
* 1 183
= 10734 10735
refl 127
law 10737
subst 2948 127 208 3286 10738
+ 8304 6
= 10740 1
+ 1 9034
+ 51 10742
* 208 6
* 6 183
= 1 10745
= 10745 1
* 257 4759
* 4759 8258
= 10749 1
+ 1 64
+ 4759 10751
+ 5 5943
+ 8258 10753
= 10754 1
+ 5 10751
+ 51 10756
+ 17 10753
+ 51 10758
= 10759 257
= 10758 1
+ 1 9031
+ 5 8261
= 10763 8
refl 10762
law 10765
subst 10764 9031 9034 9039 10766
+ 127 8
+ 5 128
= 10768 10769
all 10770
spec 34 5 3286
spec 10771 1 10772
spec 32 64 10773
subst 10761 10762 10742 10767 10774
refl 10757
law 10776
subst 10760 10756 10742 10775 10777
+ 8258 1
+ 51 25
= 10779 10780
spec 4763 5 4764
spec 10781 10751 10782
subst 10755 10757 10743 10778 10783
* 51 4759
* 1 4759
+ 10785 10786
* 51 8258
* 5 8258
+ 10788 10789
= 10790 1
+ 4759 10786
+ 8258 10789
= 10793 10779
= 10789 1
+ 52 64
+ 4273 5943
= 10797 9041
refl 10796
law 10799
subst 10798 52 1 4326 10800
* 5 257
+ 4273 59
= 10802 10803
spec 74 1 3286
spec 73 51 10805
spec 10804 5 10806
subst 10795 10796 10751 10801 10807
refl 10792
law 10809
subst 10794 10786 10751 10808 10810
+ 1 10789
= 10790 10812
= 10788 1
+ 1593 258
+ 1593 7451
= 10816 1
+ 51 258
+ 51 7451
= 10819 257
refl 10818
law 10821
subst 10820 258 5 9043 10822
+ 1 7451
= 10816 10824
refl 10815
law 10826
subst 10825 1593 51 4837 10827
subst 10817 10818 4759 10823 10828
spec 4849 5 4855
subst 10814 10815 4759 10829 10830
refl 10787
law 10832
subst 10813 10785 4759 10831 10833
subst 10791 10792 10752 10811 10834
spec 4872 4759 8982
subst 10750 10787 10752 10835 10836
subst 10750 10752 10743 10784 10837
* 257 6
* 4759 183
= 10840 4870
refl 10839
law 10842
subst 10841 6 4759 8303 10843
= 10745 10735
refl 10744
law 10846
subst 10845 208 257 4548 10847
subst 10747 10839 10748 10844 10848
subst 10747 10748 10743 10838 10849
subst 10746 10744 10743 10850 10847
+ 9034 257
+ 8236 4759
= 10853 1
+ 51 13
+ 64 10855
+ 51 8465
+ 5943 10857
= 10858 1
+ 64 13
+ 51 10860
+ 5943 8465
+ 51 10862
= 10863 257
+ 5943 8
+ 5943 1
+ 5 10866
= 10865 10867
+ 2270 8
+ 5 8238
= 10869 10870
all 10871
spec 34 64 3286
spec 10872 1 10873
spec 10868 5 10874
refl 10861
law 10876
subst 10864 10860 10742 10875 10877
+ 5943 257
+ 51 10866
= 10879 10880
spec 10872 51 10873
spec 10881 13 10882
subst 10859 10861 10743 10878 10883
+ 64 10119
+ 17 4759
+ 5943 10886
= 10887 10866
= 10886 1
+ 51 18
= 10890 257
spec 8283 1 8284
refl 4761
law 10893
subst 10891 8 13 10892 10894
+ 17 257
= 10896 10780
spec 10771 51 10772
spec 10897 1 10898
subst 10889 4761 10855 10895 10899
refl 10885
law 10901
subst 10888 10119 10855 10900 10902
+ 8236 1
+ 5943 25
= 10904 10905
+ 2270 5
+ 10907 1
= 10908 10869
all 10909
spec 23 64 3286
spec 10910 5 10911
spec 10906 257 10912
subst 10854 10885 10856 10903 10913
subst 10854 10856 10743 10884 10914
+ 9034 208
+ 8236 6
= 10917 10904
refl 10916
law 10919
subst 10918 208 257 4548 10920
+ 1 6
= 10740 10922
+ 9032 208
refl 10924
law 10925
subst 10923 9032 9034 9054 10926
subst 10741 10916 10852 10921 10927
subst 10741 10852 10743 10915 10928
subst 10741 10743 10744 10851 10929
subst 10736 208 127 10739 10930
* 2523 837
+ 10932 2058
= 184 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 6161
all 10938
all 10939
+ 2358 677
s 10941
* 10942 5
s 10943
= 676 10944
imp 10945 89
all 10946
imp 10947 89
* 1 10944
+ 10949 142
= 17 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10948 10955
imp 10956 89
imp 10957 89
imp 10940 10958
imp 10959 89
imp 10960 89
imp 272 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10937 4202
all 10970
all 10971
= 2415 10944
imp 10973 89
all 10974
imp 10975 89
+ 10949 2413
= 17 10977
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 10976 10982
imp 10983 89
imp 10984 89
imp 10972 10985
imp 10986 89
imp 10987 89
imp 272 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 7901 10996
imp 10969 10997
all 10998
all 10999
imp 1186 11000
= 184 2699
imp 11002 89
all 11003
imp 11004 89
imp 11005 2537
all 11006
all 11007
s 2708
* 11009 5
s 11010
= 676 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 142
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
imp 11024 89
imp 11008 11025
imp 11026 89
imp 11027 89
imp 272 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11005 2580
all 11037
all 11038
= 2415 11011
imp 11040 89
all 11041
imp 11042 89
+ 11016 2413
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11043 11049
imp 11050 89
imp 11051 89
imp 11039 11052
imp 11053 89
imp 11054 89
imp 272 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 8191 11063
imp 11036 11064
all 11065
all 11066
= 7 292
imp 11068 89
all 11069
imp 11070 89
* 5388 804
+ 11072 2058
= 184 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 6256
all 11078
all 11079
* 2363 292
+ 11081 677
s 11082
* 11083 5
s 11084
= 676 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 142
= 17 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
imp 11098 89
imp 11080 11099
imp 11100 89
imp 11101 89
imp 272 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 2630 5401
all 11111
all 11112
imp 11113 2750
imp 11114 89
imp 11115 89
imp 272 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11077 5401
all 11125
all 11126
= 2415 11085
imp 11128 89
all 11129
imp 11130 89
+ 11090 2413
= 17 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11131 11137
imp 11138 89
imp 11139 89
imp 11127 11140
imp 11141 89
imp 11142 89
imp 272 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11124 11151
imp 11110 11152
all 11153
all 11154
imp 11071 11155
all 11156
imp 8644 11157
imp 8310 11158
imp 4440 11159
imp 6567 89
= 7 636
imp 11162 89
all 11163
imp 11164 89
+ 7277 2058
= 184 11166
imp 11167 89
all 11168
imp 11169 89
* 5951 2363
= 59 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 302
all 11176
imp 11177 322
imp 11177 89
imp 11179 336
imp 11180 89
imp 11178 11181
imp 11182 89
imp 291 11183
imp 11170 11184
all 11185
all 11186
* 2523 292
+ 11188 677
s 11189
* 11190 5
s 11191
= 676 11192
imp 11193 89
all 11194
imp 11195 89
* 1 11192
+ 11197 142
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
imp 11205 89
imp 11187 11206
imp 11207 89
imp 11208 89
imp 272 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11170 2580
all 11218
all 11219
= 2415 11192
imp 11221 89
all 11222
imp 11223 89
+ 11197 2413
= 17 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 89
imp 11220 11233
imp 11234 89
imp 11235 89
imp 272 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 2761 11244
imp 11217 11245
all 11246
all 11247
imp 11165 11248
all 11249
imp 8717 11250
imp 11161 11251
imp 8311 11252
all 11253
spec 2799 127 3286
spec 11254 17 11255
spec 11160 5 11256
mp 2954 11257 3286
mp 2955 11258 3286
mp 11067 11259 3286
spec 11001 1 11260
imp 4502 201
spec 125 208 3286
spec 11262 127 11263
mp 3030 11264 10739
mp 1000 11261 11265
subst 10731 10732 10733 10931 11266
mp 10702 3286 11267
intro 11268
gen 11269
mp 10615 10634 11270
intro 11271
dne 11272
intro 11273
gen 11274
mp 10452 10612 11275
intro 11276
intro 11277
gen 11278
gen 11279
mp 2806 10382 11280
intro 11281
= 306 142
imp 11283 89
all 11284
imp 11285 89
+ 2699 7874
= 184 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 2537
all 11292
all 11293
+ 2708 2066
s 11295
* 11296 5
s 11297
= 676 11298
imp 11299 89
all 11300
imp 11301 89
* 1 11298
+ 11303 142
= 17 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11302 11309
imp 11310 89
imp 11311 89
imp 11294 11312
imp 11313 89
imp 11314 89
imp 272 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11291 2580
all 11324
all 11325
= 2415 11298
imp 11327 89
all 11328
imp 11329 89
+ 11303 2413
= 17 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11330 11336
imp 11337 89
imp 11338 89
imp 11326 11339
imp 11340 89
imp 11341 89
imp 272 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 2761 11350
imp 11323 11351
all 11352
all 11353
imp 11286 11354
imp 2793 11355
all 11356
+ 2358 51
= 184 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 2377
all 11363
all 11364
+ 2381 51
s 11366
* 11367 5
s 11368
= 676 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 142
= 17 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
imp 11382 89
imp 11365 11383
imp 11384 89
imp 11385 89
imp 272 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11362 1978
all 11395
all 11396
= 2415 11369
imp 11398 89
all 11399
imp 11400 89
+ 11374 2413
= 17 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11401 11407
imp 11408 89
imp 11409 89
imp 11397 11410
imp 11411 89
imp 11412 89
imp 272 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 2093 11421
imp 11394 11422
all 11423
all 11424
imp 611 11425
ind 2793
imp 1965 2537
all 11428
all 11429
imp 11430 2040
imp 11431 89
imp 11432 89
imp 272 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 2583 10545
imp 11442 89
imp 11443 89
imp 272 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 2761 11452
imp 11441 11453
all 11454
all 11455
+ 70 51
s 163
= 11458 1
+ 51 6551
+ 163 51
= 1 11461
= 11461 1
+ 6551 51
+ 8964 1
= 11465 8977
spec 15 6551 3286
spec 11466 51 11467
= 11461 3310
= 379 8246
spec 66 17 3286
spec 11470 1 11471
refl 11457
law 11473
subst 11469 70 6551 11472 11474
subst 11463 11464 11460 11468 11475
subst 11462 11457 11460 11476 11474
s 6551
+ 8964 51
= 1 11479
= 11479 1
+ 6551 0
s 11482
+ 8964 0
s 11484
= 11485 208
add0 6551
law 11487
refl 11483
law 11489
subst 11486 11482 6551 11488 11490
addS 6551 0
law 11492
subst 11481 11483 11478 11491 11493
refl 11464
law 11495
subst 11480 11464 11478 11494 11496
= 11458 208
refl 524
law 11499
subst 11498 70 6551 11472 11500
subst 11459 11478 11464 11497 11501
subst 11459 11464 11460 11468 11502
subst 11459 11460 11457 11477 11503
imp 5630 2537
all 11505
all 11506
= 676 5651
imp 11508 89
all 11509
imp 11510 89
+ 5656 142
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
imp 11519 89
imp 11507 11520
imp 11521 89
imp 11522 89
imp 272 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 5630 2580
all 11532
all 11533
= 2415 5651
imp 11535 89
all 11536
imp 11537 89
+ 5656 2413
= 17 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 89
imp 11534 11547
imp 11548 89
imp 11549 89
imp 272 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 2594 11558
imp 11531 11559
all 11560
all 11561
s 5626
= 184 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 2537
all 11568
all 11569
s 5649
* 11571 5
s 11572
= 676 11573
imp 11574 89
all 11575
imp 11576 89
* 1 11573
+ 11578 142
= 17 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11577 11584
imp 11585 89
imp 11586 89
imp 11570 11587
imp 11588 89
imp 11589 89
imp 272 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 9579 2082
imp 11599 89
imp 11600 89
imp 272 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11567 2580
all 11610
all 11611
= 2415 11573
imp 11613 89
all 11614
imp 11615 89
+ 11578 2413
= 17 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 89
imp 11612 11625
imp 11626 89
imp 11627 89
imp 272 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11609 11636
imp 11598 11637
all 11638
all 11639
imp 11562 11640
imp 2955 11641
imp 2954 11642
imp 7233 89
* 5388 837
= 59 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 302
all 11650
imp 11651 322
imp 11651 89
imp 11653 336
imp 11654 89
imp 11652 11655
imp 11656 89
imp 291 11657
imp 8581 11658
all 11659
all 11660
imp 11661 8602
imp 11662 89
imp 11663 89
imp 272 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 8581 1978
all 11673
all 11674
imp 11675 8629
imp 11676 89
imp 11677 89
imp 272 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 2008 11686
imp 11672 11687
all 11688
all 11689
s 8577
= 184 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 11658
all 11696
all 11697
s 8586
* 11699 5
s 11700
= 676 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 142
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
imp 11714 89
imp 11698 11715
imp 11716 89
imp 11717 89
imp 272 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11695 1978
all 11727
all 11728
= 2415 11701
imp 11730 89
all 11731
imp 11732 89
+ 11706 2413
= 17 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
imp 11741 89
imp 11729 11742
imp 11743 89
imp 11744 89
imp 272 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 2093 11753
imp 11726 11754
all 11755
all 11756
imp 11690 11757
imp 11644 11758
imp 4440 11759
all 11760
spec 2515 17 3286
spec 11761 5 11762
spec 11643 1 11763
mp 2356 11764 3286
mp 2357 11765 3286
mp 2443 11766 3286
subst 11456 524 11457 11504 11767
intro 11768
mp 11426 11427 11769
s 10732
s 208
+ 163 11772
+ 161 6
s 11774
= 11775 1
+ 51 8977
+ 51 11777
+ 161 305
= 1 11779
= 11779 1
+ 8964 4757
+ 51 4759
+ 2265 11783
= 11784 1
+ 8964 257
+ 51 11786
+ 2265 4759
+ 51 11788
= 11789 257
= 11788 1
+ 51 11465
+ 2265 5
+ 51 11793
= 11794 257
+ 2265 1
+ 1 2265
= 11796 11797
spec 15 8964 3286
spec 11798 1 11799
refl 11792
law 11801
subst 11795 11465 8977 11800 11802
+ 2265 257
+ 51 11796
= 11804 11805
+ 2911 8
+ 2911 1
+ 5 11808
= 11807 11809
all 11810
spec 34 8964 3286
spec 11811 51 11812
spec 11806 1 11813
subst 11791 11792 11777 11803 11814
refl 11787
law 11816
subst 11790 11786 11777 11815 11817
spec 11806 257 11813
subst 11785 11787 11778 11818 11819
+ 8964 11772
+ 2265 305
= 11822 11796
= 305 1
+ 257 51
+ 4759 51
= 11826 1
+ 51 3310
+ 51 4529
= 11829 257
refl 11828
law 11831
subst 11830 3310 257 4528 11832
spec 4763 1 4764
spec 4762 51 11834
subst 11827 11828 4757 11833 11835
s 257
= 1 11826
+ 257 0
s 11839
+ 4759 0
s 11841
= 11842 208
add0 257
law 11844
refl 11840
law 11846
subst 11843 11839 257 11845 11847
addS 257 0
law 11849
subst 11827 11840 11837 11848 11850
refl 11825
law 11852
subst 11838 11825 11837 11851 11853
= 305 208
refl 11772
law 11856
subst 11855 208 257 4548 11857
subst 11824 11837 11825 11854 11858
subst 11824 11825 4757 11836 11859
refl 11821
law 11861
subst 11823 11772 4757 11860 11862
+ 1 305
= 11779 11864
= 1151 5514
spec 66 127 3286
spec 11866 5 11867
refl 11773
law 11869
subst 11865 163 8964 11868 11870
subst 11781 11821 11782 11863 11871
subst 11781 11782 11778 11820 11872
subst 11780 11773 11778 11873 11870
+ 11777 51
+ 5 2265
+ 51 11876
+ 11877 51
= 11878 1
+ 8977 51
+ 51 11880
+ 11876 51
+ 51 11882
= 11883 257
= 11882 1
+ 51 8964
+ 1 11886
spec 10120 8964 10122
+ 1 11479
+ 2265 51
+ 5 11890
= 11891 8
spec 11798 51 11799
refl 11889
law 11894
subst 11892 11479 11886 11893 11895
+ 11876 1
+ 5 11796
= 11897 11898
spec 22 8964 10133
spec 11899 51 11900
subst 11885 11889 11887 11896 11901
subst 11885 11887 11777 11888 11902
refl 11881
law 11904
subst 11884 11880 11777 11903 11905
+ 11877 1
+ 51 11897
= 11907 11908
spec 4763 8977 4764
spec 11909 51 11910
subst 11879 11881 11778 11906 11911
s 11777
= 1 11878
+ 11777 0
s 11915
+ 11877 0
s 11917
= 11918 208
add0 11777
law 11920
refl 11916
law 11922
subst 11919 11915 11777 11921 11923
addS 11777 0
law 11925
subst 11879 11916 11913 11924 11926
refl 11875
law 11928
subst 11914 11875 11913 11927 11929
= 11775 208
= 11774 1
+ 8964 208
+ 2265 6
= 11934 11796
refl 11933
law 11936
subst 11935 208 257 4548 11937
= 11774 10922
refl 10732
law 11940
subst 11939 163 8964 11868 11941
subst 11932 11933 11786 11938 11942
subst 11932 11786 11777 11815 11943
refl 11771
law 11945
subst 11931 10732 11777 11944 11946
subst 11776 11913 11875 11930 11947
subst 11776 11875 11778 11912 11948
subst 11776 11778 11773 11874 11949
+ 7156 183
= 59 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 301
imp 494 11956
all 11957
+ 6462 424
= 59 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 301
imp 296 11964
all 11965
+ 10932 2626
= 184 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 6161
all 11972
all 11973
+ 2358 903
s 11975
* 11976 5
s 11977
= 676 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 142
= 17 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
imp 11991 89
imp 11974 11992
imp 11993 89
imp 11994 89
imp 272 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 11971 4202
all 12004
all 12005
= 2415 11978
imp 12007 89
all 12008
imp 12009 89
+ 11983 2413
= 17 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12010 12016
imp 12017 89
imp 12018 89
imp 12006 12019
imp 12020 89
imp 12021 89
imp 272 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 7441 12030
imp 12003 12031
all 12032
all 12033
s 11967
= 184 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 6161
all 12040
all 12041
s 11976
* 12043 5
s 12044
= 676 12045
imp 12046 89
all 12047
imp 12048 89
* 1 12045
+ 12050 142
= 17 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12049 12056
imp 12057 89
imp 12058 89
imp 12042 12059
imp 12060 89
imp 12061 89
imp 272 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12039 4202
all 12071
all 12072
= 2415 12045
imp 12074 89
all 12075
imp 12076 89
+ 12050 2413
= 17 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12077 12083
imp 12084 89
imp 12085 89
imp 12073 12086
imp 12087 89
imp 12088 89
imp 272 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 7441 12097
imp 12070 12098
all 12099
all 12100
imp 12034 12101
imp 11966 12102
imp 2522 6256
all 12104
all 12105
imp 12106 2556
imp 12107 89
imp 12108 89
imp 272 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 7916 1997
imp 12118 89
imp 12119 89
imp 272 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 2522 5401
all 12129
all 12130
imp 12131 2610
imp 12132 89
imp 12133 89
imp 272 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12128 12142
imp 12117 12143
all 12144
all 12145
imp 2630 6256
all 12147
all 12148
imp 12149 2650
imp 12150 89
imp 12151 89
imp 272 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 11113 2677
imp 12161 89
imp 12162 89
imp 272 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12128 12171
imp 12160 12172
all 12173
all 12174
imp 12146 12175
imp 1924 12176
all 12177
imp 2522 11184
all 12179
all 12180
imp 12181 2556
imp 12182 89
imp 12183 89
imp 272 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 2622
all 12193
all 12194
imp 2630 11184
all 12196
all 12197
imp 12198 2650
imp 12199 89
imp 12200 89
imp 272 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 2689
all 12210
all 12211
imp 12195 12212
imp 877 12213
all 12214
all 12215
spec 2697 127 3286
spec 12216 17 12217
spec 12178 10732 12218
spec 12103 6 12219
= 1238 11951
imp 12221 89
all 12222
imp 12223 89
+ 307 1
= 12225 183
imp 12226 89
all 12227
imp 12228 89
spec 196 6 3286
= 9777 183
imp 12231 89
all 12232
imp 12233 89
= 12225 490
imp 12235 89
all 12236
imp 12237 89
= 945 292
imp 12239 89
all 12240
imp 12241 89
= 9789 5
imp 12243 89
all 12244
imp 12245 89
= 945 5
imp 12247 89
all 12248
imp 12249 89
imp 12246 12250
imp 12242 12251
+ 911 1
= 12253 17
imp 12254 89
all 12255
imp 12256 89
= 12253 5
imp 12258 89
all 12259
imp 12260 89
imp 123 12261
imp 12257 12262
all 12263
spec 140 305 3286
spec 12264 142 12265
spec 12252 6 12266
mp 12238 12267 3286
= 6 0
imp 12269 89
= 1238 183
imp 12271 89
all 12272
imp 12273 89
= 1395 5
imp 12275 89
all 12276
imp 12277 89
imp 207 12246
imp 12278 12279
spec 1232 142 3286
spec 12280 6 12281
= 1238 7156
imp 12283 89
all 12284
imp 12285 89
= 1395 6462
imp 12287 89
all 12288
imp 12289 89
+ 6462 5
= 1395 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 12278
imp 12290 12296
= 6111 18
imp 12298 89
all 12299
imp 12300 89
imp 12301 7003
imp 8160 12302
all 12303
spec 1126 142 3286
spec 12304 161 12305
spec 12297 6 12306
= 161 161
spec 12284 17 3286
refl 161
law 12310
mp 12308 12309 12311
intro 12312
mp 12286 12307 12313
mp 12224 12314 3286
mp 12274 12282 12315
nz 5
law 12317
mp 12270 12316 12318
mp 12234 12268 12319
mp 12229 12230 12320
intro 12321
mp 4437 3286 3286
intro 12323
intro 12324
mp 4439 3286 12325
intro 12326
dne 12327
spec 4436 1 12328
mp 494 12329 3286
mp 1538 12330 3286
subst 11963 1 142 12331 3286
mp 12224 12322 12332
intro 12333
dne 12334
intro 12335
intro 12336
gen 12337
mp 11958 12220 12338
= 7 305
imp 12340 89
all 12341
imp 12342 89
= 184 307
imp 12344 89
all 12345
imp 12346 89
= 12225 5
imp 12348 89
all 12349
imp 12350 89
imp 12351 201
imp 12347 12352
spec 5583 11772 5584
spec 12353 127 12354
spec 190 1 3286
spec 189 208 12356
spec 117 1 3286
mp 117 12357 12358
mp 12343 12355 12359
mp 11286 12360 3286
mp 1000 3286 12361
mp 2792 12339 12362
subst 10731 11771 11773 11950 12363
intro 12364
intro 12365
gen 12366
mp 11357 11770 12367
intro 12368
intro 12369
intro 12370
gen 12371
gen 12372
gen 12373
mp 2800 11282 12374
intro 12375
imp 4153 6161
all 12377
all 12378
imp 12379 4172
imp 12380 89
imp 12381 89
imp 272 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 797 6256
all 12393
all 12394
imp 12395 888
imp 12396 89
imp 12397 89
imp 272 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
spec 978 5739 3286
spec 12409 127 12410
+ 490 142
s 12412
+ 12413 1
= 12414 7876
imp 12415 89
all 12416
imp 12417 89
+ 7881 12412
= 17 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12418 12424
imp 12425 89
imp 12426 89
imp 7873 12427
imp 12428 89
imp 12429 89
imp 272 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
= 8399 4158
imp 12439 89
all 12440
imp 12441 89
+ 4163 8397
= 17 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 89
imp 7855 12451
imp 12452 89
imp 12453 89
imp 272 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
s 2363
= 184 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 5401
all 12468
all 12469
s 2626
* 12471 5
s 12472
= 779 12473
imp 12474 89
all 12475
imp 12476 89
* 1 12473
+ 12478 127
= 17 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12477 12484
imp 12485 89
imp 12486 89
imp 12470 12487
imp 12488 89
imp 12489 89
imp 272 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
= 8465 42
imp 7613 7902
all 12500
imp 12501 89
= 17 208
imp 12501 12503
imp 12502 1193
imp 12505 89
imp 12504 12506
imp 7870 6161
all 12508
all 12509
= 4125 7876
imp 12511 89
all 12512
imp 12513 89
+ 7881 490
= 17 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12522 89
imp 12510 12523
imp 12524 89
imp 12525 89
imp 272 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 4189 6256
all 12535
all 12536
imp 12537 7257
imp 12538 89
imp 12539 89
imp 272 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12467 6256
all 12549
all 12550
imp 12551 12487
imp 12552 89
imp 12553 89
imp 272 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 1922 301
imp 2979 12563
all 12564
imp 12565 2094
imp 12565 89
imp 12567 1068
imp 12568 89
imp 12566 12569
imp 12570 89
imp 12562 12571
imp 12548 12572
= 59 6026
imp 12574 89
all 12575
imp 12576 89
imp 12577 302
all 12578
imp 12579 322
imp 12579 89
imp 12581 336
imp 12582 89
imp 12580 12583
imp 12584 89
imp 291 12585
imp 5387 12586
all 12587
all 12588
imp 12589 5421
imp 12590 89
imp 12591 89
imp 272 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
s 2523
= 184 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 12586
all 12606
all 12607
s 5405
* 12609 5
s 12610
= 779 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 127
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
imp 12624 89
imp 12608 12625
imp 12626 89
imp 12627 89
imp 272 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 875 301
imp 2368 12637
all 12638
imp 12639 2094
imp 12639 89
imp 12641 1068
imp 12642 89
imp 12640 12643
imp 12644 89
imp 12636 12645
imp 12600 12646
all 12647
* 6025 5951
= 59 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 302
all 12654
imp 12655 322
imp 12655 89
imp 12657 336
imp 12658 89
imp 12656 12659
imp 12660 89
imp 291 12661
imp 1965 12662
all 12663
all 12664
imp 12665 2040
imp 12666 89
imp 12667 89
imp 272 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 2062 12662
all 12677
all 12678
imp 12679 2082
imp 12680 89
imp 12681 89
imp 272 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 2528 2009
all 12691
imp 12692 2094
imp 12692 89
imp 12694 1068
imp 12695 89
imp 12693 12696
imp 12697 89
imp 12690 12698
imp 12676 12699
all 12700
all 12701
spec 2104 2992 3286
spec 12702 142 12703
spec 12648 1 12704
spec 12573 17 12705
mp 12390 12706 3286
mp 12534 12707 3286
mp 12505 3286 3286
intro 12709
intro 12710
mp 12507 12708 12711
intro 12712
dne 12713
= 1395 5689
imp 12715 89
all 12716
imp 12717 89
= 6111 2970
imp 12719 89
all 12720
imp 12721 89
imp 2979 2106
all 12723
imp 12724 8129
imp 12722 12725
= 6139 17
imp 12727 89
all 12728
imp 12729 89
imp 1969 2106
all 12731
imp 2108 12732
imp 12730 12733
all 12734
spec 2114 490 3286
spec 12735 2992 12736
spec 12726 142 12737
= 6432 2992
spec 12716 292 3286
= 1 5689
refl 2992
law 12742
subst 12741 2992 6432 6446 12743
mp 12739 12740 12744
intro 12745
mp 12718 12738 12746
mp 12501 12747 3286
mp 7904 3286 12748
intro 12749
mp 12502 12714 12750
subst 1028 17 1 12751 10630
refl 13
law 12753
subst 12499 1 17 12752 12754
imp 4189 5401
all 12756
all 12757
imp 12758 4221
imp 12759 89
imp 12760 89
imp 272 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 875 12563
all 12770
imp 12771 89
imp 12772 12498
imp 12769 12773
imp 797 9680
all 12775
all 12776
imp 12777 888
imp 12778 89
imp 12779 89
imp 272 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 907 9680
all 12789
all 12790
imp 12791 927
imp 12792 89
imp 12793 89
imp 272 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 1973 12802
imp 12788 12803
all 12804
spec 942 490 3286
spec 12805 142 12806
spec 12774 13 12807
mp 12462 12808 3286
mp 7906 12809 3286
subst 12498 13 18 12755 12810
mp 12438 3286 12811
intro 12812
s 13
s 8465
= 12815 42
mp 12504 3286 3286
intro 12817
intro 12818
mp 12507 12708 12819
intro 12820
dne 12821
imp 9658 7906
imp 12823 89
imp 12501 12824
imp 12824 12501
imp 12826 89
imp 12825 12827
imp 8129 89
imp 12732 12829
imp 12830 89
imp 12724 12831
imp 12831 12724
imp 12833 89
imp 12832 12834
imp 12835 89
* 2363 127
= 59 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 2106
all 12842
imp 2571 2106
all 12844
imp 12845 2336
imp 12846 89
imp 12843 12847
imp 12847 12843
imp 12849 89
imp 12848 12850
imp 12851 89
all 12852
spec 2345 292 3286
spec 12853 490 12854
spec 12836 142 12855
mp 12826 3286 3286
intro 12857
intro 12858
mp 12828 12856 12859
intro 12860
dne 12861
mp 9658 3286 3286
mp 7904 12863 3286
intro 12864
mp 12824 12862 12865
mp 12501 12822 12866
subst 1028 17 208 12867 10630
= 12815 1
+ 208 5
+ 6 17
= 1 12871
= 12871 1
+ 257 5
spec 4762 5 11834
= 12871 42
refl 12870
law 12877
subst 12876 208 257 4548 12878
subst 12873 12874 10855 12875 12879
subst 12872 12870 10855 12880 12878
+ 13 51
+ 8465 51
= 12883 1
+ 1 4759
spec 10120 5 10122
+ 1 4529
+ 5 8286
= 12888 8
refl 12887
law 12890
subst 12889 4529 4759 8285 12891
+ 8465 1
= 12893 31
spec 22 5 10133
spec 12894 51 12895
subst 12884 12887 12885 12892 12896
subst 12884 12885 10855 12886 12897
= 1 12883
+ 13 0
s 12900
+ 8465 0
s 12902
= 12903 208
add0 13
law 12905
refl 12901
law 12907
subst 12904 12900 13 12906 12908
addS 13 0
law 12910
subst 12884 12901 12814 12909 12911
refl 12882
law 12913
subst 12899 12882 12814 12912 12914
subst 12869 12882 10855 12898 12915
subst 12869 10855 12870 12881 12916
subst 12816 208 17 12868 12917
= 945 12473
imp 12919 89
all 12920
imp 12921 89
+ 12478 424
= 17 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12922 12928
imp 12929 89
imp 12930 89
imp 12470 12931
imp 12932 89
imp 12933 89
imp 272 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12771 12942
imp 12769 12943
imp 12791 958
imp 12945 89
imp 12946 89
imp 272 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 1971 12955
imp 12788 12956
all 12957
spec 973 490 3286
spec 12958 142 12959
spec 12944 13 12960
mp 12462 12961 3286
mp 7904 12962 3286
subst 12498 12814 18 12918 12963
mp 12438 3286 12964
intro 12965
mp 7906 12813 12966
intro 12967
dne 12968
intro 12969
imp 9631 4172
imp 12971 89
imp 12972 89
imp 272 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
= 2415 4207
imp 12982 89
all 12983
imp 12984 89
+ 4212 2413
= 17 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
imp 12993 89
imp 12758 12994
imp 12995 89
imp 12996 89
imp 272 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12981 13005
imp 12548 13006
imp 4189 9680
all 13008
all 13009
imp 13010 4221
imp 13011 89
imp 13012 89
imp 272 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 5387 9680
all 13022
all 13023
= 2415 5407
imp 13025 89
all 13026
imp 13027 89
+ 5412 2413
= 17 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13028 13034
imp 13035 89
imp 13036 89
imp 13024 13037
imp 13038 89
imp 13039 89
imp 272 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13021 13048
imp 12600 13049
all 13050
spec 13051 1 3286
spec 13007 5 13052
mp 12390 13053 3286
mp 9604 13054 3286
mp 12462 12970 13055
mp 12438 3286 13056
intro 13057
gen 13058
mp 12392 12411 13059
intro 13060
dne 13061
intro 13062
intro 13063
gen 13064
gen 13065
intro 13066
intro 13067
gen 13068
gen 13069
gen 13070
gen 13071
mp 2698 12376 13072
intro 13073
= 779 11011
imp 13075 89
all 13076
imp 13077 89
+ 11016 127
= 17 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13078 13084
imp 13085 89
imp 13086 89
imp 11008 13087
imp 13088 89
imp 13089 89
imp 272 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 6983 89
all 13101
imp 13102 89
spec 978 1177 3286
spec 13103 161 13104
s 2699
= 184 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 2580
all 13111
all 13112
s 11009
* 13114 5
s 13115
= 12414 13116
imp 13117 89
all 13118
imp 13119 89
* 1 13116
+ 13121 12412
= 17 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
imp 13129 89
imp 13113 13130
imp 13131 89
imp 13132 89
imp 272 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 7855 4172
imp 13142 89
imp 13143 89
imp 272 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 9987 89
all 13155
imp 13156 89
spec 978 142 3286
spec 13157 127 13158
s 10932
= 184 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 4202
all 13165
all 13166
+ 292 490
s 13168
+ 13169 1
s 2444
* 13171 5
s 13172
= 13170 13173
imp 13174 89
all 13175
imp 13176 89
* 1 13173
+ 13178 13168
= 17 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
imp 13186 89
imp 13167 13187
imp 13188 89
imp 13189 89
imp 272 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
= 184 10932
imp 13199 89
all 13200
imp 13201 89
imp 13202 4202
all 13203
all 13204
* 2444 5
s 13206
= 2415 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 2413
= 17 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
imp 13220 89
imp 13205 13221
imp 13222 89
imp 13223 89
imp 272 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
* 5388 2363
s 13233
= 184 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 5401
all 13239
all 13240
s 13106
* 13242 5
s 13243
= 779 13244
imp 13245 89
all 13246
imp 13247 89
* 1 13244
+ 13249 127
= 17 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13248 13255
imp 13256 89
imp 13257 89
imp 13241 13258
imp 13259 89
imp 13260 89
imp 272 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
= 18 8262
= 59 2708
imp 13271 89
all 13272
imp 13273 89
imp 13274 301
imp 7613 13275
all 13276
imp 13277 89
= 127 6
imp 13277 13279
imp 13278 1192
imp 13281 89
imp 13280 13282
imp 13164 6161
all 13284
all 13285
= 5307 13173
imp 13287 89
all 13288
imp 13289 89
+ 13178 292
= 17 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
imp 13298 89
imp 13286 13299
imp 13300 89
imp 13301 89
imp 272 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13202 6161
all 13311
all 13312
= 676 13207
imp 13314 89
all 13315
imp 13316 89
+ 13212 142
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 89
imp 13313 13326
imp 13327 89
imp 13328 89
imp 272 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
= 184 13233
imp 13338 89
all 13339
imp 13340 89
imp 13341 6256
all 13342
all 13343
* 13106 5
s 13345
= 4125 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 490
= 17 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
imp 13359 89
imp 13344 13360
imp 13361 89
imp 13362 89
imp 272 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13238 6256
all 13372
all 13373
imp 13374 13258
imp 13375 89
imp 13376 89
imp 272 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
= 59 2358
imp 13386 89
all 13387
imp 13388 89
imp 13389 301
imp 2979 13390
all 13391
imp 13392 8249
imp 13392 89
imp 13394 1047
imp 13395 89
imp 13393 13396
imp 13397 89
imp 13385 13398
imp 13371 13399
* 5868 2523
= 184 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 12586
all 13406
all 13407
* 13160 5
s 13409
= 676 13410
imp 13411 89
all 13412
imp 13413 89
* 1 13410
+ 13415 142
= 17 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13414 13421
imp 13422 89
imp 13423 89
imp 13408 13424
imp 13425 89
imp 13426 89
imp 272 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
s 13401
= 184 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 12586
all 13441
all 13442
s 13160
* 13444 5
s 13445
= 779 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 127
= 17 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
imp 13459 89
imp 13443 13460
imp 13461 89
imp 13462 89
imp 272 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 4450 301
imp 2368 13472
all 13473
imp 13474 2094
imp 13474 89
imp 13476 1068
imp 13477 89
imp 13475 13478
imp 13479 89
imp 13471 13480
imp 13435 13481
all 13482
spec 12702 6462 12703
spec 13483 5 13484
spec 13400 127 13485
mp 13337 13486 3286
mp 13310 13487 3286
mp 13281 3286 3286
intro 13489
intro 13490
mp 13283 13488 13491
intro 13492
dne 13493
= 6111 2381
imp 13495 89
all 13496
imp 13497 89
= 292 51
= 51 292
spec 3964 292 3965
mp 6120 3286 3286
intro 13502
intro 13503
mp 6126 3286 13504
intro 13505
dne 13506
mp 6120 13501 13507
subst 6121 292 51 3286 6401
mp 13500 13508 13509
intro 13510
= 6111 636
imp 13512 89
all 13513
imp 13514 89
imp 875 13275
= 6111 5689
imp 13517 89
all 13518
imp 13519 89
= 6139 2970
imp 13521 89
all 13522
imp 13523 89
imp 12724 12732
imp 13524 13525
= 6234 17
imp 13527 89
all 13528
imp 13529 89
imp 2108 12845
imp 13530 13531
all 13532
spec 2114 292 3286
spec 13533 2992 13534
spec 13526 6462 13535
= 2992 2992
spec 13518 490 3286
mp 13537 13538 12743
intro 13539
mp 13520 13536 13540
mp 13277 13541 3286
spec 13516 292 13542
spec 92 292 3286
mp 13515 13543 13544
mp 13498 13545 3286
mp 13499 13511 13546
intro 13547
= 6462 6462
spec 13496 142 3286
refl 6462
law 13551
mp 13549 13550 13552
intro 13553
mp 13498 13548 13554
intro 13555
mp 13278 13494 13556
subst 2948 127 5 13557 10738
= 18 25
imp 7904 12503
imp 7906 1193
imp 13561 89
imp 13560 13562
imp 7873 12523
imp 13564 89
imp 13565 89
imp 272 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 12758 7257
imp 13575 89
imp 13576 89
imp 272 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 12771 2094
imp 12772 1068
imp 13587 89
imp 13586 13588
imp 13589 89
imp 12498 13590
imp 13585 13591
imp 13024 5421
imp 13593 89
imp 13594 89
imp 272 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 12605 9680
all 13604
all 13605
imp 13606 12625
imp 13607 89
imp 13608 89
imp 272 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 1969 12637
all 13618
imp 13619 2094
imp 13619 89
imp 13621 1068
imp 13622 89
imp 13620 13623
imp 13624 89
imp 13617 13625
imp 13603 13626
all 13627
= 59 5951
imp 13629 89
all 13630
imp 13631 89
imp 13632 302
all 13633
imp 13634 322
imp 13634 89
imp 13636 336
imp 13637 89
imp 13635 13638
imp 13639 89
imp 291 13640
imp 1965 13641
all 13642
all 13643
imp 13644 2040
imp 13645 89
imp 13646 89
imp 272 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 2062 13641
all 13656
all 13657
imp 13658 2082
imp 13659 89
imp 13660 89
imp 272 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 2571 2009
all 13670
imp 13671 2094
imp 13671 89
imp 13673 1068
imp 13674 89
imp 13672 13675
imp 13676 89
imp 13669 13677
imp 13655 13678
all 13679
all 13680
spec 2104 490 3286
spec 13681 142 13682
spec 13628 1 13683
spec 13592 17 13684
mp 13152 13685 3286
mp 13574 13686 3286
mp 13561 3286 3286
intro 13688
intro 13689
mp 13563 13687 13690
intro 13691
dne 13692
mp 7906 13693 3286
subst 1028 17 1 13694 10630
subst 13559 1 17 13695 10604
subst 13270 5 127 13558 13696
imp 1922 13275
all 13698
imp 13699 89
imp 13341 5401
all 13701
all 13702
= 779 13346
imp 13704 89
all 13705
imp 13706 89
+ 13351 127
= 17 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13707 13713
imp 13714 89
imp 13715 89
imp 13703 13716
imp 13717 89
imp 13718 89
imp 272 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 875 13390
all 13728
imp 13729 89
imp 13730 13269
imp 13727 13731
spec 12805 6462 12806
spec 13732 8 13733
mp 13232 13734 3286
imp 296 12563
all 13736
imp 409 12563
all 13738
imp 8031 13739
spec 2119 142 3286
spec 13740 490 13741
imp 13274 12563
all 13743
= 1238 2381
imp 13745 89
all 13746
imp 13747 89
= 1395 2708
imp 13749 89
all 13750
imp 13751 89
imp 13389 2106
all 13753
imp 13754 8031
imp 13752 13755
spec 8163 6462 8164
spec 13756 490 13757
= 6450 6462
spec 13746 292 3286
= 1 2381
subst 13761 6462 6450 6467 13552
mp 13759 13760 13762
intro 13763
mp 13748 13758 13764
imp 409 12637
all 13766
imp 8129 13767
spec 2119 490 3286
spec 13768 6462 13769
mp 13699 13770 3286
mp 13744 13765 13771
mp 13737 13742 13772
mp 7904 3286 13773
intro 13774
mp 13700 13735 13775
subst 13269 8 1269 13697 13776
mp 13198 3286 13777
intro 13778
s 18
= 13780 8262
= 13780 25
mp 13560 3286 3286
intro 13783
intro 13784
mp 13563 13687 13785
intro 13786
dne 13787
mp 7904 13788 3286
subst 1028 17 208 13789 10630
= 13780 1
+ 5 208
+ 17 6
= 1 13793
= 13793 1
= 13793 25
refl 13792
law 13797
subst 13796 208 257 4548 13798
subst 13795 10119 10855 10900 13799
subst 13794 13792 10855 13800 13798
= 13780 208
refl 9
law 13803
subst 13802 8 13 10892 13804
subst 13791 12814 12882 12915 13805
subst 13791 12882 10855 12898 13806
subst 13791 10855 13792 13801 13807
subst 13782 208 17 13790 13808
subst 13781 5 127 13558 13809
= 945 13244
imp 13811 89
all 13812
imp 13813 89
+ 13249 424
= 17 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13814 13820
imp 13821 89
imp 13822 89
imp 13241 13823
imp 13824 89
imp 13825 89
imp 272 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13729 13834
imp 13727 13835
spec 12958 6462 12959
spec 13836 8 13837
mp 13232 13838 3286
imp 409 13390
all 13840
imp 13754 13841
spec 2119 6462 3286
spec 13842 490 13843
imp 13737 89
imp 12771 13845
imp 13846 89
imp 13744 13847
imp 13847 13744
imp 13849 89
imp 13848 13850
imp 8031 89
imp 12732 13852
imp 13853 89
imp 13754 13854
imp 13854 13754
imp 13856 89
imp 13855 13857
imp 13858 89
spec 12853 142 12854
spec 13859 490 13860
mp 13849 3286 3286
intro 13862
intro 13863
mp 13851 13861 13864
intro 13865
dne 13866
= 6139 636
imp 13868 89
all 13869
imp 13870 89
mp 6135 3286 3286
intro 13872
intro 13873
mp 6137 3286 13874
intro 13875
dne 13876
spec 6134 1 13877
mp 875 13878 3286
mp 1538 13879 3286
subst 875 1 636 13880 3286
mp 13871 3286 13881
intro 13882
dne 13883
intro 13884
intro 13885
gen 13886
mp 12771 3286 13887
spec 13768 142 13769
mp 7904 13889 3286
mp 13737 13888 13890
intro 13891
mp 13847 13867 13892
mp 13744 13844 13893
mp 13699 13839 13894
subst 13269 9 1269 13810 13895
mp 13198 3286 13896
intro 13897
mp 7906 13779 13898
intro 13899
dne 13900
intro 13901
= 2864 13346
imp 13903 89
all 13904
imp 13905 89
+ 13351 2862
= 17 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 89
imp 13703 13915
imp 13916 89
imp 13917 89
imp 272 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 12769 13926
imp 13371 13927
= 779 5407
imp 13929 89
all 13930
imp 13931 89
+ 5412 127
= 17 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 89
imp 13024 13941
imp 13942 89
imp 13943 89
imp 272 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13405 9680
all 13953
all 13954
= 2415 13410
imp 13956 89
all 13957
imp 13958 89
+ 13415 2413
= 17 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13959 13965
imp 13966 89
imp 13967 89
imp 13955 13968
imp 13969 89
imp 13970 89
imp 272 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13952 13979
imp 13435 13980
all 13981
spec 13982 5 3286
spec 13928 1 13983
mp 13337 13984 3286
mp 13152 13985 3286
mp 13232 13902 13986
mp 13198 3286 13987
intro 13988
gen 13989
mp 13154 13159 13990
intro 13991
dne 13992
mp 13141 3286 13993
intro 13994
gen 13995
mp 13100 13105 13996
intro 13997
dne 13998
intro 13999
intro 14000
gen 14001
gen 14002
intro 14003
intro 14004
intro 14005
gen 14006
gen 14007
gen 14008
mp 2516 13074 14009
intro 14010
= 379 474
imp 14012 89
all 14013
imp 14014 89
= 1151 1177
imp 14016 89
all 14017
imp 14018 89
= 59 5739
imp 14020 89
all 14021
imp 14022 89
imp 14023 2106
all 14024
imp 494 2106
all 14026
imp 14025 14027
imp 14019 14028
imp 2108 8027
imp 7233 14030
all 14031
spec 2114 17 3286
spec 14032 69 14033
spec 14029 1 14034
= 69 69
spec 14013 5 3286
refl 69
law 14038
mp 14036 14037 14039
intro 14040
mp 14015 14035 14041
mp 2335 14042 3286
mp 2110 3286 14043
= 70 474
imp 14045 89
all 14046
imp 14047 89
= 379 1177
imp 14049 89
all 14050
imp 14051 89
imp 14025 2110
imp 14052 14053
imp 2108 14027
imp 6558 14055
all 14056
spec 2114 5 3286
spec 14057 69 14058
spec 14054 1 14059
= 5943 69
spec 14046 17 3286
= 1 474
spec 11470 5 11471
subst 14063 69 5943 14064 14039
mp 14061 14062 14065
intro 14066
mp 14048 14060 14067
mp 2335 14068 3286
mp 2108 14044 14069
intro 14070
intro 14071
mp 2339 3286 14072
imp 2333 300
imp 300 2333
imp 14075 89
imp 14074 14076
imp 409 7842
all 14078
imp 409 7902
all 14080
imp 14023 615
imp 615 14023
imp 14083 89
imp 14082 14084
imp 14085 89
imp 14081 14086
* 292 17
= 59 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 409
imp 409 14092
imp 14094 89
imp 14093 14095
imp 14096 89
imp 13739 14097
all 14098
spec 2328 127 3286
spec 14099 17 14100
spec 14087 1 14101
imp 300 7842
all 14103
imp 2110 2108
imp 1452 14105
spec 2114 1 3286
spec 2113 5 14107
spec 14106 127 14108
mp 409 14109 3286
imp 8027 14081
spec 2119 127 3286
spec 14111 5 14112
mp 2518 14113 3286
mp 14104 14110 14114
mp 14079 14102 14115
mp 14074 3286 3286
intro 14117
intro 14118
mp 14077 14116 14119
intro 14120
dne 14121
mp 2333 14122 3286
mp 300 10304 14123
mp 409 14124 3286
intro 14125
intro 14126
gen 14127
intro 14128
mp 2108 3286 3286
intro 14130
intro 14131
mp 2337 3286 14132
intro 14133
dne 14134
mp 2108 14129 14135
intro 14136
mp 2110 3286 3286
intro 14138
intro 14139
mp 2337 3286 14140
intro 14141
dne 14142
mp 2110 14137 14143
intro 14144
mp 2338 14145 3286
intro 14146
mp 2340 14073 14147
intro 14148
gen 14149
gen 14150
gen 14151
mp 2346 14011 14152
intro 14153
imp 2274 409
imp 409 2274
imp 14156 89
imp 14155 14157
= 59 2908
imp 14159 89
all 14160
imp 14161 89
imp 14162 300
imp 300 14162
imp 14164 89
imp 14163 14165
imp 14166 89
imp 14079 14167
= 59 161
imp 14169 89
all 14170
imp 14171 89
imp 14172 615
imp 615 14172
imp 14174 89
imp 14173 14175
imp 14176 89
imp 2117 14177
all 14178
spec 2317 5 3286
spec 14179 17 14180
spec 14168 1 14181
mp 2320 14182 3286
mp 14155 3286 3286
intro 14184
intro 14185
mp 14158 14183 14186
intro 14187
dne 14188
subst 1145 69 5943 14064 3286
mp 2274 14189 14190
intro 14191
mp 2321 3286 14192
= 70 163
imp 14194 89
all 14195
imp 14196 89
imp 1452 14197
spec 390 1 3286
spec 389 5 14199
spec 14198 17 14200
mp 409 14201 3286
subst 1145 5943 69 14065 14202
intro 14203
mp 2322 14193 14204
intro 14205
intro 14206
gen 14207
gen 14208
gen 14209
mp 2329 14154 14210
intro 14211
* 17 51
spec 53 17 3286
= 59 163
imp 14215 89
all 14216
imp 14217 89
imp 300 2293
imp 409 14219
all 14220
imp 14221 89
imp 2289 14222
imp 14223 89
imp 14224 89
imp 97 14225
imp 14226 89
= 55 127
imp 14228 89
all 14229
imp 14230 89
imp 615 2293
imp 300 14232
all 14233
imp 14234 89
imp 14231 14235
imp 14236 89
imp 14237 89
imp 2289 14238
imp 14239 89
* 142 51
= 59 14241
imp 14242 89
all 14243
imp 14244 89
imp 2333 14245
imp 14172 14246
imp 14240 14247
= 55 142
imp 14249 89
all 14250
imp 14251 89
imp 494 2293
imp 615 14253
all 14254
imp 14255 89
imp 14252 14256
imp 14257 89
imp 14258 89
imp 14231 14259
imp 14260 89
= 59 14213
imp 14262 89
all 14263
imp 14264 89
imp 2269 14265
imp 2274 14266
imp 14261 14267
all 14268
imp 296 615
imp 494 14270
all 14271
imp 14272 89
imp 2246 14273
imp 14274 89
imp 14275 89
imp 2250 14276
imp 14277 89
imp 2264 2274
imp 2269 14279
imp 14278 14280
all 14281
all 14282
spec 2281 1 3286
spec 2280 5 14284
spec 14283 51 14285
spec 14269 17 14286
spec 14248 1 14287
spec 2304 1 3286
spec 2303 5 14289
mp 2117 14290 3286
mp 14227 14288 14291
= 6551 70
spec 14216 17 3286
= 1 163
refl 70
law 14296
subst 14295 70 6551 11472 14297
mp 14293 14294 14298
intro 14299
mp 14218 14292 14300
mp 2309 14301 3286
subst 1145 14213 17 14214 14302
intro 14303
mp 2310 3286 14304
= 70 1149
imp 14306 89
all 14307
imp 14308 89
imp 4239 14309
spec 389 17 14199
spec 14310 5 14311
mp 300 14312 3286
intro 14313
mp 2311 14305 14314
intro 14315
intro 14316
gen 14317
gen 14318
gen 14319
mp 2318 14212 14320
intro 14321
spec 97 5 3286
mp 2289 3286 14323
mp 97 3286 5170
spec 2284 1 3286
spec 2283 51 14326
mp 409 10305 3286
mp 301 14327 14328
intro 14329
intro 14330
gen 14331
mp 2296 14325 14332
intro 14333
mp 2299 14324 14334
intro 14335
intro 14336
gen 14337
gen 14338
mp 2305 14322 14339
intro 14340
subst 1122 5 1 3286 4118
intro 14342
gen 14343
gen 14344
mp 2285 14341 14345
intro 14346
= 59 8739
imp 14348 89
all 14349
imp 14350 89
= 59 2911
imp 14352 89
all 14353
imp 14354 89
* 142 636
= 59 14356
imp 14357 89
all 14358
imp 14359 89
= 59 6450
imp 14361 89
all 14362
imp 14363 89
imp 14364 409
imp 14360 14365
all 14366
imp 14367 89
imp 14355 14368
imp 14369 89
imp 14370 89
imp 14351 14371
imp 14372 89
imp 14373 89
all 14374
= 59 8731
imp 14376 89
all 14377
imp 14378 89
imp 14379 2131
all 14380
imp 14381 89
imp 409 14382
imp 14383 89
imp 14384 89
imp 14360 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
* 5 142
spec 2226 14391 3286
spec 14390 8964 14392
= 70 2908
imp 14394 89
all 14395
imp 14396 89
= 379 2911
imp 14398 89
all 14399
imp 14400 89
= 379 8739
imp 14402 89
all 14403
imp 14404 89
mp 14370 3286 3286
intro 14406
intro 14407
mp 14372 3286 14408
intro 14409
dne 14410
mp 14367 3286 3286
intro 14412
intro 14413
mp 14369 14411 14414
intro 14415
dne 14416
spec 14366 17 14417
= 2260 2260
spec 14403 490 3286
refl 2260
law 14421
mp 14419 14420 14422
intro 14423
mp 14405 14418 14424
= 2265 2265
spec 14399 142 3286
refl 2265
law 14428
mp 14426 14427 14429
intro 14430
mp 14401 14425 14431
= 379 5887
imp 14433 89
all 14434
imp 14435 89
= 70 5887
imp 14437 89
all 14438
imp 14439 89
imp 1122 1847
imp 2156 14441
imp 1145 5788
imp 7233 14443
all 14444
spec 1585 17 3286
spec 14445 5 14446
spec 14442 2908 14447
= 379 6450
imp 14449 89
all 14450
imp 14451 89
= 379 14356
imp 14453 89
all 14454
imp 14455 89
= 59 2900
imp 14457 89
all 14458
imp 14459 89
imp 14460 300
imp 14379 14461
= 70 6450
imp 14463 89
all 14464
imp 14465 89
all 14462
imp 14467 89
imp 14466 14468
= 70 14356
imp 14470 89
all 14471
imp 14472 89
imp 14469 89
imp 14474 89
imp 14473 14475
mp 14474 3286 3286
intro 14477
intro 14478
mp 14476 3286 14479
intro 14480
dne 14481
mp 14467 3286 3286
intro 14483
intro 14484
mp 14469 14482 14485
intro 14486
dne 14487
spec 14462 17 14488
mp 14456 14489 3286
mp 14452 14490 3286
mp 383 14448 14491
= 59 6432
imp 14493 89
all 14494
imp 14495 89
* 10338 1
= 14497 1235
imp 14498 89
all 14499
imp 14500 89
imp 1145 14501
* 14088 1
= 14503 1393
imp 14504 89
all 14505
imp 14506 89
imp 1145 14507
all 14508
spec 2235 127 3286
spec 14509 1 14510
spec 14502 142 14511
imp 1922 296
imp 875 14513
= 1238 292
imp 14515 89
all 14516
imp 14517 89
all 14514
imp 14519 89
imp 14518 14520
= 1238 636
imp 14522 89
all 14523
imp 14524 89
imp 14521 89
imp 14526 89
imp 14525 14527
mp 14526 3286 3286
intro 14529
intro 14530
mp 14528 3286 14531
intro 14532
dne 14533
mp 14519 3286 3286
intro 14535
intro 14536
mp 14521 14534 14537
intro 14538
dne 14539
spec 14514 1 14540
* 1149 1
= 14542 14356
imp 14543 89
all 14544
imp 14545 89
imp 2186 89
imp 1361 89
imp 14501 1145
imp 14548 14549
imp 14507 1145
imp 5749 14551
all 14552
spec 2241 127 3286
spec 14553 1 14554
spec 14550 292 14555
mp 14547 14556 3286
= 1 1149
refl 379
law 14559
subst 14558 379 5 3286 14560
mp 14473 3286 3286
intro 14562
intro 14563
mp 14476 3286 14564
intro 14565
dne 14566
subst 14379 5 379 14561 14567
mp 14546 14557 14568
mp 1922 14541 14569
= 14542 6450
imp 14571 89
all 14572
imp 14573 89
spec 14550 490 14555
mp 14547 14575 3286
mp 14466 3286 3286
intro 14577
intro 14578
mp 14469 14482 14579
intro 14580
dne 14581
subst 14460 5 379 14561 14582
mp 14574 14576 14583
mp 296 14570 14584
mp 494 14512 14585
subst 14496 379 5 3286 14586
mp 14440 14492 14587
mp 14436 3286 14588
intro 14589
gen 14590
mp 1121 14432 14591
intro 14592
dne 14593
mp 14397 3286 14594
intro 14595
gen 14596
mp 14375 14393 14597
intro 14598
dne 14599
mp 2274 3286 14600
intro 14601
= 1 2270
= 8246 0
subst 14604 0 5 5196 7471
refl 5943
law 14606
subst 14603 5943 0 14605 14607
spec 102 1 3286
subst 1145 0 5943 14608 14609
mp 2274 3286 14610
intro 14611
mp 1565 14602 14612
intro 14613
dne 14614
intro 14615
intro 14616
intro 14617
gen 14618
gen 14619
gen 14620
gen 14621
gen 14622
mp 2282 14347 14623
intro 14624
spec 381 1 3286
= 142 208
imp 14627 89
all 14628
spec 213 127 3286
mp 14547 14630 3286
= 163 17
* 163 208
= 14633 235
* 161 208
* 127 208
= 14635 14636
= 161 127
imp 14637 14638
* 7156 208
= 14640 236
= 7156 5
imp 14641 14642
all 14643
spec 244 163 3286
spec 14644 17 14645
spec 14639 1 14646
* 161 1
= 14648 379
* 161 490
= 14650 1
* 1177 5
* 5739 17
= 14653 1
spec 5517 17 5518
subst 14654 161 2265 14655 3286
* 5 2908
= 1 14653
* 2908 5
* 5887 17
= 14660 1
* 127 14391
* 142 2260
= 14663 1
* 8964 142
* 2265 1
* 17 1151
= 14666 14667
* 163 1
* 127 59
= 14669 14670
all 14671
spec 86 5 3286
spec 14672 127 14673
spec 14668 142 14674
* 163 142
= 14650 5516
refl 14676
law 14678
subst 14677 163 8964 11868 14679
= 1 14650
* 142 70
= 14648 14682
spec 7152 5 7153
spec 14683 142 14684
subst 14681 14676 14662 14685 14679
subst 14664 14676 14665 14680 14686
subst 14664 14665 14657 14675 14687
* 127 1149
* 142 10338
= 14690 1151
spec 5517 5 5518
refl 14689
law 14693
subst 14691 1149 14391 14692 14694
spec 7187 5 7188
subst 14661 14689 14662 14695 14696
subst 14661 14662 14657 14688 14697
= 14653 6551
refl 14652
law 14700
subst 14699 1177 2908 7174 14701
subst 14654 14659 14657 14698 14702
subst 14658 14652 14657 14703 14701
subst 14651 14665 14657 14675 14680
subst 14651 14657 14652 14704 14705
subst 14651 14652 2265 14656 14706
subst 14649 142 208 3286 14707
mp 14634 14647 14708
mp 14632 3286 14709
intro 14710
gen 14711
mp 14629 14631 14712
intro 14713
dne 14714
mp 1142 14626 14715
intro 14716
mp 383 3286 14717
intro 14718
gen 14719
mp 2231 3286 14720
intro 14721
dne 14722
intro 14723
intro 14724
gen 14725
gen 14726
gen 14727
mp 2242 14625 14728
intro 14729
* 1177 1
= 14731 161
imp 14732 89
all 14733
imp 14734 89
spec 14733 1 3286
= 14652 1
* 127 70
* 142 163
= 14739 1151
refl 14738
law 14741
subst 14740 70 5 3286 14742
* 1 2270
= 1 14739
= 14739 1
* 127 6551
* 142 8964
= 14748 1
* 1 474
* 5 1177
= 14751 59
spec 11866 17 11867
refl 14750
law 14754
subst 14752 474 2270 14753 14755
* 8246 17
* 14391 1
* 5 1151
= 14758 14759
spec 86 1 3286
spec 85 127 14761
spec 14760 17 14762
* 379 17
* 1149 127
= 14765 8246
spec 11866 1 11867
refl 14764
law 14768
subst 14766 379 8246 14767 14769
= 1 14765
* 142 59
= 14542 14772
spec 7152 1 7153
spec 14773 17 14774
subst 14771 14764 14747 14775 14769
subst 14749 14764 14757 14770 14776
subst 14749 14757 14750 14763 14777
subst 14749 14750 14744 14756 14778
subst 14740 70 6551 11472 14742
subst 14746 14747 14744 14779 14780
subst 14745 14738 14744 14781 14742
* 2270 1
= 14659 1
* 17 8246
= 14662 1
* 6551 127
* 8964 1
* 5 379
= 14788 14789
spec 85 17 14761
spec 14790 127 14791
* 70 127
= 14676 5514
refl 14793
law 14795
subst 14794 70 6551 11472 14796
= 1 14676
all 14773
spec 86 17 3286
spec 14799 1 14800
spec 14671 127 14801
subst 14798 14793 14785 14802 14796
subst 14786 14793 14787 14797 14803
subst 14786 14787 14744 14792 14804
* 17 379
= 14689 379
refl 14806
law 14808
subst 14807 379 8246 14767 14809
* 2908 1
* 127 1151
= 14811 14812
spec 14799 127 14800
spec 14813 1 14814
subst 14784 14806 14785 14810 14815
subst 14784 14785 14744 14805 14816
= 14652 64
refl 2228
law 14819
subst 14818 474 2270 14753 14820
subst 14737 14783 14744 14817 14821
subst 14737 14744 14738 14782 14822
subst 14737 14738 163 14743 14823
mp 2229 14736 14824
intro 14825
mp 14735 3286 14826
intro 14827
gen 14828
mp 1144 3286 14829
intro 14830
dne 14831
intro 14832
gen 14833
gen 14834
gen 14835
mp 2236 14730 14836
intro 14837
= 25 17
imp 14839 89
all 14840
imp 14841 89
= 128 127
imp 14843 89
all 14844
imp 14845 89
imp 494 2131
all 14847
imp 14848 89
imp 409 14849
imp 14850 89
imp 14851 89
imp 615 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14846 14857
= 25 142
imp 14859 89
all 14860
imp 14861 89
imp 14862 2221
all 14863
spec 2224 5 3286
spec 14864 5 14865
spec 14858 1 14866
spec 107 5 3286
mp 14842 14867 14868
gen 14869
gen 14870
mp 2227 14838 14871
intro 14872
= 25 424
imp 14874 89
all 14875
imp 14876 89
imp 14877 2221
all 14878
all 14879
imp 2224 14880
all 14881
= 25 0
imp 14883 89
all 14884
imp 14885 89
imp 14886 2221
all 14887
all 14888
ind 2224
imp 300 2121
all 14891
imp 14892 89
imp 92 14893
imp 14894 89
imp 14895 89
imp 409 14896
imp 14897 89
spec 2219 1 3286
imp 300 300
imp 409 14900
all 14901
imp 14902 89
imp 4111 14903
imp 14904 89
imp 14905 89
imp 1145 14906
imp 14907 89
spec 1113 5 3286
mp 14886 14909 3286
subst 1047 5 0 14910 5195
spec 2129 1 3286
subst 14908 0 5 14911 14912
mp 14898 14899 14913
intro 14914
intro 14915
gen 14916
gen 14917
mp 14889 14890 14918
imp 994 1068
= 1030 17
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 541 14925
imp 14926 89
imp 611 14927
imp 14928 89
imp 14920 14929
imp 14930 89
imp 14931 89
all 14932
spec 1064 1 3286
spec 1063 5 14934
imp 2212 89
all 14936
imp 14937 89
imp 2179 89
all 14939
= 25 490
imp 14941 89
all 14942
imp 14943 89
imp 14944 2221
= 25 292
imp 14946 89
all 14947
imp 14948 89
imp 14949 2221
all 14950
spec 14951 1 3286
spec 14945 17 14952
= 7 675
imp 14954 89
all 14955
imp 14956 89
spec 393 1 3286
spec 392 127 14958
= 128 675
imp 14960 89
all 14961
imp 14962 89
imp 749 201
imp 2192 14964
spec 5583 17 5584
spec 14965 424 14966
mp 14928 3286 3286
intro 14968
intro 14969
mp 14930 3286 14970
intro 14971
dne 14972
imp 10617 89
= 2 127
imp 14975 89
all 14976
imp 14977 89
spec 3421 17 3422
spec 112 17 3286
mp 14978 14979 14980
subst 206 0 17 3286 3464
mp 994 3286 14982
intro 14983
mp 14974 14981 14984
mp 611 14973 14985
mp 541 3286 3286
intro 14987
intro 14988
mp 14926 14986 14989
intro 14990
dne 14991
mp 541 14967 14992
mp 14963 14993 3286
mp 14957 14959 14994
mp 489 14953 14995
imp 296 2163
all 14997
imp 14998 89
imp 615 14999
imp 15000 89
imp 15001 89
imp 494 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
spec 15005 1 3286
= 17 127
imp 1361 15009
+ 1238 127
= 15011 142
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 1176 15016
imp 15017 89
imp 1367 15018
imp 15019 89
imp 15010 15020
imp 15021 89
imp 296 409
imp 615 15023
all 15024
imp 15025 89
imp 494 15026
imp 15027 89
imp 15028 89
imp 300 15029
imp 15030 89
imp 15031 15004
imp 15022 15032
= 5 142
imp 5748 15034
+ 1395 17
= 15036 490
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 797 15041
imp 15042 89
imp 5755 15043
imp 15044 89
imp 15035 15045
imp 15046 89
imp 1922 409
imp 300 15048
all 15049
imp 15050 89
imp 296 15051
imp 15052 89
imp 15053 89
imp 409 15054
imp 15055 89
imp 1922 15023
all 15057
imp 15058 89
imp 494 15059
imp 15060 89
imp 15061 89
imp 296 15062
imp 15063 89
imp 15056 15064
imp 15047 15065
all 15066
= 292 0
imp 15068 2187
= 257 636
imp 15070 89
all 15071
imp 15072 89
+ 6111 17
= 15074 127
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 1965 15079
imp 15080 89
imp 15073 15081
imp 15082 89
imp 15069 15083
imp 15084 89
imp 875 409
imp 300 15086
all 15087
imp 15088 89
imp 1922 15089
imp 15090 89
imp 15091 89
imp 409 15092
imp 15093 89
imp 875 2140
all 15095
imp 15096 89
imp 300 15097
imp 15098 89
imp 15099 89
imp 1922 15100
imp 15101 89
imp 15094 15102
imp 15085 15103
all 15104
all 15105
spec 2217 127 3286
spec 15106 17 15107
spec 15067 5 15108
spec 15033 1 15109
mp 2204 15110 3286
mp 2179 15111 3286
mp 2212 15008 15112
intro 15113
mp 15007 3286 15114
intro 15115
gen 15116
mp 14940 14996 15117
intro 15118
dne 15119
mp 14938 3286 15120
intro 15121
gen 15122
mp 14933 14935 15123
intro 15124
dne 15125
mp 2221 3286 15126
intro 15127
subst 14908 0 5 5196 14912
mp 14898 14899 15129
intro 15130
mp 2221 3286 15131
intro 15132
mp 1565 15128 15133
intro 15134
dne 15135
intro 15136
gen 15137
gen 15138
intro 15139
gen 15140
mp 14882 14919 15141
mp 2225 14873 15142
intro 15143
imp 494 15023
all 15145
imp 15146 89
imp 494 15147
imp 15148 89
imp 15149 89
imp 615 15150
imp 15151 89
imp 15152 15004
imp 296 2131
all 15154
imp 15155 89
imp 409 15156
imp 15157 89
imp 15158 89
imp 494 15159
imp 15160 89
imp 300 15023
all 15162
imp 15163 89
imp 494 15164
imp 15165 89
imp 15166 89
imp 409 15167
imp 15168 89
imp 15161 15169
all 15170
spec 2151 17 3286
spec 15171 127 15172
spec 15153 1 15173
+ 142 1238
= 1312 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
+ 142 1393
+ 490 1395
= 15183 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15031 15152
imp 15191 15192
+ 490 6519
+ 127 6111
= 15194 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 494 15048
all 15203
imp 15204 89
imp 296 15205
imp 15206 89
imp 15207 89
imp 615 15208
imp 15209 89
imp 15210 15056
imp 15202 15211
all 15212
+ 142 6475
+ 127 6139
= 15214 15215
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 615 15086
all 15223
imp 15224 89
imp 1922 15225
imp 15226 89
imp 15227 89
imp 300 15228
imp 15229 89
imp 15230 15094
imp 15222 15231
all 15232
all 15233
spec 2184 127 3286
spec 15234 5 15235
spec 15213 17 15236
spec 15193 1 15237
imp 1361 1028
= 1381 142
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 1186 15244
imp 15245 89
imp 1367 15246
imp 15247 89
imp 15239 15248
imp 15249 89
+ 17 1393
= 15251 15184
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15250 15258
imp 995 2948
= 1049 490
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 249 15265
imp 15266 89
imp 366 15267
imp 15268 89
imp 15260 15269
imp 15270 89
+ 292 379
= 1133 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15271 15279
all 15280
spec 1228 17 3286
spec 15281 127 15282
spec 15259 5 15283
mp 2204 15284 3286
mp 15182 15238 15285
mp 2179 15286 3286
mp 2171 15174 15287
intro 15288
intro 15289
gen 15290
gen 15291
gen 15292
gen 15293
mp 2218 15144 15294
intro 15295
+ 127 69
+ 0 70
= 15297 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
spec 1147 1 3286
spec 1146 5 15306
= 1462 15298
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
+ 142 70
= 15297 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
+ 142 163
+ 490 379
= 15323 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
+ 490 163
= 15332 1334
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
= 15323 1334
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15339 15346
imp 15331 15347
+ 490 1149
= 15349 1161
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
= 15349 1152
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 1159 15363
imp 15356 15364
all 15365
spec 1332 1 3286
spec 1331 5 15367
spec 15366 17 15368
spec 15348 0 15369
= 1133 15324
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15339 15377
spec 1171 1 3286
spec 1170 17 15379
spec 15378 5 15380
= 70 490
imp 15382 89
all 15383
imp 15384 89
+ 17 1395
= 1394 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 15339
imp 15385 15394
= 379 292
imp 15396 89
all 15397
imp 15398 89
+ 127 6519
+ 17 6111
= 15400 15401
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 1159
imp 15399 15409
all 15410
spec 2161 1 3286
spec 2160 127 15412
spec 15411 17 15413
spec 15395 5 15414
mp 2168 3286 3286
intro 15416
intro 15417
mp 2170 3286 15418
intro 15419
dne 15420
mp 615 3286 3286
intro 15422
intro 15423
mp 2167 15421 15424
intro 15425
dne 15426
mp 615 15415 15427
mp 1255 15428 3286
mp 1470 15381 15429
mp 15322 15370 15430
spec 1267 1 3286
spec 1266 17 15432
mp 2170 3286 4574
intro 15434
dne 15435
mp 300 15433 15436
mp 15314 15431 15437
mp 15305 15307 15438
mp 409 3286 15439
mp 615 3286 15427
imp 296 300
imp 494 15442
all 15443
imp 15444 89
imp 15385 15445
imp 15446 89
imp 15447 89
imp 4239 15448
mp 15447 3286 3286
intro 15450
intro 15451
mp 15449 3286 15452
intro 15453
dne 15454
mp 15444 3286 3286
intro 15456
intro 15457
mp 15446 15455 15458
intro 15459
dne 15460
spec 15443 1 15461
+ 490 69
= 15463 15298
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
spec 1146 127 15306
= 15463 15315
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
+ 292 163
= 15479 15324
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
= 15479 1334
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15339 15493
imp 15486 15494
+ 636 1149
= 15496 1161
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
= 15496 1152
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 1159 15510
imp 15503 15511
all 15512
spec 1331 127 15367
spec 15513 17 15514
spec 15495 0 15515
+ 490 70
= 1462 15517
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
spec 15378 127 15380
= 70 292
imp 15526 89
all 15527
imp 15528 89
= 15194 15401
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 15339
imp 15529 15537
= 379 636
imp 15539 89
all 15540
imp 15541 89
+ 127 6475
+ 17 6139
= 15543 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 1159
imp 15542 15552
all 15553
spec 2160 142 15412
spec 15554 17 15555
spec 15538 127 15556
mp 494 15557 3286
+ 292 6519
= 15559 15401
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
+ 17 6519
+ 292 6111
= 15567 15568
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15566 15575
+ 17 6475
= 15577 15215
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15551 15584
all 15585
spec 1171 142 3286
spec 15586 127 15587
spec 15576 17 15588
mp 1403 15589 3286
mp 15191 15558 15590
mp 15524 15525 15591
mp 15478 15516 15592
mp 300 15433 3286
mp 15314 15593 15594
mp 15470 15471 15595
mp 615 15462 15596
mp 494 15597 3286
intro 15598
intro 15599
gen 15600
mp 2173 15441 15601
intro 15602
mp 2176 15440 15603
intro 15604
intro 15605
intro 15606
gen 15607
gen 15608
gen 15609
gen 15610
mp 2185 15296 15611
intro 15612
+ 127 1395
= 15183 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
+ 142 6111
= 15194 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
+ 292 6475
+ 490 6139
= 15630 15631
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
* 636 474
+ 490 15639
= 15640 15622
imp 15641 89
all 15642
imp 15643 89
spec 15636 69 3286
* 292 69
+ 142 15646
* 292 70
+ 127 15648
= 15647 15649
spec 15642 70 3286
= 15640 1
* 14088 5
+ 142 15653
* 636 127
* 15655 17
+ 490 15656
= 15657 1
+ 490 14088
= 15659 1
= 15183 1
+ 127 14503
* 15655 5
+ 142 15663
= 15664 1
* 17 292
* 1 15666
+ 15667 127
* 636 163
+ 142 15669
= 1 15670
= 15670 1
+ 127 15667
spec 10091 15667 10092
= 15670 143
= 15669 1
* 292 6551
* 636 8964
= 15678 1
* 1 14088
* 5 15655
= 15681 59
spec 6444 17 6445
refl 15680
law 15684
subst 15682 14088 15666 15683 15685
* 6465 17
* 5 636
* 15688 1
* 5 6111
= 15689 15690
spec 85 292 14761
spec 15691 17 15692
* 1395 17
* 6519 127
= 15695 8246
spec 6444 1 6445
refl 15694
law 15698
subst 15696 1395 6465 15697 15699
= 1 15695
spec 6479 1 6480
spec 6522 17 15702
subst 15701 15694 15677 15703 15699
subst 15679 15694 15687 15700 15704
subst 15679 15687 15680 15693 15705
subst 15679 15680 15667 15686 15706
= 15669 6111
refl 15648
law 15709
subst 15708 70 6551 11472 15710
subst 15676 15677 15667 15707 15711
refl 15649
law 15713
subst 15675 15648 15667 15712 15714
subst 15672 15673 15668 15674 15715
subst 15671 15649 15668 15716 15714
= 15664 143
= 15663 1
* 15666 1
* 5254 5
= 15721 1
* 17 6465
* 127 15688
= 15724 1
* 6551 292
spec 14790 292 14791
* 70 292
* 163 636
= 15729 6443
refl 15728
law 15731
subst 15730 70 6551 11472 15732
= 1 15729
spec 14671 292 14801
subst 15734 15728 15723 15735 15732
subst 15725 15728 15726 15733 15736
subst 15725 15726 15667 15727 15737
* 17 1395
* 127 6519
= 15740 379
refl 15739
law 15742
subst 15741 1395 6465 15697 15743
* 5254 1
* 127 6111
= 15745 15746
spec 14799 292 14800
spec 15747 1 15748
subst 15722 15739 15723 15744 15749
subst 15722 15723 15667 15738 15750
= 15663 64
refl 14503
law 15753
subst 15752 14088 15666 15683 15754
subst 15719 15720 15667 15751 15755
refl 15662
law 15757
subst 15718 14503 15667 15756 15758
subst 15665 15673 15668 15674 15759
subst 15665 15668 15649 15717 15760
+ 142 64
= 15183 15762
= 1 15655
refl 14088
law 15765
subst 15764 14088 490 3286 15766
refl 1248
law 15768
subst 15763 490 14088 15767 15769
subst 15661 15662 15649 15761 15770
subst 15660 1248 15649 15771 3286
+ 490 6551
= 15657 15773
refl 15654
law 15775
subst 15774 14088 490 3286 15776
subst 15658 1247 15649 15772 15777
* 5 15666
+ 15779 142
= 1 15657
+ 142 15779
spec 9779 15779 9780
= 15657 9777
= 15656 1
* 15666 5
* 5254 17
= 15787 1
* 5 292
* 17 15789
* 17 636
* 127 15791
= 15792 1
* 5943 292
= 14783 14806
spec 14672 17 14673
spec 15795 292 15796
* 69 292
* 474 636
= 15799 6443
refl 15798
law 15801
subst 15800 69 5943 14064 15802
= 1 15799
= 2228 14738
spec 14799 5 14800
spec 15805 292 15806
subst 15804 15798 15790 15807 15802
subst 15793 15798 15794 15803 15808
subst 15793 15794 15779 15797 15809
* 17 1393
* 636 17
* 127 15812
= 15813 379
spec 6444 5 6445
refl 15811
law 15816
subst 15814 1393 15789 15815 15817
spec 15747 5 15748
subst 15788 15811 15790 15818 15819
subst 15788 15790 15779 15810 15820
= 15656 6551
refl 15653
law 15823
subst 15822 14088 15666 15683 15824
subst 15785 15786 15779 15821 15825
subst 15784 15653 15779 15826 15776
subst 15658 15782 15780 15783 15827
subst 15781 15654 15780 15828 15776
= 15640 9777
= 15639 1
* 292 5943
* 636 2270
= 15833 1
* 5 14088
* 17 15655
= 15836 70
refl 15835
law 15838
subst 15837 14088 15666 15683 15839
* 15789 17
* 15791 1
* 17 6111
= 15842 15843
spec 14672 292 14673
spec 15844 17 15845
* 1393 17
* 15812 127
= 15848 8246
refl 15847
law 15850
subst 15849 1393 15789 15815 15851
= 1 15848
* 15812 1
* 636 70
= 15854 15855
spec 6479 5 6480
spec 15856 17 15857
subst 15853 15847 15832 15858 15851
subst 15834 15847 15841 15852 15859
subst 15834 15841 15835 15846 15860
subst 15834 15835 15779 15840 15861
= 15639 6111
refl 15646
law 15864
subst 15863 69 5943 14064 15865
subst 15831 15832 15779 15862 15866
refl 15647
law 15868
subst 15830 15646 15779 15867 15869
subst 15652 15782 15780 15783 15870
subst 15652 15780 15654 15829 15871
subst 15652 15654 15649 15778 15872
mp 15650 15651 15873
intro 15874
mp 15644 15645 15875
intro 15876
mp 15638 3286 15877
intro 15878
gen 15879
mp 1251 3286 15880
intro 15881
dne 15882
mp 15629 3286 15883
intro 15884
gen 15885
mp 1254 3286 15886
intro 15887
dne 15888
mp 15621 3286 15889
intro 15890
gen 15891
mp 2155 3286 15892
intro 15893
dne 15894
intro 15895
intro 15896
gen 15897
gen 15898
gen 15899
gen 15900
mp 2162 15613 15901
intro 15902
mp 2136 3286 3286
intro 15904
intro 15905
mp 2138 3286 15906
intro 15907
dne 15908
mp 2135 15909 7392
intro 15910
dne 15911
mp 409 3286 15912
mp 2138 3286 4574
intro 15914
dne 15915
mp 300 3286 15916
imp 615 300
imp 494 15918
all 15919
imp 15920 89
imp 1452 15921
imp 15922 89
imp 15923 89
imp 4239 15924
mp 15923 3286 3286
intro 15926
intro 15927
mp 15925 3286 15928
intro 15929
dne 15930
mp 15920 3286 3286
intro 15932
intro 15933
mp 15922 15931 15934
intro 15935
dne 15936
spec 15919 1 15937
mp 615 15938 3286
mp 300 15939 3286
intro 15940
intro 15941
gen 15942
mp 2142 15917 15943
intro 15944
mp 2145 15913 15945
intro 15946
intro 15947
gen 15948
gen 15949
gen 15950
mp 2152 15903 15951
intro 15952
mp 102 3286 14609
spec 92 1 3286
mp 92 3286 15955
gen 5131
mp 2123 15956 15957
intro 15958
mp 2126 15954 15959
intro 15960
gen 15961
mp 2130 15953 15962
intro 15963
intro 14328
intro 15965
gen 15966
intro 15967
gen 15968
gen 15969
mp 2120 15964 15970
intro 15971
imp 5788 1145
imp 15385 15973
spec 1585 1 3286
spec 1584 127 15975
spec 15974 17 15976
mp 615 15977 3286
mp 2156 15978 3286
mp 300 10304 15979
mp 409 15980 3286
intro 15981
intro 15982
gen 15983
intro 15984
intro 15985
gen 15986
gen 15987
gen 15988
mp 2115 15972 15989
intro 15990
= 12253 2068
imp 15992 89
all 15993
imp 15994 89
+ 2073 675
= 17 15996
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15995 16001
imp 16002 89
imp 16003 89
imp 2065 16004
imp 16005 89
imp 16006 89
imp 272 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 2664 2650
imp 16016 89
imp 16017 89
imp 272 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 2761 119
imp 16026 16027
= 676 7876
imp 16029 89
all 16030
imp 16031 89
+ 7881 142
= 17 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16032 16038
imp 16039 89
imp 16040 89
imp 7873 16041
imp 16042 89
imp 16043 89
imp 272 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 7901 119
imp 16052 16053
all 16054
imp 12128 119
imp 7927 16056
all 16057
all 16058
spec 2056 127 3286
spec 16059 183 16060
spec 16055 1 16061
spec 16028 6 16062
mp 2093 16063 3286
imp 2664 8074
imp 16065 89
imp 16066 89
imp 272 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 7844 16075
imp 8191 16076
imp 907 4202
all 16078
all 16079
imp 16080 958
imp 16081 89
imp 16082 89
imp 272 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 1924 16091
imp 9172 16092
all 16093
spec 973 127 3286
spec 16094 17 16095
spec 16077 5 16096
mp 2051 16097 3286
mp 2011 16098 3286
mp 16015 16064 16099
intro 16100
mp 2095 3286 16101
spec 16028 5 16062
mp 2093 16103 3286
imp 7846 2761
imp 8191 16105
imp 16080 927
imp 16107 89
imp 16108 89
imp 272 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 1926 16117
imp 9172 16118
all 16119
spec 942 127 3286
spec 16120 17 16121
spec 16106 5 16122
mp 2051 16123 3286
mp 2013 16124 3286
mp 7830 16104 16125
intro 16126
mp 2096 16102 16127
intro 16128
intro 16129
intro 16130
gen 16131
gen 16132
gen 16133
gen 16134
mp 2105 15991 16135
intro 16136
imp 2093 119
imp 7830 16138
all 16139
all 16140
imp 2055 16141
all 16142
imp 7667 7538
imp 16144 89
imp 16145 89
imp 272 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 7689 119
imp 16154 16155
all 16156
all 16157
ind 2055
imp 7716 206
spec 1960 17 3286
spec 16160 1 16161
mp 7689 16162 3286
subst 1068 1 0 16163 3298
spec 16160 5 16161
mp 16154 16165 3286
subst 1193 0 1 16164 16166
intro 16167
intro 16168
gen 16169
gen 16170
mp 16158 16159 16171
imp 7844 12503
imp 7846 1193
imp 16174 89
imp 16173 16175
imp 16176 89
imp 16177 89
imp 8191 16178
imp 16179 89
imp 16180 89
all 16181
imp 7904 209
imp 7906 119
imp 16184 89
imp 16183 16185
imp 16186 89
imp 16187 89
imp 13152 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 2761 16193
imp 7943 209
imp 7945 119
imp 16196 89
imp 16195 16197
imp 16198 89
imp 16199 89
imp 12128 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16117 16205
all 16206
spec 2026 127 3286
spec 16207 17 16208
spec 16194 5 16209
mp 7830 16210 3286
imp 13563 89
imp 16212 89
imp 13152 16213
imp 16214 89
imp 16215 89
all 16216
imp 12771 209
imp 12772 119
imp 16219 89
imp 16218 16220
imp 16221 89
imp 16222 89
imp 12769 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 7901 16228
imp 9683 1997
imp 16230 89
imp 16231 89
imp 272 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 9710 209
imp 9712 119
imp 16242 89
imp 16241 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 10001 16251
all 16252
spec 2026 142 3286
spec 16253 127 16254
spec 16229 5 16255
mp 16026 16256 3286
= 127 17
mp 13563 3286 13690
intro 16259
dne 16260
mp 7906 16261 3286
subst 1028 17 1 16262 10630
= 4125 4207
imp 16264 89
all 16265
imp 16266 89
+ 4212 490
= 17 16268
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
imp 16267 16273
imp 16274 89
imp 16275 89
imp 12758 16276
imp 16277 89
imp 16278 89
imp 272 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 12769 1193
imp 16287 16288
imp 13952 119
imp 13603 16290
all 16291
spec 16292 5 3286
spec 16289 1 16293
mp 7866 16294 3286
mp 13152 16295 3286
subst 1193 1 17 16263 16296
imp 7904 13279
imp 7906 1192
imp 16299 89
imp 16298 16300
mp 16299 3286 3286
intro 16302
intro 16303
mp 16301 3286 16304
intro 16305
dne 16306
mp 7906 16307 3286
subst 5515 5 17 16297 16308
mp 16258 3286 16309
intro 16310
mp 13563 3286 13785
intro 16312
dne 16313
mp 7904 16314 3286
subst 1028 17 208 16315 10630
= 183 208
subst 16317 5 1 16296 8251
subst 8282 208 17 16316 16318
mp 16298 3286 3286
intro 16320
intro 16321
mp 16301 3286 16322
intro 16323
dne 16324
mp 7904 16325 3286
subst 5515 6 17 16319 16326
mp 16258 3286 16327
intro 16328
mp 7906 16311 16329
intro 16330
dne 16331
intro 16332
mp 16212 3286 3286
intro 16334
intro 16335
mp 16214 3286 16336
intro 16337
dne 16338
mp 16212 16333 16339
intro 16340
mp 13152 3286 3286
intro 16342
intro 16343
mp 16214 3286 16344
intro 16345
dne 16346
mp 13152 16341 16347
intro 16348
mp 16215 16349 3286
mp 16258 3286 16350
intro 16351
gen 16352
mp 16217 16257 16353
intro 16354
dne 16355
intro 16356
mp 16177 3286 3286
intro 16358
intro 16359
mp 16179 3286 16360
intro 16361
dne 16362
mp 16177 16357 16363
intro 16364
mp 8191 3286 3286
intro 16366
intro 16367
mp 16179 3286 16368
intro 16369
dne 16370
mp 8191 16365 16371
intro 16372
mp 16180 16373 3286
mp 37 3286 16374
intro 16375
gen 16376
mp 16182 16211 16377
intro 16378
dne 16379
intro 16380
intro 16381
gen 16382
gen 16383
intro 16384
gen 16385
mp 16143 16172 16386
gen 16387
mp 2057 16137 16388
intro 16389
imp 16182 89
imp 7904 10613
= 127 1
imp 7906 16393
imp 16394 89
imp 16392 16395
imp 16396 89
imp 16397 89
imp 13152 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
* 677 17
s 16404
= 7 16405
imp 16406 89
all 16407
imp 16408 89
* 1 16405
+ 16410 5
= 127 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16409 16416
imp 16417 89
imp 16418 89
all 16419
= 490 284
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 282 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
all 16430
spec 461 5 3286
spec 16431 1 16432
spec 459 127 16433
imp 12771 14627
imp 12772 5515
imp 16436 89
imp 16435 16437
imp 16438 89
imp 16439 89
imp 12769 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
spec 16443 1 3286
= 142 265
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
imp 263 16451
imp 16452 89
= 292 284
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 282 16458
imp 16459 89
= 292 315
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 313 16465
imp 16466 89
imp 2573 16467
= 292 329
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
imp 328 16473
imp 16474 89
imp 2575 16475
imp 16476 89
imp 16468 16477
imp 16478 89
imp 16460 16479
imp 2522 16480
all 16481
all 16482
= 184 2542
imp 16484 89
all 16485
imp 16486 89
+ 2547 17
= 142 16488
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 16487 16493
imp 16494 89
imp 16495 89
imp 16483 16496
imp 16497 89
imp 16498 89
imp 16453 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
spec 13150 17 3286
s 7451
= 257 16506
imp 16507 89
all 16508
imp 16509 89
* 1 16506
+ 16511 0
= 127 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16510 16517
imp 16518 89
* 307 142
s 16520
= 306 16521
imp 16522 89
all 16523
imp 16524 89
* 1 16521
+ 16526 6
= 490 16527
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 16525 16532
imp 16533 89
imp 1971 16534
= 7 16521
imp 16536 89
all 16537
imp 16538 89
+ 16526 5
= 490 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16539 16545
imp 16546 89
imp 1973 16547
imp 16548 89
imp 16535 16549
imp 16550 89
imp 861 16551
imp 1965 16552
all 16553
all 16554
imp 16555 16419
imp 16556 89
imp 16557 89
imp 16519 16558
imp 16559 89
spec 16502 5 3286
mp 16519 3286 3286
= 779 2626
imp 16563 89
all 16564
imp 16565 89
= 7 506
imp 16567 89
all 16568
imp 16569 89
* 1 506
+ 16571 5
= 292 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16570 16577
imp 16578 89
* 944 490
s 16580
= 306 16581
imp 16582 89
all 16583
imp 16584 89
* 1 16581
+ 16586 6
= 292 16587
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 16585 16592
imp 16593 89
imp 13671 16594
= 7 16581
imp 16596 89
all 16597
imp 16598 89
+ 16586 5
= 292 16600
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16599 16605
imp 16606 89
imp 13673 16607
imp 16608 89
imp 16595 16609
imp 16610 89
imp 16579 16611
imp 16566 16612
* 307 292
s 16614
= 306 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 6
= 636 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
imp 4195 16628
= 7 16615
imp 16630 89
all 16631
imp 16632 89
+ 16620 5
= 636 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 16633 16639
imp 16640 89
imp 4197 16641
imp 16642 89
imp 16629 16643
imp 16644 89
imp 645 16645
imp 7870 16646
all 16647
spec 16648 5 3286
spec 16613 1 16649
+ 636 1
= 16651 2058
imp 16652 89
all 16653
imp 16654 89
= 779 804
imp 16656 89
all 16657
imp 16658 89
+ 804 1
= 16660 5
imp 16661 89
all 16662
imp 16663 89
imp 16664 5580
imp 16659 16665
= 676 17
imp 16667 89
all 16668
imp 16669 89
= 676 5
imp 16671 89
all 16672
imp 16673 89
imp 123 16674
imp 16670 16675
all 16676
spec 140 6 3286
spec 16677 292 16678
spec 16666 903 16679
mp 1965 16680 3286
spec 117 292 3286
mp 16655 16681 16682
mp 2062 16650 16683
mp 861 16684 3286
intro 16685
intro 16686
gen 16687
gen 16688
mp 16555 3286 16689
mp 16418 16690 3286
intro 16691
mp 16557 16562 16692
intro 16693
mp 16560 16561 16694
intro 16695
mp 16504 16505 16696
intro 16697
mp 13152 3286 16698
* 2066 17
s 16700
= 306 16701
imp 16702 89
all 16703
imp 16704 89
* 1 16701
+ 16706 6
= 127 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16705 16712
imp 16713 89
= 676 16701
imp 16715 89
all 16716
imp 16717 89
+ 16706 142
= 127 16719
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 16718 16724
imp 16725 89
* 2634 127
s 16727
= 4125 16728
imp 16729 89
all 16730
imp 16731 89
* 1 16728
+ 16733 490
= 142 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16732 16739
imp 16740 89
= 7 16728
imp 16742 89
all 16743
imp 16744 89
+ 16733 5
= 142 16746
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 16745 16751
imp 16752 89
imp 16753 5515
imp 16741 16754
* 7874 142
s 16756
= 184 16757
imp 16758 89
all 16759
imp 16760 89
* 1 16757
+ 16762 17
= 490 16763
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 16761 16768
imp 16769 89
= 7 16757
imp 16771 89
all 16772
imp 16773 89
+ 16762 5
= 490 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16774 16780
imp 16781 89
imp 16782 119
imp 16770 16783
all 16784
= 184 506
imp 16786 89
all 16787
imp 16788 89
+ 16571 17
= 292 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16789 16795
imp 16796 89
imp 16579 119
imp 16797 16798
all 16799
all 16800
= 636 580
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 578 16806
imp 16807 89
= 636 731
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 730 16813
imp 16814 89
imp 16815 119
imp 16808 16816
all 16817
all 16818
all 16819
spec 744 17 3286
spec 16820 5 16821
spec 16801 675 16822
spec 16785 127 16823
spec 16755 208 16824
mp 16726 16825 3286
imp 7904 16714
= 7 16701
imp 16828 89
all 16829
imp 16830 89
+ 16706 5
= 127 16832
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
imp 16831 16837
imp 16838 89
imp 7906 16839
imp 16840 89
imp 16827 16841
= 4125 677
imp 16843 89
all 16844
imp 16845 89
= 5307 903
imp 16847 89
all 16848
imp 16849 89
* 903 127
s 16851
= 7 16852
imp 16853 89
all 16854
imp 16855 89
* 1 16852
+ 16857 5
= 142 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16856 16863
imp 16864 89
= 306 16728
imp 16866 89
all 16867
imp 16868 89
+ 16733 6
= 142 16870
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 16869 16875
imp 16876 89
imp 12771 16877
imp 12772 16753
imp 16879 89
imp 16878 16880
imp 16881 89
imp 16865 16882
imp 16850 16883
imp 2062 16552
all 16885
spec 16886 142 3286
spec 16884 1 16887
spec 107 675 3286
mp 16846 16888 16889
mp 16418 16890 3286
mp 16827 3286 3286
intro 16892
intro 16893
mp 16842 16891 16894
intro 16895
dne 16896
mp 7904 16897 3286
mp 16714 16826 16898
intro 16899
mp 16392 3286 16900
spec 16755 1 16824
mp 16726 16902 3286
mp 16840 3286 3286
intro 16904
intro 16905
mp 16842 16891 16906
intro 16907
dne 16908
mp 7906 16909 3286
mp 16839 16903 16910
intro 16911
mp 16394 16901 16912
intro 16913
mp 16397 16699 16914
intro 16915
mp 16400 16446 16916
intro 16917
mp 16445 3286 16918
intro 16919
gen 16920
mp 16420 16434 16921
intro 16922
dne 16923
intro 16924
mp 926 3286 3286
intro 16926
intro 16927
mp 928 3286 16928
intro 16929
dne 16930
mp 926 16925 16931
intro 16932
mp 910 3286 3286
intro 16934
intro 16935
mp 928 3286 16936
intro 16937
dne 16938
mp 910 16933 16939
intro 16940
mp 929 3286 3286
intro 16942
intro 16943
mp 931 3286 16944
intro 16945
dne 16946
mp 929 16941 16947
intro 16948
mp 272 3286 3286
intro 16950
intro 16951
mp 931 3286 16952
intro 16953
dne 16954
mp 272 16949 16955
intro 16956
mp 932 16957 3286
mp 16403 3286 16958
intro 16959
gen 16960
mp 934 3286 16961
intro 16962
dne 16963
mp 16391 3286 16964
intro 16965
gen 16966
mp 937 3286 16967
intro 16968
dne 16969
intro 16970
gen 16971
gen 16972
gen 16973
mp 2027 16390 16974
intro 16975
= 676 16506
imp 16977 89
all 16978
imp 16979 89
+ 16511 142
= 127 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16980 16986
imp 16987 89
= 7 16506
imp 16989 89
all 16990
imp 16991 89
+ 16511 5
= 127 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 16393
imp 16988 17001
s 8267
= 184 17003
imp 17004 89
all 17005
imp 17006 89
* 1 17003
+ 17008 17
= 142 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17007 17014
imp 17015 89
= 7 17003
imp 17017 89
all 17018
imp 17019 89
+ 17008 5
= 142 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
imp 17028 119
imp 17016 17029
all 17030
= 292 580
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 578 17036
imp 17037 89
= 292 731
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
imp 730 17043
imp 17044 89
imp 17045 119
imp 17038 17046
all 17047
all 17048
all 17049
spec 744 5 3286
spec 17050 1 17051
spec 742 0 17052
spec 17031 17 17053
spec 17002 0 17054
mp 1946 17055 3286
mp 272 17056 3286
intro 17057
mp 1946 3286 3286
intro 17059
intro 17060
mp 1948 3286 17061
intro 17062
dne 17063
mp 1946 17058 17064
intro 17065
mp 1934 3286 3286
intro 17067
intro 17068
mp 1948 3286 17069
intro 17070
dne 17071
mp 1934 17066 17072
intro 17073
mp 1949 3286 3286
intro 17075
intro 17076
mp 1951 3286 17077
intro 17078
dne 17079
mp 1949 17074 17080
intro 17081
mp 1951 3286 16952
intro 17083
dne 17084
mp 272 17082 17085
intro 17086
mp 1952 17087 3286
mp 994 3286 17088
intro 17089
gen 17090
mp 1954 3286 17091
intro 17092
dne 17093
mp 995 3286 17094
intro 17095
gen 17096
mp 1957 3286 17097
intro 17098
dne 17099
intro 17100
gen 17101
gen 17102
mp 1961 16976 17103
intro 17104
+ 259 1
= 17106 69
imp 17107 89
all 17108
imp 17109 89
= 7 259
imp 17111 89
all 17112
imp 17113 89
= 184 16506
imp 17115 89
all 17116
imp 17117 89
+ 16506 1
= 17119 5
imp 17120 89
all 17121
imp 17122 89
imp 17123 201
imp 17118 17124
s 55
spec 5583 17126 5584
spec 17125 59 17127
= 208 17126
spec 11262 17126 11263
= 1 259
= 259 1
= 259 208
spec 56 1 3286
refl 17126
law 17135
subst 17133 55 1 17134 17136
subst 17132 208 3310 4547 17137
subst 17132 3310 257 4528 17138
subst 17131 17126 257 17139 17136
subst 4502 257 17126 17140 4548
mp 17129 17130 17141
mp 17114 17128 17142
= 980 69
imp 17144 89
all 17145
imp 17146 89
= 17119 474
imp 17148 89
all 17149
imp 17150 89
= 1001 5
imp 17152 89
all 17153
imp 17154 89
imp 17155 17123
imp 17151 17156
+ 17003 1
= 17158 17
imp 17159 89
all 17160
imp 17161 89
= 17158 5
imp 17163 89
all 17164
imp 17165 89
imp 123 17166
imp 17162 17167
all 17168
spec 140 17126 3286
spec 17169 59 17170
spec 17157 59 17171
= 17119 163
imp 17173 89
all 17174
imp 17175 89
imp 123 17176
imp 366 17177
imp 2350 17178
= 17119 1149
imp 17180 89
all 17181
imp 17182 89
imp 123 17183
imp 366 17184
imp 2947 17185
all 17186
all 17179
all 17188
spec 1681 51 3286
spec 17189 5 17190
spec 17187 1 17191
spec 17179 1 17192
mp 1660 17193 4524
mp 206 3286 3465
intro 17195
mp 3419 3425 17196
mp 370 17194 17197
spec 107 1 3286
mp 107 17198 17199
mp 17110 17172 17200
= 59 59
= 69 1
imp 17203 17155
spec 125 59 3286
spec 17204 59 17205
mp 17202 17206 7375
mp 17147 17201 17207
mp 17110 17143 17208
intro 17209
intro 17210
gen 17211
gen 17212
mp 1918 17105 17213
intro 17214
spec 1770 1 3286
mp 1526 17216 3286
subst 409 5 1066 3286 3286
mp 1103 17217 17218
intro 17219
intro 17220
intro 17221
gen 17222
gen 17223
mp 1910 17215 17224
intro 17225
all 3304
imp 17227 89
spec 1889 1 3286
spec 1888 51 17229
mp 1527 3286 3286
intro 17231
intro 17232
mp 1530 3382 17233
intro 17234
dne 17235
imp 3962 89
mp 1541 3286 3286
intro 17238
intro 17239
mp 1543 3286 17240
intro 17241
dne 17242
spec 1540 1066 17243
mp 1099 4095 3286
mp 1103 17244 17245
mp 1750 3286 3286
intro 17247
intro 17248
mp 1760 3286 17249
intro 17250
dne 17251
mp 1750 3966 17252
mp 3963 17253 3971
intro 17254
mp 17237 17246 17255
subst 1755 1066 1 17256 3970
mp 1755 3286 17257
intro 17258
mp 1498 17236 17259
mp 1526 17230 17260
mp 17228 17261 3345
intro 17262
intro 17263
gen 17264
mp 1904 17226 17265
intro 17266
imp 501 89
mp 1810 3286 3286
intro 17269
intro 17270
mp 1812 3286 17271
intro 17272
dne 17273
imp 413 405
spec 221 5 3286
spec 17275 17 17276
mp 17268 17277 3286
mp 132 17274 17278
subst 1068 1 0 17279 3298
subst 1099 0 1 17280 4036
mp 1099 3286 17281
intro 17282
= 128 142
imp 17284 89
all 17285
imp 17286 89
imp 17287 498
imp 147 206
imp 17289 89
imp 17288 17290
imp 17291 89
imp 17292 1099
= 127 1522
imp 17294 89
all 17295
imp 17296 89
imp 17297 1775
imp 1775 17297
imp 17299 89
imp 17298 17300
imp 17301 89
all 17293
imp 17303 17302
imp 17302 17303
imp 17305 89
imp 17304 17306
imp 14944 486
= 9777 17
imp 17309 89
all 17310
imp 17311 89
imp 17312 206
imp 17313 89
imp 17308 17314
imp 17315 89
imp 17316 1099
all 17317
= 142 1522
imp 17319 89
all 17320
imp 17321 89
imp 17322 1526
imp 1526 17322
imp 17324 89
imp 17323 17325
imp 17326 89
imp 17318 17327
imp 17327 17318
imp 17329 89
imp 17328 17330
imp 17331 89
imp 489 17332
spec 1885 17 3286
spec 17333 5 17334
mp 501 17335 3286
mp 17305 3286 3286
intro 17337
intro 17338
mp 17307 17336 17339
intro 17340
dne 17341
mp 17298 3286 3720
mp 17299 17343 3720
intro 17344
mp 17302 17342 17345
spec 17293 1 17346
mp 1813 17347 3286
mp 1099 3286 17348
intro 17349
mp 17268 17283 17350
intro 17351
dne 17352
intro 17353
gen 17354
intro 17355
intro 17356
gen 17357
gen 17358
mp 1890 17267 17359
intro 17360
imp 1831 89
imp 17362 1775
imp 1775 17362
imp 17364 89
imp 17363 17365
spec 1531 5 3286
mp 17364 3286 3286
intro 17368
intro 17369
mp 17366 17367 17370
intro 17371
dne 17372
mp 1775 17373 3286
imp 14862 402
= 143 17
imp 17376 89
all 17377
imp 17378 89
imp 17379 206
imp 17380 89
imp 17375 17381
imp 17382 89
imp 17383 1099
all 17384
imp 4063 1099
imp 1099 4063
imp 17387 89
imp 17386 17388
imp 17389 89
imp 17385 17390
imp 17390 17385
imp 17392 89
imp 17391 17393
imp 17394 89
imp 405 17395
spec 1866 5 3286
spec 17396 1 17397
mp 219 17398 3286
mp 1860 3286 3286
intro 17400
intro 17401
mp 1863 17399 17402
intro 17403
dne 17404
mp 1859 17405 3286
mp 1833 3286 3286
intro 17407
intro 17408
mp 1835 17406 17409
intro 17410
dne 17411
mp 1099 17412 3286
mp 1831 17374 17413
intro 17414
mp 1498 17236 17415
intro 17416
mp 1874 3286 17417
mp 17363 3286 3286
intro 17419
intro 17420
mp 17366 17367 17421
intro 17422
dne 17423
mp 1526 3388 3286
mp 1832 3286 3286
intro 17426
intro 17427
mp 1835 17406 17428
intro 17429
dne 17430
mp 1831 17431 3286
mp 1099 17425 17432
intro 17433
mp 17362 17424 17434
intro 17435
mp 1875 17418 17436
intro 17437
intro 17438
mp 1879 3286 17439
mp 1861 3286 3286
intro 17441
intro 17442
mp 1863 17399 17443
intro 17444
dne 17445
spec 1872 1 3286
mp 1868 3286 3286
intro 17448
intro 17449
mp 1871 17447 17450
intro 17451
dne 17452
mp 1831 17374 3286
intro 17454
mp 1875 3286 3286
intro 17456
intro 17457
mp 1877 3286 17458
intro 17459
dne 17460
mp 1526 17461 3286
mp 1775 17455 17462
intro 17463
mp 1797 17453 17464
intro 17465
mp 1832 3286 17466
imp 1775 89
imp 17468 1831
imp 1831 17468
imp 17470 89
imp 17469 17471
spec 1872 5 3286
mp 17469 3286 3286
intro 17474
intro 17475
mp 17472 17473 17476
intro 17477
dne 17478
mp 1099 17425 3286
intro 17480
mp 1874 3286 3286
intro 17482
intro 17483
mp 1877 3286 17484
intro 17485
dne 17486
mp 1775 17487 3286
mp 1526 17481 17488
intro 17489
mp 17468 17479 17490
intro 17491
mp 1833 17467 17492
intro 17493
mp 1836 17446 17494
intro 17495
mp 1880 17440 17496
intro 17497
intro 17498
gen 17499
gen 17500
mp 1886 17361 17501
intro 17502
mp 1498 17236 3286
mp 1526 3286 17504
intro 17505
dne 17506
intro 17507
mp 1868 3286 17508
intro 17481
mp 1869 17509 17510
intro 17511
gen 17512
mp 1873 17503 17513
intro 17514
imp 17383 89
all 17516
imp 17517 89
spec 1817 5 3286
spec 17518 1 17519
imp 4063 1831
imp 1831 4063
imp 17522 89
imp 17521 17523
imp 17524 89
+ 142 1507
+ 127 1078
= 17526 17527
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 17525
imp 17525 17534
imp 17536 89
imp 17535 17537
+ 490 1507
= 17539 1820
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
= 142 1095
imp 17547 89
all 17548
imp 17549 89
imp 17550 1099
imp 1099 17550
imp 17552 89
imp 17551 17553
imp 17554 89
imp 17546 17555
imp 17555 17546
imp 17557 89
imp 17556 17558
imp 17559 89
spec 1842 17 3286
spec 17560 5 17561
mp 17535 3286 3286
intro 17563
intro 17564
mp 17538 17562 17565
intro 17566
dne 17567
+ 142 1078
= 1819 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
= 17526 1820
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
+ 17 1507
= 17584 17569
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17583 17591
= 17584 17527
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 1827 17599
all 17600
spec 1171 1066 3286
spec 17601 5 17602
spec 17592 17 17603
imp 17576 1103
imp 1103 17576
imp 17606 89
imp 17605 17607
+ 490 1078
= 17526 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 1103
imp 1103 17616
imp 17618 89
imp 17617 17619
imp 17620 89
imp 498 17621
= 17539 17527
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 1103
imp 1103 17629
imp 17631 89
imp 17630 17632
imp 17633 89
imp 133 17634
all 17635
imp 17534 1103
imp 1103 17534
imp 17638 89
imp 17637 17639
imp 17640 89
imp 120 17641
all 17642
all 17643
spec 1856 1066 3286
spec 17644 5 17645
spec 17636 17 17646
spec 17622 1 17647
mp 1809 3286 3286
intro 17649
intro 17650
mp 1812 3286 17651
intro 17652
dne 17653
mp 501 17654 3286
mp 216 17648 17655
mp 17606 3286 3286
intro 17657
intro 17658
mp 17608 17656 17659
intro 17660
dne 17661
spec 17293 1 3286
mp 1813 17663 3286
mp 1099 4095 17664
mp 1103 17662 17665
mp 17576 17604 17666
mp 17534 17568 17667
mp 17525 3286 17668
intro 17669
gen 17670
mp 1815 17520 17671
intro 17672
dne 17673
intro 17674
mp 1860 3286 17675
mp 17605 3286 3286
intro 17677
intro 17678
mp 17608 17656 17679
intro 17680
dne 17681
= 17584 17609
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17546 17689
spec 17601 17 17602
spec 17690 5 17691
mp 17536 3286 3286
intro 17693
intro 17694
mp 17538 17562 17695
intro 17696
dne 17697
mp 17525 17698 3286
mp 17534 17692 17699
mp 17576 17682 17700
mp 1103 4610 17701
intro 17702
gen 17703
intro 17704
mp 1861 17676 17705
intro 17706
intro 17707
gen 17708
gen 17709
mp 1867 17515 17710
intro 17711
+ 148 1238
= 1247 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 1847
imp 1847 17720
imp 17722 89
imp 17721 17723
+ 490 17
+ 17725 1395
= 1394 17726
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 5788
imp 5788 17733
imp 17735 89
imp 17734 17736
imp 17737 89
+ 1269 6111
= 15400 17739
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 12278
imp 12278 17746
imp 17748 89
imp 17747 17749
imp 17750 89
all 17751
spec 1284 127 3286
spec 17752 17 17753
spec 17738 1 17754
mp 17721 3286 3286
intro 17756
intro 17757
mp 17724 17755 17758
intro 17759
dne 17760
= 1 150
refl 25
law 17763
subst 17762 25 5 3286 17764
subst 15393 5 25 17765 3286
mp 17720 17761 17766
intro 17767
mp 1848 3286 17768
mp 17722 3286 3286
intro 17770
intro 17771
mp 17724 17755 17772
intro 17773
dne 17774
mp 1847 17775 3286
subst 15393 25 5 3286 17776
intro 17777
mp 1849 17769 17778
intro 17779
intro 17780
gen 17781
gen 17782
gen 17783
gen 17784
mp 1857 17712 17785
intro 17786
+ 0 1078
= 17584 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 1103
spec 1147 1066 3286
spec 17796 1 17797
= 1819 17788
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17583 1827
imp 17576 17806
imp 1827 17583
imp 17534 17808
all 17809
all 17810
spec 1332 1066 3286
spec 17811 1 17812
spec 17810 5 17813
spec 17807 0 17814
spec 17592 1 17603
mp 1827 17816 3286
mp 17599 17815 17817
imp 1103 17795
spec 1267 1066 3286
spec 17819 5 17820
imp 1831 4082
imp 4082 1831
imp 17823 89
imp 17822 17824
spec 1108 5 3286
mp 17822 3286 3286
intro 17827
intro 17828
mp 17825 17826 17829
intro 17830
dne 17831
mp 1831 17832 3286
mp 4082 17821 17833
mp 17805 17818 17834
mp 17795 17798 17835
mp 1103 4610 17836
intro 17837
mp 1832 3286 17838
mp 17823 3286 3286
intro 17840
intro 17841
mp 17825 17826 17842
intro 17843
dne 17844
spec 17796 5 17797
imp 1827 17546
imp 17629 17847
all 17848
spec 17811 5 17812
spec 17849 1 17850
spec 17809 0 17851
spec 17601 1 17602
spec 17600 5 17853
mp 17599 17854 17817
mp 1827 17852 17855
spec 17819 1 17820
mp 1103 17857 17245
mp 17795 17856 17858
mp 17805 17846 17859
mp 4082 17845 17860
intro 17861
mp 1833 17839 17862
intro 17863
intro 17864
mp 1837 3286 17865
+ 51 1507
= 17867 1820
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
+ 51 1078
= 1819 17875
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
= 17526 17875
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17874 17583
imp 17889 17890
spec 17849 51 17850
spec 17891 1 17892
imp 1067 1047
= 1079 127
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 1077 17899
imp 17900 89
imp 1073 17901
imp 17902 89
imp 17894 17903
imp 17904 89
imp 17905 89
all 17906
imp 1482 89
all 17908
imp 17909 89
spec 1064 5 3286
spec 17910 1066 17911
imp 1067 1028
= 1079 142
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 1077 17918
imp 17919 89
imp 1073 17920
imp 17921 89
imp 17913 17922
imp 17923 89
imp 17924 301
imp 4063 89
all 17925
imp 17926 17927
imp 17927 17926
imp 17929 89
imp 17928 17930
spec 1505 17 3286
mp 17928 3286 3286
intro 17933
intro 17934
mp 17931 17932 17935
intro 17936
dne 17937
mp 17926 17938 3286
spec 17925 1 17939
mp 17905 17940 3286
spec 17600 17 17853
imp 17924 17689
spec 15281 1066 15282
spec 17943 1 17944
mp 17905 17945 3286
mp 17591 17942 17946
subst 17546 1 51 17941 17947
mp 17889 3286 17948
intro 17949
gen 17950
mp 17907 17912 17951
intro 17952
dne 17953
mp 17882 17893 17954
= 17584 17875
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
spec 17600 51 17853
imp 1090 89
all 17964
spec 1063 1066 14934
imp 17905 301
all 17967
imp 17362 17968
imp 17968 17362
imp 17970 89
imp 17969 17971
spec 1505 5 3286
mp 17969 3286 3286
intro 17974
intro 17975
mp 17972 17973 17976
intro 17977
dne 17978
mp 17522 3286 3286
intro 17980
intro 17981
mp 17524 3286 17982
intro 17983
dne 17984
mp 1831 17985 3286
mp 4063 3286 17986
intro 17987
mp 17362 17979 17988
spec 17967 1 17989
mp 1090 17990 3286
imp 17905 17591
imp 1482 15377
all 17993
spec 1228 5 3286
spec 17994 1066 17995
spec 17992 1 17996
mp 1090 17997 3286
mp 17599 17854 17998
subst 17583 1 51 17991 17999
mp 17882 3286 18000
intro 18001
gen 18002
mp 17965 17966 18003
intro 18004
dne 18005
mp 17962 17963 18006
mp 17874 17955 18007
mp 1827 3286 18008
intro 18009
+ 0 1507
= 18011 1820
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
= 17526 17788
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18018 17583
imp 18025 18026
spec 17849 0 17850
spec 18027 1 18028
mp 17805 18029 17834
spec 17600 0 17853
mp 1835 3286 17428
intro 18032
dne 18033
mp 1831 18034 3286
mp 1099 4095 18035
mp 1103 17857 18036
mp 17795 18031 18037
mp 18018 18030 18038
mp 1827 3286 18039
intro 18040
mp 17362 18010 18041
intro 18042
dne 18043
intro 18044
mp 1838 17866 18045
intro 18046
gen 18047
gen 18048
mp 1843 17787 18049
intro 18050
spec 17275 1 17276
mp 215 18052 3286
imp 17292 89
all 18054
imp 18055 89
spec 18054 1 3286
mp 1809 3286 3720
mp 132 3286 3286
intro 18059
dne 18060
intro 18061
mp 1810 18058 18062
intro 18063
mp 1813 18057 18064
intro 18065
mp 18056 3286 18066
intro 18067
gen 18068
mp 218 18053 18069
intro 18070
dne 18071
mp 1816 3286 18072
intro 18073
= 4532 5
imp 219 18075
= 0 0
imp 123 18077
imp 18078 89
imp 18076 18079
imp 18080 89
spec 1814 0 3286
= 4534 1
spec 228 5 3372
mp 219 18084 3286
mp 123 18085 3286
subst 18083 1 5 18086 4538
intro 18087
mp 18076 3286 18088
intro 3464
mp 18078 18089 18090
intro 18091
mp 18081 18082 18092
intro 18093
mp 1816 3286 18094
intro 18095
mp 215 18074 18096
intro 18097
dne 18098
gen 18099
gen 18100
mp 1818 18051 18101
intro 18102
= 1533 1784
imp 18104 89
all 18105
imp 18106 89
imp 1789 1537
imp 18107 18108
imp 123 1537
imp 1660 18110
all 18111
spec 140 1066 3286
spec 18112 1784 18113
spec 18109 1 18114
= 1533 6
imp 18116 89
all 18117
imp 18118 89
imp 370 18119
spec 190 51 3286
spec 18120 1066 18121
mp 1073 18122 4517
mp 18107 18115 18123
mp 1789 18124 3286
mp 1537 5150 18125
mp 3412 18126 5158
intro 18127
mp 1538 5595 18128
imp 4052 89
spec 4051 1 3286
spec 1778 1 3286
spec 1777 5 18132
mp 4082 3286 17833
intro 18134
mp 17362 17424 18135
mp 1775 18133 18136
mp 409 18137 3286
mp 1526 7390 18138
intro 18139
mp 1799 4588 18140
intro 18141
mp 1802 18131 18142
intro 18143
intro 18144
mp 409 18145 7395
intro 18146
mp 1544 18147 7400
intro 18148
mp 1763 18149 3286
mp 18130 3286 18150
intro 18151
gen 18152
mp 1765 18129 18153
intro 18154
dne 18155
mp 1805 3286 18156
intro 18157
= 1066 5
= 1066 1
imp 18160 89
imp 1789 18161
spec 204 1066 3286
spec 18162 5 18163
mp 3397 18164 3286
= 1 1507
subst 3978 51 1 5158 4952
refl 1078
law 18168
subst 18166 1078 1066 18167 18169
subst 18160 1078 5 3286 18170
mp 18159 18165 18171
intro 18172
mp 1538 5595 18173
imp 615 1797
imp 18175 89
imp 18176 89
imp 1544 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
spec 18180 1 3286
imp 1122 1145
imp 1452 18184
spec 1584 5 15975
spec 18185 17 18186
mp 409 18187 3286
* 5 1066
= 18189 17
spec 1450 1066 3286
* 17 1066
= 18192 1
+ 5 5
* 1066 17
= 1 18195
= 18195 1
* 3313 5
* 3313 17
= 18199 1
+ 258 258
+ 7451 7451
= 18202 1
+ 5 258
+ 17 7451
= 18205 25
refl 18204
law 18207
subst 18206 258 5 9043 18208
= 18202 10824
refl 18201
law 18211
subst 18210 258 5 9043 18212
subst 18203 18204 18194 18209 18213
spec 4869 5 4875
subst 18200 18201 18194 18214 18215
= 18195 6551
refl 1507
law 18218
subst 18217 1066 3313 3334 18219
subst 18197 18198 18194 18216 18220
subst 18196 1507 18194 18221 18219
* 5 3313
* 17 3313
= 18224 1
+ 4273 4273
+ 14213 14213
= 18227 1
+ 5 4273
+ 17 14213
= 18230 25
refl 18229
law 18232
subst 18231 4273 5 4274 18233
+ 1 14213
= 18227 18235
refl 18226
law 18237
subst 18236 4273 5 4274 18238
subst 18228 18229 18194 18234 18239
* 17 257
+ 14213 70
= 18241 18242
* 127 8
+ 163 379
= 18244 18245
all 18246
spec 74 5 3286
spec 18247 51 18248
spec 18243 51 18249
subst 18225 18226 18194 18240 18250
= 18192 70
refl 18189
law 18253
subst 18252 1066 3313 3334 18254
subst 18193 18223 18194 18251 18255
subst 18193 18194 1507 18222 18256
subst 18193 1507 17 3286 18257
mp 18190 18191 18258
intro 18259
mp 1452 18188 18260
mp 300 3286 18261
spec 1782 1 3286
mp 1544 18263 3286
= 1791 127
imp 18265 89
all 18266
imp 18267 89
= 1791 142
imp 18269 89
all 18270
imp 18271 89
spec 18270 1 3286
* 1790 5
= 18274 1
* 1066 59
* 1066 69
= 18277 1
= 18277 1078
refl 18276
law 18280
subst 18279 59 17 3286 18281
subst 18278 18195 127 3286 18282
= 1 18277
* 1066 64
= 18285 18274
subst 1047 5 1066 3286 5195
* 1066 1507
= 18288 1
+ 1 1095
+ 1 18290
= 1 18274
* 4748 1
* 4748 5
= 18294 1
* 4747 1
+ 55 18296
* 4747 5
+ 258 18298
= 18299 1
+ 1 18296
+ 5 18298
= 18302 8
= 18298 1
+ 55 4867
+ 258 18198
= 18306 1
+ 1 4867
+ 5 18198
= 18309 8
= 18198 1
= 18201 1
+ 1 55
= 18204 8
refl 18313
law 18315
subst 18314 55 1 17134 18316
+ 1 258
= 18201 18318
refl 4868
law 18320
subst 18319 55 1 17134 18321
subst 18312 18313 1095 18317 18322
spec 4869 1 4875
subst 18311 4868 1095 18323 18324
refl 18308
law 18326
subst 18310 4867 1095 18325 18327
+ 1 18198
= 18306 18329
refl 18305
law 18331
subst 18330 55 1 17134 18332
subst 18307 18308 18290 18328 18333
= 18296 18305
spec 4873 3313 4874
spec 18335 1 18336
subst 18304 18305 18290 18334 18337
refl 18301
law 18339
subst 18303 18296 18290 18338 18340
+ 1 18298
= 18299 18342
refl 18297
law 18344
subst 18343 55 1 17134 18345
subst 18300 18301 18291 18341 18346
= 18293 18297
spec 4873 4747 4874
spec 18348 1 18349
subst 18295 18297 18291 18347 18350
= 18274 64
refl 1791
law 18353
subst 18352 1790 4748 4821 18354
subst 18275 18293 18291 18351 18355
subst 18292 1791 18291 18356 18354
* 3313 1095
* 3313 18194
= 18359 1
+ 1095 1095
+ 18194 1
+ 5 8
= 18362 18363
spec 22 1 10133
spec 18364 1095 18365
* 51 1095
+ 18367 18367
* 51 18194
+ 18369 18369
= 18370 1
+ 1095 18367
+ 18194 18369
= 18373 18362
= 18369 1
spec 4853 1 4854
spec 4852 1 18376
subst 18375 4868 1095 18323 18377
refl 18372
law 18379
subst 18374 18367 1095 18378 18380
+ 1 18369
= 18370 18382
refl 18368
law 18384
subst 18383 18367 1095 18378 18385
subst 18371 18372 18361 18381 18386
spec 4869 1095 4875
subst 18360 18368 18361 18387 18388
subst 18360 18361 18291 18366 18389
* 3313 1078
* 3313 1507
= 18392 4867
= 1507 1
= 1507 64
subst 18395 1066 3313 3334 18169
subst 18394 4867 1095 18325 18396
refl 18391
law 18398
subst 18393 1078 1095 18397 18399
* 1 1507
= 18288 18401
* 1066 1078
refl 18403
law 18404
subst 18402 1066 3313 3334 18405
subst 18289 18391 18358 18400 18406
subst 18289 18358 18291 18390 18407
subst 18289 18291 1791 18357 18408
subst 18286 1066 5 18287 18409
subst 18284 18276 1791 18410 18281
subst 18275 18276 127 18283 18411
mp 18265 18273 18412
intro 18413
mp 18272 3286 18414
intro 18415
gen 18416
mp 408 3286 18417
intro 18418
dne 18419
mp 18268 3286 18420
intro 18421
mp 1780 18264 18422
mp 1526 18262 18423
intro 18424
mp 4047 4588 18425
intro 18426
mp 4050 18183 18427
intro 18428
intro 18429
mp 409 18430 7395
intro 18431
mp 1544 18432 7400
intro 18433
mp 1763 18434 3286
mp 18182 3286 18435
intro 18436
gen 18437
mp 1765 18174 18438
intro 18439
dne 18440
mp 18130 3286 18441
intro 18442
gen 18443
mp 1102 3286 18444
intro 18445
dne 18446
mp 1805 3286 18447
intro 18448
mp 1769 18158 18449
intro 18450
dne 18451
intro 18452
intro 18453
gen 18454
mp 1808 18103 18455
intro 18456
intro 17260
intro 18458
gen 18459
mp 1783 18457 18460
intro 18461
imp 1122 1103
imp 4067 18463
spec 4085 5 4086
spec 18464 1 18465
mp 4082 18466 17833
mp 1145 18467 3286
mp 1103 17217 18468
intro 18469
mp 17362 17424 18470
intro 18471
intro 18472
gen 18473
gen 18474
mp 1779 18462 18475
intro 18476
mp 1103 4610 3286
mp 1099 17425 18478
intro 18479
intro 18480
gen 18481
mp 1771 18477 18482
intro 18483
imp 249 1767
all 18485
all 18486
imp 5552 1767
spec 18486 208 3286
spec 18488 1 18489
mp 5548 18490 5556
gen 18491
intro 18492
all 18488
imp 18486 18494
all 18495
imp 5566 1767
all 18497
ind 18486
mp 18498 18499 5593
spec 1580 1 3286
mp 370 3417 17197
mp 3413 18502 3474
mp 1537 18501 18503
mp 1545 18504 3286
imp 1544 1732
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 541 1767
spec 18511 1 3286
mp 249 18512 3286
mp 1537 5150 3286
mp 3412 18514 5158
intro 18515
mp 1538 18513 18516
imp 615 89
imp 1544 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
spec 18521 1 3286
mp 1452 18188 3286
mp 300 4588 18525
intro 18526
mp 18507 18524 18527
intro 18528
intro 18529
mp 409 18530 7395
intro 18531
mp 1544 18532 7400
intro 18533
mp 1763 18534 3286
mp 18523 3286 18535
intro 18536
gen 18537
mp 1765 18517 18538
intro 18539
dne 18540
intro 18541
mp 249 3286 3286
intro 18543
intro 18544
mp 1571 3286 18545
intro 18546
dne 18547
mp 249 18542 18548
intro 18549
mp 1571 3286 5153
intro 18551
dne 18552
mp 1537 18550 18553
intro 18554
mp 1572 3286 3286
intro 18556
intro 18557
mp 1574 3286 18558
intro 18559
dne 18560
mp 1572 18555 18561
intro 18562
mp 1574 3286 7392
intro 18564
dne 18565
mp 409 18563 18566
intro 18567
mp 1575 18568 3286
mp 18510 3286 18569
intro 18570
gen 18571
mp 1577 18505 18572
intro 18573
dne 18574
mp 1766 3286 18575
intro 18576
imp 92 89
imp 1544 18578
imp 18579 89
spec 1764 1 3286
mp 92 4588 15955
intro 18582
mp 18580 18581 18583
intro 18584
mp 1766 3286 18585
intro 18586
mp 1545 18577 18587
intro 18588
dne 18589
mp 1766 3286 18590
intro 18591
imp 1761 1769
imp 18593 89
spec 1764 1066 3286
mp 1761 3286 3286
subst 1103 0 1 3457 3985
mp 1103 18596 18597
intro 18598
mp 18594 18595 18599
intro 18600
mp 1766 3286 18601
intro 18602
mp 207 18592 18603
intro 18604
dne 18605
intro 18606
intro 18607
imp 1000 1767
spec 18609 1 3286
mp 541 18610 7502
intro 18611
gen 18612
mp 18486 18608 18613
intro 18614
gen 18615
intro 18616
gen 18617
mp 18496 18500 18618
mp 18487 18493 18619
mp 1768 18484 18620
intro 18621
= 8 51
imp 18623 89
all 18624
imp 18625 89
imp 1754 89
imp 18626 18627
imp 1537 18628
all 18629
= 1785 4745
imp 18631 89
all 18632
imp 18633 89
= 1785 1603
imp 18635 89
all 18636
imp 18637 89
imp 219 18627
imp 1537 18639
all 18640
imp 18641 1761
imp 18638 18642
imp 1750 18643
spec 1745 1066 3286
spec 18644 51 18645
+ 1066 0
= 18647 1066
spec 1748 0 3286
= 18647 1
= 18647 4532
refl 18647
law 18652
subst 18651 1066 3313 3334 18653
subst 18650 4797 3313 4801 18654
subst 18650 3313 1066 4942 18655
mp 18648 18649 18656
intro 18657
mp 1750 18646 18658
+ 1784 51
= 18660 4745
spec 18632 51 3286
= 18660 1
= 1 4745
subst 18664 4745 4748 4890 4887
= 18660 3310
refl 18660
law 18667
subst 18666 1784 4747 4816 18668
subst 18663 4751 4748 4775 18669
subst 18663 4748 4745 18665 18670
mp 18661 18662 18671
intro 18672
mp 18634 18659 18673
= 1533 51
imp 18675 89
all 18676
imp 18677 89
spec 196 51 3286
spec 18112 1 18113
spec 18111 51 18680
mp 1537 18681 3286
mp 18626 18682 3286
mp 18678 18679 18683
intro 18684
intro 18685
intro 18686
gen 18687
mp 18630 18674 18688
mp 1761 18622 18689
intro 18690
= 1609 142
imp 18692 89
all 18693
imp 18694 89
= 676 1603
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 18695 18700
imp 18701 89
imp 18702 123
all 18703
imp 18704 1732
imp 1537 18705
all 18706
imp 18707 89
imp 1660 18708
imp 18709 89
imp 1741 18710
imp 18710 1741
imp 18712 89
imp 18711 18713
spec 1730 5 3286
mp 18712 3286 3286
intro 18716
intro 18717
mp 18714 18715 18718
intro 18719
dne 18720
imp 405 18518
imp 1537 18722
spec 18723 1 3286
mp 1537 18724 3286
imp 5580 89
imp 18726 405
spec 255 5 3286
spec 18727 1 18728
imp 18702 89
all 18730
spec 1648 17 3286
= 676 142
imp 18733 89
all 18734
imp 18735 89
spec 196 127 3286
* 424 424
+ 18738 1
= 18739 142
imp 18740 89
all 18741
imp 18742 89
= 676 18738
imp 18744 89
all 18745
imp 18746 89
* 675 675
= 4125 18748
imp 18749 89
all 18750
imp 18751 89
+ 18748 1
= 18753 5
imp 18754 89
all 18755
imp 18756 89
= 4125 5
imp 18758 89
all 18759
imp 18760 89
imp 18757 18761
imp 18752 18762
= 5307 17
imp 18764 89
all 18765
imp 18766 89
= 5307 5
imp 18768 89
all 18769
imp 18770 89
imp 123 18771
imp 18767 18772
all 18773
* 183 183
spec 140 424 3286
spec 18774 18775 18776
spec 18763 127 18777
mp 18747 18778 3286
= 18739 465
imp 18780 89
all 18781
imp 18782 89
= 18753 1696
imp 18784 89
all 18785
imp 18786 89
= 1697 5
imp 18788 89
all 18789
imp 18790 89
imp 18791 18757
imp 18787 18792
* 677 677
+ 18794 1
= 18795 17
imp 18796 89
all 18797
imp 18798 89
= 18795 5
imp 18800 89
all 18801
imp 18802 89
imp 123 18803
imp 18799 18804
all 18805
* 1 1
spec 140 18775 3286
spec 18806 18807 18808
spec 18793 127 18809
= 18753 69
imp 18811 89
all 18812
imp 18813 89
imp 16674 18814
imp 16670 18815
= 4125 127
imp 18817 89
all 18818
imp 18819 89
+ 16404 1
= 18821 163
imp 18822 89
all 18823
imp 18824 89
imp 123 18825
imp 18820 18826
all 18827
= 5307 127
imp 18829 89
all 18830
imp 18831 89
* 903 17
+ 18833 1
= 18834 163
imp 18835 89
all 18836
imp 18837 89
imp 123 18838
imp 18832 18839
all 18840
all 18841
spec 172 183 3286
spec 18842 1 18843
spec 18828 183 18844
spec 18816 1 18845
imp 136 16674
imp 1669 18847
= 4125 17
imp 18849 89
all 18850
imp 18851 89
imp 123 18761
imp 18852 18853
all 18854
spec 140 183 3286
spec 18855 5 18856
spec 18848 1 18857
mp 5576 18858 3286
= 1609 490
imp 18860 89
all 18861
imp 18862 89
= 4125 1603
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 18863 18868
imp 18869 89
imp 18870 136
spec 18871 1 3286
mp 18702 18872 3286
mp 123 18859 18873
mp 5580 18846 18874
mp 5580 18875 18874
mp 18783 18810 18876
mp 18695 3286 3286
intro 18878
intro 18879
mp 18701 3286 18880
intro 18881
dne 18882
mp 18695 18877 18883
mp 18743 18779 18884
mp 18736 18737 18885
mp 89 3286 18886
intro 18887
gen 18888
mp 18731 18732 18889
intro 18890
dne 18891
intro 18892
mp 253 18729 18893
mp 219 18725 18894
mp 300 18895 3286
intro 18896
intro 18897
intro 18898
gen 18899
mp 18707 4519 18900
intro 18901
mp 18710 18721 18902
intro 18903
intro 18904
intro 18905
gen 18906
gen 18907
mp 1746 18691 18908
intro 18909
mp 1537 3286 5156
imp 1712 89
all 18912
spec 1648 5 3286
imp 5580 1545
imp 2350 18915
imp 1122 18916
spec 1664 5 3286
spec 18917 17 18918
mp 1452 18919 3286
mp 1660 18920 3286
= 779 183
imp 18922 89
all 18923
imp 18924 89
imp 201 5580
imp 18925 18926
spec 16677 208 16678
spec 18927 17 18928
imp 136 7497
spec 190 5 3286
spec 18930 1 18931
imp 18702 136
spec 18933 1 3286
mp 1712 18934 3286
mp 123 18932 18935
mp 188 18929 18936
imp 18702 1000
spec 1694 17 3286
mp 2350 18939 10626
spec 18938 1 18940
mp 1712 18941 3286
mp 541 18937 18942
mp 854 18921 18943
mp 2356 18944 3286
mp 89 3286 18945
intro 18946
gen 18947
mp 18913 18914 18948
intro 18949
dne 18950
intro 18951
intro 18952
intro 18953
gen 18954
mp 1722 18911 18955
intro 18956
intro 18957
mp 1726 3286 18958
mp 1537 18501 3286
mp 1545 18960 3286
imp 18870 123
all 18962
imp 18963 18518
imp 1537 18964
spec 18965 1 3286
mp 2350 10620 3286
mp 611 10618 18967
mp 10617 18968 10631
intro 18969
mp 2237 7380 18970
mp 206 18971 3465
intro 18972
mp 3419 3425 18973
mp 370 3417 18974
imp 5580 1194
spec 204 5 3286
spec 18976 17 18977
mp 854 18978 3286
subst 4108 51 1 5158 4274
subst 7373 59 5 18980 7375
subst 1193 59 17 3286 18981
mp 2187 18979 18982
intro 18983
mp 301 18984 3472
intro 18985
mp 3413 18975 18986
mp 1537 18966 18987
= 1697 142
imp 18989 89
all 18990
imp 18991 89
* 127 127
+ 18993 1
= 18994 490
imp 18995 89
all 18996
imp 18997 89
imp 18998 18871
= 1697 292
imp 19000 89
all 19001
imp 19002 89
= 1609 292
imp 19004 89
all 19005
imp 19006 89
= 5307 1603
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 19007 19012
imp 19013 89
imp 19014 123
imp 19003 19015
all 19016
spec 1716 127 3286
spec 19017 5 19018
spec 18999 1 19019
all 1003
imp 19021 89
= 1697 474
imp 19023 89
all 19024
imp 19025 89
= 18994 1177
imp 19027 89
all 19028
imp 19029 89
+ 1177 1
= 19031 5
imp 19032 89
all 19033
imp 19034 89
= 18994 5
imp 19036 89
all 19037
imp 19038 89
imp 19035 19039
imp 19030 19040
* 142 142
+ 19042 1
= 19043 17
imp 19044 89
all 19045
imp 19046 89
= 19043 5
imp 19048 89
all 19049
imp 19050 89
imp 123 19051
imp 19047 19052
all 19053
spec 140 465 3286
spec 19054 69 19055
spec 19041 127 19056
= 18994 1149
imp 19058 89
all 19059
imp 19060 89
imp 136 19061
imp 17287 19062
= 143 490
imp 19064 89
all 19065
imp 19066 89
= 162 1235
imp 19068 89
all 19069
imp 19070 89
imp 123 19071
imp 19067 19072
all 19073
= 9777 127
imp 19075 89
all 19076
imp 19077 89
+ 10338 1
= 19079 163
imp 19080 89
all 19081
imp 19082 89
imp 123 19083
imp 19078 19084
all 19085
all 19086
spec 172 5 3286
spec 19087 17 19088
spec 19074 5 19089
spec 19063 5 19090
imp 132 89
imp 749 89
imp 19093 489
spec 221 17 3286
spec 19094 5 19095
mp 19092 19096 3286
mp 501 19091 19097
mp 14842 19098 14868
mp 19026 19057 19099
= 69 127
= 474 1
imp 19102 19035
spec 125 69 3286
spec 19103 127 19104
mp 19101 19105 3286
mp 19022 19100 19106
mp 18992 19020 19107
mp 18702 19108 3286
intro 19109
gen 19110
mp 18704 18988 19111
mp 300 19112 7379
mp 89 3286 19113
intro 19114
all 18933
spec 18965 5 3286
mp 1660 19117 3286
= 18994 142
imp 19119 89
all 19120
imp 19121 89
= 19043 490
imp 19123 89
all 19124
imp 19125 89
imp 18870 749
imp 19126 19127
spec 19017 17 19018
spec 19128 1 19129
= 18994 474
imp 19131 89
all 19132
imp 19133 89
= 19043 1177
imp 19135 89
all 19136
imp 19137 89
imp 19035 19051
imp 19138 19139
* 490 490
+ 19141 1
= 19142 17
imp 19143 89
all 19144
imp 19145 89
= 19142 5
imp 19147 89
all 19148
imp 19149 89
imp 123 19150
imp 19146 19151
all 19152
spec 140 1696 3286
spec 19153 69 19154
spec 19140 127 19155
= 143 142
imp 19157 89
all 19158
imp 19159 89
= 19043 1149
imp 19161 89
all 19162
imp 19163 89
imp 749 19164
imp 19160 19165
= 9777 490
imp 19167 89
all 19168
imp 19169 89
= 19079 1235
imp 19171 89
all 19172
imp 19173 89
imp 123 19174
imp 19170 19175
all 19176
= 9789 127
imp 19178 89
all 19179
imp 19180 89
+ 14088 1
= 19182 163
imp 19183 89
all 19184
imp 19185 89
imp 123 19186
imp 19181 19187
all 19188
all 19189
spec 172 17 3286
spec 19190 17 19191
spec 19177 17 19192
spec 19166 5 19193
spec 107 17 3286
mp 14846 19194 19195
mp 132 19196 3286
mp 19134 19156 19197
mp 19022 19198 19106
mp 19122 19130 19199
mp 18702 19200 3286
intro 19201
gen 19202
mp 19116 19118 19203
mp 1452 19204 3286
mp 89 3286 19205
intro 19206
mp 215 19115 19207
intro 19208
dne 19209
mp 89 3286 19210
intro 19211
gen 19212
mp 408 3286 19213
intro 19214
dne 19215
intro 19216
mp 249 19217 18548
intro 19218
mp 1537 19219 18553
intro 19220
mp 1572 19221 18561
intro 19222
mp 409 19223 18566
intro 19224
mp 1575 19225 3286
mp 89 3286 19226
intro 19227
gen 19228
mp 1577 18961 19229
intro 19230
dne 19231
intro 19232
dne 19233
intro 19234
mp 1722 3286 3286
intro 19236
intro 19237
mp 1724 3286 19238
intro 19239
dne 19240
mp 1722 19235 19241
intro 19242
mp 1724 3286 5153
intro 19244
dne 19245
mp 1537 19243 19246
intro 19247
mp 1725 19248 3286
intro 19249
mp 1727 18959 19250
intro 19251
gen 19252
mp 1731 18910 19253
intro 19254
spec 255 1 3286
spec 254 5 19256
= 779 127
imp 19258 89
all 19259
imp 19260 89
spec 196 17 3286
+ 1603 1
= 19263 127
imp 19264 89
all 19265
imp 19266 89
= 676 18775
imp 19268 89
all 19269
imp 19270 89
+ 18775 1
= 19272 5
imp 19273 89
all 19274
imp 19275 89
imp 19276 16674
imp 19271 19277
* 208 208
spec 18855 19279 18856
spec 19278 17 19280
mp 1709 3286 3286
intro 19282
intro 19283
mp 1711 3286 19284
intro 19285
dne 19286
mp 1709 19281 19287
= 19263 1696
imp 19289 89
all 19290
imp 19291 89
= 19272 18993
imp 19293 89
all 19294
imp 19295 89
imp 19039 19276
imp 19296 19297
= 18739 17
imp 19299 89
all 19300
imp 19301 89
= 18739 5
imp 19303 89
all 19304
imp 19305 89
imp 123 19306
imp 19302 19307
all 19308
spec 140 19279 3286
spec 19309 465 19310
spec 19298 17 19311
= 19272 163
imp 19313 89
all 19314
imp 19315 89
imp 201 19316
imp 854 19317
= 779 142
imp 19319 89
all 19320
imp 19321 89
* 424 17
+ 19323 1
= 19324 1149
imp 19325 89
all 19326
imp 19327 89
imp 123 19328
imp 19322 19329
all 19330
* 675 17
+ 19332 1
= 19333 163
imp 19334 89
all 19335
imp 19336 89
imp 123 19337
imp 1669 19338
all 19339
all 19340
spec 172 208 3286
spec 19341 5 19342
spec 19331 208 19343
spec 19318 5 19344
mp 249 19345 3286
mp 249 19346 3286
mp 19292 19312 19347
mp 1701 19348 3286
mp 19267 19288 19349
mp 19261 19262 19350
intro 19351
mp 1570 19257 19352
intro 19353
intro 19354
gen 19355
gen 19356
gen 19357
mp 1717 19255 19358
intro 19359
imp 1712 541
imp 2350 19361
spec 1691 5 3286
spec 19362 1 19363
mp 1660 19364 3286
mp 1628 19365 3286
intro 19366
gen 19367
intro 19368
gen 19369
mp 1695 19360 19370
intro 19371
imp 413 541
spec 251 5 3286
spec 19373 1 19374
= 184 17
imp 19376 89
all 19377
imp 19378 89
spec 196 5 3286
= 1697 17
imp 19381 89
all 19382
imp 19383 89
= 184 1696
imp 19385 89
all 19386
imp 19387 89
= 779 18993
imp 19389 89
all 19390
imp 19391 89
imp 19039 5580
imp 19392 19393
spec 16677 465 16678
spec 19394 5 19395
spec 1687 5 3286
mp 1660 19397 3286
mp 19388 19396 19398
= 1697 465
imp 19400 89
all 19401
imp 19402 89
= 18994 1696
imp 19404 89
all 19405
imp 19406 89
imp 18791 19039
imp 19407 19408
spec 19054 18807 19055
spec 19409 5 19410
= 18994 69
imp 19412 89
all 19413
imp 19414 89
imp 136 19415
imp 132 19416
spec 19087 1 19088
spec 170 5 19418
spec 19417 1 19419
mp 123 19420 3286
mp 123 19421 3286
mp 19403 19411 19422
mp 1621 3286 3286
intro 19424
intro 19425
mp 1627 3286 19426
intro 19427
dne 19428
mp 1621 19423 19429
mp 19384 19399 19430
mp 19379 19380 19431
intro 19432
mp 215 19375 19433
intro 19434
intro 19435
gen 19436
gen 19437
mp 1692 19372 19438
intro 19439
= 17106 465
imp 19441 89
all 19442
imp 19443 89
spec 17125 18807 17127
mp 17114 19445 17142
= 17119 1696
imp 19447 89
all 19448
imp 19449 89
imp 18791 17123
imp 19450 19451
spec 17169 18807 17170
spec 19452 18807 19453
= 17119 69
imp 19455 89
all 19456
imp 19457 89
imp 123 19458
imp 366 19459
imp 1660 19460
spec 17189 1 17190
spec 17188 1 19462
spec 19461 1 19463
mp 1537 19464 3286
spec 4510 1 4515
mp 1073 19466 4517
mp 1537 19467 3286
mp 370 19465 19468
mp 107 19469 17199
mp 19444 19454 19470
= 18807 18807
= 465 1
imp 19473 18791
spec 125 18807 3286
spec 19474 18807 19475
refl 18807
law 19477
mp 19472 19476 19478
mp 1613 19471 19479
mp 19444 19446 19480
intro 19481
gen 19482
mp 1688 19440 19483
intro 19484
= 1671 19332
imp 19486 89
all 19487
imp 19488 89
s 7156
+ 19490 1
* 677 127
= 19491 19492
imp 19493 89
all 19494
imp 19495 89
+ 19492 1
= 19497 5
imp 19498 89
all 19499
imp 19500 89
= 19491 5
imp 19502 89
all 19503
imp 19504 89
imp 19501 19505
imp 19496 19506
= 8372 17
imp 19508 89
all 19509
imp 19510 89
= 8372 5
imp 19512 89
all 19513
imp 19514 89
imp 123 19515
imp 19511 19516
all 19517
spec 140 11458 3286
spec 19518 3429 19519
spec 19507 70 19520
+ 161 51
+ 19522 1
= 19523 19332
imp 19524 89
all 19525
imp 19526 89
= 1671 19522
imp 19528 89
all 19529
imp 19530 89
+ 7156 51
= 19491 19532
imp 19533 89
all 19534
imp 19535 89
+ 19532 1
= 19537 5
imp 19538 89
all 19539
imp 19540 89
imp 19541 19505
imp 19536 19542
spec 19518 11461 19519
spec 19543 3429 19544
= 11458 11461
= 1670 1
imp 19547 19505
spec 125 11458 3286
spec 19548 11461 19549
= 1 19522
= 19522 1
= 19522 3310
refl 11461
law 19554
subst 19553 163 8964 11868 19555
subst 19552 11479 11886 11893 19556
subst 19551 11461 11886 19557 19555
s 8964
= 1 11890
= 11890 1
+ 2265 0
s 19562
= 19563 208
add0 8964
law 19565
refl 11485
law 19567
subst 19564 11484 8964 19566 19568
addS 8964 0
law 19570
subst 19561 11485 19559 19569 19571
refl 11479
law 19573
subst 19560 11479 19559 19572 19574
= 1670 208
refl 11458
law 19577
subst 19576 163 8964 11868 19578
subst 19547 19559 11479 19575 19579
subst 19547 11479 11886 11893 19580
subst 19547 11886 11461 19558 19581
mp 19546 19550 19582
mp 19531 19545 19583
+ 161 17
+ 19585 1
= 19586 19332
imp 19587 89
all 19588
imp 19589 89
= 19523 19585
imp 19591 89
all 19592
imp 19593 89
+ 7156 127
= 19537 19595
imp 19596 89
all 19597
imp 19598 89
+ 19595 1
= 19600 5
imp 19601 89
all 19602
imp 19603 89
imp 19604 19541
imp 19599 19605
+ 6462 51
+ 19607 1
= 19608 17
imp 19609 89
all 19610
imp 19611 89
= 19608 5
imp 19613 89
all 19614
imp 19615 89
imp 123 19616
imp 19612 19617
all 19618
+ 163 5
spec 140 11461 3286
spec 19619 19620 19621
spec 19606 3429 19622
= 162 161
imp 19624 89
all 19625
imp 19626 89
+ 7156 1
= 19628 7156
imp 19629 89
all 19630
imp 19631 89
+ 7156 5
= 19537 19633
imp 19634 89
all 19635
imp 19636 89
imp 370 19637
imp 19632 19638
+ 6462 1
= 19640 6462
imp 19641 89
all 19642
imp 19643 89
+ 6462 17
+ 19645 1
= 19646 12291
imp 19647 89
all 19648
imp 19649 89
imp 123 19650
imp 19644 19651
all 19652
+ 2381 1
= 19654 127
imp 19655 89
all 19656
imp 19657 89
+ 2381 17
+ 19659 1
= 19660 150
imp 19661 89
all 19662
imp 19663 89
imp 123 19664
imp 19658 19665
all 19666
all 19667
spec 159 163 3286
spec 19668 163 19669
spec 19653 51 19670
spec 19639 5 19671
spec 107 163 3286
mp 19627 19672 19673
mp 366 19674 3286
mp 19594 19623 19675
= 19620 3429
= 19585 1
imp 19678 19604
spec 125 19620 3286
spec 19679 3429 19680
+ 5 8964
= 1 19332
= 19332 1
* 9771 5
* 9824 17
= 19686 1
+ 258 163
+ 7451 161
= 19689 1
+ 5 163
+ 17 161
= 19692 25
refl 19691
law 19694
subst 19693 163 8964 11868 19695
+ 1 161
= 19689 19697
refl 19688
law 19699
subst 19698 258 5 9043 19700
subst 19690 19691 19682 19696 19701
* 9824 1
+ 55 1151
= 19703 19704
spec 4873 127 4874
spec 19705 5 19706
subst 19687 19688 19682 19702 19707
= 19332 6551
= 675 1
= 1 9836
= 9836 1
+ 142 0
s 19713
= 19714 208
add0 127
law 19716
refl 9803
law 19718
subst 19715 9434 127 19717 19719
addS 127 0
law 19721
subst 19712 9803 424 19720 19722
refl 9800
law 19724
subst 19711 9800 424 19723 19725
subst 19710 9800 9771 10127 19726
refl 3429
law 19728
subst 19709 424 9771 19727 19729
subst 19684 19685 19682 19708 19730
subst 19683 3429 19682 19731 19729
+ 8964 5
spec 11798 5 11799
= 19585 42
refl 19620
law 19736
subst 19735 163 8964 11868 19737
subst 19678 19733 19682 19734 19738
subst 19678 19682 3429 19732 19739
mp 19677 19681 19740
mp 19590 19676 19741
mp 19527 19584 19742
mp 19489 19521 19743
= 4125 142
imp 19745 89
all 19746
imp 19747 89
= 19497 1149
imp 19749 89
all 19750
imp 19751 89
imp 136 19752
imp 19748 19753
= 5307 490
imp 19755 89
all 19756
imp 19757 89
= 18834 1235
imp 19759 89
all 19760
imp 19761 89
imp 123 19762
imp 19758 19763
all 19764
= 6601 127
imp 19766 89
all 19767
imp 19768 89
* 2058 17
+ 19770 1
= 19771 163
imp 19772 89
all 19773
imp 19774 89
imp 123 19775
imp 19769 19776
all 19777
all 19778
spec 172 424 3286
spec 19779 17 19780
spec 19765 5 19781
spec 19754 1 19782
mp 1669 19783 3286
mp 123 19784 3286
mp 19337 19744 19785
intro 19786
intro 19787
intro 19788
gen 19789
gen 19790
gen 19791
gen 19792
mp 1682 19485 19793
intro 19794
imp 1194 1545
imp 3353 19796
imp 1122 19797
spec 1655 5 3286
spec 19798 1 19799
mp 1145 19800 3286
= 51 5
spec 3964 5 3965
mp 1660 19803 3286
subst 1047 5 51 3286 5195
mp 19802 19804 19805
intro 19806
mp 1651 19801 19807
spec 18976 1 18977
mp 201 19809 3286
mp 202 19808 19810
intro 19811
intro 19812
intro 19813
gen 19814
gen 19815
mp 1665 19795 19816
intro 19817
spec 1540 5 17243
mp 1145 19819 3286
mp 1651 19820 3286
mp 119 3286 19821
intro 19822
intro 19823
intro 19824
intro 19825
gen 19826
gen 19827
mp 1656 19818 19828
intro 19829
= 1609 183
imp 19831 89
all 19832
imp 19833 89
= 12225 1603
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19834 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 1648 19844
all 19845
= 1609 0
imp 19847 89
all 19848
imp 19849 89
= 257 1603
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 19850 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
ind 1648
spec 19858 0 3286
mp 1600 19862 3286
intro 19863
mp 19860 19861 19864
= 1609 675
imp 19866 89
all 19867
imp 19868 89
= 12253 1603
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19869 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 1712 19879
spec 1644 5 3286
spec 19880 1 19881
mp 1628 19882 3286
mp 1642 3286 19883
intro 19884
gen 19885
mp 1647 3286 19886
intro 19887
dne 19888
intro 19889
gen 19890
mp 19846 19865 19891
mp 1649 19830 19892
intro 19893
= 19263 183
imp 19895 89
all 19896
imp 19897 89
* 305 305
= 12225 19899
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 19898 19904
imp 19905 89
spec 1640 208 3286
* 307 307
= 7 19908
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 19276 19913
imp 19914 89
= 8 18775
imp 19916 89
all 19917
imp 19918 89
= 1603 1
imp 19919 19920
imp 19276 19921
spec 229 19279 3286
spec 19922 6 19923
imp 12250 89
= 8 424
imp 19926 89
all 19927
imp 19928 89
imp 19925 19929
spec 255 6 3286
spec 19930 19279 19931
mp 19839 19932 3286
mp 19898 19924 19933
mp 1625 3286 3286
intro 19935
intro 19936
mp 1627 3286 19937
intro 19938
dne 19939
mp 1625 19934 19940
spec 1616 208 3286
subst 19915 19279 6 19941 19942
mp 19906 19907 19943
intro 19944
mp 1642 3286 19945
intro 19946
spec 1640 1 3286
= 25 183
imp 19949 89
all 19950
imp 19951 89
imp 136 18791
imp 1701 19953
= 18994 17
imp 19955 89
all 19956
imp 19957 89
imp 123 19039
imp 19958 19959
all 19960
spec 140 18807 3286
spec 19961 5 19962
spec 19954 6 19963
mp 1621 19964 19429
spec 117 5 3286
mp 19952 19965 19966
mp 19834 3286 19967
mp 19838 19968 3286
intro 19969
mp 19841 19948 19970
intro 19971
mp 1642 3286 19972
intro 19973
mp 19839 19947 19974
intro 19975
dne 19976
intro 19977
gen 19978
gen 19979
mp 1645 19894 19980
intro 19981
spec 107 18807 3286
mp 1613 3286 19983
spec 1607 1 3286
mp 1607 19984 19985
intro 19986
gen 19987
mp 1617 19982 19988
intro 19989
s 18807
+ 19991 1095
= 19992 19279
spec 1605 1095 3286
+ 1601 18194
= 19995 1
+ 1 18807
+ 1 19997
+ 51 19998
= 1 1603
* 257 257
* 4759 4759
= 20002 1
+ 257 19997
spec 4762 19997 11834
* 1 257
+ 4847 20006
* 5 4759
+ 10785 20008
= 20009 1
+ 257 20006
+ 4759 20008
= 20012 4760
= 20008 1
+ 52 18807
+ 4273 465
+ 1 465
= 20016 20017
refl 20015
law 20019
subst 20018 52 1 4326 20020
spec 10804 1 10806
subst 20014 20015 19997 20021 20022
refl 20011
law 20024
subst 20013 20006 19997 20023 20025
+ 1 20008
= 20009 20027
= 10785 1
= 10815 1
+ 51 55
= 10818 257
refl 20031
law 20033
subst 20032 55 1 17134 20034
= 10815 18318
refl 4848
law 20037
subst 20036 1593 51 4837 20038
subst 20030 20031 257 20035 20039
spec 4849 1 4855
subst 20029 4848 257 20040 20041
refl 20007
law 20043
subst 20028 4847 257 20042 20044
subst 20010 20011 20004 20026 20045
spec 4872 257 8982
subst 20003 20007 20004 20046 20047
subst 20003 20004 19999 20005 20048
* 257 208
* 4759 6
= 20051 4870
refl 20050
law 20053
subst 20052 208 257 4548 20054
* 1 6
= 1603 20056
refl 19279
law 20058
subst 20057 208 257 4548 20059
subst 19920 20050 20001 20055 20060
subst 19920 20001 19999 20049 20061
subst 20000 19279 19999 20062 20059
+ 51 18807
+ 20064 1095
+ 51 465
+ 20066 18194
= 20067 1
+ 18807 1095
+ 51 20069
+ 465 18194
+ 51 20071
= 20072 257
= 20071 1
+ 18807 1
+ 1 20075
+ 465 5
+ 5 20077
= 20078 8
= 1609 20017
spec 15 18807 3286
spec 20080 1 20081
refl 20076
law 20083
subst 20079 20075 19997 20082 20084
+ 465 8
+ 5 1609
= 20086 20087
+ 1696 8
+ 5 1697
= 20089 20090
all 20091
spec 34 18807 3286
spec 20092 1 20093
spec 20088 1 20094
subst 20074 20076 19998 20085 20095
refl 20070
law 20097
subst 20073 20069 19998 20096 20098
+ 20066 1
+ 51 1609
= 20100 20101
spec 4763 18807 4764
spec 20102 1095 20103
subst 20068 20070 19999 20099 20104
+ 1 18194
= 19995 20106
= 1601 1
+ 18807 51
spec 20080 51 20081
+ 465 51
= 1 20111
= 20111 1
+ 18807 0
s 20114
+ 465 0
s 20116
= 20117 208
add0 18807
law 20119
refl 20115
law 20121
subst 20118 20114 18807 20120 20122
addS 18807 0
law 20124
subst 20113 20115 19991 20123 20125
refl 20109
law 20127
subst 20112 20109 19991 20126 20128
subst 20108 20109 20064 20110 20129
refl 19992
law 20131
subst 20107 19991 20064 20130 20132
subst 19996 20065 19999 20105 20133
subst 19996 19999 19279 20063 20134
mp 19993 19994 20135
intro 20136
gen 20137
mp 1608 19990 20138
intro 20139
+ 1587 0
= 20141 0
spec 1590 0 3286
= 20141 1
= 20141 4532
mul0 0
law 20146
refl 20141
law 20148
subst 20145 1587 0 20147 20149
subst 20144 4026 0 4031 20150
mp 20142 20143 20151
intro 20152
mp 1592 3286 20153
= 3321 1593
spec 1595 0 3286
= 3321 1
= 1 1593
refl 1593
law 20159
subst 20158 1593 51 4837 20160
subst 20157 51 1593 20161 3325
mp 20155 20156 20162
intro 20163
mp 1597 20154 20164
intro 20165
mp 1600 20140 20166
intro 20167
= 14772 17
spec 4442 59 3286
* 490 69
= 20171 1
* 10338 5
= 20173 1
= 20173 64
refl 14542
law 20176
subst 20175 1149 127 3286 20177
subst 20174 379 17 3286 20178
= 1 20173
* 490 70
= 14497 20181
spec 6458 5 6459
spec 20182 1 20183
subst 20180 14542 14772 20184 20177
subst 20172 14542 17 20179 20185
mp 20169 20170 20186
intro 20187
mp 4444 3286 20188
intro 20189
gen 20190
mp 382 3286 20191
intro 20192
dne 20193
mp 6558 3286 20194
intro 20195
gen 20196
mp 382 3286 20197
intro 20198
dne 20199
intro 20200
intro 20201
gen 20202
gen 20203
gen 20204
mp 1586 20168 20205
intro 20206
spec 1557 1 3286
mp 1537 20208 3286
mp 1545 20209 3286
imp 541 89
imp 1537 20211
imp 20212 89
imp 20213 89
imp 300 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
spec 20217 1 3286
spec 1567 5 7369
mp 409 20221 3286
= 0 5
spec 5756 5 5757
mp 1660 4518 3286
mp 366 20224 20225
mp 20223 20226 5196
intro 20227
mp 1565 20222 20228
mp 206 20229 3465
intro 20230
mp 3419 3425 20231
mp 370 3417 20232
mp 3413 20233 3474
mp 1537 3286 20234
spec 225 1 3286
spec 224 5 20236
mp 1565 5189 20228
mp 219 20237 20238
mp 1546 20239 3286
mp 249 20235 20240
intro 20241
mp 1572 7390 20242
intro 20243
mp 1575 20220 20244
intro 20245
intro 20246
mp 1546 3286 3286
intro 20248
intro 20249
mp 1548 3286 20250
intro 20251
dne 20252
mp 1546 20247 20253
intro 20254
mp 1538 3286 3286
intro 20256
intro 20257
mp 1548 3286 20258
intro 20259
dne 20260
mp 1538 20255 20261
intro 20262
mp 1549 3286 3286
intro 20264
intro 20265
mp 1551 3286 20266
intro 20267
dne 20268
mp 1549 20263 20269
intro 20270
mp 1551 3286 7392
intro 20272
dne 20273
mp 409 20271 20274
intro 20275
mp 1552 20276 3286
mp 20219 3286 20277
intro 20278
gen 20279
mp 1554 20210 20280
intro 20281
dne 20282
intro 20283
intro 20284
gen 20285
mp 1581 20207 20286
intro 20287
mp 206 3286 5219
intro 20289
intro 20290
intro 20291
gen 20292
gen 20293
mp 1569 20288 20294
intro 20295
subst 8924 48 5 3286 8927
subst 1193 48 0 8925 20297
mp 995 3286 20298
intro 20299
gen 20300
mp 1561 3286 20301
intro 20302
dne 20303
intro 20304
gen 20305
mp 1564 20296 20306
intro 20307
imp 1047 89
imp 20309 89
imp 1538 20310
imp 20311 89
imp 20312 89
imp 300 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
spec 20316 1 3286
mp 1546 20256 3286
intro 20320
mp 1549 7390 20321
intro 20322
mp 1552 20319 20323
intro 20324
mp 20318 3286 20325
intro 20326
dne 20327
intro 20328
intro 20329
gen 20330
mp 1541 5151 20331
intro 20332
mp 1544 3286 20333
intro 20334
dne 20335
intro 20336
intro 20337
gen 20338
mp 1558 20308 20339
intro 20340
imp 1067 206
+ 1507 1
= 20343 17
imp 20344 89
imp 1077 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
imp 1073 20350
imp 20351 89
imp 20342 20352
imp 20353 89
imp 20354 89
all 20355
spec 1026 1 3286
spec 1025 1066 20357
= 17 1508
spec 17295 5 3286
+ 18195 51
= 1 20361
= 20361 1
imp 1067 995
+ 18195 1
= 20365 127
imp 20366 89
imp 1077 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 1073 20372
imp 20373 89
imp 20364 20374
imp 20375 89
imp 1067 994
* 1066 127
+ 20378 1
= 20379 142
imp 20380 89
imp 1077 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
imp 1073 20386
imp 20387 89
imp 20377 20388
imp 20389 89
imp 17924 20366
imp 20390 20391
= 20365 490
imp 20393 89
imp 1077 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 1073 20399
imp 20400 89
imp 20364 20401
imp 20402 89
imp 1067 2948
= 1079 490
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
imp 1077 20409
imp 20410 89
imp 1073 20411
imp 20412 89
imp 20404 20413
imp 20414 89
= 20343 142
imp 20415 20416
imp 20403 20417
all 20418
= 1001 292
imp 20420 89
imp 1000 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 611 20426
imp 20427 89
imp 996 20428
imp 20429 89
imp 994 4434
= 1030 292
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
imp 541 20436
imp 20437 89
imp 611 20438
imp 20439 89
imp 20431 20440
imp 20441 89
= 980 490
imp 20442 20443
imp 20430 20444
all 20445
all 20446
spec 1216 17 3286
spec 20447 1066 20448
spec 20419 5 20449
spec 20392 1 20450
mp 20376 20451 3286
mp 17905 20452 3286
= 20361 20365
subst 1068 1 51 17941 3298
refl 1508
law 20456
subst 20454 51 1 20455 20457
subst 20363 20343 17 20453 20458
subst 20362 1508 17 20459 20457
mp 20359 20360 20460
intro 20461
mp 17297 3286 20462
intro 20463
gen 20464
mp 17907 17912 20465
intro 20466
dne 20467
mp 1775 3286 20468
intro 20469
gen 20470
mp 20356 20358 20471
intro 20472
dne 20473
intro 20474
mp 1527 3286 20475
subst 1047 5 1522 3286 5195
spec 1520 1 3286
subst 1498 1522 5 20477 20478
mp 17362 3286 20479
intro 20480
gen 20481
mp 1525 3286 20482
intro 20483
dne 20484
intro 20485
mp 1528 20476 20486
intro 20487
gen 20488
mp 1532 20341 20489
intro 20490
spec 1514 1 3286
imp 1519 1513
imp 1513 1519
imp 20494 89
imp 20493 20495
spec 1108 1522 3286
mp 20493 3286 3286
intro 20498
intro 20499
mp 20496 20497 20500
intro 20501
dne 20502
mp 1519 20503 3286
mp 1513 20492 20504
intro 20505
gen 20506
mp 1521 20491 20507
intro 20508
= 1078 20361
imp 20510 89
spec 1511 5 3286
spec 20511 1 20512
mp 1509 20513 3286
mp 89 3286 20514
intro 20515
gen 20516
mp 1511 3286 20517
intro 20518
dne 20519
intro 20520
gen 20521
mp 1515 20509 20522
intro 20523
imp 219 89
s 20361
+ 20526 1
= 20527 20361
imp 20528 89
all 20529
imp 20530 89
spec 196 1508 3286
+ 20361 1
= 20533 20361
imp 20534 89
all 20535
imp 20536 89
+ 20378 51
s 20538
+ 20539 1
= 20540 20538
imp 20541 89
all 20542
imp 20543 89
+ 20538 1
= 20545 5
imp 20546 89
all 20547
imp 20548 89
= 20540 5
imp 20550 89
all 20551
imp 20552 89
imp 20549 20553
imp 20544 20554
* 1066 142
+ 20556 51
s 20557
+ 20558 1
= 20559 17
imp 20560 89
all 20561
imp 20562 89
= 20559 5
imp 20564 89
all 20565
imp 20566 89
imp 123 20567
imp 20563 20568
all 20569
s 1508
spec 140 20571 3286
spec 20570 1508 20572
spec 20555 1508 20573
* 1066 183
+ 20575 1
= 20576 20361
imp 20577 89
all 20578
imp 20579 89
= 20527 20575
imp 20581 89
all 20582
imp 20583 89
* 1066 424
= 20540 20585
imp 20586 89
all 20587
imp 20588 89
+ 20585 1
= 20590 5
imp 20591 89
all 20592
imp 20593 89
imp 20594 20553
imp 20589 20595
* 1066 6
spec 20570 20597 20572
spec 20596 1508 20598
= 20571 20597
= 20526 1
imp 20601 20553
spec 125 20571 3286
spec 20602 20597 20603
+ 51 18194
+ 51 20605
= 1 20575
= 20575 1
* 3313 4759
* 3313 8258
= 20610 1
+ 4759 4759
+ 8258 8258
= 20613 1
+ 5 4759
+ 51 20615
+ 17 8258
+ 51 20617
= 20618 257
spec 10897 5 10898
refl 20616
law 20621
subst 20619 20615 20605 20620 20622
spec 10781 4759 10782
subst 20614 20616 20606 20623 20624
+ 10785 10785
+ 10788 10788
= 20627 1
+ 4759 10785
+ 8258 10788
= 20630 10779
refl 20629
law 20632
subst 20631 10785 4759 10831 20633
+ 1 10788
= 20627 20635
refl 20626
law 20637
subst 20636 10785 4759 10831 20638
subst 20628 20629 20612 20634 20639
spec 4869 4759 4875
subst 20611 20626 20612 20640 20641
subst 20611 20612 20606 20625 20642
* 3313 6
* 3313 183
= 20645 4867
refl 20644
law 20647
subst 20646 6 4759 8303 20648
= 20575 10735
refl 20597
law 20651
subst 20650 1066 3313 3334 20652
subst 20608 20644 20609 20649 20653
subst 20608 20609 20606 20643 20654
subst 20607 20597 20606 20655 20652
+ 20605 51
+ 17 17
+ 51 20658
+ 20659 51
= 20660 1
+ 18194 51
+ 51 20662
+ 20658 51
+ 51 20664
= 20665 257
= 20664 1
+ 5 4529
+ 17 8286
= 20669 25
refl 20668
law 20671
subst 20670 4529 4759 8285 20672
+ 20658 1
+ 17 25
= 20674 20675
= 174 10768
all 20677
spec 23 5 3286
spec 20678 5 20679
spec 20676 51 20680
subst 20667 20668 20615 20673 20681
subst 20667 20615 20605 20620 20682
refl 20663
law 20684
subst 20666 20662 20605 20683 20685
+ 20659 1
+ 51 20674
= 20687 20688
spec 4763 18194 4764
spec 20689 51 20690
subst 20661 20663 20606 20686 20691
s 20605
= 1 20660
+ 20605 0
s 20695
+ 20659 0
s 20697
= 20698 208
add0 20605
law 20700
refl 20696
law 20702
subst 20699 20695 20605 20701 20703
addS 20605 0
law 20705
subst 20661 20696 20693 20704 20706
refl 20657
law 20708
subst 20694 20657 20693 20707 20709
= 20526 208
= 20361 3310
subst 20712 1507 18194 18221 20457
subst 20363 20662 20605 20683 20713
refl 20571
law 20715
subst 20711 1508 20605 20714 20716
subst 20601 20693 20657 20710 20717
subst 20601 20657 20606 20692 20718
subst 20601 20606 20597 20656 20719
mp 20600 20604 20720
mp 20584 20599 20721
= 20343 20361
imp 20723 89
all 20724
imp 20725 89
= 20576 1507
imp 20727 89
all 20728
imp 20729 89
= 20590 18195
imp 20731 89
all 20732
imp 20733 89
= 20365 5
imp 20735 89
all 20736
imp 20737 89
imp 20738 20594
imp 20734 20739
* 1066 675
+ 20741 1
= 20742 17
imp 20743 89
all 20744
imp 20745 89
= 20742 5
imp 20747 89
all 20748
imp 20749 89
imp 123 20750
imp 20746 20751
all 20752
spec 140 20597 3286
spec 20753 1078 20754
spec 20740 1508 20755
= 20590 1507
imp 20757 89
all 20758
imp 20759 89
imp 5580 20760
imp 1750 20761
= 20365 1507
imp 20763 89
all 20764
imp 20765 89
imp 123 20766
imp 1750 20767
all 20768
= 20365 163
imp 20770 89
all 20771
imp 20772 89
imp 123 20773
imp 2350 20774
all 20775
all 20776
spec 172 1066 3286
spec 20777 1066 20778
spec 20769 6 20779
spec 20762 1 20780
mp 1750 20781 3967
spec 251 1 3286
spec 250 5 20783
mp 20525 20784 3286
mp 201 20782 20785
mp 20730 20756 20786
imp 18394 20738
spec 125 1078 3286
spec 20788 1508 20789
mp 1509 20790 3286
mp 20726 20787 20791
mp 20580 20722 20792
mp 20531 20574 20793
spec 107 1508 3286
mp 20537 20794 20795
mp 20531 20532 20796
mp 89 3286 20797
intro 20798
s 18195
+ 20800 1
= 20801 18195
imp 20802 89
all 20803
imp 20804 89
spec 196 1507 3286
= 20365 18195
imp 20807 89
all 20808
imp 20809 89
s 20378
+ 20811 1
= 20812 20378
imp 20813 89
all 20814
imp 20815 89
= 20379 5
imp 20817 89
all 20818
imp 20819 89
= 20812 5
imp 20821 89
all 20822
imp 20823 89
imp 20820 20824
imp 20816 20825
s 20556
+ 20827 1
= 20828 17
imp 20829 89
all 20830
imp 20831 89
= 20828 5
imp 20833 89
all 20834
imp 20835 89
imp 123 20836
imp 20832 20837
all 20838
spec 140 3242 3286
spec 20839 1507 20840
spec 20826 1507 20841
= 20343 18195
imp 20843 89
all 20844
imp 20845 89
= 20801 1507
imp 20847 89
all 20848
imp 20849 89
= 20812 18195
imp 20851 89
all 20852
imp 20853 89
imp 20738 20824
imp 20854 20855
spec 20839 1078 20840
spec 20856 1507 20857
= 3242 1078
= 20800 1
imp 20860 20824
spec 125 3242 3286
spec 20861 1078 20862
subst 18166 1078 1508 3286 18169
subst 20362 1508 20605 20714 20457
s 18194
= 1 20664
+ 18194 0
s 20868
+ 20658 0
s 20870
= 20871 208
add0 18194
law 20873
refl 20869
law 20875
subst 20872 20868 18194 20874 20876
addS 18194 0
law 20878
subst 20667 20869 20866 20877 20879
refl 20662
law 20881
subst 20867 20662 20866 20880 20882
= 20800 208
refl 3242
law 20885
subst 20884 1507 18194 18221 20886
subst 20860 20866 20662 20883 20887
subst 20860 20662 20605 20683 20888
subst 20860 20605 1508 20865 20889
subst 20860 1508 1078 20864 20890
mp 20859 20863 20891
mp 20850 20858 20892
spec 20769 1 20779
spec 20768 5 20894
mp 1750 20895 3967
mp 219 20896 3286
mp 20846 20893 20897
mp 20805 20842 20898
spec 107 1507 3286
mp 20810 20899 20900
mp 20805 20806 20901
mp 89 3286 20902
intro 20903
mp 20525 20799 20904
intro 20905
dne 20906
intro 20907
gen 20908
gen 20909
mp 1512 20524 20910
intro 20911
imp 17905 1091
spec 1093 5 3286
spec 20913 1 20914
mp 1090 20915 3286
imp 206 4082
imp 4082 206
imp 20918 89
imp 20917 20919
imp 206 4067
imp 4067 206
imp 20922 89
imp 20921 20923
imp 20924 89
imp 17905 20925
imp 206 4239
imp 4239 206
imp 20928 89
imp 20927 20929
imp 20930 89
imp 1482 20931
all 20932
spec 1460 5 3286
spec 20933 1066 20934
spec 20926 1 20935
mp 1090 20936 3286
mp 20917 3286 3286
intro 20938
intro 20939
mp 20920 20937 20940
intro 20941
dne 20942
mp 206 20943 3286
mp 4082 17845 20944
mp 1831 3286 20945
intro 20946
mp 207 20916 20947
intro 20948
gen 20949
intro 20950
mp 1501 3286 20951
= 0 51
= 257 51
imp 20954 89
all 20955
imp 20956 89
spec 5756 51 5757
spec 361 0 3286
mp 20957 20958 20959
spec 17967 1 3286
mp 1090 20961 3286
imp 17905 206
all 20963
imp 1831 20964
imp 20964 1831
imp 20966 89
imp 20965 20967
spec 1496 5 3286
mp 20965 3286 3286
intro 20970
intro 20971
mp 20968 20969 20972
intro 20973
dne 20974
mp 1831 20975 3286
spec 20963 1 20976
mp 1090 20977 3286
subst 1068 1 0 20978 3298
subst 3418 1 51 20962 20979
mp 20953 20960 20980
mp 89 3286 20981
intro 20982
gen 20983
mp 17965 17966 20984
intro 20985
dne 20986
intro 20987
intro 20988
mp 1502 20952 20989
intro 20990
gen 20991
mp 1506 20912 20992
intro 20993
imp 1060 206
all 20995
imp 370 20996
imp 15305 20997
spec 1488 1 3286
spec 1487 0 20999
spec 20998 1066 21000
mp 17795 21001 17858
= 3313 1066
spec 1071 51 3286
mp 21003 21004 4942
intro 21005
mp 1073 21002 21006
intro 21007
mp 1492 3286 21008
spec 20963 1 3286
mp 1090 21010 3286
subst 17583 1 0 21011 17999
mp 17805 3286 21012
intro 21013
gen 21014
mp 17965 17966 21015
intro 21016
dne 21017
mp 17795 17798 21018
mp 1103 4610 21019
intro 21020
mp 1493 21009 21021
intro 21022
gen 21023
mp 1497 20994 21024
intro 21025
imp 1000 119
imp 2192 21027
imp 1320 21028
all 21029
spec 1310 5 3286
spec 21030 1 21031
spec 1308 17 21032
= 15332 1218
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
+ 292 1151
= 1150 21041
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
+ 292 1149
= 21049 1152
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 1159
imp 21048 21057
+ 127 1393
= 21059 15386
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
= 15183 15386
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 21066 21073
imp 15621 21074
all 21075
all 21076
spec 1332 5 3286
spec 21077 1 21078
spec 1330 127 21079
spec 21058 17 21080
imp 994 2948
= 1030 490
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 541 21087
imp 21088 89
imp 611 21089
imp 21090 89
imp 21082 21091
imp 21092 89
= 1160 21041
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21093 21100
imp 995 4434
= 1049 292
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 249 21107
imp 21108 89
imp 366 21109
imp 21110 89
imp 21102 21111
imp 21112 89
+ 636 379
= 1133 21114
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
imp 21113 21121
all 21122
spec 1228 127 3286
spec 21123 5 21124
spec 21101 1 21125
mp 1482 21126 3286
mp 15377 21081 21127
mp 21040 21128 3286
mp 1225 21033 21129
mp 1479 3286 3286
intro 21131
intro 21132
mp 1481 3286 21133
intro 21134
dne 21135
= 257 424
imp 21137 89
all 21138
imp 21139 89
= 257 675
imp 21141 89
all 21142
imp 21143 89
imp 16674 370
imp 21144 21145
spec 4513 183 4514
spec 21146 5 21147
imp 112 361
spec 190 0 3286
spec 21149 17 21150
mp 14978 21151 14980
mp 21140 21148 21152
mp 5576 21153 3286
mp 366 21136 21154
mp 1477 21155 18545
intro 21156
dne 21157
mp 249 21130 21158
mp 5576 21159 3286
intro 21160
gen 21161
intro 21162
intro 21163
gen 21164
gen 21165
gen 21166
mp 1489 21026 21167
intro 21168
= 15323 1134
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
+ 0 1151
= 1160 21177
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21184 1122
spec 1147 5 3286
spec 21185 17 21186
+ 17 1235
= 21188 1248
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 1320 21195
all 21196
spec 1171 5 3286
spec 21197 1 21198
spec 1169 17 21199
+ 490 1151
= 1160 21201
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 1041 21208
spec 15281 5 15282
spec 21209 1 21210
mp 1060 21211 3286
mp 1225 21200 21212
subst 15363 1 0 3286 21213
mp 21176 21187 21214
intro 21215
mp 1453 3286 21216
imp 994 206
= 1030 0
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 541 21223
imp 21224 89
imp 611 21225
imp 21226 89
imp 21218 21227
imp 21228 89
imp 21229 89
all 21230
imp 1445 89
all 21232
imp 21233 89
spec 1064 0 3286
spec 21234 5 21235
imp 2186 206
+ 1151 5
= 21238 0
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 1000 21243
imp 21244 89
imp 485 21245
imp 21246 89
imp 21237 21247
imp 21248 89
imp 21249 206
spec 1447 17 3286
spec 21250 1 21251
mp 21229 21252 3286
= 15349 21177
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 119
imp 119 21260
imp 21262 89
imp 21261 21263
= 17 142
imp 2186 21265
+ 1151 127
= 21267 490
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
imp 19322 21272
imp 21273 89
imp 485 21274
imp 21275 89
imp 21266 21276
imp 21277 89
+ 292 1235
+ 0 1238
= 21279 21280
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 1193
imp 1193 21287
imp 21289 89
imp 21288 21290
imp 21291 89
imp 21249 21292
imp 21278 21293
= 5 490
imp 1361 21295
= 1368 292
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 629 21301
imp 21302 89
imp 1367 21303
imp 21304 89
imp 21296 21305
imp 21306 89
imp 1361 206
= 1381 0
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 1186 21313
imp 21314 89
imp 1367 21315
imp 21316 89
imp 21308 21317
imp 21318 89
+ 636 1393
+ 0 1395
= 21320 21321
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 21328 119
imp 119 21328
imp 21330 89
imp 21329 21331
imp 21332 89
imp 21319 21333
imp 21307 21334
all 21335
= 5 292
imp 5748 21337
= 15036 636
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
imp 797 21343
imp 21344 89
imp 5755 21345
imp 21346 89
imp 21338 21347
imp 21348 89
imp 5748 1047
+ 1395 5
= 21351 127
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
imp 11071 21356
imp 21357 89
imp 5755 21358
imp 21359 89
imp 21350 21360
imp 21361 89
+ 804 6519
= 21363 15622
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
all 21368
imp 21369 89
imp 21370 119
imp 119 21370
imp 21372 89
imp 21371 21373
imp 21374 89
imp 21362 21375
imp 21349 21376
all 21377
all 21378
imp 15068 1362
= 15074 142
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 1965 21385
imp 21386 89
imp 15073 21387
imp 21388 89
imp 21380 21389
imp 21390 89
imp 15068 1047
+ 6111 5
= 21393 127
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 11165 21398
imp 21399 89
imp 15073 21400
imp 21401 89
imp 21392 21402
imp 21403 89
+ 490 6475
+ 142 6139
= 21405 21406
imp 21407 89
all 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21413 119
imp 119 21413
imp 21415 89
imp 21414 21416
imp 21417 89
imp 21404 21418
imp 21391 21419
all 21420
all 21421
all 21422
spec 1414 17 3286
spec 21423 127 21424
spec 21379 0 21425
spec 21336 5 21426
spec 21294 1 21427
mp 1428 21428 3286
mp 21229 21429 3286
mp 21261 3286 3286
intro 21431
intro 21432
mp 21264 21430 21433
intro 21434
dne 21435
= 21188 21280
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
imp 1847 21443
spec 1267 17 3286
spec 21444 127 21445
mp 2250 21446 3286
mp 21260 21436 21447
subst 1193 1 0 21253 21448
mp 995 3286 21449
intro 21450
gen 21451
mp 21231 21236 21452
intro 21453
dne 21454
intro 21455
mp 1454 21217 21456
intro 21457
intro 21458
gen 21459
gen 21460
gen 21461
mp 1461 21169 21462
intro 21463
imp 995 18077
+ 70 0
= 21466 0
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 366 21471
imp 21472 89
imp 366 21473
imp 21474 89
imp 21465 21475
imp 21476 89
= 1417 0
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
imp 854 21482
imp 21483 89
imp 611 21484
imp 21485 89
imp 996 21486
imp 21487 89
imp 21229 119
imp 21488 21489
imp 2186 995
= 2193 0
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
imp 2192 21496
imp 21497 89
imp 485 21498
imp 21499 89
imp 21491 21500
imp 21501 89
imp 21249 119
imp 21502 21503
all 21504
all 21490
all 21506
spec 1433 0 3286
spec 21507 5 21508
spec 21505 1 21509
spec 21490 0 21510
mp 1445 21511 3286
mp 21465 3286 18090
mp 366 3286 3286
+ 10561 0
= 21515 0
spec 21468 0 3286
+ 10562 0
= 21518 1
= 21518 4532
refl 21515
law 21521
subst 21520 10561 0 10565 21522
subst 21519 4026 0 4031 21523
mp 21516 21517 21524
intro 21525
mp 21470 21514 21526
intro 21527
intro 21528
mp 21474 21513 21529
intro 21530
mp 21477 21512 21531
intro 21532
gen 21533
gen 21534
mp 1448 21464 21535
intro 21536
imp 19322 1419
imp 21538 89
= 2193 490
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
imp 2192 21544
imp 21545 89
imp 1176 21541
imp 21547 89
imp 16258 89
imp 119 21549
= 676 490
imp 21551 89
all 21552
imp 21553 89
+ 1149 127
= 21555 490
imp 21556 89
imp 21554 21557
imp 21558 89
= 4125 292
imp 21560 89
all 21561
imp 21562 89
+ 10338 142
= 21564 292
imp 21565 89
imp 21563 21566
imp 21567 89
+ 1235 1
= 21569 292
imp 21570 89
imp 11071 21571
imp 21572 89
imp 5515 89
imp 37 21574
imp 21575 89
imp 21573 21576
imp 21568 21577
= 5307 636
imp 21579 89
all 21580
imp 21581 89
* 292 127
+ 21583 490
= 21584 636
imp 21585 89
imp 21582 21586
imp 21587 89
+ 1393 1
= 21589 636
imp 21590 89
imp 11165 21591
imp 21592 89
= 490 1
imp 21594 89
imp 1192 21595
imp 21596 89
imp 21593 21597
imp 21588 21598
all 21599
* 636 142
+ 21601 17
= 21602 804
imp 21603 89
imp 16659 21604
imp 21605 89
= 7 804
imp 21607 89
all 21608
imp 21609 89
+ 6519 1
= 21611 804
imp 21612 89
imp 21610 21613
imp 21614 89
= 142 5
imp 21616 1194
imp 21617 89
imp 21615 21618
imp 21606 21619
all 21620
all 21621
= 779 837
imp 21623 89
all 21624
imp 21625 89
+ 6799 17
= 21627 837
imp 21628 89
imp 21626 21629
imp 21630 89
= 7 837
imp 21632 89
all 21633
imp 21634 89
+ 6475 1
= 21636 837
imp 21637 89
imp 21635 21638
imp 21639 89
imp 21640 1196
imp 21631 21641
all 21642
all 21643
all 21644
= 1178 2363
imp 21646 89
imp 1176 21647
imp 21648 89
= 1187 2363
imp 21650 89
imp 1186 21651
imp 21652 89
imp 21653 1196
imp 21649 21654
all 21655
all 21656
all 21657
all 21658
spec 1203 490 3286
spec 21659 142 21660
spec 21645 5 21661
spec 21622 127 21662
spec 21600 1 21663
spec 21578 17 21664
mp 21559 21665 3286
mp 21548 21666 3286
mp 16258 3286 3286
intro 21668
intro 21669
mp 21550 21667 21670
intro 21671
dne 21672
intro 21673
mp 1176 3286 3286
mp 21540 21675 3286
intro 21676
mp 21548 21674 21677
mp 16258 3286 21678
intro 21679
gen 21680
mp 21542 3286 21681
intro 21682
dne 21683
intro 21684
mp 21543 3286 3286
intro 21686
intro 21687
mp 21545 3286 21688
intro 21689
dne 21690
mp 21543 21685 21691
intro 21692
mp 2192 3286 3286
intro 21694
intro 21695
mp 21545 3286 21696
intro 21697
dne 21698
mp 2192 21693 21699
intro 21700
imp 2186 15034
imp 485 21546
imp 21703 89
imp 21702 21704
mp 21703 3286 3286
intro 21706
intro 21707
mp 21705 3286 21708
intro 21709
dne 21710
= 0 127
imp 21712 89
= 2 142
imp 21714 89
all 21715
imp 21716 89
spec 3421 127 3422
spec 112 127 3286
mp 21717 21718 21719
subst 206 0 127 3286 3464
mp 2186 3286 21721
intro 21722
mp 21713 21720 21723
mp 485 21711 21724
mp 21546 21701 21725
intro 21726
mp 19322 3286 3286
mp 1418 21728 3286
intro 21729
mp 21539 21727 21730
mp 37 3286 21731
intro 21732
gen 21733
mp 1420 3286 21734
intro 21735
dne 21736
intro 21737
mp 1421 3286 3286
intro 21739
intro 21740
mp 1423 3286 21741
intro 21742
dne 21743
mp 1421 21738 21744
intro 21745
mp 854 3286 3286
intro 21747
intro 21748
mp 1423 3286 21749
intro 21750
dne 21751
mp 854 21746 21752
intro 21753
mp 1425 3286 3286
intro 21755
intro 21756
mp 1427 3286 21757
intro 21758
dne 21759
mp 611 21760 14985
mp 1424 21754 21761
mp 119 3286 21762
intro 21763
mp 1029 3286 3286
intro 21765
intro 21766
mp 1040 3286 21767
intro 21768
dne 21769
mp 994 21770 3286
subst 1068 1 127 21771 3298
mp 1416 3286 3286
intro 21773
intro 21774
mp 1427 3286 21775
intro 21776
dne 21777
mp 994 21778 3286
subst 1193 127 1 21772 21779
mp 119 3286 21780
intro 21781
mp 2237 21764 21782
intro 21783
dne 21784
intro 21785
intro 21786
gen 21787
gen 21788
gen 21789
gen 21790
mp 1434 21537 21791
intro 21792
+ 142 6519
= 21794 15401
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
= 779 292
imp 21802 89
all 21803
imp 21804 89
imp 11071 1193
imp 21805 21806
imp 21801 21807
imp 11165 119
imp 1965 21809
imp 15551 21810
all 21811
spec 1310 142 3286
spec 21812 5 21813
spec 21808 1 21814
= 21059 15184
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
= 21794 15568
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 15566 21801
imp 21829 21830
= 21405 15215
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
= 21405 15544
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 15551 21845
imp 21838 21846
all 21847
* 837 5
+ 142 21849
+ 127 6234
= 21850 21851
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
+ 127 21849
+ 17 6234
= 21859 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
= 21850 21860
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21867 21874
imp 21858 21875
all 21876
all 21877
spec 1332 142 3286
spec 21878 5 21879
spec 21848 127 21880
spec 21831 1 21881
imp 5748 2948
= 21351 490
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 11071 21888
imp 21889 89
imp 5755 21890
imp 21891 89
imp 21883 21892
imp 21893 89
imp 21894 15575
spec 21123 142 21124
spec 21895 5 21896
mp 1379 21897 3286
mp 21822 21882 21898
+ 490 6111
= 15559 21900
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 15536 15566
imp 21907 21908
+ 636 6475
= 21910 15215
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
= 21910 15544
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 15551 21924
imp 21917 21925
all 21926
spec 21878 127 21879
spec 21927 17 21928
spec 21909 1 21929
mp 1403 21930 3286
= 15251 1396
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
= 15567 15195
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 15408 21945
spec 15586 1 15587
spec 21946 17 21947
imp 5748 1028
= 21351 142
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 11071 21954
imp 21955 89
imp 5755 21956
imp 21957 89
imp 21949 21958
imp 21959 89
= 15567 21900
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 21960 21967
spec 15281 142 15282
spec 21968 1 21969
mp 1392 21970 3286
mp 21938 21948 21971
mp 21073 21931 21972
mp 15393 21899 21973
mp 21066 21815 21974
mp 1376 3286 3286
intro 21976
intro 21977
mp 1378 3286 21978
intro 21979
dne 21980
= 0 142
imp 21982 89
= 2 490
imp 21984 89
all 21985
imp 21986 89
spec 3421 142 3422
spec 112 142 3286
mp 21987 21988 21989
subst 206 0 142 3286 3464
mp 1361 3286 21991
intro 21992
mp 21983 21990 21993
mp 1367 21981 21994
mp 629 3286 3286
intro 21996
intro 21997
mp 1374 21995 21998
intro 21999
dne 22000
mp 629 21975 22001
mp 1389 3286 3286
intro 22003
intro 22004
mp 1391 3286 22005
intro 22006
dne 22007
mp 1367 22008 21994
mp 1186 3286 3286
intro 22010
intro 22011
mp 1387 22009 22012
intro 22013
dne 22014
mp 1186 22002 22015
mp 119 3286 22016
intro 22017
mp 1380 3286 3286
intro 22019
intro 22020
mp 1391 3286 22021
intro 22022
dne 22023
mp 1361 22024 3286
subst 1068 1 17 22025 3298
+ 490 1344
+ 142 48
= 22027 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22035 16258
imp 16258 22035
imp 22037 89
imp 22036 22038
+ 292 1344
= 22040 1346
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 22047 5515
imp 5515 22047
imp 22049 89
imp 22048 22050
imp 22051 89
spec 1359 127 3286
spec 22052 17 22053
mp 22036 3286 3286
intro 22055
intro 22056
mp 22039 22054 22057
intro 22058
dne 22059
+ 292 69
= 22061 15517
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
subst 22068 142 0 3286 3286
mp 22035 22060 22069
subst 5515 17 1 22026 22070
mp 1363 3286 3286
intro 22072
intro 22073
mp 1378 3286 22074
intro 22075
dne 22076
mp 1361 22077 3286
subst 1193 127 1 22071 22078
mp 119 3286 22079
intro 22080
mp 14548 22018 22081
intro 22082
dne 22083
intro 22084
mp 1404 3286 22085
= 21059 1396
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
= 1394 15614
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
= 15559 15622
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 21801 15566
imp 22107 22108
spec 21927 5 21928
spec 22109 17 22110
= 15567 15622
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
imp 21801 22118
spec 15586 5 15587
spec 22119 127 22120
mp 21822 22121 21898
mp 22100 22111 22122
subst 1047 5 1 3286 5195
subst 21967 1 5 22124 21971
mp 22093 22123 22125
intro 22126
mp 1405 22086 22127
intro 22128
intro 22129
intro 22130
gen 22131
gen 22132
gen 22133
gen 22134
gen 22135
mp 1415 21793 22136
intro 22137
+ 142 7470
= 22139 1
= 1345 1
= 1345 128
refl 1346
law 22143
subst 22142 48 0 8925 22144
subst 22141 8289 17 9437 22145
subst 22140 1346 17 22146 3286
= 1 22139
= 22139 143
refl 1345
law 22150
subst 22149 1344 0 8920 22151
subst 22140 9434 127 19717 22152
subst 22148 1345 127 22153 22151
subst 5515 1345 17 22147 22154
mp 16258 3286 22155
intro 22156
gen 22157
mp 1349 3286 22158
intro 22159
dne 22160
mp 37 3286 22161
intro 22162
gen 22163
mp 1352 3286 22164
intro 22165
dne 22166
intro 22167
mp 1354 3286 22168
+ 142 1344
= 22170 1346
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
+ 17 1344
= 22178 1346
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
spec 1342 0 3286
spec 22185 5 22186
subst 22177 5 1 3286 22187
intro 22188
mp 1355 22169 22189
intro 22190
gen 22191
gen 22192
mp 1360 22138 22193
intro 22194
+ 5 10562
+ 5 70
= 22196 22197
imp 22198 89
all 22199
imp 22200 89
spec 1339 0 3286
+ 1 10561
= 22203 22203
spec 22199 0 3286
refl 22203
law 22206
mp 22204 22205 22207
intro 22208
mp 22201 22202 22209
intro 22210
gen 22211
gen 22212
mp 1343 22195 22213
intro 22214
= 21910 15631
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
+ 804 21849
+ 292 6234
= 22223 22224
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
* 804 148
+ 636 22232
= 22233 15631
imp 22234 89
all 22235
imp 22236 89
spec 22229 150 3286
* 636 150
+ 292 22239
* 636 25
+ 142 22241
= 22240 22242
spec 22235 25 3286
= 22233 1
+ 292 15655
+ 22246 6519
* 804 142
+ 636 22248
* 804 17
+ 22249 22250
= 22251 1
+ 490 15812
+ 22253 6519
+ 292 6799
+ 22255 22250
= 22256 1
+ 15194 15812
+ 292 22250
+ 22259 6799
= 22260 1
+ 15622 15812
+ 21405 6799
= 22263 1
+ 15791 142
+ 6443 22265
* 804 150
+ 490 22267
= 1 22268
= 22268 1
+ 6443 15791
+ 142 22271
* 5 804
* 127 804
+ 22273 22274
+ 490 22275
= 22276 1
+ 142 15791
+ 6443 22278
+ 490 22274
+ 22273 22280
+ 22273 1
= 22281 22282
spec 9779 15791 9780
refl 22279
law 22285
subst 22283 22278 22265 22284 22286
+ 490 22282
+ 22273 9777
= 22288 22289
spec 9792 6443 9793
spec 22290 15791 22291
subst 22277 22279 22266 22287 22292
= 22268 9777
= 22267 1
* 636 42
* 804 1296
= 22297 1
+ 6111 15812
+ 6475 6799
= 22300 1
+ 6443 15812
+ 22273 6799
= 22303 22282
* 1 804
= 6139 22305
spec 66 636 3286
spec 22306 17 22307
refl 22302
law 22309
subst 22304 15812 15791 22308 22310
+ 1 6799
= 22300 22312
spec 22306 1 22307
refl 22299
law 22315
subst 22313 6111 6443 22314 22316
subst 22301 22302 22271 22311 22317
* 804 8
+ 6475 6139
= 22319 22320
* 837 8
+ 21849 6234
= 22322 22323
all 22324
spec 74 636 3286
spec 22325 1 22326
spec 22321 17 22327
subst 22298 22299 22271 22318 22328
= 22267 6139
spec 8263 1 8264
refl 22241
law 22332
subst 22330 25 42 22331 22333
subst 22295 22296 22271 22329 22334
refl 22242
law 22336
subst 22294 22241 22271 22335 22337
subst 22270 22272 22266 22293 22338
subst 22269 22242 22266 22339 22337
+ 6443 142
+ 22341 15791
+ 22273 490
+ 22343 22274
= 22344 1
+ 22343 1
= 22346 22289
* 17 837
+ 22348 5
+ 22349 1
+ 22348 8
= 22350 22351
all 22352
spec 23 6443 3286
spec 22353 142 22354
spec 22347 15791 22355
subst 22345 22279 22266 22287 22356
+ 22341 15812
+ 22343 6799
= 22359 22346
refl 22358
law 22361
subst 22360 15812 15791 22308 22362
= 22263 22312
= 21405 1
+ 142 6443
spec 9779 6443 9780
= 21405 9777
refl 15622
law 22369
subst 22368 6111 6443 22314 22370
subst 22365 22366 22341 22367 22371
refl 22262
law 22373
subst 22364 15622 22341 22372 22374
subst 22264 22358 22342 22363 22375
subst 22264 22342 22266 22357 22376
subst 22264 22266 22242 22340 22377
= 22260 22312
refl 22258
law 22380
subst 22379 15194 15622 3286 22381
subst 22261 22262 22242 22378 22382
+ 15791 490
+ 15688 22384
= 1 22260
+ 15688 490
+ 22387 15791
* 17 804
+ 22389 292
+ 22390 22274
= 22391 1
+ 490 15791
+ 15688 22393
+ 292 22274
+ 22389 22395
+ 22389 1
= 22396 22397
+ 1 292
= 9789 22399
spec 15 490 3286
spec 22400 15791 22401
refl 22394
law 22403
subst 22398 22393 22384 22402 22404
+ 22390 1
+ 22389 9789
= 22406 22407
* 127 837
+ 22409 5
+ 22410 1
+ 22409 8
= 22411 22412
all 22413
spec 23 15688 3286
spec 22414 490 22415
spec 22408 15791 22416
subst 22392 22394 22385 22405 22417
+ 22387 15812
+ 22390 6799
= 22420 22406
refl 22419
law 22422
subst 22421 15812 15791 22308 22423
= 22259 1
+ 490 15688
spec 22400 15688 22401
= 22259 9789
spec 22306 5 22307
refl 15194
law 22430
subst 22428 6519 15688 22429 22431
subst 22425 22426 22387 22427 22432
subst 22379 15194 22387 22433 22381
subst 22261 22419 22388 22424 22434
subst 22261 22388 22385 22418 22435
subst 22386 22258 22385 22436 22381
+ 22384 15688
+ 22274 292
+ 22439 22389
= 22440 1
+ 15791 22387
+ 22274 22397
+ 22274 1
+ 22389 22444
= 22443 22445
* 142 837
+ 22447 8
+ 22447 1
+ 5 22449
= 22448 22450
all 22451
spec 34 15791 3286
spec 22452 15688 22453
spec 22446 490 22454
+ 15791 22426
+ 292 22389
+ 22274 22457
= 22458 22444
refl 22456
law 22460
subst 22459 22426 22387 22427 22461
+ 22439 1
+ 22274 9789
= 22463 22464
+ 22447 5
+ 22466 1
= 22467 22448
all 22468
spec 23 15791 3286
spec 22469 490 22470
spec 22465 15688 22471
subst 22441 22456 22442 22462 22472
subst 22441 22442 22385 22455 22473
+ 22384 6519
+ 22439 22250
= 22476 22463
refl 22475
law 22478
subst 22477 6519 15688 22429 22479
+ 1 22250
= 22256 22481
= 22255 1
= 22255 9789
refl 22253
law 22485
subst 22484 15812 15791 22308 22486
subst 22483 22393 22384 22402 22487
refl 22254
law 22489
subst 22482 22253 22384 22488 22490
subst 22257 22475 22438 22480 22491
subst 22257 22438 22385 22474 22492
subst 22257 22385 22258 22437 22493
subst 22257 22258 22242 22383 22494
= 22251 22481
refl 22247
law 22497
subst 22496 22246 22253 3286 22498
subst 22252 22254 22242 22495 22499
+ 5254 292
+ 15688 22501
= 1 22251
+ 22501 15688
+ 5353 636
+ 22505 22389
= 22506 1
+ 15688 292
+ 5254 22508
+ 5353 22397
+ 5353 1
+ 22389 22511
= 22510 22512
+ 5232 8
+ 5232 1
+ 5 22515
= 22514 22516
all 22517
spec 34 5254 3286
spec 22518 15688 22519
spec 22513 292 22520
+ 292 15688
+ 5254 22522
+ 636 22389
+ 5353 22524
= 22525 22511
+ 1 636
= 16651 22527
spec 15 292 3286
spec 22528 15688 22529
refl 22523
law 22531
subst 22526 22522 22508 22530 22532
+ 22505 1
+ 5353 16651
= 22534 22535
+ 5232 5
+ 22537 1
= 22538 22514
all 22539
spec 23 5254 3286
spec 22540 292 22541
spec 22536 15688 22542
subst 22507 22523 22509 22533 22543
subst 22507 22509 22502 22521 22544
+ 22501 6519
+ 22505 22250
= 22547 22534
refl 22546
law 22549
subst 22548 6519 15688 22429 22550
= 22249 1
+ 292 5254
spec 22528 5254 22529
= 22249 16651
spec 22306 127 22307
refl 22246
law 22557
subst 22555 15655 5254 22556 22558
subst 22552 22553 22501 22554 22559
subst 22496 22246 22501 22560 22498
subst 22252 22546 22504 22551 22561
subst 22252 22504 22502 22545 22562
subst 22503 22247 22502 22563 22498
+ 15688 5254
+ 292 22565
+ 22389 5353
+ 636 22567
= 22568 1
+ 15688 22553
+ 636 5353
+ 22389 22571
= 22572 22397
refl 22570
law 22574
subst 22573 22553 22501 22554 22575
+ 636 22397
+ 22389 16651
= 22577 22578
+ 804 8
+ 5 16660
= 22580 22581
all 22582
spec 34 292 3286
spec 22583 15688 22584
spec 22579 5254 22585
subst 22569 22570 22502 22576 22586
= 22233 16651
= 22232 1
* 636 1296
* 804 1234
= 22591 1
+ 6519 15655
+ 22250 22248
= 22594 1
+ 15688 15655
+ 22389 22248
= 22597 22397
refl 22596
law 22599
subst 22598 15655 5254 22556 22600
+ 1 22248
= 22594 22602
refl 22593
law 22604
subst 22603 6519 15688 22429 22605
subst 22595 22596 22565 22601 22606
* 804 25
+ 22250 6139
= 22608 22609
spec 22325 5 22326
spec 22610 127 22611
subst 22592 22593 22565 22607 22612
= 22232 6139
spec 10091 5 10092
refl 22239
law 22616
subst 22614 150 1296 22615 22617
subst 22589 22590 22565 22613 22618
refl 22240
law 22620
subst 22588 22239 22565 22619 22621
subst 22245 22566 22502 22587 22622
subst 22245 22502 22247 22564 22623
subst 22245 22247 22242 22500 22624
mp 22243 22244 22625
intro 22626
mp 22237 22238 22627
intro 22628
mp 22231 3286 22629
intro 22630
gen 22631
mp 15625 3286 22632
intro 22633
dne 22634
mp 22222 3286 22635
intro 22636
gen 22637
mp 15628 3286 22638
intro 22639
dne 22640
mp 22107 3286 22641
intro 22642
gen 22643
mp 1251 3286 22644
intro 22645
dne 22646
mp 22100 3286 22647
intro 22648
gen 22649
mp 1254 3286 22650
intro 22651
dne 22652
intro 22653
intro 22654
gen 22655
gen 22656
gen 22657
gen 22658
mp 1333 22215 22659
intro 22660
= 779 10115
imp 22662 89
all 22663
imp 22664 89
imp 22665 136
imp 1327 22666
+ 5 490
= 184 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 123
imp 21066 22673
all 22674
spec 1304 17 3286
spec 22675 5 22676
spec 22667 1 22677
mp 1159 22678 3286
= 128 1296
imp 22680 89
all 22681
imp 22682 89
imp 749 5580
imp 19322 22684
spec 16677 17 16678
spec 22685 42 22686
mp 854 22687 3286
spec 22681 1 3286
mp 8283 22689 22331
intro 22690
mp 22683 22688 22691
mp 1300 22679 22692
mp 123 5179 22693
= 7 1237
imp 22695 89
all 22696
imp 22697 89
= 184 10115
imp 22699 89
all 22700
imp 22701 89
imp 22702 123
imp 1320 22703
spec 22675 1 22676
spec 22704 5 22705
= 21188 15175
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 1327 22713
= 15251 15614
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 21066 22721
all 22722
spec 1171 17 3286
spec 22723 5 22724
spec 22714 1 22725
mp 1159 22726 3286
mp 1168 22706 22727
= 128 1237
imp 22729 89
all 22730
imp 22731 89
spec 14965 8465 14966
mp 541 22733 3286
= 18 8465
spec 22730 5 3286
spec 8263 5 8264
mp 22735 22736 22737
intro 22738
mp 22732 22734 22739
mp 22698 22728 22740
mp 219 22694 22741
intro 22742
intro 22743
intro 22744
gen 22745
gen 22746
gen 22747
mp 1311 22661 22748
intro 22749
+ 1296 1
= 22751 17
imp 22752 89
all 22753
imp 22754 89
= 779 1234
imp 22756 89
all 22757
imp 22758 89
+ 1234 1
= 22760 5
imp 22761 89
all 22762
imp 22763 89
imp 22764 5580
imp 22759 22765
spec 16677 42 16678
spec 22766 5 22767
mp 1300 22768 3286
imp 201 22764
imp 1320 22770
+ 17 490
+ 22772 1
= 22773 5
imp 22774 89
all 22775
imp 22776 89
imp 201 22777
imp 21066 22778
all 22779
spec 1294 17 3286
spec 22780 1 22781
spec 22771 5 22782
mp 1168 22783 22727
mp 215 19375 3286
mp 249 22784 22785
mp 22755 22769 22786
mp 19379 19380 22787
intro 22788
dne 22789
intro 22790
intro 22791
gen 22792
gen 22793
gen 22794
mp 1305 22750 22795
intro 22796
= 128 424
imp 22798 89
all 22799
imp 22800 89
imp 5580 136
imp 22801 22802
imp 123 749
imp 17379 22804
all 22805
spec 140 5 3286
spec 22806 6 22807
spec 22803 1 22808
mp 19952 22809 19966
mp 201 22810 3286
+ 8397 1
= 22812 17
imp 22813 89
all 22814
imp 22815 89
= 174 17
imp 22817 89
all 22818
imp 22819 89
= 22812 150
imp 22821 89
all 22822
imp 22823 89
+ 8427 1
= 22825 148
imp 22826 89
all 22827
imp 22828 89
= 149 5
imp 22830 89
all 22831
imp 22832 89
= 22825 5
imp 22834 89
all 22835
imp 22836 89
imp 22833 22837
imp 22829 22838
+ 490 292
+ 22840 1
= 22841 17
imp 22842 89
all 22843
imp 22844 89
= 22841 5
imp 22846 89
all 22847
imp 22848 89
imp 123 22849
imp 22845 22850
all 22851
spec 140 1237 3286
spec 22852 25 22853
spec 22839 5 22854
= 9777 5
imp 22856 89
all 22857
imp 22858 89
= 22825 9848
imp 22860 89
all 22861
imp 22862 89
imp 22859 22863
imp 19160 22864
+ 17725 1
= 22866 593
imp 22867 89
all 22868
imp 22869 89
imp 123 22870
imp 19170 22871
all 22872
+ 292 17
+ 22874 1
= 22875 150
imp 22876 89
all 22877
imp 22878 89
imp 123 22879
imp 19181 22880
all 22881
all 22882
spec 159 17 3286
spec 22883 17 22884
spec 22873 127 22885
spec 22865 1 22886
mp 14846 22887 19195
imp 207 22859
imp 5788 22889
spec 1232 127 3286
spec 22890 1 22891
mp 1847 22892 17767
mp 207 22893 3286
mp 749 22888 22894
mp 22824 22855 22895
= 150 1
imp 22897 22833
spec 125 25 3286
spec 22898 5 22899
mp 120 22900 3286
mp 22820 22896 22901
intro 22902
imp 16393 89
imp 16674 22904
spec 204 17 3286
spec 22905 5 22906
mp 5576 22907 3286
= 9434 1
= 9434 128
subst 22910 0 1 3457 9439
subst 22909 25 5 3286 22911
subst 16393 8289 5 22912 9440
mp 37 22908 22913
intro 22914
mp 207 22903 22915
mp 22816 3286 22916
intro 22917
gen 22918
mp 122 22811 22919
intro 22920
dne 22921
intro 22922
intro 22923
gen 22924
gen 22925
gen 22926
mp 1295 22797 22927
intro 22928
imp 21443 1847
spec 1147 17 3286
spec 22930 1 22931
+ 1269 1149
+ 9434 1151
= 22933 22934
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
+ 1237 1235
+ 8289 1238
= 22942 22943
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
= 1312 21280
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
all 22955
imp 22956 89
imp 22950 22957
+ 1234 1393
+ 1237 1395
= 22959 22960
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22967 15621
all 22968
+ 1234 6519
+ 1237 6111
= 22970 22971
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
= 21794 15195
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 22978 22985
all 22986
all 22987
spec 1259 17 3286
spec 22988 1 22989
spec 22969 0 22990
spec 22958 5 22991
+ 2413 1235
= 22993 1313
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
spec 22714 8 22725
mp 1277 23001 3286
subst 22713 8 8 10604 23002
subst 23000 5 4534 9444 23003
mp 22941 22992 23004
mp 21184 22932 23005
intro 23006
mp 1278 3286 23007
= 22933 1161
imp 23009 89
all 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
+ 2413 1238
= 21188 23016
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23000 23023
spec 22723 8 22724
spec 23024 5 23025
+ 19713 1238
= 21188 23027
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 22957 22950
imp 15621 22967
all 23036
imp 22985 22978
all 23038
all 23039
spec 1264 17 3286
spec 23040 1 23041
spec 23037 0 23042
spec 23035 5 23043
spec 21444 1 21445
mp 1122 23045 3286
mp 21184 23044 23046
subst 23034 8 8 10604 23047
subst 23000 4534 5 8293 23048
mp 23015 23026 23049
intro 23050
mp 1279 23008 23051
intro 23052
gen 23053
gen 23054
gen 23055
mp 1285 22929 23056
intro 23057
= 1150 21177
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
* 127 0
+ 17 23066
= 23067 1134
imp 23068 89
all 23069
imp 23070 89
spec 23063 0 3286
= 22196 15298
spec 23069 1 3286
= 23067 1
= 163 1
+ 0 163
= 1 23077
= 23077 1
+ 0 6551
spec 3 6551 3286
= 23077 2
refl 15298
law 23083
subst 23082 70 6551 11472 23084
subst 23079 23080 6551 23081 23085
subst 23078 15298 6551 23086 23084
subst 23076 6551 15298 23087 11472
subst 14295 70 5 3286 14297
subst 1193 70 15298 23088 23089
= 23067 25
mul0 17
law 23092
refl 22196
law 23094
subst 23091 10562 0 23093 23095
subst 23075 4534 5 8293 23096
subst 23075 5 15298 23090 23097
mp 23073 23074 23098
intro 23099
mp 23071 23072 23100
intro 23101
mp 23065 3286 23102
intro 23103
gen 23104
mp 1144 3286 23105
intro 23106
dne 23107
intro 23108
gen 23109
gen 23110
mp 1268 23058 23111
intro 23112
+ 9821 1393
+ 8397 1395
= 23114 23115
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
+ 142 292
+ 23123 6519
+ 8427 6111
= 23124 23125
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
+ 9821 14088
= 23133 23115
imp 23134 89
all 23135
imp 23136 89
spec 23130 5 3286
spec 23135 1 3286
= 23133 1
+ 17 1247
+ 127 15659
= 23142 1
+ 17 1248
+ 127 15183
= 23145 1
+ 5516 1237
+ 8397 1393
= 1 23148
= 23148 1
+ 1237 5516
+ 8397 15789
= 23152 1
+ 5516 127
+ 17 23154
+ 15789 1
+ 127 23156
+ 15789 128
= 23157 23158
spec 9832 5516 9833
spec 23159 127 23160
+ 127 5516
+ 17 23162
+ 142 15789
+ 127 23164
= 23165 128
spec 10091 5516 10092
refl 23163
law 23168
subst 23166 23162 23154 23167 23169
+ 127 143
= 22812 23171
spec 9851 127 9852
spec 23172 5516 23173
subst 23153 23163 23155 23170 23174
subst 23153 23155 23147 23161 23175
= 23148 22812
refl 1239
law 23178
subst 23177 1238 5516 7221 23179
subst 23150 23151 23147 23176 23180
subst 23149 1239 23147 23181 23179
= 23145 128
= 15183 143
subst 23184 1238 5516 7221 15769
subst 15661 23162 23154 23167 23185
refl 23144
law 23187
subst 23183 1248 23154 23186 23188
subst 23146 23155 23147 23161 23189
subst 23146 23147 1239 23182 23190
= 23142 128
refl 23141
law 23193
subst 23192 1247 1248 3286 23194
subst 23143 23144 1239 23191 23195
* 5 490
+ 23197 1234
= 1 23142
+ 23197 142
+ 17 23200
+ 15666 1
+ 127 23202
+ 15666 128
= 23203 23204
spec 9832 23197 9833
spec 23205 142 23206
+ 142 23197
spec 9779 23197 9780
= 15659 9777
spec 6488 5 6489
refl 1247
law 23212
subst 23210 1235 23197 23211 23213
subst 15660 23208 23200 23209 23214
subst 23192 1247 23200 23215 23194
subst 23143 23201 23198 23207 23216
subst 23199 23141 23198 23217 23194
+ 1234 23197
+ 9821 15666
= 23220 1
+ 17 23208
+ 490 15666
+ 127 23223
= 23224 128
refl 23222
law 23226
subst 23225 23208 23200 23209 23227
spec 9847 23197 9853
subst 23221 23222 23201 23228 23229
subst 23221 23201 23198 23207 23230
= 23133 9845
refl 1236
law 23233
subst 23232 1235 23197 23211 23234
subst 23140 23219 23198 23231 23235
subst 23140 23198 23141 23218 23236
subst 23140 23141 1239 23196 23237
mp 1240 23139 23238
intro 23239
mp 23137 23138 23240
intro 23241
mp 23132 3286 23242
intro 23243
gen 23244
mp 1251 3286 23245
intro 23246
dne 23247
mp 23122 3286 23248
intro 23249
gen 23250
mp 1254 3286 23251
intro 23252
dne 23253
intro 23254
gen 23255
gen 23256
gen 23257
gen 23258
mp 1265 23113 23259
intro 23260
= 15659 1396
imp 23262 89
all 23263
imp 23264 89
spec 21905 5 3286
spec 23263 1 3286
= 23141 23144
+ 1 15659
+ 1 15183
= 23269 23270
= 15659 15183
imp 23271 23272
+ 1 22246
= 23274 13
= 22246 5
imp 23275 23276
all 23277
spec 46 1247 3286
spec 23278 1248 23279
spec 23273 17 23280
= 1 23145
subst 23282 23144 23147 23190 23188
subst 23150 23147 23144 23283 23181
subst 23140 1239 23144 23284 3286
= 1 23133
subst 23286 1236 23198 23236 23234
subst 23143 23198 1236 23287 23217
subst 23143 1236 23144 23285 23288
mp 23268 23281 23289
mp 1249 23267 23290
intro 23291
mp 23265 23266 23292
intro 23293
mp 21907 3286 23294
intro 23295
gen 23296
mp 1242 3286 23297
intro 23298
dne 23299
mp 1403 3286 23300
intro 23301
gen 23302
mp 1245 3286 23303
intro 23304
dne 23305
intro 23306
gen 23307
gen 23308
gen 23309
gen 23310
mp 1260 23261 23311
intro 23312
+ 163 1
= 23314 17
imp 23315 89
all 23316
imp 23317 89
= 128 163
imp 23319 89
all 23320
imp 23321 89
= 143 161
imp 23323 89
all 23324
imp 23325 89
= 162 5
imp 23327 89
all 23328
imp 23329 89
imp 23330 749
imp 23326 23331
imp 123 22859
imp 17312 23333
all 23334
spec 140 17 3286
spec 23335 70 23336
spec 23332 5 23337
= 143 1149
imp 23339 89
all 23340
imp 23341 89
imp 370 23342
spec 400 17 3286
spec 23343 1 23344
mp 370 23345 17197
mp 23322 23338 23346
imp 23076 23330
spec 125 70 3286
spec 23348 5 23349
mp 1142 23350 3286
mp 23318 23347 23351
intro 23352
= 163 379
subst 23354 1 0 3286 14297
subst 23076 10562 0 23093 23355
subst 1193 70 0 23356 23089
mp 995 3286 23357
intro 23358
mp 207 23353 23359
mp 132 3286 23360
intro 23361
gen 23362
mp 1144 3286 23363
intro 23364
dne 23365
intro 23366
intro 23367
gen 23368
gen 23369
mp 1233 23313 23370
intro 23371
= 23314 142
imp 23373 89
imp 1000 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 611 23379
imp 23380 89
imp 21218 23381
imp 23382 89
imp 23383 89
all 23384
imp 20443 89
imp 541 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 366 23391
imp 23392 89
imp 1018 23393
imp 23394 89
imp 23395 89
all 23396
imp 23397 89
spec 1026 17 3286
spec 23398 5 23399
= 1150 21201
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
spec 23405 1 3286
+ 127 10562
= 22197 23409
spec 1220 0 3286
= 1133 1
+ 163 17
= 23413 1
+ 142 23066
= 1 23415
= 23415 1
= 23415 143
refl 23409
law 23419
subst 23418 10562 0 23093 23420
subst 23417 9434 127 19717 23421
subst 23416 23409 127 23422 23420
= 162 490
imp 23424 89
imp 1186 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 485 23430
imp 23431 89
imp 21491 23432
imp 23433 89
imp 2186 2948
= 21238 490
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 1000 23440
imp 23441 89
imp 485 23442
imp 23443 89
imp 23435 23444
imp 23445 89
imp 23446 23373
imp 23434 23447
imp 1361 995
= 19079 292
imp 23450 89
imp 11071 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 1367 23456
imp 23457 89
imp 23449 23458
imp 23459 89
imp 1361 4434
= 1381 292
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 1186 23466
imp 23467 89
imp 1367 23468
imp 23469 89
imp 23461 23470
imp 23471 89
imp 23472 1188
imp 23460 23473
all 23474
= 1001 636
imp 23476 89
imp 1000 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 611 23482
imp 23483 89
imp 996 23484
imp 23485 89
imp 994 5765
= 1030 636
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
imp 541 23492
imp 23493 89
imp 611 23494
imp 23495 89
imp 23487 23496
imp 23497 89
= 980 292
imp 23498 23499
imp 23486 23500
all 23501
all 23502
spec 1216 127 3286
spec 23503 17 23504
spec 23475 1 23505
spec 23448 5 23506
mp 23383 23507 3286
mp 1428 23508 3286
subst 23414 127 23409 23423 23509
+ 6551 5
= 1 23413
= 23413 42
refl 1049
law 23514
subst 23513 70 6551 11472 23515
subst 23512 1049 23511 23516 23515
+ 5 6551
spec 8283 6551 8284
= 1133 25
refl 22197
law 23521
subst 23520 70 6551 11472 23522
subst 23412 23518 23511 23519 23523
subst 23412 23511 1049 23517 23524
subst 23412 1049 23409 23510 23525
mp 23410 23411 23526
intro 23527
mp 1222 23408 23528
intro 23529
mp 23407 3286 23530
intro 23531
gen 23532
mp 23385 23400 23533
intro 23534
dne 23535
intro 23536
gen 23537
gen 23538
gen 23539
mp 1229 23372 23540
intro 23541
imp 2186 994
= 19031 490
imp 23544 89
imp 1186 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 485 23550
imp 23551 89
imp 23543 23552
imp 23553 89
imp 23446 1005
imp 23554 23555
imp 485 23556
imp 23472 1191
imp 23460 23558
imp 1367 23559
all 23560
imp 23499 89
imp 541 23562
imp 23563 89
imp 23498 23564
imp 23486 23565
imp 611 23566
all 23567
all 23568
spec 1210 127 3286
spec 23569 17 23570
spec 23561 5 23571
spec 23557 1 23572
mp 611 23573 14985
mp 1012 23574 3286
mp 1041 23575 3286
mp 981 3286 3286
intro 23577
intro 23578
mp 983 23576 23579
intro 23580
dne 23581
mp 981 3286 23582
intro 23583
= 563 1
= 563 13
= 474 6551
subst 23587 17 0 3286 14039
subst 19102 1344 0 8920 23588
refl 980
law 23590
subst 23586 69 0 23589 23591
subst 23585 2 1 10601 23592
subst 23585 1 127 21771 23593
mp 981 3286 23594
intro 23595
mp 2237 23584 23596
intro 23597
dne 23598
intro 23599
intro 23600
gen 23601
gen 23602
gen 23603
gen 23604
mp 1217 23542 23605
intro 23606
mp 1009 3286 3286
intro 23608
intro 23609
mp 1011 3286 23610
intro 23611
dne 23612
mp 611 23613 3286
= 563 142
imp 23615 89
imp 2192 23616
imp 23617 89
+ 5739 1
= 23619 292
imp 23620 89
imp 11071 23621
imp 23622 89
imp 2187 89
imp 16393 23624
+ 1177 5
= 23626 490
imp 23627 89
imp 629 23628
imp 23629 89
+ 5739 17
= 23631 292
imp 23632 89
imp 21805 23633
imp 23634 89
imp 21573 21618
imp 23635 23636
= 676 636
imp 23638 89
all 23639
imp 23640 89
+ 2992 127
= 23642 636
imp 23643 89
imp 23641 23644
imp 23645 89
= 490 5
imp 23647 22904
imp 23648 89
imp 21593 23649
imp 23646 23650
all 23651
+ 5689 17
= 23653 804
imp 23654 89
imp 16659 23655
imp 23656 89
= 292 5
imp 23658 1194
imp 23659 89
imp 21615 23660
imp 23657 23661
all 23662
all 23663
spec 21645 127 21661
spec 23664 5 23665
spec 23652 1 23666
spec 23637 17 23667
mp 23630 23668 3286
mp 21548 23669 3286
mp 2187 3286 3286
intro 23671
intro 23672
mp 23625 23670 23673
intro 23674
dne 23675
subst 23623 5 17 23676 3286
intro 23677
mp 21548 23678 21677
mp 1182 3286 23679
intro 23680
gen 23681
mp 21542 3286 23682
intro 23683
dne 23684
intro 23685
mp 21543 23686 21691
intro 23687
mp 2192 23688 21699
intro 23689
mp 485 21711 3286
mp 21546 23690 23691
intro 23692
mp 1002 3286 3286
intro 23694
intro 23695
mp 1004 3286 23696
intro 23697
dne 23698
mp 1002 23693 23699
intro 23700
mp 1000 3286 3286
intro 23702
intro 23703
mp 1004 3286 23704
intro 23705
dne 23706
mp 1000 23701 23707
intro 23708
mp 1005 23709 3286
mp 23618 3286 23710
intro 23711
gen 23712
mp 1007 23614 23713
intro 23714
dne 23715
intro 23716
intro 23717
intro 23718
gen 23719
gen 23720
gen 23721
gen 23722
mp 1211 23607 23723
intro 23724
= 490 208
imp 23726 89
all 23727
spec 463 142 3286
spec 21146 142 21147
mp 21140 23730 21152
intro 21675
intro 23732
mp 1181 3286 23733
intro 23734
dne 23735
mp 1176 23731 23736
mp 1367 23729 23737
= 142 17
imp 1192 89
imp 23739 23740
imp 23741 89
= 676 6
imp 23743 89
all 23744
imp 23745 89
* 208 142
+ 23747 127
= 23748 292
imp 23749 89
imp 23746 23750
imp 23751 89
+ 8963 5
= 23753 292
imp 23754 89
imp 188 23755
imp 23756 89
= 128 490
imp 23758 89
all 23759
imp 23760 89
= 8 292
imp 23762 89
all 23763
imp 23764 89
imp 23765 21594
imp 12246 23766
spec 229 142 3286
spec 23767 17 23768
+ 8968 17
= 23770 636
+ 58 142
= 23772 636
imp 23773 489
imp 23771 23774
imp 18925 23775
= 676 424
imp 23777 89
all 23778
imp 23779 89
* 183 5
+ 23781 127
= 23782 804
* 183 1
+ 23784 490
= 23785 804
imp 23786 219
imp 23783 23787
imp 23780 23788
all 23789
= 4125 675
imp 23791 89
all 23792
imp 23793 89
+ 3429 142
= 23795 837
= 701 837
imp 23797 219
imp 23796 23798
imp 23794 23799
all 23800
all 23801
= 683 2363
= 686 2363
imp 23804 219
imp 23803 23805
imp 681 23806
all 23807
all 23808
all 23809
= 683 2523
= 686 2523
imp 23812 219
imp 23811 23813
imp 681 23814
all 23815
all 23816
all 23817
all 23818
spec 695 292 3286
spec 23819 1 23820
spec 23810 5 23821
spec 23802 127 23822
spec 23790 17 23823
spec 23776 142 23824
mp 188 23825 3286
mp 23754 23826 3286
mp 23749 23827 3286
mp 19078 23769 23828
= 4125 183
imp 23830 89
all 23831
imp 23832 89
* 6 490
+ 23834 142
= 23835 636
+ 58 17
= 23837 636
imp 23838 23765
imp 23836 23839
imp 23833 23840
= 5307 424
imp 23842 89
all 23843
imp 23844 89
+ 23781 490
= 23846 804
+ 23784 127
= 23848 804
imp 23849 219
imp 23847 23850
imp 23845 23851
all 23852
= 6601 675
imp 23854 89
all 23855
imp 23856 89
+ 3429 292
= 23858 837
imp 23859 23798
imp 23857 23860
all 23861
all 23862
spec 23810 127 23821
spec 23863 5 23864
spec 23853 142 23865
spec 23841 17 23866
mp 23746 23867 3286
mp 23749 23868 3286
mp 23754 23869 3286
mp 23761 23829 23870
mp 23739 3286 23871
+ 23747 5
= 23748 23873
= 10090 42
imp 23875 23739
= 9778 13
imp 23877 23647
all 23878
spec 46 127 3286
spec 23879 5 23880
spec 23876 23747 23881
= 23835 1
= 636 1
= 23770 23837
subst 4434 142 17 23871 8254
refl 23753
law 23887
subst 23885 17 142 23886 23888
= 1 23770
subst 23890 23753 292 3286 23888
subst 23884 23753 23873 23889 23891
subst 23883 292 23873 23892 3286
mp 23874 23882 23893
mp 1192 23872 23894
intro 23895
intro 23896
mp 23754 3286 3286
intro 23898
intro 23899
mp 23756 3286 23900
intro 23901
dne 23902
mp 23754 23897 23903
intro 23904
mp 188 3286 3286
intro 23906
intro 23907
mp 23756 3286 23908
intro 23909
dne 23910
mp 188 23905 23911
intro 23912
+ 8246 17
= 23914 636
imp 23915 89
imp 5580 23916
imp 23917 89
subst 23918 490 208 3286 3286
mp 23757 23913 23919
intro 23920
mp 23749 3286 3286
intro 23922
intro 23923
mp 23751 3286 23924
intro 23925
dne 23926
mp 23749 23921 23927
intro 23928
mp 23746 3286 3286
intro 23930
intro 23931
mp 23751 3286 23932
intro 23933
dne 23934
mp 23746 23929 23935
intro 23936
+ 5516 142
= 23938 636
imp 23939 89
imp 18761 23940
imp 23941 89
subst 23942 490 208 3286 3286
mp 23752 23937 23943
mp 23742 3286 23944
intro 23945
gen 23946
mp 23728 23738 23947
intro 23948
dne 23949
intro 23950
intro 23951
gen 23952
gen 23953
gen 23954
gen 23955
gen 23956
gen 23957
mp 1204 23725 23958
intro 23959
spec 15189 1 3286
= 1152 1150
spec 15177 5 3286
+ 142 10338
= 1 23964
refl 1150
law 23966
subst 23965 1150 1152 3286 23967
mp 23962 23963 23968
intro 23969
mp 15179 23961 23970
intro 23971
mp 15191 3286 23972
intro 23973
gen 23974
mp 1155 3286 23975
intro 23976
dne 23977
mp 15182 3286 23978
intro 23979
gen 23980
mp 1158 3286 23981
intro 23982
dne 23983
intro 23984
gen 23985
gen 23986
gen 23987
mp 1172 23960 23988
intro 23989
+ 127 161
= 1151 23991
imp 23992 89
all 23993
imp 23994 89
= 1151 161
imp 23996 89
all 23997
imp 23998 89
= 1238 9848
imp 24000 89
all 24001
imp 24002 89
imp 24003 8150
imp 5788 24004
= 1395 18
imp 24006 89
all 24007
imp 24008 89
imp 24009 6567
imp 12278 24010
all 24011
spec 1131 127 3286
spec 24012 17 24013
spec 24005 163 24014
= 163 163
spec 23997 5 3286
refl 163
law 24018
mp 24016 24017 24019
intro 24020
mp 23999 24015 24021
= 379 1133
spec 23993 1 3286
= 1149 1
= 1 23991
refl 1133
law 24027
subst 24026 1133 1134 3286 24028
+ 0 1149
= 1 24030
= 24030 1
+ 0 8246
spec 3 8246 3286
= 24030 2
refl 1134
law 24036
subst 24035 379 8246 14767 24037
subst 24032 24033 8246 24034 24038
subst 24031 1134 8246 24039 24037
subst 24025 8246 1134 24040 14767
subst 24025 1134 1133 24029 24041
mp 24023 24024 24042
intro 24043
mp 23995 24022 24044
mp 2156 3286 24045
intro 24046
gen 24047
mp 1137 3286 24048
intro 24049
dne 24050
mp 383 3286 24051
intro 24052
gen 24053
mp 1140 3286 24054
intro 24055
dne 24056
intro 24057
gen 24058
gen 24059
mp 1148 23990 24060
intro 24061
= 379 8465
imp 24063 89
all 24064
imp 24065 89
= 1151 18
imp 24067 89
all 24068
imp 24069 89
imp 24070 1847
imp 6558 24071
= 1238 18
imp 24073 89
all 24074
imp 24075 89
imp 24076 5788
imp 7233 24077
all 24078
spec 1126 17 3286
spec 24079 1 24080
spec 24072 5 24081
mp 1122 24082 3286
subst 1847 8 13 10892 3286
mp 24066 24083 24084
intro 24085
intro 24086
gen 24087
gen 24088
gen 24089
mp 1132 24062 24090
intro 24091
+ 2413 1
= 24093 142
imp 24094 89
all 24095
imp 24096 89
spec 102 142 3286
subst 12278 0 17 10631 24098
intro 24099
= 128 0
imp 24101 89
all 24102
imp 24103 89
spec 1113 17 3286
+ 0 142
= 22812 24106
imp 24107 89
all 24108
imp 24109 89
+ 0 5
= 9849 24111
imp 24112 89
all 24113
imp 24114 89
= 143 0
imp 24116 89
all 24117
imp 24118 89
imp 24115 24119
+ 593 1
= 24121 18
imp 24122 89
all 24123
imp 24124 89
imp 24125 17312
all 24126
spec 181 17 3286
spec 24127 0 24128
spec 24120 127 24129
= 24093 24106
imp 24131 89
all 24132
imp 24133 89
= 22812 2413
imp 24135 89
all 24136
imp 24137 89
= 22825 12412
imp 24139 89
all 24140
imp 24141 89
+ 12412 1
= 24143 5
imp 24144 89
all 24145
imp 24146 89
imp 24147 22837
imp 24142 24148
+ 0 127
spec 22852 1269 22853
spec 24149 24150 24151
= 1237 1269
= 8397 1
imp 24154 22837
spec 125 1237 3286
spec 24155 1269 24156
= 1 2413
spec 10091 17 10092
refl 1269
law 24160
subst 24158 1269 1237 24159 24161
mp 24153 24157 24162
mp 24138 24152 24163
= 143 24106
imp 24165 89
all 24166
imp 24167 89
= 24143 490
imp 24169 89
all 24170
imp 24171 89
imp 22859 24147
imp 24172 24173
+ 13168 1
= 24175 17
imp 24176 89
all 24177
imp 24178 89
= 24175 5
imp 24180 89
all 24181
imp 24182 89
imp 123 24183
imp 24179 24184
all 24185
spec 140 1269 3286
spec 24186 127 24187
spec 24174 24150 24188
mp 24097 24189 3286
= 127 24150
imp 5515 22859
spec 125 127 3286
spec 24192 24150 24193
= 1 24106
spec 3 127 3286
refl 24150
law 24197
subst 24195 24150 127 24196 24198
mp 24191 24194 24199
mp 24168 24190 24200
mp 24134 24164 24201
mp 24110 24130 24202
mp 24104 24105 24203
mp 994 24100 24204
intro 24205
= 21569 142
imp 24207 89
all 24208
imp 24209 89
= 24093 1235
imp 24211 89
all 24212
imp 24213 89
= 24143 14088
imp 24215 89
all 24216
imp 24217 89
= 19182 5
imp 24219 89
all 24220
imp 24221 89
imp 24222 24147
imp 24218 24223
spec 24186 1151 24187
spec 24224 127 24225
= 1269 1151
= 2413 1
imp 24228 24147
spec 125 1269 3286
spec 24229 1151 24230
subst 5520 1151 1269 3286 5522
mp 24227 24231 24232
mp 24214 24226 24233
= 19079 142
imp 24235 89
all 24236
imp 24237 89
= 21569 10338
imp 24239 89
all 24240
imp 24241 89
= 19182 21583
imp 24243 89
all 24244
imp 24245 89
+ 21583 1
= 24247 5
imp 24248 89
all 24249
imp 24250 89
imp 24251 24222
imp 24246 24252
+ 15655 1
= 24254 17
imp 24255 89
all 24256
imp 24257 89
= 24254 5
imp 24259 89
all 24260
imp 24261 89
imp 123 24262
imp 24258 24263
all 24264
spec 140 1151 3286
spec 24265 1149 24266
spec 24253 127 24267
= 9789 292
imp 24269 89
all 24270
imp 24271 89
= 19182 1393
imp 24273 89
all 24274
imp 24275 89
imp 123 24276
imp 24272 24277
= 16651 636
imp 24279 89
all 24280
imp 24281 89
+ 15812 1
= 24283 6519
imp 24284 89
all 24285
imp 24286 89
imp 123 24287
imp 24282 24288
all 24289
= 16660 127
imp 24291 89
all 24292
imp 24293 89
+ 22250 1
= 24295 163
imp 24296 89
all 24297
imp 24298 89
imp 123 24299
imp 24294 24300
all 24301
all 24302
spec 172 142 3286
spec 24303 142 24304
spec 24290 1 24305
spec 24278 5 24306
spec 107 142 3286
mp 19170 24307 24308
mp 219 24309 18053
mp 24242 24268 24310
= 1149 127
= 10338 1
imp 24313 24251
spec 125 1149 3286
spec 24314 127 24315
mp 24312 24316 3286
mp 24238 24311 24317
mp 24210 24234 24318
mp 24097 24206 24319
mp 4444 3286 24320
intro 24321
= 1395 142
imp 24323 89
all 24324
imp 24325 89
spec 24324 1 3286
= 15175 2413
+ 1 1393
= 24329 10090
= 1393 142
imp 24330 24331
+ 1 15812
= 24333 13
= 15812 5
imp 24334 24335
all 24336
spec 46 1238 3286
spec 24337 127 24338
spec 24332 142 24339
= 1394 1
+ 21583 1393
= 24342 1
* 292 150
= 24344 1
= 24344 1395
refl 10351
law 24347
subst 24346 25 5 3286 24348
subst 24345 1235 2413 3286 24349
= 1 24344
* 292 128
+ 21583 1395
= 24352 24353
* 636 8
+ 6519 6111
= 24355 24356
all 24357
spec 74 490 3286
spec 24358 17 24359
spec 24354 1 24360
subst 24351 10351 10352 24361 24348
subst 24343 10351 2413 24350 24362
= 1394 24329
= 1 21583
refl 10338
law 24366
subst 24365 10338 142 3286 24367
refl 15175
law 24369
subst 24364 142 10338 24368 24370
subst 24341 10352 2413 24363 24371
mp 24328 24340 24372
mp 4441 24327 24373
intro 24374
mp 24326 3286 24375
intro 24376
gen 24377
mp 122 3286 24378
intro 24379
dne 24380
mp 4444 3286 24381
intro 24382
mp 215 24322 24383
intro 24384
dne 24385
mp 4444 3286 24386
intro 24387
gen 24388
mp 10326 3286 24389
intro 24390
dne 24391
mp 6558 3286 24392
intro 24393
gen 24394
mp 382 3286 24395
intro 24396
dne 24397
intro 24398
intro 24399
gen 24400
gen 24401
gen 24402
mp 1127 24092 24403
intro 24404
spec 228 0 3372
mp 1112 24406 3286
mp 112 24407 3424
intro 24408
gen 24409
mp 1114 24405 24410
intro 24411
spec 4080 1 3286
subst 1047 5 1095 3286 5195
subst 18394 1095 5 24414 18397
mp 1100 24413 24415
intro 24416
mp 4082 3286 24417
intro 24418
gen 24419
mp 1098 3286 24420
intro 24421
dne 24422
intro 24423
mp 1104 3286 24424
spec 1829 1 3286
subst 18166 1078 5 3286 18169
subst 1193 1078 1095 18397 24427
mp 1096 24426 24428
intro 24429
mp 1831 3286 24430
intro 24431
gen 24432
mp 1102 3286 24433
intro 24434
dne 24435
intro 24436
mp 1105 24425 24437
intro 24438
gen 24439
mp 1109 24412 24440
intro 24441
spec 228 51 3372
spec 392 51 14958
mp 1087 3286 3286
intro 24445
intro 24446
mp 1089 3286 24447
intro 24448
dne 24449
spec 361 51 3286
mp 1073 24450 24451
mp 1077 3286 3286
intro 24453
intro 24454
mp 1085 24452 24455
intro 24456
dne 24457
mp 1077 24444 24458
mp 18626 24443 24459
mp 370 24460 17197
intro 24461
intro 24462
gen 24463
gen 24464
mp 1094 24442 24465
intro 24466
= 980 142
imp 24468 89
imp 541 24469
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 24474 89
all 24475
imp 24476 89
imp 370 24477
spec 992 5 3286
spec 24478 1 24479
mp 370 24480 17197
imp 1041 89
all 24482
imp 24483 89
imp 23446 89
all 24485
imp 24486 89
spec 24485 1 3286
imp 1005 23446
imp 1191 23472
all 24490
imp 23564 23498
all 24492
all 24493
spec 1045 127 3286
spec 24494 17 24495
spec 24491 5 24496
spec 24489 1 24497
mp 984 24498 3286
mp 1041 24488 24499
intro 24500
mp 24487 3286 24501
intro 24502
gen 24503
mp 986 3286 24504
intro 24505
dne 24506
mp 24484 3286 24507
intro 24508
gen 24509
mp 989 24481 24510
intro 24511
dne 24512
mp 1063 3286 24513
intro 24514
= 5 5
imp 206 24516
+ 59 17
= 24518 17
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
imp 201 24523
imp 24524 89
imp 370 24525
imp 24526 89
imp 24517 24527
imp 24528 89
spec 1061 5 3286
intro 5195
mp 24517 3286 24531
spec 5756 1 5757
mp 370 24533 3286
mp 3418 24534 3457
intro 24535
dne 24536
intro 24537
mp 24526 24532 24538
intro 24539
mp 24529 24530 24540
intro 24541
mp 1063 3286 24542
intro 24543
mp 207 24515 24544
intro 24545
dne 24546
gen 24547
gen 24548
mp 1065 24467 24549
intro 24550
= 257 183
imp 24552 89
all 24553
imp 24554 89
imp 201 370
imp 24555 24556
spec 4513 208 4514
spec 24557 17 24558
spec 21149 1 21150
mp 112 24560 3424
mp 361 24559 24561
mp 983 3286 14989
intro 24563
dne 24564
mp 541 24562 24565
mp 611 10618 24566
mp 10617 24567 10631
intro 24568
dne 24569
intro 24570
mp 1029 3286 24571
mp 541 3286 24565
spec 1032 5 3286
mp 983 3286 23579
intro 24575
dne 24576
mp 981 24574 24577
intro 24578
mp 1034 24573 24579
intro 24580
intro 24581
mp 1038 24572 24582
intro 24583
intro 24584
gen 24585
gen 24586
gen 24587
gen 24588
mp 1046 24551 24589
intro 24590
imp 23385 89
imp 1191 89
all 24593
imp 24594 89
imp 485 24595
imp 24596 89
imp 21237 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
spec 24600 5 3286
imp 1005 23554
imp 1191 23460
all 24605
imp 23564 23486
all 24607
all 24608
spec 1016 127 3286
spec 24609 17 24610
spec 24606 5 24611
spec 24604 1 24612
mp 984 24613 3286
mp 1012 24603 24614
intro 24615
mp 24602 3286 24616
intro 24617
gen 24618
mp 986 3286 24619
intro 24620
dne 24621
mp 24592 3286 24622
intro 24623
gen 24624
mp 989 24481 24625
intro 24626
dne 24627
mp 1025 3286 24628
intro 24629
imp 206 18077
+ 10561 1
= 24632 17
imp 24633 89
imp 249 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
imp 370 24639
imp 24640 89
imp 24631 24641
imp 24642 89
spec 1023 0 3286
mp 24631 3286 18090
mp 24640 24645 24538
intro 24646
mp 24643 24644 24647
intro 24648
mp 1025 3286 24649
intro 24650
mp 207 24630 24651
intro 24652
dne 24653
gen 24654
gen 24655
mp 1027 24591 24656
intro 24657
mp 996 3286 24571
spec 1006 1 3286
mp 984 24660 3286
intro 24661
intro 24662
mp 1009 24659 24663
intro 24664
intro 24665
gen 24666
gen 24667
gen 24668
gen 24669
mp 1017 24658 24670
intro 24671
spec 463 1 3286
mp 370 24673 3286
imp 23379 89
all 24675
imp 24676 89
imp 23391 89
all 24678
imp 24679 89
subst 1047 5 208 3286 5195
+ 23784 5
= 24682 142
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
imp 5552 24687
imp 24688 89
imp 24689 89
all 24690
spec 441 1 3286
spec 440 17 24692
+ 3429 1
= 24694 490
imp 24695 89
imp 14957 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
= 7 677
imp 24705 89
all 24706
imp 24707 89
+ 682 1
= 24709 292
imp 24710 89
imp 24708 24711
imp 24712 89
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
all 24717
imp 24718 89
spec 24717 1 3286
imp 700 24684
imp 24721 89
spec 24699 5 3286
mp 700 3286 3286
mp 24683 24724 3286
intro 24725
mp 24722 24723 24726
intro 24727
mp 24701 24720 24728
intro 24729
mp 24719 3286 24730
intro 24731
gen 24732
mp 24685 3286 24733
intro 24734
dne 24735
intro 24736
mp 24686 3286 3286
intro 24738
intro 24739
mp 24688 3286 24740
intro 24741
dne 24742
mp 24686 24737 24743
intro 24744
mp 5552 3286 3286
intro 24746
intro 24747
mp 24688 3286 24748
intro 24749
dne 24750
mp 5552 24745 24751
intro 24752
mp 24689 24753 3286
mp 24704 3286 24754
intro 24755
gen 24756
mp 24691 24693 24757
intro 24758
dne 24759
subst 24680 208 5 24681 24760
mp 24677 3286 24761
intro 24762
gen 24763
mp 211 24674 24764
intro 24765
dne 24766
intro 24767
gen 24768
gen 24769
mp 993 24672 24770
intro 24771
imp 938 89
all 24773
imp 24774 89
imp 977 24775
all 24776
imp 1958 89
all 24778
imp 24779 89
ind 977
spec 24778 0 3286
spec 356 1 3286
mp 356 24782 24783
intro 24784
mp 24780 24781 24785
imp 2093 89
all 24787
imp 24788 89
spec 24787 1 3286
imp 2013 2093
imp 2008 24791
imp 907 2580
all 24793
all 24794
imp 24795 927
imp 24796 89
imp 24797 89
imp 272 24798
imp 24799 89
imp 24800 89
all 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 324 24806
imp 7762 24807
all 24808
spec 942 17 3286
spec 24809 5 24810
spec 24792 1 24811
mp 899 24812 3286
mp 902 24813 3286
mp 938 24790 24814
intro 24815
mp 24789 3286 24816
intro 24817
spec 24787 208 3286
= 945 2068
imp 24820 89
all 24821
imp 24822 89
+ 2073 424
= 17 24824
imp 24825 89
all 24826
imp 24827 89
imp 24828 89
imp 24823 24829
imp 24830 89
imp 24831 89
imp 2065 24832
imp 24833 89
imp 24834 89
imp 272 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
all 24841
imp 24842 89
imp 2011 24843
imp 2008 24844
imp 24795 958
imp 24846 89
imp 24847 89
imp 272 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 304 24856
imp 7762 24857
all 24858
spec 973 17 3286
spec 24859 5 24860
spec 24845 1 24861
mp 899 24862 3286
mp 901 24863 3286
mp 969 24819 24864
intro 24865
mp 24789 3286 24866
intro 24867
mp 902 24818 24868
intro 24869
dne 24870
mp 24789 3286 24871
intro 24872
gen 24873
mp 976 3286 24874
intro 24875
dne 24876
intro 24877
gen 24878
mp 24777 24786 24879
gen 24880
mp 979 24772 24881
intro 24882
+ 2066 1
= 24884 2636
imp 24885 89
all 24886
imp 24887 89
+ 2641 677
= 17 24889
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
imp 24888 24894
imp 24895 89
imp 24896 89
imp 2664 24897
imp 24898 89
imp 24899 89
imp 272 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
= 7 503
imp 24909 89
all 24910
imp 24911 89
* 1 503
+ 24913 5
= 292 24914
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 24912 24919
imp 24920 89
imp 24921 291
imp 2630 24922
all 24923
all 24924
imp 24925 89
imp 24896 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
all 24932
imp 645 291
imp 7870 24934
all 24935
all 24936
imp 24937 89
imp 7889 24938
imp 24939 89
imp 24940 89
all 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
= 837 806
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 803 24951
imp 24952 89
imp 24953 291
imp 797 24954
all 24955
all 24956
imp 24957 89
imp 793 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
all 24966
all 24967
spec 829 5 3286
spec 24968 1 24969
spec 827 424 24970
spec 24946 183 24971
+ 2634 1
= 24973 7876
imp 24974 89
all 24975
imp 24976 89
+ 7881 903
= 17 24978
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 24977 24983
imp 24984 89
imp 24985 89
imp 7873 24986
imp 24987 89
imp 24988 89
imp 272 24989
imp 24990 89
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
+ 7874 1
= 24998 12473
imp 24999 89
all 25000
imp 25001 89
+ 12478 2058
= 17 25003
imp 25004 89
all 25005
imp 25006 89
imp 25007 89
imp 25002 25008
imp 25009 89
imp 25010 89
imp 12470 25011
imp 25012 89
imp 25013 89
imp 272 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 12771 24896
= 4125 2636
imp 25024 89
all 25025
imp 25026 89
+ 2641 490
= 17 25028
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
imp 25027 25033
imp 25034 89
imp 12772 25035
imp 25036 89
imp 25023 25037
imp 25038 89
= 127 265
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
imp 263 25044
imp 25045 89
= 490 315
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 313 25051
imp 25052 89
imp 4195 25053
= 490 329
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
imp 328 25059
imp 25060 89
imp 4197 25061
imp 25062 89
imp 25054 25063
imp 25064 89
imp 16427 25065
imp 7870 25066
all 25067
all 25068
= 127 24978
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 24977 25074
imp 25075 89
imp 25076 89
imp 25069 25077
imp 25078 89
imp 25079 89
imp 25046 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
spec 25020 5 3286
spec 25083 1 3286
= 257 17003
imp 25088 89
all 25089
imp 25090 89
+ 17008 0
= 142 25092
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
imp 25091 25097
imp 25098 89
= 257 903
imp 25100 89
all 25101
imp 25102 89
= 257 2058
imp 25104 89
all 25105
imp 25106 89
* 51 142
s 25108
= 7 25109
imp 25110 89
all 25111
imp 25112 89
* 1 25109
+ 25114 5
= 490 25115
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
imp 25113 25120
imp 25121 89
imp 25122 17000
imp 25107 25123
spec 24924 0 3286
spec 25124 0 25125
spec 361 490 3286
mp 25103 25126 25127
mp 25099 25128 3286
mp 272 3286 25129
= 5 636
imp 25131 89
* 307 490
s 25133
= 306 25134
imp 25135 89
all 25136
imp 25137 89
* 1 25134
+ 25139 6
= 292 25140
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
imp 25138 25145
imp 25146 89
= 12225 2626
imp 25148 89
all 25149
imp 25150 89
= 945 5405
imp 25152 89
all 25153
imp 25154 89
* 944 292
s 25156
= 7 25157
imp 25158 89
all 25159
imp 25160 89
* 1 25157
+ 25162 5
= 636 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
imp 25161 25168
imp 25169 89
* 944 142
s 25171
= 7 25172
imp 25173 89
all 25174
imp 25175 89
* 1 25172
+ 25177 5
= 490 25178
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
imp 25176 25183
imp 25184 89
imp 25170 25185
imp 25155 25186
imp 813 24921
imp 12467 25188
all 25189
spec 25190 6 3286
spec 25187 208 25191
= 945 6
imp 25193 89
all 25194
imp 25195 89
imp 5580 25196
spec 190 6 3286
spec 25197 636 25198
mp 2522 25199 3286
mp 25151 25192 25200
imp 2573 25147
= 7 25134
imp 25203 89
all 25204
imp 25205 89
+ 25139 5
= 292 25207
imp 25208 89
all 25209
imp 25210 89
imp 25211 89
imp 25206 25212
imp 25213 89
imp 2575 25214
imp 25215 89
imp 25202 25216
* 424 292
s 25218
= 7 25219
imp 25220 89
all 25221
imp 25222 89
* 1 25219
+ 25224 5
= 636 25225
imp 25226 89
all 25227
imp 25228 89
imp 25229 89
imp 25223 25230
imp 25231 89
imp 4193 2009
all 25233
= 306 25157
imp 25235 89
all 25236
imp 25237 89
+ 25162 6
= 636 25239
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 25238 25244
imp 25245 89
imp 25234 25246
imp 25234 89
imp 25248 25170
imp 25249 89
imp 25247 25250
imp 25251 89
imp 25232 25252
imp 21626 25253
* 307 636
s 25255
= 306 25256
imp 25257 89
all 25258
imp 25259 89
* 1 25256
+ 25261 6
= 804 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25260 25267
imp 25268 89
imp 5394 25269
= 7 25256
imp 25271 89
all 25272
imp 25273 89
+ 25261 5
= 804 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 25274 25280
imp 25281 89
imp 5396 25282
imp 25283 89
imp 25270 25284
imp 25285 89
imp 813 25286
imp 4189 25287
all 25288
spec 25289 5 3286
spec 25254 1 25290
mp 2522 25291 3286
all 25190
imp 12605 847
all 25294
all 25295
= 779 5405
imp 25297 89
all 25298
imp 25299 89
imp 738 25232
imp 25300 25301
imp 25296 25302
s 5388
= 184 25304
imp 25305 89
all 25306
imp 25307 89
* 183 837
s 25309
= 7 25310
imp 25311 89
all 25312
imp 25313 89
* 1 25310
+ 25315 5
= 2363 25316
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25314 25321
imp 25322 89
imp 25323 813
imp 25308 25324
all 25325
all 25326
imp 24921 813
imp 12467 25328
imp 25327 25329
all 25330
* 183 2363
s 25332
= 7 25333
imp 25334 89
all 25335
imp 25336 89
* 1 25333
+ 25338 5
= 2523 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25337 25344
imp 25345 89
imp 25346 846
imp 629 25347
all 25348
all 25349
imp 645 846
imp 854 25351
imp 25350 25352
all 25353
all 25354
* 183 2523
s 25356
= 7 25357
imp 25358 89
all 25359
imp 25360 89
* 1 25357
+ 25362 5
= 5388 25363
imp 25364 89
all 25365
imp 25366 89
imp 25367 89
imp 25361 25368
imp 25369 89
= 2363 638
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
imp 635 25375
imp 25376 89
imp 25370 25377
imp 629 25378
all 25379
all 25380
= 804 757
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
imp 755 25386
imp 25387 89
imp 25388 25323
imp 854 25389
imp 25381 25390
all 25391
all 25392
all 25393
* 183 5388
s 25395
= 7 25396
imp 25397 89
all 25398
imp 25399 89
* 1 25396
+ 25401 5
= 5868 25402
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
imp 25400 25407
imp 25408 89
imp 25409 645
imp 629 25410
all 25411
all 25412
imp 861 25346
imp 854 25414
imp 25413 25415
all 25416
all 25417
all 25418
all 25419
= 5951 839
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
imp 836 25425
imp 25426 89
imp 25427 645
imp 629 25428
all 25429
all 25430
= 5388 638
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
imp 635 25436
imp 25437 89
imp 861 25438
imp 854 25439
imp 25431 25440
all 25441
all 25442
all 25443
all 25444
all 25445
spec 870 490 3286
spec 25446 142 25447
spec 25420 127 25448
spec 25394 17 25449
spec 25355 2058 25450
spec 25331 5 25451
spec 25303 1 25452
mp 25293 25453 3286
mp 2630 25454 3286
mp 291 25455 3286
mp 24921 25292 25456
mp 25202 3286 3286
intro 25458
intro 25459
mp 25217 25457 25460
intro 25461
dne 25462
mp 2573 25463 3286
mp 25147 25201 25464
intro 25465
mp 2574 3286 25466
spec 25187 1 25191
mp 25151 25468 25200
mp 25215 3286 3286
intro 25470
intro 25471
mp 25217 25457 25472
intro 25473
dne 25474
mp 2575 25475 3286
mp 25214 25469 25476
intro 25477
mp 2576 25467 25478
intro 25479
intro 25480
= 25 804
imp 25482 89
all 25483
imp 25484 89
imp 1194 5580
imp 136 25486
spec 225 5 3286
spec 25487 636 25488
spec 7498 636 7499
mp 2630 25490 3286
mp 25485 25489 25491
mp 25132 25492 3286
mp 2522 25481 25493
mp 2579 3286 25494
intro 25495
imp 4193 2106
all 25497
* 305 142
s 25499
= 12225 25500
imp 25501 89
all 25502
imp 25503 89
* 1 25500
+ 25505 183
= 490 25506
imp 25507 89
all 25508
imp 25509 89
imp 25510 89
imp 25504 25511
imp 25512 89
imp 25498 25513
imp 25498 89
= 184 25500
imp 25516 89
all 25517
imp 25518 89
+ 25505 17
= 490 25520
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 25519 25525
imp 25526 89
imp 25515 25527
imp 25528 89
imp 25514 25529
imp 25530 89
subst 1047 5 636 3286 5195
imp 2571 301
imp 4193 25533
all 25534
* 12609 142
s 25536
= 306 25537
imp 25538 89
all 25539
imp 25540 89
* 1 25537
+ 25542 6
= 490 25543
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25541 25548
imp 25549 89
imp 25535 25550
imp 25535 89
= 7 25537
imp 25553 89
all 25554
imp 25555 89
+ 25542 5
= 490 25557
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
imp 25556 25562
imp 25563 89
imp 25552 25564
imp 25565 89
imp 25551 25566
imp 25567 89
* 2626 127
s 25569
= 7 25570
imp 25571 89
all 25572
imp 25573 89
* 1 25570
+ 25575 5
= 142 25576
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
imp 25574 25581
imp 25582 89
= 6601 25570
imp 25584 89
all 25585
imp 25586 89
+ 25575 636
= 142 25588
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 25587 25593
imp 25594 89
+ 2626 1
* 5405 142
s 25597
= 25596 25598
imp 25599 89
all 25600
imp 25601 89
* 1 25598
+ 25603 804
= 490 25604
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
imp 25602 25609
imp 25610 89
= 7 25598
imp 25612 89
all 25613
imp 25614 89
+ 25603 5
= 490 25616
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
imp 25615 25621
imp 25622 89
imp 25623 23884
imp 25611 25624
* 12463 490
s 25626
= 184 25627
imp 25628 89
all 25629
imp 25630 89
* 1 25627
+ 25632 17
= 292 25633
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
imp 25631 25638
imp 25639 89
= 7 25627
imp 25641 89
all 25642
imp 25643 89
+ 25632 5
= 292 25645
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 25644 25650
imp 25651 89
imp 25652 119
imp 25640 25653
all 25654
= 184 25219
imp 25656 89
all 25657
imp 25658 89
+ 25224 17
= 636 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 25659 25665
imp 25666 89
imp 25232 119
imp 25667 25668
all 25669
all 25670
= 804 580
imp 25672 89
all 25673
imp 25674 89
imp 25675 89
imp 578 25676
imp 25677 89
= 804 731
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 730 25683
imp 25684 89
imp 25685 119
imp 25678 25686
all 25687
all 25688
all 25689
spec 744 127 3286
spec 25690 17 25691
spec 25671 636 25692
spec 25655 292 25693
spec 25625 1 25694
* 2626 490
s 25696
= 6601 25697
imp 25698 89
all 25699
imp 25700 89
* 1 25697
+ 25702 636
= 292 25703
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
imp 25701 25708
imp 25709 89
= 25596 2626
imp 25711 89
all 25712
imp 25713 89
+ 5405 1
= 25715 5405
imp 25716 89
all 25717
imp 25718 89
* 5405 292
s 25720
= 7 25721
imp 25722 89
all 25723
imp 25724 89
* 1 25721
+ 25726 5
= 636 25727
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
imp 25725 25732
imp 25733 89
imp 25734 25623
imp 25719 25735
spec 25190 636 3286
spec 25736 292 25737
spec 107 2058 3286
mp 25714 25738 25739
mp 25710 25740 3286
mp 25595 25695 25741
= 184 543
imp 25743 89
all 25744
imp 25745 89
* 1 543
+ 25747 17
= 490 25748
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
imp 25746 25753
imp 25754 89
subst 25755 5 636 3286 3286
mp 25583 25742 25756
subst 25568 292 1 25757 3286
subst 25531 636 5 25532 25758
mp 2579 3286 25759
intro 25760
mp 25132 25496 25761
intro 25762
dne 25763
intro 25764
intro 25765
gen 25766
gen 25767
mp 2664 3286 25768
mp 24896 25769 3286
intro 25770
mp 24899 25130 25771
intro 25772
mp 24902 25087 25773
intro 25774
mp 25085 25086 25775
intro 25776
intro 25777
mp 25023 3286 3720
mp 12771 3286 3286
intro 25780
dne 25781
intro 25782
mp 25036 25779 25783
intro 25784
mp 25039 25778 25785
intro 25786
mp 24925 3286 3286
intro 25788
intro 25789
mp 24927 3286 25790
intro 25791
dne 25792
mp 24925 25787 25793
intro 25794
mp 24896 3286 3286
intro 25796
intro 25797
mp 24927 3286 25798
intro 25799
dne 25800
mp 24896 25795 25801
intro 25802
mp 24928 25803 3286
mp 25022 3286 25804
intro 25805
gen 25806
mp 24930 3286 25807
intro 25808
dne 25809
mp 24997 3286 25810
intro 25811
gen 25812
mp 24933 24972 25813
intro 25814
dne 25815
intro 25816
mp 793 3286 3286
intro 25818
intro 25819
mp 889 3286 25820
intro 25821
dne 25822
mp 793 25817 25823
intro 25824
mp 887 3286 3286
intro 25826
intro 25827
mp 889 3286 25828
intro 25829
dne 25830
mp 887 25825 25831
intro 25832
mp 890 3286 3286
intro 25834
intro 25835
mp 892 3286 25836
intro 25837
dne 25838
mp 890 25833 25839
intro 25840
mp 892 3286 16952
intro 25842
dne 25843
mp 272 25841 25844
intro 25845
mp 893 25846 3286
mp 24908 3286 25847
intro 25848
gen 25849
mp 895 3286 25850
intro 25851
dne 25852
mp 16015 3286 25853
intro 25854
gen 25855
mp 898 3286 25856
intro 25857
dne 25858
intro 25859
intro 25860
gen 25861
gen 25862
gen 25863
mp 974 24883 25864
intro 25865
imp 25035 89
imp 2664 25867
imp 25868 89
imp 25869 89
imp 272 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 25035 24926
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
imp 25883 89
all 25884
spec 24946 17 24971
= 5307 7876
imp 25887 89
all 25888
imp 25889 89
+ 7881 292
= 17 25891
imp 25892 89
all 25893
imp 25894 89
imp 25895 89
imp 25890 25896
imp 25897 89
imp 25898 89
imp 7873 25899
imp 25900 89
imp 25901 89
imp 272 25902
imp 25903 89
imp 25904 89
all 25905
imp 25906 89
imp 25907 89
all 25908
imp 25909 89
= 6601 12473
imp 25911 89
all 25912
imp 25913 89
+ 12478 636
= 17 25915
imp 25916 89
all 25917
imp 25918 89
imp 25919 89
imp 25914 25920
imp 25921 89
imp 25922 89
imp 12470 25923
imp 25924 89
imp 25925 89
imp 272 25926
imp 25927 89
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
= 127 25891
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 25890 25939
imp 25940 89
imp 25941 89
imp 25069 25942
imp 25943 89
imp 25944 89
imp 25046 25945
imp 25946 89
imp 25947 89
all 25948
imp 25949 89
spec 25932 5 3286
spec 25948 1 3286
mp 25035 25769 3286
intro 25953
mp 25869 25130 25954
intro 25955
mp 25872 25952 25956
intro 25957
mp 25950 25951 25958
intro 25959
intro 25960
mp 25023 3286 25783
mp 25036 25962 3720
intro 25963
mp 25039 25961 25964
intro 25965
mp 25879 3286 25790
intro 25967
dne 25968
mp 24925 25966 25969
intro 25970
mp 25035 3286 3286
intro 25972
intro 25973
mp 25879 3286 25974
intro 25975
dne 25976
mp 25035 25971 25977
intro 25978
mp 25880 25979 3286
mp 25934 3286 25980
intro 25981
gen 25982
mp 25882 3286 25983
intro 25984
dne 25985
mp 25910 3286 25986
intro 25987
gen 25988
mp 25885 25886 25989
intro 25990
dne 25991
intro 25992
mp 793 25993 25823
intro 25994
mp 887 25995 25831
intro 25996
mp 890 25997 25839
intro 25998
mp 272 25999 25844
intro 26000
mp 893 26001 3286
mp 25878 3286 26002
intro 26003
gen 26004
mp 895 3286 26005
intro 26006
dne 26007
mp 7830 3286 26008
intro 26009
gen 26010
mp 898 3286 26011
intro 26012
dne 26013
intro 26014
intro 26015
gen 26016
gen 26017
gen 26018
mp 943 25866 26019
intro 26020
* 424 636
s 26022
= 7 26023
imp 26024 89
all 26025
imp 26026 89
* 1 26023
+ 26028 5
= 804 26029
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
imp 26027 26034
imp 26035 89
imp 26036 89
all 26037
imp 846 89
all 26039
imp 26040 89
= 2363 284
imp 26042 89
all 26043
imp 26044 89
imp 26045 89
imp 282 26046
imp 26047 89
imp 26048 89
all 26049
imp 26050 89
all 26051
spec 461 292 3286
spec 26052 490 26053
spec 26041 5 26054
= 184 26023
imp 26056 89
all 26057
imp 26058 89
+ 26028 17
= 804 26060
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
imp 26059 26065
imp 26066 89
* 675 804
s 26068
= 7 26069
imp 26070 89
all 26071
imp 26072 89
* 1 26069
+ 26074 5
= 837 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26073 26080
imp 26081 89
* 675 292
s 26083
= 184 26084
imp 26085 89
all 26086
imp 26087 89
* 1 26084
+ 26089 17
= 636 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26088 26095
imp 26096 89
= 7 26084
imp 26098 89
all 26099
imp 26100 89
+ 26089 5
= 636 26102
imp 26103 89
all 26104
imp 26105 89
imp 26106 89
imp 26101 26107
imp 26108 89
imp 26109 119
imp 26097 26110
s 8812
= 184 26112
imp 26113 89
all 26114
imp 26115 89
* 1 26112
+ 26117 17
= 804 26118
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
imp 26116 26123
imp 26124 89
= 7 26112
imp 26126 89
all 26127
imp 26128 89
+ 26117 5
= 804 26130
imp 26131 89
all 26132
imp 26133 89
imp 26134 89
imp 26129 26135
imp 26136 89
imp 26137 119
imp 26125 26138
all 26139
* 424 804
s 26141
= 184 26142
imp 26143 89
all 26144
imp 26145 89
* 1 26142
+ 26147 17
= 837 26148
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 26146 26153
imp 26154 89
= 7 26142
imp 26156 89
all 26157
imp 26158 89
+ 26147 5
= 837 26160
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 26159 26165
imp 26166 89
imp 26167 119
imp 26155 26168
all 26169
all 26170
= 2363 580
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 578 26176
imp 26177 89
= 2363 731
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
imp 730 26183
imp 26184 89
imp 26185 119
imp 26178 26186
all 26187
all 26188
all 26189
spec 744 490 3286
spec 26190 142 26191
spec 26171 17 26192
spec 26140 1 26193
spec 26111 5 26194
imp 26082 26109
imp 21554 26196
imp 797 25324
all 26198
spec 26199 17 3286
spec 26197 1 26200
mp 19322 26201 3286
mp 26036 26202 3286
mp 16579 26195 26203
mp 16797 26204 3286
subst 26082 1 5 26205 3286
mp 26067 3286 26206
intro 26207
gen 26208
mp 26038 26055 26209
intro 26210
dne 26211
intro 26212
intro 26213
intro 26214
gen 26215
gen 26216
gen 26217
gen 26218
gen 26219
gen 26220
gen 26221
mp 871 26021 26222
intro 26223
imp 489 409
imp 370 26225
all 26226
= 22866 5
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
imp 26227 26232
imp 26233 89
imp 26234 89
imp 370 26235
imp 26236 89
imp 26237 89
all 26238
+ 9125 1
= 26240 5
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
imp 412 26245
imp 26246 89
imp 26247 89
imp 370 26248
imp 26249 89
imp 26250 89
all 26251
imp 26252 89
spec 422 128 3286
spec 26253 5 26254
imp 846 291
imp 1965 26256
all 26257
all 26258
imp 26259 89
imp 2039 26260
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
imp 26265 89
all 26266
imp 26267 89
imp 813 764
imp 797 26269
all 26270
all 26271
imp 26272 89
all 26273
= 8 490
imp 26275 89
all 26276
imp 26277 89
imp 26278 409
imp 370 26279
all 26280
imp 846 764
imp 1965 26282
all 26283
all 26284
imp 26285 89
all 26286
imp 26287 89
imp 12246 26288
imp 26281 26289
imp 370 26290
= 16651 5
imp 26292 89
all 26293
imp 26294 89
imp 25323 764
imp 629 26296
all 26297
all 26298
imp 26299 89
all 26300
imp 26301 89
imp 26295 26302
imp 412 26303
imp 370 26304
all 26305
= 2523 638
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
imp 635 26311
imp 26312 89
imp 26313 764
imp 629 26314
all 26315
all 26316
imp 26317 89
all 26318
imp 26319 89
imp 16664 26320
imp 412 26321
imp 370 26322
all 26323
all 26324
spec 777 142 3286
spec 26325 127 26326
spec 26306 17 26327
spec 26291 1 26328
mp 370 26329 3286
mp 26227 26330 3286
= 9777 17725
imp 26332 89
all 26333
imp 26334 89
= 9789 9125
imp 26336 89
all 26337
imp 26338 89
imp 26244 12246
imp 26339 26340
= 16651 17
imp 26342 89
all 26343
imp 26344 89
imp 123 26295
imp 26345 26346
all 26347
spec 140 142 3286
spec 26348 9848 26349
spec 26341 1 26350
= 9848 9848
spec 26333 5 3286
refl 9848
law 26354
mp 26352 26353 26355
intro 26356
mp 26335 26351 26357
mp 26231 26358 3286
mp 22859 26331 26359
imp 25323 291
imp 2522 26361
all 26362
all 26363
imp 26364 89
imp 4137 26365
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
s 19492
= 676 26374
imp 26375 89
all 26376
imp 26377 89
* 1 26374
+ 26379 142
= 5 26380
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
imp 26378 26385
imp 26386 89
= 142 24914
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
imp 24912 26392
imp 26393 89
= 127 24914
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 24912 26399
imp 26400 89
imp 26394 26401
imp 1965 26402
all 26403
all 26404
imp 26405 89
imp 26387 26406
imp 26407 89
imp 26408 89
all 26409
imp 26278 300
imp 370 26411
all 26412
imp 23765 615
imp 370 26414
all 26415
* 903 142
s 26417
= 184 26418
imp 26419 89
all 26420
imp 26421 89
* 1 26418
+ 26423 17
= 5 26424
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
imp 26422 26429
imp 26430 89
= 490 638
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
imp 635 26436
imp 26437 89
imp 26438 652
imp 2522 26439
all 26440
all 26441
imp 26442 89
imp 26431 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 405 26448
imp 26416 26449
imp 611 26450
imp 405 494
imp 370 26452
all 26453
= 5 16790
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 16789 26459
imp 26460 89
= 292 806
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
imp 803 26466
imp 26467 89
= 127 806
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 803 26473
imp 26474 89
imp 26468 26475
imp 629 26476
all 26477
all 26478
imp 26479 89
imp 26461 26480
imp 26481 89
imp 26482 89
all 26483
imp 26484 89
imp 489 26485
imp 26454 26486
imp 485 26487
all 26488
spec 668 1 3286
spec 667 5 26490
spec 26489 127 26491
spec 26451 17 26492
mp 366 26493 3286
mp 26413 26494 3286
= 26240 17
imp 26496 89
all 26497
imp 26498 89
= 128 9125
imp 26500 89
all 26501
imp 26502 89
= 143 9128
imp 26504 89
all 26505
imp 26506 89
+ 9128 1
= 26508 5
imp 26509 89
all 26510
imp 26511 89
imp 26512 749
imp 26507 26513
spec 23335 17725 23336
spec 26514 5 26515
= 22772 17725
spec 26501 490 3286
spec 8263 490 8264
mp 26517 26518 26519
intro 26520
mp 26503 26516 26521
mp 26499 26522 3286
mp 132 26495 26523
imp 25346 291
imp 4153 26525
all 26526
all 26527
imp 26528 89
imp 6588 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
spec 26535 1 3286
imp 846 26401
imp 1965 26539
all 26540
all 26541
imp 26542 89
imp 26387 26543
imp 26544 89
spec 26368 17 3286
mp 26387 3286 3286
= 490 25225
imp 26548 89
all 26549
imp 26550 89
imp 26551 89
imp 25223 26552
imp 26553 89
= 142 25225
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
imp 25223 26559
imp 26560 89
imp 26554 26561
imp 16659 26562
= 490 806
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 803 26568
imp 26569 89
imp 26468 26570
imp 4153 26571
all 26572
spec 26573 5 3286
spec 26563 1 26574
mp 1965 26575 3286
* 424 837
s 26577
= 7 26578
imp 26579 89
all 26580
imp 26581 89
* 1 26578
+ 26583 5
= 2363 26584
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 26582 26589
imp 26590 89
imp 26591 26554
imp 16659 26592
imp 25346 26468
imp 4153 26594
all 26595
spec 26596 5 3286
spec 26593 1 26597
mp 1965 26598 3286
mp 846 26599 3286
mp 26394 26576 26600
intro 26601
intro 26602
gen 26603
gen 26604
mp 26542 26547 26605
intro 26606
mp 26545 26546 26607
intro 26608
mp 26370 26538 26609
intro 26610
intro 26611
mp 26405 3286 3286
intro 26613
intro 26614
mp 26407 3286 26615
intro 26616
dne 26617
mp 26405 26612 26618
intro 26619
intro 26547
intro 26621
mp 26407 3286 26622
intro 26623
dne 26624
mp 26387 26620 26625
intro 26626
mp 26408 26627 3286
mp 26537 3286 26628
intro 26629
gen 26630
mp 26410 26524 26631
intro 26632
dne 26633
mp 26373 3286 26634
intro 26635
gen 26636
mp 26274 26360 26637
intro 26638
dne 26639
intro 26640
mp 26231 3286 3286
intro 26642
intro 26643
mp 26233 3286 26644
intro 26645
dne 26646
mp 26231 26641 26647
intro 26648
mp 26227 3286 3286
intro 26650
intro 26651
mp 26233 3286 26652
intro 26653
dne 26654
mp 26227 26649 26655
intro 26656
mp 26234 3286 3286
intro 26658
intro 26659
mp 26236 3286 26660
intro 26661
dne 26662
mp 26234 26657 26663
intro 26664
mp 370 3286 3286
intro 26666
intro 26667
mp 26236 3286 26668
intro 26669
dne 26670
mp 370 26665 26671
intro 26672
mp 26237 26673 3286
mp 26268 3286 26674
intro 26675
gen 26676
mp 26239 26255 26677
intro 26678
dne 26679
gen 26680
gen 26681
gen 26682
gen 26683
mp 830 26224 26684
intro 26685
imp 813 26401
imp 2192 26687
all 26688
all 26689
imp 26690 89
all 26691
imp 26692 89
imp 405 26693
all 26694
spec 26694 5 3286
mp 14842 26696 14868
intro 26697
= 184 675
imp 26699 89
all 26700
imp 26701 89
imp 26702 26687
all 26703
all 26704
imp 26705 89
all 26706
imp 26707 89
imp 541 26708
imp 26694 26709
all 26710
= 2 17
imp 26712 89
all 26713
imp 26714 89
imp 276 765
all 26716
all 26717
imp 26718 89
all 26719
imp 26720 89
imp 26715 26721
ind 26694
= 0 284
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
imp 282 26728
imp 26729 89
imp 24921 26730
imp 276 26731
all 26732
all 26733
spec 26719 0 3286
= 779 0
imp 26736 89
all 26737
imp 26738 89
imp 112 5580
imp 26739 26740
spec 16677 0 16678
spec 26741 5 26742
mp 276 26743 3286
spec 112 5 3286
mp 26715 26744 26745
mp 19379 19380 26746
intro 26747
dne 26748
intro 26749
intro 26750
gen 26751
gen 26752
mp 26734 26735 26753
intro 26754
intro 26755
mp 26722 26723 26756
mp 405 3286 3286
= 184 677
imp 26759 89
all 26760
imp 26761 89
imp 846 652
imp 26762 26763
all 26764
all 26765
imp 26766 89
all 26767
imp 26768 89
imp 25232 89
all 26770
imp 813 89
all 26772
imp 26773 89
= 837 284
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
imp 282 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
all 26784
spec 461 490 3286
spec 26785 142 26786
spec 26774 5 26787
imp 25323 26475
imp 907 26789
all 26790
all 26791
imp 26792 89
all 26793
imp 26794 89
= 184 8936
imp 26796 89
all 26797
imp 26798 89
* 1 8936
+ 26800 17
= 5 26801
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
imp 26799 26806
imp 26807 89
imp 26570 26475
imp 797 26809
all 26810
all 26811
imp 26812 89
imp 26808 26813
imp 26814 89
imp 26815 89
all 26816
imp 26278 296
imp 370 26818
all 26819
* 677 292
s 26821
= 184 26822
imp 26823 89
all 26824
imp 26825 89
* 1 26822
+ 26827 17
= 5 26828
imp 26829 89
all 26830
imp 26831 89
imp 26832 89
imp 26826 26833
imp 26834 89
= 292 839
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 836 26840
imp 26841 89
= 127 839
imp 26843 89
all 26844
imp 26845 89
imp 26846 89
imp 836 26847
imp 26848 89
imp 26842 26849
imp 1965 26850
all 26851
all 26852
imp 26853 89
imp 26835 26854
imp 26855 89
imp 26856 89
all 26857
imp 26858 89
imp 26278 26859
imp 26820 26860
imp 1367 26861
imp 405 1922
imp 370 26863
all 26864
= 5 26060
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 26059 26870
imp 26871 89
= 636 25316
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 25314 26877
imp 26878 89
= 127 25316
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 25314 26884
imp 26885 89
imp 26879 26886
imp 629 26887
all 26888
all 26889
imp 26890 89
imp 26872 26891
imp 26892 89
imp 26893 89
all 26894
imp 26895 89
imp 23765 26896
imp 26865 26897
imp 5755 26898
all 26899
= 804 638
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 635 26905
imp 26906 89
imp 26907 652
imp 629 26908
all 26909
all 26910
imp 26911 89
imp 625 26912
imp 26913 89
imp 26914 89
all 26915
imp 26916 89
imp 405 26917
imp 618 26918
imp 611 26919
all 26920
all 26921
spec 668 5 3286
spec 26922 127 26923
spec 26900 17 26924
spec 26862 1 26925
mp 485 26926 3286
= 8 636
imp 26928 89
all 26929
imp 26930 89
imp 26931 296
imp 370 26932
spec 26933 1 3286
mp 370 26934 3286
= 143 292
imp 26936 89
all 26937
imp 26938 89
imp 22859 123
imp 14944 26940
spec 140 1 3286
spec 139 127 26942
spec 26941 490 26943
mp 489 26944 3286
mp 26939 26945 3286
mp 23765 26935 26946
intro 26947
intro 26948
gen 26949
mp 497 26927 26950
= 16651 142
imp 26952 89
all 26953
imp 26954 89
imp 16664 123
imp 25485 26956
spec 139 292 26942
spec 26957 127 26958
* 675 636
s 26960
= 7 26961
imp 26962 89
all 26963
imp 26964 89
* 1 26961
+ 26966 5
= 804 26967
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
imp 26965 26972
imp 26973 89
= 8 804
imp 26975 89
all 26976
imp 26977 89
imp 26974 26978
= 8 837
imp 26980 89
all 26981
imp 26982 89
imp 846 26983
all 26984
= 8 2363
imp 26986 89
all 26987
imp 26988 89
imp 26048 26989
all 26990
all 26991
spec 673 292 3286
spec 26992 490 26993
spec 26985 17 26994
spec 26979 1 26995
mp 25232 26996 3286
mp 26931 26959 26997
mp 26955 26998 3286
mp 489 26951 26999
imp 25346 26849
imp 2062 27001
all 27002
all 27003
imp 27004 89
all 27005
imp 27006 89
spec 27005 1 3286
imp 21295 89
= 779 636
imp 27010 89
all 27011
imp 27012 89
= 292 26160
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
imp 26159 27018
imp 27019 89
= 142 26160
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 26159 27025
imp 27026 89
imp 27020 27027
imp 27013 27028
= 490 25316
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
imp 25314 27034
imp 27035 89
imp 26879 27036
imp 2522 27037
all 27038
spec 27039 5 3286
spec 27029 1 27040
mp 797 27041 3286
* 424 2363
s 27043
= 7 27044
imp 27045 89
all 27046
imp 27047 89
* 1 27044
+ 27049 5
= 2523 27050
imp 27051 89
all 27052
imp 27053 89
imp 27054 89
imp 27048 27055
imp 27056 89
imp 27057 27020
imp 27013 27058
imp 25370 26879
imp 2522 27060
all 27061
spec 27062 5 3286
spec 27059 1 27063
mp 797 27064 3286
mp 25323 27065 3286
mp 26570 27042 27066
intro 27067
spec 25487 490 25488
spec 7498 490 7499
mp 907 27070 3286
mp 14949 27069 27071
mp 27009 27072 3286
mp 797 27068 27073
mp 26475 3286 27074
intro 27075
* 6 804
s 27077
= 184 27078
imp 27079 89
all 27080
imp 27081 89
* 1 27078
+ 27083 17
= 142 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27082 27089
imp 27090 89
subst 1047 5 490 3286 5195
* 903 837
s 27093
= 7 27094
imp 27095 89
all 27096
imp 27097 89
* 1 27094
+ 27099 5
= 2363 27100
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
imp 27098 27105
imp 27106 89
* 2058 804
s 27108
= 7 27109
imp 27110 89
all 27111
imp 27112 89
* 1 27109
+ 27114 5
= 142 27115
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 27113 27120
imp 27121 89
= 676 27094
imp 27123 89
all 27124
imp 27125 89
+ 27099 142
= 2363 27127
imp 27128 89
all 27129
imp 27130 89
imp 27131 89
imp 27126 27132
imp 27133 89
* 2058 2363
s 27135
= 4125 27136
imp 27137 89
all 27138
imp 27139 89
* 1 27136
+ 27141 490
= 2523 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27140 27147
imp 27148 89
= 7 27136
imp 27150 89
all 27151
imp 27152 89
+ 27141 5
= 2523 27154
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
imp 27153 27159
imp 27160 89
imp 27161 5515
imp 27149 27162
* 2626 2523
s 27164
= 184 27165
imp 27166 89
all 27167
imp 27168 89
* 1 27165
+ 27170 17
= 5388 27171
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 27169 27176
imp 27177 89
= 7 27165
imp 27179 89
all 27180
imp 27181 89
+ 27170 5
= 5388 27183
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
imp 27182 27188
imp 27189 89
imp 27190 119
imp 27178 27191
all 27192
* 424 5388
s 27194
= 184 27195
imp 27196 89
all 27197
imp 27198 89
* 1 27195
+ 27200 17
= 5868 27201
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
imp 27199 27206
imp 27207 89
= 7 27195
imp 27209 89
all 27210
imp 27211 89
+ 27200 5
= 5868 27213
imp 27214 89
all 27215
imp 27216 89
imp 27217 89
imp 27212 27218
imp 27219 89
imp 27220 119
imp 27208 27221
all 27222
all 27223
= 5951 580
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 578 27229
imp 27230 89
= 5951 731
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
imp 730 27236
imp 27237 89
imp 27238 119
imp 27231 27239
all 27240
all 27241
all 27242
spec 744 837 3286
spec 27243 804 27244
spec 27224 490 27245
spec 27193 127 27246
spec 27163 1 27247
mp 27134 27248 3286
mp 27107 27249 3286
subst 27122 127 1 27250 3286
intro 27251
* 6 2363
s 27253
= 184 27254
imp 27255 89
all 27256
imp 27257 89
* 1 27254
+ 27259 17
= 2523 27260
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
imp 27258 27265
imp 27266 89
subst 5765 490 5 27092 5780
subst 27267 5 490 27268 3286
mp 27107 27252 27269
subst 27091 490 5 27092 27270
mp 26475 3286 27271
intro 27272
mp 27009 27076 27273
intro 27274
dne 27275
intro 27276
intro 27277
gen 27278
gen 27279
mp 26792 27008 27280
intro 27281
intro 27282
mp 26812 3286 3286
intro 27284
intro 27285
mp 26814 3286 27286
intro 27287
dne 27288
mp 26812 27283 27289
intro 27290
mp 26808 3286 3286
intro 27292
intro 27293
mp 26814 3286 27294
intro 27295
dne 27296
mp 26808 27291 27297
intro 27298
mp 26815 27299 3286
mp 27007 3286 27300
intro 27301
gen 27302
mp 26817 27000 27303
intro 27304
dne 27305
mp 26795 3286 27306
intro 27307
gen 27308
mp 26771 26788 27309
intro 27310
dne 27311
mp 26769 3286 27312
intro 27313
gen 27314
mp 26692 26758 27315
intro 27316
dne 27317
intro 27318
imp 201 123
imp 19952 27320
spec 139 208 26942
spec 27321 17 27322
mp 117 27323 12358
mp 541 27324 3286
mp 405 27319 27325
intro 27326
intro 27327
gen 27328
mp 26711 26757 27329
mp 26695 26698 27330
intro 27331
intro 27332
intro 27333
gen 27334
gen 27335
gen 27336
gen 27337
mp 778 26686 27338
intro 27339
+ 588 5
= 27341 490
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
imp 730 27346
imp 27347 89
+ 588 17
= 27349 490
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 578 27354
imp 27355 89
= 779 8936
imp 27357 89
all 27358
imp 27359 89
* 8936 1
+ 27361 127
= 27362 292
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
imp 27360 27367
imp 27368 89
= 7 8936
imp 27370 89
all 27371
imp 27372 89
+ 27361 5
= 27374 292
imp 27375 89
all 27376
imp 27377 89
imp 27378 89
imp 27373 27379
imp 27380 89
imp 27381 1193
imp 27369 27382
* 26822 1
+ 27384 17
= 27385 636
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
imp 26826 27390
imp 27391 89
= 7 26822
imp 27393 89
all 27394
imp 27395 89
+ 27384 5
= 27397 636
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27396 27402
imp 27403 89
imp 27404 119
imp 27392 27405
all 27406
= 701 804
imp 27408 89
all 27409
imp 27410 89
imp 27411 89
imp 700 27412
imp 27413 89
= 430 804
imp 27415 89
all 27416
imp 27417 89
imp 27418 89
imp 428 27419
imp 27420 89
imp 27421 119
imp 27414 27422
all 27423
all 27424
spec 720 142 3286
spec 27425 277 27426
spec 27407 5 27427
spec 27383 1 27428
+ 26800 5
= 292 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27373 27435
imp 27436 89
imp 27437 27381
* 631 1
+ 27439 5
= 27440 636
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
imp 635 27445
imp 27446 89
imp 645 27447
all 27448
= 804 284
imp 27450 89
all 27451
imp 27452 89
imp 27453 89
imp 282 27454
imp 27455 89
= 444 804
imp 27457 89
all 27458
imp 27459 89
imp 27460 89
imp 282 27461
imp 27462 89
imp 27456 27463
all 27464
all 27465
spec 725 142 3286
spec 27466 127 27467
spec 27449 17 27468
spec 27438 5 27469
mp 587 27470 3286
mp 27356 27429 27471
spec 27438 1 27469
mp 738 27473 3286
mp 27348 27472 27474
intro 27475
intro 27476
gen 27477
gen 27478
gen 27479
gen 27480
gen 27481
mp 745 27340 27482
intro 27483
mp 282 3286 3286
intro 27485
intro 27486
mp 290 3286 27487
intro 27488
dne 27489
mp 282 3286 27490
mp 288 3286 3286
intro 27492
intro 27493
mp 290 3286 27494
intro 27495
dne 27496
spec 27351 1 3286
* 546 5
+ 27499 17
= 27500 1
subst 4434 142 284 3286 8254
= 27500 42
= 588 579
spec 66 278 3286
spec 27504 1 27505
refl 444
law 27507
subst 27503 443 283 27506 27508
subst 27501 284 142 27502 27509
mp 445 27498 27510
intro 27511
mp 27353 3286 27512
intro 27513
gen 27514
mp 287 27497 27515
intro 27516
dne 27517
mp 448 27491 27518
intro 27519
intro 27520
gen 27521
gen 27522
gen 27523
gen 27524
mp 726 27484 27525
intro 27526
imp 687 89
all 27528
+ 682 17
= 683 27530
= 10090 8262
= 142 127
imp 27532 27533
spec 23879 17 23880
spec 27534 682 27535
+ 16404 142
= 27537 1
= 292 1
* 677 1
+ 27540 127
+ 16404 127
= 27541 27542
= 779 677
imp 27544 89
all 27545
imp 27546 89
= 676 903
imp 27548 89
all 27549
imp 27550 89
+ 1982 127
= 27552 292
+ 27540 142
= 27554 292
imp 27555 219
imp 27553 27556
imp 27551 27557
= 4125 2058
imp 27559 89
all 27560
imp 27561 89
+ 2541 142
= 27563 636
* 903 1
+ 27565 490
= 27566 636
imp 27567 219
imp 27564 27568
imp 27562 27569
all 27570
= 5307 2626
imp 27572 89
all 27573
imp 27574 89
+ 4157 490
= 27576 804
* 2058 1
+ 27578 17
= 27579 804
imp 27580 219
imp 27577 27581
imp 27575 27582
all 27583
all 27584
= 676 5405
imp 27586 89
all 27587
imp 27588 89
+ 4206 127
= 27590 837
* 2626 1
+ 27592 17
= 27593 837
imp 27594 219
imp 27591 27595
imp 27589 27596
all 27597
all 27598
all 27599
all 23810
spec 695 490 3286
spec 27601 142 27602
spec 27600 17 27603
spec 27585 127 27604
spec 27571 1 27605
spec 27558 5 27606
mp 27547 27607 3286
mp 687 27608 3286
mp 684 27609 3286
mp 123 5179 27610
= 4125 903
imp 27612 89
all 27613
imp 27614 89
= 27537 292
= 27541 292
imp 27617 405
imp 27616 27618
imp 27615 27619
= 5307 2058
imp 27621 89
all 27622
imp 27623 89
+ 2541 490
= 27625 636
+ 27565 142
= 27627 636
imp 27628 219
imp 27626 27629
imp 27624 27630
all 27631
= 6601 2626
imp 27633 89
all 27634
imp 27635 89
+ 4157 292
= 27637 804
imp 27638 27581
imp 27636 27639
all 27640
all 27641
spec 27600 127 27603
spec 27642 17 27643
spec 27632 5 27644
spec 27620 1 27645
mp 681 27646 3286
mp 684 27647 3286
mp 687 27648 3286
mp 219 27611 27649
subst 1047 5 1 27650 5195
subst 1068 1 5 27651 3298
refl 27530
law 27653
subst 27543 5 1 27652 27654
= 1 27552
refl 686
law 27657
subst 27656 686 490 3286 27658
subst 27539 686 27530 27655 27659
subst 27538 490 27530 27660 3286
mp 27531 27536 27661
mp 16258 3286 27662
intro 27663
gen 27664
mp 27529 3286 27665
intro 27666
dne 27667
mp 37 3286 27668
intro 27669
gen 27670
mp 704 3286 27671
intro 27672
dne 27673
intro 27674
mp 712 3286 3286
intro 27676
intro 27677
mp 714 3286 27678
intro 27679
dne 27680
mp 712 27675 27681
intro 27682
mp 428 3286 3286
intro 27684
intro 27685
mp 714 3286 27686
intro 27687
dne 27688
mp 428 27683 27689
intro 27690
mp 715 27691 3286
intro 27692
mp 705 3286 3286
intro 27694
intro 27695
mp 707 3286 27696
intro 27697
dne 27698
mp 705 27693 27699
intro 27700
intro 24724
intro 27702
mp 707 3286 27703
intro 27704
dne 27705
mp 700 27701 27706
intro 27707
mp 708 27708 3286
intro 27709
intro 27710
gen 27711
gen 27712
gen 27713
gen 27714
mp 721 27527 27715
intro 27716
s 27537
+ 27718 1
= 27719 27537
imp 27720 89
all 27721
imp 27722 89
spec 196 683 3286
+ 27552 1
= 27725 27537
imp 27726 89
all 27727
imp 27728 89
= 27719 27552
imp 27730 89
all 27731
imp 27732 89
+ 16851 490
s 27734
+ 27735 1
+ 18833 142
= 27736 27737
imp 27738 89
all 27739
imp 27740 89
+ 27737 1
= 27742 5
imp 27743 89
all 27744
imp 27745 89
= 27736 5
imp 27747 89
all 27748
imp 27749 89
imp 27746 27750
imp 27741 27751
* 2058 142
+ 27753 292
s 27754
+ 27755 1
= 27756 17
imp 27757 89
all 27758
imp 27759 89
= 27756 5
imp 27761 89
all 27762
imp 27763 89
imp 123 27764
imp 27760 27765
all 27766
s 683
spec 140 27768 3286
spec 27767 686 27769
spec 27752 683 27770
+ 16404 677
+ 27772 1
= 27773 27552
imp 27774 89
all 27775
imp 27776 89
= 27719 27772
imp 27778 89
all 27779
imp 27780 89
+ 16851 903
= 27736 27782
imp 27783 89
all 27784
imp 27785 89
+ 27782 1
= 27787 5
imp 27788 89
all 27789
imp 27790 89
imp 27791 27750
imp 27786 27792
+ 682 675
spec 27767 27794 27769
spec 27793 686 27795
+ 16404 675
+ 27797 1
= 27798 27772
imp 27799 89
all 27800
imp 27801 89
= 27719 27797
imp 27803 89
all 27804
imp 27805 89
+ 16851 677
= 27736 27807
imp 27808 89
all 27809
imp 27810 89
+ 27807 1
= 27812 5
imp 27813 89
all 27814
imp 27815 89
imp 27816 27750
imp 27811 27817
+ 682 424
spec 27767 27819 27769
spec 27818 27794 27820
= 27768 27819
= 27718 1
imp 27823 27750
spec 125 27768 3286
spec 27824 27819 27825
= 1 27797
addS 682 127
law 27828
refl 27819
law 27830
subst 27827 27819 27768 27829 27831
mp 27822 27826 27832
mp 27806 27821 27833
= 18821 16404
imp 27835 89
all 27836
imp 27837 89
+ 16851 1
= 27839 16851
imp 27840 89
all 27841
imp 27842 89
+ 16851 5
= 27812 27844
imp 27845 89
all 27846
imp 27847 89
imp 18761 27848
imp 27843 27849
+ 27753 1
= 27851 27753
imp 27852 89
all 27853
imp 27854 89
+ 27753 17
+ 27856 1
+ 27753 5
= 27857 27858
imp 27859 89
all 27860
imp 27861 89
imp 123 27862
imp 27855 27863
all 27864
+ 25696 1
= 27866 127
imp 27867 89
all 27868
imp 27869 89
+ 25696 17
+ 27871 1
= 27872 150
imp 27873 89
all 27874
imp 27875 89
imp 123 27876
imp 27870 27877
all 27878
all 27879
spec 159 682 3286
spec 27880 682 27881
spec 27865 424 27882
spec 27850 675 27883
spec 107 682 3286
mp 27838 27884 27885
mp 681 27886 3286
mp 27802 27834 27887
mp 27781 27796 27888
+ 1982 1
= 27890 27552
imp 27891 89
all 27892
imp 27893 89
= 27773 1982
imp 27895 89
all 27896
imp 27897 89
= 27787 18833
imp 27899 89
all 27900
imp 27901 89
= 18834 5
imp 27903 89
all 27904
imp 27905 89
imp 27906 27791
imp 27902 27907
+ 27753 2058
+ 27909 1
= 27910 17
imp 27911 89
all 27912
imp 27913 89
= 27910 5
imp 27915 89
all 27916
imp 27917 89
imp 123 27918
imp 27914 27919
all 27920
spec 140 27794 3286
spec 27921 685 27922
spec 27908 686 27923
* 677 183
+ 27925 1
= 27926 1982
imp 27927 89
all 27928
imp 27929 89
= 27773 27925
imp 27931 89
all 27932
imp 27933 89
* 903 424
= 27787 27935
imp 27936 89
all 27937
imp 27938 89
+ 27935 1
= 27940 5
imp 27941 89
all 27942
imp 27943 89
imp 27944 27791
imp 27939 27945
* 675 6
spec 27921 27947 27922
spec 27946 685 27948
= 27794 27947
= 27772 1
imp 27951 27791
spec 125 27794 3286
spec 27952 27947 27953
= 1 27925
mulS 675 5
law 27956
refl 27947
law 27958
subst 27955 27947 27794 27957 27959
mp 27950 27954 27960
mp 27934 27949 27961
= 27940 2541
imp 27963 89
all 27964
imp 27965 89
imp 5580 27966
imp 16850 27967
= 6601 2058
imp 27969 89
all 27970
imp 27971 89
= 19771 4157
imp 27973 89
all 27974
imp 27975 89
imp 123 27976
imp 27972 27977
all 27978
= 25596 127
imp 27980 89
all 27981
imp 27982 89
* 2626 17
+ 27984 1
= 27985 163
imp 27986 89
all 27987
imp 27988 89
imp 123 27989
imp 27983 27990
all 27991
all 27992
spec 172 675 3286
spec 27993 675 27994
spec 27979 6 27995
spec 27968 1 27996
mp 16846 27997 16889
mp 201 27998 3286
mp 27930 27962 27999
mp 27898 27924 28000
= 686 686
spec 27892 17 3286
mp 28002 28003 27658
intro 28004
mp 27894 28001 28005
mp 27777 27889 28006
mp 27733 27771 28007
= 686 683
= 27552 1
imp 28010 27746
spec 125 686 3286
spec 28011 683 28012
= 1 27537
refl 683
law 28015
subst 28014 683 490 3286 28016
subst 28010 490 683 28017 3286
mp 28009 28013 28018
mp 27729 28008 28019
mp 27723 27724 28020
intro 28021
mp 201 28022 20785
intro 28023
dne 28024
intro 28025
intro 28026
intro 28027
gen 28028
gen 28029
gen 28030
gen 28031
gen 28032
gen 28033
mp 696 27717 28034
intro 28035
+ 5 283
= 28037 142
spec 14942 283 3286
* 5 546
+ 17 28040
= 28041 1
spec 8283 283 8284
subst 28042 284 142 27502 28043
mp 28038 28039 28044
intro 28045
mp 14944 3286 28046
intro 28047
gen 28048
mp 287 27497 28049
intro 28050
dne 28051
intro 28052
gen 28053
gen 28054
gen 28055
gen 28056
mp 674 28036 28057
intro 28058
s 23834
* 28060 1
* 8936 17
s 28062
= 28061 28063
imp 28064 89
all 28065
imp 28066 89
imp 1000 28067
all 28068
imp 28069 89
all 28070
imp 219 494
imp 370 28072
all 28073
* 6 292
s 28075
* 28076 1
* 25219 17
s 28078
= 28077 28079
imp 28080 89
all 28081
imp 28082 89
imp 541 28083
all 28084
imp 28085 89
all 28086
imp 28087 89
imp 28074 28088
imp 485 28089
spec 560 17 3286
spec 28090 5 28091
mp 611 28092 3286
mp 618 28093 3286
+ 26800 127
= 5 28095
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
imp 27360 28100
imp 28101 89
imp 813 26475
imp 797 28103
all 28104
all 28105
imp 28106 89
imp 28102 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
s 27499
* 545 490
+ 28114 17
* 28113 28115
+ 490 28116
= 28117 580
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
imp 578 28122
imp 28123 89
* 26822 127
s 28125
* 26821 636
+ 28127 142
* 28126 28128
+ 636 28129
= 28130 638
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 635 28135
imp 28136 89
imp 645 28137
imp 629 28138
all 28139
all 28140
imp 28141 89
imp 28124 28142
imp 28143 89
s 443
* 277 142
+ 28146 5
* 28145 28147
+ 142 28148
spec 28110 28149 3286
= 25 545
imp 28151 89
all 28152
imp 28153 89
spec 18930 277 18931
= 143 545
imp 28156 89
all 28157
imp 28158 89
imp 22859 136
imp 23761 28160
spec 22806 127 22807
spec 28161 277 28162
mp 14862 28163 3286
+ 25108 1
= 28165 545
imp 28166 89
all 28167
imp 28168 89
= 143 25108
imp 28170 89
all 28171
imp 28172 89
* 51 490
= 9777 28174
imp 28175 89
all 28176
imp 28177 89
+ 28174 1
= 28179 5
imp 28180 89
all 28181
imp 28182 89
imp 28183 22859
imp 28178 28184
= 9789 17
imp 28186 89
all 28187
imp 28188 89
imp 123 12246
imp 28189 28190
all 28191
spec 140 127 3286
spec 28192 8267 28193
spec 28185 277 28194
= 127 8267
spec 24192 8267 24193
= 1 25108
spec 56 127 3286
refl 8267
law 28200
subst 28198 8267 127 28199 28201
mp 28196 28197 28202
mp 28173 28195 28203
= 28179 682
imp 28205 89
all 28206
imp 28207 89
imp 22859 28208
imp 21144 28209
= 257 677
imp 28211 89
all 28212
imp 28213 89
+ 7451 1
= 28215 1982
imp 28216 89
all 28217
imp 28218 89
imp 123 28219
imp 28214 28220
all 28221
= 28215 163
imp 28223 89
all 28224
imp 28225 89
imp 123 28226
imp 611 28227
all 28228
all 28229
spec 172 51 3286
spec 28230 183 28231
spec 28222 127 28232
spec 28210 127 28233
spec 361 17 3286
mp 21140 28234 28235
spec 107 127 3286
mp 19160 28236 28237
mp 28169 28204 28238
mp 28159 28164 28239
mp 28154 28155 28240
mp 578 3286 28241
* 1 28147
+ 28243 142
* 28244 278
+ 28245 5
= 28149 28246
spec 28119 28244 3286
s 588
* 28249 28115
+ 490 28250
* 1 28115
+ 28252 490
* 28253 546
+ 28254 17
= 28251 28255
s 27361
* 8935 292
+ 28258 5
* 28257 28259
+ 292 28260
* 1 28259
+ 28262 292
* 28263 8936
+ 28264 5
= 28261 28265
all 28266
s 27384
* 26821 17
+ 28269 5
* 28268 28270
+ 17 28271
* 1 28270
+ 28273 17
* 28274 26822
+ 28275 5
= 28272 28276
all 28277
all 28278
spec 573 277 3286
spec 28279 142 28280
spec 28267 5 28281
spec 28256 1 28282
mp 28247 28248 28283
intro 28284
mp 28121 28242 28285
intro 28286
mp 28124 3286 28287
= 27439 28129
imp 28289 89
all 28290
imp 28291 89
* 26023 1
= 28293 5
imp 28294 89
all 28295
imp 28296 89
+ 804 5
= 28298 26060
imp 28299 89
all 28300
imp 28301 89
imp 28302 89
imp 26059 28303
imp 28304 89
imp 28297 28305
imp 26067 28306
+ 28258 127
* 28063 28308
= 184 26069
imp 28310 89
all 28311
imp 28312 89
+ 26074 17
= 837 28314
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
imp 28313 28319
imp 28320 89
* 26069 1
= 28322 5
imp 28323 89
all 28324
imp 28325 89
+ 837 5
= 28327 28314
imp 28328 89
all 28329
imp 28330 89
imp 28331 89
imp 28313 28332
imp 28333 89
imp 28326 28334
imp 28321 28335
all 28336
= 184 26578
imp 28338 89
all 28339
imp 28340 89
+ 26583 17
= 2363 28342
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
imp 28341 28347
imp 28348 89
* 26578 1
= 28350 5
imp 28351 89
all 28352
imp 28353 89
+ 2363 5
= 28355 28342
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28341 28360
imp 28361 89
imp 28354 28362
imp 28349 28363
all 28364
all 28365
= 2523 580
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
imp 578 28371
imp 28372 89
+ 2523 5
= 28374 580
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
imp 578 28379
imp 28380 89
imp 592 28381
imp 28373 28382
all 28383
all 28384
all 28385
spec 606 292 3286
spec 28386 490 28387
spec 28366 5 28388
spec 28337 1 28389
spec 28307 28309 28390
mp 645 28391 3286
= 27439 28126
imp 28393 89
all 28394
imp 28395 89
* 903 636
s 28397
* 28398 142
s 28399
= 28293 28400
imp 28401 89
all 28402
imp 28403 89
* 28400 5
= 28293 28405
imp 28406 89
all 28407
imp 28408 89
imp 28404 28409
= 28322 17
imp 28411 89
all 28412
imp 28413 89
= 28322 69
imp 28415 89
all 28416
imp 28417 89
imp 28414 28418
all 28419
spec 390 28060 3286
spec 28420 28063 28421
spec 28410 28308 28422
* 6 636
s 28424
* 28425 1
= 28426 28400
imp 28427 89
all 28428
imp 28429 89
imp 11071 28430
spec 28431 5 3286
mp 629 28432 3286
mp 28396 28423 28433
mp 28292 28392 28434
intro 28435
intro 28436
gen 28437
gen 28438
mp 28141 28288 28439
intro 28440
mp 28144 28150 28441
intro 28442
mp 28112 3286 28443
intro 28444
gen 28445
mp 28071 28094 28446
intro 28447
dne 28448
intro 28449
intro 28450
intro 28451
gen 28452
gen 28453
gen 28454
gen 28455
mp 669 28059 28456
intro 28457
mp 578 3286 3286
intro 28459
intro 28460
mp 586 3286 28461
intro 28462
dne 28463
mp 578 3286 28464
mp 584 3286 3286
intro 28466
intro 28467
mp 586 3286 28468
intro 28469
dne 28470
= 22874 28095
imp 28472 89
all 28473
imp 28474 89
= 27361 17
imp 28476 89
all 28477
+ 26827 142
= 9542 28479
imp 28480 89
all 28481
imp 28482 89
* 8 8936
+ 28484 127
= 22874 28485
spec 28481 8 3286
* 18 26822
+ 28488 142
= 8262 28489
* 5 8936
+ 28491 127
subst 6121 292 28492 3286 6401
* 17 26822
+ 28494 142
+ 28495 1
= 28496 28489
* 26822 5
= 1 28498
refl 27361
law 28500
subst 28499 27361 17 3286 28501
subst 1028 17 27361 28502 10630
+ 28495 28498
= 28504 1
* 1 5887
* 5 5887
+ 23197 127
+ 28507 28508
+ 5 28509
+ 5516 28510
+ 28506 28511
+ 1 28512
= 1 28489
= 28489 1
+ 28507 23197
+ 5 28516
+ 5516 28517
+ 28506 28518
+ 1 28519
+ 28520 127
* 5 6432
* 17 6432
+ 28523 15666
+ 17 28524
+ 15789 28525
+ 28522 28526
+ 5 28527
+ 28528 142
= 28529 1
+ 28519 127
+ 1 28531
+ 28527 142
+ 5 28533
= 28534 8
= 28533 1
+ 28518 127
+ 28506 28537
+ 28526 142
+ 28522 28539
+ 28522 1
= 28540 28541
= 28539 1
+ 28517 127
+ 5516 28544
+ 28525 142
+ 15789 28546
= 28547 23156
= 28546 1
+ 28516 127
+ 5 28550
+ 28524 142
+ 17 28552
= 28553 25
+ 28524 1
+ 28523 23202
= 28555 28556
* 127 6497
+ 28558 5
+ 28559 1
+ 28558 8
= 28560 28561
all 28562
spec 23 28507 3286
spec 28563 23197 28564
spec 28557 127 28565
refl 28551
law 28567
subst 28554 28550 28509 28566 28568
+ 28525 1
+ 17 28555
= 28570 28571
spec 20678 28516 20679
spec 28572 127 28573
subst 28549 28551 28510 28569 28574
refl 28545
law 28576
subst 28548 28544 28510 28575 28577
+ 28526 1
+ 15789 28570
= 28579 28580
+ 15791 5
+ 28582 1
+ 15791 8
= 28583 28584
all 28585
spec 23 5516 3286
spec 28586 28517 28587
spec 28581 127 28588
subst 28543 28545 28511 28578 28589
refl 28538
law 28591
subst 28542 28537 28511 28590 28592
+ 28527 1
+ 28522 28579
= 28594 28595
* 17 6497
+ 28597 5
+ 28598 1
+ 28597 8
= 28599 28600
all 28601
spec 23 28506 3286
spec 28602 28518 28603
spec 28596 127 28604
subst 28536 28538 28512 28593 28605
refl 28532
law 28607
subst 28535 28531 28512 28606 28608
+ 28528 1
+ 5 28594
= 28610 28611
spec 22 28519 10133
spec 28612 127 28613
subst 28530 28532 28513 28609 28614
= 28489 10090
= 28488 1
+ 5887 490
+ 51 28618
* 13 28619
+ 6432 292
+ 51 28621
* 8465 28622
= 28623 1
+ 28506 5516
+ 1 28625
+ 28626 28517
+ 28522 15789
+ 5 28628
+ 28629 28525
= 28630 1
+ 28625 28517
+ 1 28632
+ 28628 28525
+ 5 28634
= 28635 8
+ 28628 1
+ 28522 23156
= 28637 28638
spec 28602 5516 28603
spec 28639 28517 28640
refl 28633
law 28642
subst 28636 28632 28519 28641 28643
+ 28629 1
+ 5 28637
= 28645 28646
spec 22 28625 10133
spec 28647 28517 28648
subst 28631 28633 28520 28644 28649
* 1 28619
* 5 28619
+ 28651 28652
* 5 28622
* 17 28622
+ 28654 28655
= 28656 1
+ 28626 28652
+ 28629 28655
= 28659 28645
= 28655 1
* 5 28618
+ 4273 28662
* 17 28621
+ 14213 28664
= 28665 1
+ 5 28662
+ 17 28664
= 28668 25
+ 6432 1
* 17 28670
+ 28523 70
= 28671 28672
spec 18247 5887 18248
spec 28673 490 28674
refl 28667
law 28676
subst 28669 28662 28516 28675 28677
+ 1 28664
= 28665 28679
refl 28663
law 28681
subst 28680 4273 5 4274 28682
subst 28666 28667 28517 28678 28683
spec 18243 28618 18249
subst 28661 28663 28517 28684 28685
refl 28658
law 28687
subst 28660 28652 28517 28686 28688
+ 1 28655
= 28656 28690
= 28654 1
* 1 28618
+ 52 28693
* 5 28621
+ 4273 28695
= 28696 1
+ 1 28693
+ 5 28695
= 28699 8
* 5 28670
+ 28522 59
= 28701 28702
spec 73 5887 10805
spec 28703 490 28704
refl 28698
law 28706
subst 28700 28693 28625 28705 28707
+ 1 28695
= 28696 28709
refl 28694
law 28711
subst 28710 52 1 4326 28712
subst 28697 28698 28626 28708 28713
spec 10804 28618 10806
subst 28692 28694 28626 28714 28715
refl 28653
law 28717
subst 28691 28651 28626 28716 28718
subst 28657 28658 28627 28689 28719
* 8465 1
+ 59 70
= 28721 28722
spec 80 1 3286
spec 79 5 28724
spec 28723 28619 28725
subst 28624 28653 28627 28720 28726
subst 28624 28627 28520 28650 28727
* 13 8936
* 8465 26822
= 28730 28721
= 26822 1
+ 28618 51
+ 28621 51
= 28734 1
+ 51 490
+ 5887 28736
+ 6432 257
+ 51 28670
= 28738 28739
+ 6497 8
+ 6497 1
+ 5 28742
= 28741 28743
all 28744
spec 34 5887 3286
spec 28745 51 28746
spec 28740 490 28747
+ 5887 9838
+ 292 51
+ 6432 28750
= 28751 28670
spec 22400 51 22401
refl 28749
law 28754
subst 28752 9838 28736 28753 28755
+ 28621 1
+ 6432 9789
= 28757 28758
+ 6497 5
+ 28760 1
= 28761 28741
all 28762
spec 23 5887 3286
spec 28763 490 28764
spec 28759 51 28765
subst 28735 28749 28737 28756 28766
subst 28735 28737 28619 28748 28767
s 28618
= 1 28734
+ 28618 0
s 28771
+ 28621 0
s 28773
= 28774 208
add0 28618
law 28776
refl 28772
law 28778
subst 28775 28771 28618 28777 28779
addS 28618 0
law 28781
subst 28735 28772 28769 28780 28782
refl 28733
law 28784
subst 28770 28733 28769 28783 28785
= 26822 208
= 26821 1
* 9824 490
* 28736 292
= 28790 1
+ 490 5887
spec 22400 5887 22401
+ 28174 5887
* 51 292
+ 28795 6432
+ 1 6432
= 28796 28797
spec 56 490 3286
refl 28794
law 28800
subst 28798 28174 490 28799 28801
* 28736 1
+ 55 1238
= 28803 28804
spec 4873 142 4874
spec 28805 490 28806
subst 28791 28794 28792 28802 28807
subst 28791 28792 28618 28793 28808
= 26821 6465
= 677 1
= 1 9838
= 9838 1
= 9294 208
add0 142
law 28815
refl 19714
law 28817
subst 28814 19713 142 28816 28818
addS 142 0
law 28820
subst 28813 19714 675 28819 28821
refl 9836
law 28823
subst 28812 9836 675 28822 28824
subst 28811 9836 9824 9841 28825
refl 8935
law 28827
subst 28810 675 9824 28826 28828
subst 28788 28789 28618 28809 28829
refl 8936
law 28831
subst 28787 8935 28618 28830 28832
subst 28732 28769 28733 28786 28833
subst 28732 28733 28619 28768 28834
refl 28729
law 28836
subst 28731 8936 28619 28835 28837
= 28488 26827
refl 28484
law 28840
subst 28839 8 13 10892 28841
subst 28617 28729 28620 28838 28842
subst 28617 28620 28520 28728 28843
refl 28485
law 28845
subst 28616 28484 28520 28844 28846
subst 28515 28521 28513 28615 28847
subst 28514 28485 28513 28848 28846
+ 28510 28626
+ 15666 142
+ 28523 28851
+ 17 28852
+ 28853 28629
= 28854 1
+ 5516 28509
+ 28506 28856
+ 1 28857
+ 5 28858
+ 15789 28852
+ 28522 28860
+ 5 28861
+ 17 28862
= 28863 1
+ 5 28857
+ 1 28865
+ 17 28861
+ 5 28867
= 28868 8
= 28867 1
+ 5 28856
+ 28506 28871
+ 17 28860
+ 28522 28873
= 28874 28541
+ 17 23156
+ 15789 25
= 28876 28877
spec 10771 5516 10772
spec 28878 28509 28879
refl 28872
law 28881
subst 28875 28871 28511 28880 28882
+ 17 28541
+ 28522 25
= 28884 28885
spec 10771 28506 10772
spec 28886 28856 28887
subst 28870 28872 28512 28883 28888
refl 28866
law 28890
subst 28869 28865 28512 28889 28891
spec 32 28857 10773
subst 28864 28866 28513 28892 28893
+ 28509 28626
+ 5 28895
+ 28852 28629
+ 17 28897
= 28898 25
= 28897 1
+ 5516 28508
+ 28506 28901
+ 1 28902
+ 28507 28903
+ 15789 28851
+ 28522 28905
+ 5 28906
+ 28523 28907
= 28908 1
+ 28507 28902
+ 1 28910
+ 28523 28906
+ 5 28912
= 28913 8
= 28912 1
+ 28507 28901
+ 28506 28916
+ 28523 28905
+ 28522 28918
= 28919 28541
+ 28523 23156
+ 28523 1
+ 15789 28922
= 28921 28923
+ 28558 1
+ 5 28925
= 28561 28926
all 28927
spec 34 28507 3286
spec 28928 5516 28929
spec 28924 28508 28930
refl 28917
law 28932
subst 28920 28916 28856 28931 28933
+ 28523 28541
+ 28522 28922
= 28935 28936
spec 28928 28506 28929
spec 28937 28901 28938
subst 28915 28917 28857 28934 28939
refl 28911
law 28941
subst 28914 28910 28857 28940 28942
+ 28523 8
+ 5 28922
= 28944 28945
spec 28928 1 28929
spec 28946 28902 28947
subst 28909 28911 28858 28943 28948
+ 28508 28626
+ 28507 28950
+ 28851 28629
+ 28523 28952
= 28953 28922
= 28952 1
+ 28506 23154
+ 1 28956
+ 23197 28957
+ 15789 142
+ 28522 28959
+ 5 28960
+ 15666 28961
= 28962 1
+ 23197 28956
+ 1 28964
+ 15666 28960
+ 5 28966
= 28967 8
= 28966 1
+ 23197 23154
+ 28506 28970
+ 15666 28959
+ 28522 28972
= 28973 28541
+ 15666 23156
+ 15789 23202
= 28975 28976
+ 5254 8
+ 5254 1
+ 5 28979
= 28978 28980
all 28981
spec 34 23197 3286
spec 28982 5516 28983
spec 28977 127 28984
refl 28971
law 28986
subst 28974 28970 28901 28985 28987
+ 15666 28541
+ 28522 23202
= 28989 28990
spec 28982 28506 28983
spec 28991 23154 28992
subst 28969 28971 28902 28988 28993
refl 28965
law 28995
subst 28968 28964 28902 28994 28996
+ 15666 8
+ 5 23202
= 28998 28999
spec 28982 1 28983
spec 29000 28956 29001
subst 28963 28965 28903 28997 29002
+ 127 28626
+ 23197 29004
+ 142 28629
+ 15666 29006
= 29007 23202
= 29006 1
+ 127 28625
+ 1 29010
+ 142 28628
+ 5 29012
= 29013 8
= 29012 1
+ 28506 23162
+ 28522 23164
= 29017 28541
refl 29016
law 29019
subst 29018 23162 23154 23167 29020
+ 142 28541
+ 28522 143
= 29022 29023
spec 10103 28506 10104
spec 29024 5516 29025
subst 29015 29016 28956 29021 29026
refl 29011
law 29028
subst 29014 29010 28956 29027 29029
spec 10103 1 10104
spec 9831 28625 29031
subst 29009 29011 28957 29030 29032
refl 29005
law 29034
subst 29008 29004 28957 29033 29035
+ 28851 1
+ 15666 143
= 29037 29038
+ 5254 5
+ 29040 1
= 29041 28978
all 29042
spec 23 23197 3286
spec 29043 127 29044
spec 29039 28626 29045
subst 28955 29005 28958 29036 29046
subst 28955 28958 28903 29003 29047
refl 28951
law 29049
subst 28954 28950 28903 29048 29050
+ 28852 1
+ 28523 29037
= 29052 29053
spec 28563 28508 28564
spec 29054 28626 29055
subst 28900 28951 28904 29051 29056
subst 28900 28904 28858 28949 29057
refl 28896
law 29059
subst 28899 28895 28858 29058 29060
+ 28853 1
+ 17 29052
= 29062 29063
spec 20678 28509 20679
spec 29064 28626 29065
subst 28855 28896 28859 29061 29066
subst 28855 28859 28513 28894 29067
+ 28510 27361
+ 28853 28498
= 29070 29062
= 28498 1
* 28619 1
* 28622 5
= 29074 1
* 28618 1
+ 55 29076
* 28621 5
+ 258 29078
= 29079 1
+ 1 29076
+ 5 29078
= 29082 8
= 29078 1
+ 7185 1238
* 6432 5
+ 29086 1393
= 29087 1
+ 28506 1238
+ 28522 1393
= 29090 28541
refl 29089
law 29092
subst 29091 1238 5516 7221 29093
= 29087 24329
= 29086 1
* 142 5516
* 490 15789
= 29098 1
* 5514 490
* 23197 1
* 5 1238
= 29101 29102
spec 85 142 14761
spec 29103 490 29104
* 1151 490
* 1235 292
= 29107 6465
refl 29106
law 29109
subst 29108 1151 5514 5519 29110
= 1 29107
spec 6458 1 6459
spec 7151 490 29113
subst 29112 29106 29097 29114 29110
subst 29099 29106 29100 29111 29115
subst 29099 29100 28506 29105 29116
* 490 1393
= 29118 1238
refl 7186
law 29120
subst 29119 1238 5516 7221 29121
spec 6506 1 6507
subst 29096 7186 29097 29122 29123
subst 29096 29097 28506 29117 29124
refl 29085
law 29126
subst 29095 7185 28506 29125 29127
subst 29088 29089 28625 29094 29128
* 28621 1
+ 6504 1395
= 29130 29131
* 28760 1
+ 6536 59
= 29133 29134
all 29135
spec 80 5887 3286
spec 29136 490 29137
spec 29132 1 29138
subst 29084 29085 28625 29129 29139
refl 29081
law 29141
subst 29083 29076 28625 29140 29142
+ 1 29078
= 29079 29144
refl 29077
law 29146
subst 29145 55 1 17134 29147
subst 29080 29081 28626 29143 29148
* 28622 1
+ 55 29130
= 29150 29151
spec 4873 28618 4874
spec 29152 1 29153
subst 29075 29077 28626 29149 29154
= 28498 64
subst 29156 8936 28619 28835 28501
subst 29072 29073 28626 29155 29157
refl 29069
law 29159
subst 29071 27361 28626 29158 29160
+ 1 28498
= 28504 29162
= 28495 1
= 28495 10090
= 28494 1
= 28494 70
refl 28491
law 29168
subst 29167 8936 28619 28835 29169
subst 29166 28652 28517 28686 29170
refl 28492
law 29172
subst 29165 28491 28517 29171 29173
subst 29164 28544 28510 28575 29174
+ 28492 27361
refl 29176
law 29177
subst 29163 28492 28510 29175 29178
subst 28505 29069 28850 29161 29179
subst 28505 28850 28513 29068 29180
subst 28505 28513 28485 28849 29181
subst 28497 27361 17 28503 29182
subst 28490 28492 292 28493 29183
mp 28486 28487 29184
intro 29185
mp 28483 3286 29186
intro 29187
gen 29188
mp 28478 3286 29189
intro 29190
dne 29191
mp 28475 3286 29192
intro 29193
gen 29194
mp 583 28471 29195
intro 29196
dne 29197
mp 597 28465 29198
intro 29199
intro 29200
intro 29201
gen 29202
gen 29203
gen 29204
gen 29205
gen 29206
mp 607 28458 29207
intro 29208
* 780 1178
+ 127 29210
= 29211 1
* 1 8964
* 17 18993
* 1 29214
+ 17 2270
+ 5 29216
+ 29215 29217
+ 14744 29218
+ 29213 29219
+ 64 29220
* 5 1178
+ 29222 127
* 29223 675
+ 29224 17
= 1 29225
= 29225 1
+ 29215 29216
+ 14744 29228
+ 29213 29229
+ 64 29230
+ 29231 5
* 5 2265
* 127 19042
* 5 29234
+ 127 2908
+ 29235 29236
+ 14657 29237
+ 29233 29238
+ 5943 29239
+ 29240 17
= 29241 1
+ 29230 5
+ 64 29243
+ 29239 17
+ 5943 29245
= 29246 10866
= 29245 1
+ 29229 5
+ 29213 29249
+ 29238 17
+ 29233 29251
+ 29233 1
= 29252 29253
= 29251 1
+ 29228 5
+ 14744 29256
+ 29237 17
+ 14657 29258
+ 14657 1
= 29259 29260
= 29258 1
+ 29216 5
+ 29215 29263
+ 29236 17
+ 29235 29265
+ 29235 1
= 29266 29267
= 29265 1
+ 5 2270
+ 17 29270
+ 127 25
+ 17 128
= 29272 29273
spec 9832 5 9833
spec 29274 2270 29275
+ 17 10907
+ 2908 17
+ 127 29278
= 29279 128
+ 2908 1
+ 1 2908
= 29281 29282
spec 15 2270 3286
spec 29283 5 29284
refl 29277
law 29286
subst 29280 10907 29270 29285 29287
+ 29236 1
+ 127 29281
= 29289 29290
spec 9851 2270 9852
spec 29291 5 29292
subst 29269 29277 29271 29288 29293
subst 29269 29271 29217 29276 29294
refl 29264
law 29296
subst 29268 29263 29217 29295 29297
+ 29237 1
+ 29235 29289
= 29299 29300
* 142 19141
* 17 29302
+ 29303 5
+ 29304 1
+ 29303 8
= 29305 29306
all 29307
spec 23 29215 3286
spec 29308 29216 29309
spec 29301 5 29310
subst 29262 29264 29218 29298 29311
refl 29257
law 29313
subst 29261 29256 29218 29312 29314
+ 29238 1
+ 14657 29299
= 29316 29317
* 17 5887
+ 29319 5
+ 29320 1
+ 29319 8
= 29321 29322
all 29323
spec 23 14744 3286
spec 29324 29228 29325
spec 29318 5 29326
subst 29255 29257 29219 29315 29327
refl 29250
law 29329
subst 29254 29249 29219 29328 29330
+ 29239 1
+ 29233 29316
= 29332 29333
* 17 2911
+ 29335 5
+ 29336 1
+ 29335 8
= 29337 29338
all 29339
spec 23 29213 3286
spec 29340 29229 29341
spec 29334 5 29342
subst 29248 29250 29220 29331 29343
refl 29244
law 29345
subst 29247 29243 29220 29344 29346
+ 29240 1
+ 5943 29332
= 29348 29349
spec 10910 29230 10911
spec 29350 5 29351
subst 29242 29244 29221 29347 29352
= 29225 42
= 29224 1
+ 14744 17
+ 64 29356
* 29357 9771
+ 14657 127
+ 5943 29359
* 29360 9824
= 29361 1
+ 64 29213
+ 29363 29229
+ 5943 29233
+ 29365 1
+ 5943 29253
= 29366 29367
spec 10910 29213 10911
spec 29368 29229 29369
* 64 9771
* 29356 9771
+ 29371 29372
* 5943 9824
* 29359 9824
+ 29374 29375
= 29376 1
+ 29363 29372
+ 29365 29375
= 29379 29366
= 29375 1
+ 14744 29215
+ 29382 29216
+ 14657 29235
+ 29384 1
+ 14657 29267
= 29385 29386
spec 29324 29215 29325
spec 29387 29216 29388
* 14744 9771
* 17 9771
+ 29390 29391
* 14657 9824
* 127 9824
+ 29393 29394
= 29395 1
+ 29382 29391
+ 29384 29394
= 29398 29385
= 29394 1
+ 14213 2270
+ 4339 2908
= 29402 29282
refl 29401
law 29404
subst 29403 14213 17 14214 29405
* 127 257
+ 4339 379
= 29407 29408
= 10332 10337
all 29410
spec 74 17 3286
spec 29411 51 29412
spec 29409 127 29413
subst 29400 29401 29216 29406 29414
refl 29397
law 29416
subst 29399 29391 29216 29415 29417
+ 1 29394
= 29395 29419
= 29393 1
* 14744 51
* 14744 127
+ 29422 29423
* 14657 51
* 14657 142
+ 29425 29426
= 29427 1
+ 14744 29423
+ 14657 29426
= 29430 29260
= 29426 1
* 2270 127
* 1 29433
* 2908 142
* 5 29435
= 29436 59
spec 14813 127 14814
refl 29434
law 29439
subst 29437 29433 29214 29438 29440
* 14657 1
* 5 14811
= 29442 29443
spec 85 2270 14761
spec 29444 127 29445
subst 29432 29434 29215 29441 29446
refl 29429
law 29448
subst 29431 29423 29215 29447 29449
+ 1 29426
= 29427 29451
spec 53 14744 3286
refl 29424
law 29454
subst 29452 29422 14744 29453 29455
subst 29428 29429 29382 29450 29456
* 14657 257
+ 29425 29442
= 29458 29459
* 29319 8
* 29319 5
* 29319 1
+ 29462 29463
= 29461 29464
all 29465
spec 74 14744 3286
spec 29466 51 29467
spec 29460 127 29468
subst 29421 29424 29382 29457 29469
refl 29392
law 29471
subst 29420 29390 29382 29470 29472
subst 29396 29397 29383 29418 29473
* 29359 1
+ 29442 379
= 29475 29476
* 29320 1
+ 29463 59
= 29478 29479
all 29480
spec 80 14744 3286
spec 29481 17 29482
spec 29477 9771 29483
subst 29381 29392 29383 29474 29484
subst 29381 29383 29229 29389 29485
refl 29378
law 29487
subst 29380 29372 29229 29486 29488
+ 1 29375
= 29376 29490
= 29374 1
* 64 51
* 64 127
+ 29493 29494
* 5943 51
* 5943 142
+ 29496 29497
= 29498 1
+ 64 29494
+ 5943 29497
= 29501 10866
* 5943 1
* 5 70
= 29503 29504
spec 85 5 14761
spec 29505 127 29506
refl 29500
law 29508
subst 29502 29494 29213 29507 29509
+ 1 29497
= 29498 29511
spec 53 64 3286
refl 29495
law 29514
subst 29512 29493 64 29513 29515
subst 29499 29500 29363 29510 29516
* 5943 257
+ 29496 29503
= 29518 29519
* 2270 8
* 2270 5
+ 29522 14783
= 29521 29523
all 29524
spec 74 64 3286
spec 29525 51 29526
spec 29520 127 29527
subst 29492 29495 29363 29517 29528
refl 29373
law 29530
subst 29491 29371 29363 29529 29531
subst 29377 29378 29364 29489 29532
* 29360 1
+ 29503 29475
= 29534 29535
* 10907 1
+ 14783 59
= 29537 29538
all 29539
spec 80 64 3286
spec 29540 29356 29541
spec 29536 9771 29542
subst 29362 29373 29364 29533 29543
subst 29362 29364 29231 29370 29544
* 29357 424
* 29360 675
= 29547 29534
refl 29546
law 29549
subst 29548 424 9771 19727 29550
* 1 675
= 29224 29552
= 29223 1
+ 64 14744
+ 29555 17
+ 5943 14657
+ 29557 1
+ 5943 29260
= 29558 29559
spec 10910 14744 10911
spec 29560 17 29561
= 29223 8262
= 29222 1
* 1 29270
* 5 25
+ 5943 59
= 29566 29567
spec 73 5 10805
spec 29568 2270 29569
= 29222 59
= 1178 1
= 1178 42
refl 563
law 29574
subst 29573 474 2270 14753 29575
subst 29572 10907 29270 29285 29576
refl 566
law 29578
subst 29571 563 29270 29577 29579
subst 29564 29565 29555 29570 29580
refl 567
law 29582
subst 29563 566 29555 29581 29583
subst 29554 29556 29357 29562 29584
refl 568
law 29586
subst 29553 567 29357 29585 29587
subst 29355 29546 29358 29551 29588
subst 29355 29358 29231 29545 29589
refl 569
law 29591
subst 29354 568 29231 29590 29592
subst 29227 29232 29221 29353 29593
subst 29226 569 29221 29594 29592
+ 29215 29270
+ 14744 29596
+ 29213 29597
+ 64 29598
+ 17 29599
+ 17 2908
+ 29235 29601
+ 14657 29602
+ 29233 29603
+ 5943 29604
+ 127 29605
= 29606 1
+ 17 29598
+ 64 29608
+ 127 29604
+ 5943 29610
= 29611 10866
= 29610 1
+ 17 29597
+ 29213 29614
+ 127 29603
+ 29233 29616
= 29617 29253
= 29616 1
+ 17 29596
+ 14744 29620
+ 127 29602
+ 14657 29622
= 29623 29260
= 29622 1
+ 29215 29271
+ 127 29601
+ 29235 29627
= 29628 29267
refl 29626
law 29630
subst 29629 29271 29217 29276 29631
+ 127 29267
+ 29235 128
= 29633 29634
spec 9832 29215 9833
spec 29635 29270 29636
subst 29625 29626 29218 29632 29637
refl 29621
law 29639
subst 29624 29620 29218 29638 29640
+ 127 29260
+ 14657 128
= 29642 29643
spec 9832 14744 9833
spec 29644 29596 29645
subst 29619 29621 29219 29641 29646
refl 29615
law 29648
subst 29618 29614 29219 29647 29649
+ 127 29253
+ 29233 128
= 29651 29652
spec 9832 29213 9833
spec 29653 29597 29654
subst 29613 29615 29220 29650 29655
refl 29609
law 29657
subst 29612 29608 29220 29656 29658
+ 127 10866
+ 5943 128
= 29660 29661
spec 9832 64 9833
spec 29662 29598 29663
subst 29607 29609 29221 29659 29664
= 29211 128
= 29210 1
+ 1 8246
+ 51 29668
* 29669 29270
+ 5 14391
+ 51 29671
* 29672 29601
= 29673 1
+ 29213 29382
+ 64 29675
+ 29270 29676
+ 29233 29384
+ 5943 29678
+ 29601 29679
= 29680 1
+ 29215 2270
+ 14744 29682
+ 29213 29683
+ 64 29684
+ 5 29685
+ 29235 2908
+ 14657 29687
+ 29233 29688
+ 5943 29689
+ 17 29690
= 29691 1
+ 5 29684
+ 64 29693
+ 17 29689
+ 5943 29695
= 29696 10866
= 29695 1
+ 5 29683
+ 29213 29699
+ 17 29688
+ 29233 29701
= 29702 29253
= 29701 1
+ 5 29682
+ 14744 29705
+ 17 29687
+ 14657 29707
= 29708 29260
+ 17 29267
+ 29235 25
= 29710 29711
spec 10771 29215 10772
spec 29712 2270 29713
refl 29706
law 29715
subst 29709 29705 29596 29714 29716
+ 17 29260
+ 14657 25
= 29718 29719
spec 10771 14744 10772
spec 29720 29682 29721
subst 29704 29706 29597 29717 29722
refl 29700
law 29724
subst 29703 29699 29597 29723 29725
+ 17 29253
+ 29233 25
= 29727 29728
spec 10771 29213 10772
spec 29729 29683 29730
subst 29698 29700 29598 29726 29731
refl 29694
law 29733
subst 29697 29693 29598 29732 29734
+ 17 10866
= 29736 10905
spec 10771 64 10772
spec 29737 29684 29738
subst 29692 29694 29599 29735 29739
+ 2270 29676
+ 5 29741
+ 2908 29679
+ 17 29743
= 29744 25
= 29743 1
+ 2270 29675
+ 64 29747
+ 2908 29678
+ 5943 29749
= 29750 10866
= 29749 1
+ 2270 29382
+ 29213 29753
+ 2908 29384
+ 29233 29755
= 29756 29253
= 29755 1
+ 2270 29215
+ 14744 29759
+ 2908 29235
+ 14657 29761
= 29762 29260
spec 29283 29215 29284
refl 29760
law 29765
subst 29763 29759 29682 29764 29766
+ 2908 29260
+ 14657 29281
= 29768 29769
+ 5887 8
+ 5887 1
+ 5 29772
= 29771 29773
all 29774
spec 34 2270 3286
spec 29775 14744 29776
spec 29770 29215 29777
subst 29758 29760 29683 29767 29778
refl 29754
law 29780
subst 29757 29753 29683 29779 29781
+ 2908 29253
+ 29233 29281
= 29783 29784
spec 29775 29213 29776
spec 29785 29382 29786
subst 29752 29754 29684 29782 29787
refl 29748
law 29789
subst 29751 29747 29684 29788 29790
+ 2908 10866
+ 5943 29281
= 29792 29793
spec 29775 64 29776
spec 29794 29675 29795
subst 29746 29748 29685 29791 29796
refl 29742
law 29798
subst 29745 29741 29685 29797 29799
+ 29601 1
+ 17 29281
= 29801 29802
spec 20678 2270 20679
spec 29803 29676 29804
subst 29681 29742 29686 29800 29805
subst 29681 29686 29599 29740 29806
* 51 29270
* 29668 29270
+ 29808 29809
* 51 29601
* 29671 29601
+ 29811 29812
= 29813 1
+ 29270 29809
+ 29601 29812
= 29816 29801
= 29812 1
+ 29213 29215
+ 29555 29819
+ 29233 29235
+ 29557 29821
= 29822 1
+ 14744 29819
+ 64 29824
+ 14657 29821
+ 5943 29826
= 29827 10866
+ 14657 29253
+ 29233 29260
= 29829 29830
+ 29319 1
+ 5 29832
= 29322 29833
all 29834
spec 34 14744 3286
spec 29835 29213 29836
spec 29831 29215 29837
refl 29825
law 29839
subst 29828 29824 29675 29838 29840
spec 29560 29819 29561
subst 29823 29825 29676 29841 29842
* 8246 29270
+ 29565 29844
* 5 29601
* 14391 29601
+ 29846 29847
= 29848 1
+ 29555 29844
+ 29557 29847
= 29851 29558
= 29847 1
* 8246 5
* 8246 2270
+ 29854 29855
* 14391 17
* 14391 2908
+ 29857 29858
= 29859 1
+ 29213 29855
+ 29233 29858
= 29862 29253
= 29858 1
* 127 2270
* 1 29865
* 142 2908
* 5 29867
= 29868 59
= 29867 1
* 474 127
* 1177 142
= 29872 5514
refl 29871
law 29874
subst 29873 474 2270 14753 29875
= 1 29872
* 142 379
= 14731 29878
spec 7152 17 7153
spec 29879 127 29880
subst 29877 29871 29865 29881 29875
subst 29870 29871 29433 29876 29882
subst 29870 29433 29214 29438 29883
refl 29866
law 29885
subst 29869 29865 29214 29884 29886
spec 14760 2270 14762
subst 29864 29866 29215 29887 29888
refl 29861
law 29890
subst 29863 29855 29215 29889 29891
+ 1 29858
= 29859 29893
= 29857 1
* 1 163
* 5 161
= 29897 59
refl 29896
law 29899
subst 29898 163 8964 11868 29900
spec 14760 5 14762
subst 29895 29896 29213 29901 29902
refl 29856
law 29904
subst 29894 29854 29213 29903 29905
subst 29860 29861 29819 29892 29906
* 14391 25
+ 29857 14758
= 29908 29909
* 2260 8
* 2260 5
* 2260 1
+ 29912 29913
= 29911 29914
all 29915
spec 74 8246 3286
spec 29916 5 29917
spec 29910 2270 29918
subst 29853 29856 29819 29907 29919
refl 29850
law 29921
subst 29852 29844 29819 29920 29922
+ 1 29847
= 29848 29924
refl 29845
law 29926
subst 29925 29565 29555 29570 29927
subst 29849 29850 29820 29923 29928
* 29671 1
+ 59 14758
= 29930 29931
spec 79 8246 28724
spec 29932 29270 29933
subst 29818 29845 29820 29929 29934
subst 29818 29820 29676 29843 29935
refl 29815
law 29937
subst 29817 29809 29676 29936 29938
+ 1 29812
= 29813 29940
= 29811 1
* 51 2270
+ 258 29943
* 51 2908
+ 7451 29945
= 29946 1
+ 5 29943
+ 17 29945
= 29949 25
spec 56 2270 3286
refl 29948
law 29952
subst 29950 29943 2270 29951 29953
+ 1 29945
= 29946 29955
refl 29944
law 29957
subst 29956 258 5 9043 29958
subst 29947 29948 29270 29954 29959
* 51 25
+ 7451 55
= 29961 29962
spec 4853 5 4854
spec 29963 2270 29964
subst 29942 29944 29270 29960 29965
refl 29810
law 29967
subst 29941 29808 29270 29966 29968
subst 29814 29815 29677 29939 29969
* 29672 1
+ 55 29930
= 29971 29972
spec 4873 29668 4874
spec 29973 29270 29974
subst 29674 29810 29677 29970 29975
subst 29674 29677 29599 29807 29976
* 29669 563
* 29672 1178
= 29979 29971
refl 29978
law 29981
subst 29980 563 29270 29577 29982
* 1 1178
= 29210 29984
= 780 1
+ 29668 51
+ 29671 51
= 29988 1
+ 51 8246
+ 1 29990
spec 10120 8246 10122
+ 8246 51
+ 1 29993
+ 14391 51
+ 5 29995
= 29996 8
+ 14391 1
+ 1 14391
= 29998 29999
spec 15 8246 3286
spec 30000 51 30001
refl 29994
law 30003
subst 29997 29993 29990 30002 30004
+ 29671 1
+ 5 29998
= 30006 30007
spec 22 8246 10133
spec 30008 51 30009
subst 29989 29994 29991 30005 30010
subst 29989 29991 29669 29992 30011
s 29668
= 1 29988
+ 29668 0
s 30015
+ 29671 0
s 30017
= 30018 208
add0 29668
law 30020
refl 30016
law 30022
subst 30019 30015 29668 30021 30023
addS 29668 0
law 30025
subst 29989 30016 30013 30024 30026
refl 29987
law 30028
subst 30014 29987 30013 30027 30029
= 780 208
= 682 1
* 9771 1
* 9824 5
= 30034 1
+ 55 379
+ 258 1149
= 30037 1
+ 1 379
+ 5 1149
= 30040 8
refl 30039
law 30042
subst 30041 379 8246 14767 30043
+ 1 1149
= 30037 30045
refl 30036
law 30047
subst 30046 55 1 17134 30048
subst 30038 30039 29668 30044 30049
spec 19705 1 19706
subst 30035 30036 29668 30050 30051
= 682 64
refl 429
law 30054
subst 30053 424 9771 19727 30055
subst 30032 30033 29668 30052 30056
refl 562
law 30058
subst 30031 429 29668 30057 30059
subst 29986 30013 29987 30030 30060
subst 29986 29987 29669 30012 30061
refl 564
law 30063
subst 29985 562 29669 30062 30064
subst 29667 29978 29670 29983 30065
subst 29667 29670 29599 29977 30066
refl 565
law 30068
subst 29666 564 29599 30067 30069
subst 29212 29600 29221 29665 30070
subst 29212 29221 569 29595 30071
gen 30072
gen 30073
gen 30074
gen 30075
mp 574 29209 30076
intro 30077
imp 541 28067
all 30079
imp 30080 89
all 30081
imp 30082 89
imp 219 30083
all 30084
spec 30084 1 3286
mp 107 30086 17199
intro 30087
imp 428 28067
all 30089
imp 30090 89
all 30091
imp 30092 89
imp 249 30093
imp 30084 30094
all 30095
imp 5566 552
all 30097
imp 30098 89
all 30099
imp 30100 89
imp 112 30101
ind 30084
s 8968
* 30104 1
* 278 0
s 30106
= 30105 30107
imp 30108 89
all 30109
imp 30110 89
imp 5566 30111
all 30112
spec 30099 0 3286
mp 30113 30114 5593
intro 30115
intro 30116
mp 30102 30103 30117
spec 27321 5 27322
mp 117 30119 12358
mp 249 30120 3286
mp 219 3286 30121
* 26822 17
s 30123
= 28077 30124
imp 30125 89
all 30126
imp 30127 89
imp 14957 30128
all 30129
imp 30130 89
all 30131
imp 30132 89
= 8821 28257
imp 30134 89
all 30135
imp 30136 89
imp 30137 89
all 30138
* 631 5
= 30140 28268
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
imp 1000 30147
imp 19160 30148
imp 26820 30149
imp 1367 30150
imp 23765 1922
imp 370 30152
all 30153
* 799 5
s 28293
= 30155 30156
imp 30157 89
all 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
imp 249 30163
imp 14944 30164
imp 30154 30165
imp 5755 30166
all 30167
imp 489 875
imp 370 30169
all 30170
* 832 5
* 26142 1
s 30173
= 30172 30174
imp 30175 89
all 30176
imp 30177 89
imp 30178 89
all 30179
imp 30180 89
imp 249 30181
imp 501 30182
imp 30171 30183
imp 15073 30184
all 30185
all 30186
spec 522 127 3286
spec 30187 17 30188
spec 30168 17 30189
spec 30151 5 30190
mp 485 30191 3286
mp 497 30192 3286
mp 14846 30193 19195
mp 854 30194 3286
* 28398 17
s 30196
= 28426 30197
imp 30198 89
all 30199
imp 30200 89
imp 24708 30201
all 30202
imp 30203 89
all 30204
imp 30205 89
= 7 903
imp 30207 89
all 30208
imp 30209 89
* 27078 1
* 27109 17
s 30212
= 30211 30213
imp 30214 89
all 30215
imp 30216 89
imp 30210 30217
all 30218
imp 30219 89
all 30220
imp 30221 89
* 142 30197
+ 30223 17
* 28398 30224
s 30225
= 28426 30226
imp 30227 89
all 30228
imp 30229 89
imp 24708 30230
all 30231
* 17 28257
+ 30233 1
spec 30220 30234 3286
* 832 1
= 30236 5
imp 30237 89
all 30238
imp 30239 89
s 28498
* 28126 30241
* 127 30241
+ 30243 5
* 26822 30244
s 30245
= 1 30226
* 28398 1
s 30248
* 142 30249
+ 30250 1
* 28398 30251
s 30252
* 28400 30249
= 30253 30254
* 27109 1
s 30256
* 5 30257
+ 30258 1
* 27109 30259
s 30260
* 27109 5
s 30262
* 30263 30257
= 30261 30264
all 30265
spec 533 26822 3286
spec 30266 127 30267
spec 30255 5 30268
refl 30246
law 30270
subst 30247 30246 30242 30269 30271
imp 2948 89
* 28400 30197
= 28426 30274
imp 30275 89
all 30276
imp 30277 89
* 27109 490
s 30279
= 30236 30280
imp 30281 89
all 30282
imp 30283 89
* 30280 5
= 30236 30285
imp 30286 89
all 30287
imp 30288 89
imp 30284 30289
= 28350 17
imp 30291 89
all 30292
imp 30293 89
= 28350 69
imp 30295 89
all 30296
imp 30297 89
imp 30294 30298
all 30299
* 208 292
s 30301
spec 390 30302 3286
spec 30300 28126 30303
spec 30290 30241 30304
= 30211 30280
imp 30306 89
all 30307
imp 30308 89
imp 11071 30309
spec 30310 1 3286
spec 224 142 20236
spec 392 142 14958
mp 24708 30313 3286
mp 26278 30312 30314
mp 30273 30315 3286
mp 1186 30311 30316
mp 28430 30305 30317
mp 30278 3286 30318
intro 30319
* 27109 127
s 30321
* 30280 30322
= 30211 30323
imp 30324 89
all 30325
imp 30326 89
subst 1068 1 142 3286 3298
* 903 804
s 30329
* 30330 1
= 30331 5
imp 30332 89
all 30333
imp 30334 89
* 30241 28126
= 1 30274
* 28400 1
* 1 28400
= 30338 30339
spec 66 28126 3286
spec 30340 30241 30341
refl 30242
law 30343
subst 30337 30242 30336 30342 30344
* 26112 1
= 30346 30197
imp 30347 89
all 30348
imp 30349 89
= 30331 30322
imp 30351 89
all 30352
imp 30353 89
* 30322 5
= 30331 30355
imp 30356 89
all 30357
imp 30358 89
imp 30354 30359
* 2058 837
s 30361
* 30362 1
= 30363 17
imp 30364 89
all 30365
imp 30366 89
= 30363 69
imp 30368 89
all 30369
imp 30370 89
imp 30367 30371
all 30372
spec 390 26084 3286
spec 30373 30241 30374
spec 30360 28126 30375
* 26084 17
= 30377 30241
spec 30348 17 3286
mp 30378 30379 3286
intro 30380
mp 30350 30376 30381
subst 30335 30336 30242 30345 30382
subst 30327 142 1 30328 30383
mp 30278 3286 30384
intro 30385
mp 30273 30320 30386
intro 30387
dne 30388
subst 30240 30242 30246 30272 30389
intro 30390
gen 30391
mp 30232 30235 30392
intro 30393
mp 30222 3286 30394
intro 30395
gen 30396
mp 30136 3286 30397
intro 30398
dne 30399
mp 30206 3286 30400
intro 30401
gen 30402
mp 30139 30195 30403
intro 30404
dne 30405
mp 30133 3286 30406
intro 30407
gen 30408
mp 30082 30122 30409
intro 30410
dne 30411
intro 30412
intro 30413
gen 30414
mp 30096 30118 30415
mp 30085 30088 30416
intro 30417
intro 30418
gen 30419
gen 30420
mp 561 30078 30421
intro 30422
* 17 11458
+ 30424 5
* 127 30425
s 30426
= 30427 1
* 5 1696
* 1 30429
+ 6551 5943
+ 30430 30431
+ 51 30432
s 474
* 30434 11458
= 1 30435
= 30435 1
+ 51 5943
* 30438 11460
+ 51 2270
* 30440 11886
= 30441 1
+ 30430 5943
+ 11460 30443
* 5 29214
+ 30445 2270
+ 11886 30446
= 30447 1
+ 6551 30443
+ 51 30449
+ 8964 30446
+ 51 30451
= 30452 257
+ 30445 1
+ 8964 30454
+ 30445 11465
= 30455 30456
+ 2265 8
= 30458 11898
all 30459
spec 34 6551 3286
spec 30460 30430 30461
spec 30457 5943 30462
refl 30450
law 30464
subst 30453 30449 30432 30463 30465
+ 11886 1
= 30467 11792
spec 4763 6551 4764
spec 30468 30443 30469
subst 30448 30450 30433 30466 30470
* 51 11460
* 5943 11460
+ 30472 30473
* 51 11886
* 2270 11886
+ 30475 30476
= 30477 1
+ 11460 30473
+ 11886 30476
= 30480 30467
= 30476 1
+ 5943 30430
= 8238 8269
spec 15 5943 3286
spec 30484 30430 30485
* 5943 6551
+ 29496 30487
* 2270 51
* 2270 8964
+ 30489 30490
= 30491 1
+ 5943 30487
+ 2270 30490
= 30494 8238
= 30490 1
* 1 1696
* 5 30497
* 5 18993
* 17 30499
= 30500 1
* 64 1696
spec 29505 1696 29506
* 59 1696
* 69 18993
* 1 18993
= 30505 30506
refl 30504
law 30508
subst 30507 59 64 6554 30509
= 1 30505
spec 14672 1 14673
spec 84 1696 30512
subst 30511 30504 30498 30513 30509
subst 30501 30504 30502 30510 30514
subst 30501 30502 30430 30503 30515
* 17 6551
* 5 30517
* 127 8964
* 17 30519
= 30520 70
= 30519 1
* 6551 17
spec 14790 17 14791
* 70 17
* 163 127
= 30526 8246
refl 30525
law 30528
subst 30527 70 6551 11472 30529
= 1 30526
spec 14671 17 14801
subst 30531 30525 30517 30532 30529
subst 30522 30525 30523 30530 30533
subst 30522 30523 30497 30524 30534
refl 30518
law 30536
subst 30521 30517 30497 30535 30537
spec 15795 6551 15796
subst 30496 30518 30498 30538 30539
subst 30496 30498 30430 30516 30540
refl 30493
law 30542
subst 30495 30487 30430 30541 30543
+ 1 30490
= 30491 30545
spec 53 5943 3286
refl 30488
law 30548
subst 30546 29496 5943 30547 30549
subst 30492 30493 30483 30544 30550
* 2270 257
+ 30489 14783
= 30552 30553
* 2908 8
+ 14659 14811
= 30555 30556
all 30557
spec 74 5943 3286
spec 30558 51 30559
spec 30554 6551 30560
subst 30482 30488 30483 30551 30561
subst 30482 30483 30443 30486 30562
refl 30479
law 30564
subst 30481 30473 30443 30563 30565
+ 1 30476
= 30477 30567
= 30475 1
* 51 6551
+ 1593 30570
* 51 8964
+ 1593 30572
= 30573 1
+ 51 30570
+ 51 30572
= 30576 257
spec 56 6551 3286
refl 30575
law 30579
subst 30577 30570 6551 30578 30580
+ 1 30572
= 30573 30582
refl 30571
law 30584
subst 30583 1593 51 4837 30585
subst 30574 30575 11460 30581 30586
spec 4849 6551 4855
subst 30569 30571 11460 30587 30588
refl 30474
law 30590
subst 30568 30472 11460 30589 30591
subst 30478 30479 30444 30566 30592
* 30440 1
+ 55 14783
= 30594 30595
spec 4873 5943 4874
spec 30596 11460 30597
subst 30442 30474 30444 30593 30598
subst 30442 30444 30433 30471 30599
* 30438 524
* 30440 11458
= 30602 30594
refl 30601
law 30604
subst 30603 524 11460 11503 30605
* 1 11458
= 30435 30607
= 30434 1
+ 5943 51
spec 30484 51 30485
s 5943
+ 2270 51
= 1 30613
= 30613 1
+ 5943 0
s 30616
+ 2270 0
s 30618
= 30619 208
add0 5943
law 30621
refl 30617
law 30623
subst 30620 30616 5943 30622 30624
addS 5943 0
law 30626
subst 30615 30617 30612 30625 30627
refl 30610
law 30629
subst 30614 30610 30612 30628 30630
= 30434 208
refl 529
law 30633
subst 30632 69 5943 14064 30634
subst 30609 30612 30610 30631 30635
subst 30609 30610 30438 30611 30636
refl 530
law 30638
subst 30608 529 30438 30637 30639
subst 30437 30601 30439 30606 30640
subst 30437 30439 30433 30600 30641
subst 30436 530 30433 30642 30639
+ 30432 51
+ 8964 2270
+ 30445 30645
+ 30646 51
= 30647 1
+ 51 30431
+ 30430 30649
+ 30445 257
+ 51 30454
= 30651 30652
* 17 29234
+ 30654 8
+ 30654 1
+ 5 30656
= 30655 30657
all 30658
spec 34 30430 3286
spec 30659 51 30660
spec 30653 30431 30661
+ 30431 51
+ 30430 30663
+ 30645 51
+ 30445 30665
= 30666 30454
= 30665 1
+ 6551 30438
= 11786 11792
spec 30460 51 30461
spec 30670 5943 30671
+ 6551 30610
+ 8964 30613
= 30674 11465
refl 30673
law 30676
subst 30675 30610 30438 30611 30677
+ 30645 1
+ 8964 8238
= 30679 30680
+ 11793 1
= 30682 30458
all 30683
spec 23 6551 3286
spec 30684 5943 30685
spec 30681 51 30686
subst 30668 30673 30669 30678 30687
subst 30668 30669 30649 30672 30688
refl 30664
law 30690
subst 30667 30663 30649 30689 30691
+ 30646 1
+ 30445 30679
= 30693 30694
+ 30654 5
+ 30696 1
= 30697 30655
all 30698
spec 23 30430 3286
spec 30699 30431 30700
spec 30695 51 30701
subst 30648 30664 30650 30692 30702
subst 30648 30650 30433 30662 30703
s 30432
= 1 30647
+ 30432 0
s 30707
+ 30646 0
s 30709
= 30710 208
add0 30432
law 30712
refl 30708
law 30714
subst 30711 30707 30432 30713 30715
addS 30432 0
law 30717
subst 30648 30708 30705 30716 30718
refl 30644
law 30720
subst 30706 30644 30705 30719 30721
= 30427 208
= 30426 1
* 1 5943
+ 30725 5
+ 1 30726
* 17 30727
* 5 2270
+ 30729 17
+ 5 30730
* 127 30731
= 30732 1
* 17 30726
+ 70 30734
* 127 30730
+ 163 30736
= 30737 1
+ 6551 30734
+ 8964 30736
= 30740 11465
= 30736 1
* 17 30725
+ 30743 69
* 127 30729
+ 30745 474
= 30746 1
+ 30430 69
+ 30445 474
= 30749 30454
refl 30748
law 30751
subst 30750 69 5943 14064 30752
+ 1 474
= 30746 30754
= 30745 1
* 17 5943
* 1 30757
* 5 29865
= 30759 59
= 29865 1
* 5943 17
spec 15795 17 15796
* 69 17
= 29871 8246
refl 30764
law 30766
subst 30765 69 5943 14064 30767
= 1 29871
spec 15805 17 15806
subst 30769 30764 30757 30770 30767
subst 30761 30764 30762 30768 30771
subst 30761 30762 30429 30763 30772
refl 30758
law 30774
subst 30760 30757 30429 30773 30775
* 6551 5943
spec 14790 5943 14791
* 70 5943
* 163 2270
= 30780 14744
refl 30779
law 30782
subst 30781 70 6551 11472 30783
= 1 30780
spec 14671 5943 14801
subst 30785 30779 30743 30786 30783
subst 30756 30779 30777 30784 30787
subst 30756 30777 30758 30778 30788
subst 30756 30758 30430 30776 30789
refl 30744
law 30791
subst 30755 30743 30430 30790 30792
subst 30747 30748 30443 30753 30793
+ 30729 1
* 127 30795
+ 30745 379
= 30796 30797
spec 29411 30725 29412
spec 30798 5 30799
subst 30742 30744 30443 30794 30800
refl 30739
law 30802
subst 30741 30734 30443 30801 30803
+ 1 30736
= 30737 30805
refl 30735
law 30807
subst 30806 70 6551 11472 30808
subst 30738 30739 30449 30804 30809
spec 29411 1 29412
spec 18246 30726 30811
subst 30733 30735 30449 30810 30812
subst 30733 30449 30432 30463 30813
= 30426 379
= 30425 1
+ 30726 1
+ 30730 5
= 30818 1
+ 30725 13
+ 30729 8
+ 5 30795
= 30821 30822
* 17 2908
+ 30824 8
+ 30824 1
+ 5 30826
= 30825 30827
all 30828
spec 34 30725 3286
spec 30829 1 30830
spec 30823 5 30831
+ 30725 8
+ 30729 18
= 30834 30795
refl 30833
law 30836
subst 30835 8 13 10892 30837
+ 30730 1
+ 30729 25
= 30839 30840
+ 30824 5
+ 30842 1
= 30843 30825
all 30844
spec 23 30725 3286
spec 30845 5 30846
spec 30841 1 30847
subst 30819 30833 30820 30838 30848
subst 30819 30820 30727 30832 30849
= 30425 13
= 30424 1
* 5 11460
* 17 11886
= 30854 1
+ 5 30725
spec 8283 30725 8284
* 5 6551
+ 4273 30858
* 17 8964
+ 14213 30860
= 30861 1
+ 5 30858
+ 17 30860
= 30864 25
= 30860 1
* 64 17
spec 29505 17 29506
* 59 17
* 69 127
= 30870 8246
refl 30869
law 30872
subst 30871 59 64 6554 30873
= 1 30870
spec 84 17 30512
subst 30875 30869 30858 30876 30873
subst 30866 30869 30867 30874 30877
subst 30866 30867 30725 30868 30878
refl 30863
law 30880
subst 30865 30858 30725 30879 30881
+ 1 30860
= 30861 30883
refl 30859
law 30885
subst 30884 4273 5 4274 30886
subst 30862 30863 30856 30882 30887
spec 18243 6551 18249
subst 30855 30859 30856 30888 30889
subst 30855 30856 30726 30857 30890
= 30424 70
refl 525
law 30893
subst 30892 524 11460 11503 30894
subst 30852 30853 30726 30891 30895
refl 526
law 30897
subst 30851 525 30726 30896 30898
subst 30816 30817 30727 30850 30899
refl 527
law 30901
subst 30815 526 30727 30900 30902
subst 30724 30728 30432 30814 30903
refl 528
law 30905
subst 30723 527 30432 30904 30906
subst 30428 30705 30644 30722 30907
subst 30428 30644 30433 30704 30908
subst 30428 30433 530 30643 30909
gen 30910
gen 30911
gen 30912
mp 534 30423 30913
intro 30914
* 25219 5
* 26084 1
s 30917
= 30916 30918
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
= 58 490
imp 30926 89
all 30927
spec 26819 208 3286
spec 361 1 3286
mp 361 30929 30930
spec 14965 127 14966
= 12870 17
spec 539 5 3286
+ 183 5
= 1 30935
= 30935 1
+ 8258 5
= 30938 1
spec 10781 1 10782
subst 30939 4761 10855 10895 30940
= 30935 13
refl 7
law 30943
subst 30942 6 4759 8303 30944
subst 30937 4760 10855 30941 30945
subst 30936 7 10855 30946 30944
subst 12873 10855 7 30947 12880
subst 12873 7 17 3286 30948
mp 30933 30934 30949
intro 30950
mp 541 30932 30951
mp 17287 30952 3286
mp 1000 30931 30953
* 26961 5
s 30346
= 30955 30956
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
all 30961
imp 30962 89
* 25219 1
* 25218 25218
* 25218 30965
s 30966
= 30964 30967
imp 30968 89
all 30969
= 257 25218
imp 30971 89
all 30972
imp 30973 89
spec 472 502 3286
= 257 682
imp 30976 89
all 30977
imp 30978 89
imp 370 30979
imp 21144 30980
spec 377 183 3286
spec 30981 490 30982
mp 21140 30983 28235
mp 5755 30984 3286
mp 30974 30975 30985
* 677 804
s 30987
* 30988 5
s 30331
= 30989 30990
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
all 30995
imp 30996 89
* 675 26960
* 19332 30998
+ 30999 5
* 26961 31000
= 31001 30956
imp 31002 89
all 31003
imp 31004 89
* 424 25218
* 3429 31006
+ 31007 1
spec 30995 31008 3286
* 25219 31008
* 26084 31007
s 31011
= 31010 31012
spec 31003 31007 3286
= 31001 1
* 25219 31007
+ 31016 30964
* 26961 30999
+ 31018 30955
= 31019 1
+ 31016 30967
* 26960 26960
* 26960 31022
s 31023
+ 31018 31024
= 31025 1
* 630 31007
s 31027
+ 31016 31028
* 26022 30999
s 31030
+ 31018 31031
= 31032 1
+ 25219 630
* 31034 31007
s 31035
+ 26961 26022
* 31037 30999
s 31038
* 1 30999
s 31040
= 31039 31041
= 1 26112
= 26112 1
+ 424 183
* 31045 292
s 31046
+ 675 424
* 31048 636
s 31049
= 31050 1
+ 25218 630
s 31052
= 1 31037
+ 26961 1
+ 26960 1
s 31056
= 31055 31057
spec 11 25218 3286
spec 31058 630 31059
refl 31034
law 31061
subst 31054 31034 31053 31060 31062
= 31050 208
* 31048 1
+ 685 429
= 31065 31066
+ 677 5
* 31068 1
+ 27540 59
= 31069 31070
all 31071
spec 80 424 3286
spec 31072 183 31073
spec 31067 292 31074
refl 31047
law 31076
subst 31064 31046 31052 31075 31077
subst 31051 31053 31034 31063 31078
s 6443
= 26112 31080
+ 424 17
s 31082
= 1 31048
addS 424 17
law 31085
refl 31045
law 31087
subst 31084 31045 31083 31086 31088
= 677 208
+ 675 127
= 1 31091
refl 31082
law 31093
subst 31092 31082 142 3286 31094
refl 675
law 31096
subst 31090 142 31082 31095 31097
subst 28811 31083 31045 31089 31098
refl 26084
law 31100
subst 31081 675 31045 31099 31101
subst 31044 31047 31034 31079 31102
subst 31043 26084 31034 31103 31101
refl 31036
law 31105
subst 31042 31034 26084 31104 31106
+ 31016 31027
s 31108
+ 31018 31030
s 31110
= 31111 208
= 1 31038
* 31037 1
* 26961 1
* 26022 1
+ 31115 31116
= 31114 31117
+ 30988 5
* 31119 1
* 30988 1
+ 31121 59
= 31120 31122
all 31123
spec 80 25219 3286
spec 31124 630 31125
spec 31118 31007 31126
refl 31035
law 31128
subst 31113 31035 31108 31127 31129
refl 31109
law 31131
subst 31112 31108 31035 31130 31132
addS 31016 31027
law 31134
subst 31033 31109 31036 31133 31135
subst 31033 31036 31012 31107 31136
+ 31018 208
= 31025 31138
= 1 31030
= 31030 1
* 183 3429
* 292 31006
* 31142 31143
* 636 30998
* 1 31145
= 31146 31023
* 424 19332
= 1 31148
= 31148 1
* 424 23781
* 675 19323
= 31152 685
refl 31151
law 31154
subst 31153 23781 292 3286 31155
+ 30729 8964
+ 5943 31157
+ 5 31158
= 1 31152
= 31152 1
* 9771 10753
* 9824 29216
= 31163 1
+ 10753 31157
+ 29216 1
+ 17 8238
= 31166 31167
spec 20678 5943 20679
spec 31168 31157 31169
* 51 10753
* 127 10753
+ 31171 31172
* 51 29216
* 142 29216
+ 31174 31175
= 31176 1
+ 10753 31172
+ 29216 31175
= 31179 31166
= 31175 1
+ 8964 30729
spec 11798 30729 11799
* 127 5943
+ 163 31184
* 142 2270
+ 161 31186
= 31187 1
+ 8964 31184
+ 2265 31186
= 31190 11796
= 31186 1
* 5 474
* 17 1177
= 31194 70
refl 31193
law 31196
subst 31195 474 2270 14753 31197
* 8964 17
spec 14668 17 14674
* 163 17
* 161 127
= 31202 8246
refl 31201
law 31204
subst 31203 163 8964 11868 31205
= 1 31202
spec 14683 17 14684
subst 31207 31201 31184 31208 31205
subst 31192 31201 31199 31206 31209
subst 31192 31199 31193 31200 31210
subst 31192 31193 30729 31198 31211
refl 31189
law 31213
subst 31191 31184 30729 31212 31214
+ 1 31186
= 31187 31216
refl 31185
law 31218
subst 31217 163 8964 11868 31219
subst 31188 31189 31182 31215 31220
* 142 25
+ 161 1151
= 31222 31223
* 490 8
+ 1235 1238
= 31225 31226
all 31227
spec 74 127 3286
spec 31228 5 31229
spec 31224 5943 31230
subst 31181 31185 31182 31221 31231
subst 31181 31182 31157 31183 31232
refl 31178
law 31234
subst 31180 31172 31157 31233 31235
+ 1 31175
= 31176 31237
= 31174 1
* 51 5943
+ 258 31240
+ 7451 29943
= 31242 1
+ 5 31240
+ 17 29943
= 31245 25
spec 56 5943 3286
refl 31244
law 31248
subst 31246 31240 5943 31247 31249
+ 1 29943
= 31242 31251
refl 31241
law 31253
subst 31252 258 5 9043 31254
subst 31243 31244 10753 31250 31255
spec 29963 5943 29964
subst 31239 31241 10753 31256 31257
refl 31173
law 31259
subst 31238 31171 10753 31258 31260
subst 31177 31178 31165 31236 31261
spec 19705 10753 19706
subst 31164 31173 31165 31262 31263
subst 31164 31165 31159 31170 31264
* 9771 23781
* 9824 19323
= 31267 19703
= 19323 1
* 8258 5
* 9771 17
= 31271 1
+ 258 69
+ 7451 474
= 31274 1
+ 5 69
+ 17 474
= 31277 25
refl 31276
law 31279
subst 31278 69 5943 14064 31280
= 31274 30754
refl 31273
law 31283
subst 31282 258 5 9043 31284
subst 31275 31276 10753 31281 31285
= 30033 30036
spec 4873 17 4874
spec 31287 5 31288
subst 31272 31273 10753 31286 31289
= 19323 6551
refl 23781
law 31292
subst 31291 183 8258 9814 31293
subst 31269 31270 10753 31290 31294
refl 31266
law 31296
subst 31268 23781 10753 31295 31297
* 1 19323
= 31152 31299
subst 31300 424 9771 19727 31155
subst 31161 31266 31162 31298 31301
subst 31161 31162 31159 31265 31302
subst 31160 31151 31159 31303 31155
* 8258 19682
+ 17 2265
* 9771 31306
= 31307 1
+ 5943 30729
+ 19682 31309
+ 2270 30824
+ 31306 31311
= 31312 1
+ 8964 31309
+ 5 31314
+ 2265 31311
+ 17 31316
= 31317 25
= 31316 1
+ 5943 31182
+ 2265 30824
+ 2270 31321
= 31322 8238
refl 31320
law 31324
subst 31323 31182 31157 31183 31325
+ 2265 8238
+ 2270 11796
= 31327 31328
spec 11811 5943 11812
spec 31329 30729 31330
subst 31319 31320 31158 31326 31331
refl 31315
law 31333
subst 31318 31314 31158 31332 31334
+ 31306 1
+ 17 11796
= 31336 31337
spec 20678 8964 20679
spec 31338 31309 31339
subst 31313 31315 31159 31335 31340
* 51 19682
* 17 19682
+ 31342 31343
* 51 31306
* 127 31306
+ 31345 31346
= 31347 1
+ 19682 31343
+ 31306 31346
= 31350 31336
= 31346 1
+ 69 30860
* 127 2265
+ 474 31354
= 31355 1
+ 5943 30860
+ 2270 31354
= 31358 8238
= 31354 1
* 5943 127
spec 15795 127 15796
* 474 142
= 31363 5514
refl 30870
law 31365
subst 31364 69 5943 14064 31366
= 1 31363
spec 15805 127 15806
subst 31368 30870 30860 31369 31366
subst 31360 30870 31361 31367 31370
subst 31360 31361 30729 31362 31371
refl 31357
law 31373
subst 31359 30860 30729 31372 31374
+ 1 31354
= 31355 31376
refl 31353
law 31378
subst 31377 69 5943 14064 31379
subst 31356 31357 31309 31375 31380
* 127 25
+ 474 379
= 31382 31383
spec 29411 5 29412
spec 31384 8964 31385
subst 31352 31353 31309 31381 31386
refl 31349
law 31388
subst 31351 31343 31309 31387 31389
+ 1 31346
= 31347 31391
= 31345 1
+ 258 30572
* 51 2265
+ 7451 31395
= 31396 1
+ 5 30572
+ 17 31395
= 31399 25
spec 56 8964 3286
refl 31398
law 31402
subst 31400 30572 8964 31401 31403
+ 1 31395
= 31396 31405
refl 31394
law 31407
subst 31406 258 5 9043 31408
subst 31397 31398 19682 31404 31409
spec 29963 8964 29964
subst 31393 31394 19682 31410 31411
refl 31344
law 31413
subst 31392 31342 19682 31412 31414
subst 31348 31349 31310 31390 31415
spec 31287 19682 31288
subst 31308 31344 31310 31416 31417
subst 31308 31310 31159 31341 31418
* 8258 3429
* 9771 19332
= 31421 30033
refl 31420
law 31423
subst 31422 3429 19682 19731 31424
* 1 19332
= 31148 31426
refl 31142
law 31428
subst 31427 183 8258 9814 31429
subst 31150 31420 31305 31425 31430
subst 31150 31305 31159 31419 31431
subst 31150 31159 31151 31304 31432
subst 31150 31151 25218 31156 31433
subst 31149 31142 25218 31434 31429
* 26960 1
= 31436 31023
= 1 31145
= 31145 1
* 292 424
* 31440 25218
* 636 675
* 31442 26960
* 1 26960
= 31443 31444
spec 6444 424 6445
refl 31441
law 31447
subst 31445 31440 25218 31446 31448
= 1 31443
* 31442 1
* 636 685
= 31451 31452
spec 6479 424 6480
spec 31453 25218 31454
subst 31450 31441 31143 31455 31448
subst 31439 31441 30965 31449 31456
refl 31143
law 31458
subst 31438 31143 30965 31457 31459
refl 30966
law 31461
subst 31437 30965 31143 31460 31462
subst 31147 25218 31142 31435 31463
* 19332 1
* 26022 31465
* 31148 6111
= 31466 31467
* 26068 59
* 682 6139
= 31469 31470
all 31471
* 16404 59
* 1982 70
= 31473 31474
all 31475
all 31476
spec 480 183 3286
spec 31477 292 31478
spec 31472 3429 31479
spec 31468 31006 31480
subst 31141 31144 30966 31464 31481
refl 31027
law 31483
subst 31140 31027 30966 31482 31484
refl 31021
law 31486
subst 31139 30966 31027 31485 31487
subst 31026 31029 31012 31137 31488
+ 31018 1
= 31019 31490
refl 31017
law 31492
subst 31491 30964 30967 3286 31493
subst 31020 31021 31012 31489 31494
+ 30999 1
* 26961 31496
+ 31018 31115
= 31497 31498
* 30988 8
+ 30989 31121
= 31500 31501
all 31502
spec 74 25219 3286
spec 31503 31007 31504
spec 31499 1 31505
subst 31015 31017 31012 31495 31506
mp 31013 31014 31507
intro 31508
mp 31005 31009 31509
intro 31510
mp 30997 3286 31511
intro 31512
gen 31513
mp 30970 30986 31514
intro 31515
dne 31516
mp 30963 3286 31517
intro 31518
gen 31519
mp 30928 30954 31520
intro 31521
dne 31522
mp 30925 3286 31523
intro 31524
gen 31525
mp 248 3286 31526
intro 31527
dne 31528
intro 31529
intro 31530
intro 31531
intro 31532
gen 31533
gen 31534
gen 31535
gen 31536
mp 523 30915 31537
intro 31538
* 1177 69
= 31540 1
* 127 83
* 127 69
* 142 31543
= 31544 1
* 127 29504
* 161 163
= 1 31547
spec 14683 70 14684
refl 476
law 31550
subst 31548 476 31546 31549 31551
= 31544 1151
= 31543 1
* 17 163
= 1 31555
= 31555 1
= 31555 70
refl 29504
law 31559
subst 31558 70 6551 11472 31560
subst 31557 30858 30725 30879 31561
subst 31556 29504 30725 31562 31560
* 17 64
= 31184 1
* 1 69
= 31193 59
refl 31566
law 31568
subst 31567 69 5943 14064 31569
* 6551 5
spec 14790 5 14791
* 70 5
= 31201 6551
refl 31573
law 31575
subst 31574 70 6551 11472 31576
= 1 31201
spec 14671 5 14801
subst 31578 31573 31564 31579 31576
subst 31565 31573 31571 31577 31580
subst 31565 31571 31566 31572 31581
subst 31565 31566 30725 31570 31582
= 31543 379
refl 83
law 31585
subst 31584 59 64 6554 31586
subst 31554 31564 30725 31583 31587
subst 31554 30725 29504 31563 31588
refl 31542
law 31590
subst 31553 83 29504 31589 31591
subst 31545 31546 476 31552 31592
spec 29879 59 29880
subst 31541 31542 476 31593 31594
gen 31595
gen 31596
gen 31597
gen 31598
mp 481 31539 31599
intro 31600
* 17 1696
s 31602
= 23784 31603
imp 31604 89
all 31605
imp 31606 89
s 59
* 6 31608
= 31609 467
spec 31605 31608 3286
s 64
* 208 31612
* 1 18807
s 31614
= 31613 31615
* 6 5
s 31617
* 305 31618
= 31619 1
+ 18807 31614
+ 18807 31621
+ 18807 31622
+ 1 31623
+ 1 31624
+ 1 31625
+ 51 31626
+ 51 31627
* 208 19279
s 31629
* 6 1603
s 31631
= 1 31632
= 31632 1
+ 31627 51
+ 465 466
+ 465 31636
+ 465 31637
+ 5 31638
+ 5 31639
+ 5 31640
+ 51 31641
+ 31642 51
= 31643 1
+ 31626 51
+ 51 31645
+ 31641 51
+ 51 31647
= 31648 257
= 31647 1
+ 51 31625
+ 1 31651
spec 10120 31625 10122
+ 31625 51
+ 1 31654
+ 31640 51
+ 5 31656
= 31657 8
= 31656 1
+ 51 31624
+ 1 31660
spec 10120 31624 10122
+ 31624 51
+ 1 31663
+ 31639 51
+ 5 31665
= 31666 8
= 31665 1
+ 51 31623
+ 1 31669
spec 10120 31623 10122
+ 31623 51
+ 1 31672
+ 31638 51
+ 5 31674
= 31675 8
= 31674 1
+ 51 31622
+ 18807 31678
+ 465 257
= 31680 20101
spec 20092 51 20093
spec 31681 31622 31682
+ 31622 51
+ 18807 31684
+ 31637 51
+ 465 31686
= 31687 1609
= 31686 1
+ 51 31621
+ 18807 31690
spec 31681 31621 31682
+ 31621 51
+ 18807 31693
+ 31636 51
+ 465 31695
= 31696 1609
= 31695 1
+ 51 31614
+ 18807 31699
spec 31681 31614 31682
+ 31614 51
+ 18807 31702
+ 466 51
+ 465 31704
= 31705 1609
+ 466 1
+ 1 466
= 31707 31708
spec 15 31614 3286
spec 31709 51 31710
refl 31703
law 31712
subst 31706 31702 31699 31711 31713
+ 31636 1
+ 465 31707
= 31715 31716
+ 1696 5
+ 31718 1
= 31719 20089
all 31720
spec 23 18807 3286
spec 31721 31614 31722
spec 31717 51 31723
subst 31698 31703 31700 31714 31724
subst 31698 31700 31690 31701 31725
refl 31694
law 31727
subst 31697 31693 31690 31726 31728
+ 31637 1
+ 465 31715
= 31730 31731
spec 31721 31621 31722
spec 31732 51 31733
subst 31689 31694 31691 31729 31734
subst 31689 31691 31678 31692 31735
refl 31685
law 31737
subst 31688 31684 31678 31736 31738
+ 31638 1
+ 465 31730
= 31740 31741
spec 31721 31622 31722
spec 31742 51 31743
subst 31677 31685 31679 31739 31744
subst 31677 31679 31669 31683 31745
refl 31673
law 31747
subst 31676 31672 31669 31746 31748
+ 31639 1
+ 5 31740
= 31750 31751
spec 22 31623 10133
spec 31752 51 31753
subst 31668 31673 31670 31749 31754
subst 31668 31670 31660 31671 31755
refl 31664
law 31757
subst 31667 31663 31660 31756 31758
+ 31640 1
+ 5 31750
= 31760 31761
spec 22 31624 10133
spec 31762 51 31763
subst 31659 31664 31661 31759 31764
subst 31659 31661 31651 31662 31765
refl 31655
law 31767
subst 31658 31654 31651 31766 31768
+ 31641 1
+ 5 31760
= 31770 31771
spec 22 31625 10133
spec 31772 51 31773
subst 31650 31655 31652 31769 31774
subst 31650 31652 31627 31653 31775
refl 31646
law 31777
subst 31649 31645 31627 31776 31778
+ 31642 1
+ 51 31770
= 31780 31781
spec 4763 31626 4764
spec 31782 51 31783
subst 31644 31646 31628 31779 31784
s 31627
= 1 31643
+ 31627 0
s 31788
+ 31642 0
s 31790
= 31791 208
add0 31627
law 31793
refl 31789
law 31795
subst 31792 31788 31627 31794 31796
addS 31627 0
law 31798
subst 31644 31789 31786 31797 31799
refl 31635
law 31801
subst 31787 31635 31786 31800 31802
= 31632 208
= 31631 1
* 257 19999
+ 5 465
+ 5 31807
+ 51 31808
* 4759 31809
= 31810 1
+ 1 31622
+ 19999 31812
+ 5 31637
+ 31809 31814
= 31815 1
+ 19998 31812
+ 51 31817
+ 31808 31814
+ 51 31819
= 31820 257
= 31819 1
+ 19997 31812
+ 1 31823
+ 31807 31814
+ 5 31825
= 31826 8
= 31825 1
+ 18807 31812
+ 1 31829
+ 465 31814
+ 5 31831
= 31832 8
spec 20088 31622 20094
refl 31830
law 31835
subst 31833 31829 31624 31834 31836
+ 31807 1
= 31838 20087
spec 22 18807 10133
spec 31839 31812 31840
subst 31828 31830 31625 31837 31841
refl 31824
law 31843
subst 31827 31823 31625 31842 31844
+ 31808 1
+ 5 31838
= 31846 31847
spec 22 19997 10133
spec 31848 31812 31849
subst 31822 31824 31626 31845 31850
refl 31818
law 31852
subst 31821 31817 31626 31851 31853
+ 31809 1
+ 51 31846
= 31855 31856
spec 4763 19998 4764
spec 31857 31812 31858
subst 31816 31818 31627 31854 31859
* 51 19999
* 1 19999
+ 31861 31862
* 51 31809
* 5 31809
+ 31864 31865
= 31866 1
+ 19999 31862
+ 31809 31865
= 31869 31855
= 31865 1
* 1 19998
+ 52 31872
* 5 31808
+ 4273 31874
= 31875 1
+ 1 31872
+ 5 31874
= 31878 8
= 31874 1
* 1 19997
+ 18807 31881
* 5 31807
+ 465 31883
= 31884 1609
* 5 8
+ 465 59
= 31886 31887
spec 73 1 10805
spec 31888 18807 31889
refl 31882
law 31891
subst 31885 31881 31621 31890 31892
spec 31888 19997 31889
subst 31880 31882 31622 31893 31894
refl 31877
law 31896
subst 31879 31872 31622 31895 31897
+ 1 31874
= 31875 31899
refl 31873
law 31901
subst 31900 52 1 4326 31902
subst 31876 31877 31812 31898 31903
spec 10804 19998 10806
subst 31871 31873 31812 31904 31905
refl 31868
law 31907
subst 31870 31862 31812 31906 31908
+ 1 31865
= 31866 31910
= 31864 1
* 51 19998
+ 1593 31913
* 51 31808
+ 1593 31915
= 31916 1
+ 51 31913
+ 51 31915
= 31919 257
= 31915 1
* 51 19997
+ 55 31922
* 51 31807
+ 258 31924
= 31925 1
+ 1 31922
+ 5 31924
= 31928 8
= 31924 1
* 51 18807
+ 55 31931
* 51 465
+ 258 31933
= 31934 1
+ 1 31931
+ 5 31933
= 31937 8
spec 56 18807 3286
refl 31936
law 31940
subst 31938 31931 18807 31939 31941
+ 1 31933
= 31934 31943
refl 31932
law 31945
subst 31944 55 1 17134 31946
subst 31935 31936 19997 31942 31947
spec 4852 18807 18376
subst 31930 31932 19997 31948 31949
refl 31927
law 31951
subst 31929 31922 19997 31950 31952
+ 1 31924
= 31925 31954
refl 31923
law 31956
subst 31955 55 1 17134 31957
subst 31926 31927 19998 31953 31958
spec 4852 19997 18376
subst 31921 31923 19998 31959 31960
refl 31918
law 31962
subst 31920 31913 19998 31961 31963
+ 1 31915
= 31916 31965
refl 31914
law 31967
subst 31966 1593 51 4837 31968
subst 31917 31918 19999 31964 31969
spec 4849 19998 4855
subst 31912 31914 19999 31970 31971
refl 31863
law 31973
subst 31911 31861 19999 31972 31974
subst 31867 31868 31813 31909 31975
spec 4872 19999 8982
subst 31811 31863 31813 31976 31977
subst 31811 31813 31627 31860 31978
* 257 19279
* 4759 1603
= 31981 4870
refl 31980
law 31983
subst 31982 19279 19999 20062 31984
* 1 1603
= 31631 31986
refl 31629
law 31988
subst 31987 208 257 4548 31989
subst 31805 31980 31806 31985 31990
subst 31805 31806 31627 31979 31991
refl 31630
law 31993
subst 31804 31629 31627 31992 31994
subst 31634 31786 31635 31803 31995
subst 31634 31635 31628 31785 31996
subst 31633 31630 31628 31997 31994
+ 51 19997
* 4757 31999
+ 51 31807
* 11783 32001
= 32002 1
+ 1 31812
+ 51 32004
+ 31999 32005
+ 5 31814
+ 51 32007
+ 32001 32008
= 32009 1
+ 19997 32005
+ 51 32011
+ 31807 32008
+ 51 32013
= 32014 257
= 32013 1
+ 18807 32005
+ 1 32017
+ 465 32008
+ 5 32019
= 32020 8
= 32019 1
+ 18807 32004
+ 51 32023
+ 465 32007
+ 51 32025
= 32026 257
= 32025 1
spec 20088 31812 20094
subst 32028 31830 31625 31837 32029
refl 32024
law 32031
subst 32027 32023 31625 32030 32032
spec 31681 32004 31682
subst 32022 32024 31651 32033 32034
refl 32018
law 32036
subst 32021 32017 31651 32035 32037
spec 31839 32005 31840
subst 32016 32018 31652 32038 32039
subst 32016 31652 31627 31653 32040
refl 32012
law 32042
subst 32015 32011 31627 32041 32043
+ 32001 1
+ 51 31838
= 32045 32046
spec 4763 19997 4764
spec 32047 32005 32048
subst 32010 32012 31628 32044 32049
* 51 31999
* 257 31999
+ 32051 32052
* 51 32001
* 4759 32001
+ 32054 32055
= 32056 1
+ 31999 32052
+ 32001 32055
= 32059 32045
= 32055 1
+ 1 31621
+ 31999 32062
+ 5 31636
+ 32001 32064
= 32065 1
+ 19997 32062
+ 51 32067
+ 31807 32064
+ 51 32069
= 32070 257
= 32069 1
+ 18807 32062
+ 1 32073
+ 465 32064
+ 5 32075
= 32076 8
spec 20088 31621 20094
refl 32074
law 32079
subst 32077 32073 31812 32078 32080
spec 31839 32062 31840
subst 32072 32074 32004 32081 32082
refl 32068
law 32084
subst 32071 32067 32004 32083 32085
spec 32047 32062 32048
subst 32066 32068 32005 32086 32087
* 1 31999
+ 32051 32089
* 5 32001
+ 32054 32091
= 32092 1
+ 31999 32089
+ 32001 32091
= 32095 32045
= 32091 1
+ 52 31881
+ 4273 31883
= 32099 1
+ 1 31881
+ 5 31883
= 32102 8
refl 32101
law 32104
subst 32103 31881 31621 31890 32105
+ 1 31883
= 32099 32107
refl 32098
law 32109
subst 32108 52 1 4326 32110
subst 32100 32101 32062 32106 32111
spec 10804 19997 10806
subst 32097 32098 32062 32112 32113
refl 32094
law 32115
subst 32096 32089 32062 32114 32116
+ 1 32091
= 32092 32118
= 32054 1
+ 1593 31922
+ 1593 31924
= 32122 1
+ 51 31922
+ 51 31924
= 32125 257
refl 32124
law 32127
subst 32126 31922 19997 31950 32128
= 32122 31954
refl 32121
law 32131
subst 32130 1593 51 4837 32132
subst 32123 32124 31999 32129 32133
spec 4849 19997 4855
subst 32120 32121 31999 32134 32135
refl 32090
law 32137
subst 32119 32051 31999 32136 32138
subst 32093 32094 32063 32117 32139
spec 4872 31999 8982
subst 32061 32090 32063 32140 32141
subst 32061 32063 32005 32088 32142
refl 32058
law 32144
subst 32060 32052 32005 32143 32145
+ 1 32055
= 32056 32147
refl 32053
law 32149
subst 32148 32051 31999 32136 32150
subst 32057 32058 32006 32146 32151
* 11783 1
+ 55 4870
= 32153 32154
spec 4873 257 4874
spec 32155 31999 32156
subst 32003 32053 32006 32152 32157
subst 32003 32006 31628 32050 32158
* 208 1
s 32160
* 4757 32161
* 11783 31618
= 32163 32153
= 31618 1
+ 19997 51
+ 31807 51
= 32167 1
+ 1 20064
spec 10120 18807 10122
+ 1 20109
+ 5 20111
= 32172 8
refl 32171
law 32174
subst 32173 20109 20064 20110 32175
spec 31839 51 31840
subst 32168 32171 32169 32176 32177
subst 32168 32169 31999 32170 32178
s 19997
= 1 32167
+ 19997 0
s 32182
+ 31807 0
s 32184
= 32185 208
add0 19997
law 32187
refl 32183
law 32189
subst 32186 32182 19997 32188 32190
addS 19997 0
law 32192
subst 32168 32183 32180 32191 32193
refl 32166
law 32195
subst 32181 32166 32180 32194 32196
= 31618 208
= 31617 1
* 257 1
* 4759 5
= 32201 1
+ 55 18807
+ 258 465
= 32204 20017
refl 32203
law 32206
subst 32205 55 1 17134 32207
spec 4872 1 8982
subst 32202 32203 19997 32208 32209
= 31617 64
refl 32160
law 32212
subst 32211 208 257 4548 32213
subst 32199 32200 19997 32210 32214
refl 32161
law 32216
subst 32198 32160 19997 32215 32217
subst 32165 32180 32166 32197 32218
subst 32165 32166 31999 32179 32219
refl 32162
law 32221
subst 32164 32161 31999 32220 32222
* 1 31618
= 31619 32224
* 11772 32161
refl 32226
law 32227
subst 32225 11772 4757 11860 32228
subst 31620 32162 32000 32223 32229
subst 31620 32000 31628 32159 32230
subst 31620 31628 31630 31998 32231
subst 31616 208 5 24681 32232
mp 31610 31611 32233
intro 32234
mp 31607 3286 32235
intro 32236
gen 32237
mp 211 24674 32238
intro 32239
dne 32240
intro 32241
gen 32242
mp 473 31601 32243
intro 32244
spec 213 1 3286
mp 207 32246 24536
intro 32247
gen 32248
mp 464 32245 32249
intro 32250
imp 451 89
all 32252
= 27341 17
imp 32254 89
all 32255
imp 32256 89
imp 32257 89
imp 730 32258
imp 32259 89
imp 32260 89
all 32261
imp 32262 89
spec 441 9032 3286
spec 32263 17 32264
imp 738 89
all 32266
imp 32267 89
spec 32266 1 3286
imp 27348 738
* 503 1
+ 32271 5
= 32272 292
imp 32273 89
all 32274
imp 32275 89
imp 32276 89
imp 24912 32277
imp 32278 89
imp 32279 24921
all 32280
= 444 636
imp 32282 89
all 32283
imp 32284 89
imp 32285 89
imp 282 32286
imp 32287 89
= 636 284
imp 32289 89
all 32290
imp 32291 89
imp 32292 89
imp 282 32293
imp 32294 89
imp 32288 32295
all 32296
all 32297
spec 455 127 3286
spec 32298 17 32299
spec 32281 5 32300
spec 32270 1 32301
mp 451 32302 3286
mp 291 32269 32303
intro 32304
mp 32268 3286 32305
intro 32306
gen 32307
mp 32253 32265 32308
intro 32309
dne 32310
gen 32311
gen 32312
gen 32313
mp 462 32251 32314
intro 32315
mp 450 3286 27487
intro 32317
dne 32318
mp 282 3286 32319
mp 448 3286 3286
intro 32321
intro 32322
mp 450 3286 32323
intro 32324
dne 32325
spec 582 1 3286
= 1 27500
subst 32328 444 142 3286 27508
subst 21594 444 284 27509 32329
mp 285 32327 32330
intro 32331
mp 584 3286 32332
intro 32333
gen 32334
mp 447 32326 32335
intro 32336
dne 32337
mp 288 32320 32338
intro 32339
intro 32340
gen 32341
gen 32342
gen 32343
gen 32344
mp 456 32316 32345
intro 32346
= 430 183
imp 32348 89
all 32349
imp 32350 89
imp 32351 89
imp 428 32352
imp 32353 89
imp 32354 89
all 32355
imp 32356 89
imp 440 32357
all 32358
= 24682 0
imp 32360 89
all 32361
imp 32362 89
imp 32363 89
imp 5552 32364
imp 32365 89
imp 32366 89
all 32367
imp 32368 89
ind 440
+ 58 0
= 32371 0
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
imp 361 32376
imp 32377 89
spec 32367 0 3286
mp 361 3286 30930
* 208 0
+ 32381 0
= 32382 0
spec 32373 0 3286
* 6 0
+ 32385 0
= 32386 1
mul0 208
law 32388
add0 32381
law 32390
subst 32387 32381 0 32389 32391
mp 32383 32384 32392
intro 32393
mp 32375 32380 32394
intro 32395
mp 32378 32379 32396
intro 32397
mp 32369 32370 32398
+ 685 5
= 32400 424
imp 32401 89
all 32402
imp 32403 89
imp 32404 89
imp 14957 32405
imp 32406 89
imp 32407 89
all 32408
imp 32409 89
mp 434 3286 3286
intro 32411
intro 32412
mp 436 3286 32413
intro 32414
dne 32415
+ 27540 5
= 32417 675
imp 32418 89
all 32419
imp 32420 89
imp 32421 89
imp 24708 32422
imp 32423 89
imp 32424 89
all 32425
imp 32426 89
= 6 424
imp 32428 89
= 12225 675
imp 32430 89
all 32431
imp 32432 89
+ 685 183
= 32434 424
imp 32435 89
all 32436
imp 32437 89
imp 32438 89
imp 32433 32439
imp 32440 89
spec 32425 6 3286
imp 8282 89
imp 32443 12250
imp 5580 32444
spec 225 6 3286
spec 32445 424 32446
mp 26702 32447 3286
mp 32429 32448 3286
mp 32433 3286 32449
+ 429 6
= 32451 183
spec 32436 1 3286
+ 682 183
= 32454 1
s 430
s 27530
= 32457 208
refl 32456
law 32459
subst 32458 430 17 3286 32460
addS 429 5
law 32462
subst 32455 32456 183 32461 32463
mp 32452 32453 32464
intro 32465
mp 32438 32450 32466
intro 32467
mp 32441 32442 32468
intro 32469
mp 32427 3286 32470
intro 32471
+ 685 0
= 32473 424
imp 32474 89
all 32475
imp 32476 89
imp 32477 89
imp 21144 32478
imp 32479 89
spec 32425 0 3286
spec 361 127 3286
mp 21144 3286 32482
* 424 208
+ 32484 0
= 32485 183
spec 32475 208 3286
+ 27947 0
= 32488 1
+ 429 424
= 27794 1
+ 64 1
+ 64 183
= 32492 32493
= 1 675
subst 8249 6 424 3286 8251
refl 424
law 32497
subst 32495 424 6 32496 32498
+ 58 6
refl 32500
law 32501
subst 32494 6 424 32499 32502
subst 32491 32451 183 32464 32503
mulS 424 1
law 32505
add0 32484
law 32507
subst 32489 32484 32490 32506 32508
subst 32489 32490 183 32504 32509
mp 32486 32487 32510
intro 32511
mp 32477 32483 32512
intro 32513
mp 32480 32481 32514
intro 32515
mp 32427 3286 32516
intro 32517
mp 32429 32472 32518
intro 32519
dne 32520
mp 32427 3286 32521
intro 32522
gen 32523
mp 433 32416 32524
intro 32525
dne 32526
intro 32527
mp 436 3286 27686
intro 32529
dne 32530
mp 428 32528 32531
mp 32410 3286 32532
intro 32533
gen 32534
mp 439 3286 32535
intro 32536
dne 32537
intro 32538
gen 32539
mp 32359 32399 32540
gen 32541
mp 442 32347 32542
intro 32543
imp 19929 409
imp 370 32545
all 32546
imp 32547 413
imp 32548 89
imp 32549 89
imp 370 32550
imp 32551 89
imp 32552 89
all 32553
imp 32554 89
imp 421 32555
all 32556
imp 1112 409
imp 370 32558
all 32559
imp 32560 215
imp 32561 89
imp 32562 89
imp 370 32563
imp 32564 89
imp 32565 89
all 32566
imp 32567 89
ind 421
= 59 183
imp 32570 89
all 32571
imp 32572 89
imp 1112 32573
imp 370 32574
all 32575
imp 117 89
imp 32576 32577
imp 32578 89
imp 32579 89
imp 361 32580
imp 32581 89
spec 32566 208 3286
= 257 0
imp 32584 89
all 32585
imp 32586 89
spec 196 0 3286
spec 4513 1 4514
spec 4512 0 32589
mp 370 32590 3286
mp 1112 32591 3286
mp 32587 32588 32592
intro 32593
dne 32594
intro 32595
intro 32596
gen 32597
mp 32576 3286 32598
mp 117 32599 12358
intro 32600
mp 32579 32380 32601
intro 32602
mp 32582 32583 32603
intro 32604
mp 32568 32569 32605
= 8 675
imp 32607 89
all 32608
imp 32609 89
imp 32610 409
imp 370 32611
all 32612
imp 32613 19093
imp 32614 89
imp 32615 89
imp 370 32616
imp 32617 89
imp 32618 89
all 32619
imp 32620 89
* 5 183
= 257 32622
imp 32623 89
all 32624
imp 32625 89
* 17 424
= 59 32627
imp 32628 89
all 32629
imp 32630 89
imp 19929 32631
imp 370 32632
all 32633
= 128 32622
imp 32635 89
all 32636
imp 32637 89
imp 32638 89
imp 32634 32639
imp 32640 89
imp 32641 89
imp 32626 32642
imp 32643 89
spec 32619 20056 3286
spec 377 1 3286
spec 376 6 32646
mp 370 32647 3286
spec 361 5 3286
mp 24555 32648 32649
mp 32626 3286 32650
imp 8249 89
spec 14198 183 14200
imp 489 300
imp 370 32654
spec 32655 1 3286
mp 370 32656 3286
spec 392 17 14958
spec 224 183 20236
mp 19929 32659 3286
mp 32652 32660 3286
mp 428 32658 32661
mp 405 32657 32662
mp 409 32653 32663
mp 32631 3286 32664
intro 32665
= 64 32622
spec 32629 5 3286
= 6551 32627
subst 1068 1 183 3286 3298
* 1 424
= 429 32671
spec 66 183 3286
spec 32672 5 32673
subst 32669 183 1 32670 32674
mp 32667 32668 32675
intro 32676
mp 32631 3286 32677
intro 32678
mp 32652 32666 32679
intro 32680
dne 32681
intro 32682
intro 32683
gen 32684
mp 32634 3286 32685
= 8 32622
imp 32687 89
all 32688
imp 32689 89
spec 23335 1 23336
spec 22805 20056 32691
mp 136 32692 3286
spec 400 1 3286
spec 399 6 32694
mp 24555 32695 32649
mp 32690 32693 32696
mp 32638 32686 32697
intro 32698
mp 32641 32651 32699
intro 32700
mp 32644 32645 32701
intro 32702
intro 32703
mp 136 3286 3286
intro 32705
intro 32706
mp 414 3286 32707
intro 32708
dne 32709
mp 136 32704 32710
intro 32711
mp 412 3286 3286
intro 32713
intro 32714
mp 414 3286 32715
intro 32716
dne 32717
mp 412 32712 32718
intro 32719
mp 415 3286 3286
intro 32721
intro 32722
mp 417 3286 32723
intro 32724
dne 32725
mp 415 32720 32726
intro 32727
mp 417 3286 26668
intro 32729
dne 32730
mp 370 32728 32731
intro 32732
mp 418 32733 3286
mp 32621 3286 32734
intro 32735
gen 32736
mp 420 3286 32737
intro 32738
dne 32739
intro 32740
gen 32741
mp 32557 32606 32742
gen 32743
mp 423 32544 32744
intro 32745
+ 14213 1
= 32747 69
imp 32748 89
all 32749
imp 32750 89
= 25 14213
imp 32752 89
all 32753
imp 32754 89
= 128 4339
imp 32756 89
all 32757
imp 32758 89
+ 4339 1
= 32760 5
imp 32761 89
all 32762
imp 32763 89
imp 32764 136
imp 32759 32765
spec 22806 4273 22807
spec 32766 59 32767
= 5 4273
imp 1193 136
spec 125 5 3286
spec 32770 4273 32771
= 1 14213
refl 4273
law 32774
subst 32773 4273 5 4274 32775
mp 32769 32772 32776
mp 32755 32768 32777
= 32760 163
imp 32779 89
all 32780
imp 32781 89
imp 370 32782
imp 14846 32783
= 162 1149
imp 32785 89
all 32786
imp 32787 89
imp 123 32788
imp 19160 32789
all 32790
spec 19087 5 19088
spec 32791 51 32792
spec 32784 1 32793
mp 14842 32794 14868
mp 370 32795 3286
mp 32751 32778 32796
intro 32797
gen 32798
gen 32799
mp 401 32746 32800
intro 32801
+ 8286 1
= 32803 4529
imp 32804 89
all 32805
imp 32806 89
= 9849 18
imp 32808 89
all 32809
imp 32810 89
imp 32811 17379
all 32812
spec 181 5 3286
spec 32813 1 32814
spec 179 51 32815
= 184 4529
imp 32817 89
all 32818
imp 32819 89
= 32803 183
imp 32821 89
all 32822
imp 32823 89
+ 9800 1
= 32825 424
imp 32826 89
all 32827
imp 32828 89
= 32825 5
imp 32830 89
all 32831
imp 32832 89
imp 5580 32833
imp 32829 32834
+ 9836 1
= 32836 17
imp 32837 89
all 32838
imp 32839 89
= 32836 5
imp 32841 89
all 32842
imp 32843 89
imp 123 32844
imp 32840 32845
all 32846
spec 140 4529 3286
spec 32847 6 32848
spec 32835 3310 32849
= 4529 6
imp 8288 32833
spec 125 4529 3286
spec 32852 6 32853
subst 8249 6 4759 8303 8251
subst 8288 4759 6 32855 8285
mp 32851 32854 32856
mp 32824 32850 32857
= 7 4529
imp 32859 89
all 32860
imp 32861 89
spec 18927 3310 18928
mp 188 32863 3286
= 208 3310
spec 11262 3310 11263
subst 4530 3310 257 4528 4546
subst 4502 257 3310 32867 4548
mp 32865 32866 32868
mp 32862 32864 32869
mp 32820 32858 32870
mp 32807 32816 32871
intro 32872
gen 32873
gen 32874
mp 394 32802 32875
intro 32876
= 1151 474
imp 32878 89
all 32879
imp 32880 89
* 127 64
= 32882 69
spec 32879 64 3286
* 142 5943
= 32885 1
* 379 5
* 1149 17
= 32888 6551
refl 32887
law 32890
subst 32889 379 17 3286 32891
= 1 32888
spec 14773 5 14774
subst 32893 32887 32882 32894 32891
subst 32886 32887 69 32892 32895
mp 32883 32884 32896
intro 32897
mp 32881 3286 32898
intro 32899
gen 32900
mp 382 3286 32901
intro 32902
dne 32903
intro 32904
gen 32905
gen 32906
gen 32907
mp 391 32877 32908
intro 32909
+ 1593 1
= 32911 69
imp 32912 89
all 32913
imp 32914 89
= 32911 5
imp 32916 89
all 32917
imp 32918 89
imp 32919 370
imp 1597 32920
spec 4513 1593 4514
spec 32921 59 32922
= 51 1593
imp 3412 370
spec 125 51 3286
spec 32925 1593 32926
mp 32924 32927 20161
mp 1597 32923 32928
= 32911 163
imp 32930 89
all 32931
imp 32932 89
imp 370 32933
imp 611 32934
= 28215 1149
imp 32936 89
all 32937
imp 32938 89
imp 123 32939
imp 485 32940
all 32941
spec 28230 5 28231
spec 32942 51 32943
spec 32935 1 32944
mp 366 32945 3286
mp 370 32946 3286
mp 32915 32929 32947
intro 32948
intro 32949
gen 32950
gen 32951
mp 378 32910 32952
intro 32953
gen 24561
mp 362 32954 32955
intro 32956
= 0 265
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
imp 263 32962
imp 32963 89
= 0 315
imp 32965 89
all 32966
imp 32967 89
imp 32968 89
imp 313 32969
imp 32970 89
imp 2518 32971
imp 2518 89
= 0 329
imp 32974 89
all 32975
imp 32976 89
imp 32977 89
imp 328 32978
imp 32979 89
imp 32973 32980
imp 32981 89
imp 32972 32982
imp 32983 89
imp 26730 32984
imp 276 32985
all 32986
all 32987
imp 32964 89
imp 32988 32989
imp 32990 89
imp 32991 89
imp 32964 32992
imp 32993 89
imp 32994 89
all 32995
imp 32996 89
spec 354 0 3286
* 51 0
s 32999
= 257 33000
imp 33001 89
all 33002
imp 33003 89
* 1 33000
+ 33005 0
= 0 33006
imp 33007 89
all 33008
imp 33009 89
imp 33010 89
imp 33004 33011
imp 33012 89
* 183 0
s 33014
= 7 33015
imp 33016 89
all 33017
imp 33018 89
* 1 33015
+ 33020 5
= 0 33021
imp 33022 89
all 33023
imp 33024 89
imp 33025 89
imp 33019 33026
imp 33027 89
* 307 0
s 33029
= 306 33030
imp 33031 89
all 33032
imp 33033 89
* 1 33030
+ 33035 6
= 0 33036
imp 33037 89
all 33038
imp 33039 89
imp 33040 89
imp 33034 33041
imp 33042 89
imp 901 33043
= 7 33030
imp 33045 89
all 33046
imp 33047 89
+ 33035 5
= 0 33049
imp 33050 89
all 33051
imp 33052 89
imp 33053 89
imp 33048 33054
imp 33055 89
imp 902 33056
imp 33057 89
imp 33044 33058
imp 33059 89
imp 33028 33060
imp 276 33061
all 33062
all 33063
imp 33013 89
imp 33064 33065
imp 33066 89
imp 33067 89
imp 33013 33068
imp 33069 89
spec 32995 0 3286
= 3321 33000
spec 33002 0 3286
= 1 33000
= 33000 208
mul0 51
law 33076
refl 33000
law 33078
subst 33075 32999 0 33077 33079
subst 33074 33000 51 33080 33079
subst 20157 51 33000 33081 3325
mp 33072 33073 33082
intro 33083
mp 33004 3286 33084
* 0 33000
+ 33086 0
= 0 33087
spec 33008 0 3286
= 1 33087
= 33087 1
= 33087 4532
= 33086 1
* 0 51
spec 49 51 3286
= 33086 48
refl 33086
law 33097
subst 33096 33000 51 33080 33098
subst 33093 33094 0 33095 33099
refl 33087
law 33101
subst 33092 33086 0 33100 33102
subst 33091 4026 0 4031 33103
subst 33090 33087 0 33104 33102
mp 33088 33089 33105
intro 33106
mp 33010 33085 33107
intro 33108
mp 33013 3286 33109
mp 33064 3286 26753
mp 33013 33111 33109
intro 33112
mp 33067 33110 33113
intro 33114
mp 33070 33071 33115
intro 33116
mp 32997 32998 33117
intro 33118
gen 33119
mp 357 32957 33120
intro 33121
mp 201 3286 20785
intro 33123
dne 33124
intro 33125
gen 33126
gen 33127
mp 256 33122 33128
intro 33129
mp 219 20237 18053
spec 32770 1 32771
subst 1068 1 5 3286 3298
mp 119 33132 33133
mp 123 3286 33134
intro 33135
mp 1546 33131 33136
intro 33137
gen 33138
gen 33139
mp 252 33130 33140
intro 33141
= 236 235
= 235 14636
imp 33144 15009
imp 17287 33145
= 14636 236
imp 33147 1192
imp 17379 33148
all 33149
spec 241 5 3286
spec 33150 17 33151
spec 33146 1 33152
mp 501 33153 19097
= 1 10733
refl 235
law 33156
subst 33155 235 236 3286 33157
mp 33143 33154 33158
subst 1047 5 17 33159 5195
mp 37 3286 33160
intro 33161
= 14636 235
imp 33163 16258
imp 147 33164
* 142 208
= 33166 236
imp 33167 21616
imp 17312 33168
all 33169
spec 241 17 3286
spec 33170 5 33171
spec 33165 1 33172
mp 132 33173 3286
mp 237 33174 3286
mp 37 3286 33175
intro 33176
mp 19092 33162 33177
intro 33178
dne 33179
intro 33180
gen 33181
gen 33182
gen 33183
mp 245 33142 33184
intro 33185
= 20056 0
= 142 143
= 1 19713
refl 9434
law 33190
subst 33189 9434 127 19717 33191
subst 33188 0 1 3457 33192
subst 5515 128 17 3286 33193
intro 33194
= 32492 0
= 10866 0
imp 33197 206
spec 233 64 3286
spec 33198 1 33199
+ 5943 5
= 33201 1
= 1 32622
mulS 1 5
law 33204
refl 20056
law 33206
subst 33203 20056 32492 33205 33207
subst 33202 20056 0 3286 33208
mp 33196 33200 33209
mp 206 33195 33210
intro 33211
+ 10733 20056
+ 10733 0
= 33213 33214
+ 1 32622
= 33216 4532
= 32622 0
imp 33217 33218
+ 1 32627
= 33220 13
= 32627 5
imp 33221 33222
all 33223
spec 46 20056 3286
spec 33224 0 33225
spec 33219 10733 33226
* 142 183
+ 33228 32622
= 33229 1
* 128 6
* 9848 183
= 33232 1
* 17 6
* 127 183
= 33235 1
+ 33228 0
= 1 33237
add0 10733
law 33239
refl 33214
law 33241
subst 33238 33214 10733 33240 33242
= 1 33228
refl 10733
law 33245
subst 33244 10733 33234 3286 33246
subst 33236 10733 33214 33243 33247
= 33232 10735
refl 33231
law 33250
subst 33249 128 17 3286 33251
subst 33233 33234 33214 33248 33252
+ 8964 127
+ 64 33254
+ 1 33255
= 1 33232
* 8262 4759
* 10115 8258
= 33259 1
+ 10751 33254
+ 10753 1
= 33262 10867
spec 22 64 10133
spec 33263 33254 33264
* 127 4759
+ 10786 33266
* 142 8258
+ 10789 33268
= 33269 1
+ 10751 33266
+ 10753 33268
= 33272 33262
= 33268 1
spec 10091 8964 10092
+ 4339 163
+ 14241 161
= 33277 1
+ 127 163
+ 142 161
= 33280 143
refl 33279
law 33282
subst 33281 163 8964 11868 33283
= 33277 19697
spec 53 127 3286
refl 33276
law 33287
subst 33285 4339 127 33286 33288
subst 33278 33279 8965 33284 33289
* 142 257
+ 14241 1151
= 33291 33292
spec 31228 51 31229
spec 33293 5 33294
subst 33274 33276 8965 33290 33295
subst 33274 8965 33254 33275 33296
refl 33271
law 33298
subst 33273 33266 33254 33297 33299
+ 1 33268
= 33269 33301
refl 33267
law 33303
subst 33302 10786 10751 10808 33304
subst 33270 33271 33261 33300 33305
* 10115 1
+ 59 1151
= 33307 33308
spec 79 127 28724
spec 33309 4759 33310
subst 33260 33267 33261 33306 33311
subst 33260 33261 33256 33265 33312
* 8262 6
* 10115 183
= 33315 33307
refl 33314
law 33317
subst 33316 6 4759 8303 33318
subst 33249 128 8262 10093 33251
subst 33233 33314 33258 33319 33320
subst 33233 33258 33256 33313 33321
subst 33257 33231 33256 33322 33251
+ 33254 10751
+ 2265 142
+ 33325 10753
= 33326 1
+ 64 127
+ 1 33328
+ 8964 33329
+ 5943 142
+ 5 33331
+ 2265 33332
= 33333 1
+ 8964 33328
+ 1 33335
+ 2265 33331
+ 5 33337
= 33338 8
+ 2265 10866
+ 5943 11796
= 33340 33341
spec 11811 64 11812
spec 33342 127 33343
refl 33336
law 33345
subst 33339 33335 33255 33344 33346
spec 11811 1 11812
spec 30459 33328 33348
subst 33334 33336 33256 33347 33349
+ 127 10751
+ 8964 33351
+ 142 10753
+ 2265 33353
= 33354 11796
= 33353 1
+ 127 64
+ 1 33357
+ 142 5943
+ 5 33359
= 33360 8
spec 10091 64 10092
refl 33358
law 33363
subst 33361 33357 33328 33362 33364
spec 9831 64 29031
subst 33356 33358 33329 33365 33366
refl 33352
law 33368
subst 33355 33351 33329 33367 33369
+ 33325 1
+ 2265 143
= 33371 33372
+ 2911 5
+ 33374 1
= 33375 11807
all 33376
spec 23 8964 3286
spec 33377 127 33378
spec 33373 10751 33379
subst 33327 33352 33330 33370 33380
subst 33327 33330 33256 33350 33381
+ 33254 20056
+ 33325 32622
= 33384 33371
= 32622 1
= 32622 59
subst 33387 6 4759 8303 33207
subst 33386 10786 10751 10808 33388
refl 33383
law 33390
subst 33385 20056 10751 33389 33391
= 33229 33216
= 33228 1
= 33228 1151
subst 33395 6 4759 8303 33246
subst 33394 33266 33254 33297 33396
refl 33213
law 33398
subst 33393 10733 33254 33397 33399
subst 33230 33383 33324 33392 33400
subst 33230 33324 33256 33382 33401
subst 33230 33256 33231 33323 33402
subst 33230 33231 33214 33253 33403
mp 33215 33227 33404
mp 33187 33212 33405
mp 16258 3286 33406
intro 33407
gen 33408
mp 131 3286 33409
intro 33410
dne 33411
intro 33412
intro 33413
gen 33414
gen 33415
gen 33416
mp 242 33186 33417
intro 33418
= 13792 0
= 208 0
imp 33420 33421
imp 232 33422
all 33423
= 4532 0
imp 33425 18077
ind 232
mp 33426 33427 18090
= 9 0
nz 8
law 33430
addS 5 1
law 33432
subst 13794 13792 9 33433 13798
subst 13791 13792 0 3286 33434
mp 33429 33431 33435
intro 33436
dne 33437
intro 33438
intro 33439
gen 33440
mp 33424 33428 33441
gen 33442
mp 234 33419 33443
intro 33444
spec 16677 1 16678
spec 5582 5 33446
spec 25487 1 25488
mp 123 33448 3286
mp 202 33449 3286
mp 201 33447 33450
mp 219 33451 3286
mp 19379 19380 33452
intro 33453
dne 33454
intro 33455
intro 33456
gen 33457
gen 33458
mp 230 33445 33459
intro 33460
mp 207 32246 3286
spec 1667 1 3286
+ 675 5
= 33464 1
= 1 148
refl 150
law 33467
subst 33466 150 17 3286 33468
subst 1028 17 150 33469 10630
= 33464 143
+ 9771 1
+ 9824 5
= 33473 1
+ 9824 1
= 33475 10098
spec 4763 127 4764
spec 33476 1 33477
subst 33474 9827 10082 10096 33478
= 33464 13
refl 779
law 33481
subst 33480 424 9771 19727 33482
subst 33465 33472 10082 33479 33483
subst 33465 10082 10079 10113 33484
subst 33471 208 5 24681 33485
subst 33465 150 17 33470 33486
mp 5573 33463 33487
intro 33488
mp 1669 3286 33489
intro 33490
gen 33491
mp 211 33462 33492
intro 33493
dne 33494
mp 5576 3286 33495
intro 33496
= 127 128
subst 33498 0 1 3457 9440
subst 16393 25 5 3286 33499
mp 37 3286 33500
intro 33501
dne 33502
mp 5576 3286 33503
intro 33504
mp 207 33497 33505
intro 33506
dne 33507
mp 5576 3286 33508
intro 33509
gen 33510
mp 122 3286 33511
intro 33512
dne 33513
intro 33514
intro 33515
gen 33516
gen 33517
mp 226 33461 33518
intro 33519
= 8 183
imp 33521 89
all 33522
imp 33523 89
imp 253 33524
all 33525
imp 221 33526
all 33527
imp 112 89
imp 33529 1112
all 33530
ind 221
mp 112 3286 3424
intro 33533
dne 33534
intro 33535
gen 33536
mp 33531 33532 33537
spec 189 17 12356
spec 19094 1 3286
imp 749 23746
spec 190 17 3286
spec 33541 1 33542
mp 136 33543 3286
subst 16674 208 5 24681 33544
mp 5576 3286 33545
intro 33546
mp 413 33540 33547
mp 405 33539 33548
subst 32610 208 5 24681 33549
mp 14877 3286 33550
intro 33551
gen 33552
mp 211 33462 33553
intro 33554
dne 33555
mp 33524 3286 33556
intro 33557
spec 112 6 3286
subst 19929 0 1 3457 33559
mp 33524 3286 33560
intro 33561
mp 207 33558 33562
intro 33563
dne 33564
intro 33565
gen 33566
intro 33567
gen 33568
mp 33528 33538 33569
mp 222 33520 33570
intro 33571
imp 33421 89
= 6 208
imp 33574 89
all 33575
imp 33576 89
imp 33573 33577
imp 213 33578
all 33579
imp 18077 89
= 0 208
imp 33582 89
all 33583
imp 33584 89
imp 33581 33585
ind 213
mp 18077 3286 3464
intro 33588
dne 33589
intro 33590
mp 33586 33587 33591
= 208 208
spec 33575 1 3286
refl 208
law 33595
mp 33593 33594 33596
intro 33597
intro 33598
intro 33599
gen 33600
mp 33580 33592 33601
mp 214 33572 33602
intro 33603
mp 201 33447 3286
spec 125 1 3286
spec 124 5 33606
mp 1068 33607 22124
mp 219 33605 33608
mp 19379 19380 33609
intro 33610
intro 33611
gen 33612
gen 33613
mp 205 33604 33614
intro 33615
nz 1
law 33617
= 13792 4534
= 10922 4532
imp 33620 12269
+ 1 183
= 33622 13
= 183 5
imp 33623 33624
all 33625
spec 46 208 3286
spec 33626 0 33627
spec 33621 5 33628
subst 30937 5 4534 9444 3286
subst 13795 10855 7 30947 13800
subst 13795 7 4534 33630 33631
mp 33619 33629 33632
mp 33421 33618 33633
mp 89 3286 33634
intro 33635
gen 33636
mp 194 3286 33637
intro 33638
dne 33639
intro 33640
gen 33641
mp 197 33616 33642
intro 33643
spec 18923 1 3286
+ 424 5
= 33646 208
subst 1047 5 25 17765 5195
= 33646 1
+ 51 42
s 25
s 150
= 1 33652
= 33652 1
+ 42 51
+ 1296 51
= 33656 1
+ 1 8258
spec 10120 17 10122
+ 1 8286
+ 5 9800
= 33661 8
refl 33660
law 33663
subst 33662 8286 8258 9799 33664
= 22751 10769
spec 22 17 10133
spec 33666 51 33667
subst 33657 33660 33658 33665 33668
subst 33657 33658 33650 33659 33669
s 42
= 1 33656
+ 42 0
s 33673
+ 1296 0
s 33675
= 33676 208
add0 42
law 33678
refl 33674
law 33680
subst 33677 33673 42 33679 33681
addS 42 0
law 33683
subst 33657 33674 33671 33682 33684
refl 33655
law 33686
subst 33672 33655 33671 33685 33687
= 33652 208
refl 33651
law 33690
subst 33689 25 42 22331 33691
subst 33654 33671 33655 33688 33692
subst 33654 33655 33650 33670 33693
subst 33653 33651 33650 33694 33691
+ 9771 5
= 33696 1
+ 51 150
= 33698 257
refl 10780
law 33700
subst 33699 25 42 22331 33701
= 33472 9827
spec 4763 17 4764
spec 33703 1 33704
subst 33697 10780 33650 33702 33705
= 33646 13
refl 184
law 33708
subst 33707 183 8258 9814 33709
subst 33649 10779 33650 33706 33710
subst 33649 33650 33651 33695 33711
subst 33647 25 5 33648 33712
mp 185 33645 33713
intro 33714
mp 18925 3286 33715
intro 33716
gen 33717
mp 122 3286 33718
intro 33719
dne 33720
intro 33721
gen 33722
gen 33723
mp 191 33644 33724
intro 33725
spec 145 1 3286
+ 128 5
= 33728 18
= 9849 128
= 9848 127
imp 33730 33731
= 22866 8
= 17725 5
imp 33733 33734
all 33735
spec 40 128 3286
spec 33736 17 33737
spec 33732 5 33738
+ 9848 17
= 33740 1
+ 1 1296
+ 148 5
= 1 33743
= 33743 1
+ 1234 5
= 33746 1
+ 5 8262
spec 32 127 10773
+ 17 9848
= 33750 25
refl 10769
law 33752
subst 33751 128 8262 10093 33753
+ 17 143
= 22760 33755
spec 20678 127 20679
spec 33756 1 33757
subst 33747 10769 33748 33754 33758
subst 33747 33748 33742 33749 33759
= 33743 13
refl 174
law 33762
subst 33761 150 1296 22615 33763
subst 33745 22751 33742 33760 33764
subst 33744 174 33742 33765 33763
+ 8262 5
+ 10115 17
= 33768 1
+ 1 150
+ 5 148
= 33771 8
refl 33770
law 33773
subst 33772 150 1296 22615 33774
spec 10132 5 10134
subst 33769 33770 33742 33775 33776
= 33740 42
refl 33728
law 33779
subst 33778 128 8262 10093 33780
subst 33741 33767 33742 33777 33781
subst 33741 33742 174 33766 33782
subst 33741 174 18 3286 33783
mp 33729 33739 33784
mp 129 33727 33785
intro 33786
mp 147 3286 33787
intro 33788
gen 33789
mp 177 3286 33790
intro 33791
dne 33792
intro 33793
gen 33794
gen 33795
gen 33796
mp 182 33726 33797
intro 33798
= 19628 161
imp 33800 89
all 33801
imp 33802 89
= 19640 7156
imp 33804 89
all 33805
imp 33806 89
+ 8964 1151
+ 7156 33808
= 33809 161
spec 33805 33808 3286
+ 2265 64
+ 6462 33812
= 33813 8246
= 1 22874
refl 593
law 33816
subst 33815 593 142 3286 33817
subst 4434 142 593 33818 8254
* 22874 5
+ 2265 33820
+ 6462 33821
* 22874 1
= 33822 33823
= 1 9848
subst 33825 128 17 3286 9921
subst 1028 17 128 33826 10630
= 33822 1
+ 8964 2911
+ 5516 33829
+ 64 33830
* 593 128
* 22874 9848
= 1 33833
= 33833 1
* 22668 8262
+ 17 292
* 33837 10115
= 33838 1
+ 64 8964
+ 5516 2911
+ 33840 33841
+ 5943 2265
+ 15789 6450
+ 33843 33844
= 33845 1
+ 8964 33841
+ 64 33847
+ 2265 33844
+ 5943 33849
= 33850 10866
+ 2265 23156
+ 15789 11796
= 33852 33853
spec 11811 5516 11812
spec 33854 2911 33855
refl 33848
law 33857
subst 33851 33847 33830 33856 33858
+ 33843 1
= 33860 33341
spec 10910 8964 10911
spec 33861 33841 33862
subst 33846 33848 33831 33859 33863
* 5 8262
* 490 8262
+ 33865 33866
* 17 10115
* 292 10115
+ 33868 33869
= 33870 1
+ 33840 33866
+ 33843 33869
= 33873 33860
= 33869 1
+ 1238 7156
+ 1393 6462
= 33877 1
+ 5516 7156
+ 15789 6462
= 33880 23156
refl 33879
law 33882
subst 33881 7156 2911 7159 33883
+ 1 6462
= 33877 33885
refl 33876
law 33887
subst 33886 1238 5516 7221 33888
subst 33878 33879 33841 33884 33889
spec 24358 1 24359
spec 10356 127 33891
subst 33875 33876 33841 33890 33892
refl 33872
law 33894
subst 33874 33866 33841 33893 33895
+ 1 33869
= 33870 33897
= 33868 1
+ 59 8964
+ 69 2265
= 33901 11797
refl 33900
law 33903
subst 33902 59 64 6554 33904
spec 18247 1 18248
spec 72 127 33906
subst 33899 33900 33840 33905 33907
refl 33867
law 33909
subst 33898 33865 33840 33908 33910
subst 33871 33872 33842 33896 33911
* 33837 1
+ 70 1395
= 33913 33914
* 150 1
+ 379 59
= 33916 33917
all 33918
spec 80 5 3286
spec 33919 490 33920
spec 33915 8262 33921
subst 33839 33867 33842 33912 33922
subst 33839 33842 33831 33864 33923
* 22668 128
* 33837 9848
= 33926 33913
refl 33925
law 33928
subst 33927 128 8262 10093 33929
* 1 9848
= 33833 33931
spec 22400 5 22401
refl 33832
law 33934
subst 33932 593 22668 33933 33935
subst 33835 33925 33836 33930 33936
subst 33835 33836 33831 33924 33937
subst 33834 33832 33831 33938 33935
+ 5516 8964
+ 64 33940
+ 2911 33941
+ 15789 2265
+ 5943 33943
+ 6450 33944
= 33945 1
+ 2911 33940
+ 64 33947
+ 6450 33943
+ 5943 33949
= 33950 10866
= 33949 1
+ 2911 8964
+ 5516 33953
+ 6450 2265
+ 15789 33955
= 33956 23156
+ 6450 1
+ 1 6450
= 33958 33959
spec 15 2911 3286
spec 33960 8964 33961
refl 33954
law 33963
subst 33957 33953 33829 33962 33964
+ 6450 23156
+ 15789 33958
= 33966 33967
+ 2900 8
+ 2900 1
+ 5 33970
= 33969 33971
all 33972
spec 34 2911 3286
spec 33973 5516 33974
spec 33968 8964 33975
subst 33952 33954 33830 33965 33976
refl 33948
law 33978
subst 33951 33947 33830 33977 33979
+ 6450 10866
+ 5943 33958
= 33981 33982
spec 33973 64 33974
spec 33983 33940 33984
subst 33946 33948 33831 33980 33985
* 593 1
+ 8964 33987
+ 2911 33988
+ 6450 33821
= 33990 33958
= 33821 1
+ 64 5516
+ 8964 33993
+ 5943 15789
+ 2265 33995
= 33996 1
+ 8964 5516
+ 64 33998
+ 2265 15789
+ 5943 34000
= 34001 10866
spec 11798 5516 11799
refl 33999
law 34004
subst 34002 33998 33940 34003 34005
spec 33342 5516 33343
subst 33997 33999 33941 34006 34007
= 33821 11796
= 33820 1
* 22668 1
* 33837 5
= 34012 1
+ 59 1238
+ 69 1393
= 34015 1
+ 64 1238
+ 5943 1393
= 34018 10866
refl 34017
law 34020
subst 34019 1238 5516 7221 34021
= 34015 24329
refl 34014
law 34024
subst 34023 59 64 6554 34025
subst 34016 34017 33993 34022 34026
spec 33915 1 33921
subst 34013 34014 33993 34027 34028
= 33820 64
refl 33987
law 34031
subst 34030 593 22668 33933 34032
subst 34010 34011 33993 34029 34033
refl 33988
law 34035
subst 34009 33987 33993 34034 34036
subst 33992 33994 33941 34008 34037
refl 33989
law 34039
subst 33991 33988 33941 34038 34040
+ 1 33821
= 33822 34042
+ 7156 33988
refl 34044
law 34045
subst 34043 7156 2911 7159 34046
subst 33828 33989 33942 34041 34047
subst 33828 33942 33831 33986 34048
subst 33828 33831 33832 33939 34049
subst 33824 128 17 33827 34050
subst 33814 593 142 33819 34051
mp 33810 33811 34052
intro 34053
mp 33807 3286 34054
intro 34055
gen 34056
mp 131 3286 34057
intro 34058
dne 34059
mp 33803 3286 34060
intro 34061
gen 34062
mp 146 3286 34063
intro 34064
dne 34065
intro 34066
intro 34067
gen 34068
gen 34069
gen 34070
gen 34071
mp 173 33799 34072
intro 34073
+ 2862 1
= 34075 148
imp 34076 89
all 34077
imp 34078 89
+ 2865 1
= 34080 2862
imp 34081 89
all 34082
imp 34083 89
+ 2862 8
= 34085 148
spec 34082 8 3286
+ 2865 18
= 34088 8262
= 34088 22875
= 34088 1
+ 5 9821
+ 1 34092
+ 593 128
+ 22874 9848
= 1 34095
= 34095 1
+ 22668 8262
+ 33837 10115
= 34099 1
+ 1 9821
+ 5 34101
spec 32 9821 10773
+ 490 8262
+ 5 34104
+ 292 10115
+ 17 34106
= 34107 25
= 34106 1
+ 1 2862
+ 5 2865
= 34111 8
spec 22400 127 22401
refl 34110
law 34114
subst 34112 2862 9821 34113 34115
+ 636 8
+ 5 16651
= 34117 34118
all 34119
spec 34 490 3286
spec 34120 1 34121
spec 9791 127 34122
subst 34109 34110 34101 34116 34123
refl 34105
law 34125
subst 34108 34104 34101 34124 34126
+ 33837 1
+ 17 9789
= 34128 34129
spec 20678 490 20679
spec 34130 8262 34131
subst 34100 34105 34102 34127 34132
subst 34100 34102 34093 34103 34133
+ 22668 128
+ 33837 9848
= 34136 34128
refl 34135
law 34138
subst 34137 128 8262 10093 34139
+ 1 9848
= 34095 34141
refl 34094
law 34143
subst 34142 593 22668 33933 34144
subst 34097 34135 34098 34140 34145
subst 34097 34098 34093 34134 34146
subst 34096 34094 34093 34147 34144
+ 9821 13
+ 23123 8465
= 34150 1
+ 1 22668
+ 127 34152
+ 5 33837
+ 142 34154
= 34155 1
+ 127 22668
+ 1 34157
+ 142 33837
+ 5 34159
= 34160 8
+ 142 25
= 34162 33755
spec 10103 5 10104
spec 34163 490 34164
refl 34158
law 34166
subst 34161 34157 34092 34165 34167
spec 9831 22668 29031
subst 34156 34158 34093 34168 34169
+ 490 13
+ 127 34171
+ 292 8465
+ 142 34173
= 34174 143
= 34173 1
+ 1 593
+ 5 22874
= 34178 8
refl 34177
law 34180
subst 34179 593 22668 33933 34181
spec 9791 5 34122
subst 34176 34177 34152 34182 34183
refl 34172
law 34185
subst 34175 34171 34152 34184 34186
+ 23123 1
+ 142 9789
= 34188 34189
= 24121 10100
all 34191
spec 23 127 3286
spec 34192 490 34193
spec 34190 13 34194
subst 34151 34172 34153 34187 34195
subst 34151 34153 34093 34170 34196
+ 9821 8
+ 23123 18
= 34199 34188
refl 34198
law 34201
subst 34200 8 13 10892 34202
+ 1 18
= 34088 34204
refl 34085
law 34206
subst 34205 2862 9821 34113 34207
subst 34091 34198 34149 34203 34208
subst 34091 34149 34093 34197 34209
subst 34091 34093 34094 34148 34210
subst 34090 128 17 33827 34211
subst 34089 593 142 33819 34212
mp 34086 34087 34213
intro 34214
mp 34084 3286 34215
intro 34216
gen 34217
mp 131 3286 34218
intro 34219
dne 34220
mp 34079 3286 34221
intro 34222
gen 34223
mp 146 3286 34224
intro 34225
dne 34226
intro 34227
intro 34228
gen 34229
gen 34230
gen 34231
gen 34232
mp 160 34074 34233
intro 34234
= 9829 17
spec 19076 8 3286
+ 490 18
= 34238 1
= 34238 13
= 1 17725
subst 34241 9848 127 3286 26355
subst 2948 127 9848 34242 10738
+ 1 10115
+ 17725 5
= 1 34245
= 34245 1
+ 22772 5
= 34248 1
+ 5 10090
spec 32 142 10773
+ 17 593
= 34252 25
spec 9779 1 9780
refl 9830
law 34255
subst 34253 143 10090 34254 34256
+ 17 9777
= 22773 34258
spec 20678 142 20679
spec 34259 1 34260
subst 34249 9830 34250 34257 34261
subst 34249 34250 34244 34251 34262
= 34245 13
spec 9779 5 9780
refl 9849
law 34266
subst 34264 9848 10115 34265 34267
subst 34247 10131 34244 34263 34268
subst 34246 9849 34244 34269 34267
+ 142 13
+ 490 8465
= 34272 1
+ 5 17725
= 34274 8
refl 34141
law 34276
subst 34275 9848 10115 34265 34277
spec 9792 1 9793
spec 10102 5 34279
subst 34273 34141 34244 34278 34280
= 34238 9777
refl 9829
law 34283
subst 34282 8 13 10892 34284
subst 34239 34271 34244 34281 34285
subst 34239 34244 9849 34270 34286
subst 34240 9848 127 34243 34287
subst 34239 128 17 33827 34288
mp 34236 34237 34289
intro 34290
mp 19078 3286 34291
intro 34292
gen 34293
mp 131 3286 34294
intro 34295
dne 34296
mp 17379 3286 34297
intro 34298
gen 34299
mp 131 3286 34300
intro 34301
dne 34302
intro 34303
intro 34304
gen 34305
gen 34306
gen 34307
mp 141 34235 34308
intro 34309
spec 121 0 3286
= 8289 1
subst 34312 5 1 3286 8293
mp 18083 34311 34313
intro 34314
intro 34315
gen 34316
gen 34317
mp 126 34310 34318
intro 34319
= 3310 208
spec 115 51 3286
subst 2094 208 257 4548 33596
subst 4531 257 208 34323 4528
mp 34321 34322 34324
intro 34325
gen 34326
mp 118 34320 34327
intro 34328
spec 110 1 3286
mp 3 34330 10601
intro 34331
gen 34332
mp 113 34329 34333
intro 34334
= 4532 1
spec 105 0 3286
mp 34336 34337 4538
intro 34338
gen 34339
mp 108 34335 34340
intro 34341
= 3317 0
spec 100 0 3286
mul0 1
law 34345
mp 34343 34344 34346
intro 34347
gen 34348
mp 103 34342 34349
intro 34350
spec 95 1 3286
mp 56 34352 17134
intro 34353
gen 34354
mp 98 34351 34355
intro 34356
spec 90 51 3286
mp 53 34358 4326
intro 34359
gen 34360
mp 93 34357 34361
intro 34362
* 69 208
* 17 236
= 34364 34365
imp 84 34366
all 34367
* 59 0
* 5 3317
= 34369 34370
ind 84
* 69 0
= 34373 1
= 10562 70
= 1 10561
refl 3317
law 34377
subst 34376 3317 0 34346 34378
subst 34375 0 3317 34379 10567
subst 3418 10561 34370 34380 10568
mul0 59
law 34382
subst 34374 0 34370 34381 34383
mp 34371 34372 34384
* 474 6
= 34386 1
+ 82 69
* 474 5
+ 34389 474
= 34390 1
+ 83 69
+ 31543 474
= 34393 1
+ 59 5
* 17 34395
+ 69 17
* 127 34397
= 34398 379
= 1 33234
mulS 5 1
law 34401
refl 236
law 34403
subst 34400 236 34395 34402 34404
refl 34396
law 34406
subst 34399 34395 236 34405 34407
= 1 34398
* 127 980
+ 31543 379
= 34410 34411
spec 29411 59 29412
spec 34412 5 34413
subst 34409 34396 34392 34414 34407
subst 34394 34396 34365 34408 34415
= 34390 30754
refl 34388
law 34418
subst 34417 82 83 3286 34419
subst 34391 34392 34365 34416 34420
mulS 69 1
law 34422
subst 34387 34388 34365 34421 34423
intro 34424
gen 34425
mp 34368 34385 34426
gen 34427
gen 34428
mp 87 34363 34429
intro 34430
* 1269 5
= 34432 1
* 1 18
* 5 1269
= 34435 1
+ 6551 64
+ 8964 5943
= 34438 1
+ 70 64
+ 163 5943
= 34441 23314
spec 66 1 3286
spec 65 5 34443
refl 34440
law 34445
subst 34442 64 59 34444 34446
= 34438 9041
spec 65 17 34443
refl 34437
law 34450
subst 34448 6551 70 34449 34451
subst 34439 34440 77 34447 34452
* 5 128
+ 8964 59
= 34454 34455
spec 73 17 10805
spec 34456 5 34457
subst 34436 34437 77 34453 34458
* 1269 1
* 1 1269
= 34460 34461
spec 66 18 3286
spec 34462 1 34463
subst 34433 34434 77 34459 34464
gen 34465
gen 34466
gen 34467
mp 81 34431 34468
intro 34469
* 17 13792
+ 69 235
= 34471 34472
imp 72 34473
all 34474
* 5 4532
+ 59 10561
= 34476 34477
ind 72
* 17 4534
= 34480 1
+ 59 0
+ 69 0
= 34483 980
refl 34482
law 34485
subst 34484 0 10561 10568 34486
= 1 34483
add0 59
law 34489
subst 34488 34482 59 34490 34486
subst 17203 34482 34477 34487 34491
= 34480 70
refl 34476
law 34494
subst 34493 4532 1 4538 34495
subst 34481 59 34477 34492 34496
mp 34478 34479 34497
* 127 13793
= 34499 1
* 17 9
* 127 13780
= 34502 1
+ 68 17
* 127 18
+ 34505 127
= 34506 1
+ 71 17
+ 474 163
+ 34509 127
= 34510 1
+ 70 17
+ 69 34512
+ 163 127
+ 474 34514
= 34515 1001
mulS 17 1
law 34517
subst 33155 235 34512 34518 33157
refl 34513
law 34520
subst 34516 34512 235 34519 34521
+ 34509 1
+ 474 23314
= 34523 34524
+ 23626 1
+ 1177 8
= 34526 34527
all 34528
spec 23 69 3286
spec 34529 70 34530
spec 34525 17 34531
subst 34511 34513 34472 34522 34532
= 34506 8262
refl 34504
law 34535
subst 34534 68 71 3286 34536
subst 34507 34508 34472 34533 34537
mulS 17 8
law 34539
subst 34503 34504 34472 34538 34540
= 34499 379
refl 34471
law 34543
subst 34542 13792 9 33433 34544
subst 34500 34501 34472 34541 34545
intro 34546
gen 34547
mp 34475 34498 34548
gen 34549
gen 34550
mp 75 34470 34551
intro 34552
= 236 9032
imp 65 34554
all 34555
= 3317 48
ind 65
= 10561 1
subst 34559 0 48 8928 34346
mp 34557 34558 34560
= 33234 1
= 34397 1
spec 62 1 3286
spec 61 5 34564
subst 9035 9032 9034 34565 9052
= 34397 42
refl 34395
law 34568
subst 34567 59 64 3286 34569
subst 34563 9034 9032 34566 34570
subst 34562 34395 9032 34571 34402
intro 34572
gen 34573
mp 34556 34561 34574
gen 34575
mp 67 34553 34576
intro 34577
* 6 208
+ 236 208
= 34579 34580
imp 61 34581
all 34582
+ 3317 0
= 32381 34584
ind 61
= 32385 1
= 1 21515
add0 3317
law 34589
refl 34584
law 34591
subst 34588 34584 3317 34590 34592
subst 3418 3317 34584 34593 34379
subst 34587 0 34584 34594 32389
mp 34585 34586 34595
* 183 6
= 34597 1
+ 23781 183
= 34599 1
+ 60 6
+ 69 5
+ 34602 183
= 34603 1
+ 60 5
s 34605
+ 34602 17
s 34607
= 34608 1
+ 34395 1
s 34610
+ 34397 5
s 34612
= 34613 1
+ 34395 208
+ 34397 6
= 34616 10922
refl 34615
law 34618
subst 34617 34395 236 34405 34619
= 1 34616
addS 34395 1
law 34622
subst 34621 34615 34611 34623 34619
subst 34614 34615 34580 34620 34624
= 34608 208
+ 34602 1
+ 980 5
= 34627 34628
+ 563 1
+ 1001 5
= 34630 34631
all 34632
spec 29 59 3286
spec 34633 1 34634
spec 34629 5 34635
refl 34606
law 34637
subst 34626 34605 34610 34636 34638
subst 34609 34611 34580 34625 34639
addS 60 5
law 34641
subst 34604 34606 34580 34640 34642
= 34599 33622
subst 34644 58 60 3286 32502
subst 34600 34601 34580 34643 34645
mulS 6 1
law 34647
subst 34598 32500 34580 34646 34648
intro 34649
gen 34650
mp 34583 34596 34651
gen 34652
mp 63 34578 34653
intro 34654
* 51 208
= 34656 208
imp 56 34657
all 34658
= 32999 0
ind 56
mp 34660 34661 33077
* 51 6
= 34663 1
+ 55 51
+ 258 51
= 34666 1
+ 55 0
s 34668
+ 258 0
s 34670
= 34671 1
subst 17133 55 1 3286 17136
= 34671 208
add0 55
law 34675
refl 34669
law 34677
subst 34674 34668 55 34676 34678
subst 34672 17126 208 34673 34679
addS 55 0
law 34681
subst 34667 34669 208 34680 34682
mulS 51 1
law 34684
subst 34664 34665 208 34683 34685
intro 34686
gen 34687
mp 34659 34662 34688
mp 57 34655 34689
intro 34690
= 4273 1
+ 3317 1
+ 10561 5
= 34694 1
= 34694 13
refl 34693
law 34697
subst 34696 3317 0 34346 34698
subst 34695 2 1 10601 34699
mulS 1 0
law 34701
subst 34692 34693 1 34700 34702
gen 34703
mp 54 34691 34704
intro 34705
* 0 208
= 34707 0
imp 49 34708
all 34709
= 1587 0
ind 49
mp 34711 34712 20147
* 0 6
= 34714 1
+ 48 0
+ 1344 0
= 34717 1
add0 48
law 34719
subst 34718 48 0 3286 34720
mulS 0 1
law 34722
subst 34715 34716 0 34721 34723
intro 34724
gen 34725
mp 34710 34713 34726
mp 50 34706 34727
intro 34728
= 128 25
imp 34730 16258
= 143 8
imp 34732 21616
all 34733
spec 40 17 3286
spec 34734 5 34735
spec 34731 1 34736
spec 14 5 4527
subst 8245 13 8 34738 3286
subst 22897 42 8 34739 22331
mp 36 34737 34740
intro 34741
gen 34742
gen 34743
gen 34744
mp 47 34729 34745
intro 34746
+ 17 208
= 34748 13792
imp 34749 37
imp 38 34750
all 34751
= 4534 4532
imp 34753 119
ind 38
subst 34312 4532 1 4538 3286
subst 1193 4534 1 34756 9444
intro 34757
mp 34754 34755 34758
= 33651 9
inj 25 8
law 34761
+ 127 6
= 34763 1
subst 34764 13792 9 33433 3286
= 1 34763
addS 17 1
law 34767
refl 34748
law 34769
subst 34766 34748 33651 34768 34770
subst 33654 34748 9 34765 34771
mp 34760 34762 34772
mp 36 3286 34773
intro 34774
intro 34775
gen 34776
mp 34752 34759 34777
gen 34778
gen 34779
mp 41 34747 34780
intro 34781
+ 127 18
= 34783 1
+ 1269 5
= 34785 1
= 1286 29273
spec 20678 17 20679
spec 34787 1 34788
= 34785 13
refl 19
law 34791
subst 34790 18 8465 22737 34792
subst 34786 12893 31 34789 34793
= 1 34785
+ 1269 1
= 34796 29272
spec 9851 5 9852
spec 34797 1 34798
subst 34795 19 20 34799 34792
subst 34784 19 31 34794 34800
gen 34801
gen 34802
gen 34803
mp 35 34782 34804
intro 34805
+ 17 13
+ 150 17
= 1 34808
spec 9851 1 9852
spec 20677 5 34810
refl 26
law 34812
subst 34809 26 34807 34811 34813
= 34783 128
refl 20
law 34816
subst 34815 8 13 10892 34817
subst 34784 34807 26 34814 34818
subst 34786 20 26 34819 34799
gen 34820
gen 34821
gen 34822
mp 30 34806 34823
intro 34824
+ 18 208
+ 17 13792
= 34826 34827
imp 21 34828
all 34829
+ 8 0
+ 5 4532
= 34831 34832
ind 21
+ 18 0
= 34835 1
= 1 4534
refl 4532
law 34838
subst 34837 4532 1 4538 34839
subst 13559 1 4532 34840 10604
add0 8
law 34842
subst 34836 8 34832 34841 34843
mp 34833 34834 34844
+ 1269 6
= 34846 1
s 19
s 34785
= 34849 1
s 20
s 34783
= 34852 1
+ 17 9
+ 127 13780
= 34855 128
refl 34854
law 34857
subst 34856 9 13792 33434 34858
= 1 34855
addS 17 8
law 34861
subst 34860 34854 34851 34862 34858
subst 34853 34854 34827 34859 34863
= 34849 208
refl 34848
law 34866
subst 34865 19 20 3286 34867
subst 34850 34851 34827 34864 34868
addS 18 1
law 34870
subst 34847 34848 34827 34869 34871
intro 34872
gen 34873
mp 34830 34845 34874
gen 34875
gen 34876
mp 24 34825 34877
intro 34878
= 13792 12870
imp 14 34880
all 34881
= 4532 2
ind 14
= 1 24111
refl 2
law 34886
subst 34885 2 1 10601 34887
subst 18083 1 2 34888 4538
mp 34883 34884 34889
spec 11 1 3286
spec 10 5 34891
subst 12872 12870 12814 34892 12878
subst 13802 8 13 3286 13804
subst 13791 12814 12870 34893 34894
subst 13795 9 12870 34895 33433
intro 34896
gen 34897
mp 34882 34890 34898
gen 34899
mp 16 34879 34900
intro 34901
+ 6 208
s 13792
= 34903 34904
imp 10 34905
all 34906
+ 208 0
= 34908 4533
ind 10
+ 6 0
= 34911 1
subst 33574 1 4532 34840 33596
add0 208
law 34914
subst 34912 208 4533 34913 34915
mp 34909 34910 34916
+ 183 6
= 34918 1
s 7
s 30935
= 34921 1
s 9
s 13780
= 34924 208
refl 34923
law 34926
subst 34925 9 13792 33434 34927
= 34921 208
refl 34920
law 34930
subst 34929 7 9 3286 34931
subst 34922 34923 34904 34928 34932
addS 6 1
law 34934
subst 34919 34920 34904 34933 34935
intro 34936
gen 34937
mp 34907 34917 34938
gen 34939
mp 12 34902 34940
intro 34941
+ 0 208
= 34943 208
imp 3 34944
all 34945
= 4026 0
ind 3
mp 34947 34948 4031
+ 0 6
= 34950 1
s 2
s 24111
= 34953 208
refl 34952
law 34955
subst 34954 2 1 3286 34956
addS 0 1
law 34958
subst 34951 34952 208 34957 34959
intro 34960
gen 34961
mp 34946 34949 34962
mp 4 34942 34963"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 11
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 6
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 11 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 6 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) → (((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) ∧ ((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))))) :=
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
