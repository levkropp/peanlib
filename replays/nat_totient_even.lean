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
s 2
v n0
+ 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
+ 1 4
* 1 6
s 13
= 12 14
imp 15 8
all 16
imp 17 8
v n2
* 4 14
+ 20 0
= 19 21
imp 22 8
all 23
imp 24 8
imp 25 8
imp 18 26
imp 27 8
s 19
+ 29 4
v n6
= 30 31
imp 32 8
all 33
imp 34 8
s 6
+ 36 4
v n3
* 29 38
s 39
= 37 40
imp 41 8
all 42
imp 43 8
v n4
* 4 40
+ 46 6
= 45 47
imp 48 8
all 49
imp 50 8
imp 51 8
imp 44 52
imp 53 8
* 6 4
v n7
= 55 56
imp 57 8
all 58
imp 59 8
= 55 38
imp 61 8
all 62
imp 63 8
= 4 1
imp 64 65
imp 60 66
all 67
s 36
+ 69 4
s 29
* 71 38
s 72
= 70 73
imp 74 8
all 75
imp 76 8
* 4 73
+ 78 36
= 45 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 77 84
imp 85 8
imp 68 86
imp 68 8
= 37 73
imp 89 8
all 90
imp 91 8
+ 78 6
= 45 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 92 98
imp 99 8
imp 88 100
imp 101 8
imp 87 102
imp 103 8
imp 54 104
imp 35 105
all 106
all 107
s 38
+ 109 4
s 45
* 111 6
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 4 113
+ 118 38
= 19 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 108 127
imp 128 8
imp 129 8
imp 28 130
imp 131 8
imp 132 8
all 133
imp 134 8
imp 135 8
all 136
imp 137 8
+ 4 4
= 6 139
imp 140 8
all 141
imp 142 8
imp 138 143
all 144
imp 11 145
all 146"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 302 212
all 549
= 298 6
imp 551 89
all 552
imp 553 89
all 554
= 7 394
imp 556 89
all 557
imp 558 89
* 394 1
+ 560 5
= 561 17
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
imp 568 89
all 569
imp 570 89
all 571
all 572
= 7 127
imp 574 89
all 575
imp 576 89
+ 69 1
= 578 127
imp 579 89
imp 577 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 302 588
all 589
all 590
= 17 0
imp 592 292
= 298 127
imp 594 89
all 595
imp 596 89
= 7 142
imp 598 89
all 599
imp 600 89
* 127 17
+ 602 1
= 603 142
imp 604 89
imp 601 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 597 610
imp 611 89
imp 593 612
imp 613 89
imp 582 614
all 615
all 616
all 617
all 618
imp 292 206
imp 443 585
imp 621 89
imp 620 622
imp 623 89
imp 624 89
all 625
imp 626 89
all 627
all 628
= 1 127
imp 592 630
+ 330 5
= 632 142
imp 633 89
all 634
imp 635 89
imp 636 89
imp 577 637
imp 638 89
imp 597 639
imp 640 89
imp 631 641
imp 642 89
imp 582 643
all 644
all 645
all 646
all 647
imp 292 515
+ 70 5
= 650 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 317 655
imp 656 89
imp 443 657
imp 658 89
imp 649 659
imp 660 89
imp 661 89
all 662
imp 663 89
all 664
all 665
= 249 0
imp 667 261
= 298 249
imp 669 89
all 670
imp 671 89
= 7 249
imp 673 89
all 674
imp 675 89
* 249 1
+ 677 5
= 678 17
imp 679 89
all 680
imp 681 89
imp 682 89
imp 676 683
imp 684 89
imp 672 685
imp 686 89
imp 668 687
imp 688 89
imp 207 259
imp 689 690
all 691
all 692
+ 1 1
= 5 694
imp 695 89
all 696
imp 697 89
= 677 5
imp 699 89
all 700
imp 701 89
imp 698 702
imp 702 698
imp 704 89
imp 703 705
imp 706 89
all 707
imp 231 89
all 709
imp 710 89
imp 711 206
all 712
= 330 18
imp 714 89
all 715
imp 716 89
imp 717 338
imp 334 718
all 719
all 720
all 721
imp 717 334
imp 338 723
all 724
all 725
all 726
+ 17 163
+ 0 330
= 728 729
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 736 291
all 737
all 738
* 142 5
+ 127 740
* 142 1
+ 17 742
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
+ 17 740
+ 127 742
= 751 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 750 759
all 760
all 761
all 762
v n5
s 764
= 435 765
imp 766 89
all 767
imp 768 89
* 434 5
+ 770 127
= 771 764
* 434 1
+ 773 17
= 774 764
imp 775 219
imp 772 776
imp 769 777
all 778
all 779
all 780
all 781
all 782
all 783
= 480 764
imp 785 89
all 786
imp 787 89
* 142 127
+ 789 17
= 790 764
imp 791 89
imp 788 792
imp 793 89
= 7 764
imp 795 89
all 796
imp 797 89
+ 740 1
= 799 764
imp 800 89
imp 798 801
imp 802 89
= 127 5
= 17 1
imp 805 89
imp 804 806
imp 807 89
imp 803 808
imp 794 809
all 810
all 811
all 812
all 813
all 814
all 815
imp 643 582
imp 614 817
imp 597 818
all 819
all 820
all 821
all 822
imp 643 579
imp 614 824
all 825
all 826
all 827
all 828
+ 142 330
= 728 830
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 661 837
all 838
all 839
all 840
+ 17 142
* 764 5
+ 842 843
+ 17 127
* 764 1
+ 845 846
= 844 847
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
+ 142 843
+ 127 846
= 855 856
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 854 863
all 864
all 865
all 866
all 867
imp 863 854
all 869
all 870
all 871
all 872
imp 291 736
all 874
all 875
+ 127 17
+ 877 742
= 741 878
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 338
imp 338 885
imp 887 89
imp 886 888
imp 889 89
all 890
all 891
all 892
+ 845 1
= 894 5
imp 895 89
all 896
imp 897 89
imp 201 898
imp 750 899
all 900
all 901
all 902
+ 5 127
= 184 904
imp 905 89
all 906
imp 907 89
imp 908 123
imp 750 909
all 910
all 911
all 912
= 184 127
imp 914 89
all 915
imp 916 89
imp 577 119
imp 917 918
imp 750 919
all 920
all 921
all 922
+ 127 843
+ 17 846
= 924 925
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
= 855 925
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 932 939
imp 863 940
all 941
all 942
all 943
all 944
+ 17 330
= 728 946
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
all 953
all 954
* 0 5
+ 127 956
+ 17 48
= 957 958
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 119
imp 119 965
imp 967 89
imp 966 968
imp 969 89
all 970
all 971
= 142 0
= 5 127
imp 973 974
= 298 764
imp 976 89
all 977
imp 978 89
= 184 764
imp 980 89
all 981
imp 982 89
+ 846 17
= 984 142
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 979 991
imp 992 89
imp 975 993
imp 994 89
imp 973 515
+ 846 5
= 997 127
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 798 1002
imp 1003 89
imp 979 1004
imp 1005 89
imp 996 1006
imp 1007 89
v n6
* 1009 5
+ 764 1010
* 1009 1
+ 142 1012
= 1011 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 119
imp 119 1020
imp 1022 89
imp 1021 1023
imp 1024 89
imp 1008 1025
imp 995 1026
all 1027
all 1028
all 1029
all 1030
all 1031
imp 592 974
+ 330 17
= 1034 142
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 917 1039
imp 1040 89
imp 597 1041
imp 1042 89
imp 1033 1043
imp 1044 89
imp 643 119
imp 1045 1046
all 1047
all 1048
all 1049
all 1050
= 650 0
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 317 1056
imp 1057 89
imp 443 1058
imp 1059 89
imp 620 1060
imp 1061 89
imp 1062 206
all 1063
all 1064
= 70 127
imp 1066 89
all 1067
imp 1068 89
imp 206 1069
imp 1069 206
imp 1071 89
imp 1070 1072
imp 1073 89
imp 661 1074
all 1075
all 1076
all 1077
+ 142 69
+ 127 70
= 1079 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 292 630
= 650 142
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 317 1093
imp 1094 89
imp 443 1095
imp 1096 89
imp 1088 1097
imp 1098 89
imp 1099 515
all 1100
imp 201 1101
imp 1087 1102
all 1103
all 1104
all 1105
imp 689 206
all 1107
imp 698 1108
imp 1108 698
imp 1110 89
imp 1109 1111
imp 1112 89
all 1113
imp 698 89
imp 689 259
all 1116
imp 1115 1117
imp 1117 1115
imp 1119 89
imp 1118 1120
imp 1121 89
all 1122
* 249 5
+ 1124 51
= 677 1125
imp 1126 89
all 1127
all 1128
imp 1128 89
imp 1130 89
all 1131
= 1125 694
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
+ 677 51
= 5 1139
imp 1140 89
all 1141
imp 1142 89
imp 1115 1143
imp 1143 1115
imp 1145 89
imp 1144 1146
imp 1147 89
all 1148
imp 702 89
imp 1143 1150
all 1151
= 17 1139
imp 1153 89
all 1154
imp 1155 89
imp 291 1156
imp 1143 1157
all 1158
all 1159
imp 535 89
imp 1161 1143
imp 267 1162
all 1163
s 249
+ 1165 1
= 1166 5
imp 1167 89
all 1168
imp 1169 89
s 1165
* 1171 1
= 1172 5
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1143 89
imp 258 1178
imp 1179 89
imp 1180 89
imp 267 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1177 1186
imp 1170 1187
all 1188
= 25 127
imp 1190 89
all 1191
imp 1192 89
imp 1193 216
imp 132 206
imp 1195 89
imp 1194 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
all 1201
all 1202
+ 127 1124
+ 17 677
= 1204 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
= 17 694
imp 1213 89
all 1214
imp 1215 89
imp 1216 698
imp 698 1216
imp 1218 89
imp 1217 1219
imp 1220 89
imp 1212 1221
imp 1221 1212
imp 1223 89
imp 1222 1224
imp 1225 89
all 1226
all 1227
= 742 5
imp 1229 89
all 1230
imp 1231 89
imp 863 1232
imp 1232 863
imp 1234 89
imp 1233 1235
imp 1236 89
imp 120 1237
all 1238
all 1239
all 1240
all 1241
imp 1198 698
all 1243
imp 1244 1221
imp 1221 1244
imp 1246 89
imp 1245 1247
imp 1248 89
imp 219 1249
all 1250
all 1251
imp 1178 698
imp 698 1178
imp 1254 89
imp 1253 1255
imp 1256 89
all 1257
imp 1156 1143
imp 1143 1156
imp 1260 89
imp 1259 1261
imp 1262 89
imp 1244 1263
imp 1263 1244
imp 1265 89
imp 1264 1266
imp 1267 89
imp 219 1268
all 1269
all 1270
imp 1143 1244
imp 1156 1272
all 1273
all 1274
imp 443 299
= 25 51
imp 1277 89
all 1278
imp 1279 89
imp 1280 206
imp 1281 89
imp 1276 1282
imp 1283 89
imp 1284 698
all 1285
imp 1161 1286
imp 267 1287
all 1288
= 5 249
imp 1290 89
imp 291 1291
imp 1143 1292
all 1293
all 1294
= 7 69
imp 1296 89
all 1297
imp 1298 89
imp 207 1299
imp 521 1300
all 1301
all 1302
* 51 5
s 1304
= 298 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 0
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
= 184 0
imp 1319 89
all 1320
imp 1321 89
* 183 127
s 1323
= 7 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 5
= 142 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
= 59 1009
imp 1338 89
all 1339
imp 1340 89
imp 510 259
imp 1341 1342
all 1343
s 6
+ 1345 1
s 183
* 1347 127
s 1348
= 1346 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 6
= 142 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1344 1362
imp 1344 89
= 7 1349
imp 1365 89
all 1366
imp 1367 89
+ 1354 5
= 142 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1364 1376
imp 1377 89
imp 1363 1378
imp 1379 89
imp 1337 1380
imp 1322 1381
all 1382
all 1383
imp 1318 89
imp 1384 1385
imp 1386 89
imp 1387 89
imp 1318 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
all 1396
= 298 69
imp 1398 89
all 1399
imp 1400 89
imp 302 1401
imp 443 1402
all 1403
all 1404
= 330 69
imp 1406 89
all 1407
imp 1408 89
imp 334 1409
all 1410
all 1411
all 1412
= 8 127
imp 1414 89
all 1415
imp 1416 89
imp 1417 258
imp 302 1418
all 1419
imp 136 89
imp 1420 1421
imp 1422 89
imp 1423 89
imp 302 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
all 1429
all 1430
* 1324 1
+ 1432 5
= 1433 142
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1328 1438
imp 1439 89
imp 1440 1337
all 1441
all 1442
all 1443
all 1444
imp 1337 89
all 1446
imp 1447 89
all 1448
all 1449
all 1450
* 5 365
s 1452
= 58 1453
imp 1454 89
all 1455
imp 1456 89
imp 302 1457
all 1458
* 602 59
* 163 70
= 1460 1461
all 1462
all 1463
all 1464
all 1465
= 298 142
imp 1467 89
all 1468
imp 1469 89
= 8 142
imp 1471 89
all 1472
imp 1473 89
= 59 764
imp 1475 89
all 1476
imp 1477 89
imp 1474 1478
imp 302 1479
all 1480
* 183 764
s 1482
* 1483 5
* 394 764
s 1485
* 1486 1
s 1487
= 1484 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 317 1495
imp 1193 1496
imp 1481 1497
imp 1470 1498
all 1499
all 1500
all 1501
all 1502
s 70
* 5 1504
+ 1505 1
* 17 1506
s 1507
s 69
* 1509 1504
= 1508 1510
all 1511
all 1512
all 1513
imp 219 510
imp 302 1515
all 1516
* 6 142
s 1518
* 1519 1
* 394 142
s 1521
* 1522 17
s 1523
= 1520 1524
imp 1525 89
all 1526
imp 1527 89
imp 577 1528
all 1529
imp 1530 89
all 1531
imp 1532 89
imp 1517 1533
imp 443 1534
all 1535
all 1536
s 560
+ 602 5
* 1538 1539
+ 17 1540
* 1 1539
+ 1542 17
* 1543 394
+ 1544 5
= 1541 1545
all 1546
all 1547
all 1548
all 1549
= 184 1522
imp 1551 89
all 1552
imp 1553 89
* 1 1522
+ 1555 17
= 764 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
* 1522 1
= 1564 5
imp 1565 89
all 1566
imp 1567 89
+ 764 5
= 1569 1556
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1554 1574
imp 1575 89
imp 1568 1576
imp 1563 1577
all 1578
all 1579
all 1580
all 1581
all 1582
= 59 142
imp 1584 89
all 1585
imp 1586 89
imp 1417 1587
imp 302 1588
all 1589
= 5 1556
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1554 1595
imp 1596 89
* 183 1009
s 1598
= 7 1599
imp 1600 89
all 1601
imp 1602 89
v n7
* 1 1599
+ 1605 5
= 1604 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1603 1611
imp 1612 89
= 127 1606
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1603 1618
imp 1619 89
imp 1613 1620
imp 983 1621
all 1622
all 1623
imp 1624 89
imp 1597 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1417 1630
imp 1590 1631
imp 597 1632
all 1633
all 1634
all 1635
all 1636
imp 1337 1474
all 1638
all 1639
all 1640
all 1641
= 184 394
imp 1643 89
all 1644
imp 1645 89
+ 560 17
= 1647 142
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
= 561 142
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 559 1659
imp 1660 89
imp 1661 119
imp 1654 1662
all 1663
all 1664
all 1665
all 1666
imp 1337 1440
all 1668
all 1669
all 1670
all 1671
= 7 1522
imp 1673 89
all 1674
imp 1675 89
+ 1555 5
= 764 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 119
imp 1563 1685
all 1686
all 1687
all 1688
all 1689
all 1690
= 143 5
imp 1692 89
all 1693
imp 1694 89
* 183 142
s 1696
= 7 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 5
= 127 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
imp 1613 1710
imp 983 1711
all 1712
all 1713
imp 1714 89
all 1715
imp 1716 89
imp 1695 1717
imp 1420 1718
imp 302 1719
all 1720
all 1721
all 1722
all 1723
s 770
= 480 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 127
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
= 184 1009
imp 1739 89
all 1740
imp 1741 89
* 183 1604
s 1743
= 7 1744
imp 1745 89
all 1746
imp 1747 89
v n8
* 1 1744
+ 1750 5
= 1749 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1748 1756
imp 1757 89
imp 1758 1337
imp 1742 1759
all 1760
all 1761
imp 1762 89
imp 1738 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
all 1771
all 1772
all 1773
all 1774
* 183 1749
s 1776
= 7 1777
imp 1778 89
all 1779
imp 1780 89
v n9
* 1 1777
+ 1783 5
= 1782 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1781 1789
imp 1790 89
imp 1791 1613
imp 983 1792
all 1793
all 1794
= 764 1703
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1701 1800
imp 1801 89
imp 1802 1613
imp 917 1803
imp 1795 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
= 59 1749
imp 1813 89
all 1814
imp 1815 89
imp 1816 1342
all 1817
imp 1818 1362
imp 1818 89
imp 1820 1376
imp 1821 89
imp 1819 1822
imp 1823 89
imp 1337 1824
imp 1742 1825
all 1826
all 1827
imp 1738 89
imp 1828 1829
imp 1830 89
imp 1831 89
imp 1318 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1587 1342
all 1841
imp 1842 89
s 1009
= 184 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 1825
all 1849
all 1850
s 434
* 1852 5
s 1853
= 480 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 127
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 89
imp 1851 1868
imp 1869 89
imp 1870 89
imp 1318 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1843 1879
imp 1840 1880
all 1881
all 1882
all 1883
= 400 1854
imp 1885 89
all 1886
imp 1887 89
+ 1859 394
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1896 89
imp 1851 1897
imp 1898 89
imp 1899 89
imp 1318 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1842 1908
imp 1840 1909
all 1910
all 1911
all 1912
imp 1840 89
all 1914
imp 1915 89
all 1916
all 1917
= 59 1604
imp 1919 89
all 1920
imp 1921 89
imp 1922 1342
all 1923
imp 1924 1362
imp 1924 89
imp 1926 1376
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1337 1930
imp 1322 1931
all 1932
all 1933
= 480 1305
imp 1935 89
all 1936
imp 1937 89
+ 1310 127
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
imp 1318 1950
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
= 184 1604
imp 1962 89
all 1963
imp 1964 89
= 59 1782
imp 1966 89
all 1967
imp 1968 89
imp 1969 1342
all 1970
imp 1971 1362
imp 1971 89
imp 1973 1376
imp 1974 89
imp 1972 1975
imp 1976 89
imp 1337 1977
imp 1965 1978
all 1979
all 1980
* 765 5
s 1982
= 480 1983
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
imp 1318 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1587 259
imp 1478 2009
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
imp 1879 2023
all 2024
all 2025
all 2026
= 435 1983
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
imp 1318 2043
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
s 1604
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 765
* 2066 5
s 2067
= 480 2068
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
imp 1318 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 261
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 258 259
imp 510 2106
all 2107
imp 1587 2106
all 2109
imp 2108 2110
imp 334 2111
all 2112
all 2113
all 2114
imp 258 1342
all 2116
imp 2108 2117
all 2118
all 2119
imp 258 258
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 510 258
imp 1587 2131
all 2132
imp 2133 89
imp 258 2134
imp 2135 89
imp 2136 89
imp 510 2137
imp 2138 89
imp 1587 258
imp 510 2140
all 2141
imp 2142 89
imp 510 2143
imp 2144 89
imp 2145 89
imp 258 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 742 127
imp 2153 89
all 2154
imp 2155 89
imp 750 932
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 1478 258
imp 1587 2163
all 2164
imp 2165 89
imp 1587 2166
imp 2167 89
imp 2168 89
imp 510 2169
imp 2170 89
imp 510 2163
all 2172
imp 2173 89
imp 1587 2174
imp 2175 89
imp 2176 89
imp 258 2177
imp 2178 89
imp 2171 2179
imp 863 2180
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
+ 742 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 1470 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 1478 2140
all 2205
imp 2206 89
imp 510 2207
imp 2208 89
imp 2209 89
imp 1587 2210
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
imp 1193 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 602 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 291 2232
all 2233
all 2234
all 2235
imp 592 89
imp 2232 291
imp 2237 2238
all 2239
all 2240
all 2241
= 330 764
imp 2243 89
all 2244
imp 2245 89
= 330 142
imp 2247 89
all 2248
imp 2249 89
imp 1478 1587
imp 1341 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 764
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
imp 119 291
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
imp 258 2293
imp 510 2294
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
= 59 602
imp 2306 89
all 2307
imp 2308 89
imp 2309 510
imp 510 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 258 2009
all 2319
imp 2309 258
imp 258 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 789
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
= 250 127
imp 2347 89
all 2348
imp 2349 89
imp 260 630
imp 1587 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 334 89
* 1782 1604
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 1782
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 1342
all 2369
imp 2370 1362
imp 2370 89
imp 2372 1376
imp 2373 89
imp 2371 2374
imp 2375 89
imp 1337 2376
imp 2362 2377
all 2378
all 2379
* 1604 764
s 2381
* 2382 5
s 2383
= 435 2384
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
imp 1318 2401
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
imp 1318 2431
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
= 435 2454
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
imp 1318 2471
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
imp 1318 2498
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
imp 1478 1342
all 2517
= 184 1749
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 1342
all 2529
imp 2530 1362
imp 2530 89
imp 2532 1376
imp 2533 89
imp 2531 2534
imp 2535 89
imp 1337 2536
imp 2522 2537
all 2538
all 2539
* 1844 5
s 2541
= 435 2542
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
imp 1318 2559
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
imp 2571 1342
all 2572
imp 2573 1362
imp 2573 89
imp 2575 1376
imp 2576 89
imp 2574 2577
imp 2578 89
imp 1337 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 1318 2586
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
imp 1318 2613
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
s 1749
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 1844
* 2634 5
s 2635
= 435 2636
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
imp 1318 2653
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
imp 1318 2680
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
* 2363 1749
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 1749 1009
+ 2708 765
s 2709
* 2710 5
s 2711
= 435 2712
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
imp 1318 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 480 2636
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
imp 1318 2753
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
imp 1318 2780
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
imp 601 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 291 89
all 2443
imp 2801 2802
imp 521 2803
all 2804
all 2805
imp 338 717
imp 334 2807
all 2808
all 2809
all 2810
= 59 877
imp 2812 89
all 2813
imp 2814 89
imp 2815 259
imp 510 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 1742 1931
all 2826
all 2827
imp 2828 1829
imp 2829 89
imp 2830 89
imp 1318 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 1742 1978
all 2840
all 2841
imp 2842 1829
imp 2843 89
imp 2844 89
imp 1318 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 1749 1009
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 764 127
s 2862
+ 2863 1
+ 1009 142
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
imp 1318 2885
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
* 764 1604
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 1825
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 764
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
imp 1318 2931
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
= 250 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 260 2948
imp 1478 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 1825
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 1318 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 1749 1604
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 1782 1749
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 1342
all 2980
imp 2981 1362
imp 2981 89
imp 2983 1376
imp 2984 89
imp 2982 2985
imp 2986 89
imp 1337 2987
imp 2974 2988
all 2989
all 2990
* 1009 764
s 2992
* 2993 5
s 2994
= 480 2995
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
imp 1318 3012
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
imp 1318 3046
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
imp 1742 2988
all 3063
all 3064
imp 3065 1829
imp 3066 89
imp 3067 89
imp 1318 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 1840 3076
all 3077
all 3078
imp 291 3079
all 3080
all 3081
imp 102 1342
all 3083
imp 3084 1362
imp 3084 89
imp 3086 1376
imp 3087 89
imp 3085 3088
imp 3089 89
imp 1337 3090
imp 1322 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 1318 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 291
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
imp 1318 3119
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
imp 1318 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 291
imp 3127 3139
all 3140
all 3141
imp 291 3142
all 3143
all 3144
imp 258 119
imp 291 3146
all 3147
all 3148
imp 2293 259
all 3150
imp 2293 89
imp 267 3152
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
imp 258 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
= 1172 17
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
hyp
imp 510 1178
imp 3178 89
imp 3179 89
imp 267 3180
imp 3181 89
imp 3182 89
all 3183
= 1166 17
imp 3185 89
all 3186
imp 3187 89
spec 1188 5 3177
mp 3188 3189 3177
mp 3176 3190 3177
imp 1284 89
all 3192
spec 1202 1 3177
spec 1201 51 3194
= 127 694
imp 3196 89
all 3197
imp 3198 89
= 677 127
imp 3200 89
all 3201
imp 3202 89
imp 3199 3203
imp 3203 3199
imp 3205 89
imp 3204 3206
spec 707 17 3177
mp 3205 3177 3177
intro 3209
intro 3210
mp 3207 3208 3211
intro 3212
dne 3213
= 677 17
imp 3215 89
all 3216
imp 3217 89
imp 291 702
imp 3218 3219
all 3220
spec 342 249 3177
spec 3221 1 3222
spec 3220 17 3223
spec 707 1 3177
mp 703 3177 3177
intro 3226
intro 3227
mp 706 3225 3228
intro 3229
dne 3230
imp 597 440
= 128 51
imp 3233 89
all 3234
imp 3235 89
imp 3236 206
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 698
spec 1288 5 3177
mp 521 3242 3177
= 70 17
imp 3244 89
all 3245
imp 3246 89
= 17 249
imp 3248 89
imp 338 3249
imp 1143 3250
spec 1294 5 3177
spec 3251 5 3252
mp 1156 3253 3177
spec 92 5 3177
mp 3247 3254 3255
mp 1291 3243 3256
spec 3241 1 3257
mp 1284 3258 3177
mp 698 3231 3259
mp 702 3224 3260
+ 765 1
= 3262 2542
imp 3263 89
all 3264
imp 3265 89
+ 2547 764
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 3274 89
imp 3116 3275
imp 3276 89
imp 3277 89
imp 1318 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
= 184 1782
imp 3287 89
all 3288
imp 3289 89
imp 3290 2580
all 3291
all 3292
* 2058 5
s 3294
= 480 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 127
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 3293 3309
imp 3310 89
imp 3311 89
imp 1318 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 291
imp 2969 3321
= 184 2363
imp 3323 89
all 3324
imp 3325 89
= 59 2523
imp 3327 89
all 3328
imp 3329 89
imp 3330 1342
all 3331
imp 3332 1362
imp 3332 89
imp 3334 1376
imp 3335 89
imp 3333 3336
imp 3337 89
imp 1337 3338
imp 3326 3339
all 3340
all 3341
* 2626 5
s 3343
= 480 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 127
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
imp 3357 89
imp 3342 3358
imp 3359 89
imp 3360 89
imp 1318 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 291
imp 3127 3370
all 3371
= 70 142
imp 3373 89
all 3374
imp 3375 89
= 435 3295
imp 3377 89
all 3378
imp 3379 89
+ 3300 142
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3388 89
imp 3293 3389
imp 3390 89
imp 3391 89
imp 1318 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 3139
all 3401
all 3402
imp 338 3403
spec 3144 5 3177
spec 3404 127 3405
mp 3376 3406 3177
spec 3372 1 3407
spec 3322 17 3408
imp 983 1381
all 3410
all 3411
* 394 5
s 3413
= 435 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 142
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
imp 3412 3428
imp 3429 89
imp 3430 89
imp 1318 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
* 5 51
spec 53 5 3177
* 1604 51
= 184 3442
imp 3443 89
all 3444
imp 3445 89
* 1749 51
= 59 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 1342
all 3452
imp 3453 1362
imp 3453 89
imp 3455 1376
imp 3456 89
imp 3454 3457
imp 3458 89
imp 1337 3459
imp 3446 3460
all 3461
all 3462
* 764 51
s 3464
* 3465 5
s 3466
= 480 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3463 3481
imp 3482 89
imp 3483 89
imp 1318 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
spec 53 1 3177
= 208 5
= 184 51
imp 3495 89
all 3496
imp 3497 89
imp 2293 1342
all 3499
imp 3500 1362
imp 3500 89
imp 3502 1376
imp 3503 89
imp 3501 3504
imp 3505 89
imp 1337 3506
imp 3498 3507
all 3508
all 3509
s 1124
= 250 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 51
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
imp 3524 89
imp 3510 3525
imp 3526 89
imp 3527 89
imp 1318 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 70 51
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
= 330 51
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
= 208 17
* 127 51
s 3548
+ 3549 1
= 3550 3467
imp 3551 89
all 3552
imp 3553 89
+ 3472 3548
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 3463 3563
imp 3564 89
imp 3565 89
imp 1318 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3547 3574
imp 3536 3575
imp 3546 3576
imp 2356 3577
= 742 51
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
= 435 3511
imp 3584 89
all 3585
imp 3586 89
+ 3516 142
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3587 3593
imp 3594 89
imp 3595 89
imp 3510 3596
imp 3597 89
imp 3598 89
imp 1318 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
= 184 3447
imp 3608 89
all 3609
imp 3610 89
* 1782 51
= 59 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 1342
all 3617
imp 3618 1362
imp 3618 89
imp 3620 1376
imp 3621 89
imp 3619 3622
imp 3623 89
imp 1337 3624
imp 3611 3625
all 3626
all 3627
* 1009 51
s 3629
* 3630 5
s 3631
= 2910 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 2908
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3645 89
imp 3628 3646
imp 3647 89
imp 3648 89
imp 1318 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3030 3657
imp 3607 3658
imp 3583 3659
imp 2954 3660
all 3661
= 250 764
imp 3663 89
all 3664
imp 3665 89
= 1 764
imp 260 3667
imp 1341 3668
all 3669
imp 3670 89
imp 3666 3671
imp 3672 89
= 846 127
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
= 208 142
= 59 2699
imp 3680 89
all 3681
imp 3682 89
imp 3683 1342
all 3684
imp 3685 1362
imp 3685 89
imp 3687 1376
imp 3688 89
imp 3686 3689
imp 3690 89
imp 1337 3691
imp 2362 3692
all 3693
all 3694
= 2910 2384
imp 3696 89
all 3697
imp 3698 89
+ 2389 2908
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 3707 89
imp 3695 3708
imp 3709 89
imp 3710 89
imp 1318 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3679 3719
imp 2969 3720
imp 3678 3721
imp 3673 3722
all 3723
all 3724
spec 3061 5 3177
spec 3725 51 3726
spec 3662 51 3727
spec 3578 1 3728
mp 521 3729 3177
spec 3153 5 3177
mp 521 3731 3177
mp 3541 3730 3732
imp 102 259
imp 2293 3734
all 3735
imp 1322 3507
all 3737
all 3738
imp 3739 1385
imp 3740 89
imp 3741 89
imp 1318 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3739 1947
imp 3751 89
imp 3752 89
imp 1318 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
= 400 3511
imp 3762 89
all 3763
imp 3764 89
+ 3516 394
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 3510 3774
imp 3775 89
imp 3776 89
imp 1318 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3736 3785
imp 3761 3786
imp 1742 3507
all 3788
all 3789
imp 3790 1829
imp 3791 89
imp 3792 89
imp 1318 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 1848 3507
all 3802
all 3803
imp 3804 1897
imp 3805 89
imp 3806 89
imp 1318 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3500 3815
imp 3801 3816
all 3817
spec 1912 51 3177
spec 3818 0 3819
spec 3787 0 3820
spec 1396 51 3177
mp 3750 3821 3822
imp 3736 3157
imp 3157 3736
imp 3825 89
imp 3824 3826
spec 3162 0 3177
mp 3825 3177 3177
intro 3829
intro 3830
mp 3827 3828 3831
intro 3832
dne 3833
intro 3177
mp 3157 3834 3835
mp 3736 3823 3836
mp 3536 3733 3837
= 6 1
mp 1276 3177 3177
intro 3840
intro 3841
mp 1283 3177 3842
intro 3843
dne 3844
imp 254 302
imp 672 3846
imp 123 302
imp 443 3848
all 3849
spec 140 51 3177
spec 3850 249 3851
spec 3847 5 3852
spec 117 51 3177
mp 672 3853 3854
mp 428 3177 3177
intro 3856
intro 3857
mp 520 3177 3858
intro 3859
dne 3860
mp 428 3855 3861
mp 443 3845 3862
+ 1 51
spec 15 1 3177
spec 14 51 3865
+ 5 51
= 1 3867
= 3867 1
+ 1 0
s 3870
+ 5 0
s 3872
= 3873 208
add0 1
law 3875
refl 3871
law 3877
subst 3874 3870 1 3876 3878
addS 1 0
law 3880
subst 3869 3871 208 3879 3881
refl 3864
law 3883
subst 3868 3864 208 3882 3884
subst 3839 3864 298 3866 3885
subst 3839 298 5 3863 3886
mp 3494 3838 3887
subst 3492 52 1 3493 3888
subst 3439 3440 5 3441 3889
mp 2839 3409 3890
mp 3286 3891 3177
mp 510 3261 3892
mp 3203 3214 3893
mp 3199 3177 3894
intro 3895
gen 3896
mp 3193 3195 3897
intro 3898
dne 3899
intro 3900
mp 1143 3177 3177
intro 3902
intro 3903
mp 3178 3177 3904
intro 3905
dne 3906
mp 1143 3901 3907
intro 3908
mp 510 3177 3177
intro 3910
intro 3911
mp 3178 3177 3912
intro 3913
dne 3914
mp 510 3909 3915
intro 3916
mp 3179 3177 3177
intro 3918
intro 3919
mp 3181 3177 3920
intro 3921
dne 3922
mp 3179 3917 3923
intro 3924
mp 267 3177 3177
intro 3926
intro 3927
mp 3181 3177 3928
intro 3929
dne 3930
mp 267 3925 3931
intro 3932
mp 3182 3933 3177
mp 1216 3177 3934
intro 3935
gen 3936
mp 3184 3191 3937
intro 3938
dne 3939
mp 698 3177 3940
intro 3941
mp 704 3177 3177
intro 3943
intro 3944
mp 706 3225 3945
intro 3946
dne 3947
= 184 1171
imp 3949 89
all 3950
imp 3951 89
= 59 1171
imp 3953 89
all 3954
imp 3955 89
imp 3956 1342
all 3957
imp 3958 1362
imp 3958 89
imp 3960 1376
imp 3961 89
imp 3959 3962
imp 3963 89
imp 1337 3964
imp 3952 3965
all 3966
all 3967
s 1171
* 3969 5
s 3970
= 1166 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 249
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3968 3985
imp 3986 89
imp 3987 89
imp 1318 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3138 702
imp 3996 3997
= 435 3971
imp 3999 89
all 4000
imp 4001 89
+ 3976 142
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 4010 89
imp 3968 4011
imp 4012 89
imp 4013 89
imp 1318 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
= 480 2542
imp 4023 89
all 4024
imp 4025 89
+ 2547 127
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
imp 4034 89
imp 3116 4035
imp 4036 89
imp 4037 89
imp 1318 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 291
imp 4022 4047
all 4048
imp 4022 3139
all 4050
all 4051
imp 1176 4052
spec 3144 1171 3177
spec 4053 5 4054
mp 3175 4055 3177
spec 4049 249 4056
spec 3998 1 4057
= 1166 3414
imp 4059 89
all 4060
imp 4061 89
+ 3419 249
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 89
imp 3412 4071
imp 4072 89
imp 4073 89
imp 1318 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
* 249 249
= 4083 1
+ 51 51
+ 51 4085
+ 51 4086
= 1 1171
= 1171 1
+ 4086 51
= 4090 1
+ 4085 51
+ 51 4092
= 4093 298
+ 4085 1
+ 51 298
= 4095 4096
+ 51 5
+ 4098 1
+ 51 8
= 4099 4100
all 4101
spec 23 51 3177
spec 4102 51 4103
spec 4097 51 4104
refl 4093
law 4106
subst 4094 4092 4086 4105 4107
+ 4086 1
+ 51 4095
= 4109 4110
spec 4102 4085 4103
spec 4111 51 4112
subst 4091 4093 4087 4108 4113
s 4086
= 1 4090
+ 4086 0
s 4117
= 4118 208
add0 4086
law 4120
refl 4118
law 4122
subst 4119 4117 4086 4121 4123
addS 4086 0
law 4125
subst 4091 4118 4115 4124 4126
refl 4090
law 4128
subst 4116 4090 4115 4127 4129
= 1171 208
= 1165 1
s 4085
= 1 4092
= 4092 1
+ 4085 0
s 4136
= 4137 208
add0 4085
law 4139
refl 4137
law 4141
subst 4138 4136 4085 4140 4142
addS 4085 0
law 4144
subst 4135 4137 4133 4143 4145
refl 4092
law 4147
subst 4134 4092 4133 4146 4148
= 1165 208
= 1 4085
= 4085 1
+ 51 0
s 4153
= 4154 208
add0 51
law 4156
refl 4154
law 4158
subst 4155 4153 51 4157 4159
addS 51 0
law 4161
subst 4152 4154 249 4160 4162
refl 4085
law 4164
subst 4151 4085 249 4163 4165
refl 1165
law 4167
subst 4150 249 4085 4166 4168
subst 4132 4133 4092 4149 4169
subst 4132 4092 4086 4105 4170
refl 1171
law 4172
subst 4131 1165 4086 4171 4173
subst 4089 4115 4090 4130 4174
subst 4089 4090 4087 4114 4175
subst 4088 1171 4087 4176 4173
* 4085 4085
= 4178 1
+ 4085 4085
spec 4097 4085 4104
* 51 4085
+ 4182 4182
= 4183 1
+ 4085 4182
= 4185 4095
= 4182 1
+ 350 350
= 4188 1
+ 51 350
= 4190 298
spec 56 51 3177
refl 4190
law 4193
subst 4191 350 51 4192 4194
+ 1 350
= 4188 4196
refl 4188
law 4198
subst 4197 350 51 4192 4199
subst 4189 4190 4085 4195 4200
* 51 298
+ 350 55
= 4202 4203
* 51 8
+ 1304 55
= 4205 4206
all 4207
spec 74 51 3177
spec 4208 51 4209
spec 4204 51 4210
subst 4187 4188 4085 4201 4211
refl 4185
law 4213
subst 4186 4182 4085 4212 4214
+ 1 4182
= 4183 4216
refl 4183
law 4218
subst 4217 4182 4085 4212 4219
subst 4184 4185 4180 4215 4220
* 4085 1
+ 55 55
= 4222 4223
* 4098 1
+ 55 59
= 4225 4226
all 4227
spec 80 51 3177
spec 4228 51 4229
spec 4224 4085 4230
subst 4179 4183 4180 4221 4231
subst 4179 4180 4087 4181 4232
* 4085 249
= 4234 4222
refl 4234
law 4236
subst 4235 249 4085 4166 4237
* 1 249
= 4083 4239
refl 4083
law 4241
subst 4240 249 4085 4166 4242
subst 4084 4234 4178 4238 4243
subst 4084 4178 4087 4233 4244
subst 4084 4087 1171 4177 4245
= 184 4083
imp 4247 89
all 4248
imp 4249 89
= 59 4083
imp 4251 89
all 4252
imp 4253 89
imp 4254 1342
all 4255
imp 4256 1362
imp 4256 89
imp 4258 1376
imp 4259 89
imp 4257 4260
imp 4261 89
imp 1337 4262
imp 4250 4263
all 4264
all 4265
s 4083
* 4267 5
s 4268
= 480 4269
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
imp 1318 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
* 249 51
= 4295 1
refl 249
law 4297
subst 535 249 4085 4166 4298
* 4085 51
= 4300 1
spec 4224 51 4230
subst 4301 4188 4085 4201 4302
= 4295 52
refl 4295
law 4305
subst 4304 249 4085 4166 4306
subst 4296 4300 4085 4303 4307
subst 4296 4085 249 4299 4308
imp 534 1342
all 4310
imp 4311 1362
imp 4311 89
imp 4313 1376
imp 4314 89
imp 4312 4315
imp 4316 89
imp 1337 4317
imp 4250 4318
all 4319
all 4320
s 4295
+ 4322 1
= 4323 4269
imp 4324 89
all 4325
imp 4326 89
+ 4274 4295
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 4321 4336
imp 4337 89
imp 4338 89
imp 1318 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4321 4283
imp 4348 89
imp 4349 89
imp 1318 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 4294
imp 1742 4318
all 4360
all 4361
imp 4362 1829
imp 4363 89
imp 4364 89
imp 1318 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 1742 4263
all 4374
all 4375
imp 4376 1829
imp 4377 89
imp 4378 89
imp 1318 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4373 4387
all 4388
= 677 249
imp 4390 89
all 4391
imp 4392 89
* 249 1749
= 59 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 1342
all 4399
imp 4400 1362
imp 4400 89
imp 4402 1376
imp 4403 89
imp 4401 4404
imp 4405 89
imp 1337 4406
imp 1742 4407
all 4408
all 4409
imp 4410 1829
imp 4411 89
imp 4412 89
imp 1318 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 1840 4421
all 4422
all 4423
imp 702 4424
spec 3081 249 3177
spec 4425 249 4426
spec 92 249 3177
mp 4393 4427 4428
spec 4389 4083 4429
spec 4359 4295 4430
* 764 249
= 184 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 4318
all 4437
all 4438
* 127 249
s 4440
* 4441 5
s 4442
= 3550 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 3548
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
imp 4456 89
imp 4439 4457
imp 4458 89
imp 4459 89
imp 1318 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
= 184 249
imp 4469 89
all 4470
imp 4471 89
imp 4472 4318
all 4473
all 4474
* 1165 5
s 4476
= 250 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 51
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
imp 4475 4491
imp 4492 89
imp 4493 89
imp 1318 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
= 480 4477
imp 4503 89
all 4504
imp 4505 89
+ 4482 127
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
imp 4475 4515
imp 4516 89
imp 4517 89
imp 1318 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
= 2910 4443
imp 4527 89
all 4528
imp 4529 89
+ 4448 2908
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 89
imp 4439 4539
imp 4540 89
imp 4541 89
imp 1318 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
all 4550
imp 4526 4551
spec 2942 249 3177
spec 4552 51 4553
imp 534 3150
all 4555
imp 3498 4318
all 4557
all 4558
= 298 3511
imp 4560 89
all 4561
imp 4562 89
+ 3516 0
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
imp 4559 4572
imp 4573 89
imp 4574 89
imp 1318 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
= 480 3511
imp 4584 89
all 4585
imp 4586 89
+ 3516 127
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4587 4593
imp 4594 89
imp 4595 89
imp 4559 4596
imp 4597 89
imp 4598 89
imp 1318 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
= 400 4477
imp 4608 89
all 4609
imp 4610 89
+ 4482 394
= 17 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 4619 89
imp 4475 4620
imp 4621 89
imp 4622 89
imp 1318 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4556 4631
imp 4607 4632
imp 1848 4318
all 4634
all 4635
imp 4636 1897
imp 4637 89
imp 4638 89
imp 1318 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4311 4647
imp 4373 4648
all 4649
spec 1912 249 3177
spec 4650 51 4651
spec 4633 0 4652
imp 534 3734
all 4654
imp 4655 89
imp 1322 4318
all 4657
all 4658
imp 4659 1385
imp 4660 89
imp 4661 89
imp 1318 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4659 1947
imp 4671 89
imp 4672 89
imp 1318 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4656 4607
imp 4681 4682
imp 4636 1868
imp 4684 89
imp 4685 89
imp 1318 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4313 4694
imp 4373 4695
all 4696
spec 1883 249 3177
spec 4697 0 4698
spec 4683 0 4699
spec 1396 249 3177
mp 4670 4700 4701
= 249 51
= 51 249
= 51 1
imp 4705 89
imp 254 4706
spec 204 51 3177
spec 4707 249 4708
spec 107 249 3177
mp 530 4709 4710
subst 535 249 51 3177 4298
mp 4704 4711 4712
intro 4713
= 677 0
imp 4715 89
all 4716
imp 4717 89
spec 4654 249 3177
mp 4393 4719 4428
spec 102 249 3177
mp 4718 4720 4721
mp 4703 4714 4722
intro 4723
mp 4656 4702 4724
mp 4583 4653 4725
imp 4556 3157
imp 3157 4556
imp 4728 89
imp 4727 4729
spec 3170 249 3177
mp 4728 3177 3177
intro 4732
intro 4733
mp 4730 4731 4734
intro 4735
dne 4736
mp 3157 4737 3835
mp 4556 4726 4738
mp 4502 4554 4739
spec 4468 249 4740
mp 4347 4431 4741
subst 4294 4295 249 4309 4742
subst 4082 4083 1171 4246 4743
mp 3996 4058 4744
mp 2839 4745 3177
mp 702 3948 4746
mp 698 3177 4747
intro 4748
mp 3176 3942 4749
intro 4750
dne 4751
intro 4752
gen 4753
intro 4754
gen 4755
intro 4756
intro 3835
mp 3166 3177 4758
spec 3150 1 3177
mp 2293 4760 3177
intro 4761
intro 4762
gen 4763
intro 4764
mp 3167 4759 4765
intro 4766
gen 4767
mp 3171 4757 4768
intro 4769
mp 3158 3177 4758
mp 3159 4771 4765
intro 4772
gen 4773
mp 3163 4770 4774
intro 4775
spec 4707 1 4708
mp 254 3177 3177
intro 4778
intro 4779
mp 266 3177 4780
intro 4781
dne 4782
mp 254 4777 4783
refl 1
law 4785
subst 261 1 51 3177 4786
mp 4705 4784 4787
intro 4788
mp 259 4789 4761
intro 4790
intro 4791
gen 4792
mp 3154 4776 4793
intro 4794
spec 3148 1 3177
spec 3147 51 4796
mp 2293 4797 3177
spec 97 1 3177
mp 97 4798 4799
intro 4800
gen 4801
mp 3151 4795 4802
intro 4803
imp 1417 805
imp 136 4805
spec 229 5 3177
spec 4806 1 4807
imp 207 136
imp 338 4809
spec 312 5 3177
spec 4810 1 4811
mp 291 4812 3177
mp 207 4813 3177
mp 123 4808 4814
spec 312 1 3177
spec 311 5 4816
mp 258 4817 3177
mp 293 4818 3177
mp 219 4815 4819
mp 119 3177 4820
intro 4821
refl 5
law 4823
subst 515 5 0 3177 4824
subst 119 0 5 4825 3177
intro 4826
= 48 17
imp 4828 89
all 4829
imp 4830 89
spec 286 5 3177
subst 510 1 0 3177 3177
mp 4831 4832 4833
mp 292 4827 4834
subst 261 1 5 4835 4786
mp 119 3177 4836
intro 4837
mp 207 4822 4838
intro 4839
dne 4840
mp 119 3177 4841
intro 4842
subst 261 1 0 3177 4786
subst 805 0 1 4844 3177
intro 4845
spec 286 1 3177
subst 258 5 0 3177 3177
mp 285 4847 4848
mp 206 4846 4849
mp 119 3177 4850
intro 4851
mp 293 4843 4852
intro 4853
dne 4854
intro 4855
intro 4856
gen 4857
gen 4858
mp 3149 4804 4859
intro 4860
* 764 1782
= 184 4862
imp 4863 89
all 4864
imp 4865 89
* 1009 2363
= 59 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 1342
all 4872
imp 4873 1362
imp 4873 89
imp 4875 1376
imp 4876 89
imp 4874 4877
imp 4878 89
imp 1337 4879
imp 4866 4880
all 4881
all 4882
* 127 1604
s 4884
* 4885 5
s 4886
= 435 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 142
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
imp 4900 89
imp 4883 4901
imp 4902 89
imp 4903 89
imp 1318 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
= 3262 3295
imp 4913 89
all 4914
imp 4915 89
+ 3300 764
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 3293 4925
imp 4926 89
imp 4927 89
imp 1318 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
+ 1844 1
= 4937 3344
imp 4938 89
all 4939
imp 4940 89
+ 3349 1009
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 3342 4950
imp 4951 89
imp 4952 89
imp 1318 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
= 184 4867
imp 4962 89
all 4963
imp 4964 89
* 1604 2523
= 59 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 1342
all 4971
imp 4972 1362
imp 4972 89
imp 4974 1376
imp 4975 89
imp 4973 4976
imp 4977 89
imp 1337 4978
imp 4965 4979
all 4980
all 4981
* 142 1749
s 4983
* 4984 5
s 4985
= 480 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 127
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
imp 4999 89
imp 4982 5000
imp 5001 89
imp 5002 89
imp 1318 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 1232
imp 4961 5012
= 184 2523
imp 5014 89
all 5015
imp 5016 89
v n12
= 59 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 1342
all 5023
imp 5024 1362
imp 5024 89
imp 5026 1376
imp 5027 89
imp 5025 5028
imp 5029 89
imp 1337 5030
imp 5017 5031
all 5032
all 5033
s 1782
* 5035 5
s 5036
= 435 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 142
= 17 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
imp 5050 89
imp 5034 5051
imp 5052 89
imp 5053 89
imp 1318 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
= 184 4966
imp 5063 89
all 5064
imp 5065 89
* 1749 5018
= 59 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 1342
all 5072
imp 5073 1362
imp 5073 89
imp 5075 1376
imp 5076 89
imp 5074 5077
imp 5078 89
imp 1337 5079
imp 5066 5080
all 5081
all 5082
s 4862
* 5084 5
s 5085
= 480 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 127
= 17 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
imp 5099 89
imp 5083 5100
imp 5101 89
imp 5102 89
imp 1318 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 291
imp 5062 5112
all 5113
spec 3112 1 3177
spec 3111 142 5115
spec 5114 17 5116
spec 5013 5 5117
mp 4936 5118 3177
= 3262 3414
imp 5120 89
all 5121
imp 5122 89
+ 3419 764
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 3412 5132
imp 5133 89
imp 5134 89
imp 1318 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
* 1 142
= 142 1
* 1 764
= 846 5146
spec 66 142 3177
spec 5147 1 5148
= 1 843
refl 742
law 5151
subst 5150 742 127 3177 5152
subst 5145 742 5144 5149 5153
subst 5143 127 5144 5154 3177
mp 4912 5119 5155
mp 334 3177 5156
intro 5157
gen 5158
mp 2155 3177 5159
intro 5160
dne 5161
intro 5162
intro 5163
gen 5164
gen 5165
intro 5166
gen 5167
gen 5168
mp 3145 4861 5169
intro 5170
imp 317 3112
all 5172
all 5173
= 7 6
imp 5175 89
all 5176
imp 5177 89
= 7 183
imp 5179 89
all 5180
imp 5181 89
imp 5182 3112
spec 5173 208 3177
spec 5183 1 5184
spec 107 208 3177
mp 5178 5185 5186
gen 5187
intro 5188
all 5183
imp 5173 5190
all 5191
= 7 0
imp 5193 89
all 5194
imp 5195 89
imp 5196 3112
all 5197
ind 5173
spec 196 1 3177
imp 112 201
imp 1322 5201
= 480 17
imp 5203 89
all 5204
imp 5205 89
= 480 5
imp 5207 89
all 5208
imp 5209 89
imp 123 5210
imp 5206 5211
all 5212
spec 140 208 3177
spec 5213 0 5214
spec 5202 1 5215
mp 5196 5216 3177
spec 112 1 3177
mp 112 5217 5218
mp 195 5200 5219
intro 5220
dne 5221
intro 5222
gen 5223
mp 5198 5199 5224
spec 547 1 3177
mp 260 5226 3177
= 480 2384
imp 5228 89
all 5229
imp 5230 89
+ 2389 127
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5231 5237
imp 5238 89
imp 5239 89
imp 3695 5240
imp 5241 89
imp 5242 89
imp 1318 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 291
imp 2969 5252
all 5253
all 5254
all 5255
* 2363 1604
= 184 5257
imp 5258 89
all 5259
imp 5260 89
* 2523 1749
= 59 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 1342
all 5267
imp 5268 1362
imp 5268 89
imp 5270 1376
imp 5271 89
imp 5269 5272
imp 5273 89
imp 1337 5274
imp 5261 5275
all 5276
all 5277
* 1749 764
s 5279
* 5280 5
s 5281
= 480 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 127
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 89
imp 5278 5296
imp 5297 89
imp 5298 89
imp 1318 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 291
imp 2969 5308
all 5309
all 5310
all 5311
= 184 2975
imp 5313 89
all 5314
imp 5315 89
imp 5316 2377
all 5317
all 5318
* 1604 1009
s 5320
* 5321 5
s 5322
= 480 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 127
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 89
imp 5319 5337
imp 5338 89
imp 5339 89
imp 1318 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 1742 2537
all 5351
all 5352
imp 5353 1829
imp 5354 89
imp 5355 89
imp 1318 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
spec 1917 602 3177
spec 5367 602 5368
* 764 142
= 1012 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
= 1009 208
imp 5376 89
all 5377
= 764 0
imp 5379 89
spec 213 764 3177
= 0 764
= 298 1009
imp 5383 89
all 5384
imp 5385 89
= 0 1
imp 5387 89
imp 302 5388
spec 204 0 3177
spec 5389 764 5390
= 250 1009
imp 5392 89
all 5393
imp 5394 89
spec 3847 764 3852
mp 672 5396 3854
= 1 1009
imp 260 5398
imp 1922 5399
all 5400
imp 5401 89
imp 5395 5402
mp 5395 3177 3177
intro 5404
intro 5405
mp 5403 3177 5406
intro 5407
dne 5408
mp 5395 5397 5409
mp 5386 5391 5410
refl 764
law 5412
subst 5398 764 0 3177 5413
mp 5382 5411 5414
intro 5415
mp 5380 5381 5416
= 846 5
imp 5418 89
all 5419
imp 5420 89
* 2523 2364
= 184 5422
imp 5423 89
all 5424
imp 5425 89
* 5018 2524
= 59 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 1342
all 5432
imp 5433 1362
imp 5433 89
imp 5435 1376
imp 5436 89
imp 5434 5437
imp 5438 89
imp 1337 5439
imp 5426 5440
all 5441
all 5442
* 1782 2970
s 5444
* 5445 5
s 5446
= 3262 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 764
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5443 5461
imp 5462 89
imp 5463 89
imp 1318 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
= 2910 5447
imp 5473 89
all 5474
imp 5475 89
+ 5452 2908
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5476 5482
imp 5483 89
imp 5484 89
imp 5443 5485
imp 5486 89
imp 5487 89
imp 1318 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
= 184 5427
imp 5497 89
all 5498
imp 5499 89
v n13
* 5018 2523
* 5501 5502
= 59 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 1342
all 5508
imp 5509 1362
imp 5509 89
imp 5511 1376
imp 5512 89
imp 5510 5513
imp 5514 89
imp 1337 5515
imp 5500 5516
all 5517
all 5518
* 142 764
s 5520
+ 5521 1
* 2363 2975
s 5523
* 5524 5
s 5525
= 5522 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 5520
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
imp 5519 5540
imp 5541 89
imp 5542 89
imp 1318 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 480 5526
imp 5552 89
all 5553
imp 5554 89
+ 5531 127
= 17 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 89
imp 5519 5564
imp 5565 89
imp 5566 89
imp 1318 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
* 5 17
= 5576 1
imp 5575 5577
imp 5551 5578
= 184 5503
imp 5580 89
all 5581
imp 5582 89
v n14
* 5501 5018
* 5584 5585
= 59 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 1342
all 5591
imp 5592 1362
imp 5592 89
imp 5594 1376
imp 5595 89
imp 5593 5596
imp 5597 89
imp 1337 5598
imp 5583 5599
all 5600
all 5601
s 5422
* 5603 5
s 5604
= 435 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 142
= 17 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
imp 5618 89
imp 5602 5619
imp 5620 89
imp 5621 89
imp 1318 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
= 480 5605
imp 5631 89
all 5632
imp 5633 89
+ 5610 127
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 89
imp 5602 5643
imp 5644 89
imp 5645 89
imp 1318 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 119
imp 5630 5655
all 5656
v n15
* 5584 5501
* 5658 5659
= 59 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 1342
all 5665
imp 5666 1362
imp 5666 89
imp 5668 1376
imp 5669 89
imp 5667 5670
imp 5671 89
imp 1337 5672
imp 1965 5673
all 5674
all 5675
imp 5676 2040
imp 5677 89
imp 5678 89
imp 1318 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5676 1997
imp 5688 89
imp 5689 89
imp 1318 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 119
imp 5687 5699
all 5700
all 5701
* 1009 5370
spec 2056 5703 3177
spec 5702 5703 5704
spec 5657 64 5705
spec 5579 17 5706
= 208 1009
= 184 2364
imp 5709 89
all 5710
imp 5711 89
imp 5712 2537
all 5713
all 5714
s 2970
* 5716 5
s 5717
= 435 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 142
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
imp 5731 89
imp 5715 5732
imp 5733 89
imp 5734 89
imp 1318 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
* 1604 1
= 5744 2992
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
= 250 1604
imp 5750 89
all 5751
imp 5752 89
= 1 1604
imp 260 5754
imp 1816 5755
all 5756
imp 5757 89
imp 5753 5758
imp 5759 89
= 250 1749
imp 5761 89
all 5762
imp 5763 89
= 1 1749
imp 260 5765
imp 1969 5766
all 5767
imp 5768 89
imp 5764 5769
imp 5770 89
* 1749 1
= 5772 5320
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
= 184 2524
imp 5778 89
all 5779
imp 5780 89
= 59 5502
imp 5782 89
all 5783
imp 5784 89
imp 5785 1342
all 5786
imp 5787 1362
imp 5787 89
imp 5789 1376
imp 5790 89
imp 5788 5791
imp 5792 89
imp 1337 5793
imp 5781 5794
all 5795
all 5796
s 2975
* 5798 5
s 5799
= 3262 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 764
= 17 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
imp 5813 89
imp 5797 5814
imp 5815 89
imp 5816 89
imp 1318 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
= 208 1604
+ 2912 1
= 5827 5526
imp 5828 89
all 5829
imp 5830 89
+ 5531 2911
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5831 5837
imp 5838 89
imp 5839 89
imp 5519 5840
imp 5841 89
imp 5842 89
imp 1318 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5826 5851
imp 5825 5852
imp 5777 5853
imp 5771 5854
= 250 1782
imp 5856 89
all 5857
imp 5858 89
= 1 1782
imp 260 5860
imp 2571 5861
all 5862
imp 5863 89
imp 5859 5864
imp 5865 89
* 1782 1
= 5867 2970
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
= 184 5502
imp 5873 89
all 5874
imp 5875 89
= 59 5585
imp 5877 89
all 5878
imp 5879 89
imp 5880 1342
all 5881
imp 5882 1362
imp 5882 89
imp 5884 1376
imp 5885 89
imp 5883 5886
imp 5887 89
imp 1337 5888
imp 5876 5889
all 5890
all 5891
s 2364
* 5893 5
s 5894
= 435 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 142
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5892 5909
imp 5910 89
imp 5911 89
imp 1318 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
= 208 1749
= 2910 5605
imp 5922 89
all 5923
imp 5924 89
+ 5610 2908
= 17 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5933 89
imp 5602 5934
imp 5935 89
imp 5936 89
imp 1318 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5921 5945
imp 5920 5946
imp 5872 5947
imp 5866 5948
all 5949
= 250 2363
imp 5951 89
all 5952
imp 5953 89
= 1 2363
imp 260 5955
imp 3330 5956
all 5957
imp 5958 89
imp 5954 5959
imp 5960 89
* 2363 1
= 5962 127
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
= 208 1782
* 5584 1604
= 184 5969
imp 5970 89
all 5971
imp 5972 89
* 5658 1749
= 59 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 1342
all 5979
imp 5980 1362
imp 5980 89
imp 5982 1376
imp 5983 89
imp 5981 5984
imp 5985 89
imp 1337 5986
imp 5973 5987
all 5988
all 5989
* 5018 764
s 5991
* 5992 5
s 5993
= 2910 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 2908
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 6007 89
imp 5990 6008
imp 6009 89
imp 6010 89
imp 1318 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 5968 6019
imp 2969 6020
imp 5967 6021
imp 5961 6022
all 6023
all 6024
spec 3061 1009 3177
spec 6025 5370 6026
spec 5950 5 6027
spec 5855 1 6028
mp 5760 6029 3177
mp 5749 6030 3177
mp 5743 6031 3177
refl 1009
law 6033
subst 5754 1009 208 3177 6034
mp 5708 6032 6035
mp 5496 5707 6036
= 4937 3414
imp 6038 89
all 6039
imp 6040 89
+ 3419 1009
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6041 6047
imp 6048 89
imp 6049 89
imp 3412 6050
imp 6051 89
imp 6052 89
imp 1318 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
* 2992 142
* 5320 764
= 6063 1
* 764 1009
* 142 6065
* 1604 2992
= 1 6067
= 6067 1
* 1009 5520
* 1604 6065
= 6071 1
* 142 2992
* 764 5320
= 6074 846
* 1 1604
= 5744 6076
spec 66 1009 3177
spec 6077 764 6078
refl 6073
law 6080
subst 6075 2992 6065 6079 6081
* 142 1009
* 6083 764
* 2900 1
* 764 5744
= 6085 6086
* 1010 1
* 1009 59
= 6088 6089
all 6090
spec 86 142 3177
spec 6091 1009 6092
spec 6087 764 6093
* 1009 142
* 6095 764
* 2381 1009
* 1 1009
= 6097 6098
spec 6077 142 6078
refl 6096
law 6101
subst 6099 6095 6083 6100 6102
= 1 6097
* 2381 1
* 1604 846
= 6105 6106
* 1749 5
* 6108 1
* 1749 59
= 6109 6110
all 6111
spec 86 1009 3177
spec 6112 142 6113
spec 6107 764 6114
subst 6104 6096 6070 6115 6102
subst 6072 6096 6084 6103 6116
subst 6072 6084 6073 6094 6117
subst 6072 6073 6066 6082 6118
= 6067 5744
= 1012 6098
spec 66 764 3177
spec 6121 142 6122
refl 5703
law 6124
subst 6120 5370 5520 6123 6125
subst 6069 6070 6066 6119 6126
subst 6068 5703 6066 6127 6125
* 6065 142
* 1009 1604
* 6130 764
= 6131 1
* 764 6083
* 1009 2900
= 6134 1
* 5520 1009
* 6065 1
* 764 1012
= 6137 6138
spec 6091 764 6092
spec 6139 1009 6140
* 5370 1009
* 2992 1604
= 6143 6076
refl 6142
law 6145
subst 6144 5370 5520 6123 6146
= 1 6143
* 2992 1
* 1009 846
= 6149 6150
* 1604 5
* 6152 1
* 1604 59
= 6153 6154
all 6155
spec 86 764 3177
spec 6156 142 6157
spec 6151 1009 6158
subst 6148 6142 6133 6159 6146
subst 6135 6142 6136 6147 6160
subst 6135 6136 6066 6141 6161
* 764 6095
* 1009 2381
= 6164 1012
refl 6163
law 6166
subst 6165 6095 6083 6100 6167
* 6130 1
* 1009 5744
= 6169 6170
spec 6156 1009 6157
spec 6171 142 6172
subst 6132 6163 6133 6168 6173
subst 6132 6133 6066 6162 6174
= 6063 5146
refl 6062
law 6177
subst 6176 2992 6065 6079 6178
subst 6064 6129 6066 6175 6179
subst 6064 6066 5703 6128 6180
subst 6061 6062 5703 6181 3177
mp 5472 6037 6182
* 1 17
= 70 6184
spec 66 5 3177
spec 6185 1 6186
= 742 17
imp 6188 89
all 6189
imp 6190 89
= 846 163
imp 6192 89
all 6193
imp 6194 89
imp 3677 6195
= 1012 17
imp 6197 89
all 6198
imp 6199 89
= 1012 69
imp 6201 89
all 6202
imp 6203 89
imp 6200 6204
all 6205
spec 1412 127 3177
spec 6206 5 6207
spec 6196 1 6208
= 4937 3295
imp 6210 89
all 6211
imp 6212 89
+ 3300 1009
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 3293 6222
imp 6223 89
imp 6224 89
imp 1318 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
+ 2058 1
= 6234 3344
imp 6235 89
all 6236
imp 6237 89
+ 3349 1604
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 89
imp 3342 6247
imp 6248 89
imp 6249 89
imp 1318 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
= 480 5800
imp 6259 89
all 6260
imp 6261 89
+ 5805 127
= 17 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6270 89
imp 5797 6271
imp 6272 89
imp 6273 89
imp 1318 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 5421
imp 6258 6283
= 480 5895
imp 6285 89
all 6286
imp 6287 89
+ 5900 127
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 5892 6297
imp 6298 89
imp 6299 89
imp 1318 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 291
imp 5062 6309
all 6310
* 5501 1604
= 184 6312
imp 6313 89
all 6314
imp 6315 89
* 5584 1749
= 59 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 1342
all 6322
imp 6323 1362
imp 6323 89
imp 6325 1376
imp 6326 89
imp 6324 6327
imp 6328 89
imp 1337 6329
imp 6316 6330
all 6331
all 6332
* 2523 764
s 6334
* 6335 5
s 6336
= 480 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 127
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
imp 6350 89
imp 6333 6351
imp 6352 89
imp 6353 89
imp 1318 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 291
imp 2969 6363
all 6364
all 6365
spec 6366 142 3177
spec 6311 127 6367
spec 6284 5 6368
mp 6233 6369 3177
mp 5743 6370 3177
mp 6191 6209 6371
subst 5421 59 64 6187 6372
subst 5421 64 17 6183 6373
mp 2156 3177 6374
intro 6375
gen 6376
mp 5378 5417 6377
intro 6378
dne 6379
mp 334 3177 6380
intro 6381
= 184 5523
imp 6383 89
all 6384
imp 6385 89
= 59 5422
imp 6387 89
all 6388
imp 6389 89
imp 6390 1342
all 6391
imp 6392 1362
imp 6392 89
imp 6394 1376
imp 6395 89
imp 6393 6396
imp 6397 89
imp 1337 6398
imp 6386 6399
all 6400
all 6401
* 1749 5320
s 6403
* 6404 5
s 6405
= 435 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 142
= 17 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
imp 6419 89
imp 6402 6420
imp 6421 89
imp 6422 89
imp 1318 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
* 1749 127
s 6432
+ 6433 1
= 6434 6406
imp 6435 89
all 6436
imp 6437 89
+ 6411 6432
= 17 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 89
imp 6402 6447
imp 6448 89
imp 6449 89
imp 1318 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
* 1782 142
s 6459
+ 6460 1
= 6461 5447
imp 6462 89
all 6463
imp 6464 89
+ 5452 6459
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 89
imp 5443 6474
imp 6475 89
imp 6476 89
imp 1318 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
= 480 5447
imp 6486 89
all 6487
imp 6488 89
+ 5452 127
= 17 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6489 6495
imp 6496 89
imp 6497 89
imp 5443 6498
imp 6499 89
imp 6500 89
imp 1318 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
= 1010 1
imp 6509 6510
imp 6485 6511
= 435 5526
imp 6513 89
all 6514
imp 6515 89
+ 5531 142
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
imp 6524 89
imp 5519 6525
imp 6526 89
imp 6527 89
imp 1318 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 5575 119
imp 6536 6537
all 6538
imp 1965 5599
all 6540
all 6541
imp 6542 2040
imp 6543 89
imp 6544 89
imp 1318 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6542 1997
imp 6554 89
imp 6555 89
imp 1318 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 119
imp 6553 6565
all 6566
all 6567
* 764 789
spec 2056 6569 3177
spec 6568 6569 6570
spec 6539 846 6571
spec 6512 5 6572
imp 6386 2377
all 6574
all 6575
imp 6576 6447
imp 6577 89
imp 6578 89
imp 1318 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 5426 2537
all 6588
all 6589
imp 6590 6498
imp 6591 89
imp 6592 89
imp 1318 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 6509
imp 1742 5794
all 6603
all 6604
imp 6605 1829
imp 6606 89
imp 6607 89
imp 1318 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 1742 5516
all 6617
all 6618
imp 6619 1829
imp 6620 89
imp 6621 89
imp 1318 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6616 6630
all 6631
= 5744 5
imp 6633 89
all 6634
imp 6635 89
imp 1742 6330
all 6637
all 6638
imp 6639 1829
imp 6640 89
imp 6641 89
imp 1318 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 1840 6650
all 6651
all 6652
imp 6636 6653
spec 3081 764 3177
spec 6654 789 6655
mp 5374 6656 3177
spec 6632 6569 6657
spec 6602 846 6658
* 764 2364
= 184 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 2537
all 6665
all 6666
* 127 2970
s 6668
* 6669 5
s 6670
= 2910 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 2908
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 89
imp 6667 6685
imp 6686 89
imp 6687 89
imp 1318 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
= 480 5718
imp 6697 89
all 6698
imp 6699 89
+ 5723 127
= 17 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 89
imp 5715 6709
imp 6710 89
imp 6711 89
imp 1318 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
* 764 2524
= 184 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 5794
all 6726
all 6727
* 127 2975
s 6729
* 6730 5
s 6731
= 2910 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 2908
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6745 89
imp 6728 6746
imp 6747 89
imp 6748 89
imp 1318 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
all 6757
imp 6720 6758
spec 2942 789 3177
spec 6759 1 6760
mp 5348 6761 3177
spec 6696 764 6762
mp 6587 6659 6763
mp 6458 6573 6764
* 5370 127
= 6062 1
* 127 5520
= 1 5703
= 5703 1
* 764 2908
= 6070 1
* 127 5370
= 6073 742
refl 6773
law 6775
subst 6774 5370 5520 6123 6776
* 2911 142
* 6083 1
* 142 1012
= 6779 6780
* 843 1
* 764 59
= 6782 6783
all 6784
spec 86 127 3177
spec 6785 764 6786
spec 6781 142 6787
* 764 127
* 6789 142
= 6096 5146
spec 6121 127 6122
refl 6790
law 6793
subst 6791 6789 2911 6792 6794
= 1 6096
* 6095 1
* 1009 742
= 6797 6798
spec 6156 127 6157
spec 6799 142 6800
subst 6796 6790 6771 6801 6794
subst 6772 6790 6778 6795 6802
subst 6772 6778 6773 6788 6803
subst 6772 6773 6768 6777 6804
= 5703 1012
spec 5147 127 5148
refl 6569
law 6808
subst 6806 789 2908 6807 6809
subst 6770 6771 6768 6805 6810
subst 6769 6569 6768 6811 6809
* 5520 127
= 6129 1
* 142 2911
= 6133 1
* 2908 764
* 5520 1
* 142 846
= 6818 6819
spec 6785 142 6786
spec 6820 764 6821
* 789 764
= 6142 6098
refl 6823
law 6825
subst 6824 789 2908 6807 6826
= 1 6142
* 5370 1
* 764 742
= 6829 6830
spec 6091 127 6092
spec 6831 764 6832
subst 6828 6823 6815 6833 6826
subst 6816 6823 6817 6827 6834
subst 6816 6817 6768 6822 6835
* 142 6789
= 6163 846
refl 6837
law 6839
subst 6838 6789 2911 6792 6840
spec 6139 127 6140
subst 6814 6837 6815 6841 6842
subst 6814 6815 6768 6836 6843
= 6062 5144
refl 6766
law 6846
subst 6845 5370 5520 6123 6847
subst 6767 6813 6768 6844 6848
subst 6767 6768 6569 6812 6849
subst 5143 6766 6569 6850 3177
mp 6431 6765 6851
= 1 1010
spec 6121 1 6122
refl 846
law 6855
subst 6853 846 5146 6854 6856
= 742 69
imp 6858 89
all 6859
imp 6860 89
imp 6191 6861
= 846 17
imp 6863 89
all 6864
imp 6865 89
= 846 69
imp 6867 89
all 6868
imp 6869 89
imp 6866 6870
all 6871
spec 1412 17 3177
spec 6872 1 6873
spec 6862 764 6874
imp 6720 1232
imp 6233 6876
= 435 3344
imp 6878 89
all 6879
imp 6880 89
+ 3349 142
= 17 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 89
imp 3342 6890
imp 6891 89
imp 6892 89
imp 1318 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6282 291
imp 6901 6902
all 6903
* 5018 1604
= 184 6905
imp 6906 89
all 6907
imp 6908 89
* 5501 1749
= 59 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 1342
all 6915
imp 6916 1362
imp 6916 89
imp 6918 1376
imp 6919 89
imp 6917 6920
imp 6921 89
imp 1337 6922
imp 6909 6923
all 6924
all 6925
* 2363 764
s 6927
* 6928 5
s 6929
= 480 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 127
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
imp 6943 89
imp 6926 6944
imp 6945 89
imp 6946 89
imp 1318 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 291
imp 2969 6956
all 6957
all 6958
spec 6959 127 3177
spec 6904 17 6960
spec 6877 1 6961
mp 3286 6962 3177
mp 5348 6963 3177
mp 338 6875 6964
subst 1232 5146 846 6857 6965
subst 1232 846 5 6852 6966
mp 334 3177 6967
intro 6968
mp 5375 6382 6969
intro 6970
dne 6971
mp 334 3177 6972
intro 6973
gen 6974
mp 5350 5369 6975
intro 6976
dne 6977
intro 6978
intro 6979
gen 6980
gen 6981
gen 6982
subst 3112 59 17 3177 6983
intro 6984
imp 601 3112
spec 6986 1 3177
= 7 163
imp 6988 89
all 6989
imp 6990 89
imp 207 6991
imp 2356 6992
spec 1302 5 3177
spec 6993 1 6994
mp 521 6995 3177
mp 207 6996 3177
subst 201 59 17 3177 6997
mp 577 6987 6998
mp 3112 6985 6999
intro 7000
spec 296 1 3177
spec 295 17 7002
= 64 17
spec 508 5 3177
= 1 69
refl 59
law 7007
subst 7006 59 64 6187 7008
subst 5577 59 17 3177 7009
mp 7004 7005 7010
intro 7011
mp 510 7003 7012
mp 2237 7013 3177
mp 207 7001 7014
mp 5312 3177 7015
intro 7016
gen 7017
mp 257 3177 7018
intro 7019
dne 7020
intro 7021
mp 258 3177 3177
intro 7023
intro 7024
mp 542 3177 7025
intro 7026
dne 7027
mp 258 7022 7028
intro 7029
mp 542 3177 3928
intro 7031
dne 7032
mp 267 7030 7033
intro 7034
mp 543 7035 3177
mp 5256 3177 7036
intro 7037
gen 7038
mp 545 5227 7039
intro 7040
dne 7041
mp 3112 3177 7042
intro 7043
imp 4046 805
imp 3286 7045
imp 3320 119
imp 3400 7047
all 7048
imp 1965 3339
all 7050
all 7051
imp 7052 2040
imp 7053 89
imp 7054 89
imp 1318 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7052 1997
imp 7064 89
imp 7065 89
imp 1318 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 119
imp 7063 7075
all 7076
all 7077
spec 2056 17 3177
spec 7078 17 7079
spec 7049 5 7080
spec 7046 1 7081
mp 2969 7082 3177
* 51 17
spec 56 17 3177
subst 3439 7084 17 7085 3177
mp 3138 7083 7086
subst 338 5 1 7087 3255
intro 7088
intro 7089
gen 7090
gen 7091
gen 7092
subst 3112 51 1 4787 7093
mp 3112 3177 7094
intro 7095
mp 260 7044 7096
intro 7097
dne 7098
mp 3112 3177 7099
intro 7100
spec 3106 1 3177
* 0 17
spec 49 17 3177
subst 3439 7103 0 7104 3177
mp 3105 7102 7105
subst 261 1 0 7106 4786
spec 102 5 3177
subst 338 0 1 7107 7108
intro 7109
intro 7110
gen 7111
gen 7112
gen 7113
subst 3112 0 1 4844 7114
mp 3112 3177 7115
intro 7116
mp 207 7101 7117
intro 7118
dne 7119
intro 7120
imp 136 201
imp 917 7122
spec 5213 5 5214
spec 7123 17 7124
mp 317 7125 3177
= 480 6
imp 7127 89
all 7128
imp 7129 89
imp 7130 136
spec 247 5 3177
spec 7131 17 7132
mp 1646 7133 3177
mp 1193 7126 7134
mp 577 6987 7135
intro 7136
gen 7137
mp 5173 7121 7138
intro 7139
gen 7140
intro 7141
gen 7142
mp 5192 5225 7143
mp 5174 5189 7144
mp 3113 5171 7145
intro 7146
imp 3094 1385
imp 7148 89
imp 7149 89
imp 1318 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
= 435 1305
imp 7159 89
all 7160
imp 7161 89
+ 1310 142
= 17 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7162 7168
imp 7169 89
imp 7170 89
imp 3094 7171
imp 7172 89
imp 7173 89
imp 1318 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 3105 119
imp 7182 7183
all 7184
imp 1965 3091
all 7186
all 7187
imp 7188 2040
imp 7189 89
imp 7190 89
imp 1318 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7188 1997
imp 7200 89
imp 7201 89
imp 1318 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 119
imp 7199 7211
all 7212
all 7213
spec 2056 0 3177
spec 7214 0 7215
spec 7185 1 7216
spec 7184 0 7217
mp 3105 7218 3177
spec 1396 0 3177
mp 7158 7219 7220
intro 7221
gen 7222
mp 3107 7147 7223
intro 7224
imp 1848 2988
all 7226
all 7227
imp 7228 1868
imp 7229 89
imp 7230 89
imp 1318 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 1879 7239
all 7240
imp 3078 7241
all 7242
= 59 2970
imp 7244 89
all 7245
imp 7246 89
imp 7247 1342
all 7248
imp 7249 1362
imp 7249 89
imp 7251 1376
imp 7252 89
imp 7250 7253
imp 7254 89
imp 1337 7255
imp 1322 7256
all 7257
all 7258
imp 7259 1947
imp 7260 89
imp 7261 89
imp 1318 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 1958 7270
all 7271
ind 3078
imp 1322 2988
all 7274
all 7275
imp 7276 1947
imp 7277 89
imp 7278 89
imp 1318 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 1934 1385
imp 7288 89
imp 7289 89
imp 1318 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 1322 1825
all 7299
all 7300
imp 7301 1385
imp 7302 89
imp 7303 89
imp 1318 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7301 1947
imp 7313 89
imp 7314 89
imp 1318 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 5387
imp 7312 7324
imp 1322 1978
all 7326
all 7327
imp 7328 7171
imp 7329 89
imp 7330 89
imp 1318 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7328 1947
imp 7340 89
imp 7341 89
imp 1318 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 119
imp 7339 7351
all 7352
imp 2583 2040
imp 7354 89
imp 7355 89
imp 1318 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 2594 119
imp 7364 7365
all 7366
all 7367
spec 2056 5 3177
spec 7368 0 7369
spec 7353 0 7370
spec 7325 1 7371
spec 1396 5 3177
mp 7298 7372 7373
mp 1958 7374 3177
spec 1396 69 3177
subst 7287 0 1 7375 7376
intro 7377
gen 7378
mp 7272 7273 7379
imp 2008 89
all 7381
imp 1742 2580
all 7383
all 7384
imp 7385 1829
imp 7386 89
imp 7387 89
imp 1318 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
spec 1917 17 3177
spec 7399 5 7400
imp 2062 2377
all 7402
all 7403
= 435 2068
imp 7405 89
all 7406
imp 7407 89
+ 2073 142
= 17 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7408 7414
imp 7415 89
imp 7416 89
imp 7404 7417
imp 7418 89
imp 7419 89
imp 1318 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 1965 2377
all 7429
all 7430
imp 7431 1997
imp 7432 89
imp 7433 89
imp 1318 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 2633 2750
imp 7443 89
imp 7444 89
imp 1318 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 2065 7417
imp 7454 89
imp 7455 89
imp 1318 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 2597 2556
imp 7465 89
imp 7466 89
imp 1318 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 1478 259
imp 1341 7476
all 7477
imp 7478 2094
imp 7478 89
imp 7480 261
imp 7481 89
imp 7479 7482
imp 7483 89
imp 2761 7484
imp 7475 7485
imp 3290 3339
all 7487
all 7488
imp 7489 3389
imp 7490 89
imp 7491 89
imp 1318 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
= 184 5035
imp 7501 89
all 7502
imp 7503 89
imp 7504 3339
all 7505
all 7506
s 2058
* 7508 5
s 7509
= 480 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 127
= 17 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
imp 7523 89
imp 7507 7524
imp 7525 89
imp 7526 89
imp 1318 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 1341 259
imp 1922 7536
all 7537
imp 7538 2094
imp 7538 89
imp 7540 261
imp 7541 89
imp 7539 7542
imp 7543 89
imp 7535 7544
imp 7500 7545
all 7546
imp 1965 5031
all 7548
all 7549
imp 7550 2040
imp 7551 89
imp 7552 89
imp 1318 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 2062 5031
all 7562
all 7563
imp 7564 2082
imp 7565 89
imp 7566 89
imp 1318 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 1816 2009
all 7576
imp 7577 2094
imp 7577 89
imp 7579 261
imp 7580 89
imp 7578 7581
imp 7582 89
imp 7575 7583
imp 7561 7584
all 7585
all 7586
spec 2104 127 3177
spec 7587 17 7588
spec 7547 1 7589
spec 7486 5 7590
mp 2008 7591 3177
mp 7464 7592 3177
mp 2014 3177 3177
intro 7594
intro 7595
mp 2016 7593 7596
intro 7597
dne 7598
mp 2013 7599 3177
subst 515 5 1 7600 4824
= 59 2992
imp 7602 89
all 7603
imp 7604 89
imp 7605 2009
all 7606
imp 7607 89
imp 2540 4035
imp 7609 89
imp 7610 89
imp 1318 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 59 5320
imp 7620 89
all 7621
imp 7622 89
imp 7623 7476
all 7624
imp 7625 89
imp 7626 7453
imp 7619 7627
imp 1848 5794
all 7629
all 7630
imp 7631 1868
imp 7632 89
imp 7633 89
imp 1318 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7251 7642
imp 6616 7643
all 7644
spec 1883 789 3177
spec 7645 17 7646
spec 7628 1 7647
mp 7442 7648 3177
= 742 5370
imp 7650 89
all 7651
imp 7652 89
= 846 2992
imp 7654 89
all 7655
imp 7656 89
imp 7623 2106
all 7658
imp 1341 2106
all 7660
imp 7659 7661
imp 7657 7662
imp 1922 2106
all 7664
imp 2108 7665
imp 6200 7666
all 7667
spec 2114 127 3177
spec 7668 789 7669
spec 7663 17 7670
= 2908 789
spec 7651 142 3177
= 1 5370
refl 789
law 7675
subst 7674 789 2908 6807 7676
mp 7672 7673 7677
intro 7678
mp 7653 7671 7679
mp 7607 7680 3177
mp 2011 3177 7681
intro 7682
mp 7608 7649 7683
subst 7453 1 5 7601 7684
mp 7428 3177 7685
intro 7686
mp 2012 3177 3177
intro 7688
intro 7689
mp 2016 7593 7690
intro 7691
dne 7692
mp 2011 7693 3177
subst 515 5 208 7694 4824
= 400 2636
imp 7696 89
all 7697
imp 7698 89
+ 2641 394
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 2633 7708
imp 7709 89
imp 7710 89
imp 1318 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7625 7719
imp 7619 7720
imp 7631 1897
imp 7722 89
imp 7723 89
imp 1318 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7249 7732
imp 6616 7733
all 7734
spec 1912 789 3177
spec 7735 17 7736
spec 7721 1 7737
mp 7442 7738 3177
imp 1341 2009
all 7740
imp 7741 2013
imp 7742 89
imp 7607 7743
imp 7743 7607
imp 7745 89
imp 7744 7746
imp 7661 89
imp 7665 7748
imp 7749 89
imp 7659 7750
imp 7750 7659
imp 7752 89
imp 7751 7753
imp 7754 89
= 59 6432
imp 7756 89
all 7757
imp 7758 89
imp 7759 2106
all 7760
imp 1816 2106
all 7762
imp 7763 2336
imp 7764 89
imp 7761 7765
imp 7765 7761
imp 7767 89
imp 7766 7768
imp 7769 89
all 7770
spec 2345 142 3177
spec 7771 127 7772
spec 7755 17 7773
mp 7745 3177 3177
intro 7775
intro 7776
mp 7747 7774 7777
intro 7778
dne 7779
= 846 142
imp 7781 89
all 7782
imp 7783 89
= 1012 764
imp 7785 89
all 7786
imp 7787 89
imp 7661 7665
imp 7788 7789
= 5744 17
imp 7791 89
all 7792
imp 7793 89
imp 2108 7763
imp 7794 7795
all 7796
spec 2114 142 3177
spec 7797 127 7798
spec 7790 17 7799
mp 7784 7800 3177
mp 2011 7801 3177
mp 7741 3177 7802
mp 2011 7803 3177
intro 7804
mp 7743 7780 7805
mp 7607 7739 7806
subst 7453 208 5 7695 7807
mp 7428 3177 7808
intro 7809
mp 2013 7687 7810
intro 7811
dne 7812
intro 7813
imp 2597 4035
imp 7815 89
imp 7816 89
imp 1318 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 7619
spec 7826 1 3177
mp 2008 7827 3177
mp 7442 7814 7828
mp 7428 3177 7829
intro 7830
gen 7831
mp 7382 7401 7832
intro 7833
dne 7834
intro 7835
gen 7836
intro 7837
gen 7838
mp 7243 7380 7839
intro 7840
gen 7841
gen 7842
mp 3082 7225 7843
intro 7844
= 5522 5323
imp 7846 89
all 7847
imp 7848 89
+ 5328 5520
= 17 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
imp 7857 89
imp 5319 7858
imp 7859 89
imp 7860 89
imp 1318 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
+ 5576 17
= 42 7870
+ 2270 1
= 8 7872
= 5 2270
imp 7873 7874
spec 40 1 3177
spec 39 5576 7876
spec 7875 17 7877
= 904 1
* 1 127
+ 2270 127
= 7880 7881
= 1 183
refl 6
law 7884
subst 7883 6 142 3177 7885
refl 142
law 7887
subst 3667 142 6 7886 7888
= 1323 1
* 4098 17
+ 51 17
* 7892 127
= 7893 1
+ 17 5576
+ 1 127
= 128 7896
spec 15 17 3177
spec 7897 5576 7898
+ 7084 5576
* 51 127
+ 7901 2270
+ 1 2270
= 7902 7903
refl 7900
law 7905
subst 7904 7084 17 7085 7906
* 7892 1
+ 55 70
= 7908 7909
spec 4228 5 4229
spec 7910 17 7911
subst 7894 7900 7895 7907 7912
subst 7894 7895 7870 7899 7913
= 1323 7880
= 183 1
= 25 42
spec 15 5 3177
spec 7917 51 7918
+ 17 51
= 1 7920
= 7920 1
+ 17 0
s 7923
= 7924 208
add0 5
law 7926
refl 3873
law 7928
subst 7925 3872 5 7927 7929
addS 5 0
law 7931
subst 7922 3873 6 7930 7932
refl 3867
law 7934
subst 7921 3867 6 7933 7935
subst 7916 3867 4098 7919 7936
* 6 17
refl 7938
law 7939
subst 7915 6 4098 7937 7940
subst 7890 7891 7870 7914 7941
subst 7882 6 142 7889 7942
imp 7784 89
imp 5403 89
imp 7788 89
= 7896 6789
imp 6720 7947
imp 6233 7948
imp 7946 7949
imp 7945 7950
= 5744 1009
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
= 13 1010
imp 6282 7957
imp 6901 7958
imp 7956 7959
imp 5760 7960
all 7961
= 5772 127
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
= 13 6152
imp 6955 7968
imp 2969 7969
imp 7967 7970
imp 5771 7971
all 7972
all 7973
spec 3028 142 3177
spec 7974 127 7975
spec 7962 17 7976
spec 7951 1 7977
mp 3673 7978 3177
mp 7944 7979 3177
mp 3286 7980 3177
mp 5348 7981 3177
subst 7879 161 7870 7943 7982
mp 7871 7878 7983
subst 6720 1 5576 7984 3177
mp 7869 3177 7985
intro 7986
gen 7987
mp 5350 5369 7988
intro 7989
dne 7990
intro 7991
intro 7992
intro 7993
intro 7994
gen 7995
gen 7996
gen 7997
gen 7998
mp 3062 7845 7999
intro 8000
imp 2974 1825
all 8002
all 8003
s 6095
+ 8005 1
= 8006 2995
imp 8007 89
all 8008
imp 8009 89
+ 3000 6095
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 89
imp 8004 8019
imp 8020 89
imp 8021 89
imp 1318 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
+ 127 142
s 8031
+ 8032 1
= 8033 2995
imp 8034 89
all 8035
imp 8036 89
+ 3000 8031
= 17 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8037 8043
imp 8044 89
imp 8045 89
imp 8004 8046
imp 8047 89
imp 8048 89
imp 1318 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 5316 1978
all 8058
all 8059
+ 142 764
s 8061
+ 8062 1
= 8063 5323
imp 8064 89
all 8065
imp 8066 89
+ 5328 8061
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 8060 8076
imp 8077 89
imp 8078 89
imp 1318 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8060 5337
imp 8088 89
imp 8089 89
imp 1318 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
+ 5 17
= 8099 1
imp 8098 8100
imp 8087 8101
imp 5712 2580
all 8103
all 8104
imp 8105 5732
imp 8106 89
imp 8107 89
imp 1318 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8105 6709
imp 8117 89
imp 8118 89
imp 1318 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 119
imp 8116 8128
all 8129
spec 7078 602 7079
spec 8130 13 8131
spec 8102 163 8132
= 435 5323
imp 8134 89
all 8135
imp 8136 89
+ 5328 142
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 5319 8146
imp 8147 89
imp 8148 89
imp 1318 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
= 2415 5323
imp 8158 89
all 8159
imp 8160 89
+ 5328 2413
= 17 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 89
imp 8060 8170
imp 8171 89
imp 8172 89
imp 1318 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 4046 8181
imp 8157 8182
= 2415 5718
imp 8184 89
all 8185
imp 8186 89
+ 5723 2413
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 8195 89
imp 8105 8196
imp 8197 89
imp 8198 89
imp 1318 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 3320 8207
imp 5743 8208
all 8209
* 2523 1604
= 184 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 5794
all 8216
all 8217
* 1782 764
s 8219
* 8220 5
s 8221
= 435 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 142
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8235 89
imp 8218 8236
imp 8237 89
imp 8238 89
imp 1318 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8215 3339
all 8248
all 8249
= 2415 8222
imp 8251 89
all 8252
imp 8253 89
+ 8227 2413
= 17 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
imp 8262 89
imp 8250 8263
imp 8264 89
imp 8265 89
imp 1318 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 7074 8274
imp 8247 8275
all 8276
all 8277
imp 5421 89
* 5501 1782
= 59 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 1342
all 8285
imp 8286 1362
imp 8286 89
imp 8288 1376
imp 8289 89
imp 8287 8290
imp 8291 89
imp 1337 8292
imp 6909 8293
all 8294
all 8295
= 435 6930
imp 8297 89
all 8298
imp 8299 89
+ 6935 142
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 8296 8309
imp 8310 89
imp 8311 89
imp 1318 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 6909 1978
all 8321
all 8322
= 2415 6930
imp 8324 89
all 8325
imp 8326 89
+ 6935 2413
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 89
imp 8323 8336
imp 8337 89
imp 8338 89
imp 1318 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 2008 8347
imp 8320 8348
all 8349
all 8350
all 8351
imp 8279 8352
imp 3673 8353
spec 2805 127 3177
spec 8354 17 8355
mp 2954 8356 3177
mp 2955 8357 3177
spec 8278 17 8358
spec 8210 1 8359
spec 8183 5 8360
mp 3020 8361 3177
mp 2969 8362 3177
mp 8057 8133 8363
* 764 1749
= 184 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 1978
all 8370
all 8371
* 127 1009
s 8373
* 8374 5
s 8375
= 5827 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 2911
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
imp 8389 89
imp 8372 8390
imp 8391 89
imp 8392 89
imp 1318 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 4866 2580
all 8402
all 8403
= 2910 4887
imp 8405 89
all 8406
imp 8407 89
+ 4892 2908
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
imp 8404 8417
imp 8418 89
imp 8419 89
imp 1318 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
all 8428
imp 4046 8429
spec 2942 17 3177
spec 8430 5 8431
mp 2969 8432 3177
spec 8401 127 8433
mp 8030 8364 8434
intro 8435
intro 8436
intro 8437
intro 8438
gen 8439
gen 8440
gen 8441
gen 8442
mp 3029 8001 8443
intro 8444
* 765 1604
= 184 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 1825
all 8451
all 8452
+ 1522 1
* 1486 5
s 8455
= 8454 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 1521
= 17 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
imp 8469 89
imp 8453 8470
imp 8471 89
imp 8472 89
imp 1318 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 2939 8481
all 8482
* 0 1009
= 184 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 1931
all 8489
all 8490
* 0 127
s 8492
+ 8493 1
* 0 142
s 8495
* 8496 5
s 8497
= 8494 8498
imp 8499 89
all 8500
imp 8501 89
* 1 8498
+ 8503 8492
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8502 8509
imp 8510 89
imp 8511 89
imp 8491 8512
imp 8513 89
imp 8514 89
imp 1318 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
ind 2939
imp 983 1825
all 8525
all 8526
+ 8496 1
= 8528 3414
imp 8529 89
all 8530
imp 8531 89
+ 3419 8495
= 17 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8532 8538
imp 8539 89
imp 8540 89
imp 8527 8541
imp 8542 89
imp 8543 89
imp 1318 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
= 1 7103
spec 49 5 3177
refl 956
law 8555
subst 8553 956 0 8554 8556
= 1 956
spec 49 1 3177
refl 48
law 8560
subst 8558 48 0 8559 8561
subst 7323 0 48 8562 7373
subst 8552 0 956 8557 8563
mp 8523 8524 8564
imp 983 1978
all 8566
all 8567
* 434 764
s 8569
+ 8570 1
= 8571 3414
imp 8572 89
all 8573
imp 8574 89
+ 3419 8569
= 17 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8575 8581
imp 8582 89
imp 8583 89
imp 8568 8584
imp 8585 89
imp 8586 89
imp 1318 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
+ 17 6184
* 208 17
* 5 127
+ 127 8598
= 8599 1
+ 6184 17
* 6 127
= 1 8602
= 8602 1
* 298 17
* 4098 127
= 8606 1
spec 7897 6184 7898
+ 7084 6184
+ 7901 8598
+ 1 8598
= 8610 8611
refl 8609
law 8613
subst 8612 7084 17 7085 8614
spec 4228 1 4229
spec 4227 17 8616
subst 8607 8609 8596 8615 8617
subst 8607 8596 8601 8608 8618
= 8602 7880
refl 8597
law 8621
subst 8620 208 298 3886 8622
subst 8604 8605 8601 8619 8623
subst 8603 8597 8601 8624 8622
subst 8600 8601 8597 8625 8608
* 1009 1749
+ 1749 8627
= 184 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 1978
all 8633
all 8634
+ 1009 6083
s 8636
* 8637 5
s 8638
= 480 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 127
= 17 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
imp 8652 89
imp 8635 8653
imp 8654 89
imp 8655 89
imp 1318 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
+ 5 64
* 208 5
= 7895 1
+ 64 5
= 1 7938
= 7938 1
* 298 5
= 7891 1
spec 7917 64 7918
+ 1304 64
+ 1 5576
= 7900 8675
spec 56 5 3177
refl 8674
law 8678
subst 8676 1304 5 8677 8679
spec 4227 5 8616
subst 8672 8674 8665 8680 8681
subst 8672 8665 8668 8673 8682
= 7938 6184
refl 8666
law 8685
subst 8684 208 298 3886 8686
subst 8670 8671 8668 8683 8687
subst 8669 8666 8668 8688 8686
subst 8667 8668 8666 8689 8673
= 184 8627
imp 8691 89
all 8692
imp 8693 89
imp 8694 1978
all 8695
all 8696
s 6083
* 8698 5
s 8699
= 480 8700
imp 8701 89
all 8702
imp 8703 89
* 1 8700
+ 8705 127
= 17 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8704 8711
imp 8712 89
imp 8713 89
imp 8697 8714
imp 8715 89
imp 8716 89
imp 1318 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
= 2864 8639
imp 8726 89
all 8727
imp 8728 89
+ 8644 2862
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 89
imp 8635 8738
imp 8739 89
imp 8740 89
imp 1318 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8725 8749
+ 1782 1009
= 184 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 2580
all 8756
all 8757
+ 1009 127
s 8759
+ 8760 1
+ 1604 142
s 8762
* 8763 5
s 8764
= 8761 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 8759
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 89
imp 8758 8779
imp 8780 89
imp 8781 89
imp 1318 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 7396 8790
all 8791
imp 1742 3339
all 8793
all 8794
imp 8795 1829
imp 8796 89
imp 8797 89
imp 1318 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
+ 2363 1009
= 184 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 3339
all 8812
all 8813
+ 1749 142
s 8815
* 8816 5
s 8817
= 2864 8818
imp 8819 89
all 8820
imp 8821 89
* 1 8818
+ 8823 2862
= 17 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8822 8829
imp 8830 89
imp 8831 89
imp 8814 8832
imp 8833 89
imp 8834 89
imp 1318 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8806 8843
all 8844
all 8845
imp 4046 8846
spec 2898 17 3177
spec 8847 5 8848
mp 2969 8849 3177
spec 8792 6184 8850
spec 8750 64 8851
mp 2939 8852 3177
subst 8664 8665 8666 8690 8853
subst 8595 8596 8597 8626 8854
intro 8855
gen 8856
mp 8483 8565 8857
intro 8858
gen 8859
gen 8860
mp 2943 8445 8861
intro 8862
imp 1848 1978
all 8864
all 8865
imp 8866 1868
imp 8867 89
imp 8868 89
imp 1318 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
+ 1749 1844
= 184 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 1978
all 8883
all 8884
+ 1009 434
s 8886
* 8887 5
s 8888
= 2864 8889
imp 8890 89
all 8891
imp 8892 89
* 1 8889
+ 8894 2862
= 17 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8893 8900
imp 8901 89
imp 8902 89
imp 8885 8903
imp 8904 89
imp 8905 89
imp 1318 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8877 8914
all 8915
imp 2895 8916
all 8917
+ 1604 0
= 184 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 1825
all 8924
all 8925
+ 764 0
s 8927
* 8928 5
s 8929
= 2415 8930
imp 8931 89
all 8932
imp 8933 89
* 1 8930
+ 8935 2413
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8934 8941
imp 8942 89
imp 8943 89
imp 8926 8944
imp 8945 89
imp 8946 89
imp 1318 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 7323 8955
all 8956
ind 2895
+ 1749 0
= 184 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 1978
all 8964
all 8965
+ 1009 0
s 8967
* 8968 5
s 8969
= 2864 8970
imp 8971 89
all 8972
imp 8973 89
* 1 8970
+ 8975 2862
= 17 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8974 8981
imp 8982 89
imp 8983 89
imp 8966 8984
imp 8985 89
imp 8986 89
imp 1318 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 7328 1385
imp 8996 89
imp 8997 89
imp 1318 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 7350 5387
imp 9006 9007
imp 1322 2580
all 9009
all 9010
imp 9011 7171
imp 9012 89
imp 9013 89
imp 1318 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9011 1947
imp 9023 89
imp 9024 89
imp 1318 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 119
imp 9022 9034
all 9035
spec 7078 0 7079
spec 9036 0 9037
spec 9008 1 9038
spec 1396 17 3177
mp 7312 9039 9040
mp 7323 9041 3177
+ 8928 1
= 9043 3414
imp 9044 89
all 9045
imp 9046 89
+ 3419 8927
= 17 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 9055 89
imp 8568 9056
imp 9057 89
imp 9058 89
imp 1318 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
+ 127 0
= 1 9068
add0 17
law 9070
refl 7923
law 9072
subst 9069 7923 17 9071 9073
= 1 7923
refl 3872
law 9076
subst 9075 3872 5 7927 9077
subst 4046 5 3872 9078 3177
subst 9067 17 7923 9074 9079
subst 8995 0 1 9042 9080
intro 9081
gen 9082
mp 8957 8958 9083
imp 2594 89
all 9085
imp 8806 89
all 9087
imp 9088 89
spec 1917 127 3177
spec 9089 5 9090
+ 1782 2058
= 184 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 2580
all 9097
all 9098
+ 2866 1
+ 1604 765
s 9101
* 9102 5
s 9103
= 9100 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 2865
= 17 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
imp 9117 89
imp 9099 9118
imp 9119 89
imp 9120 89
imp 1318 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
+ 1782 1604
= 184 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 2580
all 9135
all 9136
+ 1604 764
s 9138
* 9139 5
s 9140
= 8761 9141
imp 9142 89
all 9143
imp 9144 89
* 1 9141
+ 9146 8759
= 17 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9145 9152
imp 9153 89
imp 9154 89
imp 9137 9155
imp 9156 89
imp 9157 89
imp 1318 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 7741 89
+ 2363 2626
= 184 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 3339
all 9173
all 9174
+ 1604 127
s 9176
+ 9177 1
s 8878
* 9179 5
s 9180
= 9178 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 9176
= 17 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
imp 9194 89
imp 9175 9195
imp 9196 89
imp 9197 89
imp 1318 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 7741 209
imp 9167 119
imp 9208 89
imp 9207 9209
imp 2062 2580
all 9211
all 9212
imp 9213 7417
imp 9214 89
imp 9215 89
imp 1318 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 2522 3339
all 9225
all 9226
imp 9227 2556
imp 9228 89
imp 9229 89
imp 1318 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 2630 3339
all 9239
all 9240
imp 9241 2750
imp 9242 89
imp 9243 89
imp 1318 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 1922 7476
all 9253
imp 9254 2094
imp 9254 89
imp 9256 261
imp 9257 89
imp 9255 9258
imp 9259 89
imp 9252 9260
imp 9238 9261
imp 3290 5031
all 9263
all 9264
imp 9265 3389
imp 9266 89
imp 9267 89
imp 1318 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 7504 5031
all 9277
all 9278
imp 9279 7524
imp 9280 89
imp 9281 89
imp 1318 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 1816 7536
all 9291
imp 9292 2094
imp 9292 89
imp 9294 261
imp 9295 89
imp 9293 9296
imp 9297 89
imp 9290 9298
imp 9276 9299
all 9300
= 59 5501
imp 9302 89
all 9303
imp 9304 89
imp 9305 1342
all 9306
imp 9307 1362
imp 9307 89
imp 9309 1376
imp 9310 89
imp 9308 9311
imp 9312 89
imp 1337 9313
imp 1965 9314
all 9315
all 9316
imp 9317 2040
imp 9318 89
imp 9319 89
imp 1318 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 2062 9314
all 9329
all 9330
imp 9331 2082
imp 9332 89
imp 9333 89
imp 1318 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 1969 2009
all 9343
imp 9344 2094
imp 9344 89
imp 9346 261
imp 9347 89
imp 9345 9348
imp 9349 89
imp 9342 9350
imp 9328 9351
all 9352
all 9353
spec 2104 142 3177
spec 9354 17 9355
spec 9301 1 9356
spec 9262 5 9357
mp 2594 9358 3177
mp 9224 9359 3177
mp 9208 3177 3177
intro 9361
intro 9362
mp 9210 9360 9363
intro 9364
dne 9365
mp 9167 9366 3177
subst 515 5 1 9367 4824
imp 983 3339
all 9369
all 9370
+ 8763 1
= 9372 3414
imp 9373 89
all 9374
imp 9375 89
+ 3419 8762
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 89
imp 9371 9385
imp 9386 89
imp 9387 89
imp 1318 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
s 148
+ 142 183
= 2863 1
+ 51 842
+ 764 394
= 1 9401
= 9401 1
+ 142 7892
+ 51 127
+ 764 9405
= 9406 1
+ 51 148
+ 51 2862
= 9409 298
+ 764 1
+ 1 764
= 9411 9412
spec 15 142 3177
spec 9413 17 9414
refl 9408
law 9416
subst 9410 148 842 9415 9417
+ 764 298
+ 51 9411
= 9419 9420
+ 1009 8
+ 1009 1
+ 5 9423
= 9422 9424
all 9425
spec 34 142 3177
spec 9426 51 9427
spec 9421 17 9428
subst 9407 9408 9400 9418 9429
= 9401 9411
= 394 1
spec 7897 51 7898
+ 127 51
= 1 9434
= 9434 1
s 9068
= 9437 208
refl 7924
law 9439
subst 9438 7923 17 9071 9440
addS 17 0
law 9442
subst 9436 7924 183 9441 9443
refl 7920
law 9445
subst 9435 7920 183 9444 9446
subst 9432 7920 7892 9433 9447
refl 9398
law 9449
subst 9431 183 7892 9448 9450
subst 9403 9404 9400 9430 9451
subst 9402 9398 9400 9452 9450
+ 842 51
+ 127 764
+ 9455 51
= 9456 1
+ 51 142
+ 17 9458
+ 127 298
+ 51 128
= 9460 9461
+ 142 8
+ 5 143
= 9463 9464
all 9465
spec 34 17 3177
spec 9466 51 9467
spec 9462 142 9468
+ 142 51
+ 17 9470
+ 764 51
+ 127 9472
= 9473 128
spec 9413 51 9414
refl 9471
law 9476
subst 9474 9470 9458 9475 9477
+ 9455 1
+ 127 9411
= 9479 9480
+ 142 5
+ 9482 1
= 9483 9463
all 9484
spec 23 17 3177
spec 9485 142 9486
spec 9481 51 9487
subst 9457 9471 9459 9478 9488
subst 9457 9459 9400 9469 9489
s 842
= 1 9456
+ 842 0
s 9493
+ 9455 0
s 9495
= 9496 208
add0 842
law 9498
refl 9494
law 9500
subst 9497 9493 842 9499 9501
addS 842 0
law 9503
subst 9457 9494 9491 9502 9504
refl 9454
law 9506
subst 9492 9454 9491 9505 9507
= 2863 208
refl 9397
law 9510
subst 9509 148 842 9415 9511
subst 9399 9491 9454 9508 9512
subst 9399 9454 9400 9490 9513
subst 9399 9400 9398 9453 9514
+ 2363 1749
s 9516
= 184 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 3339
all 9522
all 9523
s 2854
s 9525
* 9526 5
s 9527
= 480 9528
imp 9529 89
all 9530
imp 9531 89
* 1 9528
+ 9533 127
= 17 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9532 9539
imp 9540 89
imp 9541 89
imp 9524 9542
imp 9543 89
imp 9544 89
imp 1318 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
refl 128
law 9554
= 59 2865
imp 9556 89
all 9557
imp 9558 89
imp 9559 259
imp 1341 9560
all 9561
imp 9562 89
= 184 9516
imp 9564 89
all 9565
imp 9566 89
imp 9567 3339
all 9568
all 9569
* 9525 5
s 9571
= 480 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 127
= 17 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
imp 9585 89
imp 9570 9586
imp 9587 89
imp 9588 89
imp 1318 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
= 59 9138
imp 9598 89
all 9599
imp 9600 89
imp 9601 259
imp 1922 9602
all 9603
imp 9604 89
imp 9605 9553
imp 9597 9606
imp 1742 5031
all 9608
all 9609
imp 9610 1829
imp 9611 89
imp 9612 89
imp 1318 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 1848 5031
all 9622
all 9623
imp 9624 1868
imp 9625 89
imp 9626 89
imp 1318 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 1820 9635
imp 9621 9636
all 9637
spec 1883 142 3177
spec 9638 148 9639
spec 9607 128 9640
mp 9166 9641 3177
imp 9562 7741
imp 7741 9562
imp 9644 89
imp 9643 9645
+ 1604 17
= 59 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 259
imp 1922 9652
all 9653
imp 9654 7665
imp 7665 9654
imp 9656 89
imp 9655 9657
imp 9658 89
spec 2824 142 3177
spec 9659 17 9660
mp 9643 3177 3177
intro 9662
intro 9663
mp 9646 9661 9664
intro 9665
dne 9666
mp 9562 9667 3177
mp 7741 3177 9668
intro 9669
mp 9563 9642 9670
subst 9553 128 128 9555 9671
subst 9396 9397 9398 9515 9672
subst 9206 1 5 9368 9673
mp 9129 3177 9674
intro 9675
mp 9207 3177 3177
intro 9677
intro 9678
mp 9210 9360 9679
intro 9680
dne 9681
mp 7741 9682 3177
subst 515 5 208 9683 4824
+ 1604 434
s 9685
+ 9686 1
= 9687 3414
imp 9688 89
all 9689
imp 9690 89
+ 3419 9685
= 17 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
imp 9699 89
imp 9371 9700
imp 9701 89
imp 9702 89
imp 1318 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
s 128
+ 127 208
s 9482
= 9714 1
+ 51 7896
+ 142 6
= 1 9717
= 9717 1
+ 142 4098
= 9720 1
+ 51 9482
= 9722 298
+ 1 142
= 143 9724
spec 15 127 3177
spec 9725 1 9726
refl 9461
law 9728
subst 9723 128 7896 9727 9729
+ 142 298
+ 51 143
= 9731 9732
+ 764 8
+ 5 9411
= 9734 9735
all 9736
spec 34 127 3177
spec 9737 51 9738
spec 9733 1 9739
subst 9721 9461 9716 9730 9740
= 9717 143
refl 9713
law 9743
subst 9742 208 298 3886 9744
subst 9719 9460 9716 9741 9745
subst 9718 9713 9716 9746 9744
+ 7896 51
+ 5 142
+ 9749 51
= 9750 1
+ 1 9405
+ 5 298
= 9753 4100
spec 34 1 3177
spec 33 51 9755
spec 9754 127 9756
+ 1 9434
+ 5 9470
= 9759 8
spec 9725 51 9726
refl 9758
law 9762
subst 9760 9434 9405 9761 9763
+ 9749 1
= 9765 9464
spec 23 1 3177
spec 22 127 9767
spec 9766 51 9768
subst 9751 9758 9752 9764 9769
subst 9751 9752 9716 9757 9770
s 7896
= 1 9750
+ 7896 0
s 9774
+ 9749 0
s 9776
= 9777 208
add0 7896
law 9779
refl 9775
law 9781
subst 9778 9774 7896 9780 9782
addS 7896 0
law 9784
subst 9751 9775 9772 9783 9785
refl 9748
law 9787
subst 9773 9748 9772 9786 9788
= 9714 208
refl 9712
law 9791
subst 9790 128 7896 9727 9792
subst 9715 9772 9748 9789 9793
subst 9715 9748 9716 9771 9794
subst 9715 9716 9713 9747 9795
= 400 9528
imp 9797 89
all 9798
imp 9799 89
+ 9533 394
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 89
imp 9524 9809
imp 9810 89
imp 9811 89
imp 1318 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9604 9820
imp 9597 9821
imp 9624 1897
imp 9823 89
imp 9824 89
imp 1318 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 1818 9833
imp 9621 9834
all 9835
spec 1912 142 3177
spec 9836 148 9837
spec 9822 128 9838
mp 9166 9839 3177
mp 9644 3177 3177
intro 9841
intro 9842
mp 9646 9661 9843
intro 9844
dne 9845
mp 7741 9846 3177
mp 9562 9840 9847
subst 9553 9712 9713 9796 9848
subst 9711 9397 9398 9515 9849
subst 9206 208 5 9684 9850
mp 9129 3177 9851
intro 9852
mp 9167 9676 9853
intro 9854
dne 9855
intro 9856
imp 9227 4035
imp 9858 89
imp 9859 89
imp 1318 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
= 9178 9572
imp 9869 89
all 9870
imp 9871 89
+ 9577 9176
= 17 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9872 9878
imp 9879 89
imp 9880 89
imp 9570 9881
imp 9882 89
imp 9883 89
imp 1318 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9868 9892
spec 9893 1 3177
mp 2594 9894 3177
mp 9166 9857 9895
mp 9129 3177 9896
intro 9897
gen 9898
mp 9086 9091 9899
intro 9900
dne 9901
intro 9902
gen 9903
intro 9904
gen 9905
mp 8918 9084 9906
intro 9907
gen 9908
gen 9909
mp 2899 8863 9910
intro 9911
= 59 2413
imp 9913 89
all 9914
imp 9915 89
imp 9916 259
imp 1587 9917
spec 9918 1 3177
mp 510 9919 3177
= 70 9482
imp 9921 89
all 9922
imp 9923 89
imp 291 9924
imp 3376 9925
spec 2810 1 3177
spec 2809 17 9927
spec 9926 5 9928
mp 510 9929 3177
mp 258 9930 3177
mp 2815 9920 9931
intro 9932
intro 9933
gen 9934
intro 9935
mp 2819 3177 9936
spec 1841 1 3177
mp 510 9938 3177
imp 9924 291
imp 3376 9940
spec 721 1 3177
spec 720 17 9942
spec 9941 5 9943
mp 510 9944 3177
mp 2815 9945 3177
mp 258 9939 9946
intro 9947
intro 9948
gen 9949
intro 9950
mp 2820 9937 9951
intro 9952
gen 9953
gen 9954
mp 2825 9912 9955
intro 9956
= 742 877
imp 9958 89
all 9959
imp 9960 89
= 846 2413
imp 9962 89
all 9963
imp 9964 89
* 142 8
= 9966 877
spec 9963 8 3177
* 764 18
= 9969 1
+ 740 742
* 764 17
+ 9972 843
= 9973 1
= 855 143
refl 752
law 9976
subst 9975 742 17 3177 9977
+ 1 843
= 9973 9979
refl 9971
law 9981
subst 9980 740 127 3177 9982
subst 9974 752 877 9978 9983
* 764 25
+ 9972 846
= 9985 9986
* 1009 8
+ 1010 1012
= 9988 9989
all 9990
spec 74 142 3177
spec 9991 5 9992
spec 9987 1 9993
subst 9970 9971 877 9984 9994
mp 9967 9968 9995
intro 9996
mp 9965 3177 9997
intro 9998
gen 9999
mp 6190 3177 10000
intro 10001
dne 10002
mp 9961 3177 10003
intro 10004
gen 10005
mp 333 3177 10006
intro 10007
dne 10008
intro 10009
intro 10010
gen 10011
gen 10012
gen 10013
mp 2811 9957 10014
intro 10015
* 1782 2058
= 184 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 2377
all 10022
all 10023
* 1604 765
s 10025
* 10026 5
s 10027
= 435 10028
imp 10029 89
all 10030
imp 10031 89
* 1 10028
+ 10033 142
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10032 10039
imp 10040 89
imp 10041 89
imp 10024 10042
imp 10043 89
imp 10044 89
imp 1318 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10021 1978
all 10054
all 10055
= 2415 10028
imp 10057 89
all 10058
imp 10059 89
+ 10033 2413
= 17 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 10068 89
imp 10056 10069
imp 10070 89
imp 10071 89
imp 1318 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 2093 10080
imp 10053 10081
all 10082
all 10083
imp 2443 10084
all 10085
* 1749 0
= 184 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 2988
all 10092
all 10093
* 1009 0
s 10095
* 10096 5
s 10097
= 435 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 142
= 17 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
imp 10111 89
imp 10094 10112
imp 10113 89
imp 10114 89
imp 1318 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10091 1825
all 10124
all 10125
= 2415 10098
imp 10127 89
all 10128
imp 10129 89
+ 10103 2413
= 17 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 10138 89
imp 10126 10139
imp 10140 89
imp 10141 89
imp 1318 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 7323 10150
imp 10123 10151
all 10152
all 10153
ind 2443
imp 7431 2040
imp 10156 89
imp 10157 89
imp 1318 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
= 2415 1983
imp 10167 89
all 10168
imp 10169 89
+ 1988 2413
= 17 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10170 10176
imp 10177 89
imp 10178 89
imp 1981 10179
imp 10180 89
imp 10181 89
imp 1318 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 7350 10190
imp 10166 10191
all 10192
all 10193
* 5 0
* 17 0
= 1 10196
mul0 5
law 10198
refl 10195
law 10200
subst 10197 10195 0 10199 10201
= 1 18
= 13 5
imp 7276 7171
imp 10205 89
imp 10206 89
imp 1318 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 1322 2377
all 10216
all 10217
imp 10218 1947
imp 10219 89
imp 10220 89
imp 1318 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 206
spec 1960 602 3177
spec 10230 5 10231
mp 10215 10232 3177
subst 515 5 0 10233 4824
spec 3 1 3177
subst 10204 0 5 10234 10235
refl 8
law 10237
subst 10203 8 1 10236 10238
subst 7350 1 8 10239 3177
intro 10240
intro 10241
gen 10242
gen 10243
subst 10194 0 10195 10202 10244
mp 10154 10155 10245
= 127 208
imp 10247 89
all 10248
spec 213 17 3177
= 0 17
spec 5389 17 5390
spec 3847 17 3852
mp 672 10253 3854
mp 2350 3177 3177
intro 10255
intro 10256
mp 2355 3177 10257
intro 10258
dne 10259
mp 2350 10254 10260
mp 597 10252 10261
refl 17
law 10263
subst 630 17 0 3177 10264
mp 10251 10262 10265
intro 10266
mp 2237 10250 10267
* 2363 2626
= 184 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 2537
all 10274
all 10275
* 1749 1844
s 10277
* 10278 5
s 10279
= 435 10280
imp 10281 89
all 10282
imp 10283 89
* 1 10280
+ 10285 142
= 17 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
imp 10293 89
imp 10276 10294
imp 10295 89
imp 10296 89
imp 1318 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10273 2580
all 10306
all 10307
= 2415 10280
imp 10309 89
all 10310
imp 10311 89
+ 10285 2413
= 17 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 89
imp 10308 10321
imp 10322 89
imp 10323 89
imp 1318 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 2761 10332
imp 10305 10333
all 10334
all 10335
imp 1965 5794
all 10337
all 10338
imp 10339 2040
imp 10340 89
imp 10341 89
imp 1318 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 7052 10179
imp 10351 89
imp 10352 89
imp 1318 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 7535 10361
imp 10350 10362
all 10363
all 10364
+ 163 208
* 127 6
+ 6184 6
* 1 183
= 10368 10369
refl 127
law 10371
subst 2948 127 208 3177 10372
+ 7938 6
= 10374 1
+ 1 8668
+ 51 10376
* 208 6
* 6 183
= 1 10379
= 10379 1
* 298 4098
* 4098 7892
= 10383 1
+ 1 64
+ 4098 10385
+ 5 5576
+ 7892 10387
= 10388 1
+ 5 10385
+ 51 10390
+ 17 10387
+ 51 10392
= 10393 298
= 10392 1
+ 1 8665
+ 5 7895
= 10397 8
refl 10396
law 10399
subst 10398 8665 8668 8673 10400
+ 127 8
+ 5 128
= 10402 10403
all 10404
spec 34 5 3177
spec 10405 1 10406
spec 32 64 10407
subst 10395 10396 10376 10401 10408
refl 10391
law 10410
subst 10394 10390 10376 10409 10411
+ 7892 1
+ 51 25
= 10413 10414
spec 4102 5 4103
spec 10415 10385 10416
subst 10389 10391 10377 10412 10417
* 51 4098
* 1 4098
+ 10419 10420
* 51 7892
* 5 7892
+ 10422 10423
= 10424 1
+ 4098 10420
+ 7892 10423
= 10427 10413
= 10423 1
+ 52 64
+ 3440 5576
= 10431 8675
refl 10430
law 10433
subst 10432 52 1 3493 10434
* 5 298
+ 3440 59
= 10436 10437
spec 74 1 3177
spec 73 51 10439
spec 10438 5 10440
subst 10429 10430 10385 10435 10441
refl 10426
law 10443
subst 10428 10420 10385 10442 10444
+ 1 10423
= 10424 10446
= 10422 1
+ 350 1304
+ 350 7084
= 10450 1
+ 51 1304
+ 51 7084
= 10453 298
refl 10452
law 10455
subst 10454 1304 5 8677 10456
+ 1 7084
= 10450 10458
refl 10449
law 10460
subst 10459 350 51 4192 10461
subst 10451 10452 4098 10457 10462
spec 4204 5 4210
subst 10448 10449 4098 10463 10464
refl 10421
law 10466
subst 10447 10419 4098 10465 10467
subst 10425 10426 10386 10445 10468
spec 4227 4098 8616
subst 10384 10421 10386 10469 10470
subst 10384 10386 10377 10418 10471
* 298 6
* 4098 183
= 10474 4225
refl 10473
law 10476
subst 10475 6 4098 7937 10477
= 10379 10369
refl 10378
law 10480
subst 10479 208 298 3886 10481
subst 10381 10473 10382 10478 10482
subst 10381 10382 10377 10472 10483
subst 10380 10378 10377 10484 10481
+ 8668 298
+ 7870 4098
= 10487 1
+ 51 13
+ 64 10489
+ 51 8099
+ 5576 10491
= 10492 1
+ 64 13
+ 51 10494
+ 5576 8099
+ 51 10496
= 10497 298
+ 5576 8
+ 5576 1
+ 5 10500
= 10499 10501
+ 2270 8
+ 5 7872
= 10503 10504
all 10505
spec 34 64 3177
spec 10506 1 10507
spec 10502 5 10508
refl 10495
law 10510
subst 10498 10494 10376 10509 10511
+ 5576 298
+ 51 10500
= 10513 10514
spec 10506 51 10507
spec 10515 13 10516
subst 10493 10495 10377 10512 10517
+ 64 9753
+ 17 4098
+ 5576 10520
= 10521 10500
= 10520 1
+ 51 18
= 10524 298
spec 7917 1 7918
refl 4100
law 10527
subst 10525 8 13 10526 10528
+ 17 298
= 10530 10414
spec 10405 51 10406
spec 10531 1 10532
subst 10523 4100 10489 10529 10533
refl 10519
law 10535
subst 10522 9753 10489 10534 10536
+ 7870 1
+ 5576 25
= 10538 10539
+ 2270 5
+ 10541 1
= 10542 10503
all 10543
spec 23 64 3177
spec 10544 5 10545
spec 10540 298 10546
subst 10488 10519 10490 10537 10547
subst 10488 10490 10377 10518 10548
+ 8668 208
+ 7870 6
= 10551 10538
refl 10550
law 10553
subst 10552 208 298 3886 10554
+ 1 6
= 10374 10556
+ 8666 208
refl 10558
law 10559
subst 10557 8666 8668 8688 10560
subst 10375 10550 10486 10555 10561
subst 10375 10486 10377 10549 10562
subst 10375 10377 10378 10485 10563
subst 10370 208 127 10373 10564
* 2523 1782
+ 10566 2058
= 184 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 5794
all 10572
all 10573
+ 2358 765
s 10575
* 10576 5
s 10577
= 435 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 142
= 17 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
imp 10591 89
imp 10574 10592
imp 10593 89
imp 10594 89
imp 1318 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10571 3339
all 10604
all 10605
= 2415 10578
imp 10607 89
all 10608
imp 10609 89
+ 10583 2413
= 17 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 10618 89
imp 10606 10619
imp 10620 89
imp 10621 89
imp 1318 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 7535 10630
imp 10603 10631
all 10632
all 10633
imp 798 10634
= 184 2699
imp 10636 89
all 10637
imp 10638 89
imp 10639 2537
all 10640
all 10641
s 2708
* 10643 5
s 10644
= 435 10645
imp 10646 89
all 10647
imp 10648 89
* 1 10645
+ 10650 142
= 17 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10649 10656
imp 10657 89
imp 10658 89
imp 10642 10659
imp 10660 89
imp 10661 89
imp 1318 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10639 2580
all 10671
all 10672
= 2415 10645
imp 10674 89
all 10675
imp 10676 89
+ 10650 2413
= 17 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10685 89
imp 10673 10686
imp 10687 89
imp 10688 89
imp 1318 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 7825 10697
imp 10670 10698
all 10699
all 10700
= 7 1009
imp 10702 89
all 10703
imp 10704 89
* 5018 1749
+ 10706 2058
= 184 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 5889
all 10712
all 10713
* 2363 1009
+ 10715 765
s 10716
* 10717 5
s 10718
= 435 10719
imp 10720 89
all 10721
imp 10722 89
* 1 10719
+ 10724 142
= 17 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10723 10730
imp 10731 89
imp 10732 89
imp 10714 10733
imp 10734 89
imp 10735 89
imp 1318 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 2630 5031
all 10745
all 10746
imp 10747 2750
imp 10748 89
imp 10749 89
imp 1318 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10711 5031
all 10759
all 10760
= 2415 10719
imp 10762 89
all 10763
imp 10764 89
+ 10724 2413
= 17 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10765 10771
imp 10772 89
imp 10773 89
imp 10761 10774
imp 10775 89
imp 10776 89
imp 1318 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10758 10785
imp 10744 10786
all 10787
all 10788
imp 10705 10789
all 10790
imp 8278 10791
imp 7944 10792
imp 3673 10793
imp 6200 89
= 7 1604
imp 10796 89
all 10797
imp 10798 89
+ 6910 2058
= 184 10800
imp 10801 89
all 10802
imp 10803 89
* 5584 2363
= 59 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 1342
all 10810
imp 10811 1362
imp 10811 89
imp 10813 1376
imp 10814 89
imp 10812 10815
imp 10816 89
imp 1337 10817
imp 10804 10818
all 10819
all 10820
* 2523 1009
+ 10822 765
s 10823
* 10824 5
s 10825
= 435 10826
imp 10827 89
all 10828
imp 10829 89
* 1 10826
+ 10831 142
= 17 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10830 10837
imp 10838 89
imp 10839 89
imp 10821 10840
imp 10841 89
imp 10842 89
imp 1318 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10804 2580
all 10852
all 10853
= 2415 10826
imp 10855 89
all 10856
imp 10857 89
+ 10831 2413
= 17 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
imp 10866 89
imp 10854 10867
imp 10868 89
imp 10869 89
imp 1318 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 2761 10878
imp 10851 10879
all 10880
all 10881
imp 10799 10882
all 10883
imp 8351 10884
imp 10795 10885
imp 7945 10886
all 10887
spec 2799 127 3177
spec 10888 17 10889
spec 10794 5 10890
mp 2954 10891 3177
mp 2955 10892 3177
mp 10701 10893 3177
spec 10635 1 10894
imp 3839 201
spec 125 208 3177
spec 10896 127 10897
mp 3030 10898 10373
mp 601 10895 10899
subst 10365 10366 10367 10565 10900
mp 10336 3177 10901
intro 10902
gen 10903
mp 10249 10268 10904
intro 10905
dne 10906
intro 10907
gen 10908
mp 10086 10246 10909
intro 10910
intro 10911
gen 10912
gen 10913
mp 2806 10016 10914
intro 10915
= 1346 142
imp 10917 89
all 10918
imp 10919 89
+ 2699 7508
= 184 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 2537
all 10926
all 10927
+ 2708 2066
s 10929
* 10930 5
s 10931
= 435 10932
imp 10933 89
all 10934
imp 10935 89
* 1 10932
+ 10937 142
= 17 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10936 10943
imp 10944 89
imp 10945 89
imp 10928 10946
imp 10947 89
imp 10948 89
imp 1318 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10925 2580
all 10958
all 10959
= 2415 10932
imp 10961 89
all 10962
imp 10963 89
+ 10937 2413
= 17 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10964 10970
imp 10971 89
imp 10972 89
imp 10960 10973
imp 10974 89
imp 10975 89
imp 1318 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 2761 10984
imp 10957 10985
all 10986
all 10987
imp 10920 10988
imp 2793 10989
all 10990
+ 2358 51
= 184 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 2377
all 10997
all 10998
+ 2381 51
s 11000
* 11001 5
s 11002
= 435 11003
imp 11004 89
all 11005
imp 11006 89
* 1 11003
+ 11008 142
= 17 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
imp 11016 89
imp 10999 11017
imp 11018 89
imp 11019 89
imp 1318 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 10996 1978
all 11029
all 11030
= 2415 11003
imp 11032 89
all 11033
imp 11034 89
+ 11008 2413
= 17 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11035 11041
imp 11042 89
imp 11043 89
imp 11031 11044
imp 11045 89
imp 11046 89
imp 1318 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 2093 11055
imp 11028 11056
all 11057
all 11058
imp 597 11059
ind 2793
imp 1965 2537
all 11062
all 11063
imp 11064 2040
imp 11065 89
imp 11066 89
imp 1318 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 2583 10179
imp 11076 89
imp 11077 89
imp 1318 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 2761 11086
imp 11075 11087
all 11088
all 11089
+ 70 51
s 163
= 11092 1
+ 51 6184
+ 163 51
= 1 11095
= 11095 1
+ 6184 51
+ 8598 1
= 11099 8611
spec 15 6184 3177
spec 11100 51 11101
= 11095 3864
= 330 7880
spec 66 17 3177
spec 11104 1 11105
refl 11091
law 11107
subst 11103 70 6184 11106 11108
subst 11097 11098 11094 11102 11109
subst 11096 11091 11094 11110 11108
s 6184
+ 8598 51
= 1 11113
= 11113 1
+ 6184 0
s 11116
+ 8598 0
s 11118
= 11119 208
add0 6184
law 11121
refl 11117
law 11123
subst 11120 11116 6184 11122 11124
addS 6184 0
law 11126
subst 11115 11117 11112 11125 11127
refl 11098
law 11129
subst 11114 11098 11112 11128 11130
= 11092 208
refl 1504
law 11133
subst 11132 70 6184 11106 11134
subst 11093 11112 11098 11131 11135
subst 11093 11098 11094 11102 11136
subst 11093 11094 11091 11111 11137
imp 5261 2537
all 11139
all 11140
= 435 5282
imp 11142 89
all 11143
imp 11144 89
+ 5287 142
= 17 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11145 11151
imp 11152 89
imp 11153 89
imp 11141 11154
imp 11155 89
imp 11156 89
imp 1318 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 5261 2580
all 11166
all 11167
= 2415 5282
imp 11169 89
all 11170
imp 11171 89
+ 5287 2413
= 17 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
imp 11180 89
imp 11168 11181
imp 11182 89
imp 11183 89
imp 1318 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 2594 11192
imp 11165 11193
all 11194
all 11195
s 5257
= 184 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 2537
all 11202
all 11203
s 5280
* 11205 5
s 11206
= 435 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 142
= 17 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
imp 11220 89
imp 11204 11221
imp 11222 89
imp 11223 89
imp 1318 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 9213 2082
imp 11233 89
imp 11234 89
imp 1318 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11201 2580
all 11244
all 11245
= 2415 11207
imp 11247 89
all 11248
imp 11249 89
+ 11212 2413
= 17 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
imp 11258 89
imp 11246 11259
imp 11260 89
imp 11261 89
imp 1318 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11243 11270
imp 11232 11271
all 11272
all 11273
imp 11196 11274
imp 2955 11275
imp 2954 11276
imp 6866 89
* 5018 1782
= 59 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 1342
all 11284
imp 11285 1362
imp 11285 89
imp 11287 1376
imp 11288 89
imp 11286 11289
imp 11290 89
imp 1337 11291
imp 8215 11292
all 11293
all 11294
imp 11295 8236
imp 11296 89
imp 11297 89
imp 1318 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 8215 1978
all 11307
all 11308
imp 11309 8263
imp 11310 89
imp 11311 89
imp 1318 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 2008 11320
imp 11306 11321
all 11322
all 11323
s 8211
= 184 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 11292
all 11330
all 11331
s 8220
* 11333 5
s 11334
= 435 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 142
= 17 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 89
imp 11332 11349
imp 11350 89
imp 11351 89
imp 1318 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11329 1978
all 11361
all 11362
= 2415 11335
imp 11364 89
all 11365
imp 11366 89
+ 11340 2413
= 17 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11367 11373
imp 11374 89
imp 11375 89
imp 11363 11376
imp 11377 89
imp 11378 89
imp 1318 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 2093 11387
imp 11360 11388
all 11389
all 11390
imp 11324 11391
imp 11278 11392
imp 3673 11393
all 11394
spec 2515 17 3177
spec 11395 5 11396
spec 11277 1 11397
mp 2356 11398 3177
mp 2357 11399 3177
mp 2443 11400 3177
subst 11090 1504 11091 11138 11401
intro 11402
mp 11060 11061 11403
s 10366
s 208
+ 163 11406
+ 161 6
s 11408
= 11409 1
+ 51 8611
+ 51 11411
+ 161 1345
= 1 11413
= 11413 1
+ 8598 4096
+ 51 4098
+ 2265 11417
= 11418 1
+ 8598 298
+ 51 11420
+ 2265 4098
+ 51 11422
= 11423 298
= 11422 1
+ 51 11099
+ 2265 5
+ 51 11427
= 11428 298
+ 2265 1
+ 1 2265
= 11430 11431
spec 15 8598 3177
spec 11432 1 11433
refl 11426
law 11435
subst 11429 11099 8611 11434 11436
+ 2265 298
+ 51 11430
= 11438 11439
+ 2911 8
+ 2911 1
+ 5 11442
= 11441 11443
all 11444
spec 34 8598 3177
spec 11445 51 11446
spec 11440 1 11447
subst 11425 11426 11411 11437 11448
refl 11421
law 11450
subst 11424 11420 11411 11449 11451
spec 11440 298 11447
subst 11419 11421 11412 11452 11453
+ 8598 11406
+ 2265 1345
= 11456 11430
= 1345 1
+ 298 51
+ 4098 51
= 11460 1
+ 51 3864
+ 51 3867
= 11463 298
refl 11462
law 11465
subst 11464 3864 298 3866 11466
spec 4102 1 4103
spec 4101 51 11468
subst 11461 11462 4096 11467 11469
s 298
= 1 11460
+ 298 0
s 11473
+ 4098 0
s 11475
= 11476 208
add0 298
law 11478
refl 11474
law 11480
subst 11477 11473 298 11479 11481
addS 298 0
law 11483
subst 11461 11474 11471 11482 11484
refl 11459
law 11486
subst 11472 11459 11471 11485 11487
= 1345 208
refl 11406
law 11490
subst 11489 208 298 3886 11491
subst 11458 11471 11459 11488 11492
subst 11458 11459 4096 11470 11493
refl 11455
law 11495
subst 11457 11406 4096 11494 11496
+ 1 1345
= 11413 11498
= 742 5144
spec 66 127 3177
spec 11500 5 11501
refl 11407
law 11503
subst 11499 163 8598 11502 11504
subst 11415 11455 11416 11497 11505
subst 11415 11416 11412 11454 11506
subst 11414 11407 11412 11507 11504
+ 11411 51
+ 5 2265
+ 51 11510
+ 11511 51
= 11512 1
+ 8611 51
+ 51 11514
+ 11510 51
+ 51 11516
= 11517 298
= 11516 1
+ 51 8598
+ 1 11520
spec 9754 8598 9756
+ 1 11113
+ 2265 51
+ 5 11524
= 11525 8
spec 11432 51 11433
refl 11523
law 11528
subst 11526 11113 11520 11527 11529
+ 11510 1
+ 5 11430
= 11531 11532
spec 22 8598 9767
spec 11533 51 11534
subst 11519 11523 11521 11530 11535
subst 11519 11521 11411 11522 11536
refl 11515
law 11538
subst 11518 11514 11411 11537 11539
+ 11511 1
+ 51 11531
= 11541 11542
spec 4102 8611 4103
spec 11543 51 11544
subst 11513 11515 11412 11540 11545
s 11411
= 1 11512
+ 11411 0
s 11549
+ 11511 0
s 11551
= 11552 208
add0 11411
law 11554
refl 11550
law 11556
subst 11553 11549 11411 11555 11557
addS 11411 0
law 11559
subst 11513 11550 11547 11558 11560
refl 11509
law 11562
subst 11548 11509 11547 11561 11563
= 11409 208
= 11408 1
+ 8598 208
+ 2265 6
= 11568 11430
refl 11567
law 11570
subst 11569 208 298 3886 11571
= 11408 10556
refl 10366
law 11574
subst 11573 163 8598 11502 11575
subst 11566 11567 11420 11572 11576
subst 11566 11420 11411 11449 11577
refl 11405
law 11579
subst 11565 10366 11411 11578 11580
subst 11410 11547 11509 11564 11581
subst 11410 11509 11412 11546 11582
subst 11410 11412 11407 11508 11583
+ 6789 183
= 59 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 259
imp 1478 11590
all 11591
+ 6095 394
= 59 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 259
imp 1341 11598
all 11599
+ 10566 2626
= 184 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 5794
all 11606
all 11607
+ 2358 1844
s 11609
* 11610 5
s 11611
= 435 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 142
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 89
imp 11608 11626
imp 11627 89
imp 11628 89
imp 1318 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11605 3339
all 11638
all 11639
= 2415 11612
imp 11641 89
all 11642
imp 11643 89
+ 11617 2413
= 17 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
imp 11652 89
imp 11640 11653
imp 11654 89
imp 11655 89
imp 1318 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 7074 11664
imp 11637 11665
all 11666
all 11667
s 11601
= 184 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 5794
all 11674
all 11675
s 11610
* 11677 5
s 11678
= 435 11679
imp 11680 89
all 11681
imp 11682 89
* 1 11679
+ 11684 142
= 17 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11683 11690
imp 11691 89
imp 11692 89
imp 11676 11693
imp 11694 89
imp 11695 89
imp 1318 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11673 3339
all 11705
all 11706
= 2415 11679
imp 11708 89
all 11709
imp 11710 89
+ 11684 2413
= 17 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 89
imp 11707 11720
imp 11721 89
imp 11722 89
imp 1318 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 7074 11731
imp 11704 11732
all 11733
all 11734
imp 11668 11735
imp 11600 11736
imp 2522 5889
all 11738
all 11739
imp 11740 2556
imp 11741 89
imp 11742 89
imp 1318 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 7550 1997
imp 11752 89
imp 11753 89
imp 1318 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 2522 5031
all 11763
all 11764
imp 11765 2610
imp 11766 89
imp 11767 89
imp 1318 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11762 11776
imp 11751 11777
all 11778
all 11779
imp 2630 5889
all 11781
all 11782
imp 11783 2650
imp 11784 89
imp 11785 89
imp 1318 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 10747 2677
imp 11795 89
imp 11796 89
imp 1318 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11762 11805
imp 11794 11806
all 11807
all 11808
imp 11780 11809
imp 1924 11810
all 11811
imp 2522 10818
all 11813
all 11814
imp 11815 2556
imp 11816 89
imp 11817 89
imp 1318 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 2622
all 11827
all 11828
imp 2630 10818
all 11830
all 11831
imp 11832 2650
imp 11833 89
imp 11834 89
imp 1318 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 2689
all 11844
all 11845
imp 11829 11846
imp 1818 11847
all 11848
all 11849
spec 2697 127 3177
spec 11850 17 11851
spec 11812 10366 11852
spec 11737 6 11853
= 846 11585
imp 11855 89
all 11856
imp 11857 89
+ 1347 1
= 11859 183
imp 11860 89
all 11861
imp 11862 89
spec 196 6 3177
= 9411 183
imp 11865 89
all 11866
imp 11867 89
= 11859 764
imp 11869 89
all 11870
imp 11871 89
= 400 1009
imp 11873 89
all 11874
imp 11875 89
= 9423 5
imp 11877 89
all 11878
imp 11879 89
= 400 5
imp 11881 89
all 11882
imp 11883 89
imp 11880 11884
imp 11876 11885
+ 1852 1
= 11887 17
imp 11888 89
all 11889
imp 11890 89
= 11887 5
imp 11892 89
all 11893
imp 11894 89
imp 123 11895
imp 11891 11896
all 11897
spec 140 1345 3177
spec 11898 142 11899
spec 11886 6 11900
mp 11872 11901 3177
= 6 0
imp 11903 89
= 846 183
imp 11905 89
all 11906
imp 11907 89
= 1012 5
imp 11909 89
all 11910
imp 11911 89
imp 207 11880
imp 11912 11913
spec 312 142 3177
spec 11914 6 11915
= 846 6789
imp 11917 89
all 11918
imp 11919 89
= 1012 6095
imp 11921 89
all 11922
imp 11923 89
+ 6095 5
= 1012 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 11912
imp 11924 11930
= 5744 18
imp 11932 89
all 11933
imp 11934 89
imp 11935 6636
imp 7794 11936
all 11937
spec 721 142 3177
spec 11938 161 11939
spec 11931 6 11940
= 161 161
spec 11918 17 3177
refl 161
law 11944
mp 11942 11943 11945
intro 11946
mp 11920 11941 11947
mp 11858 11948 3177
mp 11908 11916 11949
nz 5
law 11951
mp 11904 11950 11952
mp 11868 11902 11953
mp 11863 11864 11954
intro 11955
mp 3670 3177 3177
intro 11957
intro 11958
mp 3672 3177 11959
intro 11960
dne 11961
spec 3669 1 11962
mp 1478 11963 3177
mp 260 11964 3177
subst 11597 1 142 11965 3177
mp 11858 11956 11966
intro 11967
dne 11968
intro 11969
intro 11970
gen 11971
mp 11592 11854 11972
= 7 1345
imp 11974 89
all 11975
imp 11976 89
= 184 1347
imp 11978 89
all 11979
imp 11980 89
= 11859 5
imp 11982 89
all 11983
imp 11984 89
imp 11985 201
imp 11981 11986
spec 5213 11406 5214
spec 11987 127 11988
spec 190 1 3177
spec 189 208 11990
spec 117 1 3177
mp 117 11991 11992
mp 11977 11989 11993
mp 10920 11994 3177
mp 601 3177 11995
mp 2792 11973 11996
subst 10365 11405 11407 11584 11997
intro 11998
intro 11999
gen 12000
mp 10991 11404 12001
intro 12002
intro 12003
intro 12004
gen 12005
gen 12006
gen 12007
mp 2800 10916 12008
intro 12009
imp 3290 5794
all 12011
all 12012
imp 12013 3309
imp 12014 89
imp 12015 89
imp 1318 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 1742 5889
all 12027
all 12028
imp 12029 1829
imp 12030 89
imp 12031 89
imp 1318 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
spec 1917 5370 3177
spec 12043 127 12044
+ 764 142
s 12046
+ 12047 1
= 12048 7510
imp 12049 89
all 12050
imp 12051 89
+ 7515 12046
= 17 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12052 12058
imp 12059 89
imp 12060 89
imp 7507 12061
imp 12062 89
imp 12063 89
imp 1318 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
= 8033 3295
imp 12073 89
all 12074
imp 12075 89
+ 3300 8031
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
imp 12084 89
imp 7489 12085
imp 12086 89
imp 12087 89
imp 1318 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
s 2363
= 184 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 5031
all 12102
all 12103
s 2626
* 12105 5
s 12106
= 480 12107
imp 12108 89
all 12109
imp 12110 89
* 1 12107
+ 12112 127
= 17 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12111 12118
imp 12119 89
imp 12120 89
imp 12104 12121
imp 12122 89
imp 12123 89
imp 1318 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
= 8099 42
imp 7247 7536
all 12134
imp 12135 89
= 17 208
imp 12135 12137
imp 12136 805
imp 12139 89
imp 12138 12140
imp 7504 5794
all 12142
all 12143
= 3262 7510
imp 12145 89
all 12146
imp 12147 89
+ 7515 764
= 17 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 12156 89
imp 12144 12157
imp 12158 89
imp 12159 89
imp 1318 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 3326 5889
all 12169
all 12170
imp 12171 6890
imp 12172 89
imp 12173 89
imp 1318 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12101 5889
all 12183
all 12184
imp 12185 12121
imp 12186 89
imp 12187 89
imp 1318 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 1922 259
imp 2979 12197
all 12198
imp 12199 2094
imp 12199 89
imp 12201 261
imp 12202 89
imp 12200 12203
imp 12204 89
imp 12196 12205
imp 12182 12206
= 59 5659
imp 12208 89
all 12209
imp 12210 89
imp 12211 1342
all 12212
imp 12213 1362
imp 12213 89
imp 12215 1376
imp 12216 89
imp 12214 12217
imp 12218 89
imp 1337 12219
imp 5017 12220
all 12221
all 12222
imp 12223 5051
imp 12224 89
imp 12225 89
imp 1318 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
s 2523
= 184 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 12220
all 12240
all 12241
s 5035
* 12243 5
s 12244
= 480 12245
imp 12246 89
all 12247
imp 12248 89
* 1 12245
+ 12250 127
= 17 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12249 12256
imp 12257 89
imp 12258 89
imp 12242 12259
imp 12260 89
imp 12261 89
imp 1318 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 1816 259
imp 2368 12271
all 12272
imp 12273 2094
imp 12273 89
imp 12275 261
imp 12276 89
imp 12274 12277
imp 12278 89
imp 12270 12279
imp 12234 12280
all 12281
* 5658 5584
= 59 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 1342
all 12288
imp 12289 1362
imp 12289 89
imp 12291 1376
imp 12292 89
imp 12290 12293
imp 12294 89
imp 1337 12295
imp 1965 12296
all 12297
all 12298
imp 12299 2040
imp 12300 89
imp 12301 89
imp 1318 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 2062 12296
all 12311
all 12312
imp 12313 2082
imp 12314 89
imp 12315 89
imp 1318 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 2528 2009
all 12325
imp 12326 2094
imp 12326 89
imp 12328 261
imp 12329 89
imp 12327 12330
imp 12331 89
imp 12324 12332
imp 12310 12333
all 12334
all 12335
spec 2104 2992 3177
spec 12336 142 12337
spec 12282 1 12338
spec 12207 17 12339
mp 12024 12340 3177
mp 12168 12341 3177
mp 12139 3177 3177
intro 12343
intro 12344
mp 12141 12342 12345
intro 12346
dne 12347
= 1012 5320
imp 12349 89
all 12350
imp 12351 89
= 5744 2970
imp 12353 89
all 12354
imp 12355 89
imp 2979 2106
all 12357
imp 12358 7763
imp 12356 12359
= 5772 17
imp 12361 89
all 12362
imp 12363 89
imp 1969 2106
all 12365
imp 2108 12366
imp 12364 12367
all 12368
spec 2114 764 3177
spec 12369 2992 12370
spec 12360 142 12371
= 6065 2992
spec 12350 1009 3177
= 1 5320
refl 2992
law 12376
subst 12375 2992 6065 6079 12377
mp 12373 12374 12378
intro 12379
mp 12352 12372 12380
mp 12135 12381 3177
mp 7538 3177 12382
intro 12383
mp 12136 12348 12384
subst 630 17 1 12385 10264
refl 13
law 12387
subst 12133 1 17 12386 12388
imp 3326 5031
all 12390
all 12391
imp 12392 3358
imp 12393 89
imp 12394 89
imp 1318 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 1816 12197
all 12404
imp 12405 89
imp 12406 12132
imp 12403 12407
imp 1742 9314
all 12409
all 12410
imp 12411 1829
imp 12412 89
imp 12413 89
imp 1318 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 1848 9314
all 12423
all 12424
imp 12425 1868
imp 12426 89
imp 12427 89
imp 1318 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 1973 12436
imp 12422 12437
all 12438
spec 1883 764 3177
spec 12439 142 12440
spec 12408 13 12441
mp 12096 12442 3177
mp 7540 12443 3177
subst 12132 13 18 12389 12444
mp 12072 3177 12445
intro 12446
s 13
s 8099
= 12449 42
mp 12138 3177 3177
intro 12451
intro 12452
mp 12141 12342 12453
intro 12454
dne 12455
imp 9292 7540
imp 12457 89
imp 12135 12458
imp 12458 12135
imp 12460 89
imp 12459 12461
imp 7763 89
imp 12366 12463
imp 12464 89
imp 12358 12465
imp 12465 12358
imp 12467 89
imp 12466 12468
imp 12469 89
* 2363 127
= 59 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 2106
all 12476
imp 2571 2106
all 12478
imp 12479 2336
imp 12480 89
imp 12477 12481
imp 12481 12477
imp 12483 89
imp 12482 12484
imp 12485 89
all 12486
spec 2345 1009 3177
spec 12487 764 12488
spec 12470 142 12489
mp 12460 3177 3177
intro 12491
intro 12492
mp 12462 12490 12493
intro 12494
dne 12495
mp 9292 3177 3177
mp 7538 12497 3177
intro 12498
mp 12458 12496 12499
mp 12135 12456 12500
subst 630 17 208 12501 10264
= 12449 1
+ 208 5
+ 6 17
= 1 12505
= 12505 1
+ 298 5
spec 4101 5 11468
= 12505 42
refl 12504
law 12511
subst 12510 208 298 3886 12512
subst 12507 12508 10489 12509 12513
subst 12506 12504 10489 12514 12512
+ 13 51
+ 8099 51
= 12517 1
+ 1 4098
spec 9754 5 9756
+ 1 3867
+ 5 7920
= 12522 8
refl 12521
law 12524
subst 12523 3867 4098 7919 12525
+ 8099 1
= 12527 31
spec 22 5 9767
spec 12528 51 12529
subst 12518 12521 12519 12526 12530
subst 12518 12519 10489 12520 12531
= 1 12517
+ 13 0
s 12534
+ 8099 0
s 12536
= 12537 208
add0 13
law 12539
refl 12535
law 12541
subst 12538 12534 13 12540 12542
addS 13 0
law 12544
subst 12518 12535 12448 12543 12545
refl 12516
law 12547
subst 12533 12516 12448 12546 12548
subst 12503 12516 10489 12532 12549
subst 12503 10489 12504 12515 12550
subst 12450 208 17 12502 12551
= 400 12107
imp 12553 89
all 12554
imp 12555 89
+ 12112 394
= 17 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 12564 89
imp 12104 12565
imp 12566 89
imp 12567 89
imp 1318 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12405 12576
imp 12403 12577
imp 12425 1897
imp 12579 89
imp 12580 89
imp 1318 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 1971 12589
imp 12422 12590
all 12591
spec 1912 764 3177
spec 12592 142 12593
spec 12578 13 12594
mp 12096 12595 3177
mp 7538 12596 3177
subst 12132 12448 18 12552 12597
mp 12072 3177 12598
intro 12599
mp 7540 12447 12600
intro 12601
dne 12602
intro 12603
imp 9265 3309
imp 12605 89
imp 12606 89
imp 1318 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
= 2415 3344
imp 12616 89
all 12617
imp 12618 89
+ 3349 2413
= 17 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 12627 89
imp 12392 12628
imp 12629 89
imp 12630 89
imp 1318 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12615 12639
imp 12182 12640
imp 3326 9314
all 12642
all 12643
imp 12644 3358
imp 12645 89
imp 12646 89
imp 1318 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 5017 9314
all 12656
all 12657
= 2415 5037
imp 12659 89
all 12660
imp 12661 89
+ 5042 2413
= 17 12663
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 12662 12668
imp 12669 89
imp 12670 89
imp 12658 12671
imp 12672 89
imp 12673 89
imp 1318 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12655 12682
imp 12234 12683
all 12684
spec 12685 1 3177
spec 12641 5 12686
mp 12024 12687 3177
mp 9238 12688 3177
mp 12096 12604 12689
mp 12072 3177 12690
intro 12691
gen 12692
mp 12026 12045 12693
intro 12694
dne 12695
intro 12696
intro 12697
gen 12698
gen 12699
intro 12700
intro 12701
gen 12702
gen 12703
gen 12704
gen 12705
mp 2698 12010 12706
intro 12707
= 480 10645
imp 12709 89
all 12710
imp 12711 89
+ 10650 127
= 17 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12712 12718
imp 12719 89
imp 12720 89
imp 10642 12721
imp 12722 89
imp 12723 89
imp 1318 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 6616 89
all 12735
imp 12736 89
spec 1917 789 3177
spec 12737 161 12738
s 2699
= 184 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 2580
all 12745
all 12746
s 10643
* 12748 5
s 12749
= 12048 12750
imp 12751 89
all 12752
imp 12753 89
* 1 12750
+ 12755 12046
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12754 12761
imp 12762 89
imp 12763 89
imp 12747 12764
imp 12765 89
imp 12766 89
imp 1318 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 7489 3309
imp 12776 89
imp 12777 89
imp 1318 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 9621 89
all 12789
imp 12790 89
spec 1917 142 3177
spec 12791 127 12792
s 10566
= 184 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 3339
all 12799
all 12800
+ 1009 764
s 12802
+ 12803 1
s 2444
* 12805 5
s 12806
= 12804 12807
imp 12808 89
all 12809
imp 12810 89
* 1 12807
+ 12812 12802
= 17 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12811 12818
imp 12819 89
imp 12820 89
imp 12801 12821
imp 12822 89
imp 12823 89
imp 1318 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
= 184 10566
imp 12833 89
all 12834
imp 12835 89
imp 12836 3339
all 12837
all 12838
* 2444 5
s 12840
= 2415 12841
imp 12842 89
all 12843
imp 12844 89
* 1 12841
+ 12846 2413
= 17 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12845 12852
imp 12853 89
imp 12854 89
imp 12839 12855
imp 12856 89
imp 12857 89
imp 1318 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
* 5018 2363
s 12867
= 184 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 5031
all 12873
all 12874
s 12740
* 12876 5
s 12877
= 480 12878
imp 12879 89
all 12880
imp 12881 89
* 1 12878
+ 12883 127
= 17 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 12882 12889
imp 12890 89
imp 12891 89
imp 12875 12892
imp 12893 89
imp 12894 89
imp 1318 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
= 18 7896
= 59 2708
imp 12905 89
all 12906
imp 12907 89
imp 12908 259
imp 7247 12909
all 12910
imp 12911 89
= 127 6
imp 12911 12913
imp 12912 804
imp 12915 89
imp 12914 12916
imp 12798 5794
all 12918
all 12919
= 4937 12807
imp 12921 89
all 12922
imp 12923 89
+ 12812 1009
= 17 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12924 12930
imp 12931 89
imp 12932 89
imp 12920 12933
imp 12934 89
imp 12935 89
imp 1318 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12836 5794
all 12945
all 12946
= 435 12841
imp 12948 89
all 12949
imp 12950 89
+ 12846 142
= 17 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
imp 12959 89
imp 12947 12960
imp 12961 89
imp 12962 89
imp 1318 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
= 184 12867
imp 12972 89
all 12973
imp 12974 89
imp 12975 5889
all 12976
all 12977
* 12740 5
s 12979
= 3262 12980
imp 12981 89
all 12982
imp 12983 89
* 1 12980
+ 12985 764
= 17 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12984 12991
imp 12992 89
imp 12993 89
imp 12978 12994
imp 12995 89
imp 12996 89
imp 1318 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12872 5889
all 13006
all 13007
imp 13008 12892
imp 13009 89
imp 13010 89
imp 1318 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
= 59 2358
imp 13020 89
all 13021
imp 13022 89
imp 13023 259
imp 2979 13024
all 13025
imp 13026 7883
imp 13026 89
imp 13028 515
imp 13029 89
imp 13027 13030
imp 13031 89
imp 13019 13032
imp 13005 13033
* 5501 2523
= 184 13035
imp 13036 89
all 13037
imp 13038 89
imp 13039 12220
all 13040
all 13041
* 12794 5
s 13043
= 435 13044
imp 13045 89
all 13046
imp 13047 89
* 1 13044
+ 13049 142
= 17 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13048 13055
imp 13056 89
imp 13057 89
imp 13042 13058
imp 13059 89
imp 13060 89
imp 1318 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
s 13035
= 184 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 12220
all 13075
all 13076
s 12794
* 13078 5
s 13079
= 480 13080
imp 13081 89
all 13082
imp 13083 89
* 1 13080
+ 13085 127
= 17 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13084 13091
imp 13092 89
imp 13093 89
imp 13077 13094
imp 13095 89
imp 13096 89
imp 1318 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 3683 259
imp 2368 13106
all 13107
imp 13108 2094
imp 13108 89
imp 13110 261
imp 13111 89
imp 13109 13112
imp 13113 89
imp 13105 13114
imp 13069 13115
all 13116
spec 12336 6095 12337
spec 13117 5 13118
spec 13034 127 13119
mp 12971 13120 3177
mp 12944 13121 3177
mp 12915 3177 3177
intro 13123
intro 13124
mp 12917 13122 13125
intro 13126
dne 13127
= 5744 2381
imp 13129 89
all 13130
imp 13131 89
= 1009 51
= 51 1009
spec 4707 1009 4708
mp 5753 3177 3177
intro 13136
intro 13137
mp 5759 3177 13138
intro 13139
dne 13140
mp 5753 13135 13141
subst 5754 1009 51 3177 6034
mp 13134 13142 13143
intro 13144
= 5744 1604
imp 13146 89
all 13147
imp 13148 89
imp 1816 12909
= 5744 5320
imp 13151 89
all 13152
imp 13153 89
= 5772 2970
imp 13155 89
all 13156
imp 13157 89
imp 12358 12366
imp 13158 13159
= 5867 17
imp 13161 89
all 13162
imp 13163 89
imp 2108 12479
imp 13164 13165
all 13166
spec 2114 1009 3177
spec 13167 2992 13168
spec 13160 6095 13169
= 2992 2992
spec 13152 764 3177
mp 13171 13172 12377
intro 13173
mp 13154 13170 13174
mp 12911 13175 3177
spec 13150 1009 13176
spec 92 1009 3177
mp 13149 13177 13178
mp 13132 13179 3177
mp 13133 13145 13180
intro 13181
= 6095 6095
spec 13130 142 3177
refl 6095
law 13185
mp 13183 13184 13186
intro 13187
mp 13132 13182 13188
intro 13189
mp 12912 13128 13190
subst 2948 127 5 13191 10372
= 18 25
imp 7538 12137
imp 7540 805
imp 13195 89
imp 13194 13196
imp 7507 12157
imp 13198 89
imp 13199 89
imp 1318 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 12392 6890
imp 13209 89
imp 13210 89
imp 1318 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 12405 2094
imp 12406 261
imp 13221 89
imp 13220 13222
imp 13223 89
imp 12132 13224
imp 13219 13225
imp 12658 5051
imp 13227 89
imp 13228 89
imp 1318 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 12239 9314
all 13238
all 13239
imp 13240 12259
imp 13241 89
imp 13242 89
imp 1318 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 1969 12271
all 13252
imp 13253 2094
imp 13253 89
imp 13255 261
imp 13256 89
imp 13254 13257
imp 13258 89
imp 13251 13259
imp 13237 13260
all 13261
= 59 5584
imp 13263 89
all 13264
imp 13265 89
imp 13266 1342
all 13267
imp 13268 1362
imp 13268 89
imp 13270 1376
imp 13271 89
imp 13269 13272
imp 13273 89
imp 1337 13274
imp 1965 13275
all 13276
all 13277
imp 13278 2040
imp 13279 89
imp 13280 89
imp 1318 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 2062 13275
all 13290
all 13291
imp 13292 2082
imp 13293 89
imp 13294 89
imp 1318 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 2571 2009
all 13304
imp 13305 2094
imp 13305 89
imp 13307 261
imp 13308 89
imp 13306 13309
imp 13310 89
imp 13303 13311
imp 13289 13312
all 13313
all 13314
spec 2104 764 3177
spec 13315 142 13316
spec 13262 1 13317
spec 13226 17 13318
mp 12786 13319 3177
mp 13208 13320 3177
mp 13195 3177 3177
intro 13322
intro 13323
mp 13197 13321 13324
intro 13325
dne 13326
mp 7540 13327 3177
subst 630 17 1 13328 10264
subst 13193 1 17 13329 10238
subst 12904 5 127 13192 13330
imp 1922 12909
all 13332
imp 13333 89
imp 12975 5031
all 13335
all 13336
= 480 12980
imp 13338 89
all 13339
imp 13340 89
+ 12985 127
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 13349 89
imp 13337 13350
imp 13351 89
imp 13352 89
imp 1318 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 1816 13024
all 13362
imp 13363 89
imp 13364 12903
imp 13361 13365
spec 12439 6095 12440
spec 13366 8 13367
mp 12866 13368 3177
imp 1341 12197
all 13370
imp 258 12197
all 13372
imp 7665 13373
spec 2119 142 3177
spec 13374 764 13375
imp 12908 12197
all 13377
= 846 2381
imp 13379 89
all 13380
imp 13381 89
= 1012 2708
imp 13383 89
all 13384
imp 13385 89
imp 13023 2106
all 13387
imp 13388 7665
imp 13386 13389
spec 7797 6095 7798
spec 13390 764 13391
= 6083 6095
spec 13380 1009 3177
= 1 2381
subst 13395 6095 6083 6100 13186
mp 13393 13394 13396
intro 13397
mp 13382 13392 13398
imp 258 12271
all 13400
imp 7763 13401
spec 2119 764 3177
spec 13402 6095 13403
mp 13333 13404 3177
mp 13378 13399 13405
mp 13371 13376 13406
mp 7538 3177 13407
intro 13408
mp 13334 13369 13409
subst 12903 8 877 13331 13410
mp 12832 3177 13411
intro 13412
s 18
= 13414 7896
= 13414 25
mp 13194 3177 3177
intro 13417
intro 13418
mp 13197 13321 13419
intro 13420
dne 13421
mp 7538 13422 3177
subst 630 17 208 13423 10264
= 13414 1
+ 5 208
+ 17 6
= 1 13427
= 13427 1
= 13427 25
refl 13426
law 13431
subst 13430 208 298 3886 13432
subst 13429 9753 10489 10534 13433
subst 13428 13426 10489 13434 13432
= 13414 208
refl 9
law 13437
subst 13436 8 13 10526 13438
subst 13425 12448 12516 12549 13439
subst 13425 12516 10489 12532 13440
subst 13425 10489 13426 13435 13441
subst 13416 208 17 13424 13442
subst 13415 5 127 13192 13443
= 400 12878
imp 13445 89
all 13446
imp 13447 89
+ 12883 394
= 17 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13448 13454
imp 13455 89
imp 13456 89
imp 12875 13457
imp 13458 89
imp 13459 89
imp 1318 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13363 13468
imp 13361 13469
spec 12592 6095 12593
spec 13470 8 13471
mp 12866 13472 3177
imp 258 13024
all 13474
imp 13388 13475
spec 2119 6095 3177
spec 13476 764 13477
imp 13371 89
imp 12405 13479
imp 13480 89
imp 13378 13481
imp 13481 13378
imp 13483 89
imp 13482 13484
imp 7665 89
imp 12366 13486
imp 13487 89
imp 13388 13488
imp 13488 13388
imp 13490 89
imp 13489 13491
imp 13492 89
spec 12487 142 12488
spec 13493 764 13494
mp 13483 3177 3177
intro 13496
intro 13497
mp 13485 13495 13498
intro 13499
dne 13500
= 5772 1604
imp 13502 89
all 13503
imp 13504 89
mp 5768 3177 3177
intro 13506
intro 13507
mp 5770 3177 13508
intro 13509
dne 13510
spec 5767 1 13511
mp 1816 13512 3177
mp 260 13513 3177
subst 1816 1 1604 13514 3177
mp 13505 3177 13515
intro 13516
dne 13517
intro 13518
intro 13519
gen 13520
mp 12405 3177 13521
spec 13402 142 13403
mp 7538 13523 3177
mp 13371 13522 13524
intro 13525
mp 13481 13501 13526
mp 13378 13478 13527
mp 13333 13473 13528
subst 12903 9 877 13444 13529
mp 12832 3177 13530
intro 13531
mp 7540 13413 13532
intro 13533
dne 13534
intro 13535
= 2864 12980
imp 13537 89
all 13538
imp 13539 89
+ 12985 2862
= 17 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13540 13546
imp 13547 89
imp 13548 89
imp 13337 13549
imp 13550 89
imp 13551 89
imp 1318 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 12403 13560
imp 13005 13561
= 480 5037
imp 13563 89
all 13564
imp 13565 89
+ 5042 127
= 17 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 13566 13572
imp 13573 89
imp 13574 89
imp 12658 13575
imp 13576 89
imp 13577 89
imp 1318 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13039 9314
all 13587
all 13588
= 2415 13044
imp 13590 89
all 13591
imp 13592 89
+ 13049 2413
= 17 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13593 13599
imp 13600 89
imp 13601 89
imp 13589 13602
imp 13603 89
imp 13604 89
imp 1318 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13586 13613
imp 13069 13614
all 13615
spec 13616 5 3177
spec 13562 1 13617
mp 12971 13618 3177
mp 12786 13619 3177
mp 12866 13536 13620
mp 12832 3177 13621
intro 13622
gen 13623
mp 12788 12793 13624
intro 13625
dne 13626
mp 12775 3177 13627
intro 13628
gen 13629
mp 12734 12739 13630
intro 13631
dne 13632
intro 13633
intro 13634
gen 13635
gen 13636
intro 13637
intro 13638
intro 13639
gen 13640
gen 13641
gen 13642
mp 2516 12708 13643
intro 13644
= 330 602
imp 13646 89
all 13647
imp 13648 89
= 742 789
imp 13650 89
all 13651
imp 13652 89
= 59 5370
imp 13654 89
all 13655
imp 13656 89
imp 13657 2106
all 13658
imp 1478 2106
all 13660
imp 13659 13661
imp 13653 13662
imp 2108 7661
imp 6866 13664
all 13665
spec 2114 17 3177
spec 13666 69 13667
spec 13663 1 13668
= 69 69
spec 13647 5 3177
refl 69
law 13672
mp 13670 13671 13673
intro 13674
mp 13649 13669 13675
mp 2335 13676 3177
mp 2110 3177 13677
= 70 602
imp 13679 89
all 13680
imp 13681 89
= 330 789
imp 13683 89
all 13684
imp 13685 89
imp 13659 2110
imp 13686 13687
imp 2108 13661
imp 6191 13689
all 13690
spec 2114 5 3177
spec 13691 69 13692
spec 13688 1 13693
= 5576 69
spec 13680 17 3177
= 1 602
spec 11104 5 11105
subst 13697 69 5576 13698 13673
mp 13695 13696 13699
intro 13700
mp 13682 13694 13701
mp 2335 13702 3177
mp 2108 13678 13703
intro 13704
intro 13705
mp 2339 3177 13706
imp 2333 510
imp 510 2333
imp 13709 89
imp 13708 13710
imp 258 7476
all 13712
imp 258 7536
all 13714
imp 13657 1587
imp 1587 13657
imp 13717 89
imp 13716 13718
imp 13719 89
imp 13715 13720
* 1009 17
= 59 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 258
imp 258 13726
imp 13728 89
imp 13727 13729
imp 13730 89
imp 13373 13731
all 13732
spec 2328 127 3177
spec 13733 17 13734
spec 13721 1 13735
imp 510 7476
all 13737
imp 2110 2108
imp 1069 13739
spec 2114 1 3177
spec 2113 5 13741
spec 13740 127 13742
mp 258 13743 3177
imp 7661 13715
spec 2119 127 3177
spec 13745 5 13746
mp 2518 13747 3177
mp 13738 13744 13748
mp 13713 13736 13749
mp 13708 3177 3177
intro 13751
intro 13752
mp 13711 13750 13753
intro 13754
dne 13755
mp 2333 13756 3177
mp 510 9938 13757
mp 258 13758 3177
intro 13759
intro 13760
gen 13761
intro 13762
mp 2108 3177 3177
intro 13764
intro 13765
mp 2337 3177 13766
intro 13767
dne 13768
mp 2108 13763 13769
intro 13770
mp 2110 3177 3177
intro 13772
intro 13773
mp 2337 3177 13774
intro 13775
dne 13776
mp 2110 13771 13777
intro 13778
mp 2338 13779 3177
intro 13780
mp 2340 13707 13781
intro 13782
gen 13783
gen 13784
gen 13785
mp 2346 13645 13786
intro 13787
imp 2274 258
imp 258 2274
imp 13790 89
imp 13789 13791
= 59 2908
imp 13793 89
all 13794
imp 13795 89
imp 13796 510
imp 510 13796
imp 13798 89
imp 13797 13799
imp 13800 89
imp 13713 13801
= 59 161
imp 13803 89
all 13804
imp 13805 89
imp 13806 1587
imp 1587 13806
imp 13808 89
imp 13807 13809
imp 13810 89
imp 2117 13811
all 13812
spec 2317 5 3177
spec 13813 17 13814
spec 13802 1 13815
mp 2320 13816 3177
mp 13789 3177 3177
intro 13818
intro 13819
mp 13792 13817 13820
intro 13821
dne 13822
subst 291 69 5576 13698 3177
mp 2274 13823 13824
intro 13825
mp 2321 3177 13826
= 70 163
imp 13828 89
all 13829
imp 13830 89
imp 1069 13831
spec 1412 1 3177
spec 1411 5 13833
spec 13832 17 13834
mp 258 13835 3177
subst 291 5576 69 13699 13836
intro 13837
mp 2322 13827 13838
intro 13839
intro 13840
gen 13841
gen 13842
gen 13843
mp 2329 13788 13844
intro 13845
* 17 51
spec 53 17 3177
= 59 163
imp 13849 89
all 13850
imp 13851 89
imp 510 2293
imp 258 13853
all 13854
imp 13855 89
imp 2289 13856
imp 13857 89
imp 13858 89
imp 97 13859
imp 13860 89
= 55 127
imp 13862 89
all 13863
imp 13864 89
imp 1587 2293
imp 510 13866
all 13867
imp 13868 89
imp 13865 13869
imp 13870 89
imp 13871 89
imp 2289 13872
imp 13873 89
* 142 51
= 59 13875
imp 13876 89
all 13877
imp 13878 89
imp 2333 13879
imp 13806 13880
imp 13874 13881
= 55 142
imp 13883 89
all 13884
imp 13885 89
imp 1478 2293
imp 1587 13887
all 13888
imp 13889 89
imp 13886 13890
imp 13891 89
imp 13892 89
imp 13865 13893
imp 13894 89
= 59 13847
imp 13896 89
all 13897
imp 13898 89
imp 2269 13899
imp 2274 13900
imp 13895 13901
all 13902
imp 1341 1587
imp 1478 13904
all 13905
imp 13906 89
imp 2246 13907
imp 13908 89
imp 13909 89
imp 2250 13910
imp 13911 89
imp 2264 2274
imp 2269 13913
imp 13912 13914
all 13915
all 13916
spec 2281 1 3177
spec 2280 5 13918
spec 13917 51 13919
spec 13903 17 13920
spec 13882 1 13921
spec 2304 1 3177
spec 2303 5 13923
mp 2117 13924 3177
mp 13861 13922 13925
= 6184 70
spec 13850 17 3177
= 1 163
refl 70
law 13930
subst 13929 70 6184 11106 13931
mp 13927 13928 13932
intro 13933
mp 13852 13926 13934
mp 2309 13935 3177
subst 291 13847 17 13848 13936
intro 13937
mp 2310 3177 13938
= 70 740
imp 13940 89
all 13941
imp 13942 89
imp 3376 13943
spec 1411 17 13833
spec 13944 5 13945
mp 510 13946 3177
intro 13947
mp 2311 13939 13948
intro 13949
intro 13950
gen 13951
gen 13952
gen 13953
mp 2318 13846 13954
intro 13955
spec 97 5 3177
mp 2289 3177 13957
mp 97 3177 4799
spec 2284 1 3177
spec 2283 51 13960
mp 258 9939 3177
mp 259 13961 13962
intro 13963
intro 13964
gen 13965
mp 2296 13959 13966
intro 13967
mp 2299 13958 13968
intro 13969
intro 13970
gen 13971
gen 13972
mp 2305 13956 13973
intro 13974
subst 338 5 1 3177 3255
intro 13976
gen 13977
gen 13978
mp 2285 13975 13979
intro 13980
= 59 8373
imp 13982 89
all 13983
imp 13984 89
= 59 2911
imp 13986 89
all 13987
imp 13988 89
* 142 1604
= 59 13990
imp 13991 89
all 13992
imp 13993 89
= 59 6083
imp 13995 89
all 13996
imp 13997 89
imp 13998 258
imp 13994 13999
all 14000
imp 14001 89
imp 13989 14002
imp 14003 89
imp 14004 89
imp 13985 14005
imp 14006 89
imp 14007 89
all 14008
= 59 8365
imp 14010 89
all 14011
imp 14012 89
imp 14013 2131
all 14014
imp 14015 89
imp 258 14016
imp 14017 89
imp 14018 89
imp 13994 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
* 5 142
spec 2226 14025 3177
spec 14024 8598 14026
= 70 2908
imp 14028 89
all 14029
imp 14030 89
= 330 2911
imp 14032 89
all 14033
imp 14034 89
= 330 8373
imp 14036 89
all 14037
imp 14038 89
mp 14004 3177 3177
intro 14040
intro 14041
mp 14006 3177 14042
intro 14043
dne 14044
mp 14001 3177 3177
intro 14046
intro 14047
mp 14003 14045 14048
intro 14049
dne 14050
spec 14000 17 14051
= 2260 2260
spec 14037 764 3177
refl 2260
law 14055
mp 14053 14054 14056
intro 14057
mp 14039 14052 14058
= 2265 2265
spec 14033 142 3177
refl 2265
law 14062
mp 14060 14061 14063
intro 14064
mp 14035 14059 14065
= 330 5520
imp 14067 89
all 14068
imp 14069 89
= 70 5520
imp 14071 89
all 14072
imp 14073 89
imp 338 1232
imp 2156 14075
imp 291 5421
imp 6866 14077
all 14078
spec 342 17 3177
spec 14079 5 14080
spec 14076 2908 14081
= 330 6083
imp 14083 89
all 14084
imp 14085 89
= 330 13990
imp 14087 89
all 14088
imp 14089 89
= 59 2900
imp 14091 89
all 14092
imp 14093 89
imp 14094 510
imp 14013 14095
= 70 6083
imp 14097 89
all 14098
imp 14099 89
all 14096
imp 14101 89
imp 14100 14102
= 70 13990
imp 14104 89
all 14105
imp 14106 89
imp 14103 89
imp 14108 89
imp 14107 14109
mp 14108 3177 3177
intro 14111
intro 14112
mp 14110 3177 14113
intro 14114
dne 14115
mp 14101 3177 3177
intro 14117
intro 14118
mp 14103 14116 14119
intro 14120
dne 14121
spec 14096 17 14122
mp 14090 14123 3177
mp 14086 14124 3177
mp 334 14082 14125
= 59 6065
imp 14127 89
all 14128
imp 14129 89
* 9972 1
= 14131 843
imp 14132 89
all 14133
imp 14134 89
imp 291 14135
* 13722 1
= 14137 1010
imp 14138 89
all 14139
imp 14140 89
imp 291 14141
all 14142
spec 2235 127 3177
spec 14143 1 14144
spec 14136 142 14145
imp 1922 1341
imp 1816 14147
= 846 1009
imp 14149 89
all 14150
imp 14151 89
all 14148
imp 14153 89
imp 14152 14154
= 846 1604
imp 14156 89
all 14157
imp 14158 89
imp 14155 89
imp 14160 89
imp 14159 14161
mp 14160 3177 3177
intro 14163
intro 14164
mp 14162 3177 14165
intro 14166
dne 14167
mp 14153 3177 3177
intro 14169
intro 14170
mp 14155 14168 14171
intro 14172
dne 14173
spec 14148 1 14174
* 740 1
= 14176 13990
imp 14177 89
all 14178
imp 14179 89
imp 2186 89
imp 973 89
imp 14135 291
imp 14182 14183
imp 14141 291
imp 5380 14185
all 14186
spec 2241 127 3177
spec 14187 1 14188
spec 14184 1009 14189
mp 14181 14190 3177
= 1 740
refl 330
law 14193
subst 14192 330 5 3177 14194
mp 14107 3177 3177
intro 14196
intro 14197
mp 14110 3177 14198
intro 14199
dne 14200
subst 14013 5 330 14195 14201
mp 14180 14191 14202
mp 1922 14175 14203
= 14176 6083
imp 14205 89
all 14206
imp 14207 89
spec 14184 764 14189
mp 14181 14209 3177
mp 14100 3177 3177
intro 14211
intro 14212
mp 14103 14116 14213
intro 14214
dne 14215
subst 14094 5 330 14195 14216
mp 14208 14210 14217
mp 1341 14204 14218
mp 1478 14146 14219
subst 14130 330 5 3177 14220
mp 14074 14126 14221
mp 14070 3177 14222
intro 14223
gen 14224
mp 337 14066 14225
intro 14226
dne 14227
mp 14031 3177 14228
intro 14229
gen 14230
mp 14009 14027 14231
intro 14232
dne 14233
mp 2274 3177 14234
intro 14235
= 1 2270
= 7880 0
subst 14238 0 5 4825 7104
refl 5576
law 14240
subst 14237 5576 0 14239 14241
spec 102 1 3177
subst 291 0 5576 14242 14243
mp 2274 3177 14244
intro 14245
mp 293 14236 14246
intro 14247
dne 14248
intro 14249
intro 14250
intro 14251
gen 14252
gen 14253
gen 14254
gen 14255
gen 14256
mp 2282 13981 14257
intro 14258
spec 332 1 3177
= 142 208
imp 14261 89
all 14262
spec 213 127 3177
mp 14181 14264 3177
= 163 17
* 163 208
= 14267 235
* 161 208
* 127 208
= 14269 14270
= 161 127
imp 14271 14272
* 6789 208
= 14274 236
= 6789 5
imp 14275 14276
all 14277
spec 244 163 3177
spec 14278 17 14279
spec 14273 1 14280
* 161 1
= 14282 330
* 161 764
= 14284 1
* 789 5
* 5370 17
= 14287 1
spec 5147 17 5148
subst 14288 161 2265 14289 3177
* 5 2908
= 1 14287
* 2908 5
* 5520 17
= 14294 1
* 127 14025
* 142 2260
= 14297 1
* 8598 142
* 2265 1
* 17 742
= 14300 14301
* 163 1
* 127 59
= 14303 14304
all 14305
spec 86 5 3177
spec 14306 127 14307
spec 14302 142 14308
* 163 142
= 14284 5146
refl 14310
law 14312
subst 14311 163 8598 11502 14313
= 1 14284
* 142 70
= 14282 14316
spec 6785 5 6786
spec 14317 142 14318
subst 14315 14310 14296 14319 14313
subst 14298 14310 14299 14314 14320
subst 14298 14299 14291 14309 14321
* 127 740
* 142 9972
= 14324 742
spec 5147 5 5148
refl 14323
law 14327
subst 14325 740 14025 14326 14328
spec 6820 5 6821
subst 14295 14323 14296 14329 14330
subst 14295 14296 14291 14322 14331
= 14287 6184
refl 14286
law 14334
subst 14333 789 2908 6807 14335
subst 14288 14293 14291 14332 14336
subst 14292 14286 14291 14337 14335
subst 14285 14299 14291 14309 14314
subst 14285 14291 14286 14338 14339
subst 14285 14286 2265 14290 14340
subst 14283 142 208 3177 14341
mp 14268 14281 14342
mp 14266 3177 14343
intro 14344
gen 14345
mp 14263 14265 14346
intro 14347
dne 14348
mp 288 14260 14349
intro 14350
mp 334 3177 14351
intro 14352
gen 14353
mp 2231 3177 14354
intro 14355
dne 14356
intro 14357
intro 14358
gen 14359
gen 14360
gen 14361
mp 2242 14259 14362
intro 14363
* 789 1
= 14365 161
imp 14366 89
all 14367
imp 14368 89
spec 14367 1 3177
= 14286 1
* 127 70
* 142 163
= 14373 742
refl 14372
law 14375
subst 14374 70 5 3177 14376
* 1 2270
= 1 14373
= 14373 1
* 127 6184
* 142 8598
= 14382 1
* 1 602
* 5 789
= 14385 59
spec 11500 17 11501
refl 14384
law 14388
subst 14386 602 2270 14387 14389
* 7880 17
* 14025 1
* 5 742
= 14392 14393
spec 86 1 3177
spec 85 127 14395
spec 14394 17 14396
* 330 17
* 740 127
= 14399 7880
spec 11500 1 11501
refl 14398
law 14402
subst 14400 330 7880 14401 14403
= 1 14399
* 142 59
= 14176 14406
spec 6785 1 6786
spec 14407 17 14408
subst 14405 14398 14381 14409 14403
subst 14383 14398 14391 14404 14410
subst 14383 14391 14384 14397 14411
subst 14383 14384 14378 14390 14412
subst 14374 70 6184 11106 14376
subst 14380 14381 14378 14413 14414
subst 14379 14372 14378 14415 14376
* 2270 1
= 14293 1
* 17 7880
= 14296 1
* 6184 127
* 8598 1
* 5 330
= 14422 14423
spec 85 17 14395
spec 14424 127 14425
* 70 127
= 14310 5144
refl 14427
law 14429
subst 14428 70 6184 11106 14430
= 1 14310
all 14407
spec 86 17 3177
spec 14433 1 14434
spec 14305 127 14435
subst 14432 14427 14419 14436 14430
subst 14420 14427 14421 14431 14437
subst 14420 14421 14378 14426 14438
* 17 330
= 14323 330
refl 14440
law 14442
subst 14441 330 7880 14401 14443
* 2908 1
* 127 742
= 14445 14446
spec 14433 127 14434
spec 14447 1 14448
subst 14418 14440 14419 14444 14449
subst 14418 14419 14378 14439 14450
= 14286 64
refl 2228
law 14453
subst 14452 602 2270 14387 14454
subst 14371 14417 14378 14451 14455
subst 14371 14378 14372 14416 14456
subst 14371 14372 163 14377 14457
mp 2229 14370 14458
intro 14459
mp 14369 3177 14460
intro 14461
gen 14462
mp 290 3177 14463
intro 14464
dne 14465
intro 14466
gen 14467
gen 14468
gen 14469
mp 2236 14364 14470
intro 14471
= 25 17
imp 14473 89
all 14474
imp 14475 89
= 128 127
imp 14477 89
all 14478
imp 14479 89
imp 1478 2131
all 14481
imp 14482 89
imp 258 14483
imp 14484 89
imp 14485 89
imp 1587 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14480 14491
= 25 142
imp 14493 89
all 14494
imp 14495 89
imp 14496 2221
all 14497
spec 2224 5 3177
spec 14498 5 14499
spec 14492 1 14500
spec 107 5 3177
mp 14476 14501 14502
gen 14503
gen 14504
mp 2227 14472 14505
intro 14506
= 25 394
imp 14508 89
all 14509
imp 14510 89
imp 14511 2221
all 14512
all 14513
imp 2224 14514
all 14515
= 25 0
imp 14517 89
all 14518
imp 14519 89
imp 14520 2221
all 14521
all 14522
ind 2224
imp 510 2121
all 14525
imp 14526 89
imp 92 14527
imp 14528 89
imp 14529 89
imp 258 14530
imp 14531 89
spec 2219 1 3177
imp 510 510
imp 258 14534
all 14535
imp 14536 89
imp 3247 14537
imp 14538 89
imp 14539 89
imp 291 14540
imp 14541 89
spec 712 5 3177
mp 14520 14543 3177
subst 515 5 0 14544 4824
spec 2129 1 3177
subst 14542 0 5 14545 14546
mp 14532 14533 14547
intro 14548
intro 14549
gen 14550
gen 14551
mp 14523 14524 14552
imp 592 261
= 632 17
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 577 14559
imp 14560 89
imp 597 14561
imp 14562 89
imp 14554 14563
imp 14564 89
imp 14565 89
all 14566
spec 665 1 3177
spec 664 5 14568
imp 2212 89
all 14570
imp 14571 89
imp 2179 89
all 14573
= 25 764
imp 14575 89
all 14576
imp 14577 89
imp 14578 2221
= 25 1009
imp 14580 89
all 14581
imp 14582 89
imp 14583 2221
all 14584
spec 14585 1 3177
spec 14579 17 14586
= 7 434
imp 14588 89
all 14589
imp 14590 89
spec 247 1 3177
spec 246 127 14592
= 128 434
imp 14594 89
all 14595
imp 14596 89
imp 1695 201
imp 2192 14598
spec 5213 17 5214
spec 14599 394 14600
mp 14562 3177 3177
intro 14602
intro 14603
mp 14564 3177 14604
intro 14605
dne 14606
imp 10251 89
= 2 127
imp 14609 89
all 14610
imp 14611 89
imp 5388 302
imp 112 14613
spec 225 0 3177
spec 14614 17 14615
spec 112 17 3177
mp 14612 14616 14617
refl 0
law 14619
subst 206 0 17 3177 14620
mp 592 3177 14621
intro 14622
mp 14608 14618 14623
mp 597 14607 14624
mp 577 3177 3177
intro 14626
intro 14627
mp 14560 14625 14628
intro 14629
dne 14630
mp 577 14601 14631
mp 14597 14632 3177
mp 14591 14593 14633
mp 1474 14587 14634
imp 1341 2163
all 14636
imp 14637 89
imp 1587 14638
imp 14639 89
imp 14640 89
imp 1478 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
spec 14644 1 3177
= 17 127
imp 973 14648
+ 846 127
= 14650 142
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 788 14655
imp 14656 89
imp 979 14657
imp 14658 89
imp 14649 14659
imp 14660 89
imp 1341 258
imp 1587 14662
all 14663
imp 14664 89
imp 1478 14665
imp 14666 89
imp 14667 89
imp 510 14668
imp 14669 89
imp 14670 14643
imp 14661 14671
= 5 142
imp 5379 14673
+ 1012 17
= 14675 764
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 1742 14680
imp 14681 89
imp 5386 14682
imp 14683 89
imp 14674 14684
imp 14685 89
imp 1922 258
imp 510 14687
all 14688
imp 14689 89
imp 1341 14690
imp 14691 89
imp 14692 89
imp 258 14693
imp 14694 89
imp 1922 14662
all 14696
imp 14697 89
imp 1478 14698
imp 14699 89
imp 14700 89
imp 1341 14701
imp 14702 89
imp 14695 14703
imp 14686 14704
all 14705
= 1009 0
imp 14707 2187
= 298 1604
imp 14709 89
all 14710
imp 14711 89
+ 5744 17
= 14713 127
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 1965 14718
imp 14719 89
imp 14712 14720
imp 14721 89
imp 14708 14722
imp 14723 89
imp 1816 258
imp 510 14725
all 14726
imp 14727 89
imp 1922 14728
imp 14729 89
imp 14730 89
imp 258 14731
imp 14732 89
imp 1816 2140
all 14734
imp 14735 89
imp 510 14736
imp 14737 89
imp 14738 89
imp 1922 14739
imp 14740 89
imp 14733 14741
imp 14724 14742
all 14743
all 14744
spec 2217 127 3177
spec 14745 17 14746
spec 14706 5 14747
spec 14672 1 14748
mp 2204 14749 3177
mp 2179 14750 3177
mp 2212 14647 14751
intro 14752
mp 14646 3177 14753
intro 14754
gen 14755
mp 14574 14635 14756
intro 14757
dne 14758
mp 14572 3177 14759
intro 14760
gen 14761
mp 14567 14569 14762
intro 14763
dne 14764
mp 2221 3177 14765
intro 14766
subst 14542 0 5 4825 14546
mp 14532 14533 14768
intro 14769
mp 2221 3177 14770
intro 14771
mp 293 14767 14772
intro 14773
dne 14774
intro 14775
gen 14776
gen 14777
intro 14778
gen 14779
mp 14516 14553 14780
mp 2225 14507 14781
intro 14782
imp 1478 14662
all 14784
imp 14785 89
imp 1478 14786
imp 14787 89
imp 14788 89
imp 1587 14789
imp 14790 89
imp 14791 14643
imp 1341 2131
all 14793
imp 14794 89
imp 258 14795
imp 14796 89
imp 14797 89
imp 1478 14798
imp 14799 89
imp 510 14662
all 14801
imp 14802 89
imp 1478 14803
imp 14804 89
imp 14805 89
imp 258 14806
imp 14807 89
imp 14800 14808
all 14809
spec 2151 17 3177
spec 14810 127 14811
spec 14792 1 14812
+ 142 846
= 924 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
+ 142 1010
+ 764 1012
= 14822 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14670 14791
imp 14830 14831
+ 764 6152
+ 127 5744
= 14833 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 1478 14687
all 14842
imp 14843 89
imp 1341 14844
imp 14845 89
imp 14846 89
imp 1587 14847
imp 14848 89
imp 14849 14695
imp 14841 14850
all 14851
+ 142 6108
+ 127 5772
= 14853 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 1587 14725
all 14862
imp 14863 89
imp 1922 14864
imp 14865 89
imp 14866 89
imp 510 14867
imp 14868 89
imp 14869 14733
imp 14861 14870
all 14871
all 14872
spec 2184 127 3177
spec 14873 5 14874
spec 14852 17 14875
spec 14832 1 14876
imp 973 630
= 997 142
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 798 14883
imp 14884 89
imp 979 14885
imp 14886 89
imp 14878 14887
imp 14888 89
+ 17 1010
= 14890 14823
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14889 14897
imp 292 2948
= 650 764
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 317 14904
imp 14905 89
imp 443 14906
imp 14907 89
imp 14899 14908
imp 14909 89
+ 1009 330
= 728 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14910 14918
all 14919
spec 840 17 3177
spec 14920 127 14921
spec 14898 5 14922
mp 2204 14923 3177
mp 14821 14877 14924
mp 2179 14925 3177
mp 2171 14813 14926
intro 14927
intro 14928
gen 14929
gen 14930
gen 14931
gen 14932
mp 2218 14783 14933
intro 14934
+ 127 69
+ 0 70
= 14936 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
spec 738 1 3177
spec 737 5 14945
= 1079 14937
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
+ 142 70
= 14936 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
+ 142 163
+ 764 330
= 14962 14963
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
+ 764 163
= 14971 946
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
= 14962 946
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14978 14985
imp 14970 14986
+ 764 740
= 14988 752
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
= 14988 743
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 750 15002
imp 14995 15003
all 15004
spec 944 1 3177
spec 943 5 15006
spec 15005 17 15007
spec 14987 0 15008
= 728 14963
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 14978 15016
spec 762 1 3177
spec 761 17 15018
spec 15017 5 15019
= 70 764
imp 15021 89
all 15022
imp 15023 89
+ 17 1012
= 1011 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 14978
imp 15024 15033
= 330 1009
imp 15035 89
all 15036
imp 15037 89
+ 127 6152
+ 17 5744
= 15039 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 15047 750
imp 15038 15048
all 15049
spec 2161 1 3177
spec 2160 127 15051
spec 15050 17 15052
spec 15034 5 15053
mp 2168 3177 3177
intro 15055
intro 15056
mp 2170 3177 15057
intro 15058
dne 15059
mp 1587 3177 3177
intro 15061
intro 15062
mp 2167 15060 15063
intro 15064
dne 15065
mp 1587 15054 15066
mp 863 15067 3177
mp 1087 15020 15068
mp 14961 15009 15069
spec 875 1 3177
spec 874 17 15071
mp 2170 3177 3912
intro 15073
dne 15074
mp 510 15072 15075
mp 14953 15070 15076
mp 14944 14946 15077
mp 258 3177 15078
mp 1587 3177 15066
imp 1341 510
imp 1478 15081
all 15082
imp 15083 89
imp 15024 15084
imp 15085 89
imp 15086 89
imp 3376 15087
mp 15086 3177 3177
intro 15089
intro 15090
mp 15088 3177 15091
intro 15092
dne 15093
mp 15083 3177 3177
intro 15095
intro 15096
mp 15085 15094 15097
intro 15098
dne 15099
spec 15082 1 15100
+ 764 69
= 15102 14937
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
spec 737 127 14945
= 15102 14954
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
+ 1009 163
= 15118 14963
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
= 15118 946
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 14978 15132
imp 15125 15133
+ 1604 740
= 15135 752
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
= 15135 743
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 750 15149
imp 15142 15150
all 15151
spec 943 127 15006
spec 15152 17 15153
spec 15134 0 15154
+ 764 70
= 1079 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
spec 15017 127 15019
= 70 1009
imp 15165 89
all 15166
imp 15167 89
= 14833 15040
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 14978
imp 15168 15176
= 330 1604
imp 15178 89
all 15179
imp 15180 89
+ 127 6108
+ 17 5772
= 15182 15183
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 750
imp 15181 15191
all 15192
spec 2160 142 15051
spec 15193 17 15194
spec 15177 127 15195
mp 1478 15196 3177
+ 1009 6152
= 15198 15040
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
+ 17 6152
+ 1009 5744
= 15206 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15205 15214
+ 17 6108
= 15216 14854
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15190 15223
all 15224
spec 762 142 3177
spec 15225 127 15226
spec 15215 17 15227
mp 1020 15228 3177
mp 14830 15197 15229
mp 15163 15164 15230
mp 15117 15155 15231
mp 510 15072 3177
mp 14953 15232 15233
mp 15109 15110 15234
mp 1587 15101 15235
mp 1478 15236 3177
intro 15237
intro 15238
gen 15239
mp 2173 15080 15240
intro 15241
mp 2176 15079 15242
intro 15243
intro 15244
intro 15245
gen 15246
gen 15247
gen 15248
gen 15249
mp 2185 14935 15250
intro 15251
+ 127 1012
= 14822 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
+ 142 5744
= 14833 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
+ 1009 6108
+ 764 5772
= 15269 15270
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
* 1604 602
+ 764 15278
= 15279 15261
imp 15280 89
all 15281
imp 15282 89
spec 15275 69 3177
* 1009 69
+ 142 15285
* 1009 70
+ 127 15287
= 15286 15288
spec 15281 70 3177
= 15279 1
* 13722 5
+ 142 15292
* 1604 127
* 15294 17
+ 764 15295
= 15296 1
+ 764 13722
= 15298 1
= 14822 1
+ 127 14137
* 15294 5
+ 142 15302
= 15303 1
* 17 1009
* 1 15305
+ 15306 127
* 1604 163
+ 142 15308
= 1 15309
= 15309 1
+ 127 15306
spec 9725 15306 9726
= 15309 143
= 15308 1
* 1009 6184
* 1604 8598
= 15317 1
* 1 13722
* 5 15294
= 15320 59
spec 6077 17 6078
refl 15319
law 15323
subst 15321 13722 15305 15322 15324
* 6098 17
* 5 1604
* 15327 1
* 5 5744
= 15328 15329
spec 85 1009 14395
spec 15330 17 15331
* 1012 17
* 6152 127
= 15334 7880
spec 6077 1 6078
refl 15333
law 15337
subst 15335 1012 6098 15336 15338
= 1 15334
spec 6112 1 6113
spec 6155 17 15341
subst 15340 15333 15316 15342 15338
subst 15318 15333 15326 15339 15343
subst 15318 15326 15319 15332 15344
subst 15318 15319 15306 15325 15345
= 15308 5744
refl 15287
law 15348
subst 15347 70 6184 11106 15349
subst 15315 15316 15306 15346 15350
refl 15288
law 15352
subst 15314 15287 15306 15351 15353
subst 15311 15312 15307 15313 15354
subst 15310 15288 15307 15355 15353
= 15303 143
= 15302 1
* 15305 1
* 4884 5
= 15360 1
* 17 6098
* 127 15327
= 15363 1
* 6184 1009
spec 14424 1009 14425
* 70 1009
* 163 1604
= 15368 6076
refl 15367
law 15370
subst 15369 70 6184 11106 15371
= 1 15368
spec 14305 1009 14435
subst 15373 15367 15362 15374 15371
subst 15364 15367 15365 15372 15375
subst 15364 15365 15306 15366 15376
* 17 1012
* 127 6152
= 15379 330
refl 15378
law 15381
subst 15380 1012 6098 15336 15382
* 4884 1
* 127 5744
= 15384 15385
spec 14433 1009 14434
spec 15386 1 15387
subst 15361 15378 15362 15383 15388
subst 15361 15362 15306 15377 15389
= 15302 64
refl 14137
law 15392
subst 15391 13722 15305 15322 15393
subst 15358 15359 15306 15390 15394
refl 15301
law 15396
subst 15357 14137 15306 15395 15397
subst 15304 15312 15307 15313 15398
subst 15304 15307 15288 15356 15399
+ 142 64
= 14822 15401
= 1 15294
refl 13722
law 15404
subst 15403 13722 764 3177 15405
refl 856
law 15407
subst 15402 764 13722 15406 15408
subst 15300 15301 15288 15400 15409
subst 15299 856 15288 15410 3177
+ 764 6184
= 15296 15412
refl 15293
law 15414
subst 15413 13722 764 3177 15415
subst 15297 855 15288 15411 15416
* 5 15305
+ 15418 142
= 1 15296
+ 142 15418
spec 9413 15418 9414
= 15296 9411
= 15295 1
* 15305 5
* 4884 17
= 15426 1
* 5 1009
* 17 15428
* 17 1604
* 127 15430
= 15431 1
* 5576 1009
= 14417 14440
spec 14306 17 14307
spec 15434 1009 15435
* 69 1009
* 602 1604
= 15438 6076
refl 15437
law 15440
subst 15439 69 5576 13698 15441
= 1 15438
= 2228 14372
spec 14433 5 14434
spec 15444 1009 15445
subst 15443 15437 15429 15446 15441
subst 15432 15437 15433 15442 15447
subst 15432 15433 15418 15436 15448
* 17 1010
* 1604 17
* 127 15451
= 15452 330
spec 6077 5 6078
refl 15450
law 15455
subst 15453 1010 15428 15454 15456
spec 15386 5 15387
subst 15427 15450 15429 15457 15458
subst 15427 15429 15418 15449 15459
= 15295 6184
refl 15292
law 15462
subst 15461 13722 15305 15322 15463
subst 15424 15425 15418 15460 15464
subst 15423 15292 15418 15465 15415
subst 15297 15421 15419 15422 15466
subst 15420 15293 15419 15467 15415
= 15279 9411
= 15278 1
* 1009 5576
* 1604 2270
= 15472 1
* 5 13722
* 17 15294
= 15475 70
refl 15474
law 15477
subst 15476 13722 15305 15322 15478
* 15428 17
* 15430 1
* 17 5744
= 15481 15482
spec 14306 1009 14307
spec 15483 17 15484
* 1010 17
* 15451 127
= 15487 7880
refl 15486
law 15489
subst 15488 1010 15428 15454 15490
= 1 15487
* 15451 1
* 1604 70
= 15493 15494
spec 6112 5 6113
spec 15495 17 15496
subst 15492 15486 15471 15497 15490
subst 15473 15486 15480 15491 15498
subst 15473 15480 15474 15485 15499
subst 15473 15474 15418 15479 15500
= 15278 5744
refl 15285
law 15503
subst 15502 69 5576 13698 15504
subst 15470 15471 15418 15501 15505
refl 15286
law 15507
subst 15469 15285 15418 15506 15508
subst 15291 15421 15419 15422 15509
subst 15291 15419 15293 15468 15510
subst 15291 15293 15288 15417 15511
mp 15289 15290 15512
intro 15513
mp 15283 15284 15514
intro 15515
mp 15277 3177 15516
intro 15517
gen 15518
mp 859 3177 15519
intro 15520
dne 15521
mp 15268 3177 15522
intro 15523
gen 15524
mp 862 3177 15525
intro 15526
dne 15527
mp 15260 3177 15528
intro 15529
gen 15530
mp 2155 3177 15531
intro 15532
dne 15533
intro 15534
intro 15535
gen 15536
gen 15537
gen 15538
gen 15539
mp 2162 15252 15540
intro 15541
mp 2136 3177 3177
intro 15543
intro 15544
mp 2138 3177 15545
intro 15546
dne 15547
mp 2135 15548 7025
intro 15549
dne 15550
mp 258 3177 15551
mp 2138 3177 3912
intro 15553
dne 15554
mp 510 3177 15555
imp 1587 510
imp 1478 15557
all 15558
imp 15559 89
imp 1069 15560
imp 15561 89
imp 15562 89
imp 3376 15563
mp 15562 3177 3177
intro 15565
intro 15566
mp 15564 3177 15567
intro 15568
dne 15569
mp 15559 3177 3177
intro 15571
intro 15572
mp 15561 15570 15573
intro 15574
dne 15575
spec 15558 1 15576
mp 1587 15577 3177
mp 510 15578 3177
intro 15579
intro 15580
gen 15581
mp 2142 15556 15582
intro 15583
mp 2145 15552 15584
intro 15585
intro 15586
gen 15587
gen 15588
gen 15589
mp 2152 15542 15590
intro 15591
mp 102 3177 14243
spec 92 1 3177
mp 92 3177 15594
gen 4758
mp 2123 15595 15596
intro 15597
mp 2126 15593 15598
intro 15599
gen 15600
mp 2130 15592 15601
intro 15602
intro 13962
intro 15604
gen 15605
intro 15606
gen 15607
gen 15608
mp 2120 15603 15609
intro 15610
imp 5421 291
imp 15024 15612
spec 342 1 3177
spec 341 127 15614
spec 15613 17 15615
mp 1587 15616 3177
mp 2156 15617 3177
mp 510 9938 15618
mp 258 15619 3177
intro 15620
intro 15621
gen 15622
intro 15623
intro 15624
gen 15625
gen 15626
gen 15627
mp 2115 15611 15628
intro 15629
= 11887 2068
imp 15631 89
all 15632
imp 15633 89
+ 2073 434
= 17 15635
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 15634 15640
imp 15641 89
imp 15642 89
imp 2065 15643
imp 15644 89
imp 15645 89
imp 1318 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 2664 2650
imp 15655 89
imp 15656 89
imp 1318 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 2761 119
imp 15665 15666
= 435 7510
imp 15668 89
all 15669
imp 15670 89
+ 7515 142
= 17 15672
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 15671 15677
imp 15678 89
imp 15679 89
imp 7507 15680
imp 15681 89
imp 15682 89
imp 1318 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 7535 119
imp 15691 15692
all 15693
imp 11762 119
imp 7561 15695
all 15696
all 15697
spec 2056 127 3177
spec 15698 183 15699
spec 15694 1 15700
spec 15667 6 15701
mp 2093 15702 3177
imp 2664 7708
imp 15704 89
imp 15705 89
imp 1318 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 7478 15714
imp 7825 15715
imp 1848 3339
all 15717
all 15718
imp 15719 1897
imp 15720 89
imp 15721 89
imp 1318 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 1924 15730
imp 8806 15731
all 15732
spec 1912 127 3177
spec 15733 17 15734
spec 15716 5 15735
mp 2051 15736 3177
mp 2011 15737 3177
mp 15654 15703 15738
intro 15739
mp 2095 3177 15740
spec 15667 5 15701
mp 2093 15742 3177
imp 7480 2761
imp 7825 15744
imp 15719 1868
imp 15746 89
imp 15747 89
imp 1318 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 1926 15756
imp 8806 15757
all 15758
spec 1883 127 3177
spec 15759 17 15760
spec 15745 5 15761
mp 2051 15762 3177
mp 2013 15763 3177
mp 7464 15743 15764
intro 15765
mp 2096 15741 15766
intro 15767
intro 15768
intro 15769
gen 15770
gen 15771
gen 15772
gen 15773
mp 2105 15630 15774
intro 15775
imp 2093 119
imp 7464 15777
all 15778
all 15779
imp 2055 15780
all 15781
imp 7301 7171
imp 15783 89
imp 15784 89
imp 1318 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 7323 119
imp 15793 15794
all 15795
all 15796
ind 2055
imp 7350 206
spec 1960 17 3177
spec 15799 1 15800
mp 7323 15801 3177
subst 261 1 0 15802 4786
spec 15799 5 15800
mp 15793 15804 3177
subst 805 0 1 15803 15805
intro 15806
intro 15807
gen 15808
gen 15809
mp 15797 15798 15810
imp 7478 12137
imp 7480 805
imp 15813 89
imp 15812 15814
imp 15815 89
imp 15816 89
imp 7825 15817
imp 15818 89
imp 15819 89
all 15820
imp 7538 209
imp 7540 119
imp 15823 89
imp 15822 15824
imp 15825 89
imp 15826 89
imp 12786 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 2761 15832
imp 7577 209
imp 7579 119
imp 15835 89
imp 15834 15836
imp 15837 89
imp 15838 89
imp 11762 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15756 15844
all 15845
spec 2026 127 3177
spec 15846 17 15847
spec 15833 5 15848
mp 7464 15849 3177
imp 13197 89
imp 15851 89
imp 12786 15852
imp 15853 89
imp 15854 89
all 15855
imp 12405 209
imp 12406 119
imp 15858 89
imp 15857 15859
imp 15860 89
imp 15861 89
imp 12403 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 7535 15867
imp 9317 1997
imp 15869 89
imp 15870 89
imp 1318 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 9344 209
imp 9346 119
imp 15881 89
imp 15880 15882
imp 15883 89
imp 15884 89
imp 15879 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 9635 15890
all 15891
spec 2026 142 3177
spec 15892 127 15893
spec 15868 5 15894
mp 15665 15895 3177
= 127 17
mp 13197 3177 13324
intro 15898
dne 15899
mp 7540 15900 3177
subst 630 17 1 15901 10264
= 3262 3344
imp 15903 89
all 15904
imp 15905 89
+ 3349 764
= 17 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15906 15912
imp 15913 89
imp 15914 89
imp 12392 15915
imp 15916 89
imp 15917 89
imp 1318 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 12403 805
imp 15926 15927
imp 13586 119
imp 13237 15929
all 15930
spec 15931 5 3177
spec 15928 1 15932
mp 7500 15933 3177
mp 12786 15934 3177
subst 805 1 17 15902 15935
imp 7538 12913
imp 7540 804
imp 15938 89
imp 15937 15939
mp 15938 3177 3177
intro 15941
intro 15942
mp 15940 3177 15943
intro 15944
dne 15945
mp 7540 15946 3177
subst 5145 5 17 15936 15947
mp 15897 3177 15948
intro 15949
mp 13197 3177 13419
intro 15951
dne 15952
mp 7538 15953 3177
subst 630 17 208 15954 10264
= 183 208
subst 15956 5 1 15935 7885
subst 7916 208 17 15955 15957
mp 15937 3177 3177
intro 15959
intro 15960
mp 15940 3177 15961
intro 15962
dne 15963
mp 7538 15964 3177
subst 5145 6 17 15958 15965
mp 15897 3177 15966
intro 15967
mp 7540 15950 15968
intro 15969
dne 15970
intro 15971
mp 15851 3177 3177
intro 15973
intro 15974
mp 15853 3177 15975
intro 15976
dne 15977
mp 15851 15972 15978
intro 15979
mp 12786 3177 3177
intro 15981
intro 15982
mp 15853 3177 15983
intro 15984
dne 15985
mp 12786 15980 15986
intro 15987
mp 15854 15988 3177
mp 15897 3177 15989
intro 15990
gen 15991
mp 15856 15896 15992
intro 15993
dne 15994
intro 15995
mp 15816 3177 3177
intro 15997
intro 15998
mp 15818 3177 15999
intro 16000
dne 16001
mp 15816 15996 16002
intro 16003
mp 7825 3177 3177
intro 16005
intro 16006
mp 15818 3177 16007
intro 16008
dne 16009
mp 7825 16004 16010
intro 16011
mp 15819 16012 3177
mp 37 3177 16013
intro 16014
gen 16015
mp 15821 15850 16016
intro 16017
dne 16018
intro 16019
intro 16020
gen 16021
gen 16022
intro 16023
gen 16024
mp 15782 15811 16025
gen 16026
mp 2057 15776 16027
intro 16028
imp 15821 89
imp 7538 10247
= 127 1
imp 7540 16032
imp 16033 89
imp 16031 16034
imp 16035 89
imp 16036 89
imp 12786 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
* 765 17
s 16043
= 7 16044
imp 16045 89
all 16046
imp 16047 89
* 1 16044
+ 16049 5
= 127 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16048 16055
imp 16056 89
imp 16057 89
all 16058
= 764 1330
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 1328 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
all 16069
spec 1450 5 3177
spec 16070 1 16071
spec 1448 127 16072
imp 12405 14261
imp 12406 5145
imp 16075 89
imp 16074 16076
imp 16077 89
imp 16078 89
imp 12403 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
spec 16082 1 3177
= 142 1311
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 1309 16090
imp 16091 89
= 1009 1330
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 1328 16097
imp 16098 89
= 1009 1355
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 1353 16104
imp 16105 89
imp 2573 16106
= 1009 1369
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 1368 16112
imp 16113 89
imp 2575 16114
imp 16115 89
imp 16107 16116
imp 16117 89
imp 16099 16118
imp 2522 16119
all 16120
all 16121
= 184 2542
imp 16123 89
all 16124
imp 16125 89
+ 2547 17
= 142 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16126 16132
imp 16133 89
imp 16134 89
imp 16122 16135
imp 16136 89
imp 16137 89
imp 16092 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
spec 12784 17 3177
s 7084
= 298 16145
imp 16146 89
all 16147
imp 16148 89
* 1 16145
+ 16150 0
= 127 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16149 16156
imp 16157 89
* 1347 142
s 16159
= 1346 16160
imp 16161 89
all 16162
imp 16163 89
* 1 16160
+ 16165 6
= 764 16166
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16164 16171
imp 16172 89
imp 1971 16173
= 7 16160
imp 16175 89
all 16176
imp 16177 89
+ 16165 5
= 764 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16178 16184
imp 16185 89
imp 1973 16186
imp 16187 89
imp 16174 16188
imp 16189 89
imp 1802 16190
imp 1965 16191
all 16192
all 16193
imp 16194 16058
imp 16195 89
imp 16196 89
imp 16158 16197
imp 16198 89
spec 16141 5 3177
mp 16158 3177 3177
= 480 2626
imp 16202 89
all 16203
imp 16204 89
= 7 1486
imp 16206 89
all 16207
imp 16208 89
* 1 1486
+ 16210 5
= 1009 16211
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 16209 16216
imp 16217 89
* 399 764
s 16219
= 1346 16220
imp 16221 89
all 16222
imp 16223 89
* 1 16220
+ 16225 6
= 1009 16226
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 16224 16231
imp 16232 89
imp 13305 16233
= 7 16220
imp 16235 89
all 16236
imp 16237 89
+ 16225 5
= 1009 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 13307 16246
imp 16247 89
imp 16234 16248
imp 16249 89
imp 16218 16250
imp 16205 16251
* 1347 1009
s 16253
= 1346 16254
imp 16255 89
all 16256
imp 16257 89
* 1 16254
+ 16259 6
= 1604 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
imp 3332 16267
= 7 16254
imp 16269 89
all 16270
imp 16271 89
+ 16259 5
= 1604 16273
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 16272 16278
imp 16279 89
imp 3334 16280
imp 16281 89
imp 16268 16282
imp 16283 89
imp 1613 16284
imp 7504 16285
all 16286
spec 16287 5 3177
spec 16252 1 16288
+ 1604 1
= 16290 2058
imp 16291 89
all 16292
imp 16293 89
= 480 1749
imp 16295 89
all 16296
imp 16297 89
+ 1749 1
= 16299 5
imp 16300 89
all 16301
imp 16302 89
imp 16303 5210
imp 16298 16304
= 435 17
imp 16306 89
all 16307
imp 16308 89
= 435 5
imp 16310 89
all 16311
imp 16312 89
imp 123 16313
imp 16309 16314
all 16315
spec 140 6 3177
spec 16316 1009 16317
spec 16305 1844 16318
mp 1965 16319 3177
spec 117 1009 3177
mp 16294 16320 16321
mp 2062 16289 16322
mp 1802 16323 3177
intro 16324
intro 16325
gen 16326
gen 16327
mp 16194 3177 16328
mp 16057 16329 3177
intro 16330
mp 16196 16201 16331
intro 16332
mp 16199 16200 16333
intro 16334
mp 16143 16144 16335
intro 16336
mp 12786 3177 16337
* 2066 17
s 16339
= 1346 16340
imp 16341 89
all 16342
imp 16343 89
* 1 16340
+ 16345 6
= 127 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16344 16351
imp 16352 89
= 435 16340
imp 16354 89
all 16355
imp 16356 89
+ 16345 142
= 127 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 16357 16363
imp 16364 89
* 2634 127
s 16366
= 3262 16367
imp 16368 89
all 16369
imp 16370 89
* 1 16367
+ 16372 764
= 142 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 16371 16378
imp 16379 89
= 7 16367
imp 16381 89
all 16382
imp 16383 89
+ 16372 5
= 142 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 5145
imp 16380 16393
* 7508 142
s 16395
= 184 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 17
= 764 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
= 7 16396
imp 16410 89
all 16411
imp 16412 89
+ 16401 5
= 764 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 119
imp 16409 16422
all 16423
= 184 1486
imp 16425 89
all 16426
imp 16427 89
+ 16210 17
= 1009 16429
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 16428 16434
imp 16435 89
imp 16218 119
imp 16436 16437
all 16438
all 16439
= 1604 1556
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 1554 16445
imp 16446 89
= 1604 1677
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 1676 16452
imp 16453 89
imp 16454 119
imp 16447 16455
all 16456
all 16457
all 16458
spec 1690 17 3177
spec 16459 5 16460
spec 16440 434 16461
spec 16424 127 16462
spec 16394 208 16463
mp 16365 16464 3177
imp 7538 16353
= 7 16340
imp 16467 89
all 16468
imp 16469 89
+ 16345 5
= 127 16471
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 16470 16476
imp 16477 89
imp 7540 16478
imp 16479 89
imp 16466 16480
= 3262 765
imp 16482 89
all 16483
imp 16484 89
= 4937 1844
imp 16486 89
all 16487
imp 16488 89
* 1844 127
s 16490
= 7 16491
imp 16492 89
all 16493
imp 16494 89
* 1 16491
+ 16496 5
= 142 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16495 16502
imp 16503 89
= 1346 16367
imp 16505 89
all 16506
imp 16507 89
+ 16372 6
= 142 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 12405 16516
imp 12406 16392
imp 16518 89
imp 16517 16519
imp 16520 89
imp 16504 16521
imp 16489 16522
imp 2062 16191
all 16524
spec 16525 142 3177
spec 16523 1 16526
spec 107 434 3177
mp 16485 16527 16528
mp 16057 16529 3177
mp 16466 3177 3177
intro 16531
intro 16532
mp 16481 16530 16533
intro 16534
dne 16535
mp 7538 16536 3177
mp 16353 16465 16537
intro 16538
mp 16031 3177 16539
spec 16394 1 16463
mp 16365 16541 3177
mp 16479 3177 3177
intro 16543
intro 16544
mp 16481 16530 16545
intro 16546
dne 16547
mp 7540 16548 3177
mp 16478 16542 16549
intro 16550
mp 16033 16540 16551
intro 16552
mp 16036 16338 16553
intro 16554
mp 16039 16085 16555
intro 16556
mp 16084 3177 16557
intro 16558
gen 16559
mp 16059 16073 16560
intro 16561
dne 16562
intro 16563
mp 1867 3177 3177
intro 16565
intro 16566
mp 1869 3177 16567
intro 16568
dne 16569
mp 1867 16564 16570
intro 16571
mp 1851 3177 3177
intro 16573
intro 16574
mp 1869 3177 16575
intro 16576
dne 16577
mp 1851 16572 16578
intro 16579
mp 1870 3177 3177
intro 16581
intro 16582
mp 1872 3177 16583
intro 16584
dne 16585
mp 1870 16580 16586
intro 16587
mp 1318 3177 3177
intro 16589
intro 16590
mp 1872 3177 16591
intro 16592
dne 16593
mp 1318 16588 16594
intro 16595
mp 1873 16596 3177
mp 16042 3177 16597
intro 16598
gen 16599
mp 1875 3177 16600
intro 16601
dne 16602
mp 16030 3177 16603
intro 16604
gen 16605
mp 1878 3177 16606
intro 16607
dne 16608
intro 16609
gen 16610
gen 16611
gen 16612
mp 2027 16029 16613
intro 16614
= 435 16145
imp 16616 89
all 16617
imp 16618 89
+ 16150 142
= 127 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16619 16625
imp 16626 89
= 7 16145
imp 16628 89
all 16629
imp 16630 89
+ 16150 5
= 127 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 16631 16637
imp 16638 89
imp 16639 16032
imp 16627 16640
s 7901
= 184 16642
imp 16643 89
all 16644
imp 16645 89
* 1 16642
+ 16647 17
= 142 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 16646 16653
imp 16654 89
= 7 16642
imp 16656 89
all 16657
imp 16658 89
+ 16647 5
= 142 16660
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 16659 16665
imp 16666 89
imp 16667 119
imp 16655 16668
all 16669
= 1009 1556
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 1554 16675
imp 16676 89
= 1009 1677
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 1676 16682
imp 16683 89
imp 16684 119
imp 16677 16685
all 16686
all 16687
all 16688
spec 1690 5 3177
spec 16689 1 16690
spec 1688 0 16691
spec 16670 17 16692
spec 16641 0 16693
mp 1946 16694 3177
mp 1318 16695 3177
intro 16696
mp 1946 3177 3177
intro 16698
intro 16699
mp 1948 3177 16700
intro 16701
dne 16702
mp 1946 16697 16703
intro 16704
mp 1934 3177 3177
intro 16706
intro 16707
mp 1948 3177 16708
intro 16709
dne 16710
mp 1934 16705 16711
intro 16712
mp 1949 3177 3177
intro 16714
intro 16715
mp 1951 3177 16716
intro 16717
dne 16718
mp 1949 16713 16719
intro 16720
mp 1951 3177 16591
intro 16722
dne 16723
mp 1318 16721 16724
intro 16725
mp 1952 16726 3177
mp 592 3177 16727
intro 16728
gen 16729
mp 1954 3177 16730
intro 16731
dne 16732
mp 292 3177 16733
intro 16734
gen 16735
mp 1957 3177 16736
intro 16737
dne 16738
intro 16739
gen 16740
gen 16741
mp 1961 16615 16742
intro 16743
imp 1879 89
all 16745
imp 16746 89
imp 1916 16747
all 16748
imp 1958 89
all 16750
imp 16751 89
ind 1916
spec 16750 0 3177
spec 1396 1 3177
mp 1396 16754 16755
intro 16756
mp 16752 16753 16757
imp 2093 89
all 16759
imp 16760 89
spec 16759 1 3177
imp 2013 2093
imp 2008 16763
imp 1848 2580
all 16765
all 16766
imp 16767 1868
imp 16768 89
imp 16769 89
imp 1318 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 1364 16778
imp 7396 16779
all 16780
spec 1883 17 3177
spec 16781 5 16782
spec 16764 1 16783
mp 1840 16784 3177
mp 1843 16785 3177
mp 1879 16762 16786
intro 16787
mp 16761 3177 16788
intro 16789
spec 16759 208 3177
= 400 2068
imp 16792 89
all 16793
imp 16794 89
+ 2073 394
= 17 16796
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 16795 16801
imp 16802 89
imp 16803 89
imp 2065 16804
imp 16805 89
imp 16806 89
imp 1318 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 2011 16815
imp 2008 16816
imp 16767 1897
imp 16818 89
imp 16819 89
imp 1318 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 1344 16828
imp 7396 16829
all 16830
spec 1912 17 3177
spec 16831 5 16832
spec 16817 1 16833
mp 1840 16834 3177
mp 1842 16835 3177
mp 1908 16791 16836
intro 16837
mp 16761 3177 16838
intro 16839
mp 1843 16790 16840
intro 16841
dne 16842
mp 16761 3177 16843
intro 16844
gen 16845
mp 1915 3177 16846
intro 16847
dne 16848
intro 16849
gen 16850
mp 16749 16758 16851
gen 16852
mp 1918 16744 16853
intro 16854
+ 2066 1
= 16856 2636
imp 16857 89
all 16858
imp 16859 89
+ 2641 765
= 17 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16860 16866
imp 16867 89
imp 16868 89
imp 2664 16869
imp 16870 89
imp 16871 89
imp 1318 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
= 7 1483
imp 16881 89
all 16882
imp 16883 89
* 1 1483
+ 16885 5
= 1009 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16884 16891
imp 16892 89
imp 16893 1337
imp 2630 16894
all 16895
all 16896
imp 16897 89
imp 16868 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 1613 1337
imp 7504 16906
all 16907
all 16908
imp 16909 89
imp 7523 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
= 1782 1751
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
imp 1748 16923
imp 16924 89
imp 16925 1337
imp 1742 16926
all 16927
all 16928
imp 16929 89
imp 1738 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
all 16938
all 16939
spec 1774 5 3177
spec 16940 1 16941
spec 1772 394 16942
spec 16918 183 16943
+ 2634 1
= 16945 7510
imp 16946 89
all 16947
imp 16948 89
+ 7515 1844
= 17 16950
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 16949 16955
imp 16956 89
imp 16957 89
imp 7507 16958
imp 16959 89
imp 16960 89
imp 1318 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
+ 7508 1
= 16970 12107
imp 16971 89
all 16972
imp 16973 89
+ 12112 2058
= 17 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16974 16980
imp 16981 89
imp 16982 89
imp 12104 16983
imp 16984 89
imp 16985 89
imp 1318 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 12405 16868
= 3262 2636
imp 16996 89
all 16997
imp 16998 89
+ 2641 764
= 17 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16999 17005
imp 17006 89
imp 12406 17007
imp 17008 89
imp 16995 17009
imp 17010 89
= 127 1311
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 1309 17016
imp 17017 89
= 764 1355
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
imp 1353 17023
imp 17024 89
imp 3332 17025
= 764 1369
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 1368 17031
imp 17032 89
imp 3334 17033
imp 17034 89
imp 17026 17035
imp 17036 89
imp 16066 17037
imp 7504 17038
all 17039
all 17040
= 127 16950
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 16949 17046
imp 17047 89
imp 17048 89
imp 17041 17049
imp 17050 89
imp 17051 89
imp 17018 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
spec 16992 5 3177
spec 17055 1 3177
= 298 16642
imp 17060 89
all 17061
imp 17062 89
+ 16647 0
= 142 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17063 17069
imp 17070 89
= 298 1844
imp 17072 89
all 17073
imp 17074 89
= 298 2058
imp 17076 89
all 17077
imp 17078 89
* 51 142
s 17080
= 7 17081
imp 17082 89
all 17083
imp 17084 89
* 1 17081
+ 17086 5
= 764 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17085 17092
imp 17093 89
imp 17094 16639
imp 17079 17095
spec 16896 0 3177
spec 17096 0 17097
spec 554 764 3177
mp 17075 17098 17099
mp 17071 17100 3177
mp 1318 3177 17101
= 5 1604
imp 17103 89
* 1347 764
s 17105
= 1346 17106
imp 17107 89
all 17108
imp 17109 89
* 1 17106
+ 17111 6
= 1009 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
= 11859 2626
imp 17120 89
all 17121
imp 17122 89
= 400 5035
imp 17124 89
all 17125
imp 17126 89
* 399 1009
s 17128
= 7 17129
imp 17130 89
all 17131
imp 17132 89
* 1 17129
+ 17134 5
= 1604 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17133 17140
imp 17141 89
* 399 142
s 17143
= 7 17144
imp 17145 89
all 17146
imp 17147 89
* 1 17144
+ 17149 5
= 764 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17148 17155
imp 17156 89
imp 17142 17157
imp 17127 17158
imp 1758 16893
imp 12101 17160
all 17161
spec 17162 6 3177
spec 17159 208 17163
= 400 6
imp 17165 89
all 17166
imp 17167 89
imp 5210 17168
spec 190 6 3177
spec 17169 1604 17170
mp 2522 17171 3177
mp 17123 17164 17172
imp 2573 17119
= 7 17106
imp 17175 89
all 17176
imp 17177 89
+ 17111 5
= 1009 17179
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 17178 17184
imp 17185 89
imp 2575 17186
imp 17187 89
imp 17174 17188
= 480 1782
imp 17190 89
all 17191
imp 17192 89
* 394 1009
s 17194
= 7 17195
imp 17196 89
all 17197
imp 17198 89
* 1 17195
+ 17200 5
= 1604 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17199 17206
imp 17207 89
imp 3330 2009
all 17209
= 1346 17129
imp 17211 89
all 17212
imp 17213 89
+ 17134 6
= 1604 17215
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17214 17220
imp 17221 89
imp 17210 17222
imp 17210 89
imp 17224 17142
imp 17225 89
imp 17223 17226
imp 17227 89
imp 17208 17228
imp 17193 17229
* 1347 1604
s 17231
= 1346 17232
imp 17233 89
all 17234
imp 17235 89
* 1 17232
+ 17237 6
= 1749 17238
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 17236 17243
imp 17244 89
imp 5024 17245
= 7 17232
imp 17247 89
all 17248
imp 17249 89
+ 17237 5
= 1749 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17250 17256
imp 17257 89
imp 5026 17258
imp 17259 89
imp 17246 17260
imp 17261 89
imp 1758 17262
imp 3326 17263
all 17264
spec 17265 5 3177
spec 17230 1 17266
mp 2522 17267 3177
all 17162
imp 12239 1792
all 17270
all 17271
= 480 5035
imp 17273 89
all 17274
imp 17275 89
imp 1684 17208
imp 17276 17277
imp 17272 17278
s 5018
= 184 17280
imp 17281 89
all 17282
imp 17283 89
* 183 1782
s 17285
= 7 17286
imp 17287 89
all 17288
imp 17289 89
* 1 17286
+ 17291 5
= 2363 17292
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
imp 17290 17297
imp 17298 89
imp 17299 1758
imp 17284 17300
all 17301
all 17302
imp 16893 1758
imp 12101 17304
imp 17303 17305
all 17306
* 183 2363
s 17308
= 7 17309
imp 17310 89
all 17311
imp 17312 89
* 1 17309
+ 17314 5
= 2523 17315
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 17313 17320
imp 17321 89
imp 17322 1791
imp 983 17323
all 17324
all 17325
imp 1613 1791
imp 917 17327
imp 17326 17328
all 17329
all 17330
* 183 2523
s 17332
= 7 17333
imp 17334 89
all 17335
imp 17336 89
* 1 17333
+ 17338 5
= 5018 17339
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 17337 17344
imp 17345 89
= 2363 1606
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 1603 17351
imp 17352 89
imp 17346 17353
imp 983 17354
all 17355
all 17356
= 1749 1703
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 1701 17362
imp 17363 89
imp 17364 17299
imp 917 17365
imp 17357 17366
all 17367
all 17368
all 17369
* 183 5018
s 17371
= 7 17372
imp 17373 89
all 17374
imp 17375 89
* 1 17372
+ 17377 5
= 5501 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 17376 17383
imp 17384 89
imp 17385 1613
imp 983 17386
all 17387
all 17388
imp 1802 17322
imp 917 17390
imp 17389 17391
all 17392
all 17393
all 17394
all 17395
= 5584 1784
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 1781 17401
imp 17402 89
imp 17403 1613
imp 983 17404
all 17405
all 17406
= 5018 1606
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 1603 17412
imp 17413 89
imp 1802 17414
imp 917 17415
imp 17407 17416
all 17417
all 17418
all 17419
all 17420
all 17421
spec 1811 764 3177
spec 17422 142 17423
spec 17396 127 17424
spec 17370 17 17425
spec 17331 2058 17426
spec 17307 5 17427
spec 17279 1 17428
mp 17269 17429 3177
mp 2630 17430 3177
mp 1337 17431 3177
mp 16893 17268 17432
mp 17174 3177 3177
intro 17434
intro 17435
mp 17189 17433 17436
intro 17437
dne 17438
mp 2573 17439 3177
mp 17119 17173 17440
intro 17441
mp 2574 3177 17442
spec 17159 1 17163
mp 17123 17444 17172
mp 17187 3177 3177
intro 17446
intro 17447
mp 17189 17433 17448
intro 17449
dne 17450
mp 2575 17451 3177
mp 17186 17445 17452
intro 17453
mp 2576 17443 17454
intro 17455
intro 17456
= 25 1749
imp 17458 89
all 17459
imp 17460 89
imp 806 5210
imp 136 17462
spec 225 5 3177
spec 17463 1604 17464
spec 7131 1604 7132
mp 2630 17466 3177
mp 17461 17465 17467
mp 17104 17468 3177
mp 2522 17457 17469
mp 2579 3177 17470
intro 17471
imp 3330 2106
all 17473
* 1345 142
s 17475
= 11859 17476
imp 17477 89
all 17478
imp 17479 89
* 1 17476
+ 17481 183
= 764 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17480 17487
imp 17488 89
imp 17474 17489
imp 17474 89
= 184 17476
imp 17492 89
all 17493
imp 17494 89
+ 17481 17
= 764 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17495 17501
imp 17502 89
imp 17491 17503
imp 17504 89
imp 17490 17505
imp 17506 89
subst 515 5 1604 3177 4824
imp 2571 259
imp 3330 17509
all 17510
* 12243 142
s 17512
= 1346 17513
imp 17514 89
all 17515
imp 17516 89
* 1 17513
+ 17518 6
= 764 17519
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 17517 17524
imp 17525 89
imp 17511 17526
imp 17511 89
= 7 17513
imp 17529 89
all 17530
imp 17531 89
+ 17518 5
= 764 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 17532 17538
imp 17539 89
imp 17528 17540
imp 17541 89
imp 17527 17542
imp 17543 89
* 2626 127
s 17545
= 7 17546
imp 17547 89
all 17548
imp 17549 89
* 1 17546
+ 17551 5
= 142 17552
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
imp 17550 17557
imp 17558 89
= 6234 17546
imp 17560 89
all 17561
imp 17562 89
+ 17551 1604
= 142 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17563 17569
imp 17570 89
+ 2626 1
* 5035 142
s 17573
= 17572 17574
imp 17575 89
all 17576
imp 17577 89
* 1 17574
+ 17579 1749
= 764 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17578 17585
imp 17586 89
= 7 17574
imp 17588 89
all 17589
imp 17590 89
+ 17579 5
= 764 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
imp 17591 17597
imp 17598 89
= 1604 1
imp 17599 17600
imp 17587 17601
* 12097 764
s 17603
= 184 17604
imp 17605 89
all 17606
imp 17607 89
* 1 17604
+ 17609 17
= 1009 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17608 17615
imp 17616 89
= 7 17604
imp 17618 89
all 17619
imp 17620 89
+ 17609 5
= 1009 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17621 17627
imp 17628 89
imp 17629 119
imp 17617 17630
all 17631
= 184 17195
imp 17633 89
all 17634
imp 17635 89
+ 17200 17
= 1604 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17636 17642
imp 17643 89
imp 17208 119
imp 17644 17645
all 17646
all 17647
= 1749 1556
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 1554 17653
imp 17654 89
= 1749 1677
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
imp 1676 17660
imp 17661 89
imp 17662 119
imp 17655 17663
all 17664
all 17665
all 17666
spec 1690 127 3177
spec 17667 17 17668
spec 17648 1604 17669
spec 17632 1009 17670
spec 17602 1 17671
* 2626 764
s 17673
= 6234 17674
imp 17675 89
all 17676
imp 17677 89
* 1 17674
+ 17679 1604
= 1009 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17678 17685
imp 17686 89
= 17572 2626
imp 17688 89
all 17689
imp 17690 89
+ 5035 1
= 17692 5035
imp 17693 89
all 17694
imp 17695 89
* 5035 1009
s 17697
= 7 17698
imp 17699 89
all 17700
imp 17701 89
* 1 17698
+ 17703 5
= 1604 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17702 17709
imp 17710 89
imp 17711 17599
imp 17696 17712
spec 17162 1604 3177
spec 17713 1009 17714
spec 107 2058 3177
mp 17691 17715 17716
mp 17687 17717 3177
mp 17571 17672 17718
= 184 1519
imp 17720 89
all 17721
imp 17722 89
* 1 1519
+ 17724 17
= 764 17725
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
imp 17723 17730
imp 17731 89
subst 17732 5 1604 3177 3177
mp 17559 17719 17733
subst 17544 1009 1 17734 3177
subst 17507 1604 5 17508 17735
mp 2579 3177 17736
intro 17737
mp 17104 17472 17738
intro 17739
dne 17740
intro 17741
intro 17742
gen 17743
gen 17744
mp 2664 3177 17745
mp 16868 17746 3177
intro 17747
mp 16871 17102 17748
intro 17749
mp 16874 17059 17750
intro 17751
mp 17057 17058 17752
intro 17753
intro 17754
mp 16995 3177 3835
mp 12405 3177 3177
intro 17757
dne 17758
intro 17759
mp 17008 17756 17760
intro 17761
mp 17011 17755 17762
intro 17763
mp 16897 3177 3177
intro 17765
intro 17766
mp 16899 3177 17767
intro 17768
dne 17769
mp 16897 17764 17770
intro 17771
mp 16868 3177 3177
intro 17773
intro 17774
mp 16899 3177 17775
intro 17776
dne 17777
mp 16868 17772 17778
intro 17779
mp 16900 17780 3177
mp 16994 3177 17781
intro 17782
gen 17783
mp 16902 3177 17784
intro 17785
dne 17786
mp 16969 3177 17787
intro 17788
gen 17789
mp 16905 16944 17790
intro 17791
dne 17792
intro 17793
mp 1738 3177 3177
intro 17795
intro 17796
mp 1830 3177 17797
intro 17798
dne 17799
mp 1738 17794 17800
intro 17801
mp 1828 3177 3177
intro 17803
intro 17804
mp 1830 3177 17805
intro 17806
dne 17807
mp 1828 17802 17808
intro 17809
mp 1831 3177 3177
intro 17811
intro 17812
mp 1833 3177 17813
intro 17814
dne 17815
mp 1831 17810 17816
intro 17817
mp 1833 3177 16591
intro 17819
dne 17820
mp 1318 17818 17821
intro 17822
mp 1834 17823 3177
mp 16880 3177 17824
intro 17825
gen 17826
mp 1836 3177 17827
intro 17828
dne 17829
mp 15654 3177 17830
intro 17831
gen 17832
mp 1839 3177 17833
intro 17834
dne 17835
intro 17836
intro 17837
gen 17838
gen 17839
gen 17840
mp 1913 16855 17841
intro 17842
imp 17007 89
imp 2664 17844
imp 17845 89
imp 17846 89
imp 1318 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17007 16898
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
spec 16918 17 16943
= 4937 7510
imp 17864 89
all 17865
imp 17866 89
+ 7515 1009
= 17 17868
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 17867 17873
imp 17874 89
imp 17875 89
imp 7507 17876
imp 17877 89
imp 17878 89
imp 1318 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
= 6234 12107
imp 17888 89
all 17889
imp 17890 89
+ 12112 1604
= 17 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 17891 17897
imp 17898 89
imp 17899 89
imp 12104 17900
imp 17901 89
imp 17902 89
imp 1318 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
= 127 17868
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 17867 17916
imp 17917 89
imp 17918 89
imp 17041 17919
imp 17920 89
imp 17921 89
imp 17018 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
spec 17909 5 3177
spec 17925 1 3177
mp 17007 17746 3177
intro 17930
mp 17846 17102 17931
intro 17932
mp 17849 17929 17933
intro 17934
mp 17927 17928 17935
intro 17936
intro 17937
mp 16995 3177 17760
mp 17008 17939 3835
intro 17940
mp 17011 17938 17941
intro 17942
mp 17856 3177 17767
intro 17944
dne 17945
mp 16897 17943 17946
intro 17947
mp 17007 3177 3177
intro 17949
intro 17950
mp 17856 3177 17951
intro 17952
dne 17953
mp 17007 17948 17954
intro 17955
mp 17857 17956 3177
mp 17911 3177 17957
intro 17958
gen 17959
mp 17859 3177 17960
intro 17961
dne 17962
mp 17887 3177 17963
intro 17964
gen 17965
mp 17862 17863 17966
intro 17967
dne 17968
intro 17969
mp 1738 17970 17800
intro 17971
mp 1828 17972 17808
intro 17973
mp 1831 17974 17816
intro 17975
mp 1318 17976 17821
intro 17977
mp 1834 17978 3177
mp 17855 3177 17979
intro 17980
gen 17981
mp 1836 3177 17982
intro 17983
dne 17984
mp 7464 3177 17985
intro 17986
gen 17987
mp 1839 3177 17988
intro 17989
dne 17990
intro 17991
intro 17992
gen 17993
gen 17994
gen 17995
mp 1884 17843 17996
intro 17997
* 394 1604
s 17999
= 7 18000
imp 18001 89
all 18002
imp 18003 89
* 1 18000
+ 18005 5
= 1749 18006
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 18004 18011
imp 18012 89
imp 18013 89
all 18014
imp 1791 89
all 18016
imp 18017 89
= 2363 1330
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
imp 1328 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
all 18028
spec 1450 1009 3177
spec 18029 764 18030
spec 18018 5 18031
= 184 18000
imp 18033 89
all 18034
imp 18035 89
+ 18005 17
= 1749 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18036 18042
imp 18043 89
* 434 1749
s 18045
= 7 18046
imp 18047 89
all 18048
imp 18049 89
* 1 18046
+ 18051 5
= 1782 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18050 18057
imp 18058 89
* 434 1009
s 18060
= 184 18061
imp 18062 89
all 18063
imp 18064 89
* 1 18061
+ 18066 17
= 1604 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 18065 18072
imp 18073 89
= 7 18061
imp 18075 89
all 18076
imp 18077 89
+ 18066 5
= 1604 18079
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18078 18084
imp 18085 89
imp 18086 119
imp 18074 18087
s 8446
= 184 18089
imp 18090 89
all 18091
imp 18092 89
* 1 18089
+ 18094 17
= 1749 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18093 18100
imp 18101 89
= 7 18089
imp 18103 89
all 18104
imp 18105 89
+ 18094 5
= 1749 18107
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 18106 18112
imp 18113 89
imp 18114 119
imp 18102 18115
all 18116
* 394 1749
s 18118
= 184 18119
imp 18120 89
all 18121
imp 18122 89
* 1 18119
+ 18124 17
= 1782 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18123 18130
imp 18131 89
= 7 18119
imp 18133 89
all 18134
imp 18135 89
+ 18124 5
= 1782 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18136 18142
imp 18143 89
imp 18144 119
imp 18132 18145
all 18146
all 18147
= 2363 1556
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 1554 18153
imp 18154 89
= 2363 1677
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 1676 18160
imp 18161 89
imp 18162 119
imp 18155 18163
all 18164
all 18165
all 18166
spec 1690 764 3177
spec 18167 142 18168
spec 18148 17 18169
spec 18117 1 18170
spec 18088 5 18171
= 480 142
imp 18173 89
all 18174
imp 18175 89
= 435 764
imp 18177 89
all 18178
imp 18179 89
imp 18059 18086
imp 18180 18181
imp 1742 17300
all 18183
spec 18184 17 3177
spec 18182 1 18185
mp 18176 18186 3177
mp 18013 18187 3177
mp 16218 18172 18188
mp 16436 18189 3177
subst 18059 1 5 18190 3177
mp 18044 3177 18191
intro 18192
gen 18193
mp 18015 18032 18194
intro 18195
dne 18196
intro 18197
intro 18198
intro 18199
gen 18200
gen 18201
gen 18202
gen 18203
gen 18204
gen 18205
gen 18206
mp 1812 17998 18207
intro 18208
imp 1474 258
imp 302 18210
all 18211
+ 764 17
+ 18213 1
= 18214 5
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 18212 18219
imp 18220 89
imp 18221 89
imp 302 18222
imp 18223 89
imp 18224 89
all 18225
+ 8759 1
= 18227 5
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 1420 18232
imp 18233 89
imp 18234 89
imp 302 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
spec 1430 128 3177
spec 18240 5 18241
imp 1791 1337
imp 1965 18243
all 18244
all 18245
imp 18246 89
imp 2039 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 1758 1710
imp 1742 18256
all 18257
all 18258
imp 18259 89
all 18260
= 9411 5
imp 18262 89
all 18263
imp 18264 89
= 8 764
imp 18266 89
all 18267
imp 18268 89
imp 18269 258
imp 302 18270
all 18271
imp 1791 1710
imp 1965 18273
all 18274
all 18275
imp 18276 89
all 18277
imp 18278 89
imp 11880 18279
imp 18272 18280
imp 302 18281
= 16290 5
imp 18283 89
all 18284
imp 18285 89
imp 17299 1710
imp 983 18287
all 18288
all 18289
imp 18290 89
all 18291
imp 18292 89
imp 18286 18293
imp 1420 18294
imp 302 18295
all 18296
= 2523 1606
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 1603 18302
imp 18303 89
imp 18304 1710
imp 983 18305
all 18306
all 18307
imp 18308 89
all 18309
imp 18310 89
imp 16303 18311
imp 1420 18312
imp 302 18313
all 18314
all 18315
spec 1723 142 3177
spec 18316 127 18317
spec 18297 17 18318
spec 18282 1 18319
mp 302 18320 3177
mp 18212 18321 3177
= 9411 18213
imp 18323 89
all 18324
imp 18325 89
= 9423 8759
imp 18327 89
all 18328
imp 18329 89
imp 18231 11880
imp 18330 18331
= 16290 17
imp 18333 89
all 18334
imp 18335 89
imp 123 18286
imp 18336 18337
all 18338
spec 140 142 3177
spec 18339 9482 18340
spec 18332 1 18341
= 9482 9482
spec 18324 5 3177
refl 9482
law 18345
mp 18343 18344 18346
intro 18347
mp 18326 18342 18348
mp 18218 18349 3177
mp 18265 18322 18350
imp 17299 1337
imp 2522 18352
all 18353
all 18354
imp 18355 89
imp 3274 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
* 765 127
s 18365
= 435 18366
imp 18367 89
all 18368
imp 18369 89
* 1 18366
+ 18371 142
= 5 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18370 18377
imp 18378 89
= 142 16886
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 16884 18384
imp 18385 89
= 127 16886
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 16884 18391
imp 18392 89
imp 18386 18393
imp 1965 18394
all 18395
all 18396
imp 18397 89
imp 18379 18398
imp 18399 89
imp 18400 89
all 18401
imp 18269 510
imp 302 18403
all 18404
= 8 1009
imp 18406 89
all 18407
imp 18408 89
imp 18409 1587
imp 302 18410
all 18411
* 1844 142
s 18413
= 184 18414
imp 18415 89
all 18416
imp 18417 89
* 1 18414
+ 18419 17
= 5 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18418 18425
imp 18426 89
= 764 1606
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 1603 18432
imp 18433 89
imp 18434 1620
imp 2522 18435
all 18436
all 18437
imp 18438 89
imp 18427 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 1417 18444
imp 18412 18445
imp 597 18446
imp 1417 1478
imp 302 18448
all 18449
= 5 16429
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 16428 18455
imp 18456 89
= 1009 1751
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 1748 18462
imp 18463 89
= 127 1751
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 1748 18469
imp 18470 89
imp 18464 18471
imp 983 18472
all 18473
all 18474
imp 18475 89
imp 18457 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 1474 18481
imp 18450 18482
imp 1470 18483
all 18484
spec 1636 1 3177
spec 1635 5 18486
spec 18485 127 18487
spec 18447 17 18488
mp 443 18489 3177
mp 18405 18490 3177
= 18227 17
imp 18492 89
all 18493
imp 18494 89
= 128 8759
imp 18496 89
all 18497
imp 18498 89
= 143 8762
imp 18500 89
all 18501
imp 18502 89
+ 8762 1
= 18504 5
imp 18505 89
all 18506
imp 18507 89
imp 18508 1695
imp 18503 18509
= 9411 17
imp 18511 89
all 18512
imp 18513 89
imp 123 18265
imp 18514 18515
all 18516
spec 140 17 3177
spec 18517 18213 18518
spec 18510 5 18519
+ 17 764
= 18521 18213
spec 18497 764 3177
spec 7897 764 7898
mp 18522 18523 18524
intro 18525
mp 18499 18520 18526
mp 18495 18527 3177
mp 132 18491 18528
imp 17322 1337
imp 3290 18530
all 18531
all 18532
imp 18533 89
imp 6221 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
spec 18540 1 3177
imp 1791 18393
imp 1965 18544
all 18545
all 18546
imp 18547 89
imp 18379 18548
imp 18549 89
spec 18359 17 3177
mp 18379 3177 3177
= 764 17201
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 17199 18557
imp 18558 89
= 142 17201
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 17199 18564
imp 18565 89
imp 18559 18566
imp 16298 18567
= 764 1751
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 1748 18573
imp 18574 89
imp 18464 18575
imp 3290 18576
all 18577
spec 18578 5 3177
spec 18568 1 18579
mp 1965 18580 3177
* 394 1782
s 18582
= 7 18583
imp 18584 89
all 18585
imp 18586 89
* 1 18583
+ 18588 5
= 2363 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18587 18594
imp 18595 89
imp 18596 18559
imp 16298 18597
imp 17322 18464
imp 3290 18599
all 18600
spec 18601 5 3177
spec 18598 1 18602
mp 1965 18603 3177
mp 1791 18604 3177
mp 18386 18581 18605
intro 18606
intro 18607
gen 18608
gen 18609
mp 18547 18552 18610
intro 18611
mp 18550 18551 18612
intro 18613
mp 18361 18543 18614
intro 18615
intro 18616
mp 18397 3177 3177
intro 18618
intro 18619
mp 18399 3177 18620
intro 18621
dne 18622
mp 18397 18617 18623
intro 18624
intro 18552
intro 18626
mp 18399 3177 18627
intro 18628
dne 18629
mp 18379 18625 18630
intro 18631
mp 18400 18632 3177
mp 18542 3177 18633
intro 18634
gen 18635
mp 18402 18529 18636
intro 18637
dne 18638
mp 18364 3177 18639
intro 18640
gen 18641
mp 18261 18351 18642
intro 18643
dne 18644
intro 18645
mp 18218 3177 3177
intro 18647
intro 18648
mp 18220 3177 18649
intro 18650
dne 18651
mp 18218 18646 18652
intro 18653
mp 18212 3177 3177
intro 18655
intro 18656
mp 18220 3177 18657
intro 18658
dne 18659
mp 18212 18654 18660
intro 18661
mp 18221 3177 3177
intro 18663
intro 18664
mp 18223 3177 18665
intro 18666
dne 18667
mp 18221 18662 18668
intro 18669
mp 302 3177 3177
intro 18671
intro 18672
mp 18223 3177 18673
intro 18674
dne 18675
mp 302 18670 18676
intro 18677
mp 18224 18678 3177
mp 18255 3177 18679
intro 18680
gen 18681
mp 18226 18242 18682
intro 18683
dne 18684
gen 18685
gen 18686
gen 18687
gen 18688
mp 1775 18209 18689
intro 18690
imp 1758 18393
imp 2192 18692
all 18693
all 18694
imp 18695 89
all 18696
imp 18697 89
imp 1417 18698
all 18699
spec 18699 5 3177
mp 14476 18701 14502
intro 18702
= 184 434
imp 18704 89
all 18705
imp 18706 89
imp 18707 18692
all 18708
all 18709
imp 18710 89
all 18711
imp 18712 89
imp 577 18713
imp 18699 18714
all 18715
= 2 17
imp 18717 89
all 18718
imp 18719 89
imp 1322 1711
all 18721
all 18722
imp 18723 89
all 18724
imp 18725 89
imp 18720 18726
ind 18699
= 0 1330
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 1328 18733
imp 18734 89
imp 16893 18735
imp 1322 18736
all 18737
all 18738
spec 18724 0 3177
= 184 17
imp 18741 89
all 18742
imp 18743 89
spec 196 5 3177
= 480 0
imp 18746 89
all 18747
imp 18748 89
imp 112 5210
imp 18749 18750
spec 16316 0 16317
spec 18751 5 18752
mp 1322 18753 3177
spec 112 5 3177
mp 18720 18754 18755
mp 18744 18745 18756
intro 18757
dne 18758
intro 18759
intro 18760
gen 18761
gen 18762
mp 18739 18740 18763
intro 18764
intro 18765
mp 18727 18728 18766
mp 1417 3177 3177
= 184 765
imp 18769 89
all 18770
imp 18771 89
imp 1791 1620
imp 18772 18773
all 18774
all 18775
imp 18776 89
all 18777
imp 18778 89
imp 17208 89
all 18780
imp 1758 89
all 18782
imp 18783 89
= 1782 1330
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 1328 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
all 18794
spec 1450 764 3177
spec 18795 142 18796
spec 18784 5 18797
imp 17299 18471
imp 1848 18799
all 18800
all 18801
imp 18802 89
all 18803
imp 18804 89
= 184 8570
imp 18806 89
all 18807
imp 18808 89
* 1 8570
+ 18810 17
= 5 18811
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 18809 18816
imp 18817 89
imp 18575 18471
imp 1742 18819
all 18820
all 18821
imp 18822 89
imp 18818 18823
imp 18824 89
imp 18825 89
all 18826
imp 18269 1341
imp 302 18828
all 18829
* 765 1009
s 18831
= 184 18832
imp 18833 89
all 18834
imp 18835 89
* 1 18832
+ 18837 17
= 5 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18836 18843
imp 18844 89
= 1009 1784
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 1781 18850
imp 18851 89
= 127 1784
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 1781 18857
imp 18858 89
imp 18852 18859
imp 1965 18860
all 18861
all 18862
imp 18863 89
imp 18845 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18269 18869
imp 18830 18870
imp 979 18871
imp 1417 1922
imp 302 18873
all 18874
= 5 18037
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
imp 18036 18880
imp 18881 89
= 1604 17292
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 17290 18887
imp 18888 89
= 127 17292
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 17290 18894
imp 18895 89
imp 18889 18896
imp 983 18897
all 18898
all 18899
imp 18900 89
imp 18882 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18409 18906
imp 18875 18907
imp 5386 18908
all 18909
= 1749 1606
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 1603 18915
imp 18916 89
imp 18917 1620
imp 983 18918
all 18919
all 18920
imp 18921 89
imp 1597 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 1417 18927
imp 1590 18928
imp 597 18929
all 18930
all 18931
spec 1636 5 3177
spec 18932 127 18933
spec 18910 17 18934
spec 18872 1 18935
mp 1470 18936 3177
= 8 1604
imp 18938 89
all 18939
imp 18940 89
imp 18941 1341
imp 302 18942
spec 18943 1 3177
mp 302 18944 3177
= 143 1009
imp 18946 89
all 18947
imp 18948 89
imp 18265 123
imp 14578 18950
spec 140 1 3177
spec 139 127 18952
spec 18951 764 18953
mp 1474 18954 3177
mp 18949 18955 3177
mp 18409 18945 18956
intro 18957
intro 18958
gen 18959
mp 1481 18937 18960
= 16290 142
imp 18962 89
all 18963
imp 18964 89
imp 16303 123
imp 17461 18966
spec 139 1009 18952
spec 18967 127 18968
* 434 1604
s 18970
= 7 18971
imp 18972 89
all 18973
imp 18974 89
* 1 18971
+ 18976 5
= 1749 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18975 18982
imp 18983 89
= 8 1749
imp 18985 89
all 18986
imp 18987 89
imp 18984 18988
= 8 1782
imp 18990 89
all 18991
imp 18992 89
imp 1791 18993
all 18994
= 8 2363
imp 18996 89
all 18997
imp 18998 89
imp 18025 18999
all 19000
all 19001
spec 1641 1009 3177
spec 19002 764 19003
spec 18995 17 19004
spec 18989 1 19005
mp 17208 19006 3177
mp 18941 18969 19007
mp 18965 19008 3177
mp 1474 18961 19009
imp 17322 18859
imp 2062 19011
all 19012
all 19013
imp 19014 89
all 19015
imp 19016 89
spec 19015 1 3177
= 5 764
imp 19019 89
= 480 1604
imp 19021 89
all 19022
imp 19023 89
= 1009 18137
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
imp 18136 19029
imp 19030 89
= 142 18137
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 18136 19036
imp 19037 89
imp 19031 19038
imp 19024 19039
= 764 17292
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 17290 19045
imp 19046 89
imp 18889 19047
imp 2522 19048
all 19049
spec 19050 5 3177
spec 19040 1 19051
mp 1742 19052 3177
* 394 2363
s 19054
= 7 19055
imp 19056 89
all 19057
imp 19058 89
* 1 19055
+ 19060 5
= 2523 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 19059 19066
imp 19067 89
imp 19068 19031
imp 19024 19069
imp 17346 18889
imp 2522 19071
all 19072
spec 19073 5 3177
spec 19070 1 19074
mp 1742 19075 3177
mp 17299 19076 3177
mp 18575 19053 19077
intro 19078
spec 17463 764 17464
spec 7131 764 7132
mp 1848 19081 3177
mp 14583 19080 19082
mp 19020 19083 3177
mp 1742 19079 19084
mp 18471 3177 19085
intro 19086
* 6 1749
s 19088
= 184 19089
imp 19090 89
all 19091
imp 19092 89
* 1 19089
+ 19094 17
= 142 19095
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
imp 19093 19100
imp 19101 89
subst 515 5 764 3177 4824
* 1844 1782
s 19104
= 7 19105
imp 19106 89
all 19107
imp 19108 89
* 1 19105
+ 19110 5
= 2363 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19109 19116
imp 19117 89
* 2058 1749
s 19119
= 7 19120
imp 19121 89
all 19122
imp 19123 89
* 1 19120
+ 19125 5
= 142 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 19124 19131
imp 19132 89
= 435 19105
imp 19134 89
all 19135
imp 19136 89
+ 19110 142
= 2363 19138
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 19137 19143
imp 19144 89
* 2058 2363
s 19146
= 3262 19147
imp 19148 89
all 19149
imp 19150 89
* 1 19147
+ 19152 764
= 2523 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
imp 19151 19158
imp 19159 89
= 7 19147
imp 19161 89
all 19162
imp 19163 89
+ 19152 5
= 2523 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19164 19170
imp 19171 89
imp 19172 5145
imp 19160 19173
* 2626 2523
s 19175
= 184 19176
imp 19177 89
all 19178
imp 19179 89
* 1 19176
+ 19181 17
= 5018 19182
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
imp 19180 19187
imp 19188 89
= 7 19176
imp 19190 89
all 19191
imp 19192 89
+ 19181 5
= 5018 19194
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
imp 19193 19199
imp 19200 89
imp 19201 119
imp 19189 19202
all 19203
* 394 5018
s 19205
= 184 19206
imp 19207 89
all 19208
imp 19209 89
* 1 19206
+ 19211 17
= 5501 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19210 19217
imp 19218 89
= 7 19206
imp 19220 89
all 19221
imp 19222 89
+ 19211 5
= 5501 19224
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 19223 19229
imp 19230 89
imp 19231 119
imp 19219 19232
all 19233
all 19234
= 5584 1556
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
imp 1554 19240
imp 19241 89
= 5584 1677
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 1676 19247
imp 19248 89
imp 19249 119
imp 19242 19250
all 19251
all 19252
all 19253
spec 1690 1782 3177
spec 19254 1749 19255
spec 19235 764 19256
spec 19204 127 19257
spec 19174 1 19258
mp 19145 19259 3177
mp 19118 19260 3177
subst 19133 127 1 19261 3177
intro 19262
* 6 2363
s 19264
= 184 19265
imp 19266 89
all 19267
imp 19268 89
* 1 19265
+ 19270 17
= 2523 19271
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
imp 19269 19276
imp 19277 89
subst 5398 764 5 19103 5413
subst 19278 5 764 19279 3177
mp 19118 19263 19280
subst 19102 764 5 19103 19281
mp 18471 3177 19282
intro 19283
mp 19020 19087 19284
intro 19285
dne 19286
intro 19287
intro 19288
gen 19289
gen 19290
mp 18802 19018 19291
intro 19292
intro 19293
mp 18822 3177 3177
intro 19295
intro 19296
mp 18824 3177 19297
intro 19298
dne 19299
mp 18822 19294 19300
intro 19301
mp 18818 3177 3177
intro 19303
intro 19304
mp 18824 3177 19305
intro 19306
dne 19307
mp 18818 19302 19308
intro 19309
mp 18825 19310 3177
mp 19017 3177 19311
intro 19312
gen 19313
mp 18827 19010 19314
intro 19315
dne 19316
mp 18805 3177 19317
intro 19318
gen 19319
mp 18781 18798 19320
intro 19321
dne 19322
mp 18779 3177 19323
intro 19324
gen 19325
mp 18697 18768 19326
intro 19327
dne 19328
intro 19329
= 25 183
imp 19331 89
all 19332
imp 19333 89
imp 201 123
imp 19334 19335
spec 139 208 18952
spec 19336 17 19337
mp 117 19338 11992
mp 577 19339 3177
mp 1417 19330 19340
intro 19341
intro 19342
gen 19343
mp 18716 18767 19344
mp 18700 18703 19345
intro 19346
intro 19347
intro 19348
gen 19349
gen 19350
gen 19351
gen 19352
mp 1724 18691 19353
intro 19354
+ 1564 5
= 19356 764
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 1676 19361
imp 19362 89
+ 1564 17
= 19364 764
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 1554 19369
imp 19370 89
= 480 8570
imp 19372 89
all 19373
imp 19374 89
* 8570 1
+ 19376 127
= 19377 1009
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
imp 19375 19382
imp 19383 89
= 7 8570
imp 19385 89
all 19386
imp 19387 89
+ 19376 5
= 19389 1009
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
imp 19388 19394
imp 19395 89
imp 19396 805
imp 19384 19397
* 18832 1
+ 19399 17
= 19400 1604
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
imp 18836 19405
imp 19406 89
= 7 18832
imp 19408 89
all 19409
imp 19410 89
+ 19399 5
= 19412 1604
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
imp 19411 19417
imp 19418 89
imp 19419 119
imp 19407 19420
all 19421
= 1647 1749
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 1646 19427
imp 19428 89
= 561 1749
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 559 19434
imp 19435 89
imp 19436 119
imp 19429 19437
all 19438
all 19439
spec 1666 142 3177
spec 19440 1323 19441
spec 19422 5 19442
spec 19398 1 19443
+ 18810 5
= 1009 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
imp 19388 19450
imp 19451 89
imp 19452 19396
* 1599 1
+ 19454 5
= 19455 1604
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
imp 1603 19460
imp 19461 89
imp 1613 19462
all 19463
= 1749 1330
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
imp 1328 19469
imp 19470 89
= 1433 1749
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 1328 19476
imp 19477 89
imp 19471 19478
all 19479
all 19480
spec 1671 142 3177
spec 19481 127 19482
spec 19464 17 19483
spec 19453 5 19484
mp 1563 19485 3177
mp 19371 19444 19486
spec 19453 1 19484
mp 1684 19488 3177
mp 19363 19487 19489
intro 19490
intro 19491
gen 19492
gen 19493
gen 19494
gen 19495
gen 19496
mp 1691 19355 19497
intro 19498
mp 1328 3177 3177
intro 19500
intro 19501
mp 1336 3177 19502
intro 19503
dne 19504
mp 1328 3177 19505
mp 1334 3177 3177
intro 19507
intro 19508
mp 1336 3177 19509
intro 19510
dne 19511
spec 19366 1 3177
* 1522 5
+ 19514 17
= 19515 1
subst 3667 142 1330 3177 7888
= 19515 42
= 1564 1555
spec 66 1324 3177
spec 19519 1 19520
refl 1433
law 19522
subst 19518 1432 1329 19521 19523
subst 19516 1330 142 19517 19524
mp 1434 19513 19525
intro 19526
mp 19368 3177 19527
intro 19528
gen 19529
mp 1333 19512 19530
intro 19531
dne 19532
mp 1437 19506 19533
intro 19534
intro 19535
gen 19536
gen 19537
gen 19538
gen 19539
mp 1672 19499 19540
intro 19541
imp 775 89
all 19543
+ 770 17
= 771 19545
= 9724 7896
= 142 127
imp 19547 19548
= 9412 13
= 764 5
imp 19550 19551
all 19552
spec 46 127 3177
spec 19553 17 19554
spec 19549 770 19555
+ 16043 142
= 19557 1
= 1009 1
* 765 1
+ 19560 127
+ 16043 127
= 19561 19562
= 480 765
imp 19564 89
all 19565
imp 19566 89
= 435 1844
imp 19568 89
all 19569
imp 19570 89
+ 1982 127
= 19572 1009
+ 19560 142
= 19574 1009
imp 19575 219
imp 19573 19576
imp 19571 19577
= 3262 2058
imp 19579 89
all 19580
imp 19581 89
+ 2541 142
= 19583 1604
* 1844 1
+ 19585 764
= 19586 1604
imp 19587 219
imp 19584 19588
imp 19582 19589
all 19590
= 4937 2626
imp 19592 89
all 19593
imp 19594 89
+ 3294 764
= 19596 1749
* 2058 1
+ 19598 17
= 19599 1749
imp 19600 219
imp 19597 19601
imp 19595 19602
all 19603
all 19604
= 435 5035
imp 19606 89
all 19607
imp 19608 89
+ 3343 127
= 19610 1782
* 2626 1
+ 19612 17
= 19613 1782
imp 19614 219
imp 19611 19615
imp 19609 19616
all 19617
all 19618
all 19619
= 771 2363
= 774 2363
imp 19622 219
imp 19621 19623
imp 769 19624
all 19625
all 19626
all 19627
all 19628
spec 783 764 3177
spec 19629 142 19630
spec 19620 17 19631
spec 19605 127 19632
spec 19591 1 19633
spec 19578 5 19634
mp 19567 19635 3177
mp 775 19636 3177
mp 772 19637 3177
mp 123 4808 19638
= 3262 1844
imp 19640 89
all 19641
imp 19642 89
= 19557 1009
= 19561 1009
imp 19645 1417
imp 19644 19646
imp 19643 19647
= 4937 2058
imp 19649 89
all 19650
imp 19651 89
+ 2541 764
= 19653 1604
+ 19585 142
= 19655 1604
imp 19656 219
imp 19654 19657
imp 19652 19658
all 19659
= 6234 2626
imp 19661 89
all 19662
imp 19663 89
+ 3294 1009
= 19665 1749
imp 19666 19601
imp 19664 19667
all 19668
all 19669
spec 19620 127 19631
spec 19670 17 19671
spec 19660 5 19672
spec 19648 1 19673
mp 769 19674 3177
mp 772 19675 3177
mp 775 19676 3177
mp 219 19639 19677
subst 515 5 1 19678 4824
subst 261 1 5 19679 4786
refl 19545
law 19681
subst 19563 5 1 19680 19682
= 1 19572
refl 774
law 19685
subst 19684 774 764 3177 19686
subst 19559 774 19545 19683 19687
subst 19558 764 19545 19688 3177
mp 19546 19556 19689
mp 15897 3177 19690
intro 19691
gen 19692
mp 19544 3177 19693
intro 19694
dne 19695
mp 37 3177 19696
intro 19697
gen 19698
mp 1650 3177 19699
intro 19700
dne 19701
intro 19702
mp 1658 3177 3177
intro 19704
intro 19705
mp 1660 3177 19706
intro 19707
dne 19708
mp 1658 19703 19709
intro 19710
mp 559 3177 3177
intro 19712
intro 19713
mp 1660 3177 19714
intro 19715
dne 19716
mp 559 19711 19717
intro 19718
mp 1661 19719 3177
intro 19720
mp 1651 3177 3177
intro 19722
intro 19723
mp 1653 3177 19724
intro 19725
dne 19726
mp 1651 19721 19727
intro 19728
mp 1646 3177 3177
intro 19730
intro 19731
mp 1653 3177 19732
intro 19733
dne 19734
mp 1646 19729 19735
intro 19736
mp 1654 19737 3177
intro 19738
intro 19739
gen 19740
gen 19741
gen 19742
gen 19743
mp 1667 19542 19744
intro 19745
+ 5 1329
= 19747 142
spec 14576 1329 3177
* 5 1522
+ 17 19750
= 19751 1
spec 7917 1329 7918
subst 19752 1330 142 19517 19753
mp 19748 19749 19754
intro 19755
mp 14578 3177 19756
intro 19757
gen 19758
mp 1333 19512 19759
intro 19760
dne 19761
intro 19762
gen 19763
gen 19764
gen 19765
gen 19766
mp 1642 19746 19767
intro 19768
* 6 764
s 19770
* 19771 1
* 8570 17
s 19773
= 19772 19774
imp 19775 89
all 19776
imp 19777 89
imp 601 19778
all 19779
imp 19780 89
all 19781
imp 219 1478
imp 302 19783
all 19784
* 6 1009
s 19786
* 19787 1
* 17195 17
s 19789
= 19788 19790
imp 19791 89
all 19792
imp 19793 89
imp 577 19794
all 19795
imp 19796 89
all 19797
imp 19798 89
imp 19785 19799
imp 1470 19800
spec 1536 17 3177
spec 19801 5 19802
mp 597 19803 3177
mp 1590 19804 3177
+ 18810 127
= 5 19806
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
imp 19375 19811
imp 19812 89
imp 1758 18471
imp 1742 19814
all 19815
all 19816
imp 19817 89
imp 19813 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
s 19514
* 1521 764
+ 19825 17
* 19824 19826
+ 764 19827
= 19828 1556
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 1554 19833
imp 19834 89
* 18832 127
s 19836
* 18831 1604
+ 19838 142
* 19837 19839
+ 1604 19840
= 19841 1606
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
imp 1603 19846
imp 19847 89
imp 1613 19848
imp 983 19849
all 19850
all 19851
imp 19852 89
imp 19835 19853
imp 19854 89
s 1432
* 1323 142
+ 19857 5
* 19856 19858
+ 142 19859
spec 19821 19860 3177
= 25 1521
imp 19862 89
all 19863
imp 19864 89
imp 136 7130
spec 190 5 3177
spec 19866 1323 19867
= 143 1521
imp 19869 89
all 19870
imp 19871 89
= 128 764
imp 19873 89
all 19874
imp 19875 89
imp 18265 136
imp 19876 19877
= 143 17
imp 19879 89
all 19880
imp 19881 89
imp 123 1695
imp 19882 19883
all 19884
spec 140 5 3177
spec 19885 127 19886
spec 19878 1323 19887
mp 14496 19888 3177
+ 17080 1
= 19890 1521
imp 19891 89
all 19892
imp 19893 89
= 143 17080
imp 19895 89
all 19896
imp 19897 89
* 51 764
= 9411 19899
imp 19900 89
all 19901
imp 19902 89
+ 19899 1
= 19904 5
imp 19905 89
all 19906
imp 19907 89
imp 19908 18265
imp 19903 19909
= 9423 17
imp 19911 89
all 19912
imp 19913 89
imp 123 11880
imp 19914 19915
all 19916
spec 140 127 3177
spec 19917 7901 19918
spec 19910 1323 19919
= 127 7901
imp 5145 18265
spec 125 127 3177
spec 19922 7901 19923
= 1 17080
spec 56 127 3177
refl 7901
law 19927
subst 19925 7901 127 19926 19928
mp 19921 19924 19929
mp 19898 19920 19930
= 143 142
imp 19932 89
all 19933
imp 19934 89
= 298 394
imp 19936 89
all 19937
imp 19938 89
= 298 434
imp 19940 89
all 19941
imp 19942 89
= 19904 770
imp 19944 89
all 19945
imp 19946 89
imp 18265 19947
imp 19943 19948
= 298 765
imp 19950 89
all 19951
imp 19952 89
+ 7084 1
= 19954 1982
imp 19955 89
all 19956
imp 19957 89
imp 123 19958
imp 19953 19959
all 19960
= 19954 163
imp 19962 89
all 19963
imp 19964 89
imp 123 19965
imp 597 19966
all 19967
all 19968
spec 172 51 3177
spec 19969 183 19970
spec 19961 127 19971
spec 19949 127 19972
spec 554 17 3177
mp 19939 19973 19974
spec 107 127 3177
mp 19935 19975 19976
mp 19894 19931 19977
mp 19872 19889 19978
mp 19865 19868 19979
mp 1554 3177 19980
* 1 19858
+ 19982 142
* 19983 1324
+ 19984 5
= 19860 19985
spec 19830 19983 3177
s 1564
* 19988 19826
+ 764 19989
* 1 19826
+ 19991 764
* 19992 1522
+ 19993 17
= 19990 19994
s 19376
* 8569 1009
+ 19997 5
* 19996 19998
+ 1009 19999
* 1 19998
+ 20001 1009
* 20002 8570
+ 20003 5
= 20000 20004
all 20005
s 19399
* 18831 17
+ 20008 5
* 20007 20009
+ 17 20010
* 1 20009
+ 20012 17
* 20013 18832
+ 20014 5
= 20011 20015
all 20016
all 20017
spec 1549 1323 3177
spec 20018 142 20019
spec 20006 5 20020
spec 19995 1 20021
mp 19986 19987 20022
intro 20023
mp 19832 19981 20024
intro 20025
mp 19835 3177 20026
= 19454 19840
imp 20028 89
all 20029
imp 20030 89
* 18000 1
= 20032 5
imp 20033 89
all 20034
imp 20035 89
+ 1749 5
= 20037 18037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 18036 20042
imp 20043 89
imp 20036 20044
imp 18044 20045
+ 19997 127
* 19774 20047
= 184 18046
imp 20049 89
all 20050
imp 20051 89
+ 18051 17
= 1782 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
* 18046 1
= 20061 5
imp 20062 89
all 20063
imp 20064 89
+ 1782 5
= 20066 20053
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20052 20071
imp 20072 89
imp 20065 20073
imp 20060 20074
all 20075
= 184 18583
imp 20077 89
all 20078
imp 20079 89
+ 18588 17
= 2363 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20080 20086
imp 20087 89
* 18583 1
= 20089 5
imp 20090 89
all 20091
imp 20092 89
+ 2363 5
= 20094 20081
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20080 20099
imp 20100 89
imp 20093 20101
imp 20088 20102
all 20103
all 20104
= 2523 1556
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 1554 20110
imp 20111 89
+ 2523 5
= 20113 1556
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 1554 20118
imp 20119 89
imp 1568 20120
imp 20112 20121
all 20122
all 20123
all 20124
spec 1582 1009 3177
spec 20125 764 20126
spec 20105 5 20127
spec 20076 1 20128
spec 20046 20048 20129
mp 1613 20130 3177
= 19454 19837
imp 20132 89
all 20133
imp 20134 89
* 1844 1604
s 20136
* 20137 142
s 20138
= 20032 20139
imp 20140 89
all 20141
imp 20142 89
* 20139 5
= 20032 20144
imp 20145 89
all 20146
imp 20147 89
imp 20143 20148
= 20061 17
imp 20150 89
all 20151
imp 20152 89
= 20061 69
imp 20154 89
all 20155
imp 20156 89
imp 20153 20157
all 20158
spec 1412 19771 3177
spec 20159 19774 20160
spec 20149 20047 20161
* 6 1604
s 20163
* 20164 1
= 20165 20139
imp 20166 89
all 20167
imp 20168 89
imp 10705 20169
spec 20170 5 3177
mp 983 20171 3177
mp 20135 20162 20172
mp 20031 20131 20173
intro 20174
intro 20175
gen 20176
gen 20177
mp 19852 20027 20178
intro 20179
mp 19855 19861 20180
intro 20181
mp 19823 3177 20182
intro 20183
gen 20184
mp 19782 19805 20185
intro 20186
dne 20187
intro 20188
intro 20189
intro 20190
gen 20191
gen 20192
gen 20193
gen 20194
mp 1637 19769 20195
intro 20196
mp 1554 3177 3177
intro 20198
intro 20199
mp 1562 3177 20200
intro 20201
dne 20202
mp 1554 3177 20203
mp 1560 3177 3177
intro 20205
intro 20206
mp 1562 3177 20207
intro 20208
dne 20209
+ 1009 17
= 20211 19806
imp 20212 89
all 20213
imp 20214 89
= 19376 17
imp 20216 89
all 20217
+ 18837 142
= 9176 20219
imp 20220 89
all 20221
imp 20222 89
* 8 8570
+ 20224 127
= 20211 20225
spec 20221 8 3177
* 18 18832
+ 20228 142
= 7896 20229
* 5 8570
+ 20231 127
subst 5754 1009 20232 3177 6034
* 17 18832
+ 20234 142
+ 20235 1
= 20236 20229
* 18832 5
= 1 20238
refl 19376
law 20240
subst 20239 19376 17 3177 20241
subst 630 17 19376 20242 10264
+ 20235 20238
= 20244 1
* 1 5520
* 5 5520
* 5 764
+ 20248 127
+ 20247 20249
+ 5 20250
+ 5146 20251
+ 20246 20252
+ 1 20253
= 1 20229
= 20229 1
+ 20247 20248
+ 5 20257
+ 5146 20258
+ 20246 20259
+ 1 20260
+ 20261 127
* 5 6065
* 17 6065
+ 20264 15305
+ 17 20265
+ 15428 20266
+ 20263 20267
+ 5 20268
+ 20269 142
= 20270 1
+ 20260 127
+ 1 20272
+ 20268 142
+ 5 20274
= 20275 8
= 20274 1
+ 20259 127
+ 20246 20278
+ 20267 142
+ 20263 20280
+ 20263 1
= 20281 20282
= 20280 1
+ 20258 127
+ 5146 20285
+ 20266 142
+ 15428 20287
+ 15428 1
= 20288 20289
= 20287 1
+ 20257 127
+ 5 20292
+ 20265 142
+ 17 20294
= 20295 25
+ 20265 1
+ 15305 1
+ 20264 20298
= 20297 20299
* 127 6130
+ 20301 5
+ 20302 1
+ 20301 8
= 20303 20304
all 20305
spec 23 20247 3177
spec 20306 20248 20307
spec 20300 127 20308
refl 20293
law 20310
subst 20296 20292 20250 20309 20311
+ 20266 1
+ 17 20297
= 20313 20314
= 174 10402
all 20316
spec 23 5 3177
spec 20317 20257 20318
spec 20315 127 20319
subst 20291 20293 20251 20312 20320
refl 20286
law 20322
subst 20290 20285 20251 20321 20323
+ 20267 1
+ 15428 20313
= 20325 20326
+ 15430 5
+ 20328 1
+ 15430 8
= 20329 20330
all 20331
spec 23 5146 3177
spec 20332 20258 20333
spec 20327 127 20334
subst 20284 20286 20252 20324 20335
refl 20279
law 20337
subst 20283 20278 20252 20336 20338
+ 20268 1
+ 20263 20325
= 20340 20341
* 17 6130
+ 20343 5
+ 20344 1
+ 20343 8
= 20345 20346
all 20347
spec 23 20246 3177
spec 20348 20259 20349
spec 20342 127 20350
subst 20277 20279 20253 20339 20351
refl 20273
law 20353
subst 20276 20272 20253 20352 20354
+ 20269 1
+ 5 20340
= 20356 20357
spec 22 20260 9767
spec 20358 127 20359
subst 20271 20273 20254 20355 20360
= 20229 9724
= 20228 1
+ 5520 764
+ 51 20364
* 13 20365
+ 6065 1009
+ 51 20367
* 8099 20368
= 20369 1
+ 20246 5146
+ 1 20371
+ 20372 20258
+ 20263 15428
+ 5 20374
+ 20375 20266
= 20376 1
+ 20371 20258
+ 1 20378
+ 20374 20266
+ 5 20380
= 20381 8
+ 20374 1
+ 20263 20289
= 20383 20384
spec 20348 5146 20349
spec 20385 20258 20386
refl 20379
law 20388
subst 20382 20378 20260 20387 20389
+ 20375 1
+ 5 20383
= 20391 20392
spec 22 20371 9767
spec 20393 20258 20394
subst 20377 20379 20261 20390 20395
* 1 20365
* 5 20365
+ 20397 20398
* 5 20368
* 17 20368
+ 20400 20401
= 20402 1
+ 20372 20398
+ 20375 20401
= 20405 20391
= 20401 1
* 5 20364
+ 3440 20408
* 17 20367
+ 13847 20410
= 20411 1
+ 5 20408
+ 17 20410
= 20414 25
+ 6065 1
* 17 20416
+ 20264 70
= 20417 20418
* 127 8
+ 163 330
= 20420 20421
all 20422
spec 74 5 3177
spec 20423 5520 20424
spec 20419 764 20425
refl 20413
law 20427
subst 20415 20408 20257 20426 20428
+ 1 20410
= 20411 20430
refl 20409
law 20432
subst 20431 3440 5 3441 20433
subst 20412 20413 20258 20429 20434
* 17 298
+ 13847 70
= 20436 20437
spec 20423 51 20424
spec 20438 20364 20439
subst 20407 20409 20258 20435 20440
refl 20404
law 20442
subst 20406 20398 20258 20441 20443
+ 1 20401
= 20402 20445
= 20400 1
* 1 20364
+ 52 20448
* 5 20367
+ 3440 20450
= 20451 1
+ 1 20448
+ 5 20450
= 20454 8
* 5 20416
+ 20263 59
= 20456 20457
spec 73 5520 10439
spec 20458 764 20459
refl 20453
law 20461
subst 20455 20448 20371 20460 20462
+ 1 20450
= 20451 20464
refl 20449
law 20466
subst 20465 52 1 3493 20467
subst 20452 20453 20372 20463 20468
spec 10438 20364 10440
subst 20447 20449 20372 20469 20470
refl 20399
law 20472
subst 20446 20397 20372 20471 20473
subst 20403 20404 20373 20444 20474
* 8099 1
+ 59 70
= 20476 20477
spec 80 1 3177
spec 79 5 20479
spec 20478 20365 20480
subst 20370 20399 20373 20475 20481
subst 20370 20373 20261 20396 20482
* 13 8570
* 8099 18832
= 20485 20476
= 18832 1
+ 20364 51
+ 20367 51
= 20489 1
+ 51 764
+ 5520 20491
+ 6065 298
+ 51 20416
= 20493 20494
+ 6130 8
+ 6130 1
+ 5 20497
= 20496 20498
all 20499
spec 34 5520 3177
spec 20500 51 20501
spec 20495 764 20502
+ 5520 9472
+ 1009 51
+ 6065 20505
= 20506 20416
+ 1 1009
= 9423 20508
spec 15 764 3177
spec 20509 51 20510
refl 20504
law 20512
subst 20507 9472 20491 20511 20513
+ 20367 1
+ 6065 9423
= 20515 20516
+ 6130 5
+ 20518 1
= 20519 20496
all 20520
spec 23 5520 3177
spec 20521 764 20522
spec 20517 51 20523
subst 20490 20504 20492 20514 20524
subst 20490 20492 20365 20503 20525
s 20364
= 1 20489
+ 20364 0
s 20529
+ 20367 0
s 20531
= 20532 208
add0 20364
law 20534
refl 20530
law 20536
subst 20533 20529 20364 20535 20537
addS 20364 0
law 20539
subst 20490 20530 20527 20538 20540
refl 20488
law 20542
subst 20528 20488 20527 20541 20543
= 18832 208
= 18831 1
* 9458 764
* 20491 1009
= 20548 1
+ 764 5520
spec 20509 5520 20510
+ 19899 5520
* 51 1009
+ 20553 6065
+ 1 6065
= 20554 20555
spec 56 764 3177
refl 20552
law 20558
subst 20556 19899 764 20557 20559
* 20491 1
+ 55 846
= 20561 20562
spec 4228 142 4229
spec 20563 764 20564
subst 20549 20552 20550 20560 20565
subst 20549 20550 20364 20551 20566
= 18831 6098
= 765 1
= 1 9472
= 9472 1
+ 142 0
s 20572
= 8928 208
add0 142
law 20575
refl 20573
law 20577
subst 20574 20572 142 20576 20578
addS 142 0
law 20580
subst 20571 20573 434 20579 20581
refl 9470
law 20583
subst 20570 9470 434 20582 20584
subst 20569 9470 9458 9475 20585
refl 8569
law 20587
subst 20568 434 9458 20586 20588
subst 20546 20547 20364 20567 20589
refl 8570
law 20591
subst 20545 8569 20364 20590 20592
subst 20487 20527 20488 20544 20593
subst 20487 20488 20365 20526 20594
refl 20484
law 20596
subst 20486 8570 20365 20595 20597
= 20228 18837
refl 20224
law 20600
subst 20599 8 13 10526 20601
subst 20363 20484 20366 20598 20602
subst 20363 20366 20261 20483 20603
refl 20225
law 20605
subst 20362 20224 20261 20604 20606
subst 20256 20262 20254 20361 20607
subst 20255 20225 20254 20608 20606
+ 20251 20372
+ 15305 142
+ 20264 20611
+ 17 20612
+ 20613 20375
= 20614 1
+ 5146 20250
+ 20246 20616
+ 1 20617
+ 5 20618
+ 15428 20612
+ 20263 20620
+ 5 20621
+ 17 20622
= 20623 1
+ 5 20617
+ 1 20625
+ 17 20621
+ 5 20627
= 20628 8
= 20627 1
+ 5 20616
+ 20246 20631
+ 17 20620
+ 20263 20633
= 20634 20282
+ 17 20289
+ 15428 25
= 20636 20637
spec 10405 5146 10406
spec 20638 20250 20639
refl 20632
law 20641
subst 20635 20631 20252 20640 20642
+ 17 20282
+ 20263 25
= 20644 20645
spec 10405 20246 10406
spec 20646 20616 20647
subst 20630 20632 20253 20643 20648
refl 20626
law 20650
subst 20629 20625 20253 20649 20651
spec 32 20617 10407
subst 20624 20626 20254 20652 20653
+ 20250 20372
+ 5 20655
+ 20612 20375
+ 17 20657
= 20658 25
= 20657 1
+ 5146 20249
+ 20246 20661
+ 1 20662
+ 20247 20663
+ 15428 20611
+ 20263 20665
+ 5 20666
+ 20264 20667
= 20668 1
+ 20247 20662
+ 1 20670
+ 20264 20666
+ 5 20672
= 20673 8
= 20672 1
+ 20247 20661
+ 20246 20676
+ 20264 20665
+ 20263 20678
= 20679 20282
+ 20264 20289
+ 20264 1
+ 15428 20682
= 20681 20683
+ 20301 1
+ 5 20685
= 20304 20686
all 20687
spec 34 20247 3177
spec 20688 5146 20689
spec 20684 20249 20690
refl 20677
law 20692
subst 20680 20676 20616 20691 20693
+ 20264 20282
+ 20263 20682
= 20695 20696
spec 20688 20246 20689
spec 20697 20661 20698
subst 20675 20677 20617 20694 20699
refl 20671
law 20701
subst 20674 20670 20617 20700 20702
+ 20264 8
+ 5 20682
= 20704 20705
spec 20688 1 20689
spec 20706 20662 20707
subst 20669 20671 20618 20703 20708
+ 20249 20372
+ 20247 20710
+ 20611 20375
+ 20264 20712
= 20713 20682
= 20712 1
+ 5146 127
+ 20246 20716
+ 1 20717
+ 20248 20718
+ 15428 142
+ 20263 20720
+ 5 20721
+ 15305 20722
= 20723 1
+ 20248 20717
+ 1 20725
+ 15305 20721
+ 5 20727
= 20728 8
= 20727 1
+ 20248 20716
+ 20246 20731
+ 15305 20720
+ 20263 20733
= 20734 20282
+ 15305 20289
+ 15428 20298
= 20736 20737
+ 4884 8
+ 4884 1
+ 5 20740
= 20739 20741
all 20742
spec 34 20248 3177
spec 20743 5146 20744
spec 20738 127 20745
refl 20732
law 20747
subst 20735 20731 20661 20746 20748
+ 15305 20282
+ 20263 20298
= 20750 20751
spec 20743 20246 20744
spec 20752 20716 20753
subst 20730 20732 20662 20749 20754
refl 20726
law 20756
subst 20729 20725 20662 20755 20757
+ 15305 8
+ 5 20298
= 20759 20760
spec 20743 1 20744
spec 20761 20717 20762
subst 20724 20726 20663 20758 20763
+ 127 20372
+ 20248 20765
+ 142 20375
+ 15305 20767
= 20768 20298
= 20767 1
+ 127 20371
+ 1 20771
+ 142 20374
+ 5 20773
= 20774 8
= 20773 1
+ 127 5146
+ 20246 20777
+ 142 15428
+ 20263 20779
= 20780 20282
spec 9725 5146 9726
refl 20778
law 20783
subst 20781 20777 20716 20782 20784
+ 142 20282
+ 20263 143
= 20786 20787
spec 9737 20246 9738
spec 20788 5146 20789
subst 20776 20778 20717 20785 20790
refl 20772
law 20792
subst 20775 20771 20717 20791 20793
spec 9737 1 9738
spec 9465 20371 20795
subst 20770 20772 20718 20794 20796
refl 20766
law 20798
subst 20769 20765 20718 20797 20799
+ 20611 1
+ 15305 143
= 20801 20802
+ 4884 5
+ 20804 1
= 20805 20739
all 20806
spec 23 20248 3177
spec 20807 127 20808
spec 20803 20372 20809
subst 20715 20766 20719 20800 20810
subst 20715 20719 20663 20764 20811
refl 20711
law 20813
subst 20714 20710 20663 20812 20814
+ 20612 1
+ 20264 20801
= 20816 20817
spec 20306 20249 20307
spec 20818 20372 20819
subst 20660 20711 20664 20815 20820
subst 20660 20664 20618 20709 20821
refl 20656
law 20823
subst 20659 20655 20618 20822 20824
+ 20613 1
+ 17 20816
= 20826 20827
spec 20317 20250 20318
spec 20828 20372 20829
subst 20615 20656 20619 20825 20830
subst 20615 20619 20254 20654 20831
+ 20251 19376
+ 20613 20238
= 20834 20826
= 20238 1
* 20365 1
* 20368 5
= 20838 1
* 20364 1
+ 55 20840
* 20367 5
+ 1304 20842
= 20843 1
+ 1 20840
+ 5 20842
= 20846 8
= 20842 1
+ 6818 846
* 6065 5
+ 20850 1010
= 20851 1
+ 20246 846
+ 20263 1010
= 20854 20282
refl 20853
law 20856
subst 20855 846 5146 6854 20857
+ 1 1010
= 20851 20859
= 20850 1
* 142 5146
* 764 15428
= 20863 1
* 5144 764
* 20248 1
* 5 846
= 20866 20867
spec 85 142 14395
spec 20868 764 20869
* 742 764
* 843 1009
= 20872 6098
refl 20871
law 20874
subst 20873 742 5144 5149 20875
= 1 20872
spec 6091 1 6092
spec 6784 764 20878
subst 20877 20871 20862 20879 20875
subst 20864 20871 20865 20876 20880
subst 20864 20865 20246 20870 20881
* 764 1010
= 20883 846
refl 6819
law 20885
subst 20884 846 5146 6854 20886
spec 6139 1 6140
subst 20861 6819 20862 20887 20888
subst 20861 20862 20246 20882 20889
refl 20849
law 20891
subst 20860 6818 20246 20890 20892
subst 20852 20853 20371 20858 20893
* 20367 1
+ 6137 1012
= 20895 20896
* 20518 1
+ 6169 59
= 20898 20899
all 20900
spec 80 5520 3177
spec 20901 764 20902
spec 20897 1 20903
subst 20848 20849 20371 20894 20904
refl 20845
law 20906
subst 20847 20840 20371 20905 20907
+ 1 20842
= 20843 20909
spec 56 1 3177
refl 20841
law 20912
subst 20910 55 1 20911 20913
subst 20844 20845 20372 20908 20914
* 20368 1
+ 55 20895
= 20916 20917
spec 4228 20364 4229
spec 20918 1 20919
subst 20839 20841 20372 20915 20920
= 20238 64
subst 20922 8570 20365 20595 20241
subst 20836 20837 20372 20921 20923
refl 20833
law 20925
subst 20835 19376 20372 20924 20926
+ 1 20238
= 20244 20928
= 20235 1
= 20235 9724
= 20234 1
= 20234 70
refl 20231
law 20934
subst 20933 8570 20365 20595 20935
subst 20932 20398 20258 20441 20936
refl 20232
law 20938
subst 20931 20231 20258 20937 20939
subst 20930 20285 20251 20321 20940
+ 20232 19376
refl 20942
law 20943
subst 20929 20232 20251 20941 20944
subst 20245 20833 20610 20927 20945
subst 20245 20610 20254 20832 20946
subst 20245 20254 20225 20609 20947
subst 20237 19376 17 20243 20948
subst 20230 20232 1009 20233 20949
mp 20226 20227 20950
intro 20951
mp 20223 3177 20952
intro 20953
gen 20954
mp 20218 3177 20955
intro 20956
dne 20957
mp 20215 3177 20958
intro 20959
gen 20960
mp 1559 20210 20961
intro 20962
dne 20963
mp 1573 20204 20964
intro 20965
intro 20966
intro 20967
gen 20968
gen 20969
gen 20970
gen 20971
gen 20972
mp 1583 20197 20973
intro 20974
* 1725 790
+ 127 20976
= 20977 1
* 1 8598
* 127 127
* 17 20980
* 1 20981
+ 17 2270
+ 5 20983
+ 20982 20984
+ 14378 20985
+ 20979 20986
+ 64 20987
* 5 790
+ 20989 127
* 20990 434
+ 20991 17
= 1 20992
= 20992 1
+ 20982 20983
+ 14378 20995
+ 20979 20996
+ 64 20997
+ 20998 5
* 5 2265
* 142 142
* 127 21001
* 5 21002
+ 127 2908
+ 21003 21004
+ 14291 21005
+ 21000 21006
+ 5576 21007
+ 21008 17
= 21009 1
+ 20997 5
+ 64 21011
+ 21007 17
+ 5576 21013
= 21014 10500
= 21013 1
+ 20996 5
+ 20979 21017
+ 21006 17
+ 21000 21019
+ 21000 1
= 21020 21021
= 21019 1
+ 20995 5
+ 14378 21024
+ 21005 17
+ 14291 21026
+ 14291 1
= 21027 21028
= 21026 1
+ 20983 5
+ 20982 21031
+ 21004 17
+ 21003 21033
+ 21003 1
= 21034 21035
= 21033 1
+ 5 2270
+ 17 21038
+ 127 25
+ 17 128
= 21040 21041
spec 9466 5 9467
spec 21042 2270 21043
+ 17 10541
+ 2908 17
+ 127 21046
= 21047 128
+ 2908 1
+ 1 2908
= 21049 21050
spec 15 2270 3177
spec 21051 5 21052
refl 21045
law 21054
subst 21048 10541 21038 21053 21055
+ 21004 1
+ 127 21049
= 21057 21058
spec 9485 2270 9486
spec 21059 5 21060
subst 21037 21045 21039 21056 21061
subst 21037 21039 20984 21044 21062
refl 21032
law 21064
subst 21036 21031 20984 21063 21065
+ 21005 1
+ 21003 21057
= 21067 21068
* 764 764
* 142 21070
* 17 21071
+ 21072 5
+ 21073 1
+ 21072 8
= 21074 21075
all 21076
spec 23 20982 3177
spec 21077 20983 21078
spec 21069 5 21079
subst 21030 21032 20985 21066 21080
refl 21025
law 21082
subst 21029 21024 20985 21081 21083
+ 21006 1
+ 14291 21067
= 21085 21086
* 17 5520
+ 21088 5
+ 21089 1
+ 21088 8
= 21090 21091
all 21092
spec 23 14378 3177
spec 21093 20995 21094
spec 21087 5 21095
subst 21023 21025 20986 21084 21096
refl 21018
law 21098
subst 21022 21017 20986 21097 21099
+ 21007 1
+ 21000 21085
= 21101 21102
* 17 2911
+ 21104 5
+ 21105 1
+ 21104 8
= 21106 21107
all 21108
spec 23 20979 3177
spec 21109 20996 21110
spec 21103 5 21111
subst 21016 21018 20987 21100 21112
refl 21012
law 21114
subst 21015 21011 20987 21113 21115
+ 21008 1
+ 5576 21101
= 21117 21118
spec 10544 20997 10545
spec 21119 5 21120
subst 21010 21012 20988 21116 21121
= 20992 42
= 20991 1
+ 14378 17
+ 64 21125
* 21126 9405
+ 14291 127
+ 5576 21128
* 21129 9458
= 21130 1
+ 64 20979
+ 21132 20996
+ 5576 21000
+ 21134 1
+ 5576 21021
= 21135 21136
spec 10544 20979 10545
spec 21137 20996 21138
* 64 9405
* 21125 9405
+ 21140 21141
* 5576 9458
* 21128 9458
+ 21143 21144
= 21145 1
+ 21132 21141
+ 21134 21144
= 21148 21135
= 21144 1
+ 14378 20982
+ 21151 20983
+ 14291 21003
+ 21153 1
+ 14291 21035
= 21154 21155
spec 21093 20982 21094
spec 21156 20983 21157
* 14378 9405
* 17 9405
+ 21159 21160
* 14291 9458
* 127 9458
+ 21162 21163
= 21164 1
+ 21151 21160
+ 21153 21163
= 21167 21154
= 21163 1
+ 13847 2270
+ 3548 2908
= 21171 21050
refl 21170
law 21173
subst 21172 13847 17 13848 21174
* 127 298
+ 3548 330
= 21176 21177
= 9966 9971
all 21179
spec 74 17 3177
spec 21180 51 21181
spec 21178 127 21182
subst 21169 21170 20983 21175 21183
refl 21166
law 21185
subst 21168 21160 20983 21184 21186
+ 1 21163
= 21164 21188
= 21162 1
* 14378 51
* 14378 127
+ 21191 21192
* 14291 51
* 14291 142
+ 21194 21195
= 21196 1
+ 14378 21192
+ 14291 21195
= 21199 21028
= 21195 1
* 2270 127
* 1 21202
* 2908 142
* 5 21204
= 21205 59
spec 14447 127 14448
refl 21203
law 21208
subst 21206 21202 20981 21207 21209
* 14291 1
* 5 14445
= 21211 21212
spec 85 2270 14395
spec 21213 127 21214
subst 21201 21203 20982 21210 21215
refl 21198
law 21217
subst 21200 21192 20982 21216 21218
+ 1 21195
= 21196 21220
spec 53 14378 3177
refl 21193
law 21223
subst 21221 21191 14378 21222 21224
subst 21197 21198 21151 21219 21225
* 14291 298
+ 21194 21211
= 21227 21228
* 21088 8
* 21088 5
* 21088 1
+ 21231 21232
= 21230 21233
all 21234
spec 74 14378 3177
spec 21235 51 21236
spec 21229 127 21237
subst 21190 21193 21151 21226 21238
refl 21161
law 21240
subst 21189 21159 21151 21239 21241
subst 21165 21166 21152 21187 21242
* 21128 1
+ 21211 330
= 21244 21245
* 21089 1
+ 21232 59
= 21247 21248
all 21249
spec 80 14378 3177
spec 21250 17 21251
spec 21246 9405 21252
subst 21150 21161 21152 21243 21253
subst 21150 21152 20996 21158 21254
refl 21147
law 21256
subst 21149 21141 20996 21255 21257
+ 1 21144
= 21145 21259
= 21143 1
* 64 51
* 64 127
+ 21262 21263
* 5576 51
* 5576 142
+ 21265 21266
= 21267 1
+ 64 21263
+ 5576 21266
= 21270 10500
* 5576 1
* 5 70
= 21272 21273
spec 85 5 14395
spec 21274 127 21275
refl 21269
law 21277
subst 21271 21263 20979 21276 21278
+ 1 21266
= 21267 21280
spec 53 64 3177
refl 21264
law 21283
subst 21281 21262 64 21282 21284
subst 21268 21269 21132 21279 21285
* 5576 298
+ 21265 21272
= 21287 21288
* 2270 8
* 2270 5
+ 21291 14417
= 21290 21292
all 21293
spec 74 64 3177
spec 21294 51 21295
spec 21289 127 21296
subst 21261 21264 21132 21286 21297
refl 21142
law 21299
subst 21260 21140 21132 21298 21300
subst 21146 21147 21133 21258 21301
* 21129 1
+ 21272 21244
= 21303 21304
* 10541 1
+ 14417 59
= 21306 21307
all 21308
spec 80 64 3177
spec 21309 21125 21310
spec 21305 9405 21311
subst 21131 21142 21133 21302 21312
subst 21131 21133 20998 21139 21313
* 21126 394
* 21129 434
= 21316 21303
= 434 1
= 1 9470
= 9470 1
= 20573 208
add0 127
law 21322
refl 9437
law 21324
subst 21321 9068 127 21323 21325
addS 127 0
law 21327
subst 21320 9437 394 21326 21328
refl 9434
law 21330
subst 21319 9434 394 21329 21331
subst 21318 9434 9405 9761 21332
refl 21315
law 21334
subst 21317 394 9405 21333 21335
* 1 434
= 20991 21337
= 20990 1
+ 64 14378
+ 21340 17
+ 5576 14291
+ 21342 1
+ 5576 21028
= 21343 21344
spec 10544 14378 10545
spec 21345 17 21346
= 20990 7896
= 20989 1
* 1 21038
* 5 25
+ 5576 59
= 21351 21352
spec 73 5 10439
spec 21353 2270 21354
= 20989 59
= 790 1
= 790 42
refl 1539
law 21359
subst 21358 602 2270 14387 21360
subst 21357 10541 21038 21053 21361
refl 1542
law 21363
subst 21356 1539 21038 21362 21364
subst 21349 21350 21340 21355 21365
refl 1543
law 21367
subst 21348 1542 21340 21366 21368
subst 21339 21341 21126 21347 21369
refl 1544
law 21371
subst 21338 1543 21126 21370 21372
subst 21124 21315 21127 21336 21373
subst 21124 21127 20998 21314 21374
refl 1545
law 21376
subst 21123 1544 20998 21375 21377
subst 20994 20999 20988 21122 21378
subst 20993 1545 20988 21379 21377
+ 20982 21038
+ 14378 21381
+ 20979 21382
+ 64 21383
+ 17 21384
+ 17 2908
+ 21003 21386
+ 14291 21387
+ 21000 21388
+ 5576 21389
+ 127 21390
= 21391 1
+ 17 21383
+ 64 21393
+ 127 21389
+ 5576 21395
= 21396 10500
= 21395 1
+ 17 21382
+ 20979 21399
+ 127 21388
+ 21000 21401
= 21402 21021
= 21401 1
+ 17 21381
+ 14378 21405
+ 127 21387
+ 14291 21407
= 21408 21028
= 21407 1
+ 20982 21039
+ 127 21386
+ 21003 21412
= 21413 21035
refl 21411
law 21415
subst 21414 21039 20984 21044 21416
+ 127 21035
+ 21003 128
= 21418 21419
spec 9466 20982 9467
spec 21420 21038 21421
subst 21410 21411 20985 21417 21422
refl 21406
law 21424
subst 21409 21405 20985 21423 21425
+ 127 21028
+ 14291 128
= 21427 21428
spec 9466 14378 9467
spec 21429 21381 21430
subst 21404 21406 20986 21426 21431
refl 21400
law 21433
subst 21403 21399 20986 21432 21434
+ 127 21021
+ 21000 128
= 21436 21437
spec 9466 20979 9467
spec 21438 21382 21439
subst 21398 21400 20987 21435 21440
refl 21394
law 21442
subst 21397 21393 20987 21441 21443
+ 127 10500
+ 5576 128
= 21445 21446
spec 9466 64 9467
spec 21447 21383 21448
subst 21392 21394 20988 21444 21449
= 20977 128
= 20976 1
+ 1 7880
+ 51 21453
* 21454 21038
+ 5 14025
+ 51 21456
* 21457 21386
= 21458 1
+ 20979 21151
+ 64 21460
+ 21038 21461
+ 21000 21153
+ 5576 21463
+ 21386 21464
= 21465 1
+ 20982 2270
+ 14378 21467
+ 20979 21468
+ 64 21469
+ 5 21470
+ 21003 2908
+ 14291 21472
+ 21000 21473
+ 5576 21474
+ 17 21475
= 21476 1
+ 5 21469
+ 64 21478
+ 17 21474
+ 5576 21480
= 21481 10500
= 21480 1
+ 5 21468
+ 20979 21484
+ 17 21473
+ 21000 21486
= 21487 21021
= 21486 1
+ 5 21467
+ 14378 21490
+ 17 21472
+ 14291 21492
= 21493 21028
+ 17 21035
+ 21003 25
= 21495 21496
spec 10405 20982 10406
spec 21497 2270 21498
refl 21491
law 21500
subst 21494 21490 21381 21499 21501
+ 17 21028
+ 14291 25
= 21503 21504
spec 10405 14378 10406
spec 21505 21467 21506
subst 21489 21491 21382 21502 21507
refl 21485
law 21509
subst 21488 21484 21382 21508 21510
+ 17 21021
+ 21000 25
= 21512 21513
spec 10405 20979 10406
spec 21514 21468 21515
subst 21483 21485 21383 21511 21516
refl 21479
law 21518
subst 21482 21478 21383 21517 21519
+ 17 10500
= 21521 10539
spec 10405 64 10406
spec 21522 21469 21523
subst 21477 21479 21384 21520 21524
+ 2270 21461
+ 5 21526
+ 2908 21464
+ 17 21528
= 21529 25
= 21528 1
+ 2270 21460
+ 64 21532
+ 2908 21463
+ 5576 21534
= 21535 10500
= 21534 1
+ 2270 21151
+ 20979 21538
+ 2908 21153
+ 21000 21540
= 21541 21021
= 21540 1
+ 2270 20982
+ 14378 21544
+ 2908 21003
+ 14291 21546
= 21547 21028
spec 21051 20982 21052
refl 21545
law 21550
subst 21548 21544 21467 21549 21551
+ 2908 21028
+ 14291 21049
= 21553 21554
+ 5520 8
+ 5520 1
+ 5 21557
= 21556 21558
all 21559
spec 34 2270 3177
spec 21560 14378 21561
spec 21555 20982 21562
subst 21543 21545 21468 21552 21563
refl 21539
law 21565
subst 21542 21538 21468 21564 21566
+ 2908 21021
+ 21000 21049
= 21568 21569
spec 21560 20979 21561
spec 21570 21151 21571
subst 21537 21539 21469 21567 21572
refl 21533
law 21574
subst 21536 21532 21469 21573 21575
+ 2908 10500
+ 5576 21049
= 21577 21578
spec 21560 64 21561
spec 21579 21460 21580
subst 21531 21533 21470 21576 21581
refl 21527
law 21583
subst 21530 21526 21470 21582 21584
+ 21386 1
+ 17 21049
= 21586 21587
spec 20317 2270 20318
spec 21588 21461 21589
subst 21466 21527 21471 21585 21590
subst 21466 21471 21384 21525 21591
* 51 21038
* 21453 21038
+ 21593 21594
* 51 21386
* 21456 21386
+ 21596 21597
= 21598 1
+ 21038 21594
+ 21386 21597
= 21601 21586
= 21597 1
+ 20979 20982
+ 21340 21604
+ 21000 21003
+ 21342 21606
= 21607 1
+ 14378 21604
+ 64 21609
+ 14291 21606
+ 5576 21611
= 21612 10500
+ 14291 21021
+ 21000 21028
= 21614 21615
+ 21088 1
+ 5 21617
= 21091 21618
all 21619
spec 34 14378 3177
spec 21620 20979 21621
spec 21616 20982 21622
refl 21610
law 21624
subst 21613 21609 21460 21623 21625
spec 21345 21604 21346
subst 21608 21610 21461 21626 21627
* 7880 21038
+ 21350 21629
* 5 21386
* 14025 21386
+ 21631 21632
= 21633 1
+ 21340 21629
+ 21342 21632
= 21636 21343
= 21632 1
* 7880 5
* 7880 2270
+ 21639 21640
* 14025 17
* 14025 2908
+ 21642 21643
= 21644 1
+ 20979 21640
+ 21000 21643
= 21647 21021
= 21643 1
* 127 2270
* 1 21650
* 142 2908
* 5 21652
= 21653 59
= 21652 1
* 602 127
* 789 142
= 21657 5144
refl 21656
law 21659
subst 21658 602 2270 14387 21660
= 1 21657
* 142 330
= 14365 21663
spec 6785 17 6786
spec 21664 127 21665
subst 21662 21656 21650 21666 21660
subst 21655 21656 21202 21661 21667
subst 21655 21202 20981 21207 21668
refl 21651
law 21670
subst 21654 21650 20981 21669 21671
spec 14394 2270 14396
subst 21649 21651 20982 21672 21673
refl 21646
law 21675
subst 21648 21640 20982 21674 21676
+ 1 21643
= 21644 21678
= 21642 1
* 1 163
* 5 161
= 21682 59
refl 21681
law 21684
subst 21683 163 8598 11502 21685
spec 14394 5 14396
subst 21680 21681 20979 21686 21687
refl 21641
law 21689
subst 21679 21639 20979 21688 21690
subst 21645 21646 21604 21677 21691
* 14025 25
+ 21642 14392
= 21693 21694
* 2260 8
* 2260 5
* 2260 1
+ 21697 21698
= 21696 21699
all 21700
spec 74 7880 3177
spec 21701 5 21702
spec 21695 2270 21703
subst 21638 21641 21604 21692 21704
refl 21635
law 21706
subst 21637 21629 21604 21705 21707
+ 1 21632
= 21633 21709
refl 21630
law 21711
subst 21710 21350 21340 21355 21712
subst 21634 21635 21605 21708 21713
* 21456 1
+ 59 14392
= 21715 21716
spec 79 7880 20479
spec 21717 21038 21718
subst 21603 21630 21605 21714 21719
subst 21603 21605 21461 21628 21720
refl 21600
law 21722
subst 21602 21594 21461 21721 21723
+ 1 21597
= 21598 21725
= 21596 1
* 51 2270
+ 1304 21728
* 51 2908
+ 7084 21730
= 21731 1
+ 5 21728
+ 17 21730
= 21734 25
spec 56 2270 3177
refl 21733
law 21737
subst 21735 21728 2270 21736 21738
+ 1 21730
= 21731 21740
refl 21729
law 21742
subst 21741 1304 5 8677 21743
subst 21732 21733 21038 21739 21744
* 51 25
+ 7084 55
= 21746 21747
spec 4208 5 4209
spec 21748 2270 21749
subst 21727 21729 21038 21745 21750
refl 21595
law 21752
subst 21726 21593 21038 21751 21753
subst 21599 21600 21462 21724 21754
* 21457 1
+ 55 21715
= 21756 21757
spec 4228 21453 4229
spec 21758 21038 21759
subst 21459 21595 21462 21755 21760
subst 21459 21462 21384 21592 21761
* 21454 1539
* 21457 790
= 21764 21756
refl 21763
law 21766
subst 21765 1539 21038 21362 21767
* 1 790
= 20976 21769
= 1725 1
+ 21453 51
+ 21456 51
= 21773 1
+ 51 7880
+ 1 21775
spec 9754 7880 9756
+ 7880 51
+ 1 21778
+ 14025 51
+ 5 21780
= 21781 8
+ 14025 1
+ 1 14025
= 21783 21784
spec 15 7880 3177
spec 21785 51 21786
refl 21779
law 21788
subst 21782 21778 21775 21787 21789
+ 21456 1
+ 5 21783
= 21791 21792
spec 22 7880 9767
spec 21793 51 21794
subst 21774 21779 21776 21790 21795
subst 21774 21776 21454 21777 21796
s 21453
= 1 21773
+ 21453 0
s 21800
+ 21456 0
s 21802
= 21803 208
add0 21453
law 21805
refl 21801
law 21807
subst 21804 21800 21453 21806 21808
addS 21453 0
law 21810
subst 21774 21801 21798 21809 21811
refl 21772
law 21813
subst 21799 21772 21798 21812 21814
= 1725 208
= 770 1
* 9405 1
* 9458 5
= 21819 1
+ 55 330
+ 1304 740
= 21822 1
+ 1 330
+ 5 740
= 21825 8
refl 21824
law 21827
subst 21826 330 7880 14401 21828
+ 1 740
= 21822 21830
refl 21821
law 21832
subst 21831 55 1 20911 21833
subst 21823 21824 21453 21829 21834
* 9458 1
+ 55 742
= 21836 21837
spec 4228 127 4229
spec 21838 1 21839
subst 21820 21821 21453 21835 21840
= 770 64
refl 560
law 21843
subst 21842 394 9405 21333 21844
subst 21817 21818 21453 21841 21845
refl 1538
law 21847
subst 21816 560 21453 21846 21848
subst 21771 21798 21772 21815 21849
subst 21771 21772 21454 21797 21850
refl 1540
law 21852
subst 21770 1538 21454 21851 21853
subst 21452 21763 21455 21768 21854
subst 21452 21455 21384 21762 21855
refl 1541
law 21857
subst 21451 1540 21384 21856 21858
subst 20978 21385 20988 21450 21859
subst 20978 20988 1545 21380 21860
gen 21861
gen 21862
gen 21863
gen 21864
mp 1550 20975 21865
intro 21866
imp 577 19778
all 21868
imp 21869 89
all 21870
imp 21871 89
imp 219 21872
all 21873
spec 21873 1 3177
spec 107 1 3177
mp 107 21875 21876
intro 21877
imp 559 19778
all 21879
imp 21880 89
all 21881
imp 21882 89
imp 317 21883
imp 21873 21884
all 21885
imp 5196 1528
all 21887
imp 21888 89
all 21889
imp 21890 89
imp 112 21891
ind 21873
s 8602
* 21894 1
* 1324 0
s 21896
= 21895 21897
imp 21898 89
all 21899
imp 21900 89
imp 5196 21901
all 21902
spec 21889 0 3177
mp 21903 21904 5224
intro 21905
intro 21906
mp 21892 21893 21907
spec 19336 5 19337
mp 117 21909 11992
mp 317 21910 3177
mp 219 3177 21911
* 18832 17
s 21913
= 19788 21914
imp 21915 89
all 21916
imp 21917 89
imp 14591 21918
all 21919
imp 21920 89
all 21921
imp 21922 89
= 8455 19996
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
* 1599 5
= 21930 20007
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 601 21937
imp 19935 21938
imp 18830 21939
imp 979 21940
imp 18409 1922
imp 302 21942
all 21943
* 1744 5
s 20032
= 21945 21946
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 317 21953
imp 14578 21954
imp 21944 21955
imp 5386 21956
all 21957
imp 1474 1816
imp 302 21959
all 21960
* 1777 5
* 18119 1
s 21963
= 21962 21964
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 317 21971
imp 1193 21972
imp 21961 21973
imp 14712 21974
all 21975
all 21976
spec 1502 127 3177
spec 21977 17 21978
spec 21958 17 21979
spec 21941 5 21980
mp 1470 21981 3177
mp 1481 21982 3177
spec 107 17 3177
mp 14480 21983 21984
mp 917 21985 3177
= 7 765
imp 21987 89
all 21988
imp 21989 89
* 20137 17
s 21991
= 20165 21992
imp 21993 89
all 21994
imp 21995 89
imp 21990 21996
all 21997
imp 21998 89
all 21999
imp 22000 89
= 7 1844
imp 22002 89
all 22003
imp 22004 89
* 19089 1
* 19120 17
s 22007
= 22006 22008
imp 22009 89
all 22010
imp 22011 89
imp 22005 22012
all 22013
imp 22014 89
all 22015
imp 22016 89
* 142 21992
+ 22018 17
* 20137 22019
s 22020
= 20165 22021
imp 22022 89
all 22023
imp 22024 89
imp 21990 22025
all 22026
* 17 19996
+ 22028 1
spec 22015 22029 3177
* 1777 1
= 22031 5
imp 22032 89
all 22033
imp 22034 89
s 20238
* 19837 22036
* 127 22036
+ 22038 5
* 18832 22039
s 22040
= 1 22021
* 20137 1
s 22043
* 142 22044
+ 22045 1
* 20137 22046
s 22047
* 20139 22044
= 22048 22049
* 19120 1
s 22051
* 5 22052
+ 22053 1
* 19120 22054
s 22055
* 19120 5
s 22057
* 22058 22052
= 22056 22059
all 22060
spec 1513 18832 3177
spec 22061 127 22062
spec 22050 5 22063
refl 22041
law 22065
subst 22042 22041 22037 22064 22066
imp 2948 89
* 20139 21992
= 20165 22069
imp 22070 89
all 22071
imp 22072 89
* 19120 764
s 22074
= 22031 22075
imp 22076 89
all 22077
imp 22078 89
* 22075 5
= 22031 22080
imp 22081 89
all 22082
imp 22083 89
imp 22079 22084
= 20089 17
imp 22086 89
all 22087
imp 22088 89
= 20089 69
imp 22090 89
all 22091
imp 22092 89
imp 22089 22093
all 22094
* 208 1009
s 22096
spec 1412 22097 3177
spec 22095 19837 22098
spec 22085 22036 22099
= 22006 22075
imp 22101 89
all 22102
imp 22103 89
imp 10705 22104
spec 22105 1 3177
spec 225 1 3177
spec 224 142 22107
spec 246 142 14592
mp 21990 22109 3177
mp 18269 22108 22110
mp 22068 22111 3177
mp 798 22106 22112
mp 20169 22100 22113
mp 22073 3177 22114
intro 22115
* 19120 127
s 22117
* 22075 22118
= 22006 22119
imp 22120 89
all 22121
imp 22122 89
subst 261 1 142 3177 4786
* 1844 1749
s 22125
* 22126 1
= 22127 5
imp 22128 89
all 22129
imp 22130 89
* 22036 19837
= 1 22069
* 20139 1
* 1 20139
= 22134 22135
spec 66 19837 3177
spec 22136 22036 22137
refl 22037
law 22139
subst 22133 22037 22132 22138 22140
* 18089 1
= 22142 21992
imp 22143 89
all 22144
imp 22145 89
= 22127 22118
imp 22147 89
all 22148
imp 22149 89
* 22118 5
= 22127 22151
imp 22152 89
all 22153
imp 22154 89
imp 22150 22155
* 2058 1782
s 22157
* 22158 1
= 22159 17
imp 22160 89
all 22161
imp 22162 89
= 22159 69
imp 22164 89
all 22165
imp 22166 89
imp 22163 22167
all 22168
spec 1412 18061 3177
spec 22169 22036 22170
spec 22156 19837 22171
* 18061 17
= 22173 22036
spec 22144 17 3177
mp 22174 22175 3177
intro 22176
mp 22146 22172 22177
subst 22131 22132 22037 22141 22178
subst 22123 142 1 22124 22179
mp 22073 3177 22180
intro 22181
mp 22068 22116 22182
intro 22183
dne 22184
subst 22035 22037 22041 22067 22185
intro 22186
gen 22187
mp 22027 22030 22188
intro 22189
mp 22017 3177 22190
intro 22191
gen 22192
mp 21926 3177 22193
intro 22194
dne 22195
mp 22001 3177 22196
intro 22197
gen 22198
mp 21929 21986 22199
intro 22200
dne 22201
mp 21923 3177 22202
intro 22203
gen 22204
mp 21871 21912 22205
intro 22206
dne 22207
intro 22208
intro 22209
gen 22210
mp 21886 21908 22211
mp 21874 21878 22212
intro 22213
intro 22214
gen 22215
gen 22216
mp 1537 21867 22217
intro 22218
* 17 11092
+ 22220 5
* 127 22221
s 22222
= 22223 1
* 5 470
* 1 22225
+ 6184 5576
+ 22226 22227
+ 51 22228
s 602
* 22230 11092
= 1 22231
= 22231 1
+ 51 5576
* 22234 11094
+ 51 2270
* 22236 11520
= 22237 1
+ 22226 5576
+ 11094 22239
* 5 20981
+ 22241 2270
+ 11520 22242
= 22243 1
+ 6184 22239
+ 51 22245
+ 8598 22242
+ 51 22247
= 22248 298
+ 22241 1
+ 8598 22250
+ 22241 11099
= 22251 22252
+ 2265 8
= 22254 11532
all 22255
spec 34 6184 3177
spec 22256 22226 22257
spec 22253 5576 22258
refl 22246
law 22260
subst 22249 22245 22228 22259 22261
+ 11520 1
= 22263 11426
spec 4102 6184 4103
spec 22264 22239 22265
subst 22244 22246 22229 22262 22266
* 51 11094
* 5576 11094
+ 22268 22269
* 51 11520
* 2270 11520
+ 22271 22272
= 22273 1
+ 11094 22269
+ 11520 22272
= 22276 22263
= 22272 1
+ 5576 22226
= 7872 7903
spec 15 5576 3177
spec 22280 22226 22281
* 5576 6184
+ 21265 22283
* 2270 51
* 2270 8598
+ 22285 22286
= 22287 1
+ 5576 22283
+ 2270 22286
= 22290 7872
= 22286 1
* 1 470
* 5 22293
* 5 20980
* 17 22295
= 22296 1
* 64 470
spec 21274 470 21275
* 59 470
* 69 20980
* 1 20980
= 22301 22302
refl 22300
law 22304
subst 22303 59 64 6187 22305
= 1 22301
spec 14306 1 14307
spec 84 470 22308
subst 22307 22300 22294 22309 22305
subst 22297 22300 22298 22306 22310
subst 22297 22298 22226 22299 22311
* 17 6184
* 5 22313
* 127 8598
* 17 22315
= 22316 70
= 22315 1
* 6184 17
spec 14424 17 14425
* 70 17
* 163 127
= 22322 7880
refl 22321
law 22324
subst 22323 70 6184 11106 22325
= 1 22322
spec 14305 17 14435
subst 22327 22321 22313 22328 22325
subst 22318 22321 22319 22326 22329
subst 22318 22319 22293 22320 22330
refl 22314
law 22332
subst 22317 22313 22293 22331 22333
spec 15434 6184 15435
subst 22292 22314 22294 22334 22335
subst 22292 22294 22226 22312 22336
refl 22289
law 22338
subst 22291 22283 22226 22337 22339
+ 1 22286
= 22287 22341
spec 53 5576 3177
refl 22284
law 22344
subst 22342 21265 5576 22343 22345
subst 22288 22289 22279 22340 22346
* 2270 298
+ 22285 14417
= 22348 22349
* 2908 8
+ 14293 14445
= 22351 22352
all 22353
spec 74 5576 3177
spec 22354 51 22355
spec 22350 6184 22356
subst 22278 22284 22279 22347 22357
subst 22278 22279 22239 22282 22358
refl 22275
law 22360
subst 22277 22269 22239 22359 22361
+ 1 22272
= 22273 22363
= 22271 1
* 51 6184
+ 350 22366
* 51 8598
+ 350 22368
= 22369 1
+ 51 22366
+ 51 22368
= 22372 298
spec 56 6184 3177
refl 22371
law 22375
subst 22373 22366 6184 22374 22376
+ 1 22368
= 22369 22378
refl 22367
law 22380
subst 22379 350 51 4192 22381
subst 22370 22371 11094 22377 22382
spec 4204 6184 4210
subst 22365 22367 11094 22383 22384
refl 22270
law 22386
subst 22364 22268 11094 22385 22387
subst 22274 22275 22240 22362 22388
* 22236 1
+ 55 14417
= 22390 22391
spec 4228 5576 4229
spec 22392 11094 22393
subst 22238 22270 22240 22389 22394
subst 22238 22240 22229 22267 22395
* 22234 1504
* 22236 11092
= 22398 22390
refl 22397
law 22400
subst 22399 1504 11094 11137 22401
* 1 11092
= 22231 22403
= 22230 1
+ 5576 51
spec 22280 51 22281
s 5576
+ 2270 51
= 1 22409
= 22409 1
+ 5576 0
s 22412
+ 2270 0
s 22414
= 22415 208
add0 5576
law 22417
refl 22413
law 22419
subst 22416 22412 5576 22418 22420
addS 5576 0
law 22422
subst 22411 22413 22408 22421 22423
refl 22406
law 22425
subst 22410 22406 22408 22424 22426
= 22230 208
refl 1509
law 22429
subst 22428 69 5576 13698 22430
subst 22405 22408 22406 22427 22431
subst 22405 22406 22234 22407 22432
refl 1510
law 22434
subst 22404 1509 22234 22433 22435
subst 22233 22397 22235 22402 22436
subst 22233 22235 22229 22396 22437
subst 22232 1510 22229 22438 22435
+ 22228 51
+ 8598 2270
+ 22241 22441
+ 22442 51
= 22443 1
+ 51 22227
+ 22226 22445
+ 22241 298
+ 51 22250
= 22447 22448
* 17 21002
+ 22450 8
+ 22450 1
+ 5 22452
= 22451 22453
all 22454
spec 34 22226 3177
spec 22455 51 22456
spec 22449 22227 22457
+ 22227 51
+ 22226 22459
+ 22441 51
+ 22241 22461
= 22462 22250
= 22461 1
+ 6184 22234
= 11420 11426
spec 22256 51 22257
spec 22466 5576 22467
+ 6184 22406
+ 8598 22409
= 22470 11099
refl 22469
law 22472
subst 22471 22406 22234 22407 22473
+ 22441 1
+ 8598 7872
= 22475 22476
+ 11427 1
= 22478 22254
all 22479
spec 23 6184 3177
spec 22480 5576 22481
spec 22477 51 22482
subst 22464 22469 22465 22474 22483
subst 22464 22465 22445 22468 22484
refl 22460
law 22486
subst 22463 22459 22445 22485 22487
+ 22442 1
+ 22241 22475
= 22489 22490
+ 22450 5
+ 22492 1
= 22493 22451
all 22494
spec 23 22226 3177
spec 22495 22227 22496
spec 22491 51 22497
subst 22444 22460 22446 22488 22498
subst 22444 22446 22229 22458 22499
s 22228
= 1 22443
+ 22228 0
s 22503
+ 22442 0
s 22505
= 22506 208
add0 22228
law 22508
refl 22504
law 22510
subst 22507 22503 22228 22509 22511
addS 22228 0
law 22513
subst 22444 22504 22501 22512 22514
refl 22440
law 22516
subst 22502 22440 22501 22515 22517
= 22223 208
= 22222 1
* 1 5576
+ 22521 5
+ 1 22522
* 17 22523
* 5 2270
+ 22525 17
+ 5 22526
* 127 22527
= 22528 1
* 17 22522
+ 70 22530
* 127 22526
+ 163 22532
= 22533 1
+ 6184 22530
+ 8598 22532
= 22536 11099
= 22532 1
* 17 22521
+ 22539 69
* 127 22525
+ 22541 602
= 22542 1
+ 22226 69
+ 22241 602
= 22545 22250
refl 22544
law 22547
subst 22546 69 5576 13698 22548
+ 1 602
= 22542 22550
= 22541 1
* 17 5576
* 1 22553
* 5 21650
= 22555 59
= 21650 1
* 5576 17
spec 15434 17 15435
* 69 17
= 21656 7880
refl 22560
law 22562
subst 22561 69 5576 13698 22563
= 1 21656
spec 15444 17 15445
subst 22565 22560 22553 22566 22563
subst 22557 22560 22558 22564 22567
subst 22557 22558 22225 22559 22568
refl 22554
law 22570
subst 22556 22553 22225 22569 22571
* 6184 5576
spec 14424 5576 14425
* 70 5576
* 163 2270
= 22576 14378
refl 22575
law 22578
subst 22577 70 6184 11106 22579
= 1 22576
spec 14305 5576 14435
subst 22581 22575 22539 22582 22579
subst 22552 22575 22573 22580 22583
subst 22552 22573 22554 22574 22584
subst 22552 22554 22226 22572 22585
refl 22540
law 22587
subst 22551 22539 22226 22586 22588
subst 22543 22544 22239 22549 22589
+ 22525 1
* 127 22591
+ 22541 330
= 22592 22593
spec 21180 22521 21181
spec 22594 5 22595
subst 22538 22540 22239 22590 22596
refl 22535
law 22598
subst 22537 22530 22239 22597 22599
+ 1 22532
= 22533 22601
refl 22531
law 22603
subst 22602 70 6184 11106 22604
subst 22534 22535 22245 22600 22605
spec 21180 1 21181
spec 20422 22522 22607
subst 22529 22531 22245 22606 22608
subst 22529 22245 22228 22259 22609
= 22222 330
= 22221 1
+ 22522 1
+ 22526 5
= 22614 1
+ 22521 13
+ 22525 8
+ 5 22591
= 22617 22618
* 17 2908
+ 22620 8
+ 22620 1
+ 5 22622
= 22621 22623
all 22624
spec 34 22521 3177
spec 22625 1 22626
spec 22619 5 22627
+ 22521 8
+ 22525 18
= 22630 22591
refl 22629
law 22632
subst 22631 8 13 10526 22633
+ 22526 1
+ 22525 25
= 22635 22636
+ 22620 5
+ 22638 1
= 22639 22621
all 22640
spec 23 22521 3177
spec 22641 5 22642
spec 22637 1 22643
subst 22615 22629 22616 22634 22644
subst 22615 22616 22523 22628 22645
= 22221 13
= 22220 1
* 5 11094
* 17 11520
= 22650 1
+ 5 22521
spec 7917 22521 7918
* 5 6184
+ 3440 22654
* 17 8598
+ 13847 22656
= 22657 1
+ 5 22654
+ 17 22656
= 22660 25
= 22656 1
* 64 17
spec 21274 17 21275
* 59 17
* 69 127
= 22666 7880
refl 22665
law 22668
subst 22667 59 64 6187 22669
= 1 22666
spec 84 17 22308
subst 22671 22665 22654 22672 22669
subst 22662 22665 22663 22670 22673
subst 22662 22663 22521 22664 22674
refl 22659
law 22676
subst 22661 22654 22521 22675 22677
+ 1 22656
= 22657 22679
refl 22655
law 22681
subst 22680 3440 5 3441 22682
subst 22658 22659 22652 22678 22683
spec 20438 6184 20439
subst 22651 22655 22652 22684 22685
subst 22651 22652 22522 22653 22686
= 22220 70
refl 1505
law 22689
subst 22688 1504 11094 11137 22690
subst 22648 22649 22522 22687 22691
refl 1506
law 22693
subst 22647 1505 22522 22692 22694
subst 22612 22613 22523 22646 22695
refl 1507
law 22697
subst 22611 1506 22523 22696 22698
subst 22520 22524 22228 22610 22699
refl 1508
law 22701
subst 22519 1507 22228 22700 22702
subst 22224 22501 22440 22518 22703
subst 22224 22440 22229 22500 22704
subst 22224 22229 1510 22439 22705
gen 22706
gen 22707
gen 22708
mp 1514 22219 22709
intro 22710
* 17195 5
* 18061 1
s 22713
= 22712 22714
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
= 58 764
imp 22722 89
all 22723
spec 18829 208 3177
spec 554 1 3177
mp 554 22725 22726
= 128 142
imp 22728 89
all 22729
imp 22730 89
spec 14599 127 14600
= 12504 17
spec 575 5 3177
+ 183 5
= 1 22735
= 22735 1
+ 7892 5
= 22738 1
spec 10415 1 10416
subst 22739 4100 10489 10529 22740
= 22735 13
refl 7
law 22743
subst 22742 6 4098 7937 22744
subst 22737 4099 10489 22741 22745
subst 22736 7 10489 22746 22744
subst 12507 10489 7 22747 12514
subst 12507 7 17 3177 22748
mp 22733 22734 22749
intro 22750
mp 577 22732 22751
mp 22731 22752 3177
mp 601 22727 22753
* 18971 5
s 22142
= 22755 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
* 17195 1
* 17194 17194
* 17194 22765
s 22766
= 22764 22767
imp 22768 89
all 22769
= 298 17194
imp 22771 89
all 22772
imp 22773 89
spec 1458 1482 3177
= 298 770
imp 22776 89
all 22777
imp 22778 89
imp 302 22779
imp 19943 22780
spec 1404 183 3177
spec 22781 764 22782
mp 19939 22783 19974
mp 5386 22784 3177
mp 22774 22775 22785
* 765 1749
s 22787
* 22788 5
s 22127
= 22789 22790
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
* 434 17
* 434 18970
* 22798 22799
+ 22800 5
* 18971 22801
= 22802 22756
imp 22803 89
all 22804
imp 22805 89
* 394 17194
* 3413 22807
+ 22808 1
spec 22795 22809 3177
* 17195 22809
* 18061 22808
s 22812
= 22811 22813
spec 22804 22808 3177
= 22802 1
* 17195 22808
+ 22817 22764
* 18971 22800
+ 22819 22755
= 22820 1
+ 22817 22767
* 18970 18970
* 18970 22823
s 22824
+ 22819 22825
= 22826 1
* 1598 22808
s 22828
+ 22817 22829
* 17999 22800
s 22831
+ 22819 22832
= 22833 1
+ 17195 1598
* 22835 22808
s 22836
+ 18971 17999
* 22838 22800
s 22839
* 1 22800
s 22841
= 22840 22842
= 1 18089
= 18089 1
+ 394 183
* 22846 1009
s 22847
+ 434 394
* 22849 1604
s 22850
= 22851 1
+ 17194 1598
s 22853
= 1 22838
+ 18971 1
+ 18970 1
s 22857
= 22856 22858
spec 11 17194 3177
spec 22859 1598 22860
refl 22835
law 22862
subst 22855 22835 22854 22861 22863
= 22851 208
* 22849 1
+ 773 560
= 22866 22867
+ 765 5
* 22869 1
+ 19560 59
= 22870 22871
all 22872
spec 80 394 3177
spec 22873 183 22874
spec 22868 1009 22875
refl 22848
law 22877
subst 22865 22847 22853 22876 22878
subst 22852 22854 22835 22864 22879
s 6076
= 18089 22881
+ 394 17
s 22883
= 1 22849
addS 394 17
law 22886
refl 22846
law 22888
subst 22885 22846 22884 22887 22889
= 765 208
+ 434 127
= 1 22892
refl 22883
law 22894
subst 22893 22883 142 3177 22895
refl 434
law 22897
subst 22891 142 22883 22896 22898
subst 20569 22884 22846 22890 22899
refl 18061
law 22901
subst 22882 434 22846 22900 22902
subst 22845 22848 22835 22880 22903
subst 22844 18061 22835 22904 22902
refl 22837
law 22906
subst 22843 22835 18061 22905 22907
+ 22817 22828
s 22909
+ 22819 22831
s 22911
= 22912 208
= 1 22839
* 22838 1
* 18971 1
* 17999 1
+ 22916 22917
= 22915 22918
+ 22788 5
* 22920 1
* 22788 1
+ 22922 59
= 22921 22923
all 22924
spec 80 17195 3177
spec 22925 1598 22926
spec 22919 22808 22927
refl 22836
law 22929
subst 22914 22836 22909 22928 22930
refl 22910
law 22932
subst 22913 22909 22836 22931 22933
addS 22817 22828
law 22935
subst 22834 22910 22837 22934 22936
subst 22834 22837 22813 22908 22937
+ 22819 208
= 22826 22939
= 1 22831
= 22831 1
* 183 3413
* 1009 22807
* 22943 22944
* 1604 22799
* 1 22946
= 22947 22824
* 394 22798
= 1 22949
= 22949 1
* 183 5
* 394 22952
* 394 17
* 434 22954
= 22955 773
refl 22953
law 22957
subst 22956 22952 1009 3177 22958
+ 22525 8598
+ 5576 22960
+ 5 22961
= 1 22955
= 22955 1
* 9405 10387
* 9458 20983
= 22966 1
+ 10387 22960
+ 20983 1
+ 17 7872
= 22969 22970
spec 20317 5576 20318
spec 22971 22960 22972
* 51 10387
* 127 10387
+ 22974 22975
* 51 20983
* 142 20983
+ 22977 22978
= 22979 1
+ 10387 22975
+ 20983 22978
= 22982 22969
= 22978 1
+ 8598 22525
spec 11432 22525 11433
* 127 5576
+ 163 22987
* 142 2270
+ 161 22989
= 22990 1
+ 8598 22987
+ 2265 22989
= 22993 11430
= 22989 1
* 5 602
* 17 789
= 22997 70
refl 22996
law 22999
subst 22998 602 2270 14387 23000
* 8598 17
spec 14302 17 14308
* 163 17
* 161 127
= 23005 7880
refl 23004
law 23007
subst 23006 163 8598 11502 23008
= 1 23005
spec 14317 17 14318
subst 23010 23004 22987 23011 23008
subst 22995 23004 23002 23009 23012
subst 22995 23002 22996 23003 23013
subst 22995 22996 22525 23001 23014
refl 22992
law 23016
subst 22994 22987 22525 23015 23017
+ 1 22989
= 22990 23019
refl 22988
law 23021
subst 23020 163 8598 11502 23022
subst 22991 22992 22985 23018 23023
* 142 25
+ 161 742
= 23025 23026
* 764 8
+ 843 846
= 23028 23029
all 23030
spec 74 127 3177
spec 23031 5 23032
spec 23027 5576 23033
subst 22984 22988 22985 23024 23034
subst 22984 22985 22960 22986 23035
refl 22981
law 23037
subst 22983 22975 22960 23036 23038
+ 1 22978
= 22979 23040
= 22977 1
* 51 5576
+ 1304 23043
+ 7084 21728
= 23045 1
+ 5 23043
+ 17 21728
= 23048 25
spec 56 5576 3177
refl 23047
law 23051
subst 23049 23043 5576 23050 23052
+ 1 21728
= 23045 23054
refl 23044
law 23056
subst 23055 1304 5 8677 23057
subst 23046 23047 10387 23053 23058
spec 21748 5576 21749
subst 23042 23044 10387 23059 23060
refl 22976
law 23062
subst 23041 22974 10387 23061 23063
subst 22980 22981 22968 23039 23064
spec 21838 10387 21839
subst 22967 22976 22968 23065 23066
subst 22967 22968 22962 22973 23067
* 9405 22952
* 9458 22954
= 23070 21836
= 22954 1
* 7892 5
* 9405 17
= 23074 1
+ 1304 69
+ 7084 602
= 23077 1
+ 5 69
+ 17 602
= 23080 25
refl 23079
law 23082
subst 23081 69 5576 13698 23083
= 23077 22550
refl 23076
law 23086
subst 23085 1304 5 8677 23087
subst 23078 23079 10387 23084 23088
= 21818 21821
spec 4228 17 4229
spec 23090 5 23091
subst 23075 23076 10387 23089 23092
= 22954 6184
refl 22952
law 23095
subst 23094 183 7892 9448 23096
subst 23072 23073 10387 23093 23097
refl 23069
law 23099
subst 23071 22952 10387 23098 23100
* 1 22954
= 22955 23102
subst 23103 394 9405 21333 22958
subst 22964 23069 22965 23101 23104
subst 22964 22965 22962 23068 23105
subst 22963 22953 22962 23106 22958
+ 5 8598
* 7892 23108
+ 17 2265
* 9405 23110
= 23111 1
+ 5576 22525
+ 23108 23113
+ 2270 22620
+ 23110 23115
= 23116 1
+ 8598 23113
+ 5 23118
+ 2265 23115
+ 17 23120
= 23121 25
= 23120 1
+ 5576 22985
+ 2265 22620
+ 2270 23125
= 23126 7872
refl 23124
law 23128
subst 23127 22985 22960 22986 23129
+ 2265 7872
+ 2270 11430
= 23131 23132
spec 11445 5576 11446
spec 23133 22525 23134
subst 23123 23124 22961 23130 23135
refl 23119
law 23137
subst 23122 23118 22961 23136 23138
+ 23110 1
+ 17 11430
= 23140 23141
spec 20317 8598 20318
spec 23142 23113 23143
subst 23117 23119 22962 23139 23144
* 51 23108
* 17 23108
+ 23146 23147
* 51 23110
* 127 23110
+ 23149 23150
= 23151 1
+ 23108 23147
+ 23110 23150
= 23154 23140
= 23150 1
+ 69 22656
* 127 2265
+ 602 23158
= 23159 1
+ 5576 22656
+ 2270 23158
= 23162 7872
= 23158 1
* 5576 127
spec 15434 127 15435
* 602 142
= 23167 5144
refl 22666
law 23169
subst 23168 69 5576 13698 23170
= 1 23167
spec 15444 127 15445
subst 23172 22666 22656 23173 23170
subst 23164 22666 23165 23171 23174
subst 23164 23165 22525 23166 23175
refl 23161
law 23177
subst 23163 22656 22525 23176 23178
+ 1 23158
= 23159 23180
refl 23157
law 23182
subst 23181 69 5576 13698 23183
subst 23160 23161 23113 23179 23184
* 127 25
+ 602 330
= 23186 23187
spec 21180 5 21181
spec 23188 8598 23189
subst 23156 23157 23113 23185 23190
refl 23153
law 23192
subst 23155 23147 23113 23191 23193
+ 1 23150
= 23151 23195
= 23149 1
+ 1304 22368
* 51 2265
+ 7084 23199
= 23200 1
+ 5 22368
+ 17 23199
= 23203 25
spec 56 8598 3177
refl 23202
law 23206
subst 23204 22368 8598 23205 23207
+ 1 23199
= 23200 23209
refl 23198
law 23211
subst 23210 1304 5 8677 23212
subst 23201 23202 23108 23208 23213
spec 21748 8598 21749
subst 23197 23198 23108 23214 23215
refl 23148
law 23217
subst 23196 23146 23108 23216 23218
subst 23152 23153 23114 23194 23219
spec 23090 23108 23091
subst 23112 23148 23114 23220 23221
subst 23112 23114 22962 23145 23222
* 7892 3413
* 9405 22798
= 23225 21818
= 22798 1
* 9405 5
* 9458 17
= 23229 1
+ 1304 163
+ 7084 161
= 23232 1
+ 5 163
+ 17 161
= 23235 25
refl 23234
law 23237
subst 23236 163 8598 11502 23238
+ 1 161
= 23232 23240
refl 23231
law 23242
subst 23241 1304 5 8677 23243
subst 23233 23234 23108 23239 23244
spec 21838 5 21839
subst 23230 23231 23108 23245 23246
= 22798 6184
refl 3413
law 23249
subst 23248 394 9405 21333 23250
subst 23227 23228 23108 23247 23251
refl 23224
law 23253
subst 23226 3413 23108 23252 23254
* 1 22798
= 22949 23256
refl 22943
law 23258
subst 23257 183 7892 9448 23259
subst 22951 23224 23109 23255 23260
subst 22951 23109 22962 23223 23261
subst 22951 22962 22953 23107 23262
subst 22951 22953 17194 22959 23263
subst 22950 22943 17194 23264 23259
* 18970 1
= 23266 22824
= 1 22946
= 22946 1
* 1009 394
* 23270 17194
* 1604 434
* 23272 18970
* 1 18970
= 23273 23274
spec 6077 394 6078
refl 23271
law 23277
subst 23275 23270 17194 23276 23278
= 1 23273
* 23272 1
* 1604 773
= 23281 23282
spec 6112 394 6113
spec 23283 17194 23284
subst 23280 23271 22944 23285 23278
subst 23269 23271 22765 23279 23286
refl 22944
law 23288
subst 23268 22944 22765 23287 23289
refl 22766
law 23291
subst 23267 22765 22944 23290 23292
subst 22948 17194 22943 23265 23293
* 22798 1
* 17999 23295
* 22949 5744
= 23296 23297
* 18045 59
* 770 5772
= 23299 23300
all 23301
* 16043 59
* 1982 70
= 23303 23304
all 23305
all 23306
spec 1465 183 3177
spec 23307 1009 23308
spec 23302 3413 23309
spec 23298 22807 23310
subst 22942 22945 22766 23294 23311
refl 22828
law 23313
subst 22941 22828 22766 23312 23314
refl 22822
law 23316
subst 22940 22766 22828 23315 23317
subst 22827 22830 22813 22938 23318
+ 22819 1
= 22820 23320
refl 22818
law 23322
subst 23321 22764 22767 3177 23323
subst 22821 22822 22813 23319 23324
+ 22800 1
* 18971 23326
+ 22819 22916
= 23327 23328
* 22788 8
+ 22789 22922
= 23330 23331
all 23332
spec 74 17195 3177
spec 23333 22808 23334
spec 23329 1 23335
subst 22816 22818 22813 23325 23336
mp 22814 22815 23337
intro 23338
mp 22806 22810 23339
intro 23340
mp 22797 3177 23341
intro 23342
gen 23343
mp 22770 22786 23344
intro 23345
dne 23346
mp 22763 3177 23347
intro 23348
gen 23349
mp 22724 22754 23350
intro 23351
dne 23352
mp 22721 3177 23353
intro 23354
gen 23355
mp 316 3177 23356
intro 23357
dne 23358
intro 23359
intro 23360
intro 23361
intro 23362
gen 23363
gen 23364
gen 23365
gen 23366
mp 1503 22711 23367
intro 23368
* 789 69
= 23370 1
* 127 83
* 127 69
* 142 23373
= 23374 1
* 127 21273
* 161 163
= 1 23377
spec 14317 70 14318
refl 1461
law 23380
subst 23378 1461 23376 23379 23381
= 23374 742
= 23373 1
* 17 163
= 1 23385
= 23385 1
= 23385 70
refl 21273
law 23389
subst 23388 70 6184 11106 23390
subst 23387 22654 22521 22675 23391
subst 23386 21273 22521 23392 23390
* 17 64
= 22987 1
* 1 69
= 22996 59
refl 23396
law 23398
subst 23397 69 5576 13698 23399
* 6184 5
spec 14424 5 14425
* 70 5
= 23004 6184
refl 23403
law 23405
subst 23404 70 6184 11106 23406
= 1 23004
spec 14305 5 14435
subst 23408 23403 23394 23409 23406
subst 23395 23403 23401 23407 23410
subst 23395 23401 23396 23402 23411
subst 23395 23396 22521 23400 23412
= 23373 330
refl 83
law 23415
subst 23414 59 64 6187 23416
subst 23384 23394 22521 23413 23417
subst 23384 22521 21273 23393 23418
refl 23372
law 23420
subst 23383 83 21273 23419 23421
subst 23375 23376 1461 23382 23422
spec 21664 59 21665
subst 23371 23372 1461 23423 23424
gen 23425
gen 23426
gen 23427
gen 23428
mp 1466 23369 23429
intro 23430
spec 549 1 3177
mp 302 23432 3177
* 183 1
* 17 470
s 23435
= 23434 23436
imp 23437 89
all 23438
imp 23439 89
s 59
* 6 23441
= 23442 1453
spec 23438 23441 3177
s 64
* 208 23445
* 1 1
* 1 23447
s 23448
= 23446 23449
subst 515 5 208 3177 4824
* 6 5
s 23452
* 1345 23453
= 23454 1
+ 23447 23448
+ 23447 23456
+ 23447 23457
+ 1 23458
+ 1 23459
+ 1 23460
+ 51 23461
+ 51 23462
* 208 208
* 208 23464
s 23465
* 6 368
s 23467
= 1 23468
= 23468 1
+ 23462 51
+ 365 1452
+ 365 23472
+ 365 23473
+ 5 23474
+ 5 23475
+ 5 23476
+ 51 23477
+ 23478 51
= 23479 1
+ 23461 51
+ 51 23481
+ 23477 51
+ 51 23483
= 23484 298
= 23483 1
+ 51 23460
+ 1 23487
spec 9754 23460 9756
+ 23460 51
+ 1 23490
+ 23476 51
+ 5 23492
= 23493 8
= 23492 1
+ 51 23459
+ 1 23496
spec 9754 23459 9756
+ 23459 51
+ 1 23499
+ 23475 51
+ 5 23501
= 23502 8
= 23501 1
+ 51 23458
+ 1 23505
spec 9754 23458 9756
+ 23458 51
+ 1 23508
+ 23474 51
+ 5 23510
= 23511 8
= 23510 1
+ 51 23457
+ 23447 23514
+ 365 298
+ 51 374
= 23516 23517
+ 470 8
+ 5 471
= 23519 23520
all 23521
spec 34 23447 3177
spec 23522 51 23523
spec 23518 23457 23524
+ 23457 51
+ 23447 23526
+ 23473 51
+ 365 23528
= 23529 374
= 23528 1
+ 51 23456
+ 23447 23532
spec 23518 23456 23524
+ 23456 51
+ 23447 23535
+ 23472 51
+ 365 23537
= 23538 374
= 23537 1
+ 51 23448
+ 23447 23541
spec 23518 23448 23524
+ 23448 51
+ 23447 23544
+ 1452 51
+ 365 23546
= 23547 374
+ 1452 1
+ 1 1452
= 23549 23550
spec 15 23448 3177
spec 23551 51 23552
refl 23545
law 23554
subst 23548 23544 23541 23553 23555
+ 23472 1
+ 365 23549
= 23557 23558
+ 470 5
+ 23560 1
= 23561 23519
all 23562
spec 23 23447 3177
spec 23563 23448 23564
spec 23559 51 23565
subst 23540 23545 23542 23556 23566
subst 23540 23542 23532 23543 23567
refl 23536
law 23569
subst 23539 23535 23532 23568 23570
+ 23473 1
+ 365 23557
= 23572 23573
spec 23563 23456 23564
spec 23574 51 23575
subst 23531 23536 23533 23571 23576
subst 23531 23533 23514 23534 23577
refl 23527
law 23579
subst 23530 23526 23514 23578 23580
+ 23474 1
+ 365 23572
= 23582 23583
spec 23563 23457 23564
spec 23584 51 23585
subst 23513 23527 23515 23581 23586
subst 23513 23515 23505 23525 23587
refl 23509
law 23589
subst 23512 23508 23505 23588 23590
+ 23475 1
+ 5 23582
= 23592 23593
spec 22 23458 9767
spec 23594 51 23595
subst 23504 23509 23506 23591 23596
subst 23504 23506 23496 23507 23597
refl 23500
law 23599
subst 23503 23499 23496 23598 23600
+ 23476 1
+ 5 23592
= 23602 23603
spec 22 23459 9767
spec 23604 51 23605
subst 23495 23500 23497 23601 23606
subst 23495 23497 23487 23498 23607
refl 23491
law 23609
subst 23494 23490 23487 23608 23610
+ 23477 1
+ 5 23602
= 23612 23613
spec 22 23460 9767
spec 23614 51 23615
subst 23486 23491 23488 23611 23616
subst 23486 23488 23462 23489 23617
refl 23482
law 23619
subst 23485 23481 23462 23618 23620
+ 23478 1
+ 51 23612
= 23622 23623
spec 4102 23461 4103
spec 23624 51 23625
subst 23480 23482 23463 23621 23626
s 23462
= 1 23479
+ 23462 0
s 23630
+ 23478 0
s 23632
= 23633 208
add0 23462
law 23635
refl 23631
law 23637
subst 23634 23630 23462 23636 23638
addS 23462 0
law 23640
subst 23480 23631 23628 23639 23641
refl 23471
law 23643
subst 23629 23471 23628 23642 23644
= 23468 208
= 23467 1
+ 1 23447
+ 1 23648
+ 51 23649
* 298 23650
+ 5 365
+ 5 23652
+ 51 23653
* 4098 23654
= 23655 1
+ 1 23457
+ 23650 23657
+ 5 23473
+ 23654 23659
= 23660 1
+ 23649 23657
+ 51 23662
+ 23653 23659
+ 51 23664
= 23665 298
= 23664 1
+ 23648 23657
+ 1 23668
+ 23652 23659
+ 5 23670
= 23671 8
= 23670 1
+ 23447 23657
+ 1 23674
+ 365 23659
+ 5 23676
= 23677 8
+ 365 8
+ 5 374
= 23679 23680
spec 23522 1 23523
spec 23681 23457 23682
refl 23675
law 23684
subst 23678 23674 23459 23683 23685
+ 23652 1
= 23687 23680
spec 22 23447 9767
spec 23688 23657 23689
subst 23673 23675 23460 23686 23690
refl 23669
law 23692
subst 23672 23668 23460 23691 23693
+ 23653 1
+ 5 23687
= 23695 23696
spec 22 23648 9767
spec 23697 23657 23698
subst 23667 23669 23461 23694 23699
refl 23663
law 23701
subst 23666 23662 23461 23700 23702
+ 23654 1
+ 51 23695
= 23704 23705
spec 4102 23649 4103
spec 23706 23657 23707
subst 23661 23663 23462 23703 23708
* 51 23650
* 1 23650
+ 23710 23711
* 51 23654
* 5 23654
+ 23713 23714
= 23715 1
+ 23650 23711
+ 23654 23714
= 23718 23704
= 23714 1
* 1 23649
+ 52 23721
* 5 23653
+ 3440 23723
= 23724 1
+ 1 23721
+ 5 23723
= 23727 8
= 23723 1
* 1 23648
+ 23447 23730
* 5 23652
+ 365 23732
= 23733 374
* 5 8
+ 365 59
= 23735 23736
spec 73 1 10439
spec 23737 23447 23738
refl 23731
law 23740
subst 23734 23730 23456 23739 23741
spec 23737 23648 23738
subst 23729 23731 23457 23742 23743
refl 23726
law 23745
subst 23728 23721 23457 23744 23746
+ 1 23723
= 23724 23748
refl 23722
law 23750
subst 23749 52 1 3493 23751
subst 23725 23726 23657 23747 23752
spec 10438 23649 10440
subst 23720 23722 23657 23753 23754
refl 23717
law 23756
subst 23719 23711 23657 23755 23757
+ 1 23714
= 23715 23759
= 23713 1
* 51 23649
+ 350 23762
* 51 23653
+ 350 23764
= 23765 1
+ 51 23762
+ 51 23764
= 23768 298
= 23764 1
* 51 23648
+ 55 23771
* 51 23652
+ 1304 23773
= 23774 1
+ 1 23771
+ 5 23773
= 23777 8
= 23773 1
* 51 23447
+ 55 23780
* 51 365
+ 1304 23782
= 23783 1
+ 1 23780
+ 5 23782
= 23786 8
spec 56 23447 3177
refl 23785
law 23789
subst 23787 23780 23447 23788 23790
+ 1 23782
= 23783 23792
refl 23781
law 23794
subst 23793 55 1 20911 23795
subst 23784 23785 23648 23791 23796
spec 4208 1 4209
spec 4207 23447 23798
subst 23779 23781 23648 23797 23799
refl 23776
law 23801
subst 23778 23771 23648 23800 23802
+ 1 23773
= 23774 23804
refl 23772
law 23806
subst 23805 55 1 20911 23807
subst 23775 23776 23649 23803 23808
spec 4207 23648 23798
subst 23770 23772 23649 23809 23810
refl 23767
law 23812
subst 23769 23762 23649 23811 23813
+ 1 23764
= 23765 23815
refl 23763
law 23817
subst 23816 350 51 4192 23818
subst 23766 23767 23650 23814 23819
spec 4204 23649 4210
subst 23761 23763 23650 23820 23821
refl 23712
law 23823
subst 23760 23710 23650 23822 23824
subst 23716 23717 23658 23758 23825
spec 4227 23650 8616
subst 23656 23712 23658 23826 23827
subst 23656 23658 23462 23709 23828
* 298 23464
* 4098 368
= 23831 4225
= 368 1
* 298 298
* 4098 4098
= 23835 1
+ 298 23648
spec 4101 23648 11468
* 1 298
+ 4202 23839
* 5 4098
+ 10419 23841
= 23842 1
+ 298 23839
+ 4098 23841
= 23845 4099
= 23841 1
+ 52 23447
+ 3440 365
+ 1 365
= 23849 23850
refl 23848
law 23852
subst 23851 52 1 3493 23853
spec 10438 1 10440
subst 23847 23848 23648 23854 23855
refl 23844
law 23857
subst 23846 23839 23648 23856 23858
+ 1 23841
= 23842 23860
= 10419 1
= 10449 1
+ 51 55
= 10452 298
refl 23864
law 23866
subst 23865 55 1 20911 23867
+ 1 1304
= 10449 23869
refl 4203
law 23871
subst 23870 350 51 4192 23872
subst 23863 23864 298 23868 23873
spec 4204 1 4210
subst 23862 4203 298 23874 23875
refl 23840
law 23877
subst 23861 4202 298 23876 23878
subst 23843 23844 23837 23859 23879
spec 4227 298 8616
subst 23836 23840 23837 23880 23881
subst 23836 23837 23650 23838 23882
* 298 208
* 4098 6
= 23885 4225
refl 23884
law 23887
subst 23886 208 298 3886 23888
* 1 6
= 368 23890
refl 23464
law 23892
subst 23891 208 298 3886 23893
subst 23833 23884 23834 23889 23894
subst 23833 23834 23650 23883 23895
refl 23830
law 23897
subst 23832 23464 23650 23896 23898
* 1 368
= 23467 23900
refl 23465
law 23902
subst 23901 208 298 3886 23903
subst 23647 23830 23651 23899 23904
subst 23647 23651 23462 23829 23905
refl 23466
law 23907
subst 23646 23465 23462 23906 23908
subst 23470 23628 23471 23645 23909
subst 23470 23471 23463 23627 23910
subst 23469 23466 23463 23911 23908
+ 51 23648
* 4096 23913
+ 51 23652
* 11417 23915
= 23916 1
+ 1 23657
+ 51 23918
+ 23913 23919
+ 5 23659
+ 51 23921
+ 23915 23922
= 23923 1
+ 23648 23919
+ 51 23925
+ 23652 23922
+ 51 23927
= 23928 298
= 23927 1
+ 23447 23919
+ 1 23931
+ 365 23922
+ 5 23933
= 23934 8
= 23933 1
+ 23447 23918
+ 51 23937
+ 365 23921
+ 51 23939
= 23940 298
= 23939 1
spec 23681 23657 23682
subst 23942 23675 23460 23686 23943
refl 23938
law 23945
subst 23941 23937 23460 23944 23946
spec 23518 23918 23524
subst 23936 23938 23487 23947 23948
refl 23932
law 23950
subst 23935 23931 23487 23949 23951
spec 23688 23919 23689
subst 23930 23932 23488 23952 23953
subst 23930 23488 23462 23489 23954
refl 23926
law 23956
subst 23929 23925 23462 23955 23957
+ 23915 1
+ 51 23687
= 23959 23960
spec 4102 23648 4103
spec 23961 23919 23962
subst 23924 23926 23463 23958 23963
* 51 23913
* 298 23913
+ 23965 23966
* 51 23915
* 4098 23915
+ 23968 23969
= 23970 1
+ 23913 23966
+ 23915 23969
= 23973 23959
= 23969 1
+ 1 23456
+ 23913 23976
+ 5 23472
+ 23915 23978
= 23979 1
+ 23648 23976
+ 51 23981
+ 23652 23978
+ 51 23983
= 23984 298
= 23983 1
+ 23447 23976
+ 1 23987
+ 365 23978
+ 5 23989
= 23990 8
spec 23681 23456 23682
refl 23988
law 23993
subst 23991 23987 23657 23992 23994
spec 23688 23976 23689
subst 23986 23988 23918 23995 23996
refl 23982
law 23998
subst 23985 23981 23918 23997 23999
spec 23961 23976 23962
subst 23980 23982 23919 24000 24001
* 1 23913
+ 23965 24003
* 5 23915
+ 23968 24005
= 24006 1
+ 23913 24003
+ 23915 24005
= 24009 23959
= 24005 1
+ 52 23730
+ 3440 23732
= 24013 1
+ 1 23730
+ 5 23732
= 24016 8
refl 24015
law 24018
subst 24017 23730 23456 23739 24019
+ 1 23732
= 24013 24021
refl 24012
law 24023
subst 24022 52 1 3493 24024
subst 24014 24015 23976 24020 24025
spec 10438 23648 10440
subst 24011 24012 23976 24026 24027
refl 24008
law 24029
subst 24010 24003 23976 24028 24030
+ 1 24005
= 24006 24032
= 23968 1
+ 350 23771
+ 350 23773
= 24036 1
+ 51 23771
+ 51 23773
= 24039 298
refl 24038
law 24041
subst 24040 23771 23648 23800 24042
= 24036 23804
refl 24035
law 24045
subst 24044 350 51 4192 24046
subst 24037 24038 23913 24043 24047
spec 4204 23648 4210
subst 24034 24035 23913 24048 24049
refl 24004
law 24051
subst 24033 23965 23913 24050 24052
subst 24007 24008 23977 24031 24053
spec 4227 23913 8616
subst 23975 24004 23977 24054 24055
subst 23975 23977 23919 24002 24056
refl 23972
law 24058
subst 23974 23966 23919 24057 24059
+ 1 23969
= 23970 24061
refl 23967
law 24063
subst 24062 23965 23913 24050 24064
subst 23971 23972 23920 24060 24065
* 11417 1
+ 55 4225
= 24067 24068
spec 4228 298 4229
spec 24069 23913 24070
subst 23917 23967 23920 24066 24071
subst 23917 23920 23463 23964 24072
* 208 1
s 24074
* 4096 24075
* 11417 23453
= 24077 24067
= 23453 1
+ 23648 51
+ 23652 51
= 24081 1
+ 51 23447
+ 1 24083
spec 9754 23447 9756
+ 23447 51
+ 1 24086
+ 365 51
+ 5 24088
= 24089 8
= 374 23850
spec 15 23447 3177
spec 24091 51 24092
refl 24087
law 24094
subst 24090 24086 24083 24093 24095
spec 23688 51 23689
subst 24082 24087 24084 24096 24097
subst 24082 24084 23913 24085 24098
s 23648
= 1 24081
+ 23648 0
s 24102
+ 23652 0
s 24104
= 24105 208
add0 23648
law 24107
refl 24103
law 24109
subst 24106 24102 23648 24108 24110
addS 23648 0
law 24112
subst 24082 24103 24100 24111 24113
refl 24080
law 24115
subst 24101 24080 24100 24114 24116
= 23453 208
= 23452 1
* 298 1
* 4098 5
= 24121 1
+ 55 23447
+ 1304 365
= 24124 23850
refl 24123
law 24126
subst 24125 55 1 20911 24127
spec 4227 1 8616
subst 24122 24123 23648 24128 24129
= 23452 64
refl 24074
law 24132
subst 24131 208 298 3886 24133
subst 24119 24120 23648 24130 24134
refl 24075
law 24136
subst 24118 24074 23648 24135 24137
subst 24079 24100 24080 24117 24138
subst 24079 24080 23913 24099 24139
refl 24076
law 24141
subst 24078 24075 23913 24140 24142
* 1 23453
= 23454 24144
* 11406 24075
refl 24146
law 24147
subst 24145 11406 4096 11494 24148
subst 23455 24076 23914 24143 24149
subst 23455 23914 23463 24073 24150
subst 23455 23463 23466 23912 24151
subst 23450 208 5 23451 24152
mp 23443 23444 24153
intro 24154
mp 23440 3177 24155
intro 24156
gen 24157
mp 211 23433 24158
intro 24159
dne 24160
intro 24161
gen 24162
mp 1459 23431 24163
intro 24164
imp 1440 89
all 24166
= 19356 17
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 1676 24172
imp 24173 89
imp 24174 89
all 24175
imp 24176 89
spec 572 8666 3177
spec 24177 17 24178
imp 1684 89
all 24180
imp 24181 89
spec 24180 1 3177
imp 19363 1684
* 1483 1
+ 24185 5
= 24186 1009
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
imp 16884 24191
imp 24192 89
imp 24193 16893
all 24194
= 1433 1604
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 1328 24200
imp 24201 89
= 1604 1330
imp 24203 89
all 24204
imp 24205 89
imp 24206 89
imp 1328 24207
imp 24208 89
imp 24202 24209
all 24210
all 24211
spec 1444 127 3177
spec 24212 17 24213
spec 24195 5 24214
spec 24184 1 24215
mp 1440 24216 3177
mp 1337 24183 24217
intro 24218
mp 24182 3177 24219
intro 24220
gen 24221
mp 24167 24179 24222
intro 24223
dne 24224
gen 24225
gen 24226
gen 24227
mp 1451 24165 24228
intro 24229
mp 1439 3177 19502
intro 24231
dne 24232
mp 1328 3177 24233
mp 1437 3177 3177
intro 24235
intro 24236
mp 1439 3177 24237
intro 24238
dne 24239
spec 1558 1 3177
= 764 1
= 1 19515
subst 24243 1433 142 3177 19523
subst 24242 1433 1330 19524 24244
mp 1331 24241 24245
intro 24246
mp 1560 3177 24247
intro 24248
gen 24249
mp 1436 24240 24250
intro 24251
dne 24252
mp 1334 24234 24253
intro 24254
intro 24255
gen 24256
gen 24257
gen 24258
gen 24259
mp 1445 24230 24260
intro 24261
= 8 394
imp 24263 89
all 24264
imp 24265 89
imp 24266 258
imp 302 24267
all 24268
imp 24269 1421
imp 24270 89
imp 24271 89
imp 302 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
imp 1429 24277
all 24278
imp 711 258
imp 302 24280
all 24281
imp 24282 215
imp 24283 89
imp 24284 89
imp 302 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
ind 1429
= 59 183
imp 24292 89
all 24293
imp 24294 89
imp 711 24295
imp 302 24296
all 24297
imp 117 89
imp 24298 24299
imp 24300 89
imp 24301 89
imp 554 24302
imp 24303 89
spec 24288 208 3177
mp 554 3177 22726
= 298 0
imp 24307 89
all 24308
imp 24309 89
spec 196 0 3177
spec 3850 1 3851
spec 3849 0 24312
mp 302 24313 3177
mp 711 24314 3177
mp 24310 24311 24315
intro 24316
dne 24317
intro 24318
intro 24319
gen 24320
mp 24298 3177 24321
mp 117 24322 11992
intro 24323
mp 24301 24306 24324
intro 24325
mp 24304 24305 24326
intro 24327
mp 24290 24291 24328
= 8 434
imp 24330 89
all 24331
imp 24332 89
imp 24333 258
imp 302 24334
all 24335
imp 1695 89
imp 24336 24337
imp 24338 89
imp 24339 89
imp 302 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
* 5 183
= 298 24346
imp 24347 89
all 24348
imp 24349 89
* 17 394
= 59 24351
imp 24352 89
all 24353
imp 24354 89
imp 24266 24355
imp 302 24356
all 24357
= 128 24346
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
imp 24358 24363
imp 24364 89
imp 24365 89
imp 24350 24366
imp 24367 89
spec 24343 23890 3177
= 298 183
imp 24370 89
all 24371
imp 24372 89
spec 1404 1 3177
spec 1403 6 24374
mp 302 24375 3177
spec 554 5 3177
mp 24373 24376 24377
mp 24350 3177 24378
imp 7883 89
spec 13832 183 13834
imp 1474 510
imp 302 24382
spec 24383 1 3177
mp 302 24384 3177
spec 246 17 14592
spec 224 183 22107
mp 24266 24387 3177
mp 24380 24388 3177
mp 559 24386 24389
mp 1417 24385 24390
mp 258 24381 24391
mp 24355 3177 24392
intro 24393
= 64 24346
spec 24353 5 3177
= 6184 24351
subst 261 1 183 3177 4786
* 1 394
= 560 24399
spec 66 183 3177
spec 24400 5 24401
subst 24397 183 1 24398 24402
mp 24395 24396 24403
intro 24404
mp 24355 3177 24405
intro 24406
mp 24380 24394 24407
intro 24408
dne 24409
intro 24410
intro 24411
gen 24412
mp 24358 3177 24413
= 8 24346
imp 24415 89
all 24416
imp 24417 89
spec 18517 1 18518
spec 19884 23890 24419
mp 136 24420 3177
spec 308 1 3177
spec 307 6 24422
mp 24373 24423 24377
mp 24418 24421 24424
mp 24362 24414 24425
intro 24426
mp 24365 24379 24427
intro 24428
mp 24368 24369 24429
intro 24430
intro 24431
mp 136 3177 3177
intro 24433
intro 24434
mp 1422 3177 24435
intro 24436
dne 24437
mp 136 24432 24438
intro 24439
mp 1420 3177 3177
intro 24441
intro 24442
mp 1422 3177 24443
intro 24444
dne 24445
mp 1420 24440 24446
intro 24447
mp 1423 3177 3177
intro 24449
intro 24450
mp 1425 3177 24451
intro 24452
dne 24453
mp 1423 24448 24454
intro 24455
mp 1425 3177 18673
intro 24457
dne 24458
mp 302 24456 24459
intro 24460
mp 1426 24461 3177
mp 24345 3177 24462
intro 24463
gen 24464
mp 1428 3177 24465
intro 24466
dne 24467
intro 24468
gen 24469
mp 24279 24329 24470
gen 24471
mp 1431 24262 24472
intro 24473
= 742 602
imp 24475 89
all 24476
imp 24477 89
* 127 64
= 24479 69
spec 24476 64 3177
* 142 5576
= 24482 1
* 330 5
* 740 17
= 24485 6184
refl 24484
law 24487
subst 24486 330 17 3177 24488
= 1 24485
spec 14407 5 14408
subst 24490 24484 24479 24491 24488
subst 24483 24484 69 24489 24492
mp 24480 24481 24493
intro 24494
mp 24478 3177 24495
intro 24496
gen 24497
mp 333 3177 24498
intro 24499
dne 24500
intro 24501
gen 24502
gen 24503
gen 24504
mp 1413 24474 24505
intro 24506
+ 350 1
= 24508 69
imp 24509 89
all 24510
imp 24511 89
= 24508 5
imp 24513 89
all 24514
imp 24515 89
imp 24516 302
imp 354 24517
spec 3850 350 3851
spec 24518 59 24519
= 51 350
imp 4705 302
spec 125 51 3177
spec 24522 350 24523
= 1 350
refl 350
law 24526
subst 24525 350 51 4192 24527
mp 24521 24524 24528
mp 354 24520 24529
= 24508 163
imp 24531 89
all 24532
imp 24533 89
imp 302 24534
imp 597 24535
= 19954 740
imp 24537 89
all 24538
imp 24539 89
imp 123 24540
imp 1470 24541
all 24542
spec 19969 5 19970
spec 24543 51 24544
spec 24536 1 24545
mp 443 24546 3177
mp 302 24547 3177
mp 24512 24530 24548
intro 24549
intro 24550
gen 24551
gen 24552
mp 1405 24507 24553
intro 24554
= 0 1311
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 1309 24560
imp 24561 89
= 0 1355
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
imp 1353 24567
imp 24568 89
imp 2518 24569
imp 2518 89
= 0 1369
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 1368 24576
imp 24577 89
imp 24571 24578
imp 24579 89
imp 24570 24580
imp 24581 89
imp 18735 24582
imp 1322 24583
all 24584
all 24585
imp 24562 89
imp 24586 24587
imp 24588 89
imp 24589 89
imp 24562 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
spec 1394 0 3177
* 51 0
s 24597
= 298 24598
imp 24599 89
all 24600
imp 24601 89
* 1 24598
+ 24603 0
= 0 24604
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
imp 24602 24609
imp 24610 89
* 183 0
s 24612
= 7 24613
imp 24614 89
all 24615
imp 24616 89
* 1 24613
+ 24618 5
= 0 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24617 24624
imp 24625 89
* 1347 0
s 24627
= 1346 24628
imp 24629 89
all 24630
imp 24631 89
* 1 24628
+ 24633 6
= 0 24634
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
imp 24632 24639
imp 24640 89
imp 1842 24641
= 7 24628
imp 24643 89
all 24644
imp 24645 89
+ 24633 5
= 0 24647
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
imp 24646 24652
imp 24653 89
imp 1843 24654
imp 24655 89
imp 24642 24656
imp 24657 89
imp 24626 24658
imp 1322 24659
all 24660
all 24661
imp 24611 89
imp 24662 24663
imp 24664 89
imp 24665 89
imp 24611 24666
imp 24667 89
spec 24593 0 3177
= 4153 24598
spec 24600 0 3177
= 4153 1
= 1 24598
= 24598 208
mul0 51
law 24675
refl 24598
law 24677
subst 24674 24597 0 24676 24678
subst 24673 24598 51 24679 24678
subst 24672 51 24598 24680 4157
mp 24670 24671 24681
intro 24682
mp 24602 3177 24683
* 0 24598
+ 24685 0
= 0 24686
spec 24606 0 3177
= 1 24686
= 24686 1
+ 0 0
add0 0
law 24692
= 24686 3870
= 24685 1
* 0 51
spec 49 51 3177
= 24685 48
refl 24685
law 24699
subst 24698 24598 51 24679 24700
subst 24695 24696 0 24697 24701
refl 24686
law 24703
subst 24694 24685 0 24702 24704
subst 24690 24691 0 24693 24705
subst 24689 24686 0 24706 24704
mp 24687 24688 24707
intro 24708
mp 24608 24684 24709
intro 24710
mp 24611 3177 24711
mp 24662 3177 18763
mp 24611 24713 24711
intro 24714
mp 24665 24712 24715
intro 24716
mp 24668 24669 24717
intro 24718
mp 24595 24596 24719
intro 24720
gen 24721
mp 1397 24555 24722
intro 24723
+ 1305 1
= 24725 69
imp 24726 89
all 24727
imp 24728 89
= 7 1305
imp 24730 89
all 24731
imp 24732 89
= 184 16145
imp 24734 89
all 24735
imp 24736 89
+ 16145 1
= 24738 5
imp 24739 89
all 24740
imp 24741 89
imp 24742 201
imp 24737 24743
s 55
spec 5213 24745 5214
spec 24744 59 24746
= 208 24745
spec 10896 24745 10897
= 1 1305
= 1305 1
= 1305 208
refl 24745
law 24753
subst 24752 55 1 20911 24754
subst 24751 208 3864 3885 24755
subst 24751 3864 298 3866 24756
subst 24750 24745 298 24757 24754
subst 3839 298 24745 24758 3886
mp 24748 24749 24759
mp 24733 24747 24760
= 578 69
imp 24762 89
all 24763
imp 24764 89
= 24738 602
imp 24766 89
all 24767
imp 24768 89
= 603 5
imp 24770 89
all 24771
imp 24772 89
imp 24773 24742
imp 24769 24774
+ 16642 1
= 24776 17
imp 24777 89
all 24778
imp 24779 89
= 24776 5
imp 24781 89
all 24782
imp 24783 89
imp 123 24784
imp 24780 24785
all 24786
spec 140 24745 3177
spec 24787 59 24788
spec 24775 59 24789
= 24738 163
imp 24791 89
all 24792
imp 24793 89
imp 123 24794
imp 443 24795
imp 2350 24796
= 24738 740
imp 24798 89
all 24799
imp 24800 89
imp 123 24801
imp 443 24802
imp 2947 24803
all 24804
all 24797
all 24806
spec 455 51 3177
spec 24807 5 24808
spec 24805 1 24809
spec 24797 1 24810
mp 428 24811 3861
spec 14614 1 14615
mp 112 24813 5218
subst 206 0 1 3177 14620
mp 206 3177 24815
intro 24816
mp 5388 24814 24817
mp 302 24812 24818
mp 107 24819 21876
mp 24729 24790 24820
= 59 59
= 69 1
imp 24823 24773
spec 125 59 3177
spec 24824 59 24825
mp 24822 24826 7008
mp 24765 24821 24827
mp 24729 24761 24828
intro 24829
intro 24830
gen 24831
gen 24832
mp 1303 24724 24833
intro 24834
spec 1151 1 3177
mp 1143 24836 3177
subst 258 5 249 3177 3177
mp 702 24837 24838
intro 24839
intro 24840
intro 24841
gen 24842
gen 24843
mp 1295 24835 24844
intro 24845
= 51 1139
imp 24847 89
all 24848
imp 24849 89
spec 1274 1 3177
spec 1273 51 24851
spec 1148 1 3177
mp 1144 3177 3177
intro 24854
intro 24855
mp 1147 24853 24856
intro 24857
dne 24858
imp 4703 89
mp 264 3177 3177
intro 24861
intro 24862
mp 266 3177 24863
intro 24864
dne 24865
spec 263 249 24866
mp 698 3231 3177
mp 702 24867 24868
mp 530 3177 3177
intro 24870
intro 24871
mp 540 3177 24872
intro 24873
dne 24874
mp 530 4709 24875
mp 4704 24876 4712
intro 24877
mp 24860 24869 24878
subst 535 249 1 24879 4298
mp 535 3177 24880
intro 24881
mp 1115 24859 24882
mp 1143 24852 24883
* 249 0
+ 24885 51
= 51 24886
spec 24848 0 3177
= 1 24886
= 24886 1
+ 0 51
spec 3 51 3177
= 24886 3864
= 24885 1
* 4085 0
mul0 4085
law 24896
* 1 0
= 24885 24898
refl 24885
law 24900
subst 24899 249 4085 4166 24901
subst 24894 24895 0 24897 24902
refl 24886
law 24904
subst 24893 24885 0 24903 24905
subst 24890 24891 51 24892 24906
subst 24889 24886 51 24907 24905
mp 24887 24888 24908
intro 24909
mp 24850 24884 24910
intro 24911
intro 24912
gen 24913
mp 1289 24846 24914
intro 24915
imp 1193 89
mp 1195 3177 3177
intro 24918
intro 24919
mp 1197 3177 24920
intro 24921
dne 24922
imp 1421 1417
spec 221 5 3177
spec 24924 17 24925
mp 24917 24926 3177
mp 132 24923 24927
subst 261 1 0 24928 4786
= 0 24691
= 0 694
imp 24931 89
spec 24932 0 3177
= 1 24691
refl 24691
law 24935
subst 24934 24691 0 24693 24936
mp 24930 24933 24937
intro 24938
subst 698 0 1 24929 24939
mp 698 3177 24940
intro 24941
imp 22731 1190
imp 147 206
imp 24944 89
imp 24943 24945
imp 24946 89
imp 24947 698
= 127 1139
imp 24949 89
all 24950
imp 24951 89
imp 24952 1156
imp 1156 24952
imp 24954 89
imp 24953 24955
imp 24956 89
all 24948
imp 24958 24957
imp 24957 24958
imp 24960 89
imp 24959 24961
imp 14578 1471
imp 18514 206
imp 24964 89
imp 24963 24965
imp 24966 89
imp 24967 698
all 24968
= 142 1139
imp 24970 89
all 24971
imp 24972 89
imp 24973 1143
imp 1143 24973
imp 24975 89
imp 24974 24976
imp 24977 89
imp 24969 24978
imp 24978 24969
imp 24980 89
imp 24979 24981
imp 24982 89
imp 1474 24983
spec 1270 17 3177
spec 24984 5 24985
mp 1193 24986 3177
mp 24960 3177 3177
intro 24988
intro 24989
mp 24962 24987 24990
intro 24991
dne 24992
mp 24953 3177 3835
mp 24954 24994 3835
intro 24995
mp 24957 24993 24996
spec 24948 1 24997
mp 1198 24998 3177
mp 698 3177 24999
intro 25000
mp 24917 24942 25001
intro 25002
dne 25003
intro 25004
gen 25005
intro 25006
intro 25007
gen 25008
gen 25009
mp 1275 24916 25010
intro 25011
imp 1216 89
imp 25013 1156
imp 1156 25013
imp 25015 89
imp 25014 25016
spec 1148 5 3177
mp 25015 3177 3177
intro 25019
intro 25020
mp 25017 25018 25021
intro 25022
dne 25023
mp 1156 25024 3177
imp 14496 1414
imp 19882 206
imp 25027 89
imp 25026 25028
imp 25029 89
imp 25030 698
all 25031
imp 3199 698
imp 698 3199
imp 25034 89
imp 25033 25035
imp 25036 89
imp 25032 25037
imp 25037 25032
imp 25039 89
imp 25038 25040
imp 25041 89
imp 1417 25042
spec 1251 5 3177
spec 25043 1 25044
mp 219 25045 3177
mp 1245 3177 3177
intro 25047
intro 25048
mp 1248 25046 25049
intro 25050
dne 25051
mp 1244 25052 3177
mp 1218 3177 3177
intro 25054
intro 25055
mp 1220 25053 25056
intro 25057
dne 25058
mp 698 25059 3177
mp 1216 25025 25060
intro 25061
mp 1115 24859 25062
intro 25063
mp 1259 3177 25064
mp 25014 3177 3177
intro 25066
intro 25067
mp 25017 25018 25068
intro 25069
dne 25070
mp 1145 3177 3177
intro 25072
intro 25073
mp 1147 24853 25074
intro 25075
dne 25076
mp 1143 25077 3177
mp 1217 3177 3177
intro 25079
intro 25080
mp 1220 25053 25081
intro 25082
dne 25083
mp 1216 25084 3177
mp 698 25078 25085
intro 25086
mp 25013 25071 25087
intro 25088
mp 1260 25065 25089
intro 25090
intro 25091
mp 1264 3177 25092
mp 1246 3177 3177
intro 25094
intro 25095
mp 1248 25046 25096
intro 25097
dne 25098
spec 1257 1 3177
mp 1253 3177 3177
intro 25101
intro 25102
mp 1256 25100 25103
intro 25104
dne 25105
mp 1216 25025 3177
intro 25107
mp 1260 3177 3177
intro 25109
intro 25110
mp 1262 3177 25111
intro 25112
dne 25113
mp 1143 25114 3177
mp 1156 25108 25115
intro 25116
mp 1178 25106 25117
intro 25118
mp 1217 3177 25119
imp 1156 89
imp 25121 1216
imp 1216 25121
imp 25123 89
imp 25122 25124
spec 1257 5 3177
mp 25122 3177 3177
intro 25127
intro 25128
mp 25125 25126 25129
intro 25130
dne 25131
mp 698 25078 3177
intro 25133
mp 1259 3177 3177
intro 25135
intro 25136
mp 1262 3177 25137
intro 25138
dne 25139
mp 1156 25140 3177
mp 1143 25134 25141
intro 25142
mp 25121 25132 25143
intro 25144
mp 1218 25120 25145
intro 25146
mp 1221 25099 25147
intro 25148
mp 1265 25093 25149
intro 25150
intro 25151
gen 25152
gen 25153
mp 1271 25012 25154
intro 25155
mp 1115 24859 3177
mp 1143 3177 25157
intro 25158
dne 25159
intro 25160
mp 1253 3177 25161
intro 25134
mp 1254 25162 25163
intro 25164
gen 25165
mp 1258 25156 25166
intro 25167
imp 25030 89
all 25169
imp 25170 89
spec 1202 5 3177
spec 25171 1 25172
imp 3199 1216
imp 1216 3199
imp 25175 89
imp 25174 25176
imp 25177 89
+ 142 1124
+ 127 677
= 25179 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 25187 25178
imp 25178 25187
imp 25189 89
imp 25188 25190
+ 764 1124
= 25192 1205
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
= 142 694
imp 25200 89
all 25201
imp 25202 89
imp 25203 698
imp 698 25203
imp 25205 89
imp 25204 25206
imp 25207 89
imp 25199 25208
imp 25208 25199
imp 25210 89
imp 25209 25211
imp 25212 89
spec 1227 17 3177
spec 25213 5 25214
mp 25188 3177 3177
intro 25216
intro 25217
mp 25191 25215 25218
intro 25219
dne 25220
+ 142 677
= 1204 25222
imp 25223 89
all 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
= 25179 1205
imp 25230 89
all 25231
imp 25232 89
imp 25233 89
all 25234
imp 25235 89
+ 17 1124
= 25237 25222
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
all 25242
imp 25243 89
imp 25236 25244
= 25237 25180
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
all 25250
imp 25251 89
imp 1212 25252
all 25253
spec 762 249 3177
spec 25254 5 25255
spec 25245 17 25256
imp 25229 702
imp 702 25229
imp 25259 89
imp 25258 25260
+ 764 677
= 25179 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
all 25267
imp 25268 89
imp 25269 702
imp 702 25269
imp 25271 89
imp 25270 25272
imp 25273 89
imp 1190 25274
= 25192 25180
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25282 702
imp 702 25282
imp 25284 89
imp 25283 25285
imp 25286 89
imp 133 25287
all 25288
imp 25187 702
imp 702 25187
imp 25291 89
imp 25290 25292
imp 25293 89
imp 120 25294
all 25295
all 25296
spec 1241 249 3177
spec 25297 5 25298
spec 25289 17 25299
spec 25275 1 25300
mp 1194 3177 3177
intro 25302
intro 25303
mp 1197 3177 25304
intro 25305
dne 25306
mp 1193 25307 3177
mp 216 25301 25308
mp 25259 3177 3177
intro 25310
intro 25311
mp 25261 25309 25312
intro 25313
dne 25314
spec 24948 1 3177
mp 1198 25316 3177
mp 698 3231 25317
mp 702 25315 25318
mp 25229 25257 25319
mp 25187 25221 25320
mp 25178 3177 25321
intro 25322
gen 25323
mp 1200 25173 25324
intro 25325
dne 25326
intro 25327
mp 1245 3177 25328
mp 25258 3177 3177
intro 25330
intro 25331
mp 25261 25309 25332
intro 25333
dne 25334
= 25237 25262
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25199 25342
spec 25254 17 25255
spec 25343 5 25344
mp 25189 3177 3177
intro 25346
intro 25347
mp 25191 25215 25348
intro 25349
dne 25350
mp 25178 25351 3177
mp 25187 25345 25352
mp 25229 25335 25353
mp 702 3948 25354
intro 25355
gen 25356
intro 25357
mp 1246 25329 25358
intro 25359
intro 25360
gen 25361
gen 25362
mp 1252 25168 25363
intro 25364
+ 148 846
= 855 25366
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 25373 1232
imp 1232 25373
imp 25375 89
imp 25374 25376
+ 18213 1012
= 1011 25378
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 25385 5421
imp 5421 25385
imp 25387 89
imp 25386 25388
imp 25389 89
+ 877 5744
= 15039 25391
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
imp 25398 11912
imp 11912 25398
imp 25400 89
imp 25399 25401
imp 25402 89
all 25403
spec 892 127 3177
spec 25404 17 25405
spec 25390 1 25406
mp 25374 3177 3177
intro 25408
intro 25409
mp 25377 25407 25410
intro 25411
dne 25412
= 1 150
refl 25
law 25415
subst 25414 25 5 3177 25416
subst 15032 5 25 25417 3177
mp 25373 25413 25418
intro 25419
mp 1233 3177 25420
mp 25375 3177 3177
intro 25422
intro 25423
mp 25377 25407 25424
intro 25425
dne 25426
mp 1232 25427 3177
subst 15032 25 5 3177 25428
intro 25429
mp 1234 25421 25430
intro 25431
intro 25432
gen 25433
gen 25434
gen 25435
gen 25436
mp 1242 25365 25437
intro 25438
+ 0 677
= 25237 25440
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
all 25445
imp 25446 89
imp 25447 702
spec 738 249 3177
spec 25448 1 25449
= 1204 25440
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
imp 25236 1212
imp 25229 25458
imp 1212 25236
imp 25187 25460
all 25461
all 25462
spec 944 249 3177
spec 25463 1 25464
spec 25462 5 25465
spec 25459 0 25466
spec 25245 1 25256
mp 1212 25468 3177
mp 25252 25467 25469
imp 702 25447
spec 875 249 3177
spec 25471 5 25472
imp 1216 3218
imp 3218 1216
imp 25475 89
imp 25474 25476
spec 707 5 3177
mp 25474 3177 3177
intro 25479
intro 25480
mp 25477 25478 25481
intro 25482
dne 25483
mp 1216 25484 3177
mp 3218 25473 25485
mp 25457 25470 25486
mp 25447 25450 25487
mp 702 3948 25488
intro 25489
mp 1217 3177 25490
mp 25475 3177 3177
intro 25492
intro 25493
mp 25477 25478 25494
intro 25495
dne 25496
spec 25448 5 25449
imp 1212 25199
imp 25282 25499
all 25500
spec 25463 5 25464
spec 25501 1 25502
spec 25461 0 25503
spec 25254 1 25255
spec 25253 5 25505
mp 25252 25506 25469
mp 1212 25504 25507
spec 25471 1 25472
mp 702 25509 24868
mp 25447 25508 25510
mp 25457 25498 25511
mp 3218 25497 25512
intro 25513
mp 1218 25491 25514
intro 25515
intro 25516
mp 1222 3177 25517
+ 51 1124
= 25519 1205
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
+ 51 677
= 1204 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
= 25179 25527
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
all 25539
imp 25540 89
imp 25526 25236
imp 25541 25542
spec 25501 51 25502
spec 25543 1 25544
imp 667 515
= 678 127
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 676 25551
imp 25552 89
imp 672 25553
imp 25554 89
imp 25546 25555
imp 25556 89
imp 25557 89
all 25558
imp 1099 89
all 25560
imp 25561 89
spec 665 5 3177
spec 25562 249 25563
imp 667 630
= 678 142
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 676 25570
imp 25571 89
imp 672 25572
imp 25573 89
imp 25565 25574
imp 25575 89
imp 25576 259
imp 3199 89
all 25577
imp 25578 25579
imp 25579 25578
imp 25581 89
imp 25580 25582
spec 1122 17 3177
mp 25580 3177 3177
intro 25585
intro 25586
mp 25583 25584 25587
intro 25588
dne 25589
mp 25578 25590 3177
spec 25577 1 25591
mp 25557 25592 3177
spec 25253 17 25505
imp 25576 25342
spec 14920 249 14921
spec 25595 1 25596
mp 25557 25597 3177
mp 25244 25594 25598
subst 25199 1 51 25593 25599
mp 25541 3177 25600
intro 25601
gen 25602
mp 25559 25564 25603
intro 25604
dne 25605
mp 25534 25545 25606
= 25237 25527
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
spec 25253 51 25505
imp 689 89
all 25616
spec 664 249 14568
imp 25557 259
all 25619
imp 25013 25620
imp 25620 25013
imp 25622 89
imp 25621 25623
spec 1122 5 3177
mp 25621 3177 3177
intro 25626
intro 25627
mp 25624 25625 25628
intro 25629
dne 25630
mp 25175 3177 3177
intro 25632
intro 25633
mp 25177 3177 25634
intro 25635
dne 25636
mp 1216 25637 3177
mp 3199 3177 25638
intro 25639
mp 25013 25631 25640
spec 25619 1 25641
mp 689 25642 3177
imp 25557 25244
imp 1099 15016
all 25645
spec 840 5 3177
spec 25646 249 25647
spec 25644 1 25648
mp 689 25649 3177
mp 25252 25506 25650
subst 25236 1 51 25643 25651
mp 25534 3177 25652
intro 25653
gen 25654
mp 25617 25618 25655
intro 25656
dne 25657
mp 25614 25615 25658
mp 25526 25607 25659
mp 1212 3177 25660
intro 25661
+ 0 1124
= 25663 1205
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
= 25179 25440
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
all 25675
imp 25676 89
imp 25670 25236
imp 25677 25678
spec 25501 0 25502
spec 25679 1 25680
mp 25457 25681 25486
spec 25253 0 25505
mp 1220 3177 25081
intro 25684
dne 25685
mp 1216 25686 3177
mp 698 3231 25687
mp 702 25509 25688
mp 25447 25683 25689
mp 25670 25682 25690
mp 1212 3177 25691
intro 25692
mp 25013 25662 25693
intro 25694
dne 25695
intro 25696
mp 1223 25518 25697
intro 25698
gen 25699
gen 25700
mp 1228 25439 25701
intro 25702
spec 24924 1 24925
mp 215 25704 3177
imp 24947 89
all 25706
imp 25707 89
spec 25706 1 3177
mp 1194 3177 3835
mp 132 3177 3177
intro 25711
dne 25712
intro 25713
mp 1195 25710 25714
intro 25715
mp 1198 25709 25716
intro 25717
mp 25708 3177 25718
intro 25719
gen 25720
mp 218 25705 25721
intro 25722
dne 25723
mp 1201 3177 25724
intro 25725
= 3870 5
imp 219 25727
= 0 0
imp 123 25729
imp 25730 89
imp 25728 25731
imp 25732 89
spec 1199 0 3177
= 3872 1
spec 229 1 3177
spec 228 5 25736
mp 219 25737 3177
mp 123 25738 3177
subst 25735 1 5 25739 3876
intro 25740
mp 25728 3177 25741
intro 14620
mp 25730 25742 25743
intro 25744
mp 25733 25734 25745
intro 25746
mp 1201 3177 25747
intro 25748
mp 215 25726 25749
intro 25750
dne 25751
gen 25752
gen 25753
mp 1203 25703 25754
intro 25755
= 250 1165
imp 25757 89
all 25758
imp 25759 89
imp 1170 254
imp 25760 25761
imp 123 254
imp 428 25763
all 25764
spec 140 249 3177
spec 25765 1165 25766
spec 25762 1 25767
= 250 6
imp 25769 89
all 25770
imp 25771 89
imp 302 25772
spec 190 51 3177
spec 25773 249 25774
mp 672 25775 3854
mp 25760 25768 25776
mp 1170 25777 3177
mp 254 4777 25778
mp 4705 25779 4787
intro 25780
mp 260 5226 25781
imp 3184 89
spec 3183 1 3177
spec 1159 1 3177
spec 1158 5 25785
mp 3218 3177 25485
intro 25787
mp 25013 25071 25788
mp 1156 25786 25789
mp 258 25790 3177
mp 1143 7023 25791
intro 25792
mp 1180 3926 25793
intro 25794
mp 1183 25784 25795
intro 25796
intro 25797
mp 258 25798 7028
intro 25799
mp 267 25800 7033
intro 25801
mp 543 25802 3177
mp 25783 3177 25803
intro 25804
gen 25805
mp 545 25782 25806
intro 25807
dne 25808
mp 1186 3177 25809
intro 25810
= 249 5
= 249 1
imp 25813 89
imp 1170 25814
spec 204 249 3177
spec 25815 5 25816
mp 3188 25817 3177
= 1 1124
subst 4390 51 1 4787 4309
refl 677
law 25821
subst 25819 677 249 25820 25822
subst 25813 677 5 3177 25823
mp 25812 25818 25824
intro 25825
mp 260 5226 25826
imp 1587 1178
imp 25828 89
imp 25829 89
imp 267 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
spec 25833 1 3177
imp 338 291
imp 1069 25837
spec 341 5 15614
spec 25838 17 25839
mp 258 25840 3177
* 5 249
= 25842 17
spec 1067 249 3177
* 17 249
= 25845 1
+ 5 5
* 249 17
= 1 25848
= 25848 1
* 4085 5
* 4085 17
= 25852 1
+ 1304 1304
+ 7084 7084
= 25855 1
+ 5 1304
+ 17 7084
= 25858 25
refl 25857
law 25860
subst 25859 1304 5 8677 25861
= 25855 10458
refl 25854
law 25864
subst 25863 1304 5 8677 25865
subst 25856 25857 25847 25862 25866
spec 4224 5 4230
subst 25853 25854 25847 25867 25868
= 25848 6184
refl 1124
law 25871
subst 25870 249 4085 4166 25872
subst 25850 25851 25847 25869 25873
subst 25849 1124 25847 25874 25872
* 5 4085
* 17 4085
= 25877 1
+ 3440 3440
+ 13847 13847
= 25880 1
+ 5 3440
+ 17 13847
= 25883 25
refl 25882
law 25885
subst 25884 3440 5 3441 25886
+ 1 13847
= 25880 25888
refl 25879
law 25890
subst 25889 3440 5 3441 25891
subst 25881 25882 25847 25887 25892
spec 20438 51 20439
subst 25878 25879 25847 25893 25894
= 25845 70
refl 25842
law 25897
subst 25896 249 4085 4166 25898
subst 25846 25876 25847 25895 25899
subst 25846 25847 1124 25875 25900
subst 25846 1124 17 3177 25901
mp 25843 25844 25902
intro 25903
mp 1069 25841 25904
mp 510 3177 25905
spec 1163 1 3177
mp 267 25907 3177
= 1172 127
imp 25909 89
all 25910
imp 25911 89
= 1172 142
imp 25913 89
all 25914
imp 25915 89
spec 25914 1 3177
* 1171 5
= 25918 1
* 249 59
* 249 69
= 25921 1
= 25921 677
refl 25920
law 25924
subst 25923 59 17 3177 25925
subst 25922 25848 127 3177 25926
= 1 25921
* 249 64
= 25929 25918
subst 515 5 249 3177 4824
* 249 1124
= 25932 1
+ 1 694
+ 1 25934
= 1 25918
* 4087 1
* 4087 5
= 25938 1
* 4086 1
+ 55 25940
* 4086 5
+ 1304 25942
= 25943 1
+ 1 25940
+ 5 25942
= 25946 8
= 25942 1
+ 55 4222
+ 1304 25851
= 25950 1
+ 1 4222
+ 5 25851
= 25953 8
= 25851 1
= 25854 1
+ 1 55
= 25857 8
refl 25957
law 25959
subst 25958 55 1 20911 25960
= 25854 23869
refl 4223
law 25963
subst 25962 55 1 20911 25964
subst 25956 25957 694 25961 25965
spec 4224 1 4230
subst 25955 4223 694 25966 25967
refl 25952
law 25969
subst 25954 4222 694 25968 25970
+ 1 25851
= 25950 25972
refl 25949
law 25974
subst 25973 55 1 20911 25975
subst 25951 25952 25934 25971 25976
= 25940 25949
spec 4228 4085 4229
spec 25978 1 25979
subst 25948 25949 25934 25977 25980
refl 25945
law 25982
subst 25947 25940 25934 25981 25983
+ 1 25942
= 25943 25985
refl 25941
law 25987
subst 25986 55 1 20911 25988
subst 25944 25945 25935 25984 25989
= 25937 25941
spec 4228 4086 4229
spec 25991 1 25992
subst 25939 25941 25935 25990 25993
= 25918 64
refl 1172
law 25996
subst 25995 1171 4087 4176 25997
subst 25919 25937 25935 25994 25998
subst 25936 1172 25935 25999 25997
* 4085 694
* 4085 25847
= 26002 1
+ 694 694
+ 25847 1
+ 5 8
= 26005 26006
spec 22 1 9767
spec 26007 694 26008
* 51 694
+ 26010 26010
* 51 25847
+ 26012 26012
= 26013 1
+ 694 26010
+ 25847 26012
= 26016 26005
= 26012 1
spec 4207 1 23798
subst 26018 4223 694 25966 26019
refl 26015
law 26021
subst 26017 26010 694 26020 26022
+ 1 26012
= 26013 26024
refl 26011
law 26026
subst 26025 26010 694 26020 26027
subst 26014 26015 26004 26023 26028
spec 4224 694 4230
subst 26003 26011 26004 26029 26030
subst 26003 26004 25935 26009 26031
* 4085 677
* 4085 1124
= 26034 4222
= 1124 1
= 1124 64
subst 26037 249 4085 4166 25822
subst 26036 4222 694 25968 26038
refl 26033
law 26040
subst 26035 677 694 26039 26041
* 1 1124
= 25932 26043
* 249 677
refl 26045
law 26046
subst 26044 249 4085 4166 26047
subst 25933 26033 26001 26042 26048
subst 25933 26001 25935 26032 26049
subst 25933 25935 1172 26000 26050
subst 25930 249 5 25931 26051
subst 25928 25920 1172 26052 25925
subst 25919 25920 127 25927 26053
mp 25909 25917 26054
intro 26055
mp 25916 3177 26056
intro 26057
gen 26058
mp 257 3177 26059
intro 26060
dne 26061
mp 25912 3177 26062
intro 26063
mp 1161 25908 26064
mp 1143 25906 26065
intro 26066
mp 3179 3926 26067
intro 26068
mp 3182 25836 26069
intro 26070
intro 26071
mp 258 26072 7028
intro 26073
mp 267 26074 7033
intro 26075
mp 543 26076 3177
mp 25835 3177 26077
intro 26078
gen 26079
mp 545 25827 26080
intro 26081
dne 26082
mp 25783 3177 26083
intro 26084
gen 26085
mp 701 3177 26086
intro 26087
dne 26088
mp 1186 3177 26089
intro 26090
mp 1150 25811 26091
intro 26092
dne 26093
intro 26094
intro 26095
gen 26096
mp 1189 25756 26097
intro 26098
intro 24883
intro 26100
gen 26101
mp 1164 26099 26102
intro 26103
imp 338 702
imp 3203 26105
spec 3221 5 3222
spec 26106 1 26107
mp 3218 26108 25485
mp 291 26109 3177
mp 702 24837 26110
intro 26111
mp 25013 25071 26112
intro 26113
intro 26114
gen 26115
gen 26116
mp 1160 26104 26117
intro 26118
mp 702 3948 3177
mp 698 25078 26120
intro 26121
intro 26122
gen 26123
mp 1152 26119 26124
intro 26125
imp 667 206
+ 1124 1
= 26128 17
imp 26129 89
imp 676 26130
imp 26131 89
imp 26132 89
all 26133
imp 26134 89
imp 672 26135
imp 26136 89
imp 26127 26137
imp 26138 89
imp 26139 89
all 26140
spec 628 1 3177
spec 627 249 26142
= 17 1125
spec 24950 5 3177
+ 25848 51
= 1 26146
= 26146 1
imp 667 292
+ 25848 1
= 26150 127
imp 26151 89
imp 676 26152
imp 26153 89
imp 26154 89
all 26155
imp 26156 89
imp 672 26157
imp 26158 89
imp 26149 26159
imp 26160 89
imp 667 592
* 249 127
+ 26163 1
= 26164 142
imp 26165 89
imp 676 26166
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
imp 672 26171
imp 26172 89
imp 26162 26173
imp 26174 89
imp 25576 26151
imp 26175 26176
= 26150 764
imp 26178 89
imp 676 26179
imp 26180 89
imp 26181 89
all 26182
imp 26183 89
imp 672 26184
imp 26185 89
imp 26149 26186
imp 26187 89
imp 667 2948
= 678 764
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
imp 676 26194
imp 26195 89
imp 672 26196
imp 26197 89
imp 26189 26198
imp 26199 89
= 26128 142
imp 26200 26201
imp 26188 26202
all 26203
= 603 1009
imp 26205 89
imp 601 26206
imp 26207 89
imp 26208 89
all 26209
imp 26210 89
imp 597 26211
imp 26212 89
imp 593 26213
imp 26214 89
imp 592 3667
= 632 1009
imp 26217 89
all 26218
imp 26219 89
imp 26220 89
imp 577 26221
imp 26222 89
imp 597 26223
imp 26224 89
imp 26216 26225
imp 26226 89
= 578 764
imp 26227 26228
imp 26215 26229
all 26230
all 26231
spec 828 17 3177
spec 26232 249 26233
spec 26204 5 26234
spec 26177 1 26235
mp 26161 26236 3177
mp 25557 26237 3177
= 26146 26150
subst 261 1 51 25593 4786
refl 1125
law 26241
subst 26239 51 1 26240 26242
subst 26148 26128 17 26238 26243
subst 26147 1125 17 26244 26242
mp 26144 26145 26245
intro 26246
mp 24952 3177 26247
intro 26248
gen 26249
mp 25559 25564 26250
intro 26251
dne 26252
mp 1156 3177 26253
intro 26254
gen 26255
mp 26141 26143 26256
intro 26257
dne 26258
intro 26259
mp 1144 3177 26260
subst 515 5 1139 3177 4824
spec 1137 1 3177
subst 1115 1139 5 26262 26263
mp 25013 3177 26264
intro 26265
gen 26266
mp 1142 3177 26267
intro 26268
dne 26269
intro 26270
mp 1145 26261 26271
intro 26272
gen 26273
mp 1149 26126 26274
intro 26275
spec 1131 1 3177
imp 1136 1130
imp 1130 1136
imp 26279 89
imp 26278 26280
spec 707 1139 3177
mp 26278 3177 3177
intro 26283
intro 26284
mp 26281 26282 26285
intro 26286
dne 26287
mp 1136 26288 3177
mp 1130 26277 26289
intro 26290
gen 26291
mp 1138 26276 26292
intro 26293
= 677 26146
imp 26295 89
spec 1128 5 3177
spec 26296 1 26297
mp 1126 26298 3177
mp 89 3177 26299
intro 26300
gen 26301
mp 1128 3177 26302
intro 26303
dne 26304
intro 26305
gen 26306
mp 1132 26294 26307
intro 26308
imp 219 89
s 26146
+ 26311 1
= 26312 26146
imp 26313 89
all 26314
imp 26315 89
spec 196 1125 3177
+ 26146 1
= 26318 26146
imp 26319 89
all 26320
imp 26321 89
+ 26163 51
s 26323
+ 26324 1
= 26325 26323
imp 26326 89
all 26327
imp 26328 89
+ 26323 1
= 26330 5
imp 26331 89
all 26332
imp 26333 89
= 26325 5
imp 26335 89
all 26336
imp 26337 89
imp 26334 26338
imp 26329 26339
* 249 142
+ 26341 51
s 26342
+ 26343 1
= 26344 17
imp 26345 89
all 26346
imp 26347 89
= 26344 5
imp 26349 89
all 26350
imp 26351 89
imp 123 26352
imp 26348 26353
all 26354
s 1125
spec 140 26356 3177
spec 26355 1125 26357
spec 26340 1125 26358
* 249 183
+ 26360 1
= 26361 26146
imp 26362 89
all 26363
imp 26364 89
= 26312 26360
imp 26366 89
all 26367
imp 26368 89
* 249 394
= 26325 26370
imp 26371 89
all 26372
imp 26373 89
+ 26370 1
= 26375 5
imp 26376 89
all 26377
imp 26378 89
imp 26379 26338
imp 26374 26380
* 249 6
spec 26355 26382 26357
spec 26381 1125 26383
= 26356 26382
= 26311 1
imp 26386 26338
spec 125 26356 3177
spec 26387 26382 26388
+ 51 25847
+ 51 26390
= 1 26360
= 26360 1
* 4085 4098
* 4085 7892
= 26395 1
+ 4098 4098
+ 7892 7892
= 26398 1
+ 5 4098
+ 51 26400
+ 17 7892
+ 51 26402
= 26403 298
spec 10531 5 10532
refl 26401
law 26406
subst 26404 26400 26390 26405 26407
spec 10415 4098 10416
subst 26399 26401 26391 26408 26409
+ 10419 10419
+ 10422 10422
= 26412 1
+ 4098 10419
+ 7892 10422
= 26415 10413
refl 26414
law 26417
subst 26416 10419 4098 10465 26418
+ 1 10422
= 26412 26420
refl 26411
law 26422
subst 26421 10419 4098 10465 26423
subst 26413 26414 26397 26419 26424
spec 4224 4098 4230
subst 26396 26411 26397 26425 26426
subst 26396 26397 26391 26410 26427
* 4085 6
* 4085 183
= 26430 4222
refl 26429
law 26432
subst 26431 6 4098 7937 26433
= 26360 10369
refl 26382
law 26436
subst 26435 249 4085 4166 26437
subst 26393 26429 26394 26434 26438
subst 26393 26394 26391 26428 26439
subst 26392 26382 26391 26440 26437
+ 26390 51
+ 17 17
+ 51 26443
+ 26444 51
= 26445 1
+ 25847 51
+ 51 26447
+ 26443 51
+ 51 26449
= 26450 298
= 26449 1
+ 5 3867
+ 17 7920
= 26454 25
refl 26453
law 26456
subst 26455 3867 4098 7919 26457
+ 26443 1
+ 17 25
= 26459 26460
spec 20317 5 20318
spec 26461 51 26462
subst 26452 26453 26400 26458 26463
subst 26452 26400 26390 26405 26464
refl 26448
law 26466
subst 26451 26447 26390 26465 26467
+ 26444 1
+ 51 26459
= 26469 26470
spec 4102 25847 4103
spec 26471 51 26472
subst 26446 26448 26391 26468 26473
s 26390
= 1 26445
+ 26390 0
s 26477
+ 26444 0
s 26479
= 26480 208
add0 26390
law 26482
refl 26478
law 26484
subst 26481 26477 26390 26483 26485
addS 26390 0
law 26487
subst 26446 26478 26475 26486 26488
refl 26442
law 26490
subst 26476 26442 26475 26489 26491
= 26311 208
= 26146 3864
subst 26494 1124 25847 25874 26242
subst 26148 26447 26390 26465 26495
refl 26356
law 26497
subst 26493 1125 26390 26496 26498
subst 26386 26475 26442 26492 26499
subst 26386 26442 26391 26474 26500
subst 26386 26391 26382 26441 26501
mp 26385 26389 26502
mp 26369 26384 26503
= 26128 26146
imp 26505 89
all 26506
imp 26507 89
= 26361 1124
imp 26509 89
all 26510
imp 26511 89
= 26375 25848
imp 26513 89
all 26514
imp 26515 89
= 26150 5
imp 26517 89
all 26518
imp 26519 89
imp 26520 26379
imp 26516 26521
* 249 434
+ 26523 1
= 26524 17
imp 26525 89
all 26526
imp 26527 89
= 26524 5
imp 26529 89
all 26530
imp 26531 89
imp 123 26532
imp 26528 26533
all 26534
spec 140 26382 3177
spec 26535 677 26536
spec 26522 1125 26537
= 26375 1124
imp 26539 89
all 26540
imp 26541 89
imp 5210 26542
imp 530 26543
= 26150 1124
imp 26545 89
all 26546
imp 26547 89
imp 123 26548
imp 530 26549
all 26550
= 26150 163
imp 26552 89
all 26553
imp 26554 89
imp 123 26555
imp 2350 26556
all 26557
all 26558
spec 172 249 3177
spec 26559 249 26560
spec 26551 6 26561
spec 26544 1 26562
mp 530 26563 4710
spec 359 1 3177
spec 358 5 26565
mp 26310 26566 3177
mp 201 26564 26567
mp 26512 26538 26568
imp 26036 26520
spec 125 677 3177
spec 26570 1125 26571
mp 1126 26572 3177
mp 26508 26569 26573
mp 26365 26504 26574
mp 26316 26359 26575
spec 107 1125 3177
mp 26322 26576 26577
mp 26316 26317 26578
mp 89 3177 26579
intro 26580
s 25848
+ 26582 1
= 26583 25848
imp 26584 89
all 26585
imp 26586 89
spec 196 1124 3177
= 26150 25848
imp 26589 89
all 26590
imp 26591 89
s 26163
+ 26593 1
= 26594 26163
imp 26595 89
all 26596
imp 26597 89
= 26164 5
imp 26599 89
all 26600
imp 26601 89
= 26594 5
imp 26603 89
all 26604
imp 26605 89
imp 26602 26606
imp 26598 26607
s 26341
+ 26609 1
= 26610 17
imp 26611 89
all 26612
imp 26613 89
= 26610 5
imp 26615 89
all 26616
imp 26617 89
imp 123 26618
imp 26614 26619
all 26620
spec 140 3511 3177
spec 26621 1124 26622
spec 26608 1124 26623
= 26128 25848
imp 26625 89
all 26626
imp 26627 89
= 26583 1124
imp 26629 89
all 26630
imp 26631 89
= 26594 25848
imp 26633 89
all 26634
imp 26635 89
imp 26520 26606
imp 26636 26637
spec 26621 677 26622
spec 26638 1124 26639
= 3511 677
= 26582 1
imp 26642 26606
spec 125 3511 3177
spec 26643 677 26644
subst 25819 677 1125 3177 25822
subst 26147 1125 26390 26496 26242
s 25847
= 1 26449
+ 25847 0
s 26650
+ 26443 0
s 26652
= 26653 208
add0 25847
law 26655
refl 26651
law 26657
subst 26654 26650 25847 26656 26658
addS 25847 0
law 26660
subst 26452 26651 26648 26659 26661
refl 26447
law 26663
subst 26649 26447 26648 26662 26664
= 26582 208
refl 3511
law 26667
subst 26666 1124 25847 25874 26668
subst 26642 26648 26447 26665 26669
subst 26642 26447 26390 26465 26670
subst 26642 26390 1125 26647 26671
subst 26642 1125 677 26646 26672
mp 26641 26645 26673
mp 26632 26640 26674
spec 26551 1 26561
spec 26550 5 26676
mp 530 26677 4710
mp 219 26678 3177
mp 26628 26675 26679
mp 26587 26624 26680
spec 107 1124 3177
mp 26592 26681 26682
mp 26587 26588 26683
mp 89 3177 26684
intro 26685
mp 26310 26581 26686
intro 26687
dne 26688
intro 26689
gen 26690
gen 26691
mp 1129 26309 26692
intro 26693
imp 25557 690
spec 692 5 3177
spec 26695 1 26696
mp 689 26697 3177
imp 206 3218
imp 3218 206
imp 26700 89
imp 26699 26701
imp 206 3203
imp 3203 206
imp 26704 89
imp 26703 26705
imp 26706 89
imp 25557 26707
imp 206 3376
imp 3376 206
imp 26710 89
imp 26709 26711
imp 26712 89
imp 1099 26713
all 26714
spec 1077 5 3177
spec 26715 249 26716
spec 26708 1 26717
mp 689 26718 3177
mp 26699 3177 3177
intro 26720
intro 26721
mp 26702 26719 26722
intro 26723
dne 26724
mp 206 26725 3177
mp 3218 25497 26726
mp 1216 3177 26727
intro 26728
mp 207 26698 26729
intro 26730
gen 26731
intro 26732
mp 1118 3177 26733
= 0 51
= 298 51
imp 26736 89
all 26737
imp 26738 89
spec 5389 51 5390
spec 554 0 3177
mp 26739 26740 26741
spec 25619 1 3177
mp 689 26743 3177
imp 25557 206
all 26745
imp 1216 26746
imp 26746 1216
imp 26748 89
imp 26747 26749
spec 1113 5 3177
mp 26747 3177 3177
intro 26752
intro 26753
mp 26750 26751 26754
intro 26755
dne 26756
mp 1216 26757 3177
spec 26745 1 26758
mp 689 26759 3177
subst 261 1 0 26760 4786
subst 5387 1 51 26744 26761
mp 26735 26742 26762
mp 89 3177 26763
intro 26764
gen 26765
mp 25617 25618 26766
intro 26767
dne 26768
intro 26769
intro 26770
mp 1119 26734 26771
intro 26772
gen 26773
mp 1123 26694 26774
intro 26775
imp 661 206
all 26777
imp 302 26778
imp 14944 26779
spec 1105 1 3177
spec 1104 0 26781
spec 26780 249 26782
mp 25447 26783 25510
= 4085 249
spec 670 51 3177
mp 26785 26786 4299
intro 26787
mp 672 26784 26788
intro 26789
mp 1109 3177 26790
spec 26745 1 3177
mp 689 26792 3177
subst 25236 1 0 26793 25651
mp 25457 3177 26794
intro 26795
gen 26796
mp 25617 25618 26797
intro 26798
dne 26799
mp 25447 25450 26800
mp 702 3948 26801
intro 26802
mp 1110 26791 26803
intro 26804
gen 26805
mp 1114 26776 26806
intro 26807
imp 601 119
imp 2192 26809
imp 932 26810
all 26811
spec 922 5 3177
spec 26812 1 26813
spec 920 17 26814
= 14971 830
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
+ 1009 742
= 741 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
+ 1009 740
= 26831 743
imp 26832 89
all 26833
imp 26834 89
imp 26835 89
all 26836
imp 26837 89
imp 26838 750
imp 26830 26839
+ 127 1010
= 26841 15025
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
= 14822 15025
imp 26849 89
all 26850
imp 26851 89
imp 26852 89
all 26853
imp 26854 89
imp 26848 26855
imp 15260 26856
all 26857
all 26858
spec 944 5 3177
spec 26859 1 26860
spec 942 127 26861
spec 26840 17 26862
imp 592 2948
= 632 764
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
imp 577 26869
imp 26870 89
imp 597 26871
imp 26872 89
imp 26864 26873
imp 26874 89
= 751 26823
imp 26876 89
all 26877
imp 26878 89
imp 26879 89
all 26880
imp 26881 89
imp 26875 26882
imp 292 3667
= 650 1009
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 317 26889
imp 26890 89
imp 443 26891
imp 26892 89
imp 26884 26893
imp 26894 89
+ 1604 330
= 728 26896
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26895 26903
all 26904
spec 840 127 3177
spec 26905 5 26906
spec 26883 1 26907
mp 1099 26908 3177
mp 15016 26863 26909
mp 26822 26910 3177
mp 837 26815 26911
mp 1096 3177 3177
intro 26913
intro 26914
mp 1098 3177 26915
intro 26916
dne 26917
imp 16313 302
imp 19943 26919
spec 3850 183 3851
spec 26920 5 26921
imp 112 554
spec 190 0 3177
spec 26923 17 26924
mp 14612 26925 14617
mp 19939 26922 26926
mp 5206 26927 3177
mp 443 26918 26928
mp 317 3177 3177
intro 26930
intro 26931
mp 1094 26929 26932
intro 26933
dne 26934
mp 317 26912 26935
mp 5206 26936 3177
intro 26937
gen 26938
intro 26939
intro 26940
gen 26941
gen 26942
gen 26943
mp 1106 26808 26944
intro 26945
= 14962 729
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
+ 0 742
= 751 26954
imp 26955 89
all 26956
imp 26957 89
imp 26958 89
all 26959
imp 26960 89
imp 26961 338
spec 738 5 3177
spec 26962 17 26963
+ 17 843
= 26965 856
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
all 26970
imp 26971 89
imp 932 26972
all 26973
spec 762 5 3177
spec 26974 1 26975
spec 760 17 26976
+ 764 742
= 751 26978
imp 26979 89
all 26980
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
imp 643 26985
spec 14920 5 14921
spec 26986 1 26987
mp 661 26988 3177
mp 837 26977 26989
subst 15002 1 0 3177 26990
mp 26953 26964 26991
intro 26992
mp 1070 3177 26993
imp 592 206
= 632 0
imp 26996 89
all 26997
imp 26998 89
imp 26999 89
imp 577 27000
imp 27001 89
imp 597 27002
imp 27003 89
imp 26995 27004
imp 27005 89
imp 27006 89
all 27007
imp 1062 89
all 27009
imp 27010 89
spec 665 0 3177
spec 27011 5 27012
imp 2186 206
+ 742 5
= 27015 0
imp 27016 89
all 27017
imp 27018 89
imp 27019 89
imp 601 27020
imp 27021 89
imp 1470 27022
imp 27023 89
imp 27014 27024
imp 27025 89
imp 27026 206
spec 1064 17 3177
spec 27027 1 27028
mp 27006 27029 3177
= 14988 26954
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
imp 27037 119
imp 119 27037
imp 27039 89
imp 27038 27040
= 17 142
imp 2186 27042
+ 742 127
= 27044 764
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
imp 18176 27049
imp 27050 89
imp 1470 27051
imp 27052 89
imp 27043 27053
imp 27054 89
+ 1009 843
+ 0 846
= 27056 27057
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 27064 805
imp 805 27064
imp 27066 89
imp 27065 27067
imp 27068 89
imp 27026 27069
imp 27055 27070
imp 973 19019
= 984 1009
imp 27073 89
all 27074
imp 27075 89
imp 27076 89
imp 983 27077
imp 27078 89
imp 979 27079
imp 27080 89
imp 27072 27081
imp 27082 89
imp 973 206
= 997 0
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 798 27089
imp 27090 89
imp 979 27091
imp 27092 89
imp 27084 27093
imp 27094 89
+ 1604 1010
+ 0 1012
= 27096 27097
imp 27098 89
all 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
imp 27104 119
imp 119 27104
imp 27106 89
imp 27105 27107
imp 27108 89
imp 27095 27109
imp 27083 27110
all 27111
= 5 1009
imp 5379 27113
= 14675 1604
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
imp 1742 27119
imp 27120 89
imp 5386 27121
imp 27122 89
imp 27114 27123
imp 27124 89
imp 5379 515
+ 1012 5
= 27127 127
imp 27128 89
all 27129
imp 27130 89
imp 27131 89
imp 10705 27132
imp 27133 89
imp 5386 27134
imp 27135 89
imp 27126 27136
imp 27137 89
+ 1749 6152
= 27139 15261
imp 27140 89
all 27141
imp 27142 89
imp 27143 89
all 27144
imp 27145 89
imp 27146 119
imp 119 27146
imp 27148 89
imp 27147 27149
imp 27150 89
imp 27138 27151
imp 27125 27152
all 27153
all 27154
imp 14707 974
= 14713 142
imp 27157 89
all 27158
imp 27159 89
imp 27160 89
imp 1965 27161
imp 27162 89
imp 14712 27163
imp 27164 89
imp 27156 27165
imp 27166 89
imp 14707 515
+ 5744 5
= 27169 127
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 10799 27174
imp 27175 89
imp 14712 27176
imp 27177 89
imp 27168 27178
imp 27179 89
+ 764 6108
+ 142 5772
= 27181 27182
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
imp 27189 119
imp 119 27189
imp 27191 89
imp 27190 27192
imp 27193 89
imp 27180 27194
imp 27167 27195
all 27196
all 27197
all 27198
spec 1031 17 3177
spec 27199 127 27200
spec 27155 0 27201
spec 27112 5 27202
spec 27071 1 27203
mp 1045 27204 3177
mp 27006 27205 3177
mp 27038 3177 3177
intro 27207
intro 27208
mp 27041 27206 27209
intro 27210
dne 27211
= 26965 27057
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 1232 27219
spec 875 17 3177
spec 27220 127 27221
mp 2250 27222 3177
mp 27037 27212 27223
subst 805 1 0 27030 27224
mp 292 3177 27225
intro 27226
gen 27227
mp 27008 27013 27228
intro 27229
dne 27230
intro 27231
mp 1071 26994 27232
intro 27233
intro 27234
gen 27235
gen 27236
gen 27237
mp 1078 26946 27238
intro 27239
imp 292 25729
+ 70 0
= 27242 0
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
imp 443 27247
imp 27248 89
imp 443 27249
imp 27250 89
imp 27241 27251
imp 27252 89
= 1034 0
imp 27254 89
all 27255
imp 27256 89
imp 27257 89
imp 917 27258
imp 27259 89
imp 597 27260
imp 27261 89
imp 593 27262
imp 27263 89
imp 27006 119
imp 27264 27265
imp 2186 292
= 2193 0
imp 27268 89
all 27269
imp 27270 89
imp 27271 89
imp 2192 27272
imp 27273 89
imp 1470 27274
imp 27275 89
imp 27267 27276
imp 27277 89
imp 27026 119
imp 27278 27279
all 27280
all 27266
all 27282
spec 1050 0 3177
spec 27283 5 27284
spec 27281 1 27285
spec 27266 0 27286
mp 1062 27287 3177
mp 27241 3177 25743
mp 443 3177 3177
+ 10195 0
= 27291 0
spec 27244 0 3177
+ 10196 0
= 27294 1
= 27294 3870
refl 27291
law 27297
subst 27296 10195 0 10199 27298
subst 27295 24691 0 24693 27299
mp 27292 27293 27300
intro 27301
mp 27246 27290 27302
intro 27303
intro 27304
mp 27250 27289 27305
intro 27306
mp 27253 27288 27307
intro 27308
gen 27309
gen 27310
mp 1065 27240 27311
intro 27312
imp 18176 1036
imp 27314 89
= 2193 764
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
imp 2192 27320
imp 27321 89
imp 788 27317
imp 27323 89
imp 15897 89
imp 119 27325
+ 740 127
= 27327 764
imp 27328 89
imp 18180 27329
imp 27330 89
= 3262 1009
imp 27332 89
all 27333
imp 27334 89
+ 9972 142
= 27336 1009
imp 27337 89
imp 27335 27338
imp 27339 89
+ 843 1
= 27341 1009
imp 27342 89
imp 10705 27343
imp 27344 89
imp 5145 89
imp 37 27346
imp 27347 89
imp 27345 27348
imp 27340 27349
= 4937 1604
imp 27351 89
all 27352
imp 27353 89
* 1009 127
+ 27355 764
= 27356 1604
imp 27357 89
imp 27354 27358
imp 27359 89
+ 1010 1
= 27361 1604
imp 27362 89
imp 10799 27363
imp 27364 89
imp 24242 89
imp 804 27366
imp 27367 89
imp 27365 27368
imp 27360 27369
all 27370
* 1604 142
+ 27372 17
= 27373 1749
imp 27374 89
imp 16298 27375
imp 27376 89
= 7 1749
imp 27378 89
all 27379
imp 27380 89
+ 6152 1
= 27382 1749
imp 27383 89
imp 27381 27384
imp 27385 89
= 142 5
imp 27387 806
imp 27388 89
imp 27386 27389
imp 27377 27390
all 27391
all 27392
+ 6432 17
= 27394 1782
imp 27395 89
imp 17193 27396
imp 27397 89
= 7 1782
imp 27399 89
all 27400
imp 27401 89
+ 6108 1
= 27403 1782
imp 27404 89
imp 27402 27405
imp 27406 89
imp 27407 808
imp 27398 27408
all 27409
all 27410
all 27411
= 790 2363
imp 27413 89
imp 788 27414
imp 27415 89
= 799 2363
imp 27417 89
imp 798 27418
imp 27419 89
imp 27420 808
imp 27416 27421
all 27422
all 27423
all 27424
all 27425
spec 815 764 3177
spec 27426 142 27427
spec 27412 5 27428
spec 27393 127 27429
spec 27371 1 27430
spec 27350 17 27431
mp 27331 27432 3177
mp 27324 27433 3177
mp 15897 3177 3177
intro 27435
intro 27436
mp 27326 27434 27437
intro 27438
dne 27439
intro 27440
mp 788 3177 3177
mp 27316 27442 3177
intro 27443
mp 27324 27441 27444
mp 15897 3177 27445
intro 27446
gen 27447
mp 27318 3177 27448
intro 27449
dne 27450
intro 27451
mp 27319 3177 3177
intro 27453
intro 27454
mp 27321 3177 27455
intro 27456
dne 27457
mp 27319 27452 27458
intro 27459
mp 2192 3177 3177
intro 27461
intro 27462
mp 27321 3177 27463
intro 27464
dne 27465
mp 2192 27460 27466
intro 27467
imp 2186 14673
imp 1470 27322
imp 27470 89
imp 27469 27471
mp 27470 3177 3177
intro 27473
intro 27474
mp 27472 3177 27475
intro 27476
dne 27477
= 0 127
imp 27479 89
= 2 142
imp 27481 89
all 27482
imp 27483 89
spec 14614 127 14615
spec 112 127 3177
mp 27484 27485 27486
subst 206 0 127 3177 14620
mp 2186 3177 27488
intro 27489
mp 27480 27487 27490
mp 1470 27478 27491
mp 27322 27468 27492
intro 27493
mp 18176 3177 3177
mp 1035 27495 3177
intro 27496
mp 27315 27494 27497
mp 37 3177 27498
intro 27499
gen 27500
mp 1037 3177 27501
intro 27502
dne 27503
intro 27504
mp 1038 3177 3177
intro 27506
intro 27507
mp 1040 3177 27508
intro 27509
dne 27510
mp 1038 27505 27511
intro 27512
mp 917 3177 3177
intro 27514
intro 27515
mp 1040 3177 27516
intro 27517
dne 27518
mp 917 27513 27519
intro 27520
mp 1042 3177 3177
intro 27522
intro 27523
mp 1044 3177 27524
intro 27525
dne 27526
mp 597 27527 14624
mp 1041 27521 27528
mp 119 3177 27529
intro 27530
mp 631 3177 3177
intro 27532
intro 27533
mp 642 3177 27534
intro 27535
dne 27536
mp 592 27537 3177
subst 261 1 127 27538 4786
mp 1033 3177 3177
intro 27540
intro 27541
mp 1044 3177 27542
intro 27543
dne 27544
mp 592 27545 3177
subst 805 127 1 27539 27546
mp 119 3177 27547
intro 27548
mp 2237 27531 27549
intro 27550
dne 27551
intro 27552
intro 27553
gen 27554
gen 27555
gen 27556
gen 27557
mp 1051 27313 27558
intro 27559
+ 142 6152
= 27561 15040
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
= 480 1009
imp 27569 89
all 27570
imp 27571 89
imp 10705 805
imp 27572 27573
imp 27568 27574
imp 10799 119
imp 1965 27576
imp 15190 27577
all 27578
spec 922 142 3177
spec 27579 5 27580
spec 27575 1 27581
= 26841 14823
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
all 27587
imp 27588 89
= 27561 15207
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
all 27594
imp 27595 89
imp 15205 27568
imp 27596 27597
= 27181 14854
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
= 27181 15183
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
imp 15190 27612
imp 27605 27613
all 27614
* 1782 5
+ 142 27616
+ 127 5867
= 27617 27618
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
all 27623
imp 27624 89
+ 127 27616
+ 17 5867
= 27626 27627
imp 27628 89
all 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
= 27617 27627
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
imp 27634 27641
imp 27625 27642
all 27643
all 27644
spec 944 142 3177
spec 27645 5 27646
spec 27615 127 27647
spec 27598 1 27648
imp 5379 2948
= 27127 764
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 10705 27655
imp 27656 89
imp 5386 27657
imp 27658 89
imp 27650 27659
imp 27660 89
imp 27661 15214
spec 26905 142 26906
spec 27662 5 27663
mp 995 27664 3177
mp 27589 27649 27665
+ 764 5744
= 15198 27667
imp 27668 89
all 27669
imp 27670 89
imp 27671 89
all 27672
imp 27673 89
imp 15175 15205
imp 27674 27675
+ 1604 6108
= 27677 14854
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
all 27682
imp 27683 89
= 27677 15183
imp 27685 89
all 27686
imp 27687 89
imp 27688 89
all 27689
imp 27690 89
imp 15190 27691
imp 27684 27692
all 27693
spec 27645 127 27646
spec 27694 17 27695
spec 27676 1 27696
mp 1020 27697 3177
= 14890 1013
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
= 15206 14834
imp 27706 89
all 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
imp 15047 27712
spec 15225 1 15226
spec 27713 17 27714
imp 5379 630
= 27127 142
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
imp 10705 27721
imp 27722 89
imp 5386 27723
imp 27724 89
imp 27716 27725
imp 27726 89
= 15206 27667
imp 27728 89
all 27729
imp 27730 89
imp 27731 89
all 27732
imp 27733 89
imp 27727 27734
spec 14920 142 14921
spec 27735 1 27736
mp 1008 27737 3177
mp 27705 27715 27738
mp 26855 27698 27739
mp 15032 27666 27740
mp 26848 27582 27741
mp 992 3177 3177
intro 27743
intro 27744
mp 994 3177 27745
intro 27746
dne 27747
= 0 142
imp 27749 89
= 2 764
imp 27751 89
all 27752
imp 27753 89
spec 14614 142 14615
spec 112 142 3177
mp 27754 27755 27756
subst 206 0 142 3177 14620
mp 973 3177 27758
intro 27759
mp 27750 27757 27760
mp 979 27748 27761
mp 983 3177 3177
intro 27763
intro 27764
mp 990 27762 27765
intro 27766
dne 27767
mp 983 27742 27768
mp 1005 3177 3177
intro 27770
intro 27771
mp 1007 3177 27772
intro 27773
dne 27774
mp 979 27775 27761
mp 798 3177 3177
intro 27777
intro 27778
mp 1003 27776 27779
intro 27780
dne 27781
mp 798 27769 27782
mp 119 3177 27783
intro 27784
mp 996 3177 3177
intro 27786
intro 27787
mp 1007 3177 27788
intro 27789
dne 27790
mp 973 27791 3177
subst 261 1 17 27792 4786
+ 764 956
+ 142 48
= 27794 27795
imp 27796 89
all 27797
imp 27798 89
imp 27799 89
all 27800
imp 27801 89
imp 27802 15897
imp 15897 27802
imp 27804 89
imp 27803 27805
+ 1009 956
= 27807 958
imp 27808 89
all 27809
imp 27810 89
imp 27811 89
all 27812
imp 27813 89
imp 27814 5145
imp 5145 27814
imp 27816 89
imp 27815 27817
imp 27818 89
spec 971 127 3177
spec 27819 17 27820
mp 27803 3177 3177
intro 27822
intro 27823
mp 27806 27821 27824
intro 27825
dne 27826
+ 1009 69
= 27828 15156
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
all 27833
imp 27834 89
subst 27835 142 0 3177 3177
mp 27802 27827 27836
subst 5145 17 1 27793 27837
mp 975 3177 3177
intro 27839
intro 27840
mp 994 3177 27841
intro 27842
dne 27843
mp 973 27844 3177
subst 805 127 1 27838 27845
mp 119 3177 27846
intro 27847
mp 14182 27785 27848
intro 27849
dne 27850
intro 27851
mp 1021 3177 27852
= 26841 1013
imp 27854 89
all 27855
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
= 1011 15253
imp 27861 89
all 27862
imp 27863 89
imp 27864 89
all 27865
imp 27866 89
= 15198 15261
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27568 15205
imp 27874 27875
spec 27694 5 27695
spec 27876 17 27877
= 15206 15261
imp 27879 89
all 27880
imp 27881 89
imp 27882 89
all 27883
imp 27884 89
imp 27568 27885
spec 15225 5 15226
spec 27886 127 27887
mp 27589 27888 27665
mp 27867 27878 27889
subst 515 5 1 3177 4824
subst 27734 1 5 27891 27738
mp 27860 27890 27892
intro 27893
mp 1022 27853 27894
intro 27895
intro 27896
intro 27897
gen 27898
gen 27899
gen 27900
gen 27901
gen 27902
mp 1032 27560 27903
intro 27904
+ 142 7103
= 27906 1
= 957 1
= 957 128
refl 958
law 27910
subst 27909 48 0 8559 27911
subst 27908 7923 17 9071 27912
subst 27907 958 17 27913 3177
= 1 27906
= 27906 143
refl 957
law 27917
subst 27916 956 0 8554 27918
subst 27907 9068 127 21323 27919
subst 27915 957 127 27920 27918
subst 5145 957 17 27914 27921
mp 15897 3177 27922
intro 27923
gen 27924
mp 961 3177 27925
intro 27926
dne 27927
mp 37 3177 27928
intro 27929
gen 27930
mp 964 3177 27931
intro 27932
dne 27933
intro 27934
mp 966 3177 27935
+ 142 956
= 27937 958
imp 27938 89
all 27939
imp 27940 89
imp 27941 89
all 27942
imp 27943 89
+ 17 956
= 27945 958
imp 27946 89
all 27947
imp 27948 89
imp 27949 89
all 27950
imp 27951 89
spec 954 0 3177
spec 27952 5 27953
subst 27944 5 1 3177 27954
intro 27955
mp 967 27936 27956
intro 27957
gen 27958
gen 27959
mp 972 27905 27960
intro 27961
+ 5 10196
+ 5 70
= 27963 27964
imp 27965 89
all 27966
imp 27967 89
spec 951 0 3177
+ 1 10195
= 27970 27970
spec 27966 0 3177
refl 27970
law 27973
mp 27971 27972 27974
intro 27975
mp 27968 27969 27976
intro 27977
gen 27978
gen 27979
mp 955 27962 27980
intro 27981
= 27677 15270
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
+ 1749 27616
+ 1009 5867
= 27990 27991
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
* 1749 148
+ 1604 27999
= 28000 15270
imp 28001 89
all 28002
imp 28003 89
spec 27996 150 3177
* 1604 150
+ 1009 28006
* 1604 25
+ 142 28008
= 28007 28009
spec 28002 25 3177
= 28000 1
+ 1009 15294
+ 28013 6152
* 1749 142
+ 1604 28015
* 1749 17
+ 28016 28017
= 28018 1
+ 764 15451
+ 28020 6152
+ 1009 6432
+ 28022 28017
= 28023 1
+ 14833 15451
+ 1009 28017
+ 28026 6432
= 28027 1
+ 15261 15451
+ 27181 6432
= 28030 1
+ 15430 142
+ 6076 28032
* 1749 150
+ 764 28034
= 1 28035
= 28035 1
+ 6076 15430
+ 142 28038
* 5 1749
* 127 1749
+ 28040 28041
+ 764 28042
= 28043 1
+ 142 15430
+ 6076 28045
+ 764 28041
+ 28040 28047
+ 28040 1
= 28048 28049
spec 9413 15430 9414
refl 28046
law 28052
subst 28050 28045 28032 28051 28053
+ 764 28049
+ 28040 9411
= 28055 28056
spec 9426 6076 9427
spec 28057 15430 28058
subst 28044 28046 28033 28054 28059
= 28035 9411
= 28034 1
* 1604 42
* 1749 904
= 28064 1
+ 5744 15451
+ 6108 6432
= 28067 1
+ 6076 15451
+ 28040 6432
= 28070 28049
* 1 1749
= 5772 28072
spec 66 1604 3177
spec 28073 17 28074
refl 28069
law 28076
subst 28071 15451 15430 28075 28077
+ 1 6432
= 28067 28079
spec 28073 1 28074
refl 28066
law 28082
subst 28080 5744 6076 28081 28083
subst 28068 28069 28038 28078 28084
* 1749 8
+ 6108 5772
= 28086 28087
* 1782 8
+ 27616 5867
= 28089 28090
all 28091
spec 74 1604 3177
spec 28092 1 28093
spec 28088 17 28094
subst 28065 28066 28038 28085 28095
= 28034 5772
spec 7897 1 7898
refl 28008
law 28099
subst 28097 25 42 28098 28100
subst 28062 28063 28038 28096 28101
refl 28009
law 28103
subst 28061 28008 28038 28102 28104
subst 28037 28039 28033 28060 28105
subst 28036 28009 28033 28106 28104
+ 6076 142
+ 28108 15430
+ 28040 764
+ 28110 28041
= 28111 1
+ 28110 1
= 28113 28056
* 17 1782
+ 28115 5
+ 28116 1
+ 28115 8
= 28117 28118
all 28119
spec 23 6076 3177
spec 28120 142 28121
spec 28114 15430 28122
subst 28112 28046 28033 28054 28123
+ 28108 15451
+ 28110 6432
= 28126 28113
refl 28125
law 28128
subst 28127 15451 15430 28075 28129
= 28030 28079
= 27181 1
+ 142 6076
spec 9413 6076 9414
= 27181 9411
refl 15261
law 28136
subst 28135 5744 6076 28081 28137
subst 28132 28133 28108 28134 28138
refl 28029
law 28140
subst 28131 15261 28108 28139 28141
subst 28031 28125 28109 28130 28142
subst 28031 28109 28033 28124 28143
subst 28031 28033 28009 28107 28144
= 28027 28079
refl 28025
law 28147
subst 28146 14833 15261 3177 28148
subst 28028 28029 28009 28145 28149
+ 15430 764
+ 15327 28151
= 1 28027
+ 15327 764
+ 28154 15430
* 17 1749
+ 28156 1009
+ 28157 28041
= 28158 1
+ 764 15430
+ 15327 28160
+ 1009 28041
+ 28156 28162
+ 28156 1
= 28163 28164
spec 20509 15430 20510
refl 28161
law 28167
subst 28165 28160 28151 28166 28168
+ 28157 1
+ 28156 9423
= 28170 28171
* 127 1782
+ 28173 5
+ 28174 1
+ 28173 8
= 28175 28176
all 28177
spec 23 15327 3177
spec 28178 764 28179
spec 28172 15430 28180
subst 28159 28161 28152 28169 28181
+ 28154 15451
+ 28157 6432
= 28184 28170
refl 28183
law 28186
subst 28185 15451 15430 28075 28187
= 28026 1
+ 764 15327
spec 20509 15327 20510
= 28026 9423
spec 28073 5 28074
refl 14833
law 28194
subst 28192 6152 15327 28193 28195
subst 28189 28190 28154 28191 28196
subst 28146 14833 28154 28197 28148
subst 28028 28183 28155 28188 28198
subst 28028 28155 28152 28182 28199
subst 28153 28025 28152 28200 28148
+ 28151 15327
+ 28041 1009
+ 28203 28156
= 28204 1
+ 15430 28154
+ 28041 28164
+ 28041 1
+ 28156 28208
= 28207 28209
* 142 1782
+ 28211 8
+ 28211 1
+ 5 28213
= 28212 28214
all 28215
spec 34 15430 3177
spec 28216 15327 28217
spec 28210 764 28218
+ 15430 28190
+ 1009 28156
+ 28041 28221
= 28222 28208
refl 28220
law 28224
subst 28223 28190 28154 28191 28225
+ 28203 1
+ 28041 9423
= 28227 28228
+ 28211 5
+ 28230 1
= 28231 28212
all 28232
spec 23 15430 3177
spec 28233 764 28234
spec 28229 15327 28235
subst 28205 28220 28206 28226 28236
subst 28205 28206 28152 28219 28237
+ 28151 6152
+ 28203 28017
= 28240 28227
refl 28239
law 28242
subst 28241 6152 15327 28193 28243
+ 1 28017
= 28023 28245
= 28022 1
= 28022 9423
refl 28020
law 28249
subst 28248 15451 15430 28075 28250
subst 28247 28160 28151 28166 28251
refl 28021
law 28253
subst 28246 28020 28151 28252 28254
subst 28024 28239 28202 28244 28255
subst 28024 28202 28152 28238 28256
subst 28024 28152 28025 28201 28257
subst 28024 28025 28009 28150 28258
= 28018 28245
refl 28014
law 28261
subst 28260 28013 28020 3177 28262
subst 28019 28021 28009 28259 28263
+ 4884 1009
+ 15327 28265
= 1 28018
+ 28265 15327
+ 4983 1604
+ 28269 28156
= 28270 1
+ 15327 1009
+ 4884 28272
+ 4983 28164
+ 4983 1
+ 28156 28275
= 28274 28276
+ 4862 8
+ 4862 1
+ 5 28279
= 28278 28280
all 28281
spec 34 4884 3177
spec 28282 15327 28283
spec 28277 1009 28284
+ 1009 15327
+ 4884 28286
+ 1604 28156
+ 4983 28288
= 28289 28275
+ 1 1604
= 16290 28291
spec 15 1009 3177
spec 28292 15327 28293
refl 28287
law 28295
subst 28290 28286 28272 28294 28296
+ 28269 1
+ 4983 16290
= 28298 28299
+ 4862 5
+ 28301 1
= 28302 28278
all 28303
spec 23 4884 3177
spec 28304 1009 28305
spec 28300 15327 28306
subst 28271 28287 28273 28297 28307
subst 28271 28273 28266 28285 28308
+ 28265 6152
+ 28269 28017
= 28311 28298
refl 28310
law 28313
subst 28312 6152 15327 28193 28314
= 28016 1
+ 1009 4884
spec 28292 4884 28293
= 28016 16290
spec 28073 127 28074
refl 28013
law 28321
subst 28319 15294 4884 28320 28322
subst 28316 28317 28265 28318 28323
subst 28260 28013 28265 28324 28262
subst 28019 28310 28268 28315 28325
subst 28019 28268 28266 28309 28326
subst 28267 28014 28266 28327 28262
+ 15327 4884
+ 1009 28329
+ 28156 4983
+ 1604 28331
= 28332 1
+ 15327 28317
+ 1604 4983
+ 28156 28335
= 28336 28164
refl 28334
law 28338
subst 28337 28317 28265 28318 28339
+ 1604 28164
+ 28156 16290
= 28341 28342
+ 1749 8
+ 5 16299
= 28344 28345
all 28346
spec 34 1009 3177
spec 28347 15327 28348
spec 28343 4884 28349
subst 28333 28334 28266 28340 28350
= 28000 16290
= 27999 1
* 1604 904
* 1749 842
= 28355 1
+ 6152 15294
+ 28017 28015
= 28358 1
+ 15327 15294
+ 28156 28015
= 28361 28164
refl 28360
law 28363
subst 28362 15294 4884 28320 28364
+ 1 28015
= 28358 28366
refl 28357
law 28368
subst 28367 6152 15327 28193 28369
subst 28359 28360 28329 28365 28370
* 1749 25
+ 28017 5772
= 28372 28373
spec 28092 5 28093
spec 28374 127 28375
subst 28356 28357 28329 28371 28376
= 27999 5772
spec 9725 5 9726
refl 28006
law 28380
subst 28378 150 904 28379 28381
subst 28353 28354 28329 28377 28382
refl 28007
law 28384
subst 28352 28006 28329 28383 28385
subst 28012 28330 28266 28351 28386
subst 28012 28266 28014 28328 28387
subst 28012 28014 28009 28264 28388
mp 28010 28011 28389
intro 28390
mp 28004 28005 28391
intro 28392
mp 27998 3177 28393
intro 28394
gen 28395
mp 15264 3177 28396
intro 28397
dne 28398
mp 27989 3177 28399
intro 28400
gen 28401
mp 15267 3177 28402
intro 28403
dne 28404
mp 27874 3177 28405
intro 28406
gen 28407
mp 859 3177 28408
intro 28409
dne 28410
mp 27867 3177 28411
intro 28412
gen 28413
mp 862 3177 28414
intro 28415
dne 28416
intro 28417
intro 28418
gen 28419
gen 28420
gen 28421
gen 28422
mp 945 27982 28423
intro 28424
= 480 9749
imp 28426 89
all 28427
imp 28428 89
imp 28429 136
imp 939 28430
+ 5 764
= 184 28432
imp 28433 89
all 28434
imp 28435 89
imp 28436 123
imp 26848 28437
all 28438
spec 912 17 3177
spec 28439 5 28440
spec 28431 1 28441
mp 750 28442 3177
= 128 904
imp 28444 89
all 28445
imp 28446 89
imp 1695 5210
imp 18176 28448
spec 16316 17 16317
spec 28449 42 28450
mp 917 28451 3177
spec 28445 1 3177
mp 7917 28453 28098
intro 28454
mp 28447 28452 28455
mp 908 28443 28456
mp 123 4808 28457
= 7 845
imp 28459 89
all 28460
imp 28461 89
= 184 9749
imp 28463 89
all 28464
imp 28465 89
imp 28466 123
imp 932 28467
spec 28439 1 28440
spec 28468 5 28469
= 26965 14814
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
imp 939 28477
= 14890 15253
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
imp 26848 28485
all 28486
spec 762 17 3177
spec 28487 5 28488
spec 28478 1 28489
mp 750 28490 3177
mp 759 28470 28491
= 128 845
imp 28493 89
all 28494
imp 28495 89
spec 14599 8099 14600
mp 577 28497 3177
= 18 8099
spec 28494 5 3177
spec 7897 5 7898
mp 28499 28500 28501
intro 28502
mp 28496 28498 28503
mp 28462 28492 28504
mp 219 28458 28505
intro 28506
intro 28507
intro 28508
gen 28509
gen 28510
gen 28511
mp 923 28425 28512
intro 28513
+ 904 1
= 28515 17
imp 28516 89
all 28517
imp 28518 89
= 480 842
imp 28520 89
all 28521
imp 28522 89
+ 842 1
= 28524 5
imp 28525 89
all 28526
imp 28527 89
imp 28528 5210
imp 28523 28529
spec 16316 42 16317
spec 28530 5 28531
mp 908 28532 3177
imp 201 28528
imp 932 28534
+ 18521 1
= 28536 5
imp 28537 89
all 28538
imp 28539 89
imp 201 28540
imp 26848 28541
all 28542
spec 902 17 3177
spec 28543 1 28544
spec 28535 5 28545
mp 759 28546 28491
imp 1421 577
spec 359 5 3177
spec 28548 1 28549
mp 215 28550 3177
mp 317 28547 28551
mp 28519 28533 28552
mp 18744 18745 28553
intro 28554
dne 28555
intro 28556
intro 28557
gen 28558
gen 28559
gen 28560
mp 913 28514 28561
intro 28562
= 128 394
imp 28564 89
all 28565
imp 28566 89
imp 5210 136
imp 28567 28568
spec 19885 6 19886
spec 28569 1 28570
spec 117 5 3177
mp 19334 28571 28572
mp 201 28573 3177
+ 8031 1
= 28575 17
imp 28576 89
all 28577
imp 28578 89
= 174 17
imp 28580 89
all 28581
imp 28582 89
= 28575 150
imp 28584 89
all 28585
imp 28586 89
+ 8061 1
= 28588 148
imp 28589 89
all 28590
imp 28591 89
= 149 5
imp 28593 89
all 28594
imp 28595 89
= 28588 5
imp 28597 89
all 28598
imp 28599 89
imp 28596 28600
imp 28592 28601
+ 764 1009
+ 28603 1
= 28604 17
imp 28605 89
all 28606
imp 28607 89
= 28604 5
imp 28609 89
all 28610
imp 28611 89
imp 123 28612
imp 28608 28613
all 28614
spec 140 845 3177
spec 28615 25 28616
spec 28602 5 28617
= 28588 9482
imp 28619 89
all 28620
imp 28621 89
imp 18265 28622
imp 19935 28623
= 9411 764
imp 28625 89
all 28626
imp 28627 89
= 18214 1569
imp 28629 89
all 28630
imp 28631 89
imp 123 28632
imp 28628 28633
all 28634
= 9423 127
imp 28636 89
all 28637
imp 28638 89
+ 20211 1
= 28640 150
imp 28641 89
all 28642
imp 28643 89
imp 123 28644
imp 28639 28645
all 28646
all 28647
spec 159 17 3177
spec 28648 17 28649
spec 28635 127 28650
spec 28624 1 28651
mp 14480 28652 21984
imp 207 18265
imp 5421 28654
spec 312 127 3177
spec 28655 1 28656
mp 1232 28657 25419
mp 207 28658 3177
mp 1695 28653 28659
mp 28587 28618 28660
= 150 1
imp 28662 28596
spec 125 25 3177
spec 28663 5 28664
mp 120 28665 3177
mp 28583 28661 28666
intro 28667
imp 16032 89
imp 16313 28669
spec 204 17 3177
spec 28670 5 28671
mp 5206 28672 3177
= 9068 1
= 9068 128
subst 28675 0 1 4844 9073
subst 28674 25 5 3177 28676
subst 16032 7923 5 28677 9074
mp 37 28673 28678
intro 28679
mp 207 28668 28680
mp 28579 3177 28681
intro 28682
gen 28683
mp 122 28574 28684
intro 28685
dne 28686
intro 28687
intro 28688
gen 28689
gen 28690
gen 28691
mp 903 28563 28692
intro 28693
imp 27219 1232
spec 738 17 3177
spec 28695 1 28696
+ 877 740
+ 9068 742
= 28698 28699
imp 28700 89
all 28701
imp 28702 89
imp 28703 89
all 28704
imp 28705 89
+ 845 843
+ 7923 846
= 28707 28708
imp 28709 89
all 28710
imp 28711 89
imp 28712 89
all 28713
imp 28714 89
= 924 27057
imp 28716 89
all 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 28715 28722
+ 842 1010
+ 845 1012
= 28724 28725
imp 28726 89
all 28727
imp 28728 89
imp 28729 89
all 28730
imp 28731 89
imp 28732 15260
all 28733
+ 842 6152
+ 845 5744
= 28735 28736
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
all 28741
imp 28742 89
= 27561 14834
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28743 28750
all 28751
all 28752
spec 867 17 3177
spec 28753 1 28754
spec 28734 0 28755
spec 28723 5 28756
+ 2413 843
= 28758 925
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
spec 28478 8 28489
mp 885 28766 3177
subst 28477 8 8 10238 28767
subst 28765 5 3872 9078 28768
mp 28706 28757 28769
mp 26961 28697 28770
intro 28771
mp 886 3177 28772
= 28698 752
imp 28774 89
all 28775
imp 28776 89
imp 28777 89
all 28778
imp 28779 89
+ 2413 846
= 26965 28781
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
imp 28765 28788
spec 28487 8 28488
spec 28789 5 28790
+ 20572 846
= 26965 28792
imp 28793 89
all 28794
imp 28795 89
imp 28796 89
all 28797
imp 28798 89
imp 28722 28715
imp 15260 28732
all 28801
imp 28750 28743
all 28803
all 28804
spec 872 17 3177
spec 28805 1 28806
spec 28802 0 28807
spec 28800 5 28808
spec 27220 1 27221
mp 338 28810 3177
mp 26961 28809 28811
subst 28799 8 8 10238 28812
subst 28765 3872 5 7927 28813
mp 28780 28791 28814
intro 28815
mp 887 28773 28816
intro 28817
gen 28818
gen 28819
gen 28820
mp 893 28694 28821
intro 28822
= 741 26954
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
all 28828
imp 28829 89
* 127 0
+ 17 28831
= 28832 729
imp 28833 89
all 28834
imp 28835 89
spec 28828 0 3177
= 27963 14937
spec 28834 1 3177
= 28832 1
= 163 1
+ 0 163
= 1 28842
= 28842 1
+ 0 6184
spec 3 6184 3177
= 28842 2
refl 14937
law 28848
subst 28847 70 6184 11106 28849
subst 28844 28845 6184 28846 28850
subst 28843 14937 6184 28851 28849
subst 28841 6184 14937 28852 11106
subst 13929 70 5 3177 13931
subst 805 70 14937 28853 28854
= 28832 25
mul0 17
law 28857
refl 27963
law 28859
subst 28856 10196 0 28858 28860
subst 28840 3872 5 7927 28861
subst 28840 5 14937 28855 28862
mp 28838 28839 28863
intro 28864
mp 28836 28837 28865
intro 28866
mp 28830 3177 28867
intro 28868
gen 28869
mp 290 3177 28870
intro 28871
dne 28872
intro 28873
gen 28874
gen 28875
mp 876 28823 28876
intro 28877
+ 9455 1010
+ 8031 1012
= 28879 28880
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
all 28885
imp 28886 89
+ 142 1009
+ 28888 6152
+ 8061 5744
= 28889 28890
imp 28891 89
all 28892
imp 28893 89
imp 28894 89
all 28895
imp 28896 89
+ 9455 13722
= 28898 28880
imp 28899 89
all 28900
imp 28901 89
spec 28895 5 3177
spec 28900 1 3177
= 28898 1
+ 17 855
+ 127 15298
= 28907 1
+ 17 856
+ 127 14822
= 28910 1
+ 5146 845
+ 8031 1010
= 1 28913
= 28913 1
+ 845 5146
+ 8031 15428
= 28917 1
+ 17 20716
+ 127 20289
+ 15428 128
= 28920 28921
spec 9466 5146 9467
spec 28922 127 28923
+ 17 20777
+ 127 20779
= 28926 128
refl 28925
law 28928
subst 28927 20777 20716 20782 28929
+ 127 143
= 28575 28931
spec 9485 127 9486
spec 28932 5146 28933
subst 28918 28925 28919 28930 28934
subst 28918 28919 28912 28924 28935
= 28913 28575
refl 847
law 28938
subst 28937 846 5146 6854 28939
subst 28915 28916 28912 28936 28940
subst 28914 847 28912 28941 28939
= 28910 128
= 14822 143
subst 28944 846 5146 6854 15408
subst 15300 20777 20716 20782 28945
refl 28909
law 28947
subst 28943 856 20716 28946 28948
subst 28911 28919 28912 28924 28949
subst 28911 28912 847 28942 28950
= 28907 128
refl 28906
law 28953
subst 28952 855 856 3177 28954
subst 28908 28909 847 28951 28955
+ 20248 842
= 1 28907
+ 20248 142
+ 17 28959
+ 127 20298
+ 15305 128
= 28961 28962
spec 9466 20248 9467
spec 28963 142 28964
+ 142 20248
spec 9413 20248 9414
= 15298 9411
spec 6121 5 6122
refl 855
law 28970
subst 28968 843 20248 28969 28971
subst 15299 28966 28959 28967 28972
subst 28952 855 28959 28973 28954
subst 28908 28960 28957 28965 28974
subst 28958 28906 28957 28975 28954
+ 842 20248
+ 9455 15305
= 28978 1
+ 17 28966
+ 764 15305
+ 127 28981
= 28982 128
refl 28980
law 28984
subst 28983 28966 28959 28967 28985
spec 9481 20248 9487
subst 28979 28980 28960 28986 28987
subst 28979 28960 28957 28965 28988
= 28898 9479
refl 844
law 28991
subst 28990 843 20248 28969 28992
subst 28905 28977 28957 28989 28993
subst 28905 28957 28906 28976 28994
subst 28905 28906 847 28956 28995
mp 848 28904 28996
intro 28997
mp 28902 28903 28998
intro 28999
mp 28897 3177 29000
intro 29001
gen 29002
mp 859 3177 29003
intro 29004
dne 29005
mp 28887 3177 29006
intro 29007
gen 29008
mp 862 3177 29009
intro 29010
dne 29011
intro 29012
gen 29013
gen 29014
gen 29015
gen 29016
mp 873 28878 29017
intro 29018
= 15298 1013
imp 29020 89
all 29021
imp 29022 89
spec 27672 5 3177
spec 29021 1 3177
= 28906 28909
+ 1 15298
+ 1 14822
= 29027 29028
= 15298 14822
imp 29029 29030
+ 1 28013
= 29032 13
= 28013 5
imp 29033 29034
all 29035
spec 46 855 3177
spec 29036 856 29037
spec 29031 17 29038
= 1 28910
subst 29040 28909 28912 28950 28948
subst 28915 28912 28909 29041 28941
subst 28905 847 28909 29042 3177
= 1 28898
subst 29044 844 28957 28994 28992
subst 28908 28957 844 29045 28975
subst 28908 844 28909 29043 29046
mp 29026 29039 29047
mp 857 29025 29048
intro 29049
mp 29023 29024 29050
intro 29051
mp 27674 3177 29052
intro 29053
gen 29054
mp 850 3177 29055
intro 29056
dne 29057
mp 1020 3177 29058
intro 29059
gen 29060
mp 853 3177 29061
intro 29062
dne 29063
intro 29064
gen 29065
gen 29066
gen 29067
gen 29068
mp 868 29019 29069
intro 29070
+ 163 1
= 29072 142
imp 29073 89
imp 601 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
imp 597 29079
imp 29080 89
imp 26995 29081
imp 29082 89
imp 29083 89
all 29084
imp 26228 89
imp 577 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 443 29091
imp 29092 89
imp 620 29093
imp 29094 89
imp 29095 89
all 29096
imp 29097 89
spec 628 17 3177
spec 29098 5 29099
= 741 26978
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
spec 29105 1 3177
+ 127 10196
= 27964 29109
spec 832 0 3177
= 728 1
+ 163 17
= 29113 1
+ 142 28831
= 1 29115
= 29115 1
= 29115 143
refl 29109
law 29119
subst 29118 10196 0 28858 29120
subst 29117 9068 127 21323 29121
subst 29116 29109 127 29122 29120
= 162 764
imp 29124 89
imp 798 29125
imp 29126 89
imp 29127 89
all 29128
imp 29129 89
imp 1470 29130
imp 29131 89
imp 27267 29132
imp 29133 89
imp 2186 2948
= 27015 764
imp 29136 89
all 29137
imp 29138 89
imp 29139 89
imp 601 29140
imp 29141 89
imp 1470 29142
imp 29143 89
imp 29135 29144
imp 29145 89
imp 29146 29073
imp 29134 29147
imp 973 292
+ 9972 1
= 29150 1009
imp 29151 89
imp 10705 29152
imp 29153 89
imp 29154 89
all 29155
imp 29156 89
imp 979 29157
imp 29158 89
imp 29149 29159
imp 29160 89
imp 973 3667
= 997 1009
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
imp 798 29167
imp 29168 89
imp 979 29169
imp 29170 89
imp 29162 29171
imp 29172 89
imp 29173 800
imp 29161 29174
all 29175
= 603 1604
imp 29177 89
imp 601 29178
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
imp 597 29183
imp 29184 89
imp 593 29185
imp 29186 89
imp 592 5398
= 632 1604
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
imp 577 29193
imp 29194 89
imp 597 29195
imp 29196 89
imp 29188 29197
imp 29198 89
= 578 1009
imp 29199 29200
imp 29187 29201
all 29202
all 29203
spec 828 127 3177
spec 29204 17 29205
spec 29176 1 29206
spec 29148 5 29207
mp 29083 29208 3177
mp 1045 29209 3177
subst 29114 127 29109 29123 29210
+ 6184 5
= 1 29113
= 29113 42
refl 650
law 29215
subst 29214 70 6184 11106 29216
subst 29213 650 29212 29217 29216
+ 5 6184
spec 7917 6184 7918
= 728 25
refl 27964
law 29222
subst 29221 70 6184 11106 29223
subst 29112 29219 29212 29220 29224
subst 29112 29212 650 29218 29225
subst 29112 650 29109 29211 29226
mp 29110 29111 29227
intro 29228
mp 834 29108 29229
intro 29230
mp 29107 3177 29231
intro 29232
gen 29233
mp 29085 29100 29234
intro 29235
dne 29236
intro 29237
gen 29238
gen 29239
gen 29240
mp 841 29071 29241
intro 29242
imp 2186 592
+ 789 1
= 29245 764
imp 29246 89
imp 798 29247
imp 29248 89
imp 29249 89
all 29250
imp 29251 89
imp 1470 29252
imp 29253 89
imp 29244 29254
imp 29255 89
imp 29146 607
imp 29256 29257
imp 1470 29258
imp 29173 803
imp 29161 29260
imp 979 29261
all 29262
imp 29200 89
imp 577 29264
imp 29265 89
imp 29199 29266
imp 29187 29267
imp 597 29268
all 29269
all 29270
spec 822 127 3177
spec 29271 17 29272
spec 29263 5 29273
spec 29259 1 29274
mp 597 29275 14624
mp 614 29276 3177
mp 643 29277 3177
mp 579 3177 3177
intro 29279
intro 29280
mp 581 29278 29281
intro 29282
dne 29283
mp 579 3177 29284
intro 29285
= 1539 1
= 1539 13
= 602 1
= 602 6184
subst 29290 17 0 3177 13673
subst 29289 956 0 8554 29291
refl 578
law 29293
subst 29288 69 0 29292 29294
subst 29287 2 1 10235 29295
subst 29287 1 127 27538 29296
mp 579 3177 29297
intro 29298
mp 2237 29286 29299
intro 29300
dne 29301
intro 29302
intro 29303
gen 29304
gen 29305
gen 29306
gen 29307
mp 829 29243 29308
intro 29309
mp 611 3177 3177
intro 29311
intro 29312
mp 613 3177 29313
intro 29314
dne 29315
mp 597 29316 3177
= 1539 142
imp 29318 89
imp 2192 29319
imp 29320 89
+ 5370 1
= 29322 1009
imp 29323 89
imp 10705 29324
imp 29325 89
imp 2187 89
imp 16032 29327
+ 789 5
= 29329 764
imp 29330 89
imp 983 29331
imp 29332 89
+ 5370 17
= 29334 1009
imp 29335 89
imp 27572 29336
imp 29337 89
imp 27345 27389
imp 29338 29339
= 435 1604
imp 29341 89
all 29342
imp 29343 89
+ 2992 127
= 29345 1604
imp 29346 89
imp 29344 29347
imp 29348 89
imp 19551 28669
imp 29350 89
imp 27365 29351
imp 29349 29352
all 29353
+ 5320 17
= 29355 1749
imp 29356 89
imp 16298 29357
imp 29358 89
= 1009 5
imp 29360 806
imp 29361 89
imp 27386 29362
imp 29359 29363
all 29364
all 29365
spec 27412 127 27428
spec 29366 5 29367
spec 29354 1 29368
spec 29340 17 29369
mp 29333 29370 3177
mp 27324 29371 3177
mp 2187 3177 3177
intro 29373
intro 29374
mp 29328 29372 29375
intro 29376
dne 29377
subst 29326 5 17 29378 3177
intro 29379
mp 27324 29380 27444
mp 794 3177 29381
intro 29382
gen 29383
mp 27318 3177 29384
intro 29385
dne 29386
intro 29387
mp 27319 29388 27458
intro 29389
mp 2192 29390 27466
intro 29391
mp 1470 27478 3177
mp 27322 29392 29393
intro 29394
mp 604 3177 3177
intro 29396
intro 29397
mp 606 3177 29398
intro 29399
dne 29400
mp 604 29395 29401
intro 29402
mp 601 3177 3177
intro 29404
intro 29405
mp 606 3177 29406
intro 29407
dne 29408
mp 601 29403 29409
intro 29410
mp 607 29411 3177
mp 29321 3177 29412
intro 29413
gen 29414
mp 609 29317 29415
intro 29416
dne 29417
intro 29418
intro 29419
intro 29420
gen 29421
gen 29422
gen 29423
gen 29424
mp 823 29310 29425
intro 29426
= 764 208
imp 29428 89
all 29429
spec 549 142 3177
spec 26920 142 26921
mp 19939 29432 26926
intro 27442
intro 29434
mp 793 3177 29435
intro 29436
dne 29437
mp 788 29433 29438
mp 979 29431 29439
= 142 17
imp 804 89
imp 29441 29442
imp 29443 89
= 435 6
imp 29445 89
all 29446
imp 29447 89
* 208 142
+ 29449 127
= 29450 1009
imp 29451 89
imp 29448 29452
imp 29453 89
+ 8597 5
= 29455 1009
imp 29456 89
imp 188 29457
imp 29458 89
= 9411 127
imp 29460 89
all 29461
imp 29462 89
imp 18409 24242
imp 11880 29464
spec 229 142 3177
spec 29465 17 29466
= 480 183
imp 29468 89
all 29469
imp 29470 89
+ 8602 17
= 29472 1604
+ 58 142
= 29474 1604
imp 29475 1474
imp 29473 29476
imp 29471 29477
= 435 394
imp 29479 89
all 29480
imp 29481 89
+ 22952 127
= 29483 1749
+ 23434 764
= 29485 1749
imp 29486 219
imp 29484 29487
imp 29482 29488
all 29489
= 3262 434
imp 29491 89
all 29492
imp 29493 89
+ 3413 142
= 29495 1782
= 1647 1782
imp 29497 219
imp 29496 29498
imp 29494 29499
all 29500
all 29501
= 771 2523
= 774 2523
imp 29504 219
imp 29503 29505
imp 769 29506
all 29507
all 29508
all 29509
all 29510
spec 783 1009 3177
spec 29511 1 29512
spec 19628 5 29513
spec 29502 127 29514
spec 29490 17 29515
spec 29478 142 29516
mp 188 29517 3177
mp 29456 29518 3177
mp 29451 29519 3177
mp 29463 29467 29520
= 3262 183
imp 29522 89
all 29523
imp 29524 89
+ 19770 142
= 29526 1604
+ 58 17
= 29528 1604
imp 29529 18409
imp 29527 29530
imp 29525 29531
= 4937 394
imp 29533 89
all 29534
imp 29535 89
+ 22952 764
= 29537 1749
+ 23434 127
= 29539 1749
imp 29540 219
imp 29538 29541
imp 29536 29542
all 29543
= 6234 434
imp 29545 89
all 29546
imp 29547 89
+ 3413 1009
= 29549 1782
imp 29550 29498
imp 29548 29551
all 29552
all 29553
spec 19628 127 29513
spec 29554 5 29555
spec 29544 142 29556
spec 29532 17 29557
mp 29448 29558 3177
mp 29451 29559 3177
mp 29456 29560 3177
mp 19876 29521 29561
mp 29441 3177 29562
+ 29449 5
= 29450 29564
= 9724 42
imp 29566 29441
spec 19553 5 19554
spec 29567 29449 29568
= 29526 1
= 29472 29528
subst 3667 142 17 29562 7888
refl 29455
law 29573
subst 29571 17 142 29572 29574
= 1 29472
subst 29576 29455 1009 3177 29574
subst 17600 29455 29564 29575 29577
subst 29570 1009 29564 29578 3177
mp 29565 29569 29579
mp 804 29563 29580
intro 29581
intro 29582
mp 29456 3177 3177
intro 29584
intro 29585
mp 29458 3177 29586
intro 29587
dne 29588
mp 29456 29583 29589
intro 29590
mp 188 3177 3177
intro 29592
intro 29593
mp 29458 3177 29594
intro 29595
dne 29596
mp 188 29591 29597
intro 29598
+ 7880 17
= 29600 1604
imp 29601 89
imp 5210 29602
imp 29603 89
subst 29604 764 208 3177 3177
mp 29459 29599 29605
intro 29606
mp 29451 3177 3177
intro 29608
intro 29609
mp 29453 3177 29610
intro 29611
dne 29612
mp 29451 29607 29613
intro 29614
mp 29448 3177 3177
intro 29616
intro 29617
mp 29453 3177 29618
intro 29619
dne 29620
mp 29448 29615 29621
intro 29622
= 3262 5
imp 29624 89
all 29625
imp 29626 89
+ 5146 142
= 29628 1604
imp 29629 89
imp 29627 29630
imp 29631 89
subst 29632 764 208 3177 3177
mp 29454 29623 29633
mp 29444 3177 29634
intro 29635
gen 29636
mp 29430 29440 29637
intro 29638
dne 29639
intro 29640
intro 29641
gen 29642
gen 29643
gen 29644
gen 29645
gen 29646
gen 29647
mp 816 29427 29648
intro 29649
s 19557
+ 29651 1
= 29652 19557
imp 29653 89
all 29654
imp 29655 89
spec 196 771 3177
+ 19572 1
= 29658 19557
imp 29659 89
all 29660
imp 29661 89
= 29652 19572
imp 29663 89
all 29664
imp 29665 89
+ 16490 764
s 29667
+ 29668 1
* 1844 17
+ 29670 142
= 29669 29671
imp 29672 89
all 29673
imp 29674 89
+ 29671 1
= 29676 5
imp 29677 89
all 29678
imp 29679 89
= 29669 5
imp 29681 89
all 29682
imp 29683 89
imp 29680 29684
imp 29675 29685
* 2058 142
+ 29687 1009
s 29688
+ 29689 1
= 29690 17
imp 29691 89
all 29692
imp 29693 89
= 29690 5
imp 29695 89
all 29696
imp 29697 89
imp 123 29698
imp 29694 29699
all 29700
s 771
spec 140 29702 3177
spec 29701 774 29703
spec 29686 771 29704
+ 16043 765
+ 29706 1
= 29707 19572
imp 29708 89
all 29709
imp 29710 89
= 29652 29706
imp 29712 89
all 29713
imp 29714 89
+ 16490 1844
= 29669 29716
imp 29717 89
all 29718
imp 29719 89
+ 29716 1
= 29721 5
imp 29722 89
all 29723
imp 29724 89
imp 29725 29684
imp 29720 29726
+ 770 434
spec 29701 29728 29703
spec 29727 774 29729
+ 16043 434
+ 29731 1
= 29732 29706
imp 29733 89
all 29734
imp 29735 89
= 29652 29731
imp 29737 89
all 29738
imp 29739 89
+ 16490 765
= 29669 29741
imp 29742 89
all 29743
imp 29744 89
+ 29741 1
= 29746 5
imp 29747 89
all 29748
imp 29749 89
imp 29750 29684
imp 29745 29751
+ 770 394
spec 29701 29753 29703
spec 29752 29728 29754
= 29702 29753
= 29651 1
imp 29757 29684
spec 125 29702 3177
spec 29758 29753 29759
= 1 29731
addS 770 127
law 29762
refl 29753
law 29764
subst 29761 29753 29702 29763 29765
mp 29756 29760 29766
mp 29740 29755 29767
+ 16043 1
= 29769 16043
imp 29770 89
all 29771
imp 29772 89
+ 16490 1
= 29774 16490
imp 29775 89
all 29776
imp 29777 89
+ 16490 5
= 29746 29779
imp 29780 89
all 29781
imp 29782 89
imp 29627 29783
imp 29778 29784
+ 29687 1
= 29786 29687
imp 29787 89
all 29788
imp 29789 89
+ 29687 17
+ 29791 1
+ 29687 5
= 29792 29793
imp 29794 89
all 29795
imp 29796 89
imp 123 29797
imp 29790 29798
all 29799
+ 17673 1
= 29801 127
imp 29802 89
all 29803
imp 29804 89
+ 17673 17
+ 29806 1
= 29807 150
imp 29808 89
all 29809
imp 29810 89
imp 123 29811
imp 29805 29812
all 29813
all 29814
spec 159 770 3177
spec 29815 770 29816
spec 29800 394 29817
spec 29785 434 29818
spec 107 770 3177
mp 29773 29819 29820
mp 769 29821 3177
mp 29736 29768 29822
mp 29715 29730 29823
+ 1982 1
= 29825 19572
imp 29826 89
all 29827
imp 29828 89
= 29707 1982
imp 29830 89
all 29831
imp 29832 89
= 29721 29670
imp 29834 89
all 29835
imp 29836 89
+ 29670 1
= 29838 5
imp 29839 89
all 29840
imp 29841 89
imp 29842 29725
imp 29837 29843
+ 29687 2058
+ 29845 1
= 29846 17
imp 29847 89
all 29848
imp 29849 89
= 29846 5
imp 29851 89
all 29852
imp 29853 89
imp 123 29854
imp 29850 29855
all 29856
spec 140 29728 3177
spec 29857 773 29858
spec 29844 774 29859
* 765 183
+ 29861 1
= 29862 1982
imp 29863 89
all 29864
imp 29865 89
= 29707 29861
imp 29867 89
all 29868
imp 29869 89
* 1844 394
= 29721 29871
imp 29872 89
all 29873
imp 29874 89
+ 29871 1
= 29876 5
imp 29877 89
all 29878
imp 29879 89
imp 29880 29725
imp 29875 29881
* 434 6
spec 29857 29883 29858
spec 29882 773 29884
= 29728 29883
= 29706 1
imp 29887 29725
spec 125 29728 3177
spec 29888 29883 29889
= 1 29861
mulS 434 5
law 29892
refl 29883
law 29894
subst 29891 29883 29728 29893 29895
mp 29886 29890 29896
mp 29870 29885 29897
= 29876 2541
imp 29899 89
all 29900
imp 29901 89
imp 5210 29902
imp 16489 29903
= 6234 2058
imp 29905 89
all 29906
imp 29907 89
* 2058 17
+ 29909 1
= 29910 3294
imp 29911 89
all 29912
imp 29913 89
imp 123 29914
imp 29908 29915
all 29916
= 17572 127
imp 29918 89
all 29919
imp 29920 89
* 2626 17
+ 29922 1
= 29923 163
imp 29924 89
all 29925
imp 29926 89
imp 123 29927
imp 29921 29928
all 29929
all 29930
spec 172 434 3177
spec 29931 434 29932
spec 29917 6 29933
spec 29904 1 29934
mp 16485 29935 16528
mp 201 29936 3177
mp 29866 29898 29937
mp 29833 29860 29938
= 774 774
spec 29827 17 3177
mp 29940 29941 19686
intro 29942
mp 29829 29939 29943
mp 29711 29824 29944
mp 29666 29705 29945
= 774 771
= 19572 1
imp 29948 29680
spec 125 774 3177
spec 29949 771 29950
= 1 19557
refl 771
law 29953
subst 29952 771 764 3177 29954
subst 29948 764 771 29955 3177
mp 29947 29951 29956
mp 29662 29946 29957
mp 29656 29657 29958
intro 29959
mp 201 29960 26567
intro 29961
dne 29962
intro 29963
intro 29964
intro 29965
gen 29966
gen 29967
gen 29968
gen 29969
gen 29970
gen 29971
mp 784 29650 29972
intro 29973
spec 14828 1 3177
= 743 741
spec 14816 5 3177
+ 142 9972
= 1 29978
refl 741
law 29980
subst 29979 741 743 3177 29981
mp 29976 29977 29982
intro 29983
mp 14818 29975 29984
intro 29985
mp 14830 3177 29986
intro 29987
gen 29988
mp 746 3177 29989
intro 29990
dne 29991
mp 14821 3177 29992
intro 29993
gen 29994
mp 749 3177 29995
intro 29996
dne 29997
intro 29998
gen 29999
gen 30000
gen 30001
mp 763 29974 30002
intro 30003
+ 127 161
= 742 30005
imp 30006 89
all 30007
imp 30008 89
= 742 161
imp 30010 89
all 30011
imp 30012 89
= 846 9482
imp 30014 89
all 30015
imp 30016 89
imp 30017 7784
imp 5421 30018
= 1012 18
imp 30020 89
all 30021
imp 30022 89
imp 30023 6200
imp 11912 30024
all 30025
spec 726 127 3177
spec 30026 17 30027
spec 30019 163 30028
= 163 163
spec 30011 5 3177
refl 163
law 30032
mp 30030 30031 30033
intro 30034
mp 30013 30029 30035
= 330 728
spec 30007 1 3177
= 740 1
= 1 30005
refl 728
law 30041
subst 30040 728 729 3177 30042
+ 0 740
= 1 30044
= 30044 1
+ 0 7880
spec 3 7880 3177
= 30044 2
refl 729
law 30050
subst 30049 330 7880 14401 30051
subst 30046 30047 7880 30048 30052
subst 30045 729 7880 30053 30051
subst 30039 7880 729 30054 14401
subst 30039 729 728 30043 30055
mp 30037 30038 30056
intro 30057
mp 30009 30036 30058
mp 2156 3177 30059
intro 30060
gen 30061
mp 732 3177 30062
intro 30063
dne 30064
mp 334 3177 30065
intro 30066
gen 30067
mp 735 3177 30068
intro 30069
dne 30070
intro 30071
gen 30072
gen 30073
mp 739 30004 30074
intro 30075
= 330 8099
imp 30077 89
all 30078
imp 30079 89
= 742 18
imp 30081 89
all 30082
imp 30083 89
imp 30084 1232
imp 6191 30085
= 846 18
imp 30087 89
all 30088
imp 30089 89
imp 30090 5421
imp 6866 30091
all 30092
spec 721 17 3177
spec 30093 1 30094
spec 30086 5 30095
mp 338 30096 3177
subst 1232 8 13 10526 3177
mp 30080 30097 30098
intro 30099
intro 30100
gen 30101
gen 30102
gen 30103
mp 727 30076 30104
intro 30105
+ 2413 1
= 30107 142
imp 30108 89
all 30109
imp 30110 89
spec 102 142 3177
subst 11912 0 17 10265 30112
intro 30113
= 128 0
imp 30115 89
all 30116
imp 30117 89
spec 712 17 3177
+ 0 142
= 28575 30120
imp 30121 89
all 30122
imp 30123 89
+ 0 5
= 9483 30125
imp 30126 89
all 30127
imp 30128 89
= 143 0
imp 30130 89
all 30131
imp 30132 89
imp 30129 30133
+ 1569 1
= 30135 18
imp 30136 89
all 30137
imp 30138 89
imp 30139 18514
all 30140
spec 181 17 3177
spec 30141 0 30142
spec 30134 127 30143
= 30107 30120
imp 30145 89
all 30146
imp 30147 89
= 28575 2413
imp 30149 89
all 30150
imp 30151 89
= 28588 12046
imp 30153 89
all 30154
imp 30155 89
+ 12046 1
= 30157 5
imp 30158 89
all 30159
imp 30160 89
imp 30161 28600
imp 30156 30162
+ 0 127
spec 28615 877 28616
spec 30163 30164 30165
= 845 877
= 8031 1
imp 30168 28600
spec 125 845 3177
spec 30169 877 30170
= 1 2413
spec 9725 17 9726
refl 877
law 30174
subst 30172 877 845 30173 30175
mp 30167 30171 30176
mp 30152 30166 30177
= 143 30120
imp 30179 89
all 30180
imp 30181 89
= 30157 764
imp 30183 89
all 30184
imp 30185 89
imp 18265 30161
imp 30186 30187
+ 12802 1
= 30189 17
imp 30190 89
all 30191
imp 30192 89
= 30189 5
imp 30194 89
all 30195
imp 30196 89
imp 123 30197
imp 30193 30198
all 30199
spec 140 877 3177
spec 30200 127 30201
spec 30188 30164 30202
mp 30111 30203 3177
= 127 30164
spec 19922 30164 19923
= 1 30120
spec 3 127 3177
refl 30164
law 30209
subst 30207 30164 127 30208 30210
mp 30205 30206 30211
mp 30182 30204 30212
mp 30148 30178 30213
mp 30124 30144 30214
mp 30118 30119 30215
mp 592 30114 30216
intro 30217
= 27341 142
imp 30219 89
all 30220
imp 30221 89
= 30107 843
imp 30223 89
all 30224
imp 30225 89
= 30157 13722
imp 30227 89
all 30228
imp 30229 89
+ 13722 1
= 30231 5
imp 30232 89
all 30233
imp 30234 89
imp 30235 30161
imp 30230 30236
spec 30200 742 30201
spec 30237 127 30238
= 877 742
= 2413 1
imp 30241 30161
spec 125 877 3177
spec 30242 742 30243
subst 5150 742 877 3177 5152
mp 30240 30244 30245
mp 30226 30239 30246
= 29150 142
imp 30248 89
all 30249
imp 30250 89
= 27341 9972
imp 30252 89
all 30253
imp 30254 89
= 30231 27355
imp 30256 89
all 30257
imp 30258 89
+ 27355 1
= 30260 5
imp 30261 89
all 30262
imp 30263 89
imp 30264 30235
imp 30259 30265
+ 15294 1
= 30267 17
imp 30268 89
all 30269
imp 30270 89
= 30267 5
imp 30272 89
all 30273
imp 30274 89
imp 123 30275
imp 30271 30276
all 30277
spec 140 742 3177
spec 30278 740 30279
spec 30266 127 30280
= 9423 1009
imp 30282 89
all 30283
imp 30284 89
= 30231 1010
imp 30286 89
all 30287
imp 30288 89
imp 123 30289
imp 30285 30290
= 16290 1604
imp 30292 89
all 30293
imp 30294 89
+ 15451 1
= 30296 6152
imp 30297 89
all 30298
imp 30299 89
imp 123 30300
imp 30295 30301
all 30302
= 16299 127
imp 30304 89
all 30305
imp 30306 89
+ 28017 1
= 30308 163
imp 30309 89
all 30310
imp 30311 89
imp 123 30312
imp 30307 30313
all 30314
all 30315
spec 172 142 3177
spec 30316 142 30317
spec 30303 1 30318
spec 30291 5 30319
spec 107 142 3177
mp 28628 30320 30321
mp 219 30322 25705
mp 30255 30281 30323
= 740 127
= 9972 1
imp 30326 30264
spec 125 740 3177
spec 30327 127 30328
mp 30325 30329 3177
mp 30251 30324 30330
mp 30222 30247 30331
mp 30111 30218 30332
mp 3677 3177 30333
intro 30334
= 1012 142
imp 30336 89
all 30337
imp 30338 89
spec 30337 1 3177
= 14814 2413
= 20859 9724
= 1010 142
imp 30342 30343
+ 1 15451
= 30345 13
= 15451 5
imp 30346 30347
all 30348
spec 46 846 3177
spec 30349 127 30350
spec 30344 142 30351
= 1011 1
+ 27355 1010
= 30354 1
* 1009 150
= 30356 1
= 30356 1012
refl 9985
law 30359
subst 30358 25 5 3177 30360
subst 30357 843 2413 3177 30361
= 1 30356
* 1009 128
+ 27355 1012
= 30364 30365
* 1604 8
+ 6152 5744
= 30367 30368
all 30369
spec 74 764 3177
spec 30370 17 30371
spec 30366 1 30372
subst 30363 9985 9986 30373 30360
subst 30355 9985 2413 30362 30374
= 1011 20859
= 1 27355
refl 9972
law 30378
subst 30377 9972 142 3177 30379
refl 14814
law 30381
subst 30376 142 9972 30380 30382
subst 30353 9986 2413 30375 30383
mp 30341 30352 30384
mp 3674 30340 30385
intro 30386
mp 30339 3177 30387
intro 30388
gen 30389
mp 122 3177 30390
intro 30391
dne 30392
mp 3677 3177 30393
intro 30394
mp 215 30335 30395
intro 30396
dne 30397
mp 3677 3177 30398
intro 30399
gen 30400
mp 9960 3177 30401
intro 30402
dne 30403
mp 6191 3177 30404
intro 30405
gen 30406
mp 333 3177 30407
intro 30408
dne 30409
intro 30410
intro 30411
gen 30412
gen 30413
gen 30414
mp 722 30106 30415
intro 30416
spec 228 0 25736
mp 711 30418 3177
mp 112 30419 5218
intro 30420
gen 30421
mp 713 30417 30422
intro 30423
spec 3216 1 3177
subst 515 5 694 3177 4824
subst 26036 694 5 30426 26039
mp 699 30425 30427
intro 30428
mp 3218 3177 30429
intro 30430
gen 30431
mp 697 3177 30432
intro 30433
dne 30434
intro 30435
mp 703 3177 30436
spec 1214 1 3177
subst 25819 677 5 3177 25822
subst 805 677 694 26039 30439
mp 695 30438 30440
intro 30441
mp 1216 3177 30442
intro 30443
gen 30444
mp 701 3177 30445
intro 30446
dne 30447
intro 30448
mp 704 30437 30449
intro 30450
gen 30451
mp 708 30424 30452
intro 30453
= 8 51
imp 30455 89
all 30456
imp 30457 89
spec 228 51 25736
spec 246 51 14592
mp 686 3177 3177
intro 30461
intro 30462
mp 688 3177 30463
intro 30464
dne 30465
spec 554 51 3177
mp 672 30466 30467
mp 676 3177 3177
intro 30469
intro 30470
mp 684 30468 30471
intro 30472
dne 30473
mp 676 30460 30474
mp 30458 30459 30475
mp 302 30476 24818
intro 30477
intro 30478
gen 30479
gen 30480
mp 693 30454 30481
intro 30482
= 578 142
imp 30484 89
imp 577 30485
imp 30486 89
imp 30487 89
all 30488
imp 30489 89
imp 30490 89
all 30491
imp 30492 89
imp 302 30493
spec 590 5 3177
spec 30494 1 30495
mp 302 30496 24818
imp 643 89
all 30498
imp 30499 89
imp 29146 89
all 30501
imp 30502 89
spec 30501 1 3177
imp 607 29146
imp 803 29173
all 30506
imp 29266 29199
all 30508
all 30509
spec 647 127 3177
spec 30510 17 30511
spec 30507 5 30512
spec 30505 1 30513
mp 582 30514 3177
mp 643 30504 30515
intro 30516
mp 30503 3177 30517
intro 30518
gen 30519
mp 584 3177 30520
intro 30521
dne 30522
mp 30500 3177 30523
intro 30524
gen 30525
mp 587 30497 30526
intro 30527
dne 30528
mp 664 3177 30529
intro 30530
= 5 5
imp 206 30532
+ 59 17
= 30534 17
imp 30535 89
all 30536
imp 30537 89
imp 30538 89
imp 201 30539
imp 30540 89
imp 302 30541
imp 30542 89
imp 30533 30543
imp 30544 89
spec 662 5 3177
intro 4824
mp 30533 3177 30547
spec 5389 1 5390
mp 302 30549 3177
mp 5387 30550 4844
intro 30551
dne 30552
intro 30553
mp 30542 30548 30554
intro 30555
mp 30545 30546 30556
intro 30557
mp 664 3177 30558
intro 30559
mp 207 30531 30560
intro 30561
dne 30562
gen 30563
gen 30564
mp 666 30483 30565
intro 30566
imp 201 302
imp 24373 30568
spec 3850 208 3851
spec 30569 17 30570
spec 26923 1 26924
mp 112 30572 5218
mp 554 30571 30573
mp 581 3177 14628
intro 30575
dne 30576
mp 577 30574 30577
mp 597 10252 30578
mp 10251 30579 10265
intro 30580
dne 30581
intro 30582
mp 631 3177 30583
mp 577 3177 30577
spec 634 5 3177
mp 581 3177 29281
intro 30587
dne 30588
mp 579 30586 30589
intro 30590
mp 636 30585 30591
intro 30592
intro 30593
mp 640 30584 30594
intro 30595
intro 30596
gen 30597
gen 30598
gen 30599
gen 30600
mp 648 30567 30601
intro 30602
imp 29085 89
imp 803 89
all 30605
imp 30606 89
imp 1470 30607
imp 30608 89
imp 27014 30609
imp 30610 89
imp 30611 89
all 30612
imp 30613 89
spec 30612 5 3177
imp 607 29256
imp 803 29161
all 30617
imp 29266 29187
all 30619
all 30620
spec 618 127 3177
spec 30621 17 30622
spec 30618 5 30623
spec 30616 1 30624
mp 582 30625 3177
mp 614 30615 30626
intro 30627
mp 30614 3177 30628
intro 30629
gen 30630
mp 584 3177 30631
intro 30632
dne 30633
mp 30604 3177 30634
intro 30635
gen 30636
mp 587 30497 30637
intro 30638
dne 30639
mp 627 3177 30640
intro 30641
imp 206 25729
+ 10195 1
= 30644 17
imp 30645 89
imp 317 30646
imp 30647 89
imp 30648 89
all 30649
imp 30650 89
imp 302 30651
imp 30652 89
imp 30643 30653
imp 30654 89
spec 625 0 3177
mp 30643 3177 25743
mp 30652 30657 30554
intro 30658
mp 30655 30656 30659
intro 30660
mp 627 3177 30661
intro 30662
mp 207 30642 30663
intro 30664
dne 30665
gen 30666
gen 30667
mp 629 30603 30668
intro 30669
mp 593 3177 30583
spec 608 1 3177
mp 582 30672 3177
intro 30673
intro 30674
mp 611 30671 30675
intro 30676
intro 30677
gen 30678
gen 30679
gen 30680
gen 30681
mp 619 30670 30682
intro 30683
imp 29079 89
all 30685
imp 30686 89
imp 29091 89
all 30688
imp 30689 89
+ 23434 5
= 30691 142
imp 30692 89
all 30693
imp 30694 89
imp 30695 89
imp 5182 30696
imp 30697 89
imp 30698 89
all 30699
spec 572 1 3177
spec 571 17 30701
+ 3413 1
= 30703 764
imp 30704 89
imp 14591 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30710 89
all 30711
imp 30712 89
+ 770 1
= 30714 1009
imp 30715 89
imp 21990 30716
imp 30717 89
imp 30718 89
all 30719
imp 30720 89
imp 30721 89
all 30722
imp 30723 89
spec 30722 1 3177
imp 1646 30693
imp 30726 89
spec 30708 5 3177
mp 30692 19730 3177
intro 30729
mp 30727 30728 30730
intro 30731
mp 30710 30725 30732
intro 30733
mp 30724 3177 30734
intro 30735
gen 30736
mp 30694 3177 30737
intro 30738
dne 30739
intro 30740
mp 30695 3177 3177
intro 30742
intro 30743
mp 30697 3177 30744
intro 30745
dne 30746
mp 30695 30741 30747
intro 30748
mp 5182 3177 3177
intro 30750
intro 30751
mp 30697 3177 30752
intro 30753
dne 30754
mp 5182 30749 30755
intro 30756
mp 30698 30757 3177
mp 30713 3177 30758
intro 30759
gen 30760
mp 30700 30702 30761
intro 30762
dne 30763
subst 30690 208 5 23451 30764
mp 30687 3177 30765
intro 30766
gen 30767
mp 211 23433 30768
intro 30769
dne 30770
intro 30771
gen 30772
gen 30773
mp 591 30684 30774
intro 30775
= 561 183
imp 30777 89
all 30778
imp 30779 89
imp 30780 89
imp 559 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 571 30786
all 30787
= 30691 0
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
imp 5182 30793
imp 30794 89
imp 30795 89
all 30796
imp 30797 89
ind 571
+ 58 0
= 30800 0
imp 30801 89
all 30802
imp 30803 89
imp 30804 89
imp 554 30805
imp 30806 89
spec 30796 0 3177
* 208 0
+ 30809 0
= 30810 0
spec 30802 0 3177
* 6 0
+ 30813 0
= 30814 1
mul0 208
law 30816
add0 30809
law 30818
subst 30815 30809 0 30817 30819
mp 30811 30812 30820
intro 30821
mp 30804 24306 30822
intro 30823
mp 30807 30808 30824
intro 30825
mp 30798 30799 30826
+ 773 5
= 30828 394
imp 30829 89
all 30830
imp 30831 89
imp 30832 89
imp 14591 30833
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
mp 565 3177 3177
intro 30839
intro 30840
mp 567 3177 30841
intro 30842
dne 30843
+ 19560 5
= 30845 434
imp 30846 89
all 30847
imp 30848 89
imp 30849 89
imp 21990 30850
imp 30851 89
imp 30852 89
all 30853
imp 30854 89
= 6 394
imp 30856 89
= 11859 434
imp 30858 89
all 30859
imp 30860 89
+ 773 183
= 30862 394
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
imp 30861 30867
imp 30868 89
spec 30853 6 3177
imp 7916 89
imp 30871 11884
imp 5210 30872
spec 225 6 3177
spec 30873 394 30874
mp 18707 30875 3177
mp 30857 30876 3177
mp 30861 3177 30877
+ 560 6
= 30879 183
spec 30864 1 3177
+ 770 183
= 30882 1
s 561
s 19545
= 30885 208
refl 30884
law 30887
subst 30886 561 17 3177 30888
addS 560 5
law 30890
subst 30883 30884 183 30889 30891
mp 30880 30881 30892
intro 30893
mp 30866 30878 30894
intro 30895
mp 30869 30870 30896
intro 30897
mp 30855 3177 30898
intro 30899
+ 773 0
= 30901 394
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
imp 19943 30906
imp 30907 89
spec 30853 0 3177
spec 554 127 3177
mp 19943 3177 30910
* 394 208
+ 30912 0
= 30913 183
spec 30903 208 3177
+ 29883 0
= 30916 1
+ 560 394
= 29728 1
+ 64 1
+ 64 183
= 30920 30921
= 1 434
subst 7883 6 394 3177 7885
refl 394
law 30925
subst 30923 394 6 30924 30926
+ 58 6
refl 30928
law 30929
subst 30922 6 394 30927 30930
subst 30919 30879 183 30892 30931
mulS 394 1
law 30933
add0 30912
law 30935
subst 30917 30912 30918 30934 30936
subst 30917 30918 183 30932 30937
mp 30914 30915 30938
intro 30939
mp 30905 30911 30940
intro 30941
mp 30908 30909 30942
intro 30943
mp 30855 3177 30944
intro 30945
mp 30857 30900 30946
intro 30947
dne 30948
mp 30855 3177 30949
intro 30950
gen 30951
mp 564 30844 30952
intro 30953
dne 30954
intro 30955
mp 567 3177 19714
intro 30957
dne 30958
mp 559 30956 30959
mp 30838 3177 30960
intro 30961
gen 30962
mp 570 3177 30963
intro 30964
dne 30965
intro 30966
gen 30967
mp 30788 30827 30968
gen 30969
mp 573 30776 30970
intro 30971
gen 30573
mp 555 30972 30973
intro 30974
spec 213 1 3177
mp 207 30976 30552
intro 30977
gen 30978
mp 550 30975 30979
intro 30980
imp 317 547
all 30982
all 30983
imp 5182 547
spec 30983 208 3177
spec 30985 1 30986
mp 5178 30987 5186
gen 30988
intro 30989
all 30985
imp 30983 30991
all 30992
imp 5196 547
all 30994
ind 30983
mp 30995 30996 5224
spec 328 1 3177
imp 4706 254
imp 302 30999
spec 225 51 3177
spec 31000 1 31001
mp 302 31002 24818
refl 51
law 31004
subst 259 51 1 3177 31005
mp 259 3177 31006
intro 31007
mp 4706 31003 31008
mp 254 30998 31009
mp 268 31010 3177
imp 267 511
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 577 547
spec 31017 1 3177
mp 317 31018 3177
mp 254 4777 3177
mp 4705 31020 4787
intro 31021
mp 260 31019 31022
imp 1587 89
imp 267 31024
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
spec 31027 1 3177
mp 1069 25841 3177
mp 510 3926 31031
intro 31032
mp 31013 31030 31033
intro 31034
intro 31035
mp 258 31036 7028
intro 31037
mp 267 31038 7033
intro 31039
mp 543 31040 3177
mp 31029 3177 31041
intro 31042
gen 31043
mp 545 31023 31044
intro 31045
dne 31046
intro 31047
mp 319 3177 26932
intro 31049
dne 31050
mp 317 31048 31051
intro 31052
mp 319 3177 4780
intro 31054
dne 31055
mp 254 31053 31056
intro 31057
mp 320 3177 3177
intro 31059
intro 31060
mp 322 3177 31061
intro 31062
dne 31063
mp 320 31058 31064
intro 31065
mp 322 3177 7025
intro 31067
dne 31068
mp 258 31066 31069
intro 31070
mp 323 31071 3177
mp 31016 3177 31072
intro 31073
gen 31074
mp 325 31011 31075
intro 31076
dne 31077
mp 546 3177 31078
intro 31079
imp 92 89
imp 267 31081
imp 31082 89
spec 544 1 3177
mp 92 3926 15594
intro 31085
mp 31083 31084 31086
intro 31087
mp 546 3177 31088
intro 31089
mp 268 31080 31090
intro 31091
dne 31092
mp 546 3177 31093
intro 31094
imp 541 1150
imp 31096 89
spec 544 249 3177
mp 541 3177 3177
subst 702 0 1 4844 4721
mp 702 31099 31100
intro 31101
mp 31097 31098 31102
intro 31103
mp 546 3177 31104
intro 31105
mp 207 31095 31106
intro 31107
dne 31108
intro 31109
intro 31110
imp 601 547
spec 31112 1 3177
mp 577 31113 7135
intro 31114
gen 31115
mp 30983 31111 31116
intro 31117
gen 31118
intro 31119
gen 31120
mp 30993 30997 31121
mp 30984 30990 31122
mp 548 30981 31123
intro 31124
imp 534 89
imp 30458 31126
imp 254 31127
all 31128
= 1166 4083
imp 31130 89
all 31131
imp 31132 89
= 1166 368
imp 31134 89
all 31135
imp 31136 89
imp 219 31126
imp 254 31138
all 31139
imp 31140 541
imp 31137 31141
imp 530 31142
spec 525 249 3177
spec 31143 51 31144
+ 249 0
= 31146 249
spec 528 0 3177
= 31146 1
= 31146 3870
refl 31146
law 31151
subst 31150 249 4085 4166 31152
subst 31149 4136 4085 4140 31153
subst 31149 4085 249 4299 31154
mp 31147 31148 31155
intro 31156
mp 530 31145 31157
+ 1165 51
= 31159 4083
spec 31131 51 3177
= 31159 1
= 1 4083
subst 31163 4083 4087 4245 4242
= 31159 3864
refl 31159
law 31166
subst 31165 1165 4086 4171 31167
subst 31162 4090 4087 4114 31168
subst 31162 4087 4083 31164 31169
mp 31160 31161 31170
intro 31171
mp 31133 31158 31172
= 250 51
imp 31174 89
all 31175
imp 31176 89
spec 196 51 3177
spec 25765 1 25766
spec 25764 51 31179
mp 254 31180 3177
mp 30458 31181 3177
mp 31177 31178 31182
intro 31183
intro 31184
intro 31185
gen 31186
mp 31129 31173 31187
mp 541 31125 31188
intro 31189
= 374 142
imp 31191 89
all 31192
imp 31193 89
= 435 368
imp 31195 89
all 31196
imp 31197 89
imp 31198 89
imp 31194 31199
imp 31200 89
imp 31201 123
all 31202
imp 31203 511
imp 254 31204
all 31205
imp 31206 89
imp 428 31207
imp 31208 89
imp 521 31209
imp 31209 521
imp 31211 89
imp 31210 31212
spec 505 5 3177
mp 31211 3177 3177
intro 31215
intro 31216
mp 31213 31214 31217
intro 31218
dne 31219
imp 1417 31024
imp 254 31221
spec 31222 1 3177
mp 254 31223 3177
imp 5210 89
imp 31225 1417
spec 363 5 3177
spec 31226 1 31227
imp 31201 89
all 31229
spec 416 17 3177
= 435 142
imp 31232 89
all 31233
imp 31234 89
spec 196 127 3177
* 394 394
+ 31237 1
= 31238 142
imp 31239 89
all 31240
imp 31241 89
= 435 31237
imp 31243 89
all 31244
imp 31245 89
* 434 434
= 3262 31247
imp 31248 89
all 31249
imp 31250 89
+ 31247 1
= 31252 5
imp 31253 89
all 31254
imp 31255 89
imp 31256 29627
imp 31251 31257
= 4937 17
imp 31259 89
all 31260
imp 31261 89
= 4937 5
imp 31263 89
all 31264
imp 31265 89
imp 123 31266
imp 31262 31267
all 31268
* 183 183
spec 140 394 3177
spec 31269 31270 31271
spec 31258 127 31272
mp 31246 31273 3177
= 31238 365
imp 31275 89
all 31276
imp 31277 89
= 31252 470
imp 31279 89
all 31280
imp 31281 89
= 471 5
imp 31283 89
all 31284
imp 31285 89
imp 31286 31256
imp 31282 31287
* 765 765
+ 31289 1
= 31290 17
imp 31291 89
all 31292
imp 31293 89
= 31290 5
imp 31295 89
all 31296
imp 31297 89
imp 123 31298
imp 31294 31299
all 31300
spec 140 31270 3177
spec 31301 23447 31302
spec 31288 127 31303
= 31252 69
imp 31305 89
all 31306
imp 31307 89
imp 16313 31308
imp 16309 31309
= 3262 127
imp 31311 89
all 31312
imp 31313 89
= 29769 163
imp 31315 89
all 31316
imp 31317 89
imp 123 31318
imp 31314 31319
all 31320
= 4937 127
imp 31322 89
all 31323
imp 31324 89
= 29838 163
imp 31326 89
all 31327
imp 31328 89
imp 123 31329
imp 31325 31330
all 31331
all 31332
spec 172 183 3177
spec 31333 1 31334
spec 31321 183 31335
spec 31310 1 31336
imp 136 16313
imp 439 31338
= 3262 17
imp 31340 89
all 31341
imp 31342 89
imp 123 29627
imp 31343 31344
all 31345
spec 140 183 3177
spec 31346 5 31347
spec 31339 1 31348
mp 5206 31349 3177
= 374 764
imp 31351 89
all 31352
imp 31353 89
= 3262 368
imp 31355 89
all 31356
imp 31357 89
imp 31358 89
imp 31354 31359
imp 31360 89
imp 31361 136
spec 31362 1 3177
mp 31201 31363 3177
mp 123 31350 31364
mp 5210 31337 31365
mp 5210 31366 31365
mp 31278 31304 31367
mp 31194 3177 3177
intro 31369
intro 31370
mp 31200 3177 31371
intro 31372
dne 31373
mp 31194 31368 31374
mp 31242 31274 31375
mp 31235 31236 31376
mp 89 3177 31377
intro 31378
gen 31379
mp 31230 31231 31380
intro 31381
dne 31382
intro 31383
mp 361 31228 31384
mp 219 31224 31385
mp 510 31386 3177
intro 31387
intro 31388
intro 31389
gen 31390
mp 31206 3856 31391
intro 31392
mp 31209 31220 31393
intro 31394
intro 31395
intro 31396
gen 31397
gen 31398
mp 526 31190 31399
intro 31400
mp 254 3177 4783
imp 487 89
all 31403
spec 416 5 3177
imp 5210 268
imp 2350 31406
imp 338 31407
spec 432 5 3177
spec 31408 17 31409
mp 1069 31410 3177
mp 428 31411 3177
imp 201 5210
imp 29471 31413
spec 16316 208 16317
spec 31414 17 31415
spec 19866 1 19867
imp 31201 136
spec 31418 1 3177
mp 487 31419 3177
mp 123 31417 31420
mp 188 31416 31421
imp 31201 601
spec 468 17 3177
mp 2350 31424 10260
spec 31423 1 31425
mp 487 31426 3177
mp 577 31422 31427
mp 917 31412 31428
mp 2356 31429 3177
mp 89 3177 31430
intro 31431
gen 31432
mp 31404 31405 31433
intro 31434
dne 31435
intro 31436
intro 31437
intro 31438
gen 31439
mp 497 31402 31440
intro 31441
intro 31442
mp 501 3177 31443
mp 254 30998 3177
mp 268 31445 3177
imp 31361 123
all 31447
imp 31448 31024
imp 254 31449
spec 31450 1 3177
mp 2350 10254 3177
mp 597 10252 31452
mp 10251 31453 10265
intro 31454
mp 2237 7013 31455
mp 206 31456 24815
intro 31457
mp 5388 24814 31458
mp 302 31002 31459
imp 5210 806
spec 204 5 3177
spec 31461 17 31462
mp 917 31463 3177
subst 3244 51 1 4787 3441
subst 7006 59 5 31465 7008
subst 805 59 17 3177 31466
mp 2187 31464 31467
intro 31468
mp 259 31469 31006
intro 31470
mp 4706 31460 31471
mp 254 31451 31472
= 471 142
imp 31474 89
all 31475
imp 31476 89
+ 20980 1
= 31478 764
imp 31479 89
all 31480
imp 31481 89
imp 31482 31362
= 471 1009
imp 31484 89
all 31485
imp 31486 89
= 374 1009
imp 31488 89
all 31489
imp 31490 89
= 4937 368
imp 31492 89
all 31493
imp 31494 89
imp 31495 89
imp 31491 31496
imp 31497 89
imp 31498 123
imp 31487 31499
all 31500
spec 491 127 3177
spec 31501 5 31502
spec 31483 1 31503
all 605
imp 31505 89
= 471 602
imp 31507 89
all 31508
imp 31509 89
= 31478 789
imp 31511 89
all 31512
imp 31513 89
= 29245 5
imp 31515 89
all 31516
imp 31517 89
= 31478 5
imp 31519 89
all 31520
imp 31521 89
imp 31518 31522
imp 31514 31523
+ 21001 1
= 31525 17
imp 31526 89
all 31527
imp 31528 89
= 31525 5
imp 31530 89
all 31531
imp 31532 89
imp 123 31533
imp 31529 31534
all 31535
spec 140 365 3177
spec 31536 69 31537
spec 31524 127 31538
= 31478 740
imp 31540 89
all 31541
imp 31542 89
imp 136 31543
imp 22731 31544
= 143 764
imp 31546 89
all 31547
imp 31548 89
= 162 843
imp 31550 89
all 31551
imp 31552 89
imp 123 31553
imp 31549 31554
all 31555
= 29150 163
imp 31557 89
all 31558
imp 31559 89
imp 123 31560
imp 29463 31561
all 31562
all 31563
spec 172 5 3177
spec 31564 17 31565
spec 31556 5 31566
spec 31545 5 31567
imp 132 89
imp 24337 1474
spec 221 17 3177
spec 31570 5 31571
mp 31569 31572 3177
mp 1193 31568 31573
mp 14476 31574 14502
mp 31510 31539 31575
= 69 127
imp 29289 31518
spec 125 69 3177
spec 31578 127 31579
mp 31577 31580 3177
mp 31506 31576 31581
mp 31477 31504 31582
mp 31201 31583 3177
intro 31584
gen 31585
mp 31203 31473 31586
mp 510 31587 7012
mp 89 3177 31588
intro 31589
all 31418
spec 31450 5 3177
mp 428 31592 3177
= 31478 142
imp 31594 89
all 31595
imp 31596 89
= 31525 764
imp 31598 89
all 31599
imp 31600 89
imp 31361 1695
imp 31601 31602
spec 31501 17 31502
spec 31603 1 31604
= 31478 602
imp 31606 89
all 31607
imp 31608 89
= 31525 789
imp 31610 89
all 31611
imp 31612 89
imp 31518 31533
imp 31613 31614
+ 21070 1
= 31616 17
imp 31617 89
all 31618
imp 31619 89
= 31616 5
imp 31621 89
all 31622
imp 31623 89
imp 123 31624
imp 31620 31625
all 31626
spec 140 470 3177
spec 31627 69 31628
spec 31615 127 31629
= 31525 740
imp 31631 89
all 31632
imp 31633 89
imp 1695 31634
imp 19935 31635
= 29150 843
imp 31637 89
all 31638
imp 31639 89
imp 123 31640
imp 28628 31641
all 31642
= 30231 163
imp 31644 89
all 31645
imp 31646 89
imp 123 31647
imp 28639 31648
all 31649
all 31650
spec 172 17 3177
spec 31651 17 31652
spec 31643 17 31653
spec 31636 5 31654
mp 14480 31655 21984
mp 132 31656 3177
mp 31609 31630 31657
mp 31506 31658 31581
mp 31597 31605 31659
mp 31201 31660 3177
intro 31661
gen 31662
mp 31591 31593 31663
mp 1069 31664 3177
mp 89 3177 31665
intro 31666
mp 215 31590 31667
intro 31668
dne 31669
mp 89 3177 31670
intro 31671
gen 31672
mp 257 3177 31673
intro 31674
dne 31675
intro 31676
mp 317 31677 31051
intro 31678
mp 254 31679 31056
intro 31680
mp 320 31681 31064
intro 31682
mp 258 31683 31069
intro 31684
mp 323 31685 3177
mp 89 3177 31686
intro 31687
gen 31688
mp 325 31446 31689
intro 31690
dne 31691
intro 31692
dne 31693
intro 31694
mp 497 3177 3177
intro 31696
intro 31697
mp 499 3177 31698
intro 31699
dne 31700
mp 497 31695 31701
intro 31702
mp 499 3177 4780
intro 31704
dne 31705
mp 254 31703 31706
intro 31707
mp 500 31708 3177
intro 31709
mp 502 31444 31710
intro 31711
gen 31712
mp 506 31401 31713
intro 31714
spec 363 1 3177
spec 362 5 31716
= 480 127
imp 31718 89
all 31719
imp 31720 89
spec 196 17 3177
+ 368 1
= 31723 127
imp 31724 89
all 31725
imp 31726 89
= 435 31270
imp 31728 89
all 31729
imp 31730 89
+ 31270 1
= 31732 5
imp 31733 89
all 31734
imp 31735 89
imp 31736 16313
imp 31731 31737
spec 31346 23464 31347
spec 31738 17 31739
mp 484 3177 3177
intro 31741
intro 31742
mp 486 3177 31743
intro 31744
dne 31745
mp 484 31740 31746
= 31723 470
imp 31748 89
all 31749
imp 31750 89
= 31732 20980
imp 31752 89
all 31753
imp 31754 89
imp 31522 31736
imp 31755 31756
= 31238 17
imp 31758 89
all 31759
imp 31760 89
= 31238 5
imp 31762 89
all 31763
imp 31764 89
imp 123 31765
imp 31761 31766
all 31767
spec 140 23464 3177
spec 31768 365 31769
spec 31757 17 31770
= 31732 163
imp 31772 89
all 31773
imp 31774 89
imp 201 31775
imp 917 31776
+ 22954 1
= 31778 740
imp 31779 89
all 31780
imp 31781 89
imp 123 31782
imp 18176 31783
all 31784
+ 22798 1
= 31786 163
imp 31787 89
all 31788
imp 31789 89
imp 123 31790
imp 439 31791
all 31792
all 31793
spec 172 208 3177
spec 31794 5 31795
spec 31785 208 31796
spec 31777 5 31797
mp 317 31798 3177
mp 317 31799 3177
mp 31751 31771 31800
mp 475 31801 3177
mp 31727 31747 31802
mp 31721 31722 31803
intro 31804
mp 318 31717 31805
intro 31806
intro 31807
gen 31808
gen 31809
gen 31810
mp 492 31715 31811
intro 31812
imp 487 577
imp 2350 31814
spec 465 5 3177
spec 31815 1 31816
mp 428 31817 3177
mp 393 31818 3177
intro 31819
gen 31820
intro 31821
gen 31822
mp 469 31813 31823
intro 31824
= 471 17
imp 31826 89
all 31827
imp 31828 89
= 184 470
imp 31830 89
all 31831
imp 31832 89
= 480 20980
imp 31834 89
all 31835
imp 31836 89
imp 31522 5210
imp 31837 31838
spec 16316 365 16317
spec 31839 5 31840
spec 461 5 3177
mp 428 31842 3177
mp 31833 31841 31843
= 471 365
imp 31845 89
all 31846
imp 31847 89
= 31478 470
imp 31849 89
all 31850
imp 31851 89
imp 31286 31522
imp 31852 31853
spec 31536 23447 31537
spec 31854 5 31855
= 31478 69
imp 31857 89
all 31858
imp 31859 89
imp 136 31860
imp 132 31861
spec 31564 1 31565
spec 170 5 31863
spec 31862 1 31864
mp 123 31865 3177
mp 123 31866 3177
mp 31848 31856 31867
mp 386 3177 3177
intro 31869
intro 31870
mp 392 3177 31871
intro 31872
dne 31873
mp 386 31868 31874
mp 31829 31844 31875
mp 18744 18745 31876
intro 31877
mp 215 28550 31878
intro 31879
intro 31880
gen 31881
gen 31882
mp 466 31825 31883
intro 31884
= 24725 365
imp 31886 89
all 31887
imp 31888 89
spec 24744 23447 24746
mp 24733 31890 24760
= 24738 470
imp 31892 89
all 31893
imp 31894 89
imp 31286 24742
imp 31895 31896
spec 24787 23447 24788
spec 31897 23447 31898
= 24738 69
imp 31900 89
all 31901
imp 31902 89
imp 123 31903
imp 443 31904
imp 428 31905
spec 24807 1 24808
spec 24806 1 31907
spec 31906 1 31908
mp 254 31909 3177
spec 3847 1 3852
mp 672 31911 3854
mp 254 31912 3177
mp 302 31910 31913
mp 107 31914 21876
mp 31889 31899 31915
= 23447 23447
= 365 1
imp 31918 31286
spec 125 23447 3177
spec 31919 23447 31920
refl 23447
law 31922
mp 31917 31921 31923
mp 378 31916 31924
mp 31889 31891 31925
intro 31926
gen 31927
mp 462 31885 31928
intro 31929
= 445 22798
imp 31931 89
all 31932
imp 31933 89
s 6789
+ 31935 1
= 31936 18365
imp 31937 89
all 31938
imp 31939 89
+ 18365 1
= 31941 5
imp 31942 89
all 31943
imp 31944 89
= 31936 5
imp 31946 89
all 31947
imp 31948 89
imp 31945 31949
imp 31940 31950
= 8006 17
imp 31952 89
all 31953
imp 31954 89
= 8006 5
imp 31956 89
all 31957
imp 31958 89
imp 123 31959
imp 31955 31960
all 31961
spec 140 11092 3177
spec 31962 3413 31963
spec 31951 70 31964
+ 161 51
+ 31966 1
= 31967 22798
imp 31968 89
all 31969
imp 31970 89
= 445 31966
imp 31972 89
all 31973
imp 31974 89
+ 6789 51
= 31936 31976
imp 31977 89
all 31978
imp 31979 89
+ 31976 1
= 31981 5
imp 31982 89
all 31983
imp 31984 89
imp 31985 31949
imp 31980 31986
spec 31962 11095 31963
spec 31987 3413 31988
= 11092 11095
= 444 1
imp 31991 31949
spec 125 11092 3177
spec 31992 11095 31993
= 1 31966
= 31966 1
= 31966 3864
refl 11095
law 31998
subst 31997 163 8598 11502 31999
subst 31996 11113 11520 11527 32000
subst 31995 11095 11520 32001 31999
s 8598
= 1 11524
= 11524 1
+ 2265 0
s 32006
= 32007 208
add0 8598
law 32009
refl 11119
law 32011
subst 32008 11118 8598 32010 32012
addS 8598 0
law 32014
subst 32005 11119 32003 32013 32015
refl 11113
law 32017
subst 32004 11113 32003 32016 32018
= 444 208
refl 11092
law 32021
subst 32020 163 8598 11502 32022
subst 31991 32003 11113 32019 32023
subst 31991 11113 11520 11527 32024
subst 31991 11520 11095 32002 32025
mp 31990 31994 32026
mp 31975 31989 32027
+ 161 17
+ 32029 1
= 32030 22798
imp 32031 89
all 32032
imp 32033 89
= 31967 32029
imp 32035 89
all 32036
imp 32037 89
+ 6789 127
= 31981 32039
imp 32040 89
all 32041
imp 32042 89
+ 32039 1
= 32044 5
imp 32045 89
all 32046
imp 32047 89
imp 32048 31985
imp 32043 32049
+ 6095 51
+ 32051 1
= 32052 17
imp 32053 89
all 32054
imp 32055 89
= 32052 5
imp 32057 89
all 32058
imp 32059 89
imp 123 32060
imp 32056 32061
all 32062
+ 163 5
spec 140 11095 3177
spec 32063 32064 32065
spec 32050 3413 32066
= 162 161
imp 32068 89
all 32069
imp 32070 89
+ 6789 1
= 32072 6789
imp 32073 89
all 32074
imp 32075 89
+ 6789 5
= 31981 32077
imp 32078 89
all 32079
imp 32080 89
imp 302 32081
imp 32076 32082
+ 6095 1
= 32084 6095
imp 32085 89
all 32086
imp 32087 89
+ 6095 17
+ 32089 1
= 32090 11925
imp 32091 89
all 32092
imp 32093 89
imp 123 32094
imp 32088 32095
all 32096
+ 2381 1
= 32098 127
imp 32099 89
all 32100
imp 32101 89
+ 2381 17
+ 32103 1
= 32104 150
imp 32105 89
all 32106
imp 32107 89
imp 123 32108
imp 32102 32109
all 32110
all 32111
spec 159 163 3177
spec 32112 163 32113
spec 32097 51 32114
spec 32083 5 32115
spec 107 163 3177
mp 32071 32116 32117
mp 443 32118 3177
mp 32038 32067 32119
= 32064 3413
= 32029 1
imp 32122 32048
spec 125 32064 3177
spec 32123 3413 32124
= 1 22798
subst 32126 3413 23108 23252 23250
+ 8598 5
spec 11432 5 11433
= 32029 42
refl 32064
law 32131
subst 32130 163 8598 11502 32132
subst 32122 32128 23108 32129 32133
subst 32122 23108 3413 32127 32134
mp 32121 32125 32135
mp 32034 32120 32136
mp 31971 32028 32137
mp 31934 31965 32138
= 3262 142
imp 32140 89
all 32141
imp 32142 89
= 31941 740
imp 32144 89
all 32145
imp 32146 89
imp 136 32147
imp 32143 32148
= 4937 764
imp 32150 89
all 32151
imp 32152 89
= 29838 843
imp 32154 89
all 32155
imp 32156 89
imp 123 32157
imp 32153 32158
all 32159
= 6234 127
imp 32161 89
all 32162
imp 32163 89
= 29910 163
imp 32165 89
all 32166
imp 32167 89
imp 123 32168
imp 32164 32169
all 32170
all 32171
spec 172 394 3177
spec 32172 17 32173
spec 32160 5 32174
spec 32149 1 32175
mp 439 32176 3177
mp 123 32177 3177
mp 31790 32139 32178
intro 32179
intro 32180
intro 32181
gen 32182
gen 32183
gen 32184
gen 32185
mp 456 31930 32186
intro 32187
= 17 51
imp 32189 89
imp 806 268
imp 32190 32191
imp 338 32192
spec 423 5 3177
spec 32193 1 32194
mp 291 32195 3177
= 51 5
spec 4707 5 4708
mp 428 32198 3177
subst 515 5 51 3177 4824
mp 32197 32199 32200
intro 32201
mp 419 32196 32202
spec 31461 1 31462
mp 201 32204 3177
mp 202 32203 32205
intro 32206
intro 32207
intro 32208
gen 32209
gen 32210
mp 433 32188 32211
intro 32212
spec 263 5 24866
mp 291 32214 3177
mp 419 32215 3177
mp 119 3177 32216
intro 32217
intro 32218
intro 32219
intro 32220
gen 32221
gen 32222
mp 424 32213 32223
intro 32224
= 374 183
imp 32226 89
all 32227
imp 32228 89
= 11859 368
imp 32230 89
all 32231
imp 32232 89
imp 32233 89
imp 32229 32234
imp 32235 89
imp 32236 89
all 32237
imp 32238 89
imp 416 32239
all 32240
= 374 0
imp 32242 89
all 32243
imp 32244 89
= 298 368
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
imp 32245 32250
imp 32251 89
imp 32252 89
all 32253
imp 32254 89
ind 416
spec 32253 0 3177
mp 357 32257 3177
intro 32258
mp 32255 32256 32259
= 374 434
imp 32261 89
all 32262
imp 32263 89
= 11887 368
imp 32265 89
all 32266
imp 32267 89
imp 32268 89
imp 32264 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 487 32274
spec 412 5 3177
spec 32275 1 32276
mp 393 32277 3177
mp 410 3177 32278
intro 32279
gen 32280
mp 415 3177 32281
intro 32282
dne 32283
intro 32284
gen 32285
mp 32241 32260 32286
mp 417 32225 32287
intro 32288
= 31723 183
imp 32290 89
all 32291
imp 32292 89
* 1345 1345
= 11859 32294
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
imp 32293 32299
imp 32300 89
spec 408 208 3177
* 1347 1347
= 7 32303
imp 32304 89
all 32305
imp 32306 89
imp 32307 89
imp 31736 32308
imp 32309 89
= 8 31270
imp 32311 89
all 32312
imp 32313 89
imp 32314 23833
imp 31736 32315
spec 229 23464 3177
spec 32316 6 32317
imp 11884 89
imp 32319 24266
spec 363 6 3177
spec 32320 23464 32321
mp 32234 32322 3177
mp 32293 32318 32323
mp 390 3177 3177
intro 32325
intro 32326
mp 392 3177 32327
intro 32328
dne 32329
mp 390 32324 32330
spec 381 208 3177
subst 32310 23464 6 32331 32332
mp 32301 32302 32333
intro 32334
mp 410 3177 32335
intro 32336
spec 408 1 3177
imp 136 31286
imp 475 32339
= 31478 17
imp 32341 89
all 32342
imp 32343 89
imp 123 31522
imp 32344 32345
all 32346
spec 140 23447 3177
spec 32347 5 32348
spec 32340 6 32349
mp 386 32350 31874
mp 19334 32351 28572
mp 32229 3177 32352
mp 32233 32353 3177
intro 32354
mp 32236 32338 32355
intro 32356
mp 410 3177 32357
intro 32358
mp 32234 32337 32359
intro 32360
dne 32361
intro 32362
gen 32363
gen 32364
mp 413 32289 32365
intro 32366
spec 107 23447 3177
mp 378 3177 32368
spec 372 1 3177
mp 372 32369 32370
intro 32371
gen 32372
mp 382 32367 32373
intro 32374
s 23447
+ 32376 694
= 32377 23464
spec 370 694 3177
+ 366 25847
= 32380 1
= 1 368
subst 32382 23464 23650 23896 23893
+ 24083 694
+ 51 365
+ 32385 25847
= 32386 1
+ 23447 694
+ 51 32388
+ 365 25847
+ 51 32390
= 32391 298
= 32390 1
+ 23447 1
+ 1 32394
+ 365 5
+ 5 32396
= 32397 8
spec 24091 1 24092
refl 32395
law 32400
subst 32398 32394 23648 32399 32401
spec 23681 1 23682
subst 32393 32395 23649 32402 32403
refl 32389
law 32405
subst 32392 32388 23649 32404 32406
+ 32385 1
= 32408 23517
spec 4102 23447 4103
spec 32409 694 32410
subst 32387 32389 23650 32407 32411
+ 1 25847
= 32380 32413
= 366 1
= 1 24088
= 24088 1
+ 23447 0
s 32418
+ 365 0
s 32420
= 32421 208
add0 23447
law 32423
refl 32419
law 32425
subst 32422 32418 23447 32424 32426
addS 23447 0
law 32428
subst 32417 32419 32376 32427 32429
refl 24086
law 32431
subst 32416 24086 32376 32430 32432
subst 32415 24086 24083 24093 32433
refl 32377
law 32435
subst 32414 32376 24083 32434 32436
subst 32381 32384 23650 32412 32437
subst 32381 23650 23464 32383 32438
mp 32378 32379 32439
intro 32440
gen 32441
mp 373 32375 32442
intro 32443
mp 201 3177 26567
intro 32445
dne 32446
intro 32447
gen 32448
gen 32449
mp 364 32444 32450
intro 32451
spec 224 5 22107
mp 219 32453 25705
imp 805 136
spec 125 5 3177
spec 32455 1 32456
subst 261 1 5 3177 4786
mp 119 32457 32458
mp 123 3177 32459
intro 32460
mp 269 32454 32461
intro 32462
gen 32463
gen 32464
mp 360 32452 32465
intro 32466
+ 344 0
= 32468 0
spec 347 0 3177
= 32468 1
= 32468 3870
mul0 0
law 32473
refl 32468
law 32475
subst 32472 344 0 32474 32476
subst 32471 24691 0 24693 32477
mp 32469 32470 32478
intro 32479
mp 349 3177 32480
= 4153 350
spec 352 0 3177
subst 24672 51 350 24528 4157
mp 32482 32483 32484
intro 32485
mp 354 32481 32486
intro 32487
mp 357 32467 32488
intro 32489
= 14406 17
spec 3675 59 3177
* 764 69
= 32493 1
* 9972 5
= 32495 1
= 32495 64
refl 14176
law 32498
subst 32497 740 127 3177 32499
subst 32496 330 17 3177 32500
= 1 32495
* 764 70
= 14131 32503
spec 6091 5 6092
spec 32504 1 32505
subst 32502 14176 14406 32506 32499
subst 32494 14176 17 32501 32507
mp 32491 32492 32508
intro 32509
mp 3677 3177 32510
intro 32511
gen 32512
mp 333 3177 32513
intro 32514
dne 32515
mp 6191 3177 32516
intro 32517
gen 32518
mp 333 3177 32519
intro 32520
dne 32521
intro 32522
intro 32523
gen 32524
gen 32525
gen 32526
mp 343 32490 32527
intro 32528
spec 280 1 3177
mp 254 32530 3177
mp 268 32531 3177
imp 577 89
imp 254 32533
imp 32534 89
imp 32535 89
imp 510 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
spec 32539 1 3177
spec 295 5 7002
mp 258 32543 3177
= 0 5
spec 5389 5 5390
mp 428 3855 3177
mp 443 32546 32547
mp 32545 32548 4825
intro 32549
mp 293 32544 32550
mp 206 32551 24815
intro 32552
mp 5388 24814 32553
mp 302 31002 32554
mp 4706 32555 31008
mp 254 3177 32556
mp 293 4818 32550
mp 219 32453 32558
mp 269 32559 3177
mp 317 32557 32560
intro 32561
mp 320 7023 32562
intro 32563
mp 323 32542 32564
intro 32565
intro 32566
mp 269 3177 3177
intro 32568
intro 32569
mp 271 3177 32570
intro 32571
dne 32572
mp 269 32567 32573
intro 32574
mp 260 3177 3177
intro 32576
intro 32577
mp 271 3177 32578
intro 32579
dne 32580
mp 260 32575 32581
intro 32582
mp 272 3177 3177
intro 32584
intro 32585
mp 274 3177 32586
intro 32587
dne 32588
mp 272 32583 32589
intro 32590
mp 274 3177 7025
intro 32592
dne 32593
mp 258 32591 32594
intro 32595
mp 275 32596 3177
mp 32541 3177 32597
intro 32598
gen 32599
mp 277 32532 32600
intro 32601
dne 32602
intro 32603
intro 32604
gen 32605
mp 329 32529 32606
intro 32607
= 29072 17
imp 32609 89
all 32610
imp 32611 89
= 128 163
imp 32613 89
all 32614
imp 32615 89
= 143 161
imp 32617 89
all 32618
imp 32619 89
= 162 5
imp 32621 89
all 32622
imp 32623 89
imp 32624 1695
imp 32620 32625
spec 18517 70 18518
spec 32626 5 32627
= 143 740
imp 32629 89
all 32630
imp 32631 89
imp 302 32632
spec 308 17 3177
spec 32633 1 32634
mp 302 32635 24818
mp 32616 32628 32636
imp 28841 32624
spec 125 70 3177
spec 32638 5 32639
mp 288 32640 3177
mp 32612 32637 32641
intro 32642
= 163 330
subst 32644 1 0 3177 13931
subst 28841 10196 0 28858 32645
subst 805 70 0 32646 28854
mp 292 3177 32647
intro 32648
mp 207 32643 32649
mp 132 3177 32650
intro 32651
gen 32652
mp 290 3177 32653
intro 32654
dne 32655
intro 32656
intro 32657
gen 32658
gen 32659
mp 313 32608 32660
intro 32661
+ 13847 1
= 32663 69
imp 32664 89
all 32665
imp 32666 89
= 25 13847
imp 32668 89
all 32669
imp 32670 89
= 128 3548
imp 32672 89
all 32673
imp 32674 89
+ 3548 1
= 32676 5
imp 32677 89
all 32678
imp 32679 89
imp 32680 136
imp 32675 32681
spec 19885 3440 19886
spec 32682 59 32683
= 5 3440
spec 32455 3440 32456
= 1 13847
refl 3440
law 32688
subst 32687 3440 5 3441 32689
mp 32685 32686 32690
mp 32671 32684 32691
= 32676 163
imp 32693 89
all 32694
imp 32695 89
imp 302 32696
imp 14480 32697
= 162 740
imp 32699 89
all 32700
imp 32701 89
imp 123 32702
imp 19935 32703
all 32704
spec 31564 5 31565
spec 32705 51 32706
spec 32698 1 32707
mp 14476 32708 14502
mp 302 32709 3177
mp 32667 32692 32710
intro 32711
gen 32712
gen 32713
mp 309 32662 32714
intro 32715
mp 206 3177 4849
intro 32717
intro 32718
intro 32719
gen 32720
gen 32721
mp 297 32716 32722
intro 32723
subst 8558 48 5 3177 8561
subst 805 48 0 8559 32725
mp 292 3177 32726
intro 32727
gen 32728
mp 284 3177 32729
intro 32730
dne 32731
intro 32732
gen 32733
mp 287 32724 32734
intro 32735
imp 515 89
imp 32737 89
imp 260 32738
imp 32739 89
imp 32740 89
imp 510 32741
imp 32742 89
imp 32743 89
all 32744
imp 32745 89
spec 32744 1 3177
mp 269 32576 3177
intro 32748
mp 272 7023 32749
intro 32750
mp 275 32747 32751
intro 32752
mp 32746 3177 32753
intro 32754
dne 32755
intro 32756
intro 32757
gen 32758
mp 264 4778 32759
intro 32760
mp 267 3177 32761
intro 32762
dne 32763
intro 32764
intro 32765
gen 32766
mp 281 32736 32767
intro 32768
+ 7920 1
= 32770 3867
imp 32771 89
all 32772
imp 32773 89
= 9483 18
imp 32775 89
all 32776
imp 32777 89
imp 32778 19882
all 32779
spec 181 5 3177
spec 32780 1 32781
spec 179 51 32782
= 184 3867
imp 32784 89
all 32785
imp 32786 89
= 32770 183
imp 32788 89
all 32789
imp 32790 89
+ 9434 1
= 32792 394
imp 32793 89
all 32794
imp 32795 89
= 32792 5
imp 32797 89
all 32798
imp 32799 89
imp 5210 32800
imp 32796 32801
+ 9470 1
= 32803 17
imp 32804 89
all 32805
imp 32806 89
= 32803 5
imp 32808 89
all 32809
imp 32810 89
imp 123 32811
imp 32807 32812
all 32813
spec 140 3867 3177
spec 32814 6 32815
spec 32802 3864 32816
= 3867 6
imp 7922 32800
spec 125 3867 3177
spec 32819 6 32820
subst 7883 6 4098 7937 7885
subst 7922 4098 6 32822 7919
mp 32818 32821 32823
mp 32791 32817 32824
= 7 3867
imp 32826 89
all 32827
imp 32828 89
spec 31414 3864 31415
mp 188 32830 3177
= 208 3864
spec 10896 3864 10897
subst 3868 3864 298 3866 3884
subst 3839 298 3864 32834 3886
mp 32832 32833 32835
mp 32829 32831 32836
mp 32787 32825 32837
mp 32774 32783 32838
intro 32839
gen 32840
gen 32841
mp 248 32769 32842
intro 32843
= 236 235
= 235 14270
imp 32846 14648
imp 22731 32847
= 14270 236
imp 32849 804
imp 19882 32850
all 32851
spec 241 5 3177
spec 32852 17 32853
spec 32848 1 32854
mp 1193 32855 31573
= 1 10367
refl 235
law 32858
subst 32857 235 236 3177 32859
mp 32845 32856 32860
subst 515 5 17 32861 4824
mp 37 3177 32862
intro 32863
= 14270 235
imp 32865 15897
imp 147 32866
* 142 208
= 32868 236
imp 32869 27387
imp 18514 32870
all 32871
spec 241 17 3177
spec 32872 5 32873
spec 32867 1 32874
mp 132 32875 3177
mp 237 32876 3177
mp 37 3177 32877
intro 32878
mp 31569 32864 32879
intro 32880
dne 32881
intro 32882
gen 32883
gen 32884
gen 32885
mp 245 32844 32886
intro 32887
= 23890 0
= 142 143
= 1 20572
refl 9068
law 32892
subst 32891 9068 127 21323 32893
subst 32890 0 1 4844 32894
subst 5145 128 17 3177 32895
intro 32896
= 30920 0
= 10500 0
imp 32899 206
spec 233 64 3177
spec 32900 1 32901
+ 5576 5
= 32903 1
= 1 24346
mulS 1 5
law 32906
refl 23890
law 32908
subst 32905 23890 30920 32907 32909
subst 32904 23890 0 3177 32910
mp 32898 32902 32911
mp 206 32897 32912
intro 32913
+ 10367 23890
+ 10367 0
= 32915 32916
+ 1 24346
= 32918 3870
= 24346 0
imp 32919 32920
+ 1 24351
= 32922 13
= 24351 5
imp 32923 32924
all 32925
spec 46 23890 3177
spec 32926 0 32927
spec 32921 10367 32928
* 142 183
+ 32930 24346
= 32931 1
* 128 6
* 9482 183
= 32934 1
* 17 6
* 127 183
= 32937 1
+ 32930 0
= 1 32939
add0 10367
law 32941
refl 32916
law 32943
subst 32940 32916 10367 32942 32944
= 1 32930
refl 10367
law 32947
subst 32946 10367 32936 3177 32948
subst 32938 10367 32916 32945 32949
= 32934 10369
refl 32933
law 32952
subst 32951 128 17 3177 32953
subst 32935 32936 32916 32950 32954
+ 8598 127
+ 64 32956
+ 1 32957
= 1 32934
* 7896 4098
* 9749 7892
= 32961 1
+ 10385 32956
+ 10387 1
= 32964 10501
spec 22 64 9767
spec 32965 32956 32966
* 127 4098
+ 10420 32968
* 142 7892
+ 10423 32970
= 32971 1
+ 10385 32968
+ 10387 32970
= 32974 32964
= 32970 1
spec 9725 8598 9726
+ 3548 163
+ 13875 161
= 32979 1
+ 127 163
+ 142 161
= 32982 143
refl 32981
law 32984
subst 32983 163 8598 11502 32985
= 32979 23240
spec 53 127 3177
refl 32978
law 32989
subst 32987 3548 127 32988 32990
subst 32980 32981 8599 32986 32991
* 142 298
+ 13875 742
= 32993 32994
spec 23031 51 23032
spec 32995 5 32996
subst 32976 32978 8599 32992 32997
subst 32976 8599 32956 32977 32998
refl 32973
law 33000
subst 32975 32968 32956 32999 33001
+ 1 32970
= 32971 33003
refl 32969
law 33005
subst 33004 10420 10385 10442 33006
subst 32972 32973 32963 33002 33007
* 9749 1
+ 59 742
= 33009 33010
spec 79 127 20479
spec 33011 4098 33012
subst 32962 32969 32963 33008 33013
subst 32962 32963 32958 32967 33014
* 7896 6
* 9749 183
= 33017 33009
refl 33016
law 33019
subst 33018 6 4098 7937 33020
subst 32951 128 7896 9727 32953
subst 32935 33016 32960 33021 33022
subst 32935 32960 32958 33015 33023
subst 32959 32933 32958 33024 32953
+ 32956 10385
+ 2265 142
+ 33027 10387
= 33028 1
+ 64 127
+ 1 33030
+ 8598 33031
+ 5576 142
+ 5 33033
+ 2265 33034
= 33035 1
+ 8598 33030
+ 1 33037
+ 2265 33033
+ 5 33039
= 33040 8
+ 2265 10500
+ 5576 11430
= 33042 33043
spec 11445 64 11446
spec 33044 127 33045
refl 33038
law 33047
subst 33041 33037 32957 33046 33048
spec 11445 1 11446
spec 22255 33030 33050
subst 33036 33038 32958 33049 33051
+ 127 10385
+ 8598 33053
+ 142 10387
+ 2265 33055
= 33056 11430
= 33055 1
+ 127 64
+ 1 33059
+ 142 5576
+ 5 33061
= 33062 8
spec 9725 64 9726
refl 33060
law 33065
subst 33063 33059 33030 33064 33066
spec 9465 64 20795
subst 33058 33060 33031 33067 33068
refl 33054
law 33070
subst 33057 33053 33031 33069 33071
+ 33027 1
+ 2265 143
= 33073 33074
+ 2911 5
+ 33076 1
= 33077 11441
all 33078
spec 23 8598 3177
spec 33079 127 33080
spec 33075 10385 33081
subst 33029 33054 33032 33072 33082
subst 33029 33032 32958 33052 33083
+ 32956 23890
+ 33027 24346
= 33086 33073
= 24346 1
= 24346 59
subst 33089 6 4098 7937 32909
subst 33088 10420 10385 10442 33090
refl 33085
law 33092
subst 33087 23890 10385 33091 33093
= 32931 32918
= 32930 1
= 32930 742
subst 33097 6 4098 7937 32948
subst 33096 32968 32956 32999 33098
refl 32915
law 33100
subst 33095 10367 32956 33099 33101
subst 32932 33085 33026 33094 33102
subst 32932 33026 32958 33084 33103
subst 32932 32958 32933 33025 33104
subst 32932 32933 32916 32955 33105
mp 32917 32929 33106
mp 32889 32914 33107
mp 15897 3177 33108
intro 33109
gen 33110
mp 131 3177 33111
intro 33112
dne 33113
intro 33114
intro 33115
gen 33116
gen 33117
gen 33118
mp 242 32888 33119
intro 33120
= 13426 0
= 208 0
imp 33122 33123
imp 232 33124
all 33125
= 3870 0
imp 33127 25729
ind 232
mp 33128 33129 25743
= 9 0
nz 8
law 33132
addS 5 1
law 33134
subst 13428 13426 9 33135 13432
subst 13425 13426 0 3177 33136
mp 33131 33133 33137
intro 33138
dne 33139
intro 33140
intro 33141
gen 33142
mp 33126 33130 33143
gen 33144
mp 234 33121 33145
intro 33146
spec 16316 1 16317
spec 5212 5 33148
spec 17463 1 17464
mp 123 33150 3177
mp 202 33151 3177
mp 201 33149 33152
mp 219 33153 3177
mp 18744 18745 33154
intro 33155
dne 33156
intro 33157
intro 33158
gen 33159
gen 33160
mp 230 33147 33161
intro 33162
mp 207 30976 3177
spec 437 1 3177
+ 434 5
= 33166 1
= 1 148
refl 150
law 33169
subst 33168 150 17 3177 33170
subst 630 17 150 33171 10264
= 33166 143
+ 9405 1
+ 9458 5
= 33175 1
+ 9458 1
= 33177 9732
spec 4102 127 4103
spec 33178 1 33179
subst 33176 9461 9716 9730 33180
= 33166 13
refl 480
law 33183
subst 33182 394 9405 21333 33184
subst 33167 33174 9716 33181 33185
subst 33167 9716 9713 9747 33186
subst 33173 208 5 23451 33187
subst 33167 150 17 33172 33188
mp 5203 33165 33189
intro 33190
mp 439 3177 33191
intro 33192
gen 33193
mp 211 33164 33194
intro 33195
dne 33196
mp 5206 3177 33197
intro 33198
= 127 128
subst 33200 0 1 4844 9074
subst 16032 25 5 3177 33201
mp 37 3177 33202
intro 33203
dne 33204
mp 5206 3177 33205
intro 33206
mp 207 33199 33207
intro 33208
dne 33209
mp 5206 3177 33210
intro 33211
gen 33212
mp 122 3177 33213
intro 33214
dne 33215
intro 33216
intro 33217
gen 33218
gen 33219
mp 226 33163 33220
intro 33221
= 8 183
imp 33223 89
all 33224
imp 33225 89
imp 361 33226
all 33227
imp 221 33228
all 33229
imp 112 89
imp 33231 711
all 33232
ind 221
mp 112 3177 5218
intro 33235
dne 33236
intro 33237
gen 33238
mp 33233 33234 33239
spec 189 17 11990
spec 31570 1 3177
imp 1695 29448
spec 190 17 3177
spec 33243 1 33244
mp 136 33245 3177
subst 16313 208 5 23451 33246
mp 5206 3177 33247
intro 33248
mp 1421 33242 33249
mp 1417 33241 33250
subst 24333 208 5 23451 33251
mp 14511 3177 33252
intro 33253
gen 33254
mp 211 33164 33255
intro 33256
dne 33257
mp 33226 3177 33258
intro 33259
spec 112 6 3177
subst 24266 0 1 4844 33261
mp 33226 3177 33262
intro 33263
mp 207 33260 33264
intro 33265
dne 33266
intro 33267
gen 33268
intro 33269
gen 33270
mp 33230 33240 33271
mp 222 33222 33272
intro 33273
imp 33123 89
= 6 208
imp 33276 89
all 33277
imp 33278 89
imp 33275 33279
imp 213 33280
all 33281
imp 25729 89
= 0 208
imp 33284 89
all 33285
imp 33286 89
imp 33283 33287
ind 213
mp 25729 3177 14620
intro 33290
dne 33291
intro 33292
mp 33288 33289 33293
= 208 208
spec 33277 1 3177
refl 208
law 33297
mp 33295 33296 33298
intro 33299
intro 33300
intro 33301
gen 33302
mp 33282 33294 33303
mp 214 33274 33304
intro 33305
mp 201 33149 3177
spec 125 1 3177
spec 124 5 33308
mp 261 33309 27891
mp 219 33307 33310
mp 18744 18745 33311
intro 33312
intro 33313
gen 33314
gen 33315
mp 205 33306 33316
intro 33317
nz 1
law 33319
= 13426 3872
= 10556 3870
imp 33322 11903
+ 1 183
= 33324 13
= 183 5
imp 33325 33326
all 33327
spec 46 208 3177
spec 33328 0 33329
spec 33323 5 33330
subst 22737 5 3872 9078 3177
subst 13429 10489 7 22747 13434
subst 13429 7 3872 33332 33333
mp 33321 33331 33334
mp 33123 33320 33335
mp 89 3177 33336
intro 33337
gen 33338
mp 194 3177 33339
intro 33340
dne 33341
intro 33342
gen 33343
mp 197 33318 33344
intro 33345
spec 29469 1 3177
+ 394 5
= 33348 208
subst 515 5 25 25417 4824
= 33348 1
+ 51 42
s 25
s 150
= 1 33354
= 33354 1
+ 42 51
+ 904 51
= 33358 1
+ 1 7892
spec 9754 17 9756
+ 1 7920
+ 5 9434
= 33363 8
refl 33362
law 33365
subst 33364 7920 7892 9433 33366
= 28515 10403
spec 22 17 9767
spec 33368 51 33369
subst 33359 33362 33360 33367 33370
subst 33359 33360 33352 33361 33371
s 42
= 1 33358
+ 42 0
s 33375
+ 904 0
s 33377
= 33378 208
add0 42
law 33380
refl 33376
law 33382
subst 33379 33375 42 33381 33383
addS 42 0
law 33385
subst 33359 33376 33373 33384 33386
refl 33357
law 33388
subst 33374 33357 33373 33387 33389
= 33354 208
refl 33353
law 33392
subst 33391 25 42 28098 33393
subst 33356 33373 33357 33390 33394
subst 33356 33357 33352 33372 33395
subst 33355 33353 33352 33396 33393
+ 9405 5
= 33398 1
+ 51 150
= 33400 298
refl 10414
law 33402
subst 33401 25 42 28098 33403
= 33174 9461
spec 4102 17 4103
spec 33405 1 33406
subst 33399 10414 33352 33404 33407
= 33348 13
refl 184
law 33410
subst 33409 183 7892 9448 33411
subst 33351 10413 33352 33408 33412
subst 33351 33352 33353 33397 33413
subst 33349 25 5 33350 33414
mp 185 33347 33415
intro 33416
mp 29471 3177 33417
intro 33418
gen 33419
mp 122 3177 33420
intro 33421
dne 33422
intro 33423
gen 33424
gen 33425
mp 191 33346 33426
intro 33427
spec 145 1 3177
+ 128 5
= 33430 18
= 9483 128
= 9482 127
imp 33432 33433
= 18214 8
= 18213 5
imp 33435 33436
all 33437
spec 40 128 3177
spec 33438 17 33439
spec 33434 5 33440
+ 9482 17
= 33442 1
+ 1 904
+ 148 5
= 1 33445
= 33445 1
+ 842 5
= 33448 1
+ 5 7896
spec 32 127 10407
+ 17 9482
= 33452 25
refl 10403
law 33454
subst 33453 128 7896 9727 33455
+ 17 143
= 28524 33457
spec 20317 127 20318
spec 33458 1 33459
subst 33449 10403 33450 33456 33460
subst 33449 33450 33444 33451 33461
= 33445 13
refl 174
law 33464
subst 33463 150 904 28379 33465
subst 33447 28515 33444 33462 33466
subst 33446 174 33444 33467 33465
+ 7896 5
+ 9749 17
= 33470 1
+ 1 150
+ 5 148
= 33473 8
refl 33472
law 33475
subst 33474 150 904 28379 33476
spec 9766 5 9768
subst 33471 33472 33444 33477 33478
= 33442 42
refl 33430
law 33481
subst 33480 128 7896 9727 33482
subst 33443 33469 33444 33479 33483
subst 33443 33444 174 33468 33484
subst 33443 174 18 3177 33485
mp 33431 33441 33486
mp 129 33429 33487
intro 33488
mp 147 3177 33489
intro 33490
gen 33491
mp 177 3177 33492
intro 33493
dne 33494
intro 33495
gen 33496
gen 33497
gen 33498
mp 182 33428 33499
intro 33500
= 32072 161
imp 33502 89
all 33503
imp 33504 89
= 32084 6789
imp 33506 89
all 33507
imp 33508 89
+ 8598 742
+ 6789 33510
= 33511 161
spec 33507 33510 3177
+ 2265 64
+ 6095 33514
= 33515 7880
= 1 20211
refl 1569
law 33518
subst 33517 1569 142 3177 33519
subst 3667 142 1569 33520 7888
* 20211 5
+ 2265 33522
+ 6095 33523
* 20211 1
= 33524 33525
= 1 9482
subst 33527 128 17 3177 9555
subst 630 17 128 33528 10264
= 33524 1
+ 8598 2911
+ 5146 33531
+ 64 33532
* 1569 128
* 20211 9482
= 1 33535
= 33535 1
* 28432 7896
+ 17 1009
* 33539 9749
= 33540 1
+ 64 8598
+ 5146 2911
+ 33542 33543
+ 5576 2265
+ 15428 6083
+ 33545 33546
= 33547 1
+ 8598 33543
+ 64 33549
+ 2265 33546
+ 5576 33551
= 33552 10500
+ 2265 20289
+ 15428 11430
= 33554 33555
spec 11445 5146 11446
spec 33556 2911 33557
refl 33550
law 33559
subst 33553 33549 33532 33558 33560
+ 33545 1
= 33562 33043
spec 10544 8598 10545
spec 33563 33543 33564
subst 33548 33550 33533 33561 33565
* 5 7896
* 764 7896
+ 33567 33568
* 17 9749
* 1009 9749
+ 33570 33571
= 33572 1
+ 33542 33568
+ 33545 33571
= 33575 33562
= 33571 1
+ 846 6789
+ 1010 6095
= 33579 1
+ 5146 6789
+ 15428 6095
= 33582 20289
refl 33581
law 33584
subst 33583 6789 2911 6792 33585
+ 1 6095
= 33579 33587
refl 33578
law 33589
subst 33588 846 5146 6854 33590
subst 33580 33581 33543 33586 33591
spec 30370 1 30371
spec 9990 127 33593
subst 33577 33578 33543 33592 33594
refl 33574
law 33596
subst 33576 33568 33543 33595 33597
+ 1 33571
= 33572 33599
= 33570 1
+ 59 8598
+ 69 2265
= 33603 11431
refl 33602
law 33605
subst 33604 59 64 6187 33606
spec 20423 1 20424
spec 72 127 33608
subst 33601 33602 33542 33607 33609
refl 33569
law 33611
subst 33600 33567 33542 33610 33612
subst 33573 33574 33544 33598 33613
* 33539 1
+ 70 1012
= 33615 33616
* 150 1
+ 330 59
= 33618 33619
all 33620
spec 80 5 3177
spec 33621 764 33622
spec 33617 7896 33623
subst 33541 33569 33544 33614 33624
subst 33541 33544 33533 33566 33625
* 28432 128
* 33539 9482
= 33628 33615
refl 33627
law 33630
subst 33629 128 7896 9727 33631
* 1 9482
= 33535 33633
spec 20509 5 20510
refl 33534
law 33636
subst 33634 1569 28432 33635 33637
subst 33537 33627 33538 33632 33638
subst 33537 33538 33533 33626 33639
subst 33536 33534 33533 33640 33637
+ 5146 8598
+ 64 33642
+ 2911 33643
+ 15428 2265
+ 5576 33645
+ 6083 33646
= 33647 1
+ 2911 33642
+ 64 33649
+ 6083 33645
+ 5576 33651
= 33652 10500
= 33651 1
+ 2911 8598
+ 5146 33655
+ 6083 2265
+ 15428 33657
= 33658 20289
+ 6083 1
+ 1 6083
= 33660 33661
spec 15 2911 3177
spec 33662 8598 33663
refl 33656
law 33665
subst 33659 33655 33531 33664 33666
+ 6083 20289
+ 15428 33660
= 33668 33669
+ 2900 8
+ 2900 1
+ 5 33672
= 33671 33673
all 33674
spec 34 2911 3177
spec 33675 5146 33676
spec 33670 8598 33677
subst 33654 33656 33532 33667 33678
refl 33650
law 33680
subst 33653 33649 33532 33679 33681
+ 6083 10500
+ 5576 33660
= 33683 33684
spec 33675 64 33676
spec 33685 33642 33686
subst 33648 33650 33533 33682 33687
* 1569 1
+ 8598 33689
+ 2911 33690
+ 6083 33523
= 33692 33660
= 33523 1
+ 64 5146
+ 8598 33695
+ 5576 15428
+ 2265 33697
= 33698 1
+ 8598 5146
+ 64 33700
+ 2265 15428
+ 5576 33702
= 33703 10500
spec 11432 5146 11433
refl 33701
law 33706
subst 33704 33700 33642 33705 33707
spec 33044 5146 33045
subst 33699 33701 33643 33708 33709
= 33523 11430
= 33522 1
* 28432 1
* 33539 5
= 33714 1
+ 59 846
+ 69 1010
= 33717 1
+ 64 846
+ 5576 1010
= 33720 10500
refl 33719
law 33722
subst 33721 846 5146 6854 33723
= 33717 20859
refl 33716
law 33726
subst 33725 59 64 6187 33727
subst 33718 33719 33695 33724 33728
spec 33617 1 33623
subst 33715 33716 33695 33729 33730
= 33522 64
refl 33689
law 33733
subst 33732 1569 28432 33635 33734
subst 33712 33713 33695 33731 33735
refl 33690
law 33737
subst 33711 33689 33695 33736 33738
subst 33694 33696 33643 33710 33739
refl 33691
law 33741
subst 33693 33690 33643 33740 33742
+ 1 33523
= 33524 33744
+ 6789 33690
refl 33746
law 33747
subst 33745 6789 2911 6792 33748
subst 33530 33691 33644 33743 33749
subst 33530 33644 33533 33688 33750
subst 33530 33533 33534 33641 33751
subst 33526 128 17 33529 33752
subst 33516 1569 142 33521 33753
mp 33512 33513 33754
intro 33755
mp 33509 3177 33756
intro 33757
gen 33758
mp 131 3177 33759
intro 33760
dne 33761
mp 33505 3177 33762
intro 33763
gen 33764
mp 146 3177 33765
intro 33766
dne 33767
intro 33768
intro 33769
gen 33770
gen 33771
gen 33772
gen 33773
mp 173 33501 33774
intro 33775
+ 2862 1
= 33777 148
imp 33778 89
all 33779
imp 33780 89
+ 2865 1
= 33782 2862
imp 33783 89
all 33784
imp 33785 89
+ 2862 8
= 33787 148
spec 33784 8 3177
+ 2865 18
= 33790 7896
= 33790 28640
= 33790 1
+ 5 9455
+ 1 33794
+ 1569 128
+ 20211 9482
= 1 33797
= 33797 1
+ 28432 7896
+ 33539 9749
= 33801 1
+ 1 9455
+ 5 33803
spec 32 9455 10407
+ 764 7896
+ 5 33806
+ 1009 9749
+ 17 33808
= 33809 25
= 33808 1
+ 1 2862
+ 5 2865
= 33813 8
spec 20509 127 20510
refl 33812
law 33816
subst 33814 2862 9455 33815 33817
+ 1604 8
+ 5 16290
= 33819 33820
all 33821
spec 34 764 3177
spec 33822 1 33823
spec 9425 127 33824
subst 33811 33812 33803 33818 33825
refl 33807
law 33827
subst 33810 33806 33803 33826 33828
+ 33539 1
+ 17 9423
= 33830 33831
spec 20317 764 20318
spec 33832 7896 33833
subst 33802 33807 33804 33829 33834
subst 33802 33804 33795 33805 33835
+ 28432 128
+ 33539 9482
= 33838 33830
refl 33837
law 33840
subst 33839 128 7896 9727 33841
+ 1 9482
= 33797 33843
refl 33796
law 33845
subst 33844 1569 28432 33635 33846
subst 33799 33837 33800 33842 33847
subst 33799 33800 33795 33836 33848
subst 33798 33796 33795 33849 33846
+ 9455 13
+ 28888 8099
= 33852 1
+ 1 28432
+ 127 33854
+ 5 33539
+ 142 33856
= 33857 1
+ 127 28432
+ 1 33859
+ 142 33539
+ 5 33861
= 33862 8
+ 142 25
= 33864 33457
spec 9737 5 9738
spec 33865 764 33866
refl 33860
law 33868
subst 33863 33859 33794 33867 33869
spec 9465 28432 20795
subst 33858 33860 33795 33870 33871
+ 764 13
+ 127 33873
+ 1009 8099
+ 142 33875
= 33876 143
= 33875 1
+ 1 1569
+ 5 20211
= 33880 8
refl 33879
law 33882
subst 33881 1569 28432 33635 33883
spec 9425 5 33824
subst 33878 33879 33854 33884 33885
refl 33874
law 33887
subst 33877 33873 33854 33886 33888
+ 28888 1
+ 142 9423
= 33890 33891
= 30135 9734
all 33893
spec 23 127 3177
spec 33894 764 33895
spec 33892 13 33896
subst 33853 33874 33855 33889 33897
subst 33853 33855 33795 33872 33898
+ 9455 8
+ 28888 18
= 33901 33890
refl 33900
law 33903
subst 33902 8 13 10526 33904
+ 1 18
= 33790 33906
refl 33787
law 33908
subst 33907 2862 9455 33815 33909
subst 33793 33900 33851 33905 33910
subst 33793 33851 33795 33899 33911
subst 33793 33795 33796 33850 33912
subst 33792 128 17 33529 33913
subst 33791 1569 142 33521 33914
mp 33788 33789 33915
intro 33916
mp 33786 3177 33917
intro 33918
gen 33919
mp 131 3177 33920
intro 33921
dne 33922
mp 33781 3177 33923
intro 33924
gen 33925
mp 146 3177 33926
intro 33927
dne 33928
intro 33929
intro 33930
gen 33931
gen 33932
gen 33933
gen 33934
mp 160 33776 33935
intro 33936
= 9463 17
spec 29461 8 3177
+ 764 18
= 33940 1
= 33940 13
= 1 18213
subst 33943 9482 127 3177 18346
subst 2948 127 9482 33944 10372
+ 1 9749
+ 18213 5
= 1 33947
= 33947 1
+ 18521 5
= 33950 1
+ 5 9724
spec 32 142 10407
+ 17 1569
= 33954 25
spec 9413 1 9414
refl 9464
law 33957
subst 33955 143 9724 33956 33958
+ 17 9411
= 28536 33960
spec 20317 142 20318
spec 33961 1 33962
subst 33951 9464 33952 33959 33963
subst 33951 33952 33946 33953 33964
= 33947 13
spec 9413 5 9414
refl 9483
law 33968
subst 33966 9482 9749 33967 33969
subst 33949 9765 33946 33965 33970
subst 33948 9483 33946 33971 33969
+ 142 13
+ 764 8099
= 33974 1
+ 5 18213
= 33976 8
refl 33843
law 33978
subst 33977 9482 9749 33967 33979
spec 9426 1 9427
spec 9736 5 33981
subst 33975 33843 33946 33980 33982
= 33940 9411
refl 9463
law 33985
subst 33984 8 13 10526 33986
subst 33941 33973 33946 33983 33987
subst 33941 33946 9483 33972 33988
subst 33942 9482 127 33945 33989
subst 33941 128 17 33529 33990
mp 33938 33939 33991
intro 33992
mp 29463 3177 33993
intro 33994
gen 33995
mp 131 3177 33996
intro 33997
dne 33998
mp 19882 3177 33999
intro 34000
gen 34001
mp 131 3177 34002
intro 34003
dne 34004
intro 34005
intro 34006
gen 34007
gen 34008
gen 34009
mp 141 33937 34010
intro 34011
spec 121 0 3177
= 7923 1
subst 34014 5 1 3177 7927
mp 25735 34013 34015
intro 34016
intro 34017
gen 34018
gen 34019
mp 126 34012 34020
intro 34021
= 3864 208
spec 115 51 3177
subst 2094 208 298 3886 33298
subst 3869 298 208 34025 3866
mp 34023 34024 34026
intro 34027
gen 34028
mp 118 34022 34029
intro 34030
spec 110 1 3177
mp 3 34032 10235
intro 34033
gen 34034
mp 113 34031 34035
intro 34036
= 3870 1
spec 105 0 3177
mp 34038 34039 3876
intro 34040
gen 34041
mp 108 34037 34042
intro 34043
= 24898 0
spec 100 0 3177
mul0 1
law 34047
mp 34045 34046 34048
intro 34049
gen 34050
mp 103 34044 34051
intro 34052
spec 95 1 3177
mp 56 34054 20911
intro 34055
gen 34056
mp 98 34053 34057
intro 34058
spec 90 51 3177
mp 53 34060 3493
intro 34061
gen 34062
mp 93 34059 34063
intro 34064
* 69 208
* 17 236
= 34066 34067
imp 84 34068
all 34069
* 59 0
* 5 24898
= 34071 34072
ind 84
* 69 0
= 34075 1
= 10196 70
= 1 10195
refl 24898
law 34079
subst 34078 24898 0 34048 34080
subst 34077 0 24898 34081 10201
subst 5387 10195 34072 34082 10202
mul0 59
law 34084
subst 34076 0 34072 34083 34085
mp 34073 34074 34086
* 602 6
= 34088 1
+ 82 69
* 602 5
+ 34091 602
= 34092 1
+ 83 69
+ 23373 602
= 34095 1
+ 59 5
* 17 34097
+ 69 17
* 127 34099
= 34100 330
= 1 32936
mulS 5 1
law 34103
refl 236
law 34105
subst 34102 236 34097 34104 34106
refl 34098
law 34108
subst 34101 34097 236 34107 34109
= 1 34100
* 127 578
+ 23373 330
= 34112 34113
spec 21180 59 21181
spec 34114 5 34115
subst 34111 34098 34094 34116 34109
subst 34096 34098 34067 34110 34117
= 34092 22550
refl 34090
law 34120
subst 34119 82 83 3177 34121
subst 34093 34094 34067 34118 34122
mulS 69 1
law 34124
subst 34089 34090 34067 34123 34125
intro 34126
gen 34127
mp 34070 34087 34128
gen 34129
gen 34130
mp 87 34065 34131
intro 34132
* 877 5
= 34134 1
* 1 18
* 5 877
= 34137 1
+ 6184 64
+ 8598 5576
= 34140 1
+ 70 64
+ 163 5576
= 34143 29072
spec 66 1 3177
spec 65 5 34145
refl 34142
law 34147
subst 34144 64 59 34146 34148
= 34140 8675
spec 65 17 34145
refl 34139
law 34152
subst 34150 6184 70 34151 34153
subst 34141 34142 77 34149 34154
* 5 128
+ 8598 59
= 34156 34157
spec 73 17 10439
spec 34158 5 34159
subst 34138 34139 77 34155 34160
* 877 1
* 1 877
= 34162 34163
spec 66 18 3177
spec 34164 1 34165
subst 34135 34136 77 34161 34166
gen 34167
gen 34168
gen 34169
mp 81 34133 34170
intro 34171
* 17 13426
+ 69 235
= 34173 34174
imp 72 34175
all 34176
* 5 3870
+ 59 10195
= 34178 34179
ind 72
* 17 3872
= 34182 1
+ 59 0
+ 69 0
= 34185 578
refl 34184
law 34187
subst 34186 0 10195 10202 34188
= 1 34185
add0 59
law 34191
subst 34190 34184 59 34192 34188
subst 24823 34184 34179 34189 34193
= 34182 70
refl 34178
law 34196
subst 34195 3870 1 3876 34197
subst 34183 59 34179 34194 34198
mp 34180 34181 34199
* 127 13427
= 34201 1
* 17 9
* 127 13414
= 34204 1
+ 68 17
* 127 18
+ 34207 127
= 34208 1
+ 71 17
+ 602 163
+ 34211 127
= 34212 1
+ 70 17
+ 69 34214
+ 163 127
+ 602 34216
= 34217 603
mulS 17 1
law 34219
subst 32857 235 34214 34220 32859
refl 34215
law 34222
subst 34218 34214 235 34221 34223
+ 34211 1
+ 602 29072
= 34225 34226
+ 29329 1
+ 789 8
= 34228 34229
all 34230
spec 23 69 3177
spec 34231 70 34232
spec 34227 17 34233
subst 34213 34215 34174 34224 34234
= 34208 7896
refl 34206
law 34237
subst 34236 68 71 3177 34238
subst 34209 34210 34174 34235 34239
mulS 17 8
law 34241
subst 34205 34206 34174 34240 34242
= 34201 330
refl 34173
law 34245
subst 34244 13426 9 33135 34246
subst 34202 34203 34174 34243 34247
intro 34248
gen 34249
mp 34177 34200 34250
gen 34251
gen 34252
mp 75 34172 34253
intro 34254
= 236 8666
imp 65 34256
all 34257
= 24898 48
ind 65
= 10195 1
subst 34261 0 48 8562 34048
mp 34259 34260 34262
= 32936 1
= 34099 1
spec 62 1 3177
spec 61 5 34266
subst 8669 8666 8668 34267 8686
= 34099 42
refl 34097
law 34270
subst 34269 59 64 3177 34271
subst 34265 8668 8666 34268 34272
subst 34264 34097 8666 34273 34104
intro 34274
gen 34275
mp 34258 34263 34276
gen 34277
mp 67 34255 34278
intro 34279
* 6 208
+ 236 208
= 34281 34282
imp 61 34283
all 34284
+ 24898 0
= 30809 34286
ind 61
= 30813 1
= 1 27291
add0 24898
law 34291
refl 34286
law 34293
subst 34290 34286 24898 34292 34294
subst 5387 24898 34286 34295 34081
subst 34289 0 34286 34296 30817
mp 34287 34288 34297
* 183 6
= 34299 1
+ 22952 183
= 34301 1
+ 60 6
+ 69 5
+ 34304 183
= 34305 1
+ 60 5
s 34307
+ 34304 17
s 34309
= 34310 1
+ 34097 1
s 34312
+ 34099 5
s 34314
= 34315 1
+ 34097 208
+ 34099 6
= 34318 10556
refl 34317
law 34320
subst 34319 34097 236 34107 34321
= 1 34318
addS 34097 1
law 34324
subst 34323 34317 34313 34325 34321
subst 34316 34317 34282 34322 34326
= 34310 208
+ 34304 1
+ 578 5
= 34329 34330
+ 1539 1
+ 603 5
= 34332 34333
all 34334
spec 29 59 3177
spec 34335 1 34336
spec 34331 5 34337
refl 34308
law 34339
subst 34328 34307 34312 34338 34340
subst 34311 34313 34282 34327 34341
addS 60 5
law 34343
subst 34306 34308 34282 34342 34344
= 34301 33324
subst 34346 58 60 3177 30930
subst 34302 34303 34282 34345 34347
mulS 6 1
law 34349
subst 34300 30928 34282 34348 34350
intro 34351
gen 34352
mp 34285 34298 34353
gen 34354
mp 63 34280 34355
intro 34356
* 51 208
= 34358 208
imp 56 34359
all 34360
= 24597 0
ind 56
mp 34362 34363 24676
* 51 6
= 34365 1
+ 55 51
+ 1304 51
= 34368 1
+ 55 0
s 34370
+ 1304 0
s 34372
= 34373 1
subst 24752 55 1 3177 24754
= 34373 208
add0 55
law 34377
refl 34371
law 34379
subst 34376 34370 55 34378 34380
subst 34374 24745 208 34375 34381
addS 55 0
law 34383
subst 34369 34371 208 34382 34384
mulS 51 1
law 34386
subst 34366 34367 208 34385 34387
intro 34388
gen 34389
mp 34361 34364 34390
mp 57 34357 34391
intro 34392
= 3440 1
+ 24898 1
+ 10195 5
= 34396 1
= 34396 13
refl 34395
law 34399
subst 34398 24898 0 34048 34400
subst 34397 2 1 10235 34401
mulS 1 0
law 34403
subst 34394 34395 1 34402 34404
gen 34405
mp 54 34393 34406
intro 34407
* 0 208
= 34409 0
imp 49 34410
all 34411
= 344 0
ind 49
mp 34413 34414 32474
* 0 6
= 34416 1
+ 48 0
+ 956 0
= 34419 1
add0 48
law 34421
subst 34420 48 0 3177 34422
mulS 0 1
law 34424
subst 34417 34418 0 34423 34425
intro 34426
gen 34427
mp 34412 34415 34428
mp 50 34408 34429
intro 34430
= 128 25
imp 34432 15897
= 143 8
imp 34434 27387
all 34435
spec 40 17 3177
spec 34436 5 34437
spec 34433 1 34438
spec 14 5 3865
subst 7879 13 8 34440 3177
subst 28662 42 8 34441 28098
mp 36 34439 34442
intro 34443
gen 34444
gen 34445
gen 34446
mp 47 34431 34447
intro 34448
+ 17 208
= 34450 13426
imp 34451 37
imp 38 34452
all 34453
= 3872 3870
imp 34455 119
ind 38
subst 34014 3870 1 3876 3177
subst 805 3872 1 34458 9078
intro 34459
mp 34456 34457 34460
= 33353 9
inj 25 8
law 34463
+ 127 6
= 34465 1
subst 34466 13426 9 33135 3177
= 1 34465
addS 17 1
law 34469
refl 34450
law 34471
subst 34468 34450 33353 34470 34472
subst 33356 34450 9 34467 34473
mp 34462 34464 34474
mp 36 3177 34475
intro 34476
intro 34477
gen 34478
mp 34454 34461 34479
gen 34480
gen 34481
mp 41 34449 34482
intro 34483
+ 127 18
= 34485 1
+ 877 5
= 34487 1
= 894 21041
spec 20317 17 20318
spec 34489 1 34490
= 34487 13
refl 19
law 34493
subst 34492 18 8099 28501 34494
subst 34488 12527 31 34491 34495
= 1 34487
+ 877 1
= 34498 21040
spec 9485 5 9486
spec 34499 1 34500
subst 34497 19 20 34501 34494
subst 34486 19 31 34496 34502
gen 34503
gen 34504
gen 34505
mp 35 34484 34506
intro 34507
+ 17 13
+ 150 17
= 1 34510
spec 9485 1 9486
spec 20316 5 34512
refl 26
law 34514
subst 34511 26 34509 34513 34515
= 34485 128
refl 20
law 34518
subst 34517 8 13 10526 34519
subst 34486 34509 26 34516 34520
subst 34488 20 26 34521 34501
gen 34522
gen 34523
gen 34524
mp 30 34508 34525
intro 34526
+ 18 208
+ 17 13426
= 34528 34529
imp 21 34530
all 34531
+ 8 0
+ 5 3870
= 34533 34534
ind 21
+ 18 0
= 34537 1
= 1 3872
refl 3870
law 34540
subst 34539 3870 1 3876 34541
subst 13193 1 3870 34542 10238
add0 8
law 34544
subst 34538 8 34534 34543 34545
mp 34535 34536 34546
+ 877 6
= 34548 1
s 19
s 34487
= 34551 1
s 20
s 34485
= 34554 1
+ 17 9
+ 127 13414
= 34557 128
refl 34556
law 34559
subst 34558 9 13426 33136 34560
= 1 34557
addS 17 8
law 34563
subst 34562 34556 34553 34564 34560
subst 34555 34556 34529 34561 34565
= 34551 208
refl 34550
law 34568
subst 34567 19 20 3177 34569
subst 34552 34553 34529 34566 34570
addS 18 1
law 34572
subst 34549 34550 34529 34571 34573
intro 34574
gen 34575
mp 34532 34547 34576
gen 34577
gen 34578
mp 24 34527 34579
intro 34580
= 13426 12504
imp 14 34582
all 34583
= 3870 2
ind 14
= 1 30125
refl 2
law 34588
subst 34587 2 1 10235 34589
subst 25735 1 2 34590 3876
mp 34585 34586 34591
spec 11 1 3177
spec 10 5 34593
subst 12506 12504 12448 34594 12512
subst 13436 8 13 3177 13438
subst 13425 12448 12504 34595 34596
subst 13429 9 12504 34597 33135
intro 34598
gen 34599
mp 34584 34592 34600
gen 34601
mp 16 34581 34602
intro 34603
+ 6 208
s 13426
= 34605 34606
imp 10 34607
all 34608
+ 208 0
= 34610 3871
ind 10
+ 6 0
= 34613 1
subst 33276 1 3870 34542 33298
add0 208
law 34616
subst 34614 208 3871 34615 34617
mp 34611 34612 34618
+ 183 6
= 34620 1
s 7
s 22735
= 34623 1
s 9
s 13414
= 34626 208
refl 34625
law 34628
subst 34627 9 13426 33136 34629
= 34623 208
refl 34622
law 34632
subst 34631 7 9 3177 34633
subst 34624 34625 34606 34630 34634
addS 6 1
law 34636
subst 34621 34622 34606 34635 34637
intro 34638
gen 34639
mp 34609 34619 34640
gen 34641
mp 12 34604 34642
intro 34643
+ 0 208
= 34645 208
imp 3 34646
all 34647
= 24691 0
ind 3
mp 34649 34650 24693
+ 0 6
= 34652 1
s 2
s 30125
= 34655 208
refl 34654
law 34657
subst 34656 2 1 3177 34658
addS 0 1
law 34660
subst 34653 34654 208 34659 34661
intro 34662
gen 34663
mp 34648 34651 34664
mp 4 34644 34665"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 5
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 11
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 4
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part24.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 9 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 6 result17
    (link Peanis.Theory.pa target part17.rest 5 result18
    (link Peanis.Theory.pa target part18.rest 11 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 4 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24 bodyOk)))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (n1 = (n2 + n2))))))) :=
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
