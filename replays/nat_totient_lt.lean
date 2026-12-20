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
+ 1 3
* 1 5
s 12
= 11 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 0
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n6
= 29 30
imp 31 7
all 32
imp 33 7
s 5
+ 35 3
v n3
* 28 37
s 38
= 36 39
imp 40 7
all 41
imp 42 7
v n4
* 3 39
+ 45 5
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
* 5 3
v n7
= 54 55
imp 56 7
all 57
imp 58 7
= 54 37
imp 60 7
all 61
imp 62 7
= 3 1
imp 63 64
imp 59 65
all 66
s 35
+ 68 3
s 28
* 70 37
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 35
= 44 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 67 85
imp 67 7
= 36 72
imp 88 7
all 89
imp 90 7
+ 77 5
= 44 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 91 97
imp 98 7
imp 87 99
imp 100 7
imp 86 101
imp 102 7
imp 53 103
imp 34 104
all 105
all 106
s 37
+ 108 3
s 44
* 110 5
s 111
= 109 112
imp 113 7
all 114
imp 115 7
* 3 112
+ 117 37
= 18 118
imp 119 7
all 120
imp 121 7
imp 122 7
imp 116 123
imp 124 7
imp 125 7
imp 107 126
imp 127 7
imp 128 7
imp 27 129
imp 130 7
imp 131 7
all 132
imp 133 7
imp 134 7
all 135
imp 136 7
= 36 18
imp 138 7
all 139
imp 140 7
imp 137 141
all 142
imp 10 143
all 144"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
s 137
+ 233 1
v n5
s 235
= 234 236
imp 237 89
all 238
imp 239 89
* 233 5
+ 241 122
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 214
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 122
= 179 256
imp 257 89
all 258
imp 259 89
* 256 1
+ 261 17
= 262 137
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 7 256
imp 270 89
all 271
imp 272 89
+ 261 5
= 274 137
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
imp 281 114
imp 269 282
all 283
all 284
all 285
all 286
* 178 122
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 137 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
* 289 1
+ 303 5
= 304 137
imp 305 89
all 306
imp 307 89
imp 308 89
imp 293 309
imp 310 89
imp 302 311
all 312
all 313
all 314
all 315
* 256 137
s 317
= 179 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 17
= 235 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
= 7 318
imp 332 89
all 333
imp 334 89
+ 323 5
= 235 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 343 114
imp 331 344
all 345
all 346
all 347
all 348
all 349
+ 51 1
* 51 5
s 352
= 351 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 0
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
= 179 0
imp 367 89
all 368
imp 369 89
v n7
= 59 371
imp 372 89
all 373
imp 374 89
= 59 122
imp 376 89
all 377
imp 378 89
= 1 51
imp 379 380
imp 375 381
all 382
s 6
+ 384 1
s 178
* 386 122
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 6
= 137 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 383 401
imp 383 89
= 7 388
imp 404 89
all 405
imp 406 89
+ 393 5
= 137 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 403 415
imp 416 89
imp 402 417
imp 418 89
imp 302 419
imp 370 420
all 421
all 422
+ 256 1
= 424 353
imp 425 89
all 426
imp 427 89
+ 358 122
= 17 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 428 434
imp 435 89
imp 436 89
imp 423 437
imp 438 89
imp 439 89
imp 366 440
imp 441 89
imp 442 89
all 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 201
all 449
all 450
= 351 6
imp 452 89
all 453
imp 454 89
all 455
= 274 17
imp 457 89
all 458
imp 459 89
imp 460 89
imp 273 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
imp 311 302
all 469
all 470
all 471
all 472
imp 302 89
all 474
imp 475 89
all 476
all 477
all 478
v n6
s 480
= 179 481
imp 482 89
all 483
imp 484 89
v n8
= 59 486
imp 487 89
all 488
imp 489 89
imp 490 381
all 491
imp 492 401
imp 492 89
imp 494 415
imp 495 89
imp 493 496
imp 497 89
imp 302 498
imp 485 499
all 500
all 501
s 233
* 503 5
s 504
= 424 505
imp 506 89
all 507
imp 508 89
* 1 505
+ 510 122
= 17 511
imp 512 89
all 513
imp 514 89
imp 515 89
imp 509 516
imp 517 89
imp 518 89
imp 502 519
imp 520 89
imp 521 89
imp 366 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
= 179 371
imp 531 89
all 532
imp 533 89
v n9
= 59 535
imp 536 89
all 537
imp 538 89
imp 539 381
all 540
imp 541 401
imp 541 89
imp 543 415
imp 544 89
imp 542 545
imp 546 89
imp 302 547
imp 534 548
all 549
all 550
* 236 5
s 552
= 424 553
imp 554 89
all 555
imp 556 89
* 1 553
+ 558 122
= 17 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
imp 566 89
imp 551 567
imp 568 89
imp 569 89
imp 366 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 59 235
imp 579 89
all 580
imp 581 89
= 59 137
imp 583 89
all 584
imp 585 89
imp 586 380
imp 582 587
all 588
imp 589 204
imp 589 89
imp 591 114
imp 592 89
imp 590 593
imp 594 89
imp 595 89
imp 578 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 530 601
all 602
all 603
all 604
= 234 553
imp 606 89
all 607
imp 608 89
+ 558 137
= 17 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
imp 617 89
imp 551 618
imp 619 89
imp 620 89
imp 366 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 578 114
imp 629 630
all 631
all 632
all 633
all 634
= 59 480
imp 636 89
all 637
imp 638 89
imp 639 381
all 640
imp 641 401
imp 641 89
imp 643 415
imp 644 89
imp 642 645
imp 646 89
imp 302 647
imp 370 648
all 649
all 650
imp 366 89
imp 651 652
imp 653 89
imp 654 89
imp 366 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 660 89
all 661
imp 662 89
all 663
= 351 17
imp 665 89
all 666
imp 667 89
= 351 5
imp 669 89
all 670
imp 671 89
= 351 69
imp 673 89
all 674
imp 675 89
imp 672 676
imp 668 677
all 678
all 679
* 122 1
= 681 17
imp 682 89
all 683
imp 684 89
= 681 69
imp 686 89
all 687
imp 688 89
imp 685 689
all 690
all 691
all 692
imp 183 118
all 694
all 695
= 25 69
imp 697 89
all 698
imp 699 89
imp 672 700
all 701
all 702
= 8 122
imp 704 89
all 705
imp 706 89
= 59 17
imp 708 89
all 709
imp 710 89
imp 707 711
imp 672 712
all 713
imp 131 89
imp 714 715
imp 716 89
imp 717 89
imp 672 718
imp 719 89
imp 720 89
all 721
imp 722 89
all 723
all 724
imp 672 207
all 726
* 5 5
* 5 728
s 729
= 58 730
imp 731 89
all 732
imp 733 89
imp 672 734
all 735
* 122 17
* 737 59
* 158 70
= 738 739
all 740
all 741
all 742
all 743
= 351 137
imp 745 89
all 746
imp 747 89
= 8 137
imp 749 89
all 750
imp 751 89
imp 752 582
imp 672 753
all 754
= 25 122
imp 756 89
all 757
imp 758 89
* 178 235
s 760
* 761 5
* 256 235
s 763
* 764 1
s 765
= 762 766
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 229 773
imp 759 774
imp 755 775
imp 748 776
all 777
all 778
all 779
all 780
s 70
* 5 782
+ 783 1
* 17 784
s 785
s 69
* 787 782
= 786 788
all 789
all 790
all 791
imp 214 379
imp 672 793
all 794
= 7 122
imp 796 89
all 797
imp 798 89
* 6 137
s 800
* 801 1
* 318 17
s 803
= 802 804
imp 805 89
all 806
imp 807 89
imp 799 808
all 809
imp 810 89
all 811
imp 812 89
imp 795 813
imp 668 814
all 815
all 816
s 261
+ 737 5
* 818 819
+ 17 820
* 1 819
+ 822 17
* 823 256
+ 824 5
= 821 825
all 826
all 827
all 828
all 829
* 318 1
= 831 5
imp 832 89
all 833
imp 834 89
+ 235 5
= 836 324
imp 837 89
all 838
imp 839 89
imp 840 89
imp 322 841
imp 842 89
imp 835 843
imp 331 844
all 845
all 846
all 847
all 848
all 849
= 351 122
imp 851 89
all 852
imp 853 89
imp 707 586
imp 672 855
all 856
= 5 324
imp 858 89
all 859
imp 860 89
imp 861 89
imp 322 862
imp 863 89
= 179 235
imp 865 89
all 866
imp 867 89
* 178 480
s 869
= 7 870
imp 871 89
all 872
imp 873 89
* 1 870
+ 875 5
= 371 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
= 122 876
imp 884 89
all 885
imp 886 89
imp 887 89
imp 874 888
imp 889 89
imp 883 890
imp 868 891
all 892
all 893
imp 894 89
imp 864 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 707 900
imp 857 901
imp 854 902
all 903
all 904
all 905
all 906
imp 302 752
all 908
all 909
all 910
all 911
= 138 5
imp 913 89
all 914
imp 915 89
* 178 137
s 917
= 7 918
imp 919 89
all 920
imp 921 89
* 1 918
+ 923 5
= 122 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 922 929
imp 930 89
imp 883 931
imp 868 932
all 933
all 934
imp 935 89
all 936
imp 937 89
imp 916 938
imp 714 939
imp 672 940
all 941
all 942
all 943
all 944
s 241
= 424 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 122
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
= 179 480
imp 960 89
all 961
imp 962 89
* 178 371
s 964
= 7 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 5
= 486 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
imp 978 302
imp 963 979
all 980
all 981
imp 982 89
imp 959 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
all 991
all 992
all 993
all 994
* 178 486
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 5
= 535 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 883
imp 868 1011
all 1012
all 1013
= 179 122
imp 1015 89
all 1016
imp 1017 89
= 235 924
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 922 1023
imp 1024 89
imp 1025 883
imp 1018 1026
imp 1014 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
imp 963 499
all 1036
all 1037
imp 959 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 366 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 586 381
all 1051
imp 1052 89
imp 1053 530
imp 1050 1054
all 1055
all 1056
all 1057
s 256
+ 1059 1
= 1060 505
imp 1061 89
all 1062
imp 1063 89
+ 510 256
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 1072 89
imp 502 1073
imp 1074 89
imp 1075 89
imp 366 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1052 1084
imp 1050 1085
all 1086
all 1087
all 1088
imp 1050 89
all 1090
imp 1091 89
all 1092
all 1093
s 371
= 179 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 548
all 1100
all 1101
s 236
* 1103 5
s 1104
= 424 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 122
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1102 1119
imp 1120 89
imp 1121 89
imp 366 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 6
imp 589 1131
= 1 5
imp 591 1133
imp 1134 89
imp 1132 1135
imp 1136 89
imp 1130 1137
imp 629 1138
all 1139
all 1140
all 1141
all 1142
+ 486 480
= 179 1144
imp 1145 89
all 1146
imp 1147 89
v n10
= 59 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 381
all 1154
imp 1155 401
imp 1155 89
imp 1157 415
imp 1158 89
imp 1156 1159
imp 1160 89
imp 302 1161
imp 1148 1162
all 1163
all 1164
+ 480 137
s 1166
* 1167 5
s 1168
= 424 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 122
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
imp 366 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
+ 122 17
= 8 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 131 1200
imp 1201 89
imp 1194 1202
all 1203
all 1204
imp 1050 1205
all 1206
all 1207
all 1208
s 51
+ 1210 1
= 1211 17
imp 1212 89
all 1213
imp 1214 89
= 351 1210
imp 1216 89
all 1217
imp 1218 89
= 1211 5
imp 1220 89
all 1221
imp 1222 89
imp 1223 672
imp 1219 1224
imp 118 672
imp 668 1226
all 1227
hyp
spec 135 51 1229
spec 1228 1210 1230
spec 1225 5 1231
spec 112 51 1229
mp 1219 1232 1233
mp 1215 1234 1229
= 179 178
imp 1236 89
all 1237
imp 1238 89
= 424 256
imp 1240 89
all 1241
imp 1242 89
= 424 5
imp 1244 89
all 1245
imp 1246 89
imp 1247 1247
imp 1243 1248
= 234 17
imp 1250 89
all 1251
imp 1252 89
= 234 5
imp 1254 89
all 1255
imp 1256 89
imp 118 1257
imp 1253 1258
all 1259
spec 135 6 1229
spec 1260 6 1261
spec 1249 17 1262
= 6 6
= 178 1
imp 1265 1247
spec 120 6 1229
spec 1266 6 1267
refl 6
law 1269
mp 1264 1268 1270
mp 1239 1263 1271
+ 0 5
s 1273
+ 1274 1
= 1275 122
imp 1276 89
all 1277
imp 1278 89
= 179 1274
imp 1280 89
all 1281
imp 1282 89
+ 0 17
s 1284
= 424 1285
imp 1286 89
all 1287
imp 1288 89
+ 1285 1
= 1290 5
imp 1291 89
all 1292
imp 1293 89
imp 1294 1247
imp 1289 1295
s 2
spec 1260 1297 1261
spec 1296 17 1298
= 25 1273
imp 1300 89
all 1301
imp 1302 89
= 424 6
imp 1304 89
all 1305
imp 1306 89
imp 131 1307
spec 185 5 1229
spec 1308 2 1309
= 2 17
imp 1311 89
all 1312
imp 1313 89
imp 1303 89
imp 1314 1315
+ 51 235
= 179 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 499
all 1322
all 1323
+ 51 122
s 1325
* 1326 5
s 1327
= 234 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 137
= 17 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
imp 1341 89
imp 1324 1342
imp 1343 89
imp 1344 89
imp 366 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
+ 51 480
= 179 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 548
all 1359
all 1360
+ 51 137
s 1362
* 1363 5
s 1364
= 424 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 122
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 89
imp 1361 1379
imp 1380 89
imp 1381 89
imp 366 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
= 8 1284
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 107 1395
imp 1396 89
imp 1390 1397
imp 1358 1162
all 1399
all 1400
imp 1401 1379
imp 1402 89
imp 1403 89
imp 366 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 1397
all 1413
= 179 51
imp 1415 89
all 1416
imp 1417 89
imp 1418 499
all 1419
all 1420
* 1210 5
s 1422
= 351 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 0
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 89
imp 1421 1437
imp 1438 89
imp 1439 89
imp 366 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1418 548
all 1449
all 1450
= 424 1423
imp 1452 89
all 1453
imp 1454 89
+ 1428 122
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1466 89
imp 366 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
v n11
= 59 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 381
all 1481
imp 1482 401
imp 1482 89
imp 1484 415
imp 1485 89
imp 1483 1486
imp 1487 89
imp 302 1488
imp 1358 1489
all 1490
all 1491
imp 1492 1379
imp 1493 89
imp 1494 89
imp 366 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 1202
all 1504
all 1505
imp 1475 1506
imp 963 1162
all 1508
all 1509
imp 1510 1039
imp 1511 89
imp 1512 89
imp 366 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
v n12
= 59 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 381
all 1527
imp 1528 401
imp 1528 89
imp 1530 415
imp 1531 89
imp 1529 1532
imp 1533 89
imp 302 1534
imp 1148 1535
all 1536
all 1537
imp 1538 1183
imp 1539 89
imp 1540 89
imp 366 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 1202
all 1550
all 1551
imp 1521 1552
all 1553
spec 1208 17 1229
spec 1554 51 1555
spec 1507 0 1556
imp 97 380
imp 586 1558
all 1559
imp 1560 89
imp 370 499
all 1562
all 1563
imp 1564 652
imp 1565 89
imp 1566 89
imp 366 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 370 548
all 1576
all 1577
imp 1578 437
imp 1579 89
imp 1580 89
imp 366 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 582 1558
all 1590
imp 1591 89
imp 1592 1475
imp 1589 1593
imp 485 1162
all 1595
all 1596
imp 1597 519
imp 1598 89
imp 1599 89
imp 366 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 643 1608
imp 1521 1609
all 1610
spec 1057 17 1229
spec 1611 0 1612
spec 1594 0 1613
spec 663 17 1229
mp 1575 1614 1615
= 17 51
= 51 17
= 1211 122
imp 1619 89
all 1620
imp 1621 89
= 51 1
imp 1623 89
imp 1223 1624
spec 199 51 1229
spec 1625 17 1626
mp 1622 1627 1229
= 1 122
refl 17
law 1630
subst 1629 17 51 1229 1631
mp 1618 1628 1632
intro 1633
= 681 0
imp 1635 89
all 1636
imp 1637 89
= 681 122
imp 1639 89
all 1640
imp 1641 89
spec 1559 17 1229
spec 92 17 1229
mp 1642 1643 1644
spec 97 17 1229
mp 1638 1645 1646
mp 1617 1634 1647
intro 1648
mp 1561 1616 1649
mp 1448 1557 1650
spec 1414 1 1651
spec 1398 5 1652
imp 868 548
all 1654
all 1655
+ 236 1
* 256 5
s 1658
= 1657 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 235
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1672 89
imp 1656 1673
imp 1674 89
imp 1675 89
imp 366 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
+ 51 5
= 1 1685
refl 351
law 1687
subst 1686 351 17 1229 1688
subst 1684 17 351 1689 1229
mp 1353 1653 1690
mp 1303 1229 1229
intro 1692
intro 1693
mp 1316 1691 1694
intro 1695
dne 1696
mp 1303 1310 1697
mp 1283 1299 1698
= 1297 17
= 1274 1
imp 1701 1294
spec 120 1297 1229
spec 1702 17 1703
+ 1 51
spec 15 1 1229
spec 14 51 1706
+ 5 51
= 1 1708
= 1708 1
+ 1 0
s 1711
+ 5 0
s 1713
= 1714 203
add0 1
law 1716
refl 1712
law 1718
subst 1715 1711 1 1717 1719
addS 1 0
law 1721
subst 1710 1712 203 1720 1722
refl 1705
law 1724
subst 1709 1705 203 1723 1725
= 1274 203
spec 3 1 1229
refl 1297
law 1729
subst 1727 2 1 1728 1730
subst 1701 203 1705 1726 1731
subst 1701 1705 351 1707 1732
subst 1701 351 17 1229 1733
mp 1700 1704 1734
mp 1279 1699 1735
mp 1018 1272 1736
mp 1018 1229 1737
intro 1738
gen 1739
mp 667 1235 1740
intro 1741
dne 1742
intro 1743
gen 1744
intro 1745
gen 1746
intro 1747
+ 486 481
= 179 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 1162
all 1754
all 1755
+ 480 233
s 1757
* 1758 5
s 1759
= 424 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 122
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1756 1774
imp 1775 89
imp 1776 89
imp 366 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 122 178
= 8 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 131 1791
imp 1792 89
imp 1785 1793
all 1794
imp 1204 1795
all 1796
+ 371 0
= 179 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 548
all 1803
all 1804
+ 235 0
s 1806
* 1807 5
s 1808
= 424 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 122
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
imp 1822 89
imp 1805 1823
imp 1824 89
imp 1825 89
imp 366 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
+ 17 0
= 8 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 118 1840
imp 1841 89
imp 1834 1842
all 1843
ind 1204
= 17 1
imp 1846 131
spec 120 5 1229
spec 1847 1 1848
= 179 486
imp 1850 89
all 1851
imp 1852 89
imp 1853 1162
all 1854
all 1855
* 481 5
s 1857
= 1657 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 235
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1856 1872
imp 1873 89
imp 1874 89
imp 366 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 424 1858
imp 1884 89
all 1885
imp 1886 89
+ 1863 122
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
imp 1856 1896
imp 1897 89
imp 1898 89
imp 366 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 1846
imp 1883 1908
= 179 535
imp 1910 89
all 1911
imp 1912 89
imp 1913 1489
all 1914
all 1915
* 1095 5
s 1917
= 234 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 137
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1916 1932
imp 1933 89
imp 1934 89
imp 366 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 424 1918
imp 1944 89
all 1945
imp 1946 89
+ 1923 122
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1955 89
imp 1916 1956
imp 1957 89
imp 1958 89
imp 366 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 114
imp 1943 1968
all 1969
imp 534 1535
all 1971
all 1972
imp 1973 618
imp 1974 89
imp 1975 89
imp 366 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1973 567
imp 1985 89
imp 1986 89
imp 366 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 114
imp 1984 1996
all 1997
all 1998
spec 634 122 1229
spec 1999 17 2000
spec 1970 5 2001
spec 1909 1 2002
mp 629 2003 1229
imp 868 1162
all 2005
all 2006
= 234 1659
imp 2008 89
all 2009
imp 2010 89
+ 1664 137
= 17 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2018 89
imp 2019 89
imp 2007 2020
imp 2021 89
imp 2022 89
imp 366 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
add0 17
law 2032
subst 2031 1835 17 2033 1229
mp 578 2004 2034
mp 114 1849 2035
mp 118 1229 2036
= 1 1713
spec 120 1 1229
spec 119 1713 2039
= 1 1835
add0 5
law 2042
refl 1713
law 2044
subst 2041 1713 5 2043 2045
= 1 17
refl 5
law 2048
subst 2047 5 1 2035 2049
subst 114 5 1713 2046 2050
mp 2038 2040 2051
mp 1839 2037 2052
intro 2053
intro 2054
gen 2055
mp 1844 1845 2056
+ 535 371
= 179 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1489
all 2063
all 2064
+ 371 235
s 2066
* 2067 5
s 2068
= 424 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 122
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2085 89
imp 366 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 963 1535
all 2097
all 2098
imp 2099 1039
imp 2100 89
imp 2101 89
imp 366 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
spec 1093 137 1229
spec 2113 145 2114
= 138 17
imp 2116 89
all 2117
imp 2118 89
+ 137 256
= 25 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
+ 137 122
= 8 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 916 2133
imp 2134 89
= 59 1166
imp 2136 89
all 2137
imp 2138 89
imp 2139 380
imp 375 2140
all 2141
imp 2142 89
+ 235 1
= 2144 5
imp 2145 89
all 2146
imp 2147 89
+ 235 233
= 8 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2142 204
imp 2143 114
imp 2158 89
imp 2157 2159
s 2058
= 179 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 1489
all 2166
all 2167
s 2067
* 2169 5
s 2170
= 234 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 137
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2184 89
imp 2168 2185
imp 2186 89
imp 2187 89
imp 366 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
+ 1149 486
= 179 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 1535
all 2202
all 2203
s 1144
* 2205 5
s 2206
= 234 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 137
= 17 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
imp 2220 89
imp 2204 2221
imp 2222 89
imp 2223 89
imp 366 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
s 2197
= 179 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 1535
all 2238
all 2239
s 2205
* 2241 5
s 2242
= 424 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 122
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
imp 2240 2257
imp 2258 89
imp 2259 89
imp 366 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
= 59 2066
imp 2269 89
all 2270
imp 2271 89
imp 2272 380
imp 490 2273
all 2274
imp 2275 1131
imp 2275 89
imp 2277 1133
imp 2278 89
imp 2276 2279
imp 2280 89
imp 2268 2281
imp 2232 2282
+ 1476 535
= 179 2284
imp 2285 89
all 2286
imp 2287 89
v n13
= 59 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 381
all 2294
imp 2295 401
imp 2295 89
imp 2297 415
imp 2298 89
imp 2296 2299
imp 2300 89
imp 302 2301
imp 2288 2302
all 2303
all 2304
* 2161 5
s 2306
= 234 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 137
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2305 2321
imp 2322 89
imp 2323 89
imp 366 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
s 2284
= 179 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 2302
all 2338
all 2339
s 2161
* 2341 5
s 2342
= 424 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 122
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2340 2357
imp 2358 89
imp 2359 89
imp 366 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 59 1144
imp 2369 89
all 2370
imp 2371 89
imp 2372 380
imp 539 2373
all 2374
imp 2375 1131
imp 2375 89
imp 2377 1133
imp 2378 89
imp 2376 2379
imp 2380 89
imp 2368 2381
imp 2332 2382
all 2383
v n14
= 59 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 381
all 2390
imp 2391 401
imp 2391 89
imp 2393 415
imp 2394 89
imp 2392 2395
imp 2396 89
imp 302 2397
imp 534 2398
all 2399
all 2400
imp 2401 618
imp 2402 89
imp 2403 89
imp 366 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 1099 2398
all 2413
all 2414
imp 2415 1119
imp 2416 89
imp 2417 89
imp 366 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 1153 587
all 2427
imp 2428 1131
imp 2428 89
imp 2430 1133
imp 2431 89
imp 2429 2432
imp 2433 89
imp 2426 2434
imp 2412 2435
all 2436
all 2437
spec 1142 235 1229
spec 2438 143 2439
spec 2384 1 2440
spec 2283 5 2441
mp 2094 2442 1229
imp 868 1535
all 2444
all 2445
imp 2446 1673
imp 2447 89
imp 2448 89
imp 366 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
+ 137 178
s 143
+ 235 256
= 2460 1
+ 17 137
+ 51 2462
+ 235 122
s 2464
= 1 2465
= 2465 1
+ 2462 51
+ 122 235
+ 2469 51
= 2470 1
+ 17 1362
+ 122 351
+ 51 123
= 2473 2474
+ 137 8
+ 5 138
= 2476 2477
all 2478
spec 34 17 1229
spec 2479 51 2480
spec 2475 137 2481
+ 137 51
+ 17 2483
+ 235 51
+ 122 2485
= 2486 123
+ 1 235
= 2144 2488
spec 15 137 1229
spec 2489 51 2490
refl 2484
law 2492
subst 2487 2483 1362 2491 2493
+ 2469 1
+ 122 2144
= 2495 2496
+ 137 5
+ 2498 1
= 2499 2476
all 2500
spec 23 17 1229
spec 2501 137 2502
spec 2497 51 2503
subst 2471 2484 2472 2494 2504
subst 2471 2472 2463 2482 2505
s 2462
= 1 2470
+ 2462 0
s 2509
+ 2469 0
s 2511
= 2512 203
add0 2462
law 2514
refl 2510
law 2516
subst 2513 2509 2462 2515 2517
addS 2462 0
law 2519
subst 2471 2510 2507 2518 2520
refl 2468
law 2522
subst 2508 2468 2507 2521 2523
= 2465 203
spec 2489 17 2490
refl 2459
law 2527
subst 2525 143 2462 2526 2528
subst 2467 2507 2468 2524 2529
subst 2467 2468 2463 2506 2530
subst 2466 2459 2463 2531 2528
+ 51 17
+ 137 2533
+ 235 1325
= 2535 1
+ 51 143
+ 51 2464
= 2538 351
refl 2537
law 2540
subst 2539 143 2462 2526 2541
+ 235 351
+ 51 2144
= 2543 2544
+ 480 8
+ 480 1
+ 5 2547
= 2546 2548
all 2549
spec 34 137 1229
spec 2550 51 2551
spec 2545 17 2552
subst 2536 2537 2463 2542 2553
= 2460 2144
= 256 1
+ 17 51
+ 1 122
= 123 2558
spec 15 17 1229
spec 2559 51 2560
+ 122 51
= 1 2562
= 2562 1
s 1835
+ 122 0
s 2566
= 2567 203
refl 2565
law 2569
subst 2568 1835 17 2033 2570
addS 17 0
law 2572
subst 2564 2565 178 2571 2573
refl 2557
law 2575
subst 2563 2557 178 2574 2576
subst 2556 2557 2533 2561 2577
refl 2458
law 2579
subst 2555 178 2533 2578 2580
subst 2461 2534 2463 2554 2581
subst 2461 2463 2459 2532 2582
subst 2457 2458 2459 2583 1229
mp 2196 2443 2584
mp 2158 1229 1229
intro 2586
intro 2587
mp 2160 2585 2588
intro 2589
dne 2590
mp 2143 2591 1229
subst 2047 5 1 2592 2049
= 8 2120
imp 2594 89
all 2595
imp 2596 89
mp 916 1229 1229
+ 2128 1
= 2599 2120
imp 2600 89
all 2601
imp 2602 89
+ 235 137
= 25 2604
imp 2605 89
all 2606
imp 2607 89
+ 2604 1
= 2609 5
imp 2610 89
all 2611
imp 2612 89
imp 2613 118
imp 2608 2614
spec 135 1 1229
spec 134 1195 2616
spec 2615 1786 2617
mp 2132 2618 1229
= 123 256
imp 2620 89
all 2621
imp 2622 89
= 138 137
imp 2624 89
all 2625
imp 2626 89
= 2144 235
imp 2628 89
all 2629
imp 2630 89
= 2609 836
imp 2632 89
all 2633
imp 2634 89
imp 916 2635
imp 2631 2636
= 2547 480
imp 2638 89
all 2639
imp 2640 89
+ 480 17
+ 2642 1
+ 480 5
= 2643 2644
imp 2645 89
all 2646
imp 2647 89
imp 118 2648
imp 2641 2649
all 2650
+ 371 1
= 2652 122
imp 2653 89
all 2654
imp 2655 89
+ 371 17
+ 2657 1
= 2658 145
imp 2659 89
all 2660
imp 2661 89
imp 118 2662
imp 2656 2663
all 2664
all 2665
spec 154 122 1229
spec 2666 122 2667
spec 2651 17 2668
spec 2637 178 2669
spec 102 122 1229
mp 2627 2670 2671
spec 112 17 1229
mp 2623 2672 2673
mp 2603 2619 2674
mp 2597 2598 2675
intro 2676
subst 2156 1 5 2593 2677
mp 2127 1229 2678
intro 2679
mp 2157 1229 1229
intro 2681
intro 2682
mp 2160 2585 2683
intro 2684
dne 2685
mp 2142 2686 1229
subst 2047 5 203 2687 2049
= 7 2120
imp 2689 89
all 2690
imp 2691 89
= 138 6
imp 2693 89
all 2694
imp 2695 89
= 2144 17
imp 2697 89
all 2698
imp 2699 89
imp 118 2148
imp 2700 2701
= 2547 17
imp 2703 89
all 2704
imp 2705 89
= 2547 5
imp 2707 89
all 2708
imp 2709 89
imp 118 2710
imp 2706 2711
all 2712
spec 135 122 1229
spec 2713 1 2714
spec 2702 203 2715
mp 916 2716 1229
spec 112 1 1229
mp 112 2717 2718
mp 2696 1229 2719
= 7 6
imp 2721 89
all 2722
imp 2723 89
imp 196 196
imp 1239 2725
= 424 17
imp 2727 89
all 2728
imp 2729 89
imp 118 1247
imp 2730 2731
all 2732
spec 135 203 1229
spec 2733 203 2734
spec 2726 1786 2735
= 203 203
= 6 1
imp 2738 196
spec 120 203 1229
spec 2739 203 2740
refl 203
law 2742
mp 2737 2741 2743
mp 2724 2736 2744
s 2128
+ 2746 1
= 2747 2120
imp 2748 89
all 2749
imp 2750 89
= 7 2746
imp 2752 89
all 2753
imp 2754 89
s 2604
= 179 2756
imp 2757 89
all 2758
imp 2759 89
+ 2756 1
= 2761 5
imp 2762 89
all 2763
imp 2764 89
imp 2765 196
imp 2760 2766
s 1195
spec 2733 2768 2734
spec 2767 1786 2769
spec 185 1 1229
spec 184 1195 2771
mp 2132 2772 1229
mp 2755 2770 2773
= 2768 1786
= 2746 1
imp 2776 2765
spec 120 2768 1229
spec 2777 1786 2778
+ 17 122
+ 51 2780
= 1 2120
= 2120 1
+ 122 2533
+ 137 1325
= 2785 1
+ 51 1195
+ 51 2128
= 2788 351
+ 1 137
= 138 2790
spec 15 122 1229
spec 2791 17 2792
refl 2787
law 2794
subst 2789 1195 2780 2793 2795
+ 137 351
+ 51 138
= 2797 2798
+ 235 8
+ 5 2144
= 2800 2801
all 2802
spec 34 122 1229
spec 2803 51 2804
spec 2799 17 2805
subst 2786 2787 2781 2796 2806
= 2120 138
refl 1786
law 2809
subst 2808 178 2533 2578 2810
subst 2783 2784 2781 2807 2811
subst 2782 1786 2781 2812 2810
+ 2780 51
+ 122 137
+ 2815 51
= 2816 1
+ 17 1325
spec 2475 122 2481
+ 17 2562
+ 122 2483
= 2821 123
spec 2791 51 2792
refl 2820
law 2824
subst 2822 2562 1325 2823 2825
+ 2815 1
+ 122 138
= 2827 2828
spec 2501 122 2502
spec 2829 51 2830
subst 2817 2820 2818 2826 2831
subst 2817 2818 2781 2819 2832
s 2780
= 1 2816
+ 2780 0
s 2836
+ 2815 0
s 2838
= 2839 203
add0 2780
law 2841
refl 2837
law 2843
subst 2840 2836 2780 2842 2844
addS 2780 0
law 2846
subst 2817 2837 2834 2845 2847
refl 2814
law 2849
subst 2835 2814 2834 2848 2850
= 2746 203
refl 2768
law 2853
subst 2852 1195 2780 2793 2854
subst 2776 2834 2814 2851 2855
subst 2776 2814 2781 2833 2856
subst 2776 2781 1786 2813 2857
mp 2775 2779 2858
mp 2751 2774 2859
mp 2692 2745 2860
mp 2692 2720 2861
intro 2862
subst 2156 203 5 2688 2863
mp 2127 1229 2864
intro 2865
mp 2143 2680 2866
intro 2867
dne 2868
intro 2869
mp 2132 1229 1229
intro 2871
intro 2872
mp 2134 1229 2873
intro 2874
dne 2875
mp 2132 2870 2876
intro 2877
intro 2598
intro 2879
mp 2134 1229 2880
intro 2881
dne 2882
mp 916 2878 2883
intro 2884
= 424 2207
imp 2886 89
all 2887
imp 2888 89
+ 2212 122
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 2204 2898
imp 2899 89
imp 2900 89
imp 366 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 8 2604
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2148 2914
imp 2915 89
imp 2909 2916
spec 2917 1 1229
mp 2094 2918 1229
mp 2135 2885 2919
mp 2127 1229 2920
intro 2921
gen 2922
mp 2096 2115 2923
intro 2924
dne 2925
intro 2926
gen 2927
intro 2928
gen 2929
mp 1797 2057 2930
intro 2931
gen 2932
gen 2933
gen 2934
mp 1209 1748 2935
intro 2936
+ 503 1
= 2938 1105
imp 2939 89
all 2940
imp 2941 89
+ 1110 233
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 1102 2951
imp 2952 89
imp 2953 89
imp 366 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
s 486
= 179 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 1162
all 2968
all 2969
s 481
* 2971 5
s 2972
= 234 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 137
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2970 2987
imp 2988 89
imp 2989 89
imp 366 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
= 424 2973
imp 2999 89
all 3000
imp 3001 89
+ 2978 122
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 2970 3011
imp 3012 89
imp 3013 89
imp 366 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 114
imp 2998 3023
s 535
= 179 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 1489
all 3030
all 3031
s 1095
* 3033 5
s 3034
= 234 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 137
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
imp 3048 89
imp 3032 3049
imp 3050 89
imp 3051 89
imp 366 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 424 3035
imp 3061 89
all 3062
imp 3063 89
+ 3040 122
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3064 3070
imp 3071 89
imp 3072 89
imp 3032 3073
imp 3074 89
imp 3075 89
imp 366 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 114
imp 3060 3085
all 3086
spec 1999 178 2000
spec 3087 1 3088
spec 3024 6 3089
mp 1130 3090 1229
imp 582 380
imp 639 3092
all 3093
= 1060 2973
imp 3095 89
all 3096
imp 3097 89
+ 2978 256
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3098 3104
imp 3105 89
imp 3106 89
imp 2970 3107
imp 3108 89
imp 3109 89
imp 366 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3094 3118
imp 1907 3119
imp 963 1489
all 3121
all 3122
imp 3123 1039
imp 3124 89
imp 3125 89
imp 366 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 485 1489
all 3135
all 3136
imp 3137 1073
imp 3138 89
imp 3139 89
imp 366 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 383 3148
imp 3134 3149
all 3150
spec 1088 122 1229
spec 3151 17 3152
spec 3120 5 3153
mp 629 3154 1229
mp 589 3155 1229
mp 2962 3091 3156
intro 3157
mp 1132 1229 3158
= 234 1105
imp 3160 89
all 3161
imp 3162 89
+ 1110 137
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 1102 3172
imp 3173 89
imp 3174 89
imp 366 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
spec 3024 5 3089
mp 1130 3184 1229
imp 3094 89
imp 3186 3022
imp 1907 3187
imp 3137 519
imp 3189 89
imp 3190 89
imp 366 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 403 3199
imp 3134 3200
all 3201
spec 1057 122 1229
spec 3202 17 3203
spec 3188 5 3204
mp 629 3205 1229
mp 591 3206 1229
mp 3183 3185 3207
intro 3208
mp 1134 3159 3209
intro 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 1143 2937 3217
intro 3218
imp 530 89
all 3220
imp 3221 89
imp 1092 3222
all 3223
imp 448 89
all 3225
imp 3226 89
ind 1092
spec 3225 0 1229
spec 663 1 1229
mp 663 3229 3230
intro 3231
mp 3227 3228 3232
imp 1130 89
all 3234
imp 3235 89
spec 3234 1 1229
imp 591 1130
imp 578 3238
spec 1611 5 1612
spec 3239 1 3240
mp 1050 3241 1229
mp 1053 3242 1229
mp 530 3237 3243
intro 3244
mp 3236 1229 3245
intro 3246
spec 3234 203 1229
= 1060 1105
imp 3249 89
all 3250
imp 3251 89
+ 1110 256
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
imp 3260 89
imp 1102 3261
imp 3262 89
imp 3263 89
imp 366 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 589 3272
imp 578 3273
imp 1597 1073
imp 3275 89
imp 3276 89
imp 366 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 641 3285
imp 1521 3286
all 3287
spec 1088 17 1229
spec 3288 5 3289
spec 3274 1 3290
mp 1050 3291 1229
mp 1052 3292 1229
mp 1084 3248 3293
intro 3294
mp 3236 1229 3295
intro 3296
mp 1053 3247 3297
intro 3298
dne 3299
mp 3236 1229 3300
intro 3301
gen 3302
mp 1091 1229 3303
intro 3304
dne 3305
intro 3306
gen 3307
mp 3224 3233 3308
gen 3309
mp 1094 3219 3310
intro 3311
+ 1103 1
= 3313 2973
imp 3314 89
all 3315
imp 3316 89
+ 2978 236
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3317 3323
imp 3324 89
imp 3325 89
imp 2970 3326
imp 3327 89
imp 3328 89
imp 366 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 7 761
imp 3338 89
all 3339
imp 3340 89
* 1 761
+ 3342 5
= 480 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 302
imp 2967 3351
all 3352
all 3353
imp 3354 89
imp 3325 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 883 302
imp 3029 3363
all 3364
all 3365
imp 3366 89
imp 3072 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 535 971
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 969 3380
imp 3381 89
imp 3382 302
imp 963 3383
all 3384
all 3385
imp 3386 89
imp 959 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
all 3395
all 3396
spec 994 5 1229
spec 3397 1 3398
spec 992 256 3399
spec 3375 178 3400
+ 2971 1
= 3402 3035
imp 3403 89
all 3404
imp 3405 89
+ 3040 481
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 3032 3415
imp 3416 89
imp 3417 89
imp 366 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
s 1149
= 179 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 1535
all 3432
all 3433
+ 3033 1
s 2963
* 3436 5
s 3437
= 3435 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 1095
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3434 3452
imp 3453 89
imp 3454 89
imp 366 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 375 380
imp 490 3464
all 3465
imp 3466 3325
imp 3466 89
= 1657 2973
imp 3469 89
all 3470
imp 3471 89
+ 2978 235
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3468 3480
imp 3481 89
imp 3467 3482
imp 3483 89
= 122 359
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 357 3489
imp 3490 89
= 235 295
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 293 3496
imp 3497 89
= 235 394
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 392 3503
imp 3504 89
imp 1482 3505
= 235 408
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 407 3511
imp 3512 89
imp 1484 3513
imp 3514 89
imp 3506 3515
imp 3516 89
imp 3498 3517
imp 3029 3518
all 3519
all 3520
= 122 3407
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3406 3526
imp 3527 89
imp 3528 89
imp 3521 3529
imp 3530 89
imp 3531 89
imp 3491 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
spec 3461 5 1229
spec 3535 1 1229
* 51 122
s 3540
= 351 3541
imp 3542 89
all 3543
imp 3544 89
* 1 3541
+ 3546 0
= 137 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3545 3552
imp 3553 89
= 351 481
imp 3555 89
all 3556
imp 3557 89
= 351 1095
imp 3559 89
all 3560
imp 3561 89
* 51 137
s 3563
= 7 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 5
= 235 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
* 51 17
s 3578
= 7 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 5
= 122 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
imp 3577 3592
imp 3562 3593
spec 3353 0 1229
spec 3594 0 3595
spec 455 235 1229
mp 3558 3596 3597
mp 3554 3598 1229
mp 366 1229 3599
= 5 371
imp 3601 89
* 386 235
s 3603
= 385 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 6
= 480 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
+ 386 1
= 3618 2963
imp 3619 89
all 3620
imp 3621 89
= 1060 3025
imp 3623 89
all 3624
imp 3625 89
* 1059 480
s 3627
= 7 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 5
= 371 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
* 1059 137
s 3642
= 7 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 5
= 235 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3641 3656
imp 3626 3657
imp 978 3350
imp 3431 3659
all 3660
spec 3661 6 1229
spec 3658 203 3662
= 1060 6
imp 3664 89
all 3665
imp 3666 89
imp 1247 3667
spec 185 6 1229
spec 3668 371 3669
mp 1853 3670 1229
mp 3622 3663 3671
imp 1155 3617
= 7 3604
imp 3674 89
all 3675
imp 3676 89
+ 3609 5
= 480 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 1157 3685
imp 3686 89
imp 3673 3687
= 424 535
imp 3689 89
all 3690
imp 3691 89
* 256 480
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 371 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 1480 587
all 3708
= 385 3628
imp 3710 89
all 3711
imp 3712 89
+ 3633 6
= 371 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3709 3721
imp 3709 89
imp 3723 3641
imp 3724 89
imp 3722 3725
imp 3726 89
imp 3707 3727
imp 3692 3728
= 179 1149
imp 3730 89
all 3731
imp 3732 89
* 386 371
s 3734
= 385 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 6
= 486 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
imp 1528 3748
= 7 3735
imp 3750 89
all 3751
imp 3752 89
+ 3740 5
= 486 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 1530 3761
imp 3762 89
imp 3749 3763
imp 3764 89
imp 978 3765
imp 3733 3766
all 3767
spec 3768 5 1229
spec 3729 1 3769
mp 1853 3770 1229
all 3661
s 1476
= 179 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 1011
all 3778
all 3779
= 424 3025
imp 3781 89
all 3782
imp 3783 89
imp 343 3707
imp 3784 3785
imp 3780 3786
s 1522
= 179 3788
imp 3789 89
all 3790
imp 3791 89
* 178 535
s 3793
= 7 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 5
= 1149 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3807 978
imp 3792 3808
all 3809
all 3810
imp 3350 978
imp 3431 3812
imp 3811 3813
all 3814
* 178 1149
s 3816
= 7 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 5
= 1476 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 1010
imp 868 3831
all 3832
all 3833
imp 883 1010
imp 1018 3835
imp 3834 3836
all 3837
all 3838
* 178 1476
s 3840
= 7 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 5
= 1522 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
= 1149 876
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 874 3859
imp 3860 89
imp 3854 3861
imp 868 3862
all 3863
all 3864
= 486 924
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 922 3870
imp 3871 89
imp 3872 3807
imp 1018 3873
imp 3865 3874
all 3875
all 3876
all 3877
* 178 1522
s 3879
= 7 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 5
= 2289 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 883
imp 868 3894
all 3895
all 3896
imp 1025 3830
imp 1018 3898
imp 3897 3899
all 3900
all 3901
all 3902
all 3903
= 2385 1003
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 1001 3909
imp 3910 89
imp 3911 883
imp 868 3912
all 3913
all 3914
= 1522 876
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 874 3920
imp 3921 89
imp 1025 3922
imp 1018 3923
imp 3915 3924
all 3925
all 3926
all 3927
all 3928
all 3929
spec 1034 235 1229
spec 3930 137 3931
spec 3904 122 3932
spec 3878 17 3933
spec 3839 1095 3934
spec 3815 5 3935
spec 3787 1 3936
mp 3772 3937 1229
mp 2967 3938 1229
mp 302 3939 1229
mp 3350 3771 3940
mp 3673 1229 1229
intro 3942
intro 3943
mp 3688 3941 3944
intro 3945
dne 3946
mp 1155 3947 1229
mp 3617 3672 3948
intro 3949
mp 1156 1229 3950
spec 3658 1 3662
mp 3622 3952 3671
mp 3686 1229 1229
intro 3954
intro 3955
mp 3688 3941 3956
intro 3957
dne 3958
mp 1157 3959 1229
mp 3685 3953 3960
intro 3961
mp 1158 3951 3962
intro 3963
intro 3964
= 25 486
imp 3966 89
all 3967
imp 3968 89
imp 1846 89
imp 3970 1247
imp 131 3971
spec 220 5 1229
spec 3972 371 3973
imp 1307 131
spec 695 5 1229
spec 3975 371 3976
mp 2967 3977 1229
mp 3969 3974 3978
mp 3602 3979 1229
mp 1853 3965 3980
mp 1161 1229 3981
intro 3982
imp 711 380
imp 1480 3984
all 3985
* 384 137
s 3987
= 3618 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 178
= 235 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
imp 3986 4001
imp 3986 89
= 179 3988
imp 4004 89
all 4005
imp 4006 89
+ 3993 17
= 235 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4003 4015
imp 4016 89
imp 4002 4017
imp 4018 89
subst 2047 5 371 1229 2049
imp 1153 380
imp 1480 4021
all 4022
s 3025
* 4024 137
s 4025
= 385 4026
imp 4027 89
all 4028
imp 4029 89
* 1 4026
+ 4031 6
= 235 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4030 4037
imp 4038 89
imp 4023 4039
imp 4023 89
= 7 4026
imp 4042 89
all 4043
imp 4044 89
+ 4031 5
= 235 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4041 4053
imp 4054 89
imp 4040 4055
imp 4056 89
* 2963 122
s 4058
= 7 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 5
= 137 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
+ 1095 1
= 4073 4059
imp 4074 89
all 4075
imp 4076 89
+ 4064 371
= 137 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
+ 2963 1
* 3025 137
s 4087
= 4086 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 486
= 235 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 7 4088
imp 4102 89
all 4103
imp 4104 89
+ 4093 5
= 235 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
= 371 1
imp 4113 4114
imp 4101 4115
* 3427 235
s 4117
= 179 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 17
= 480 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
= 7 4118
imp 4132 89
all 4133
imp 4134 89
+ 4123 5
= 480 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
imp 4143 114
imp 4131 4144
all 4145
= 179 3694
imp 4147 89
all 4148
imp 4149 89
+ 3699 17
= 371 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 3707 114
imp 4158 4159
all 4160
all 4161
= 486 324
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 322 4167
imp 4168 89
= 486 336
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 335 4174
imp 4175 89
imp 4176 114
imp 4169 4177
all 4178
all 4179
all 4180
spec 349 122 1229
spec 4181 17 4182
spec 4162 371 4183
spec 4146 480 4184
spec 4116 1 4185
* 2963 235
s 4187
= 4073 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 371
= 480 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 4086 2963
imp 4202 89
all 4203
imp 4204 89
+ 3025 1
= 4206 3025
imp 4207 89
all 4208
imp 4209 89
* 3025 480
s 4211
= 7 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 5
= 371 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
imp 4225 4113
imp 4210 4226
spec 3661 371 1229
spec 4227 480 4228
spec 102 1095 1229
mp 4205 4229 4230
mp 4201 4231 1229
mp 4085 4186 4232
= 179 801
imp 4234 89
all 4235
imp 4236 89
* 1 801
+ 4238 17
= 235 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4237 4244
imp 4245 89
subst 4246 5 371 1229 1229
mp 4072 4233 4247
subst 4057 480 1 4248 1229
subst 4019 371 5 4020 4249
mp 1161 1229 4250
intro 4251
mp 3602 3983 4252
intro 4253
dne 4254
intro 4255
intro 4256
gen 4257
gen 4258
mp 2970 1229 4259
mp 3325 4260 1229
intro 4261
mp 3328 3600 4262
intro 4263
mp 3331 3539 4264
intro 4265
mp 3537 3538 4266
intro 4267
intro 4268
intro 1229
mp 3467 1229 4270
mp 3466 1229 1229
intro 4272
dne 4273
intro 4274
mp 3481 4271 4275
intro 4276
mp 3484 4269 4277
intro 4278
mp 3354 1229 1229
intro 4280
intro 4281
mp 3356 1229 4282
intro 4283
dne 4284
mp 3354 4279 4285
intro 4286
mp 3325 1229 1229
intro 4288
intro 4289
mp 3356 1229 4290
intro 4291
dne 4292
mp 3325 4287 4293
intro 4294
mp 3357 4295 1229
mp 3463 1229 4296
intro 4297
gen 4298
mp 3359 1229 4299
intro 4300
dne 4301
mp 3426 1229 4302
intro 4303
gen 4304
mp 3362 3401 4305
intro 4306
dne 4307
intro 4308
mp 959 1229 1229
intro 4310
intro 4311
mp 1040 1229 4312
intro 4313
dne 4314
mp 959 4309 4315
intro 4316
mp 1038 1229 1229
intro 4318
intro 4319
mp 1040 1229 4320
intro 4321
dne 4322
mp 1038 4317 4323
intro 4324
mp 1041 1229 1229
intro 4326
intro 4327
mp 1043 1229 4328
intro 4329
dne 4330
mp 1041 4325 4331
intro 4332
mp 366 1229 1229
intro 4334
intro 4335
mp 1043 1229 4336
intro 4337
dne 4338
mp 366 4333 4339
intro 4340
mp 1044 4341 1229
mp 3337 1229 4342
intro 4343
gen 4344
mp 1046 1229 4345
intro 4346
dne 4347
mp 2962 1229 4348
intro 4349
gen 4350
mp 1049 1229 4351
intro 4352
dne 4353
intro 4354
intro 4355
gen 4356
gen 4357
gen 4358
mp 1089 3312 4359
intro 4360
imp 3480 89
imp 2970 4362
imp 4363 89
imp 4364 89
imp 366 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 3480 3355
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
spec 3375 17 3400
+ 481 1
= 4382 3035
imp 4383 89
all 4384
imp 4385 89
+ 3040 480
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4394 89
imp 3032 4395
imp 4396 89
imp 4397 89
imp 366 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
= 4073 3438
imp 4407 89
all 4408
imp 4409 89
+ 3443 371
= 17 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4410 4416
imp 4417 89
imp 4418 89
imp 3434 4419
imp 4420 89
imp 4421 89
imp 366 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
= 122 4387
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4386 4435
imp 4436 89
imp 4437 89
imp 3521 4438
imp 4439 89
imp 4440 89
imp 3491 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
spec 4428 5 1229
spec 4444 1 1229
mp 3480 4260 1229
intro 4449
mp 4364 3600 4450
intro 4451
mp 4367 4448 4452
intro 4453
mp 4446 4447 4454
intro 4455
intro 4456
mp 3467 1229 4275
mp 3481 4458 4270
intro 4459
mp 3484 4457 4460
intro 4461
mp 4374 1229 4282
intro 4463
dne 4464
mp 3354 4462 4465
intro 4466
mp 3480 1229 1229
intro 4468
intro 4469
mp 4374 1229 4470
intro 4471
dne 4472
mp 3480 4467 4473
intro 4474
mp 4375 4475 1229
mp 4430 1229 4476
intro 4477
gen 4478
mp 4377 1229 4479
intro 4480
dne 4481
mp 4406 1229 4482
intro 4483
gen 4484
mp 4380 4381 4485
intro 4486
dne 4487
intro 4488
mp 959 4489 4315
intro 4490
mp 1038 4491 4323
intro 4492
mp 1041 4493 4331
intro 4494
mp 366 4495 4339
intro 4496
mp 1044 4497 1229
mp 4373 1229 4498
intro 4499
gen 4500
mp 1046 1229 4501
intro 4502
dne 4503
mp 3183 1229 4504
intro 4505
gen 4506
mp 1049 1229 4507
intro 4508
dne 4509
intro 4510
intro 4511
gen 4512
gen 4513
gen 4514
mp 1058 4361 4515
intro 4516
* 256 371
s 4518
= 7 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 5
= 486 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 89
all 4533
imp 1010 89
all 4535
imp 4536 89
= 1149 295
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 293 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
all 4547
spec 478 480 1229
spec 4548 235 4549
spec 4537 5 4550
= 179 4519
imp 4552 89
all 4553
imp 4554 89
+ 4524 17
= 486 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
* 233 486
s 4564
= 7 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 5
= 535 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
= 179 764
imp 4579 89
all 4580
imp 4581 89
* 1 764
+ 4583 17
= 480 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
= 7 764
imp 4592 89
all 4593
imp 4594 89
+ 4583 5
= 480 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
* 233 480
s 4604
= 179 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 17
= 371 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
= 7 4605
imp 4619 89
all 4620
imp 4621 89
+ 4610 5
= 371 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 114
imp 4618 4631
* 236 371
s 4633
= 179 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 17
= 486 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
= 7 4634
imp 4648 89
all 4649
imp 4650 89
+ 4639 5
= 486 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
imp 4659 114
imp 4647 4660
all 4661
* 256 486
s 4663
= 179 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 17
= 535 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 535 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 114
imp 4677 4690
all 4691
all 4692
= 1149 324
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 322 4698
imp 4699 89
= 1149 336
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 335 4705
imp 4706 89
imp 4707 114
imp 4700 4708
all 4709
all 4710
all 4711
spec 349 235 1229
spec 4712 137 4713
spec 4693 17 4714
spec 4662 1 4715
spec 4632 5 4716
= 424 137
imp 4718 89
all 4719
imp 4720 89
= 234 235
imp 4722 89
all 4723
imp 4724 89
imp 4578 4630
imp 4725 4726
imp 963 3808
all 4728
spec 4729 17 1229
spec 4727 1 4730
mp 4721 4731 1229
mp 4532 4732 1229
mp 4603 4717 4733
mp 4591 4734 1229
subst 4578 1 5 4735 1229
mp 4563 1229 4736
intro 4737
gen 4738
mp 4534 4551 4739
intro 4740
dne 4741
intro 4742
intro 4743
intro 4744
gen 4745
gen 4746
gen 4747
gen 4748
gen 4749
gen 4750
gen 4751
mp 1035 4517 4752
intro 4753
imp 752 711
imp 672 4755
all 4756
+ 235 17
+ 4758 1
= 4759 5
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
imp 672 4767
imp 4768 89
imp 4769 89
all 4770
+ 480 122
+ 4772 1
= 4773 5
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 714 4778
imp 4779 89
imp 4780 89
imp 672 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
spec 724 123 1229
spec 4786 5 4787
imp 1010 302
imp 534 4789
all 4790
all 4791
imp 4792 89
imp 617 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 978 931
imp 963 4802
all 4803
all 4804
imp 4805 89
all 4806
= 8 235
imp 4808 89
all 4809
imp 4810 89
imp 4811 711
imp 672 4812
all 4813
imp 1010 931
imp 534 4815
all 4816
all 4817
imp 4818 89
all 4819
imp 4820 89
imp 2710 4821
imp 4814 4822
imp 672 4823
= 2652 5
imp 4825 89
all 4826
imp 4827 89
imp 3807 931
imp 868 4829
all 4830
all 4831
imp 4832 89
all 4833
imp 4834 89
imp 4828 4835
imp 714 4836
imp 672 4837
all 4838
+ 486 1
= 4840 5
imp 4841 89
all 4842
imp 4843 89
= 1476 876
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 874 4849
imp 4850 89
imp 4851 931
imp 868 4852
all 4853
all 4854
imp 4855 89
all 4856
imp 4857 89
imp 4844 4858
imp 714 4859
imp 672 4860
all 4861
all 4862
spec 944 137 1229
spec 4863 122 4864
spec 4839 17 4865
spec 4824 1 4866
mp 672 4867 1229
mp 4757 4868 1229
= 2144 4758
imp 4870 89
all 4871
imp 4872 89
= 2547 4772
imp 4874 89
all 4875
imp 4876 89
imp 4777 2710
imp 4877 4878
= 2652 17
imp 4880 89
all 4881
imp 4882 89
imp 118 4828
imp 4883 4884
all 4885
spec 135 137 1229
spec 4886 2498 4887
spec 4879 1 4888
= 2498 2498
spec 4871 5 1229
refl 2498
law 4892
mp 4890 4891 4893
intro 4894
mp 4873 4889 4895
mp 4763 4896 1229
mp 2148 4869 4897
imp 3807 302
imp 1853 4899
all 4900
all 4901
imp 4902 89
imp 1871 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
* 236 122
s 4912
= 234 4913
imp 4914 89
all 4915
imp 4916 89
* 1 4913
+ 4918 137
= 5 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4917 4924
imp 4925 89
= 137 3343
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 3341 4931
imp 4932 89
= 122 3343
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 3341 4938
imp 4939 89
imp 4933 4940
imp 534 4941
all 4942
all 4943
imp 4944 89
imp 4926 4945
imp 4946 89
imp 4947 89
all 4948
imp 4811 379
imp 672 4950
all 4951
= 8 480
imp 4953 89
all 4954
imp 4955 89
imp 4956 586
imp 672 4957
all 4958
* 481 137
s 4960
= 179 4961
imp 4962 89
all 4963
imp 4964 89
* 1 4961
+ 4966 17
= 5 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4965 4972
imp 4973 89
= 235 876
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 874 4979
imp 4980 89
imp 4981 890
imp 1853 4982
all 4983
all 4984
imp 4985 89
imp 4974 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 707 4991
imp 4959 4992
imp 854 4993
imp 707 582
imp 672 4995
all 4996
= 5 4584
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4582 5002
imp 5003 89
= 480 971
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 969 5009
imp 5010 89
= 122 971
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 969 5016
imp 5017 89
imp 5011 5018
imp 868 5019
all 5020
all 5021
imp 5022 89
imp 5004 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 752 5028
imp 4997 5029
imp 748 5030
all 5031
spec 906 1 1229
spec 905 5 5033
spec 5032 122 5034
spec 4994 17 5035
mp 668 5036 1229
mp 4952 5037 1229
= 4773 17
imp 5039 89
all 5040
imp 5041 89
= 123 4772
imp 5043 89
all 5044
imp 5045 89
+ 371 137
= 138 5047
imp 5048 89
all 5049
imp 5050 89
+ 5047 1
= 5052 5
imp 5053 89
all 5054
imp 5055 89
imp 5056 916
imp 5051 5057
all 2702
spec 135 17 1229
spec 5059 4758 5060
spec 5058 5 5061
+ 17 235
= 5063 4758
spec 5044 235 1229
spec 2559 235 2560
mp 5064 5065 5066
intro 5067
mp 5046 5062 5068
mp 5042 5069 1229
mp 127 5038 5070
= 4382 1918
imp 5072 89
all 5073
imp 5074 89
+ 1923 480
= 17 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5075 5081
imp 5082 89
imp 3830 302
imp 1913 5084
all 5085
all 5086
imp 5087 89
imp 5083 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
spec 5094 1 1229
imp 1010 4940
imp 534 5098
all 5099
all 5100
imp 5101 89
imp 4926 5102
imp 5103 89
spec 4906 17 1229
mp 4926 1229 1229
= 424 486
imp 5107 89
all 5108
imp 5109 89
= 235 3700
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 3698 5115
imp 5116 89
= 137 3700
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 3698 5122
imp 5123 89
imp 5117 5124
imp 5110 5125
= 235 971
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 969 5131
imp 5132 89
imp 5011 5133
imp 1913 5134
all 5135
spec 5136 5 1229
spec 5126 1 5137
mp 534 5138 1229
* 256 535
s 5140
= 7 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 5
= 1149 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
imp 5154 5117
imp 5110 5155
imp 3830 5011
imp 1913 5157
all 5158
spec 5159 5 1229
spec 5156 1 5160
mp 534 5161 1229
mp 1010 5162 1229
mp 4933 5139 5163
intro 5164
intro 5165
gen 5166
gen 5167
mp 5101 5106 5168
intro 5169
mp 5104 5105 5170
intro 5171
mp 4908 5097 5172
intro 5173
intro 5174
mp 4944 1229 1229
intro 5176
intro 5177
mp 4946 1229 5178
intro 5179
dne 5180
mp 4944 5175 5181
intro 5182
intro 5106
intro 5184
mp 4946 1229 5185
intro 5186
dne 5187
mp 4926 5183 5188
intro 5189
mp 4947 5190 1229
mp 5096 1229 5191
intro 5192
gen 5193
mp 4949 5071 5194
intro 5195
dne 5196
mp 4911 1229 5197
intro 5198
gen 5199
mp 4807 4898 5200
intro 5201
dne 5202
intro 5203
mp 4763 1229 1229
intro 5205
intro 5206
mp 4765 1229 5207
intro 5208
dne 5209
mp 4763 5204 5210
intro 5211
mp 4757 1229 1229
intro 5213
intro 5214
mp 4765 1229 5215
intro 5216
dne 5217
mp 4757 5212 5218
intro 5219
mp 4766 1229 1229
intro 5221
intro 5222
mp 4768 1229 5223
intro 5224
dne 5225
mp 4766 5220 5226
intro 5227
mp 672 1229 1229
intro 5229
intro 5230
mp 4768 1229 5231
intro 5232
dne 5233
mp 672 5228 5234
intro 5235
mp 4769 5236 1229
mp 4801 1229 5237
intro 5238
gen 5239
mp 4771 4788 5240
intro 5241
dne 5242
gen 5243
gen 5244
gen 5245
gen 5246
mp 995 4754 5247
intro 5248
= 179 137
imp 5250 89
all 5251
imp 5252 89
imp 978 4940
imp 5253 5254
all 5255
all 5256
imp 5257 89
all 5258
imp 5259 89
imp 707 5260
all 5261
= 25 17
imp 5263 89
all 5264
imp 5265 89
spec 5261 5 1229
spec 102 5 1229
mp 5266 5267 5268
intro 5269
= 179 233
imp 5271 89
all 5272
imp 5273 89
imp 5274 5254
all 5275
all 5276
imp 5277 89
all 5278
imp 5279 89
imp 799 5280
imp 5261 5281
all 5282
imp 370 932
all 5284
all 5285
imp 5286 89
all 5287
imp 5288 89
imp 1314 5289
ind 5261
= 0 295
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 293 5296
imp 5297 89
imp 3350 5298
imp 370 5299
all 5300
all 5301
spec 5287 0 1229
= 179 17
imp 5304 89
all 5305
imp 5306 89
spec 191 5 1229
= 424 0
imp 5309 89
all 5310
imp 5311 89
imp 107 1247
imp 5312 5313
spec 1260 0 1261
spec 5314 5 5315
mp 370 5316 1229
spec 107 5 1229
mp 1314 5317 5318
mp 5307 5308 5319
intro 5320
dne 5321
intro 5322
intro 5323
gen 5324
gen 5325
mp 5302 5303 5326
intro 5327
intro 5328
mp 5290 5291 5329
mp 707 1229 1229
= 179 236
imp 5332 89
all 5333
imp 5334 89
imp 1010 890
imp 5335 5336
all 5337
all 5338
imp 5339 89
all 5340
imp 5341 89
imp 3707 89
all 5343
imp 978 89
all 5345
imp 5346 89
= 535 295
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 293 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
all 5357
spec 478 235 1229
spec 5358 137 5359
spec 5347 5 5360
imp 3807 5018
imp 485 5362
all 5363
all 5364
imp 5365 89
all 5366
imp 5367 89
* 233 235
s 5369
= 179 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 17
= 5 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5133 5018
imp 963 5384
all 5385
all 5386
imp 5387 89
imp 5383 5388
imp 5389 89
imp 5390 89
all 5391
= 351 235
imp 5393 89
all 5394
imp 5395 89
imp 4811 639
imp 672 5397
all 5398
* 236 480
s 5400
= 179 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 17
= 5 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
= 480 1003
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 1001 5419
imp 5420 89
= 122 1003
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 1001 5426
imp 5427 89
imp 5421 5428
imp 534 5429
all 5430
all 5431
imp 5432 89
imp 5414 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 4811 5438
imp 5399 5439
imp 5396 5440
= 351 480
imp 5442 89
all 5443
imp 5444 89
imp 707 375
imp 672 5446
all 5447
= 5 4556
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 4555 5453
imp 5454 89
= 371 3800
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 3798 5460
imp 5461 89
= 122 3800
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 3798 5467
imp 5468 89
imp 5462 5469
imp 868 5470
all 5471
all 5472
imp 5473 89
imp 5455 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 4956 5479
imp 5448 5480
imp 5445 5481
all 5482
= 486 876
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 874 5488
imp 5489 89
imp 5490 890
imp 868 5491
all 5492
all 5493
imp 5494 89
imp 864 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 707 5500
imp 857 5501
imp 854 5502
all 5503
all 5504
spec 906 5 1229
spec 5505 122 5506
spec 5483 17 5507
spec 5441 1 5508
mp 748 5509 1229
= 8 371
imp 5511 89
all 5512
imp 5513 89
imp 5514 639
imp 672 5515
spec 5516 1 1229
mp 672 5517 1229
= 138 480
imp 5519 89
all 5520
imp 5521 89
= 25 235
imp 5523 89
all 5524
imp 5525 89
imp 2148 118
imp 5526 5527
spec 134 122 2616
spec 5528 235 5529
mp 752 5530 1229
mp 5522 5531 1229
mp 4956 5518 5532
intro 5533
intro 5534
gen 5535
mp 755 5510 5536
= 2652 137
imp 5538 89
all 5539
imp 5540 89
imp 4844 118
imp 3969 5542
spec 134 480 2616
spec 5543 122 5544
* 233 371
s 5546
= 7 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5
= 486 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
= 8 486
imp 5561 89
all 5562
imp 5563 89
imp 5560 5564
= 8 535
imp 5566 89
all 5567
imp 5568 89
imp 1010 5569
all 5570
= 8 1149
imp 5572 89
all 5573
imp 5574 89
imp 4544 5575
all 5576
all 5577
spec 911 480 1229
spec 5578 235 5579
spec 5571 17 5580
spec 5565 1 5581
mp 3707 5582 1229
mp 5514 5545 5583
mp 5541 5584 1229
mp 752 5537 5585
imp 3830 5428
imp 1099 5587
all 5588
all 5589
imp 5590 89
all 5591
imp 5592 89
spec 5591 1 1229
= 5 235
imp 5595 89
= 424 371
imp 5597 89
all 5598
imp 5599 89
= 480 4682
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 4681 5605
imp 5606 89
= 137 4682
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 4681 5612
imp 5613 89
imp 5607 5614
imp 5600 5615
= 235 3800
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 3798 5621
imp 5622 89
imp 5462 5623
imp 1853 5624
all 5625
spec 5626 5 1229
spec 5616 1 5627
mp 963 5628 1229
* 256 1149
s 5630
= 7 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 5
= 1476 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
imp 5644 5607
imp 5600 5645
imp 3854 5462
imp 1853 5647
all 5648
spec 5649 5 1229
spec 5646 1 5650
mp 963 5651 1229
mp 3807 5652 1229
mp 5133 5629 5653
intro 5654
= 25 480
imp 5656 89
all 5657
imp 5658 89
spec 3972 235 3973
spec 3975 235 3976
mp 485 5661 1229
mp 5659 5660 5662
mp 5596 5663 1229
mp 963 5655 5664
mp 5018 1229 5665
intro 5666
* 6 486
s 5668
= 179 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 17
= 137 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
subst 2047 5 235 1229 2049
* 481 535
s 5684
= 7 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 5
= 1149 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
* 1095 486
s 5699
= 7 5700
imp 5701 89
all 5702
imp 5703 89
* 1 5700
+ 5705 5
= 137 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5704 5711
imp 5712 89
= 234 5685
imp 5714 89
all 5715
imp 5716 89
+ 5690 137
= 1149 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5717 5723
imp 5724 89
* 1095 1149
s 5726
= 1657 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 235
= 1476 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
= 7 5727
imp 5741 89
all 5742
imp 5743 89
+ 5732 5
= 1476 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
= 137 1
imp 5752 5753
imp 5740 5754
* 2963 1476
s 5756
= 179 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 17
= 1522 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
= 7 5757
imp 5771 89
all 5772
imp 5773 89
+ 5762 5
= 1522 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 114
imp 5770 5783
all 5784
* 256 1522
s 5786
= 179 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 17
= 2289 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
= 7 5787
imp 5801 89
all 5802
imp 5803 89
+ 5792 5
= 2289 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 114
imp 5800 5813
all 5814
all 5815
= 2385 324
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 322 5821
imp 5822 89
= 2385 336
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 335 5828
imp 5829 89
imp 5830 114
imp 5823 5831
all 5832
all 5833
all 5834
spec 349 535 1229
spec 5835 486 5836
spec 5816 235 5837
spec 5785 122 5838
spec 5755 1 5839
mp 5725 5840 1229
mp 5698 5841 1229
subst 5713 122 1 5842 1229
intro 5843
* 6 1149
s 5845
= 179 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 17
= 1476 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
= 1 480
refl 235
law 5861
subst 5860 235 5 5683 5862
subst 5859 5 235 5863 1229
mp 5698 5844 5864
subst 5682 235 5 5683 5865
mp 5018 1229 5866
intro 5867
mp 5596 5667 5868
intro 5869
dne 5870
intro 5871
intro 5872
gen 5873
gen 5874
mp 5365 5594 5875
intro 5876
intro 5877
mp 5387 1229 1229
intro 5879
intro 5880
mp 5389 1229 5881
intro 5882
dne 5883
mp 5387 5878 5884
intro 5885
mp 5383 1229 1229
intro 5887
intro 5888
mp 5389 1229 5889
intro 5890
dne 5891
mp 5383 5886 5892
intro 5893
mp 5390 5894 1229
mp 5593 1229 5895
intro 5896
gen 5897
mp 5392 5586 5898
intro 5899
dne 5900
mp 5368 1229 5901
intro 5902
gen 5903
mp 5344 5361 5904
intro 5905
dne 5906
mp 5342 1229 5907
intro 5908
gen 5909
mp 5259 5331 5910
intro 5911
dne 5912
intro 5913
= 25 178
imp 5915 89
all 5916
imp 5917 89
imp 196 118
imp 5918 5919
spec 134 203 2616
spec 5920 17 5921
mp 112 5922 2718
mp 799 5923 1229
mp 707 5914 5924
intro 5925
intro 5926
gen 5927
mp 5283 5330 5928
mp 5262 5270 5929
intro 5930
intro 5931
intro 5932
gen 5933
gen 5934
gen 5935
gen 5936
mp 945 5249 5937
intro 5938
mp 299 1229 1229
intro 5940
intro 5941
mp 301 1229 5942
intro 5943
dne 5944
+ 5 294
= 5946 137
spec 5524 294 1229
* 5 318
+ 17 5949
= 5950 1
= 1 235
refl 137
law 5953
subst 5952 137 295 1229 5954
= 25 42
spec 15 5 1229
spec 5956 294 5957
subst 5951 295 137 5955 5958
mp 5947 5948 5959
intro 5960
mp 5526 1229 5961
intro 5962
gen 5963
mp 298 5945 5964
intro 5965
dne 5966
intro 5967
gen 5968
gen 5969
gen 5970
gen 5971
mp 912 5939 5972
intro 5973
= 7 137
imp 5975 89
all 5976
imp 5977 89
* 6 235
s 5979
* 5980 1
* 5370 17
s 5982
= 5981 5983
imp 5984 89
all 5985
imp 5986 89
imp 5978 5987
all 5988
imp 5989 89
all 5990
imp 214 582
imp 672 5992
all 5993
* 6 480
s 5995
* 5996 1
* 3694 17
s 5998
= 5997 5999
imp 6000 89
all 6001
imp 6002 89
imp 799 6003
all 6004
imp 6005 89
all 6006
imp 6007 89
imp 5994 6008
imp 748 6009
spec 816 17 1229
spec 6010 5 6011
mp 854 6012 1229
mp 857 6013 1229
= 424 5370
imp 6015 89
all 6016
imp 6017 89
+ 5375 122
= 5 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 978 5018
imp 963 6027
all 6028
all 6029
imp 6030 89
imp 6026 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
* 318 5
s 6037
* 317 235
+ 6039 17
* 6038 6040
+ 235 6041
= 6042 324
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 322 6047
imp 6048 89
* 5401 122
s 6050
* 5400 371
+ 6052 137
* 6051 6053
+ 371 6054
= 6055 876
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 874 6060
imp 6061 89
imp 883 6062
imp 868 6063
all 6064
all 6065
imp 6066 89
imp 6049 6067
imp 6068 89
s 303
* 288 137
+ 6071 5
* 6070 6072
+ 137 6073
spec 6034 6074 1229
= 25 317
imp 6076 89
all 6077
imp 6078 89
spec 1308 288 1309
= 138 317
imp 6081 89
all 6082
imp 6083 89
= 25 137
imp 6085 89
all 6086
imp 6087 89
= 123 235
imp 6089 89
all 6090
imp 6091 89
imp 2148 131
imp 6092 6093
imp 118 916
imp 2119 6095
all 6096
spec 135 5 1229
spec 6097 122 6098
spec 6094 288 6099
mp 6088 6100 1229
+ 3563 1
= 6102 317
imp 6103 89
all 6104
imp 6105 89
= 138 3563
imp 6107 89
all 6108
imp 6109 89
* 51 235
= 2144 6111
imp 6112 89
all 6113
imp 6114 89
+ 6111 1
= 6116 5
imp 6117 89
all 6118
imp 6119 89
imp 6120 2148
imp 6115 6121
spec 2713 3540 2714
spec 6122 288 6123
= 122 3540
imp 5753 2148
spec 120 122 1229
spec 6126 3540 6127
= 1 3563
spec 56 122 1229
refl 3540
law 6131
subst 6129 3540 122 6130 6132
mp 6125 6128 6133
mp 6110 6124 6134
= 351 256
imp 6136 89
all 6137
imp 6138 89
= 351 233
imp 6140 89
all 6141
imp 6142 89
= 6116 241
imp 6144 89
all 6145
imp 6146 89
imp 2148 6147
imp 6143 6148
= 351 236
imp 6150 89
all 6151
imp 6152 89
+ 3578 1
= 6154 552
imp 6155 89
all 6156
imp 6157 89
imp 118 6158
imp 6153 6159
all 6160
= 6154 158
imp 6162 89
all 6163
imp 6164 89
imp 118 6165
imp 854 6166
all 6167
all 6168
spec 167 51 1229
spec 6169 178 6170
spec 6161 122 6171
spec 6149 122 6172
spec 455 17 1229
mp 6139 6173 6174
mp 2627 6175 2671
mp 6106 6135 6176
mp 6084 6101 6177
mp 6079 6080 6178
mp 322 1229 6179
* 1 6072
+ 6181 137
* 6182 289
+ 6183 5
= 6074 6184
spec 6044 6182 1229
s 831
* 6187 6040
+ 235 6188
* 1 6040
+ 6190 235
* 6191 318
+ 6192 17
= 6189 6193
* 5370 1
s 6195
* 5369 480
+ 6197 5
* 6196 6198
+ 480 6199
* 1 6198
+ 6201 480
* 6202 5370
+ 6203 5
= 6200 6204
all 6205
* 5401 1
s 6207
* 5400 17
+ 6209 5
* 6208 6210
+ 17 6211
* 1 6210
+ 6213 17
* 6214 5401
+ 6215 5
= 6212 6216
all 6217
all 6218
spec 829 288 1229
spec 6219 137 6220
spec 6206 5 6221
spec 6194 1 6222
mp 6185 6186 6223
intro 6224
mp 6046 6180 6225
intro 6226
mp 6049 1229 6227
* 870 1
= 6229 6054
imp 6230 89
all 6231
imp 6232 89
* 4519 1
= 6234 5
imp 6235 89
all 6236
imp 6237 89
+ 486 5
= 6239 4556
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 4555 6244
imp 6245 89
imp 6238 6246
imp 4563 6247
+ 6197 122
* 5983 6249
= 179 4565
imp 6251 89
all 6252
imp 6253 89
+ 4570 17
= 535 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
* 4565 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
+ 535 5
= 6268 6255
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6254 6273
imp 6274 89
imp 6267 6275
imp 6262 6276
all 6277
= 179 5141
imp 6279 89
all 6280
imp 6281 89
+ 5146 17
= 1149 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
* 5141 1
= 6291 5
imp 6292 89
all 6293
imp 6294 89
+ 1149 5
= 6296 6283
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6282 6301
imp 6302 89
imp 6295 6303
imp 6290 6304
all 6305
all 6306
= 1476 324
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 322 6312
imp 6313 89
+ 1476 5
= 6315 324
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 322 6320
imp 6321 89
imp 835 6322
imp 6314 6323
all 6324
all 6325
all 6326
spec 849 480 1229
spec 6327 235 6328
spec 6307 5 6329
spec 6278 1 6330
spec 6248 6250 6331
mp 883 6332 1229
= 6229 6051
imp 6334 89
all 6335
imp 6336 89
* 481 371
s 6338
* 6339 137
s 6340
= 6234 6341
imp 6342 89
all 6343
imp 6344 89
* 6341 5
= 6234 6346
imp 6347 89
all 6348
imp 6349 89
imp 6345 6350
= 6263 17
imp 6352 89
all 6353
imp 6354 89
= 6263 69
imp 6356 89
all 6357
imp 6358 89
imp 6355 6359
all 6360
spec 692 5980 1229
spec 6361 5983 6362
spec 6351 6249 6363
= 7 480
imp 6365 89
all 6366
imp 6367 89
* 6 371
s 6369
* 6370 1
= 6371 6341
imp 6372 89
all 6373
imp 6374 89
imp 6368 6375
spec 6376 5 1229
mp 868 6377 1229
mp 6337 6364 6378
mp 6233 6333 6379
intro 6380
intro 6381
gen 6382
gen 6383
mp 6066 6228 6384
intro 6385
mp 6069 6075 6386
intro 6387
mp 6036 1229 6388
intro 6389
gen 6390
mp 5991 6014 6391
intro 6392
dne 6393
intro 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
gen 6400
mp 907 5974 6401
intro 6402
mp 322 1229 1229
intro 6404
intro 6405
mp 330 1229 6406
intro 6407
dne 6408
mp 322 1229 6409
mp 328 1229 1229
intro 6411
intro 6412
mp 330 1229 6413
intro 6414
dne 6415
= 2642 6019
imp 6417 89
all 6418
imp 6419 89
= 6195 17
imp 6421 89
all 6422
+ 371 122
+ 5406 137
= 6424 6425
imp 6426 89
all 6427
imp 6428 89
* 8 5370
+ 6430 122
= 2642 6431
spec 6427 8 1229
* 18 5401
+ 6434 137
= 2558 6435
* 5 5370
+ 6437 122
= 1 371
refl 480
law 6440
subst 6439 480 6438 1229 6441
* 17 5401
+ 6443 137
+ 6444 1
= 6445 6435
* 5401 5
= 1 6447
refl 6195
law 6449
subst 6448 6195 17 1229 6450
subst 1629 17 6195 6451 1631
+ 6444 6447
= 6453 1
* 137 235
* 1 6455
* 1 235
* 5 6455
* 5 235
+ 6459 122
+ 6458 6460
+ 5 6461
+ 6457 6462
+ 6456 6463
+ 1 6464
= 1 6435
= 6435 1
+ 6458 6459
+ 5 6468
+ 6457 6469
+ 6456 6470
+ 1 6471
+ 6472 122
* 235 480
* 5 6474
* 5 480
* 17 6474
* 17 480
+ 6477 6478
+ 17 6479
+ 6476 6480
+ 6475 6481
+ 5 6482
+ 6483 137
= 6484 1
+ 6471 122
+ 1 6486
+ 6482 137
+ 5 6488
= 6489 8
= 6488 1
+ 6470 122
+ 6456 6492
+ 6481 137
+ 6475 6494
+ 6475 1
= 6495 6496
= 6494 1
+ 6469 122
+ 6457 6499
+ 6480 137
+ 6476 6501
+ 6476 1
= 6502 6503
= 6501 1
+ 6468 122
+ 5 6506
+ 6479 137
+ 17 6508
= 6509 25
+ 6479 1
+ 6478 1
+ 6477 6512
= 6511 6513
* 480 371
* 122 6515
+ 6516 5
+ 6517 1
+ 6516 8
= 6518 6519
all 6520
spec 23 6458 1229
spec 6521 6459 6522
spec 6514 122 6523
refl 6507
law 6525
subst 6510 6506 6461 6524 6526
+ 6480 1
+ 17 6511
= 6528 6529
+ 122 8
= 169 6531
all 6532
spec 23 5 1229
spec 6533 6468 6534
spec 6530 122 6535
subst 6505 6507 6462 6527 6536
refl 6500
law 6538
subst 6504 6499 6462 6537 6539
+ 6481 1
+ 6476 6528
= 6541 6542
* 17 371
+ 6544 5
+ 6545 1
+ 6544 8
= 6546 6547
all 6548
spec 23 6457 1229
spec 6549 6469 6550
spec 6543 122 6551
subst 6498 6500 6463 6540 6552
refl 6493
law 6554
subst 6497 6492 6463 6553 6555
+ 6482 1
+ 6475 6541
= 6557 6558
* 17 6515
+ 6560 5
+ 6561 1
+ 6560 8
= 6562 6563
all 6564
spec 23 6456 1229
spec 6565 6470 6566
spec 6559 122 6567
subst 6491 6493 6464 6556 6568
refl 6487
law 6570
subst 6490 6486 6464 6569 6571
+ 6483 1
+ 5 6557
= 6573 6574
spec 23 1 1229
spec 22 6471 6576
spec 6575 122 6577
subst 6485 6487 6465 6572 6578
= 6435 2790
= 6434 1
+ 6455 235
+ 51 6582
* 13 6583
+ 5 17
+ 6474 480
+ 51 6586
* 6585 6587
= 6588 1
+ 6456 6457
+ 1 6590
+ 6591 6469
+ 6475 6476
+ 5 6593
+ 6594 6480
= 6595 1
+ 6590 6469
+ 1 6597
+ 6593 6480
+ 5 6599
= 6600 8
+ 6593 1
+ 6475 6503
= 6602 6603
spec 6565 6457 6566
spec 6604 6469 6605
refl 6598
law 6607
subst 6601 6597 6471 6606 6608
+ 6594 1
+ 5 6602
= 6610 6611
spec 22 6590 6576
spec 6612 6469 6613
subst 6596 6598 6472 6609 6614
* 1 6583
* 5 6583
+ 6616 6617
* 5 6587
* 17 6587
+ 6619 6620
= 6621 1
+ 6591 6617
+ 6594 6620
= 6624 6610
= 6620 1
* 5 51
* 5 6582
+ 6627 6628
* 17 51
* 17 6586
+ 6630 6631
= 6632 1
+ 5 6628
+ 17 6631
= 6635 25
+ 6474 1
* 17 6637
+ 6477 70
= 6638 6639
* 122 8
+ 158 681
= 6641 6642
all 6643
spec 74 5 1229
spec 6644 6455 6645
spec 6640 235 6646
refl 6634
law 6648
subst 6636 6628 6468 6647 6649
+ 1 6631
= 6632 6651
spec 53 5 1229
refl 6629
law 6654
subst 6652 6627 5 6653 6655
subst 6633 6634 6469 6650 6656
* 17 351
+ 6630 70
= 6658 6659
spec 6644 51 6645
spec 6660 6582 6661
subst 6626 6629 6469 6657 6662
refl 6623
law 6664
subst 6625 6617 6469 6663 6665
+ 1 6620
= 6621 6667
= 6619 1
* 1 6582
+ 52 6670
* 5 6586
+ 6627 6672
= 6673 1
+ 1 6670
+ 5 6672
= 6676 8
* 5 6637
+ 6475 59
= 6678 6679
spec 74 1 1229
spec 73 6455 6681
spec 6680 235 6682
refl 6675
law 6684
subst 6677 6670 6590 6683 6685
+ 1 6672
= 6673 6687
spec 53 1 1229
refl 6671
law 6690
subst 6688 52 1 6689 6691
subst 6674 6675 6591 6686 6692
* 5 351
+ 6627 59
= 6694 6695
spec 73 51 6681
spec 6696 6582 6697
subst 6669 6671 6591 6693 6698
refl 6618
law 6700
subst 6668 6616 6591 6699 6701
subst 6622 6623 6592 6666 6702
* 6585 1
+ 59 70
= 6704 6705
spec 80 1 1229
spec 79 5 6707
spec 6706 6583 6708
subst 6589 6618 6592 6703 6709
subst 6589 6592 6472 6615 6710
* 13 5370
* 6585 5401
= 6713 6704
= 5401 1
+ 6582 51
+ 6586 51
= 6717 1
+ 6455 1317
+ 6474 351
+ 51 6637
= 6720 6721
+ 6515 8
+ 6515 1
+ 5 6724
= 6723 6725
all 6726
spec 34 6455 1229
spec 6727 51 6728
spec 6722 235 6729
+ 6455 2485
+ 480 51
+ 6474 6732
= 6733 6637
+ 1 480
= 2547 6735
spec 15 235 1229
spec 6736 51 6737
refl 6731
law 6739
subst 6734 2485 1317 6738 6740
+ 6586 1
+ 6474 2547
= 6742 6743
+ 6515 5
+ 6745 1
= 6746 6723
all 6747
spec 23 6455 1229
spec 6748 235 6749
spec 6744 51 6750
subst 6718 6731 6719 6741 6751
subst 6718 6719 6583 6730 6752
s 6582
= 1 6717
+ 6582 0
s 6756
+ 6586 0
s 6758
= 6759 203
add0 6582
law 6761
refl 6757
law 6763
subst 6760 6756 6582 6762 6764
addS 6582 0
law 6766
subst 6718 6757 6754 6765 6767
refl 6716
law 6769
subst 6755 6716 6754 6768 6770
= 5401 203
= 5400 1
* 1362 235
* 1317 480
= 6775 1
+ 235 6455
spec 6736 6455 6737
+ 6111 6455
* 51 480
+ 6780 6474
+ 1 6474
= 6781 6782
spec 56 235 1229
refl 6779
law 6785
subst 6783 6111 235 6784 6786
* 1317 1
* 235 1
+ 55 6789
= 6788 6790
* 1685 1
+ 55 59
= 6792 6793
all 6794
spec 80 51 1229
spec 6795 137 6796
spec 6791 235 6797
subst 6776 6779 6777 6787 6798
subst 6776 6777 6582 6778 6799
* 1 480
= 5400 6801
= 236 1
= 1 2485
= 2485 1
+ 137 0
s 6806
= 1807 203
add0 137
law 6809
refl 6807
law 6811
subst 6808 6806 137 6810 6812
addS 137 0
law 6814
subst 6805 6807 233 6813 6815
refl 2483
law 6817
subst 6804 2483 233 6816 6818
subst 6803 2483 1362 2491 6819
refl 5369
law 6821
subst 6802 233 1362 6820 6822
subst 6773 6774 6582 6800 6823
refl 5370
law 6825
subst 6772 5369 6582 6824 6826
subst 6715 6754 6716 6771 6827
subst 6715 6716 6583 6753 6828
refl 6712
law 6830
subst 6714 5370 6583 6829 6831
= 6434 5406
spec 5956 1 5957
refl 6430
law 6835
subst 6833 8 13 6834 6836
subst 6581 6712 6584 6832 6837
subst 6581 6584 6472 6711 6838
refl 6431
law 6840
subst 6580 6430 6472 6839 6841
subst 6467 6473 6465 6579 6842
subst 6466 6431 6465 6843 6841
+ 6462 6591
+ 6478 137
+ 6477 6846
+ 17 6847
+ 6848 6594
= 6849 1
+ 6457 6461
+ 6456 6851
+ 1 6852
+ 5 6853
+ 6476 6847
+ 6475 6855
+ 5 6856
+ 17 6857
= 6858 1
+ 5 6852
+ 1 6860
+ 17 6856
+ 5 6862
= 6863 8
= 6862 1
+ 5 6851
+ 6456 6866
+ 17 6855
+ 6475 6868
= 6869 6496
+ 17 6503
+ 6476 25
= 6871 6872
+ 5 123
= 6531 6874
all 6875
spec 34 5 1229
spec 6876 6457 6877
spec 6873 6461 6878
refl 6867
law 6880
subst 6870 6866 6463 6879 6881
+ 17 6496
+ 6475 25
= 6883 6884
spec 6876 6456 6877
spec 6885 6851 6886
subst 6865 6867 6464 6882 6887
refl 6861
law 6889
subst 6864 6860 6464 6888 6890
spec 6876 1 6877
spec 32 6852 6892
subst 6859 6861 6465 6891 6893
+ 6461 6591
+ 5 6895
+ 6847 6594
+ 17 6897
= 6898 25
= 6897 1
+ 6457 6460
+ 6456 6901
+ 1 6902
+ 6458 6903
+ 6476 6846
+ 6475 6905
+ 5 6906
+ 6477 6907
= 6908 1
+ 6458 6902
+ 1 6910
+ 6477 6906
+ 5 6912
= 6913 8
= 6912 1
+ 6458 6901
+ 6456 6916
+ 6477 6905
+ 6475 6918
= 6919 6496
+ 6477 6503
+ 6477 1
+ 6476 6922
= 6921 6923
+ 6516 1
+ 5 6925
= 6519 6926
all 6927
spec 34 6458 1229
spec 6928 6457 6929
spec 6924 6460 6930
refl 6917
law 6932
subst 6920 6916 6851 6931 6933
+ 6477 6496
+ 6475 6922
= 6935 6936
spec 6928 6456 6929
spec 6937 6901 6938
subst 6915 6917 6852 6934 6939
refl 6911
law 6941
subst 6914 6910 6852 6940 6942
+ 6477 8
+ 5 6922
= 6944 6945
spec 6928 1 6929
spec 6946 6902 6947
subst 6909 6911 6853 6943 6948
+ 6460 6591
+ 6458 6950
+ 6846 6594
+ 6477 6952
= 6953 6922
= 6952 1
+ 6457 122
+ 6456 6956
+ 1 6957
+ 6459 6958
+ 6476 137
+ 6475 6960
+ 5 6961
+ 6478 6962
= 6963 1
+ 6459 6957
+ 1 6965
+ 6478 6961
+ 5 6967
= 6968 8
= 6967 1
+ 6459 6956
+ 6456 6971
+ 6478 6960
+ 6475 6973
= 6974 6496
+ 6478 6503
+ 6476 6512
= 6976 6977
* 122 371
+ 6979 8
+ 6979 1
+ 5 6981
= 6980 6982
all 6983
spec 34 6459 1229
spec 6984 6457 6985
spec 6978 122 6986
refl 6972
law 6988
subst 6975 6971 6901 6987 6989
+ 6478 6496
+ 6475 6512
= 6991 6992
spec 6984 6456 6985
spec 6993 6956 6994
subst 6970 6972 6902 6990 6995
refl 6966
law 6997
subst 6969 6965 6902 6996 6998
+ 6478 8
+ 5 6512
= 7000 7001
spec 6984 1 6985
spec 7002 6957 7003
subst 6964 6966 6903 6999 7004
+ 122 6591
+ 6459 7006
+ 137 6594
+ 6478 7008
= 7009 6512
= 7008 1
+ 122 6590
+ 1 7012
+ 137 6593
+ 5 7014
= 7015 8
= 7014 1
+ 122 6457
+ 6456 7018
+ 137 6476
+ 6475 7020
= 7021 6496
spec 2791 6457 2792
refl 7019
law 7024
subst 7022 7018 6956 7023 7025
+ 137 6496
+ 6475 138
= 7027 7028
spec 2803 6456 2804
spec 7029 6457 7030
subst 7017 7019 6957 7026 7031
refl 7013
law 7033
subst 7016 7012 6957 7032 7034
spec 2803 1 2804
spec 2478 6590 7036
subst 7011 7013 6958 7035 7037
refl 7007
law 7039
subst 7010 7006 6958 7038 7040
+ 6846 1
+ 6478 138
= 7042 7043
+ 6979 5
+ 7045 1
= 7046 6980
all 7047
spec 23 6459 1229
spec 7048 122 7049
spec 7044 6591 7050
subst 6955 7007 6959 7041 7051
subst 6955 6959 6903 7005 7052
refl 6951
law 7054
subst 6954 6950 6903 7053 7055
+ 6847 1
+ 6477 7042
= 7057 7058
spec 6521 6460 6522
spec 7059 6591 7060
subst 6900 6951 6904 7056 7061
subst 6900 6904 6853 6949 7062
refl 6896
law 7064
subst 6899 6895 6853 7063 7065
+ 6848 1
+ 17 7057
= 7067 7068
spec 6533 6461 6534
spec 7069 6591 7070
subst 6850 6896 6854 7066 7071
subst 6850 6854 6465 6894 7072
+ 6462 6195
+ 6848 6447
= 7075 7067
= 6447 1
* 6583 1
* 6587 5
= 7079 1
* 6582 1
+ 55 7081
* 6586 5
+ 352 7083
= 7084 1
+ 1 7081
+ 5 7083
= 7087 8
= 7083 1
* 6455 1
+ 7090 6789
* 6474 5
* 480 5
+ 7092 7093
= 7094 1
+ 6456 6789
+ 6475 7093
= 7097 6496
* 480 1
= 7099 6801
spec 66 235 1229
spec 7100 1 7101
refl 7096
law 7103
subst 7098 6789 6457 7102 7104
+ 1 7093
= 7094 7106
= 7092 1
* 137 6457
* 235 6476
= 7110 1
* 1 137
* 7112 235
* 6459 1
* 5 6789
= 7114 7115
spec 86 1 1229
spec 85 137 7117
spec 7116 235 7118
* 137 1
* 7120 235
* 235 5
* 7122 480
= 7123 6801
= 6789 6457
spec 66 137 1229
spec 7125 1 7126
refl 7121
law 7128
subst 7124 7120 7112 7127 7129
= 1 7123
* 7122 1
* 235 59
= 7132 7133
* 7093 1
* 480 59
= 7135 7136
all 7137
spec 86 137 1229
spec 7138 1 7139
spec 7134 235 7140
subst 7131 7121 7109 7141 7129
subst 7111 7121 7113 7130 7142
subst 7111 7113 6456 7119 7143
* 137 6789
* 235 7093
= 7146 6789
refl 7145
law 7148
subst 7147 6789 6457 7102 7149
* 6474 1
* 235 7099
= 7151 7152
spec 7138 235 7139
spec 7153 1 7154
subst 7108 7145 7109 7150 7155
subst 7108 7109 6456 7144 7156
refl 7091
law 7158
subst 7107 7090 6456 7157 7159
subst 7095 7096 6590 7105 7160
* 6586 1
+ 7151 7099
= 7162 7163
* 6745 1
* 6515 1
+ 7166 59
= 7165 7167
all 7168
spec 80 6455 1229
spec 7169 235 7170
spec 7164 1 7171
subst 7089 7091 6590 7161 7172
refl 7086
law 7174
subst 7088 7081 6590 7173 7175
+ 1 7083
= 7084 7177
spec 56 1 1229
refl 7082
law 7180
subst 7178 55 1 7179 7181
subst 7085 7086 6591 7176 7182
* 6587 1
+ 55 7162
= 7184 7185
spec 6795 6582 6796
spec 7186 1 7187
subst 7080 7082 6591 7183 7188
= 6447 64
subst 7190 5370 6583 6829 6450
subst 7077 7078 6591 7189 7191
refl 7074
law 7193
subst 7076 6195 6591 7192 7194
+ 1 6447
= 6453 7196
= 6444 1
= 6444 2790
= 6443 1
= 6443 70
refl 6437
law 7202
subst 7201 5370 6583 6829 7203
subst 7200 6617 6469 6663 7204
refl 6438
law 7206
subst 7199 6437 6469 7205 7207
subst 7198 6499 6462 6537 7208
+ 6438 6195
refl 7210
law 7211
subst 7197 6438 6462 7209 7212
subst 6454 7074 6845 7195 7213
subst 6454 6845 6465 7073 7214
subst 6454 6465 6431 6844 7215
subst 6446 6195 17 6452 7216
subst 6436 6438 480 6442 7217
mp 6432 6433 7218
intro 7219
mp 6429 1229 7220
intro 7221
gen 7222
mp 6423 1229 7223
intro 7224
dne 7225
mp 6420 1229 7226
intro 7227
gen 7228
mp 327 6416 7229
intro 7230
dne 7231
mp 840 6410 7232
intro 7233
intro 7234
intro 7235
gen 7236
gen 7237
gen 7238
gen 7239
gen 7240
mp 850 6403 7241
intro 7242
* 137 122
+ 7244 17
* 946 7245
+ 122 7246
= 7247 1
* 5 122
* 1 7249
* 17 122
* 1 7251
* 122 122
* 17 7253
* 1 7254
+ 17 7251
+ 5 7256
+ 7255 7257
+ 7252 7258
+ 7250 7259
+ 64 7260
* 5 7245
+ 7262 122
* 7263 233
+ 7264 17
= 1 7265
= 7265 1
+ 7255 7256
+ 7252 7268
+ 7250 7269
+ 64 7270
+ 7271 5
* 5 17
* 17 137
* 5 7274
* 122 137
* 5 7276
* 137 137
* 122 7278
* 5 7279
+ 122 7276
+ 7280 7281
+ 7277 7282
+ 7275 7283
+ 7273 7284
+ 7285 17
= 7286 1
+ 7270 5
+ 64 7288
+ 7284 17
+ 7273 7290
+ 7273 1
= 7291 7292
= 7290 1
+ 7269 5
+ 7250 7295
+ 7283 17
+ 7275 7297
+ 7275 1
= 7298 7299
= 7297 1
+ 7268 5
+ 7252 7302
+ 7282 17
+ 7277 7304
+ 7277 1
= 7305 7306
= 7304 1
+ 7256 5
+ 7255 7309
+ 7281 17
+ 7280 7311
+ 7280 1
= 7312 7313
= 7311 1
+ 5 7251
+ 17 7316
+ 122 25
+ 17 123
= 7318 7319
spec 2479 5 2480
spec 7320 7251 7321
+ 7251 5
+ 17 7323
+ 7276 17
+ 122 7325
= 7326 123
+ 7276 1
+ 1 7276
= 7328 7329
spec 15 7251 1229
spec 7330 5 7331
refl 7324
law 7333
subst 7327 7323 7316 7332 7334
+ 7281 1
+ 122 7328
= 7336 7337
spec 2501 7251 2502
spec 7338 5 7339
subst 7315 7324 7317 7335 7340
subst 7315 7317 7257 7322 7341
refl 7310
law 7343
subst 7314 7309 7257 7342 7344
+ 7282 1
+ 7280 7336
= 7346 7347
* 235 235
* 137 7349
* 17 7350
+ 7351 5
+ 7352 1
+ 7351 8
= 7353 7354
all 7355
spec 23 7255 1229
spec 7356 7256 7357
spec 7348 5 7358
subst 7308 7310 7258 7345 7359
refl 7303
law 7361
subst 7307 7302 7258 7360 7362
+ 7283 1
+ 7277 7346
= 7364 7365
* 17 6455
+ 7367 5
+ 7368 1
+ 7367 8
= 7369 7370
all 7371
spec 23 7252 1229
spec 7372 7268 7373
spec 7366 5 7374
subst 7301 7303 7259 7363 7375
refl 7296
law 7377
subst 7300 7295 7259 7376 7378
+ 7284 1
+ 7275 7364
= 7380 7381
* 122 235
* 17 7383
+ 7384 5
+ 7385 1
+ 7384 8
= 7386 7387
all 7388
spec 23 7250 1229
spec 7389 7269 7390
spec 7382 5 7391
subst 7294 7296 7260 7379 7392
refl 7289
law 7394
subst 7293 7288 7260 7393 7395
+ 7285 1
+ 7273 7380
= 7397 7398
+ 7323 1
+ 7251 8
= 7400 7401
all 7402
spec 23 64 1229
spec 7403 7270 7404
spec 7399 5 7405
subst 7287 7289 7261 7396 7406
= 7265 42
= 7264 1
+ 7252 17
+ 64 7410
* 7411 1325
+ 7277 122
+ 7273 7413
* 7414 1362
= 7415 1
+ 64 7250
+ 7417 7269
+ 7273 7275
+ 7419 1
+ 7273 7299
= 7420 7421
spec 7403 7250 7404
spec 7422 7269 7423
* 64 1325
* 7410 1325
+ 7425 7426
* 7273 1362
* 7413 1362
+ 7428 7429
= 7430 1
+ 7417 7426
+ 7419 7429
= 7433 7420
= 7429 1
+ 7252 7255
+ 7436 7256
+ 7277 7280
+ 7438 1
+ 7277 7313
= 7439 7440
spec 7372 7255 7373
spec 7441 7256 7442
* 7252 1325
* 17 1325
+ 7444 7445
* 7277 1362
* 122 1362
+ 7447 7448
= 7449 1
+ 7436 7445
+ 7438 7448
= 7452 7439
= 7448 1
+ 6630 7251
* 122 51
+ 7456 7276
= 7457 7329
spec 53 17 1229
refl 7455
law 7460
subst 7458 6630 17 7459 7461
* 122 351
+ 7456 681
= 7463 7464
* 137 8
* 137 5
+ 7467 7120
= 7466 7468
all 7469
spec 74 17 1229
spec 7470 51 7471
spec 7465 122 7472
subst 7454 7455 7256 7462 7473
refl 7451
law 7475
subst 7453 7445 7256 7474 7476
+ 1 7448
= 7449 7478
= 7447 1
* 7252 51
* 7252 122
+ 7481 7482
* 7277 51
* 7277 137
+ 7484 7485
= 7486 1
+ 7252 7482
+ 7277 7485
= 7489 7306
= 7485 1
* 7251 122
* 1 7492
* 7276 137
* 5 7494
= 7495 59
* 7276 1
* 122 7120
= 7497 7498
* 7467 1
* 137 59
= 7500 7501
all 7502
spec 86 17 1229
spec 7503 122 7504
spec 7499 122 7505
refl 7493
law 7507
subst 7496 7492 7254 7506 7508
* 7277 1
* 5 7497
= 7510 7511
spec 85 7251 7117
spec 7512 122 7513
subst 7491 7493 7255 7509 7514
refl 7488
law 7516
subst 7490 7482 7255 7515 7517
+ 1 7485
= 7486 7519
spec 53 7252 1229
refl 7483
law 7522
subst 7520 7481 7252 7521 7523
subst 7487 7488 7436 7518 7524
* 7277 351
+ 7484 7510
= 7526 7527
* 7367 8
* 7367 5
* 7367 1
+ 7530 7531
= 7529 7532
all 7533
spec 74 7252 1229
spec 7534 51 7535
spec 7528 122 7536
subst 7480 7483 7436 7525 7537
refl 7446
law 7539
subst 7479 7444 7436 7538 7540
subst 7450 7451 7437 7477 7541
* 7413 1
+ 7510 681
= 7543 7544
* 7368 1
+ 7531 59
= 7546 7547
all 7548
spec 80 7252 1229
spec 7549 17 7550
spec 7545 1325 7551
subst 7435 7446 7437 7542 7552
subst 7435 7437 7269 7443 7553
refl 7432
law 7555
subst 7434 7426 7269 7554 7556
+ 1 7429
= 7430 7558
= 7428 1
* 64 51
* 64 122
+ 7561 7562
* 7273 51
* 7273 137
+ 7564 7565
= 7566 1
+ 64 7562
+ 7273 7565
= 7569 7292
* 7273 1
* 5 70
= 7571 7572
spec 85 5 7117
spec 7573 122 7574
refl 7568
law 7576
subst 7570 7562 7250 7575 7577
+ 1 7565
= 7566 7579
spec 53 64 1229
refl 7563
law 7582
subst 7580 7561 64 7581 7583
subst 7567 7568 7417 7578 7584
* 7273 351
+ 7564 7571
= 7586 7587
* 7251 8
* 7251 5
* 7251 1
+ 7590 7591
= 7589 7592
all 7593
spec 74 64 1229
spec 7594 51 7595
spec 7588 122 7596
subst 7560 7563 7417 7585 7597
refl 7427
law 7599
subst 7559 7425 7417 7598 7600
subst 7431 7432 7418 7557 7601
* 7414 1
+ 7571 7543
= 7603 7604
* 7323 1
+ 7591 59
= 7606 7607
all 7608
spec 80 64 1229
spec 7609 7410 7610
spec 7605 1325 7611
subst 7416 7427 7418 7602 7612
subst 7416 7418 7271 7424 7613
* 7411 256
* 7414 233
= 7616 7603
= 233 1
= 1 2483
= 2483 1
= 6807 203
add0 122
law 7622
refl 2567
law 7624
subst 7621 2566 122 7623 7625
addS 122 0
law 7627
subst 7620 2567 256 7626 7628
refl 2562
law 7630
subst 7619 2562 256 7629 7631
subst 7618 2562 1325 2823 7632
refl 7615
law 7634
subst 7617 256 1325 7633 7635
* 1 233
= 7264 7637
= 7263 1
+ 64 7252
+ 7640 17
+ 7273 7277
+ 7642 1
+ 7273 7306
= 7643 7644
spec 7403 7252 7404
spec 7645 17 7646
= 7263 2558
= 7262 1
* 1 7316
* 5 25
+ 7273 59
= 7651 7652
spec 73 5 6681
spec 7653 7251 7654
= 7262 59
= 7245 1
= 7245 42
= 7120 7112
spec 66 122 1229
spec 7659 17 7660
refl 819
law 7662
subst 7658 737 7251 7661 7663
subst 7657 7323 7316 7332 7664
refl 822
law 7666
subst 7656 819 7316 7665 7667
subst 7649 7650 7640 7655 7668
refl 823
law 7670
subst 7648 822 7640 7669 7671
subst 7639 7641 7411 7647 7672
refl 824
law 7674
subst 7638 823 7411 7673 7675
subst 7409 7615 7412 7636 7676
subst 7409 7412 7271 7614 7677
refl 825
law 7679
subst 7408 824 7271 7678 7680
subst 7267 7272 7261 7407 7681
subst 7266 825 7261 7682 7680
+ 7255 7316
+ 7252 7684
+ 7250 7685
+ 64 7686
+ 17 7687
+ 17 7276
+ 7280 7689
+ 7277 7690
+ 7275 7691
+ 7273 7692
+ 122 7693
= 7694 1
+ 17 7686
+ 64 7696
+ 122 7692
+ 7273 7698
= 7699 7292
= 7698 1
+ 17 7685
+ 7250 7702
+ 122 7691
+ 7275 7704
= 7705 7299
= 7704 1
+ 17 7684
+ 7252 7708
+ 122 7690
+ 7277 7710
= 7711 7306
= 7710 1
+ 7255 7317
+ 122 7689
+ 7280 7715
= 7716 7313
refl 7714
law 7718
subst 7717 7317 7257 7322 7719
+ 122 7313
+ 7280 123
= 7721 7722
spec 2479 7255 2480
spec 7723 7316 7724
subst 7713 7714 7258 7720 7725
refl 7709
law 7727
subst 7712 7708 7258 7726 7728
+ 122 7306
+ 7277 123
= 7730 7731
spec 2479 7252 2480
spec 7732 7684 7733
subst 7707 7709 7259 7729 7734
refl 7703
law 7736
subst 7706 7702 7259 7735 7737
+ 122 7299
+ 7275 123
= 7739 7740
spec 2479 7250 2480
spec 7741 7685 7742
subst 7701 7703 7260 7738 7743
refl 7697
law 7745
subst 7700 7696 7260 7744 7746
+ 122 7292
+ 7273 123
= 7748 7749
spec 2479 64 2480
spec 7750 7686 7751
subst 7695 7697 7261 7747 7752
= 7247 123
= 7246 1
* 1 122
+ 1 7756
+ 51 7757
* 7758 7316
* 5 137
+ 5 7760
+ 51 7761
* 7762 7689
= 7763 1
+ 7250 7436
+ 64 7765
+ 7316 7766
+ 7275 7438
+ 7273 7768
+ 7689 7769
= 7770 1
+ 7255 7251
+ 7252 7772
+ 7250 7773
+ 64 7774
+ 5 7775
+ 7280 7276
+ 7277 7777
+ 7275 7778
+ 7273 7779
+ 17 7780
= 7781 1
+ 5 7774
+ 64 7783
+ 17 7779
+ 7273 7785
= 7786 7292
= 7785 1
+ 5 7773
+ 7250 7789
+ 17 7778
+ 7275 7791
= 7792 7299
= 7791 1
+ 5 7772
+ 7252 7795
+ 17 7777
+ 7277 7797
= 7798 7306
+ 17 7313
+ 7280 25
= 7800 7801
spec 6876 7255 6877
spec 7802 7251 7803
refl 7796
law 7805
subst 7799 7795 7684 7804 7806
+ 17 7306
+ 7277 25
= 7808 7809
spec 6876 7252 6877
spec 7810 7772 7811
subst 7794 7796 7685 7807 7812
refl 7790
law 7814
subst 7793 7789 7685 7813 7815
+ 17 7299
+ 7275 25
= 7817 7818
spec 6876 7250 6877
spec 7819 7773 7820
subst 7788 7790 7686 7816 7821
refl 7784
law 7823
subst 7787 7783 7686 7822 7824
+ 17 7292
+ 7273 25
= 7826 7827
spec 6876 64 6877
spec 7828 7774 7829
subst 7782 7784 7687 7825 7830
+ 7251 7766
+ 5 7832
+ 7276 7769
+ 17 7834
= 7835 25
= 7834 1
+ 7251 7765
+ 64 7838
+ 7276 7768
+ 7273 7840
= 7841 7292
= 7840 1
+ 7251 7436
+ 7250 7844
+ 7276 7438
+ 7275 7846
= 7847 7299
= 7846 1
+ 7251 7255
+ 7252 7850
+ 7276 7280
+ 7277 7852
= 7853 7306
spec 7330 7255 7331
refl 7851
law 7856
subst 7854 7850 7772 7855 7857
+ 7276 7306
+ 7277 7328
= 7859 7860
+ 6455 8
+ 6455 1
+ 5 7863
= 7862 7864
all 7865
spec 34 7251 1229
spec 7866 7252 7867
spec 7861 7255 7868
subst 7849 7851 7773 7858 7869
refl 7845
law 7871
subst 7848 7844 7773 7870 7872
+ 7276 7299
+ 7275 7328
= 7874 7875
spec 7866 7250 7867
spec 7876 7436 7877
subst 7843 7845 7774 7873 7878
refl 7839
law 7880
subst 7842 7838 7774 7879 7881
+ 7276 7292
+ 7273 7328
= 7883 7884
spec 7866 64 7867
spec 7885 7765 7886
subst 7837 7839 7775 7882 7887
refl 7833
law 7889
subst 7836 7832 7775 7888 7890
+ 7689 1
+ 17 7328
= 7892 7893
spec 6533 7251 6534
spec 7894 7766 7895
subst 7771 7833 7776 7891 7896
subst 7771 7776 7687 7831 7897
* 51 7316
* 7757 7316
+ 7899 7900
* 51 7689
* 7761 7689
+ 7902 7903
= 7904 1
+ 7316 7900
+ 7689 7903
= 7907 7892
= 7903 1
+ 7250 7255
+ 7640 7910
+ 7275 7280
+ 7642 7912
= 7913 1
+ 7252 7910
+ 64 7915
+ 7277 7912
+ 7273 7917
= 7918 7292
+ 7277 7299
+ 7275 7306
= 7920 7921
+ 7367 1
+ 5 7923
= 7370 7924
all 7925
spec 34 7252 1229
spec 7926 7250 7927
spec 7922 7255 7928
refl 7916
law 7930
subst 7919 7915 7765 7929 7931
spec 7645 7910 7646
subst 7914 7916 7766 7932 7933
* 7756 7316
+ 7650 7935
* 5 7689
* 7760 7689
+ 7937 7938
= 7939 1
+ 7640 7935
+ 7642 7938
= 7942 7643
= 7938 1
* 7756 5
* 7756 7251
+ 7945 7946
* 7760 17
* 7760 7276
+ 7948 7949
= 7950 1
+ 7250 7946
+ 7275 7949
= 7953 7299
= 7949 1
* 122 7251
* 1 7956
* 137 7276
* 5 7958
= 7959 59
= 7958 1
* 737 122
* 7244 137
= 7963 7112
refl 7962
law 7965
subst 7964 737 7251 7661 7966
= 1 7963
* 7244 1
* 137 681
= 7969 7970
all 7134
spec 86 122 1229
spec 7972 17 7973
spec 7971 122 7974
subst 7968 7962 7956 7975 7966
subst 7961 7962 7492 7967 7976
subst 7961 7492 7254 7506 7977
refl 7957
law 7979
subst 7960 7956 7254 7978 7980
* 7760 1
* 5 7120
= 7982 7983
spec 85 122 7117
spec 7984 7251 7985
subst 7955 7957 7255 7981 7986
refl 7952
law 7988
subst 7954 7946 7255 7987 7989
+ 1 7949
= 7950 7991
= 7948 1
* 1 158
* 5 156
= 7995 59
spec 7659 5 7660
refl 7994
law 7998
subst 7996 158 7249 7997 7999
spec 7984 5 7985
subst 7993 7994 7250 8000 8001
refl 7947
law 8003
subst 7992 7945 7250 8002 8004
subst 7951 7952 7910 7990 8005
* 7760 25
+ 7948 7982
= 8007 8008
* 17 235
* 8010 8
* 8010 5
* 8010 1
+ 8012 8013
= 8011 8014
all 8015
spec 74 7756 1229
spec 8016 5 8017
spec 8009 7251 8018
subst 7944 7947 7910 8006 8019
refl 7941
law 8021
subst 7943 7935 7910 8020 8022
+ 1 7938
= 7939 8024
refl 7936
law 8026
subst 8025 7650 7640 7655 8027
subst 7940 7941 7911 8023 8028
* 7761 1
+ 59 7982
= 8030 8031
spec 79 7756 6707
spec 8032 7316 8033
subst 7909 7936 7911 8029 8034
subst 7909 7911 7766 7934 8035
refl 7906
law 8037
subst 7908 7900 7766 8036 8038
+ 1 7903
= 7904 8040
= 7902 1
* 51 7251
+ 352 8043
* 51 7276
+ 3578 8045
= 8046 1
+ 5 8043
+ 17 8045
= 8049 25
spec 56 7251 1229
refl 8048
law 8052
subst 8050 8043 7251 8051 8053
+ 1 8045
= 8046 8055
spec 56 5 1229
refl 8044
law 8058
subst 8056 352 5 8057 8059
subst 8047 8048 7316 8054 8060
* 51 25
+ 3578 55
= 8062 8063
* 51 8
+ 352 55
= 8065 8066
all 8067
spec 74 51 1229
spec 8068 5 8069
spec 8064 7251 8070
subst 8042 8044 7316 8061 8071
refl 7901
law 8073
subst 8041 7899 7316 8072 8074
subst 7905 7906 7767 8039 8075
* 7762 1
+ 55 8030
= 8077 8078
spec 6795 7757 6796
spec 8079 7316 8080
subst 7764 7901 7767 8076 8081
subst 7764 7767 7687 7898 8082
* 7758 819
* 7762 7245
= 8085 8077
refl 8084
law 8087
subst 8086 819 7316 7665 8088
* 1 7245
= 7246 8090
= 946 1
+ 7757 51
+ 7761 51
= 8094 1
+ 51 7756
+ 1 8096
+ 5 351
+ 51 8
= 8098 8099
spec 34 1 1229
spec 33 51 8101
spec 8100 7756 8102
+ 7756 51
+ 1 8104
+ 7760 51
+ 5 8106
= 8107 8
+ 7760 1
+ 1 7760
= 8109 8110
spec 15 7756 1229
spec 8111 51 8112
refl 8105
law 8114
subst 8108 8104 8096 8113 8115
+ 7761 1
+ 5 8109
= 8117 8118
spec 22 7756 6576
spec 8119 51 8120
subst 8095 8105 8097 8116 8121
subst 8095 8097 7758 8103 8122
s 7757
= 1 8094
+ 7757 0
s 8126
+ 7761 0
s 8128
= 8129 203
add0 7757
law 8131
refl 8127
law 8133
subst 8130 8126 7757 8132 8134
addS 7757 0
law 8136
subst 8095 8127 8124 8135 8137
refl 8093
law 8139
subst 8125 8093 8124 8138 8140
= 946 203
= 241 1
* 1325 1
* 1362 5
= 8145 1
+ 55 681
+ 352 7467
= 8148 1
+ 1 681
+ 5 7467
= 8151 8
spec 7659 1 7660
refl 8150
law 8154
subst 8152 681 7756 8153 8155
+ 1 7467
= 8148 8157
refl 8147
law 8159
subst 8158 55 1 7179 8160
subst 8149 8150 7757 8156 8161
* 1362 1
+ 55 7120
= 8163 8164
spec 6795 122 6796
spec 8165 1 8166
subst 8146 8147 7757 8162 8167
= 241 64
refl 261
law 8170
subst 8169 256 1325 7633 8171
subst 8143 8144 7757 8168 8172
refl 818
law 8174
subst 8142 261 7757 8173 8175
subst 8092 8124 8093 8141 8176
subst 8092 8093 7758 8123 8177
refl 820
law 8179
subst 8091 818 7758 8178 8180
subst 7755 8084 7759 8089 8181
subst 7755 7759 7687 8083 8182
refl 821
law 8184
subst 7754 820 7687 8183 8185
subst 7248 7688 7261 7753 8186
subst 7248 7261 825 7683 8187
gen 8188
gen 8189
gen 8190
gen 8191
mp 830 7243 8192
intro 8193
imp 799 5987
all 8195
imp 8196 89
all 8197
imp 8198 89
imp 214 8199
all 8200
spec 8200 1 1229
spec 102 1 1229
mp 102 8202 8203
intro 8204
imp 273 5987
all 8206
imp 8207 89
all 8208
imp 8209 89
imp 229 8210
imp 8200 8211
all 8212
= 7 0
imp 8214 89
all 8215
imp 8216 89
imp 8217 808
all 8218
imp 8219 89
all 8220
imp 8221 89
imp 107 8222
ind 8200
* 6 122
s 8225
* 8226 1
* 289 0
s 8228
= 8227 8229
imp 8230 89
all 8231
imp 8232 89
imp 8217 8233
all 8234
spec 8220 0 1229
spec 191 1 1229
imp 107 196
imp 370 8238
spec 2733 0 2734
spec 8239 1 8240
mp 8217 8241 1229
spec 107 1 1229
mp 107 8242 8243
mp 190 8237 8244
intro 8245
dne 8246
intro 8247
gen 8248
mp 8235 8236 8249
intro 8250
intro 8251
mp 8223 8224 8252
spec 5920 5 5921
mp 112 8254 2718
mp 229 8255 1229
mp 214 1229 8256
= 7 233
imp 8258 89
all 8259
imp 8260 89
* 5401 17
s 8262
= 5997 8263
imp 8264 89
all 8265
imp 8266 89
imp 8261 8267
all 8268
imp 8269 89
all 8270
imp 8271 89
* 764 5
= 8273 6196
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
= 123 122
imp 8280 89
all 8281
imp 8282 89
* 870 5
= 8284 6208
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 5978 8291
imp 2627 8292
imp 5399 8293
imp 5396 8294
imp 4956 375
imp 672 8296
all 8297
* 965 5
s 6234
= 8299 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 229 8307
imp 5526 8308
imp 8298 8309
imp 5445 8310
all 8311
= 351 371
imp 8313 89
all 8314
imp 8315 89
imp 752 490
imp 672 8317
all 8318
* 997 5
* 4664 1
s 8321
= 8320 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 229 8329
imp 759 8330
imp 8319 8331
imp 8316 8332
all 8333
all 8334
spec 780 122 1229
spec 8335 17 8336
spec 8312 17 8337
spec 8295 5 8338
mp 748 8339 1229
mp 755 8340 1229
spec 102 17 1229
mp 8283 8341 8342
mp 1018 8343 1229
= 7 236
imp 8345 89
all 8346
imp 8347 89
* 6339 17
s 8349
= 6371 8350
imp 8351 89
all 8352
imp 8353 89
imp 8348 8354
all 8355
imp 8356 89
all 8357
imp 8358 89
= 7 481
imp 8360 89
all 8361
imp 8362 89
* 5669 1
* 5700 17
s 8365
= 8364 8366
imp 8367 89
all 8368
imp 8369 89
imp 8363 8370
all 8371
imp 8372 89
all 8373
imp 8374 89
* 137 8350
+ 8376 17
* 6339 8377
s 8378
= 6371 8379
imp 8380 89
all 8381
imp 8382 89
imp 8348 8383
all 8384
* 17 6196
+ 8386 1
spec 8373 8387 1229
* 997 1
= 8389 5
imp 8390 89
all 8391
imp 8392 89
s 6447
* 6051 8394
* 122 8394
+ 8396 5
* 5401 8397
s 8398
= 1 8379
* 6339 1
s 8401
* 137 8402
+ 8403 1
* 6339 8404
s 8405
* 6341 8402
= 8406 8407
* 5700 1
s 8409
* 5 8410
+ 8411 1
* 5700 8412
s 8413
* 5700 5
s 8415
* 8416 8410
= 8414 8417
all 8418
spec 791 5401 1229
spec 8419 122 8420
spec 8408 5 8421
refl 8399
law 8423
subst 8400 8399 8395 8422 8424
= 1 137
imp 8426 89
* 6341 8350
= 6371 8428
imp 8429 89
all 8430
imp 8431 89
* 5700 235
s 8433
= 8389 8434
imp 8435 89
all 8436
imp 8437 89
* 8434 5
= 8389 8439
imp 8440 89
all 8441
imp 8442 89
imp 8438 8443
= 6291 17
imp 8445 89
all 8446
imp 8447 89
= 6291 69
imp 8449 89
all 8450
imp 8451 89
imp 8448 8452
all 8453
* 203 480
s 8455
spec 692 8456 1229
spec 8454 6051 8457
spec 8444 8394 8458
= 7 235
imp 8460 89
all 8461
imp 8462 89
= 8364 8434
imp 8464 89
all 8465
imp 8466 89
imp 6368 8467
spec 8468 1 1229
spec 220 1 1229
spec 219 137 8470
spec 695 1 1229
spec 694 137 8472
mp 8348 8473 1229
mp 4811 8471 8474
mp 8427 8475 1229
mp 8463 8469 8476
mp 6375 8459 8477
mp 8432 1229 8478
intro 8479
* 5700 122
s 8481
* 8434 8482
= 8364 8483
imp 8484 89
all 8485
imp 8486 89
refl 1
law 8488
subst 1133 1 137 1229 8489
* 481 486
s 8491
* 8492 1
= 8493 5
imp 8494 89
all 8495
imp 8496 89
* 8394 6051
= 1 8428
* 6341 1
* 1 6341
= 8500 8501
spec 66 6051 1229
spec 8502 8394 8503
refl 8395
law 8505
subst 8499 8395 8498 8504 8506
* 4634 1
= 8508 8350
imp 8509 89
all 8510
imp 8511 89
= 8493 8482
imp 8513 89
all 8514
imp 8515 89
* 8482 5
= 8493 8517
imp 8518 89
all 8519
imp 8520 89
imp 8516 8521
* 1095 535
s 8523
* 8524 1
= 8525 17
imp 8526 89
all 8527
imp 8528 89
= 8525 69
imp 8530 89
all 8531
imp 8532 89
imp 8529 8533
all 8534
spec 692 4605 1229
spec 8535 8394 8536
spec 8522 6051 8537
* 4605 17
= 8539 8394
spec 8510 17 1229
mp 8540 8541 1229
intro 8542
mp 8512 8538 8543
subst 8497 8498 8395 8507 8544
subst 8487 137 1 8490 8545
mp 8432 1229 8546
intro 8547
mp 8427 8480 8548
intro 8549
dne 8550
subst 8393 8395 8399 8425 8551
intro 8552
gen 8553
mp 8385 8388 8554
intro 8555
mp 8375 1229 8556
intro 8557
gen 8558
mp 8276 1229 8559
intro 8560
dne 8561
mp 8359 1229 8562
intro 8563
gen 8564
mp 8279 8344 8565
intro 8566
dne 8567
mp 8272 1229 8568
intro 8569
gen 8570
mp 8198 8257 8571
intro 8572
dne 8573
intro 8574
intro 8575
gen 8576
mp 8213 8253 8577
mp 8201 8205 8578
intro 8579
intro 8580
gen 8581
gen 8582
mp 817 8194 8583
intro 8584
s 158
* 17 8586
+ 8587 5
* 122 8588
s 8589
= 8590 1
* 17 17
* 5 8592
* 1 8593
* 1 17
+ 8595 7273
+ 8594 8596
+ 51 8597
s 737
* 8599 8586
= 1 8600
= 8600 1
+ 51 7273
+ 51 8595
* 8603 8604
+ 51 7251
+ 51 7249
* 8606 8607
= 8608 1
+ 8594 7273
+ 8604 8610
* 5 7254
+ 8612 7251
+ 8607 8613
= 8614 1
+ 8595 8610
+ 51 8616
+ 7249 8613
+ 51 8618
= 8619 351
+ 8612 1
+ 7249 8621
+ 7249 1
+ 8612 8623
= 8622 8624
+ 7274 8
+ 7274 1
+ 5 8627
= 8626 8628
all 8629
spec 34 8595 1229
spec 8630 8594 8631
spec 8625 7273 8632
refl 8617
law 8634
subst 8620 8616 8597 8633 8635
+ 8607 1
+ 51 8623
= 8637 8638
+ 1685 1
= 8640 8099
all 8641
spec 23 51 1229
spec 8642 8595 8643
spec 8639 8610 8644
subst 8615 8617 8598 8636 8645
* 51 8604
* 7273 8604
+ 8647 8648
* 51 8607
* 7251 8607
+ 8650 8651
= 8652 1
+ 8604 8648
+ 8607 8651
= 8655 8637
= 8651 1
+ 7273 8594
+ 7251 1
+ 1 7251
= 8659 8660
spec 15 7273 1229
spec 8661 8594 8662
* 7273 8595
+ 7564 8664
* 7251 51
* 7251 7249
+ 8666 8667
= 8668 1
+ 7273 8664
+ 7251 8667
= 8671 8659
= 8667 1
* 1 8592
* 5 8674
* 5 7253
* 17 8676
= 8677 1
* 64 8592
spec 7573 8592 7574
* 59 8592
* 69 7253
* 1 7253
= 8682 8683
= 70 8595
spec 66 5 1229
spec 8685 1 8686
refl 8681
law 8688
subst 8684 59 64 8687 8689
= 1 8682
* 158 1
* 122 59
= 8692 8693
all 8694
spec 86 5 1229
spec 8695 1 8696
spec 84 8592 8697
subst 8691 8681 8675 8698 8689
subst 8678 8681 8679 8690 8699
subst 8678 8679 8594 8680 8700
* 17 8595
* 5 8702
* 122 7249
* 17 8704
= 8705 70
= 8704 1
* 8595 17
* 7249 1
* 5 681
= 8709 8710
spec 85 17 7117
spec 8711 17 8712
* 70 17
* 158 122
= 8715 7756
= 681 7756
spec 66 17 1229
spec 8717 1 8718
refl 8714
law 8720
subst 8716 70 8595 8719 8721
= 1 8715
spec 7503 1 7504
spec 8694 17 8724
subst 8723 8714 8702 8725 8721
subst 8707 8714 8708 8722 8726
subst 8707 8708 8674 8713 8727
refl 8703
law 8729
subst 8706 8702 8674 8728 8730
* 17 681
= 7591 8732
spec 8695 17 8696
spec 8733 8595 8734
subst 8673 8703 8675 8731 8735
subst 8673 8675 8594 8701 8736
refl 8670
law 8738
subst 8672 8664 8594 8737 8739
+ 1 8667
= 8668 8741
spec 53 7273 1229
refl 8665
law 8744
subst 8742 7564 7273 8743 8745
subst 8669 8670 8658 8740 8746
* 7251 351
+ 8666 7591
= 8748 8749
* 7276 8
* 7276 5
+ 8752 7497
= 8751 8753
all 8754
spec 74 7273 1229
spec 8755 51 8756
spec 8750 8595 8757
subst 8657 8665 8658 8747 8758
subst 8657 8658 8610 8663 8759
refl 8654
law 8761
subst 8656 8648 8610 8760 8762
+ 1 8651
= 8652 8764
= 8650 1
* 51 51
* 51 8595
+ 8767 8768
* 51 7249
+ 8767 8770
= 8771 1
+ 51 8768
+ 51 8770
= 8774 351
spec 56 8595 1229
refl 8773
law 8777
subst 8775 8768 8595 8776 8778
+ 1 8770
= 8771 8780
spec 56 51 1229
refl 8769
law 8783
subst 8781 8767 51 8782 8784
subst 8772 8773 8604 8779 8785
* 51 351
+ 8767 55
= 8787 8788
spec 8068 51 8069
spec 8789 8595 8790
subst 8766 8769 8604 8786 8791
refl 8649
law 8793
subst 8765 8647 8604 8792 8794
subst 8653 8654 8611 8763 8795
* 8606 1
+ 55 7591
= 8797 8798
spec 6795 7273 6796
spec 8799 8604 8800
subst 8609 8649 8611 8796 8801
subst 8609 8611 8598 8646 8802
* 8603 782
* 8606 8586
= 8805 8797
= 8586 1
+ 8595 51
+ 1 7249
= 8623 8809
spec 15 8595 1229
spec 8810 51 8811
s 8595
+ 7249 51
= 1 8814
= 8814 1
+ 8595 0
s 8817
+ 7249 0
s 8819
= 8820 203
add0 8595
law 8822
refl 8818
law 8824
subst 8821 8817 8595 8823 8825
addS 8595 0
law 8827
subst 8816 8818 8813 8826 8828
refl 8808
law 8830
subst 8815 8808 8813 8829 8831
= 8586 203
refl 782
law 8834
subst 8833 70 8595 8719 8835
subst 8807 8813 8808 8832 8836
subst 8807 8808 8604 8812 8837
refl 8804
law 8839
subst 8806 782 8604 8838 8840
* 1 8586
= 8600 8842
= 8599 1
+ 7273 51
spec 8661 51 8662
s 7273
+ 7251 51
= 1 8848
= 8848 1
+ 7273 0
s 8851
+ 7251 0
s 8853
= 8854 203
add0 7273
law 8856
refl 8852
law 8858
subst 8855 8851 7273 8857 8859
addS 7273 0
law 8861
subst 8850 8852 8847 8860 8862
refl 8845
law 8864
subst 8849 8845 8847 8863 8865
= 8599 203
spec 8717 5 8718
refl 787
law 8869
subst 8867 69 7273 8868 8870
subst 8844 8847 8845 8866 8871
subst 8844 8845 8603 8846 8872
refl 788
law 8874
subst 8843 787 8603 8873 8875
subst 8602 8804 8605 8841 8876
subst 8602 8605 8598 8803 8877
subst 8601 788 8598 8878 8875
+ 8597 51
+ 7249 7251
+ 8612 8881
+ 8882 51
= 8883 1
+ 51 8596
+ 8594 8885
+ 8612 351
+ 51 8621
= 8887 8888
* 17 7279
+ 8890 8
+ 8890 1
+ 5 8892
= 8891 8893
all 8894
spec 34 8594 1229
spec 8895 51 8896
spec 8889 8596 8897
+ 8596 51
+ 8594 8899
+ 8881 51
+ 8612 8901
= 8902 8621
= 8901 1
+ 8595 8603
+ 7249 351
= 8906 8638
spec 8630 51 8631
spec 8907 7273 8908
+ 8595 8845
+ 7249 8848
= 8911 8623
refl 8910
law 8913
subst 8912 8845 8603 8846 8914
+ 8881 1
+ 7249 8659
= 8916 8917
+ 7274 5
+ 8919 1
= 8920 8626
all 8921
spec 23 8595 1229
spec 8922 7273 8923
spec 8918 51 8924
subst 8904 8910 8905 8915 8925
subst 8904 8905 8885 8909 8926
refl 8900
law 8928
subst 8903 8899 8885 8927 8929
+ 8882 1
+ 8612 8916
= 8931 8932
+ 8890 5
+ 8934 1
= 8935 8891
all 8936
spec 23 8594 1229
spec 8937 8596 8938
spec 8933 51 8939
subst 8884 8900 8886 8930 8940
subst 8884 8886 8598 8898 8941
s 8597
= 1 8883
+ 8597 0
s 8945
+ 8882 0
s 8947
= 8948 203
add0 8597
law 8950
refl 8946
law 8952
subst 8949 8945 8597 8951 8953
addS 8597 0
law 8955
subst 8884 8946 8943 8954 8956
refl 8880
law 8958
subst 8944 8880 8943 8957 8959
= 8590 203
= 8589 1
* 1 7273
+ 8963 5
+ 1 8964
* 17 8965
* 5 7251
+ 8967 17
+ 5 8968
* 122 8969
= 8970 1
* 17 8964
+ 70 8972
* 122 8968
+ 158 8974
= 8975 1
+ 8595 8972
+ 7249 8974
= 8978 8623
= 8974 1
* 17 8963
+ 8981 69
* 122 8967
+ 8983 737
= 8984 1
+ 8594 69
+ 8612 737
= 8987 8621
refl 8986
law 8989
subst 8988 69 7273 8868 8990
+ 1 737
= 8984 8992
= 8983 1
* 17 7273
* 1 8995
* 5 7956
= 8997 59
= 7956 1
* 7273 17
spec 8733 17 8734
* 69 17
= 7962 7756
refl 9002
law 9004
subst 9003 69 7273 8868 9005
= 1 7962
* 737 1
* 122 70
= 9008 9009
spec 7503 5 7504
spec 9010 17 9011
subst 9007 9002 8995 9012 9005
subst 8999 9002 9000 9006 9013
subst 8999 9000 8593 9001 9014
refl 8996
law 9016
subst 8998 8995 8593 9015 9017
* 8595 7273
spec 8711 7273 8712
* 70 7273
* 158 7251
= 9022 7252
refl 9021
law 9024
subst 9023 70 8595 8719 9025
= 1 9022
spec 8694 7273 8724
subst 9027 9021 8981 9028 9025
subst 8994 9021 9019 9026 9029
subst 8994 9019 8996 9020 9030
subst 8994 8996 8594 9018 9031
refl 8982
law 9033
subst 8993 8981 8594 9032 9034
subst 8985 8986 8610 8991 9035
+ 8967 1
* 122 9037
+ 8983 681
= 9038 9039
spec 7470 8963 7471
spec 9040 5 9041
subst 8980 8982 8610 9036 9042
refl 8977
law 9044
subst 8979 8972 8610 9043 9045
+ 1 8974
= 8975 9047
refl 8973
law 9049
subst 9048 70 8595 8719 9050
subst 8976 8977 8616 9046 9051
spec 7470 1 7471
spec 6643 8964 9053
subst 8971 8973 8616 9052 9054
subst 8971 8616 8597 8633 9055
= 8589 681
= 8588 1
+ 8964 1
+ 8968 5
= 9060 1
+ 8963 13
+ 8967 8
+ 5 9037
= 9063 9064
* 17 7276
+ 9066 8
+ 9066 1
+ 5 9068
= 9067 9069
all 9070
spec 34 8963 1229
spec 9071 1 9072
spec 9065 5 9073
+ 8963 8
+ 8967 18
= 9076 9037
refl 9075
law 9078
subst 9077 8 13 6834 9079
+ 8968 1
+ 8967 25
= 9081 9082
+ 9066 5
+ 9084 1
= 9085 9067
all 9086
spec 23 8963 1229
spec 9087 5 9088
spec 9083 1 9089
subst 9061 9075 9062 9080 9090
subst 9061 9062 8965 9074 9091
= 8588 13
= 8587 1
* 5 8604
* 17 8607
= 9096 1
+ 5 8963
spec 5956 8963 5957
* 5 8595
+ 6627 9100
* 17 7249
+ 6630 9102
= 9103 1
+ 5 9100
+ 17 9102
= 9106 25
= 9102 1
* 64 17
spec 7573 17 7574
* 59 17
* 69 122
= 9112 7756
refl 9111
law 9114
subst 9113 59 64 8687 9115
= 1 9112
spec 84 17 8697
subst 9117 9111 9100 9118 9115
subst 9108 9111 9109 9116 9119
subst 9108 9109 8963 9110 9120
refl 9105
law 9122
subst 9107 9100 8963 9121 9123
+ 1 9102
= 9103 9125
refl 9101
law 9127
subst 9126 6627 5 6653 9128
subst 9104 9105 9098 9124 9129
spec 6660 8595 6661
subst 9097 9101 9098 9130 9131
subst 9097 9098 8964 9099 9132
= 8587 70
refl 783
law 9135
subst 9134 782 8604 8838 9136
subst 9094 9095 8964 9133 9137
refl 784
law 9139
subst 9093 783 8964 9138 9140
subst 9058 9059 8965 9092 9141
refl 785
law 9143
subst 9057 784 8965 9142 9144
subst 8962 8966 8597 9056 9145
refl 786
law 9147
subst 8961 785 8597 9146 9148
subst 8591 8943 8880 8960 9149
subst 8591 8880 8598 8942 9150
subst 8591 8598 788 8879 9151
gen 9152
gen 9153
gen 9154
mp 792 8585 9155
intro 9156
* 3694 5
* 4605 1
s 9159
= 9158 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
= 58 235
imp 9168 89
all 9169
spec 5398 203 1229
spec 455 1 1229
mp 455 9171 9172
= 123 137
imp 9174 89
all 9175
imp 9176 89
imp 916 196
imp 5253 9178
spec 2733 17 2734
spec 9179 122 9180
+ 203 5
= 9182 17
spec 797 5 1229
+ 6 17
= 9185 1
+ 51 13
+ 178 5
= 1 9188
= 9188 1
+ 2533 5
= 9191 1
+ 51 18
= 9193 351
refl 8099
law 9195
subst 9194 8 13 6834 9196
+ 2533 1
+ 51 25
= 9198 9199
spec 8642 5 8643
spec 9200 1 9201
subst 9192 8099 9187 9197 9202
= 9188 13
spec 5956 51 5957
= 1 2557
= 2557 1
= 2565 203
refl 1714
law 9209
subst 9208 1713 5 2043 9210
addS 5 0
law 9212
subst 9207 1714 6 9211 9213
refl 1708
law 9215
subst 9206 1708 6 9214 9216
subst 1265 1708 1685 9205 9217
refl 7
law 9219
subst 9204 6 1685 9218 9220
subst 9190 8640 9187 9203 9221
subst 9189 7 9187 9222 9220
+ 351 5
spec 8642 1 8643
spec 8641 5 9225
= 9185 42
subst 2738 1705 351 1707 1726
refl 9182
law 9229
subst 9227 203 351 9228 9230
subst 9186 9224 9187 9226 9231
subst 9186 9187 7 9223 9232
subst 9186 7 17 1229 9233
mp 9183 9184 9234
intro 9235
mp 799 9181 9236
mp 9177 9237 1229
mp 5978 9173 9238
* 5547 5
s 8508
= 9240 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
* 3694 1
* 3693 3693
* 3693 9250
s 9251
= 9249 9252
imp 9253 89
all 9254
= 351 3693
imp 9256 89
all 9257
imp 9258 89
spec 735 760 1229
= 351 241
imp 9261 89
all 9262
imp 9263 89
imp 672 9264
imp 6143 9265
spec 679 178 1229
spec 9266 235 9267
mp 6139 9268 6174
mp 5445 9269 1229
mp 9259 9260 9270
* 236 486
s 9272
* 9273 5
s 8493
= 9274 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
* 233 17
* 233 5546
* 9283 9284
+ 9285 5
* 5547 9286
= 9287 9241
imp 9288 89
all 9289
imp 9290 89
* 256 3693
* 1658 9292
+ 9293 1
spec 9280 9294 1229
* 3694 9294
* 4605 9293
s 9297
= 9296 9298
spec 9289 9293 1229
= 9287 1
* 3694 9293
+ 9302 9249
* 5547 9285
+ 9304 9240
= 9305 1
+ 9302 9252
* 5546 5546
* 5546 9308
s 9309
+ 9304 9310
= 9311 1
* 869 9293
s 9313
+ 9302 9314
* 4518 9285
s 9316
+ 9304 9317
= 9318 1
+ 3694 869
* 9320 9293
s 9321
+ 5547 4518
* 9323 9285
s 9324
* 1 9285
s 9326
= 9325 9327
= 1 4634
= 4634 1
+ 256 178
* 9331 480
s 9332
+ 233 256
* 9334 371
s 9335
= 9336 1
+ 3693 869
s 9338
= 1 9323
+ 5547 1
+ 5546 1
s 9342
= 9341 9343
spec 11 3693 1229
spec 9344 869 9345
refl 9320
law 9347
subst 9340 9320 9339 9346 9348
= 9336 203
* 9334 1
+ 244 261
= 9351 9352
+ 236 5
* 9354 1
* 236 1
+ 9356 59
= 9355 9357
all 9358
spec 80 256 1229
spec 9359 178 9360
spec 9353 480 9361
refl 9333
law 9363
subst 9350 9332 9338 9362 9364
subst 9337 9339 9320 9349 9365
* 1 371
s 9367
= 4634 9368
+ 256 17
s 9370
= 1 9334
addS 256 17
law 9373
refl 9331
law 9375
subst 9372 9331 9371 9374 9376
= 236 203
+ 233 122
= 1 9379
refl 9370
law 9381
subst 9380 9370 137 1229 9382
refl 233
law 9384
subst 9378 137 9370 9383 9385
subst 6803 9371 9331 9377 9386
refl 4605
law 9388
subst 9369 233 9331 9387 9389
subst 9330 9333 9320 9366 9390
subst 9329 4605 9320 9391 9389
refl 9322
law 9393
subst 9328 9320 4605 9392 9394
+ 9302 9313
s 9396
+ 9304 9316
s 9398
= 9399 203
= 1 9324
* 9323 1
* 5547 1
* 4518 1
+ 9403 9404
= 9402 9405
+ 9273 5
* 9407 1
* 9273 1
+ 9409 59
= 9408 9410
all 9411
spec 80 3694 1229
spec 9412 869 9413
spec 9406 9293 9414
refl 9321
law 9416
subst 9401 9321 9396 9415 9417
refl 9397
law 9419
subst 9400 9396 9321 9418 9420
addS 9302 9313
law 9422
subst 9319 9397 9322 9421 9423
subst 9319 9322 9298 9395 9424
+ 9304 203
= 9311 9426
= 1 9316
= 9316 1
* 178 1658
* 480 9292
* 9430 9431
* 371 9284
* 1 9433
= 9434 9309
* 256 9283
= 1 9436
= 9436 1
* 178 5
* 256 9439
* 256 17
* 233 9441
= 9442 244
refl 9440
law 9444
subst 9443 9439 480 1229 9445
+ 8967 7249
+ 7273 9447
+ 5 9448
= 1 9442
= 9442 1
+ 5 7273
* 1325 9452
* 1362 7256
= 9454 1
+ 9452 9447
+ 7256 1
+ 17 8659
= 9457 9458
spec 6533 7273 6534
spec 9459 9447 9460
* 51 9452
* 122 9452
+ 9462 9463
* 51 7256
* 137 7256
+ 9465 9466
= 9467 1
+ 9452 9463
+ 7256 9466
= 9470 9457
= 9466 1
+ 7249 8967
+ 1 7274
= 8627 9474
spec 15 7249 1229
spec 9475 8967 9476
* 122 7273
+ 158 9478
* 137 7251
+ 156 9480
= 9481 1
+ 7249 9478
+ 7274 9480
= 9484 8627
= 9480 1
* 5 737
* 17 7244
= 9488 70
refl 9487
law 9490
subst 9489 737 7251 7661 9491
* 7249 17
* 7274 1
* 17 7120
= 9494 9495
spec 8695 122 8696
spec 9496 17 9497
* 158 17
* 156 122
= 9500 7756
refl 9499
law 9502
subst 9501 158 7249 7997 9503
= 1 9500
* 156 1
* 137 70
= 9506 9507
spec 7972 5 7973
spec 9508 17 9509
subst 9505 9499 9478 9510 9503
subst 9486 9499 9493 9504 9511
subst 9486 9493 9487 9498 9512
subst 9486 9487 8967 9492 9513
refl 9483
law 9515
subst 9485 9478 8967 9514 9516
+ 1 9480
= 9481 9518
refl 9479
law 9520
subst 9519 158 7249 7997 9521
subst 9482 9483 9473 9517 9522
* 137 25
+ 156 7120
= 9524 9525
* 235 8
+ 7122 6789
= 9527 9528
all 9529
spec 74 122 1229
spec 9530 5 9531
spec 9526 7273 9532
subst 9472 9479 9473 9523 9533
subst 9472 9473 9447 9477 9534
refl 9469
law 9536
subst 9471 9463 9447 9535 9537
+ 1 9466
= 9467 9539
= 9465 1
* 51 7273
+ 352 9542
+ 3578 8043
= 9544 1
+ 5 9542
+ 17 8043
= 9547 25
spec 56 7273 1229
refl 9546
law 9550
subst 9548 9542 7273 9549 9551
+ 1 8043
= 9544 9553
refl 9543
law 9555
subst 9554 352 5 8057 9556
subst 9545 9546 9452 9552 9557
spec 8064 7273 8070
subst 9541 9543 9452 9558 9559
refl 9464
law 9561
subst 9540 9462 9452 9560 9562
subst 9468 9469 9456 9538 9563
spec 8165 9452 8166
subst 9455 9464 9456 9564 9565
subst 9455 9456 9449 9461 9566
* 1325 9439
* 1362 9441
= 9569 8163
= 9441 1
* 2533 5
* 1325 17
= 9573 1
+ 352 69
+ 3578 737
= 9576 1
+ 5 69
+ 17 737
= 9579 25
refl 9578
law 9581
subst 9580 69 7273 8868 9582
= 9576 8992
refl 9575
law 9585
subst 9584 352 5 8057 9586
subst 9577 9578 9452 9583 9587
= 8144 8147
spec 6795 17 6796
spec 9589 5 9590
subst 9574 9575 9452 9588 9591
= 9441 8595
refl 9439
law 9594
subst 9593 178 2533 2578 9595
subst 9571 9572 9452 9592 9596
refl 9568
law 9598
subst 9570 9439 9452 9597 9599
* 1 9441
= 9442 9601
subst 9602 256 1325 7633 9445
subst 9451 9568 9453 9600 9603
subst 9451 9453 9449 9567 9604
subst 9450 9440 9449 9605 9445
+ 5 7249
* 2533 9607
+ 17 7274
* 1325 9609
= 9610 1
+ 7273 8967
+ 9607 9612
+ 7251 9066
+ 9609 9614
= 9615 1
+ 7249 9612
+ 5 9617
+ 7274 9614
+ 17 9619
= 9620 25
= 9619 1
+ 7273 9473
+ 7274 9066
+ 7251 9624
= 9625 8659
refl 9623
law 9627
subst 9626 9473 9447 9477 9628
+ 7274 8659
+ 7251 8627
= 9630 9631
+ 7383 8
+ 7383 1
+ 5 9634
= 9633 9635
all 9636
spec 34 7249 1229
spec 9637 7273 9638
spec 9632 8967 9639
subst 9622 9623 9448 9629 9640
refl 9618
law 9642
subst 9621 9617 9448 9641 9643
+ 9609 1
+ 17 8627
= 9645 9646
spec 6533 7249 6534
spec 9647 9612 9648
subst 9616 9618 9449 9644 9649
* 51 9607
* 17 9607
+ 9651 9652
* 51 9609
* 122 9609
+ 9654 9655
= 9656 1
+ 9607 9652
+ 9609 9655
= 9659 9645
= 9655 1
+ 69 9102
* 122 7274
+ 737 9663
= 9664 1
+ 7273 9102
+ 7251 9663
= 9667 8659
= 9663 1
* 7273 122
spec 8733 122 8734
* 737 137
= 9672 7112
refl 9112
law 9674
subst 9673 69 7273 8868 9675
= 1 9672
spec 9010 122 9011
subst 9677 9112 9102 9678 9675
subst 9669 9112 9670 9676 9679
subst 9669 9670 8967 9671 9680
refl 9666
law 9682
subst 9668 9102 8967 9681 9683
+ 1 9663
= 9664 9685
refl 9662
law 9687
subst 9686 69 7273 8868 9688
subst 9665 9666 9612 9684 9689
* 122 25
+ 737 681
= 9691 9692
spec 7470 5 7471
spec 9693 7249 9694
subst 9661 9662 9612 9690 9695
refl 9658
law 9697
subst 9660 9652 9612 9696 9698
+ 1 9655
= 9656 9700
= 9654 1
+ 352 8770
* 51 7274
+ 3578 9704
= 9705 1
+ 5 8770
+ 17 9704
= 9708 25
spec 56 7249 1229
refl 9707
law 9711
subst 9709 8770 7249 9710 9712
+ 1 9704
= 9705 9714
refl 9703
law 9716
subst 9715 352 5 8057 9717
subst 9706 9707 9607 9713 9718
spec 8064 7249 8070
subst 9702 9703 9607 9719 9720
refl 9653
law 9722
subst 9701 9651 9607 9721 9723
subst 9657 9658 9613 9699 9724
spec 9589 9607 9590
subst 9611 9653 9613 9725 9726
subst 9611 9613 9449 9650 9727
* 2533 1658
* 1325 9283
= 9730 8144
= 9283 1
* 1325 5
* 1362 17
= 9734 1
+ 352 158
+ 3578 156
= 9737 1
+ 5 158
+ 17 156
= 9740 25
refl 9739
law 9742
subst 9741 158 7249 7997 9743
+ 1 156
= 9737 9745
refl 9736
law 9747
subst 9746 352 5 8057 9748
subst 9738 9739 9607 9744 9749
spec 8165 5 8166
subst 9735 9736 9607 9750 9751
= 9283 8595
refl 1658
law 9754
subst 9753 256 1325 7633 9755
subst 9732 9733 9607 9752 9756
refl 9729
law 9758
subst 9731 1658 9607 9757 9759
* 1 9283
= 9436 9761
refl 9430
law 9763
subst 9762 178 2533 2578 9764
subst 9438 9729 9608 9760 9765
subst 9438 9608 9449 9728 9766
subst 9438 9449 9440 9606 9767
subst 9438 9440 3693 9446 9768
subst 9437 9430 3693 9769 9764
* 5546 1
= 9771 9309
= 1 9433
= 9433 1
* 480 256
* 9775 3693
* 371 233
* 9777 5546
* 1 5546
= 9778 9779
* 371 1
= 9781 9367
spec 66 480 1229
spec 9782 256 9783
refl 9776
law 9785
subst 9780 9775 3693 9784 9786
= 1 9778
* 9777 1
* 371 244
= 9789 9790
* 486 5
* 9792 1
* 486 59
= 9793 9794
all 9795
spec 86 480 1229
spec 9796 256 9797
spec 9791 3693 9798
subst 9788 9776 9431 9799 9786
subst 9774 9776 9250 9787 9800
refl 9431
law 9802
subst 9773 9431 9250 9801 9803
refl 9251
law 9805
subst 9772 9250 9431 9804 9806
subst 9435 3693 9430 9770 9807
* 9283 1
* 4518 9809
* 9436 9781
= 9810 9811
* 4564 59
* 486 1
* 241 9814
= 9813 9815
all 9816
* 236 17
* 9818 59
* 552 70
= 9819 9820
all 9821
all 9822
spec 743 178 1229
spec 9823 480 9824
spec 9817 1658 9825
spec 9812 9292 9826
subst 9429 9432 9251 9808 9827
refl 9313
law 9829
subst 9428 9313 9251 9828 9830
refl 9307
law 9832
subst 9427 9251 9313 9831 9833
subst 9312 9315 9298 9425 9834
+ 9304 1
= 9305 9836
refl 9303
law 9838
subst 9837 9249 9252 1229 9839
subst 9306 9307 9298 9835 9840
+ 9285 1
* 5547 9842
+ 9304 9403
= 9843 9844
* 9273 8
+ 9274 9409
= 9846 9847
all 9848
spec 74 3694 1229
spec 9849 9293 9850
spec 9845 1 9851
subst 9301 9303 9298 9841 9852
mp 9299 9300 9853
intro 9854
mp 9291 9295 9855
intro 9856
mp 9282 1229 9857
intro 9858
gen 9859
mp 9255 9271 9860
intro 9861
dne 9862
mp 9248 1229 9863
intro 9864
gen 9865
mp 9170 9239 9866
intro 9867
dne 9868
mp 9167 1229 9869
intro 9870
gen 9871
mp 228 1229 9872
intro 9873
dne 9874
intro 9875
intro 9876
intro 9877
intro 9878
gen 9879
gen 9880
gen 9881
gen 9882
mp 781 9157 9883
intro 9884
* 7244 69
= 9886 1
* 122 83
* 122 69
* 137 9889
= 9890 1
* 122 7572
* 156 158
= 1 9893
spec 9508 70 9509
refl 739
law 9896
subst 9894 739 9892 9895 9897
= 9890 7120
= 9889 1
* 17 158
= 1 9901
= 9901 1
= 9901 70
refl 7572
law 9905
subst 9904 70 8595 8719 9906
subst 9903 9100 8963 9121 9907
subst 9902 7572 8963 9908 9906
* 17 64
= 9478 1
* 1 69
= 9487 59
refl 9912
law 9914
subst 9913 69 7273 8868 9915
* 8595 5
spec 8711 5 8712
* 70 5
= 9499 8595
refl 9919
law 9921
subst 9920 70 8595 8719 9922
= 1 9499
spec 8694 5 8724
subst 9924 9919 9910 9925 9922
subst 9911 9919 9917 9923 9926
subst 9911 9917 9912 9918 9927
subst 9911 9912 8963 9916 9928
= 9889 681
refl 83
law 9931
subst 9930 59 64 8687 9932
subst 9900 9910 8963 9929 9933
subst 9900 8963 7572 9909 9934
refl 9888
law 9936
subst 9899 83 7572 9935 9937
subst 9891 9892 739 9898 9938
spec 7971 59 7974
subst 9887 9888 739 9939 9940
gen 9941
gen 9942
gen 9943
gen 9944
mp 744 9885 9945
intro 9946
spec 726 1 1229
mp 672 9948 1229
* 178 1
* 17 8592
s 9951
= 9950 9952
imp 9953 89
all 9954
imp 9955 89
s 59
* 6 9957
= 9958 730
spec 9954 9957 1229
s 64
* 203 9961
* 1 1
* 1 9963
s 9964
= 9962 9965
subst 2047 5 203 1229 2049
* 6 5
s 9968
* 384 9969
= 9970 1
+ 9963 9964
+ 9963 9972
+ 9963 9973
+ 1 9974
+ 1 9975
+ 1 9976
+ 51 9977
+ 51 9978
* 203 203
* 203 9980
s 9981
* 6 6
* 6 9983
s 9984
= 1 9985
= 9985 1
+ 9978 51
+ 728 729
+ 728 9989
+ 728 9990
+ 5 9991
+ 5 9992
+ 5 9993
+ 51 9994
+ 9995 51
= 9996 1
+ 9977 51
+ 51 9998
+ 9994 51
+ 51 10000
= 10001 351
= 10000 1
+ 51 9976
+ 1 10004
spec 8100 9976 8102
+ 9976 51
+ 1 10007
+ 9993 51
+ 5 10009
= 10010 8
= 10009 1
+ 51 9975
+ 1 10013
spec 8100 9975 8102
+ 9975 51
+ 1 10016
+ 9992 51
+ 5 10018
= 10019 8
= 10018 1
+ 51 9974
+ 1 10022
spec 8100 9974 8102
+ 9974 51
+ 1 10025
+ 9991 51
+ 5 10027
= 10028 8
= 10027 1
+ 51 9973
+ 9963 10031
+ 728 351
+ 728 1
+ 51 10034
= 10033 10035
+ 8592 8
+ 8592 1
+ 5 10038
= 10037 10039
all 10040
spec 34 9963 1229
spec 10041 51 10042
spec 10036 9973 10043
+ 9973 51
+ 9963 10045
+ 9990 51
+ 728 10047
= 10048 10034
= 10047 1
+ 51 9972
+ 9963 10051
spec 10036 9972 10043
+ 9972 51
+ 9963 10054
+ 9989 51
+ 728 10056
= 10057 10034
= 10056 1
+ 51 9964
+ 9963 10060
spec 10036 9964 10043
+ 9964 51
+ 9963 10063
+ 729 51
+ 728 10065
= 10066 10034
+ 729 1
+ 1 729
= 10068 10069
spec 15 9964 1229
spec 10070 51 10071
refl 10064
law 10073
subst 10067 10063 10060 10072 10074
+ 9989 1
+ 728 10068
= 10076 10077
+ 8592 5
+ 10079 1
= 10080 10037
all 10081
spec 23 9963 1229
spec 10082 9964 10083
spec 10078 51 10084
subst 10059 10064 10061 10075 10085
subst 10059 10061 10051 10062 10086
refl 10055
law 10088
subst 10058 10054 10051 10087 10089
+ 9990 1
+ 728 10076
= 10091 10092
spec 10082 9972 10083
spec 10093 51 10094
subst 10050 10055 10052 10090 10095
subst 10050 10052 10031 10053 10096
refl 10046
law 10098
subst 10049 10045 10031 10097 10099
+ 9991 1
+ 728 10091
= 10101 10102
spec 10082 9973 10083
spec 10103 51 10104
subst 10030 10046 10032 10100 10105
subst 10030 10032 10022 10044 10106
refl 10026
law 10108
subst 10029 10025 10022 10107 10109
+ 9992 1
+ 5 10101
= 10111 10112
spec 22 9974 6576
spec 10113 51 10114
subst 10021 10026 10023 10110 10115
subst 10021 10023 10013 10024 10116
refl 10017
law 10118
subst 10020 10016 10013 10117 10119
+ 9993 1
+ 5 10111
= 10121 10122
spec 22 9975 6576
spec 10123 51 10124
subst 10012 10017 10014 10120 10125
subst 10012 10014 10004 10015 10126
refl 10008
law 10128
subst 10011 10007 10004 10127 10129
+ 9994 1
+ 5 10121
= 10131 10132
spec 22 9976 6576
spec 10133 51 10134
subst 10003 10008 10005 10130 10135
subst 10003 10005 9978 10006 10136
refl 9999
law 10138
subst 10002 9998 9978 10137 10139
+ 9995 1
+ 51 10131
= 10141 10142
spec 8642 9977 8643
spec 10143 51 10144
subst 9997 9999 9979 10140 10145
s 9978
= 1 9996
+ 9978 0
s 10149
+ 9995 0
s 10151
= 10152 203
add0 9978
law 10154
refl 10150
law 10156
subst 10153 10149 9978 10155 10157
addS 9978 0
law 10159
subst 9997 10150 10147 10158 10160
refl 9988
law 10162
subst 10148 9988 10147 10161 10163
= 9985 203
= 9984 1
+ 1 9963
+ 1 10167
+ 51 10168
* 351 10169
+ 5 728
+ 5 10171
+ 51 10172
* 1685 10173
= 10174 1
+ 1 9973
+ 10169 10176
+ 5 9990
+ 10173 10178
= 10179 1
+ 10168 10176
+ 51 10181
+ 10172 10178
+ 51 10183
= 10184 351
= 10183 1
+ 10167 10176
+ 1 10187
+ 10171 10178
+ 5 10189
= 10190 8
= 10189 1
+ 9963 10176
+ 1 10193
+ 728 10178
+ 5 10195
= 10196 8
+ 728 8
+ 5 10034
= 10198 10199
spec 10041 1 10042
spec 10200 9973 10201
refl 10194
law 10203
subst 10197 10193 9975 10202 10204
+ 10171 1
= 10206 10199
spec 22 9963 6576
spec 10207 10176 10208
subst 10192 10194 9976 10205 10209
refl 10188
law 10211
subst 10191 10187 9976 10210 10212
+ 10172 1
+ 5 10206
= 10214 10215
spec 22 10167 6576
spec 10216 10176 10217
subst 10186 10188 9977 10213 10218
refl 10182
law 10220
subst 10185 10181 9977 10219 10221
+ 10173 1
+ 51 10214
= 10223 10224
spec 8642 10168 8643
spec 10225 10176 10226
subst 10180 10182 9978 10222 10227
* 51 10169
* 1 10169
+ 10229 10230
* 51 10173
* 5 10173
+ 10232 10233
= 10234 1
+ 10169 10230
+ 10173 10233
= 10237 10223
= 10233 1
* 1 10168
+ 52 10240
* 5 10172
+ 6627 10242
= 10243 1
+ 1 10240
+ 5 10242
= 10246 8
= 10242 1
* 1 10167
+ 9963 10249
* 5 10171
+ 728 10251
= 10252 10034
* 5 8
+ 728 59
= 10254 10255
spec 73 1 6681
spec 10256 9963 10257
refl 10250
law 10259
subst 10253 10249 9972 10258 10260
spec 10256 10167 10257
subst 10248 10250 9973 10261 10262
refl 10245
law 10264
subst 10247 10240 9973 10263 10265
+ 1 10242
= 10243 10267
refl 10241
law 10269
subst 10268 52 1 6689 10270
subst 10244 10245 10176 10266 10271
spec 6696 10168 6697
subst 10239 10241 10176 10272 10273
refl 10236
law 10275
subst 10238 10230 10176 10274 10276
+ 1 10233
= 10234 10278
= 10232 1
* 51 10168
+ 8767 10281
* 51 10172
+ 8767 10283
= 10284 1
+ 51 10281
+ 51 10283
= 10287 351
= 10283 1
* 51 10167
+ 55 10290
* 51 10171
+ 352 10292
= 10293 1
+ 1 10290
+ 5 10292
= 10296 8
= 10292 1
* 51 9963
+ 55 10299
* 51 728
+ 352 10301
= 10302 1
+ 1 10299
+ 5 10301
= 10305 8
spec 56 9963 1229
refl 10304
law 10308
subst 10306 10299 9963 10307 10309
+ 1 10301
= 10302 10311
refl 10300
law 10313
subst 10312 55 1 7179 10314
subst 10303 10304 10167 10310 10315
spec 8068 1 8069
spec 8067 9963 10317
subst 10298 10300 10167 10316 10318
refl 10295
law 10320
subst 10297 10290 10167 10319 10321
+ 1 10292
= 10293 10323
refl 10291
law 10325
subst 10324 55 1 7179 10326
subst 10294 10295 10168 10322 10327
spec 8067 10167 10317
subst 10289 10291 10168 10328 10329
refl 10286
law 10331
subst 10288 10281 10168 10330 10332
+ 1 10283
= 10284 10334
refl 10282
law 10336
subst 10335 8767 51 8782 10337
subst 10285 10286 10169 10333 10338
spec 8789 10168 8790
subst 10280 10282 10169 10339 10340
refl 10231
law 10342
subst 10279 10229 10169 10341 10343
subst 10235 10236 10177 10277 10344
spec 6795 1 6796
spec 6794 10169 10346
subst 10175 10231 10177 10345 10347
subst 10175 10177 9978 10228 10348
* 351 9980
* 1685 9983
= 10351 6792
= 9983 1
* 351 351
* 1685 1685
= 10355 1
+ 351 10167
spec 8641 10167 9225
* 1 351
+ 8787 10359
* 51 1685
* 5 1685
+ 10361 10362
= 10363 1
+ 351 10359
+ 1685 10362
= 10366 8640
= 10362 1
+ 52 9963
+ 6627 728
+ 1 728
= 10370 10371
refl 10369
law 10373
subst 10372 52 1 6689 10374
spec 6696 1 6697
subst 10368 10369 10167 10375 10376
refl 10365
law 10378
subst 10367 10359 10167 10377 10379
+ 1 10362
= 10363 10381
= 10361 1
+ 8767 352
= 10384 1
+ 51 55
+ 51 352
= 10387 351
refl 10386
law 10389
subst 10388 55 1 7179 10390
+ 1 352
= 10384 10392
refl 8788
law 10394
subst 10393 8767 51 8782 10395
subst 10385 10386 351 10391 10396
spec 8789 1 8790
subst 10383 8788 351 10397 10398
refl 10360
law 10400
subst 10382 8787 351 10399 10401
subst 10364 10365 10357 10380 10402
spec 6794 351 10346
subst 10356 10360 10357 10403 10404
subst 10356 10357 10169 10358 10405
* 351 203
* 1685 6
= 10408 6792
refl 10407
law 10410
subst 10409 203 351 9228 10411
* 1 6
= 9983 10413
refl 9980
law 10415
subst 10414 203 351 9228 10416
subst 10353 10407 10354 10412 10417
subst 10353 10354 10169 10406 10418
refl 10350
law 10420
subst 10352 9980 10169 10419 10421
* 1 9983
= 9984 10423
refl 9981
law 10425
subst 10424 203 351 9228 10426
subst 10166 10350 10170 10422 10427
subst 10166 10170 9978 10349 10428
refl 9982
law 10430
subst 10165 9981 9978 10429 10431
subst 9987 10147 9988 10164 10432
subst 9987 9988 9979 10146 10433
subst 9986 9982 9979 10434 10431
+ 51 351
+ 51 10167
* 10436 10437
+ 51 1685
+ 51 10171
* 10439 10440
= 10441 1
+ 1 10176
+ 51 10443
+ 10437 10444
+ 5 10178
+ 51 10446
+ 10440 10447
= 10448 1
+ 10167 10444
+ 51 10450
+ 10171 10447
+ 51 10452
= 10453 351
= 10452 1
+ 9963 10444
+ 1 10456
+ 728 10447
+ 5 10458
= 10459 8
= 10458 1
+ 9963 10443
+ 51 10462
+ 728 10446
+ 51 10464
= 10465 351
= 10464 1
spec 10200 10176 10201
subst 10467 10194 9976 10205 10468
refl 10463
law 10470
subst 10466 10462 9976 10469 10471
spec 10036 10443 10043
subst 10461 10463 10004 10472 10473
refl 10457
law 10475
subst 10460 10456 10004 10474 10476
spec 10207 10444 10208
subst 10455 10457 10005 10477 10478
subst 10455 10005 9978 10006 10479
refl 10451
law 10481
subst 10454 10450 9978 10480 10482
+ 10440 1
+ 51 10206
= 10484 10485
spec 8642 10167 8643
spec 10486 10444 10487
subst 10449 10451 9979 10483 10488
* 51 10437
* 351 10437
+ 10490 10491
* 51 10440
* 1685 10440
+ 10493 10494
= 10495 1
+ 10437 10491
+ 10440 10494
= 10498 10484
= 10494 1
+ 1 9972
+ 10437 10501
+ 5 9989
+ 10440 10503
= 10504 1
+ 10167 10501
+ 51 10506
+ 10171 10503
+ 51 10508
= 10509 351
= 10508 1
+ 9963 10501
+ 1 10512
+ 728 10503
+ 5 10514
= 10515 8
spec 10200 9972 10201
refl 10513
law 10518
subst 10516 10512 10176 10517 10519
spec 10207 10501 10208
subst 10511 10513 10443 10520 10521
refl 10507
law 10523
subst 10510 10506 10443 10522 10524
spec 10486 10501 10487
subst 10505 10507 10444 10525 10526
* 1 10437
+ 10490 10528
* 5 10440
+ 10493 10530
= 10531 1
+ 10437 10528
+ 10440 10530
= 10534 10484
= 10530 1
+ 52 10249
+ 6627 10251
= 10538 1
+ 1 10249
+ 5 10251
= 10541 8
refl 10540
law 10543
subst 10542 10249 9972 10258 10544
+ 1 10251
= 10538 10546
refl 10537
law 10548
subst 10547 52 1 6689 10549
subst 10539 10540 10501 10545 10550
spec 6696 10167 6697
subst 10536 10537 10501 10551 10552
refl 10533
law 10554
subst 10535 10528 10501 10553 10555
+ 1 10530
= 10531 10557
= 10493 1
+ 8767 10290
+ 8767 10292
= 10561 1
+ 51 10290
+ 51 10292
= 10564 351
refl 10563
law 10566
subst 10565 10290 10167 10319 10567
= 10561 10323
refl 10560
law 10570
subst 10569 8767 51 8782 10571
subst 10562 10563 10437 10568 10572
spec 8789 10167 8790
subst 10559 10560 10437 10573 10574
refl 10529
law 10576
subst 10558 10490 10437 10575 10577
subst 10532 10533 10502 10556 10578
spec 6794 10437 10346
subst 10500 10529 10502 10579 10580
subst 10500 10502 10444 10527 10581
refl 10497
law 10583
subst 10499 10491 10444 10582 10584
+ 1 10494
= 10495 10586
refl 10492
law 10588
subst 10587 10490 10437 10575 10589
subst 10496 10497 10445 10585 10590
* 10439 1
+ 55 6792
= 10592 10593
spec 6795 351 6796
spec 10594 10437 10595
subst 10442 10492 10445 10591 10596
subst 10442 10445 9979 10489 10597
* 203 1
s 10599
* 10436 10600
* 10439 9969
= 10602 10592
= 9969 1
+ 10167 51
+ 10171 51
= 10606 1
+ 51 9963
+ 1 10608
spec 8100 9963 8102
+ 9963 51
+ 1 10611
+ 728 51
+ 5 10613
= 10614 8
= 10034 10371
spec 15 9963 1229
spec 10616 51 10617
refl 10612
law 10619
subst 10615 10611 10608 10618 10620
spec 10207 51 10208
subst 10607 10612 10609 10621 10622
subst 10607 10609 10437 10610 10623
s 10167
= 1 10606
+ 10167 0
s 10627
+ 10171 0
s 10629
= 10630 203
add0 10167
law 10632
refl 10628
law 10634
subst 10631 10627 10167 10633 10635
addS 10167 0
law 10637
subst 10607 10628 10625 10636 10638
refl 10605
law 10640
subst 10626 10605 10625 10639 10641
= 9969 203
= 9968 1
* 351 1
* 1685 5
= 10646 1
+ 55 9963
+ 352 728
= 10649 10371
refl 10648
law 10651
subst 10650 55 1 7179 10652
spec 6794 1 10346
subst 10647 10648 10167 10653 10654
= 9968 64
refl 10599
law 10657
subst 10656 203 351 9228 10658
subst 10644 10645 10167 10655 10659
refl 10600
law 10661
subst 10643 10599 10167 10660 10662
subst 10604 10625 10605 10642 10663
subst 10604 10605 10437 10624 10664
refl 10601
law 10666
subst 10603 10600 10437 10665 10667
* 1 9969
= 9970 10669
s 203
= 384 1
+ 351 51
+ 1685 51
= 10674 1
+ 51 1705
+ 51 1708
= 10677 351
refl 10676
law 10679
subst 10678 1705 351 1707 10680
spec 8641 51 9225
subst 10675 10676 10436 10681 10682
s 351
= 1 10674
+ 351 0
s 10686
+ 1685 0
s 10688
= 10689 203
add0 351
law 10691
refl 10687
law 10693
subst 10690 10686 351 10692 10694
addS 351 0
law 10696
subst 10675 10687 10684 10695 10697
refl 10673
law 10699
subst 10685 10673 10684 10698 10700
= 384 203
refl 10671
law 10703
subst 10702 203 351 9228 10704
subst 10672 10684 10673 10701 10705
subst 10672 10673 10436 10683 10706
* 10671 10600
refl 10708
law 10709
subst 10670 10671 10436 10707 10710
subst 9971 10601 10438 10668 10711
subst 9971 10438 9979 10598 10712
subst 9971 9979 9982 10435 10713
subst 9966 203 5 9967 10714
mp 9959 9960 10715
intro 10716
mp 9956 1229 10717
intro 10718
gen 10719
mp 206 9949 10720
intro 10721
dne 10722
intro 10723
gen 10724
mp 736 9947 10725
intro 10726
spec 208 1 1229
= 0 1
imp 10729 89
imp 672 10730
spec 199 0 1229
spec 10731 1 10732
mp 672 10733 1229
subst 1133 1 0 1229 8489
mp 10729 10734 10735
intro 10736
mp 202 10728 10737
intro 10738
gen 10739
mp 727 10727 10740
intro 10741
= 8 256
imp 10743 89
all 10744
imp 10745 89
imp 10746 711
imp 672 10747
all 10748
imp 10749 715
imp 10750 89
imp 10751 89
imp 672 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 723 10757
all 10758
= 8 0
imp 10760 89
all 10761
imp 10762 89
imp 10763 711
imp 672 10764
all 10765
imp 10766 210
imp 10767 89
imp 10768 89
imp 672 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
ind 723
= 59 178
imp 10776 89
all 10777
imp 10778 89
imp 10763 10779
imp 672 10780
all 10781
imp 112 89
imp 10782 10783
imp 10784 89
imp 10785 89
imp 455 10786
imp 10787 89
spec 10772 203 1229
mp 455 1229 9172
= 351 0
imp 10791 89
all 10792
imp 10793 89
spec 191 0 1229
spec 1228 1 1230
spec 1227 0 10796
mp 672 10797 1229
mp 10763 10798 1229
mp 10794 10795 10799
intro 10800
dne 10801
intro 10802
intro 10803
gen 10804
mp 10782 1229 10805
mp 112 10806 2718
intro 10807
mp 10785 10790 10808
intro 10809
mp 10788 10789 10810
intro 10811
mp 10774 10775 10812
= 8 233
imp 10814 89
all 10815
imp 10816 89
imp 10817 711
imp 672 10818
all 10819
imp 916 89
imp 10820 10821
imp 10822 89
imp 10823 89
imp 672 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
* 5 178
= 351 10830
imp 10831 89
all 10832
imp 10833 89
* 17 256
= 59 10835
imp 10836 89
all 10837
imp 10838 89
imp 10746 10839
imp 672 10840
all 10841
= 123 10830
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10842 10847
imp 10848 89
imp 10849 89
imp 10834 10850
imp 10851 89
spec 10827 10413 1229
= 351 178
imp 10854 89
all 10855
imp 10856 89
spec 679 1 1229
spec 678 6 10858
mp 672 10859 1229
spec 455 5 1229
mp 10857 10860 10861
mp 10834 1229 10862
= 1 178
imp 10864 89
= 70 122
imp 10866 89
all 10867
imp 10868 89
= 70 158
imp 10870 89
all 10871
imp 10872 89
imp 10869 10873
spec 692 1 1229
spec 691 5 10875
spec 10874 178 10876
imp 752 379
imp 672 10878
spec 10879 1 1229
mp 672 10880 1229
spec 694 17 8472
spec 219 178 8470
mp 10746 10883 1229
mp 10865 10884 1229
mp 273 10882 10885
mp 707 10881 10886
mp 711 10877 10887
mp 10839 1229 10888
intro 10889
= 64 10830
spec 10837 5 1229
= 8595 10835
subst 1133 1 178 1229 8489
* 1 256
= 261 10895
spec 66 178 1229
spec 10896 5 10897
subst 10893 178 1 10894 10898
mp 10891 10892 10899
intro 10900
mp 10839 1229 10901
intro 10902
mp 10865 10890 10903
intro 10904
dne 10905
intro 10906
intro 10907
gen 10908
mp 10842 1229 10909
= 8 10830
imp 10911 89
all 10912
imp 10913 89
spec 5059 1 5060
spec 6096 10413 10915
mp 131 10916 1229
spec 702 1 1229
spec 701 6 10918
mp 10857 10919 10861
mp 10914 10917 10920
mp 10846 10910 10921
intro 10922
mp 10849 10863 10923
intro 10924
mp 10852 10853 10925
intro 10926
intro 10927
mp 131 1229 1229
intro 10929
intro 10930
mp 716 1229 10931
intro 10932
dne 10933
mp 131 10928 10934
intro 10935
mp 714 1229 1229
intro 10937
intro 10938
mp 716 1229 10939
intro 10940
dne 10941
mp 714 10936 10942
intro 10943
mp 717 1229 1229
intro 10945
intro 10946
mp 719 1229 10947
intro 10948
dne 10949
mp 717 10944 10950
intro 10951
mp 719 1229 5231
intro 10953
dne 10954
mp 672 10952 10955
intro 10956
mp 720 10957 1229
mp 10829 1229 10958
intro 10959
gen 10960
mp 722 1229 10961
intro 10962
dne 10963
intro 10964
gen 10965
mp 10759 10813 10966
gen 10967
mp 725 10742 10968
intro 10969
+ 6630 1
= 10971 69
imp 10972 89
all 10973
imp 10974 89
= 25 6630
imp 10976 89
all 10977
imp 10978 89
= 123 7456
imp 10980 89
all 10981
imp 10982 89
+ 7456 1
= 10984 5
imp 10985 89
all 10986
imp 10987 89
imp 10988 131
imp 10983 10989
spec 6097 6627 6098
spec 10990 59 10991
= 5 6627
spec 1847 6627 1848
= 1 6630
refl 6627
law 10996
subst 10995 6627 5 6653 10997
mp 10993 10994 10998
mp 10979 10992 10999
= 10984 158
imp 11001 89
all 11002
imp 11003 89
imp 672 11004
imp 8283 11005
= 157 7467
imp 11007 89
all 11008
imp 11009 89
imp 118 11010
imp 2627 11011
all 11012
= 2144 122
imp 11014 89
all 11015
imp 11016 89
* 235 17
+ 11018 1
= 11019 158
imp 11020 89
all 11021
imp 11022 89
imp 118 11023
imp 11017 11024
all 11025
all 11026
spec 167 5 1229
spec 11027 5 11028
spec 11013 51 11029
spec 11006 1 11030
mp 5266 11031 5268
mp 672 11032 1229
mp 10975 11000 11033
intro 11034
gen 11035
gen 11036
mp 703 10970 11037
intro 11038
+ 2557 1
= 11040 1708
imp 11041 89
all 11042
imp 11043 89
= 2499 18
imp 11045 89
all 11046
imp 11047 89
imp 11048 2119
all 11049
spec 176 5 1229
spec 11050 1 11051
spec 174 51 11052
= 179 1708
imp 11054 89
all 11055
imp 11056 89
= 11040 178
imp 11058 89
all 11059
imp 11060 89
+ 2562 1
= 11062 256
imp 11063 89
all 11064
imp 11065 89
= 11062 5
imp 11067 89
all 11068
imp 11069 89
imp 1247 11070
imp 11066 11071
+ 2483 1
= 11073 17
imp 11074 89
all 11075
imp 11076 89
= 11073 5
imp 11078 89
all 11079
imp 11080 89
imp 118 11081
imp 11077 11082
all 11083
spec 135 1708 1229
spec 11084 6 11085
spec 11072 1705 11086
= 1708 6
imp 9207 11070
spec 120 1708 1229
spec 11089 6 11090
subst 10864 6 1685 9218 1270
subst 9207 1685 6 11092 9205
mp 11088 11091 11093
mp 11061 11087 11094
= 7 1708
imp 11096 89
all 11097
imp 11098 89
= 424 178
imp 11100 89
all 11101
imp 11102 89
imp 196 1247
imp 11103 11104
spec 1260 203 1261
spec 11105 1705 11106
mp 183 11107 1229
= 203 1705
spec 2739 1705 2740
subst 1709 1705 351 1707 1725
subst 2738 351 1705 11111 9228
mp 11109 11110 11112
mp 11099 11108 11113
mp 11057 11095 11114
mp 11044 11053 11115
intro 11116
gen 11117
gen 11118
mp 696 11039 11119
intro 11120
= 7120 737
imp 11122 89
all 11123
imp 11124 89
* 122 64
= 11126 69
spec 11123 64 1229
* 137 7273
= 11129 1
* 681 5
* 7467 17
= 11132 8595
refl 11131
law 11134
subst 11133 681 17 1229 11135
= 1 11132
spec 7972 1 7973
spec 7502 5 11138
subst 11137 11131 11126 11139 11135
subst 11130 11131 69 11136 11140
mp 11127 11128 11141
intro 11142
mp 11125 1229 11143
intro 11144
gen 11145
mp 684 1229 11146
intro 11147
dne 11148
intro 11149
gen 11150
gen 11151
gen 11152
mp 693 11121 11153
intro 11154
+ 8767 1
= 11156 69
imp 11157 89
all 11158
imp 11159 89
= 351 8767
imp 11161 89
all 11162
imp 11163 89
= 11156 5
imp 11165 89
all 11166
imp 11167 89
imp 11168 672
imp 11164 11169
spec 1228 8767 1230
spec 11170 59 11171
= 51 8767
imp 1623 672
spec 120 51 1229
spec 11174 8767 11175
= 1 8767
refl 8767
law 11178
subst 11177 8767 51 8782 11179
mp 11173 11176 11180
mp 11164 11172 11181
= 11156 158
imp 11183 89
all 11184
imp 11185 89
imp 672 11186
imp 854 11187
= 6154 7467
imp 11189 89
all 11190
imp 11191 89
imp 118 11192
imp 748 11193
all 11194
spec 6169 5 6170
spec 11195 51 11196
spec 11188 1 11197
mp 668 11198 1229
mp 672 11199 1229
mp 11160 11182 11200
intro 11201
intro 11202
gen 11203
gen 11204
mp 680 11155 11205
intro 11206
= 0 359
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 357 11212
imp 11213 89
imp 582 381
all 11215
= 0 394
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 392 11221
imp 11222 89
imp 11216 11223
imp 11216 89
= 0 408
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 407 11230
imp 11231 89
imp 11225 11232
imp 11233 89
imp 11224 11234
imp 11235 89
imp 5298 11236
imp 370 11237
all 11238
all 11239
imp 11214 89
imp 11240 11241
imp 11242 89
imp 11243 89
imp 11214 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
spec 661 0 1229
* 51 0
s 11251
= 351 11252
imp 11253 89
all 11254
imp 11255 89
* 1 11252
+ 11257 0
= 0 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11256 11263
imp 11264 89
* 178 0
s 11266
= 7 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 5
= 0 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
* 386 0
s 11281
= 385 11282
imp 11283 89
all 11284
imp 11285 89
* 1 11282
+ 11287 6
= 0 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11286 11293
imp 11294 89
imp 1052 11295
= 7 11282
imp 11297 89
all 11298
imp 11299 89
+ 11287 5
= 0 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11300 11306
imp 11307 89
imp 1053 11308
imp 11309 89
imp 11296 11310
imp 11311 89
imp 11280 11312
imp 370 11313
all 11314
all 11315
imp 11265 89
imp 11316 11317
imp 11318 89
imp 11319 89
imp 11265 11320
imp 11321 89
spec 11247 0 1229
+ 51 0
= 11324 11252
spec 11254 0 1229
= 11324 1
= 1 11252
= 11252 203
mul0 51
law 11330
refl 11252
law 11332
subst 11329 11251 0 11331 11333
subst 11328 11252 51 11334 11333
add0 51
law 11336
subst 11327 51 11252 11335 11337
mp 11325 11326 11338
intro 11339
mp 11256 1229 11340
* 0 11252
+ 11342 0
= 0 11343
spec 11260 0 1229
= 1 11343
= 11343 1
+ 0 0
add0 0
law 11349
= 11343 1711
= 11342 1
* 0 51
spec 49 51 1229
= 11342 48
refl 11342
law 11356
subst 11355 11252 51 11334 11357
subst 11352 11353 0 11354 11358
refl 11343
law 11360
subst 11351 11342 0 11359 11361
subst 11347 11348 0 11350 11362
subst 11346 11343 0 11363 11361
mp 11344 11345 11364
intro 11365
mp 11262 11341 11366
intro 11367
mp 11265 1229 11368
mp 11316 1229 5326
mp 11265 11370 11368
intro 11371
mp 11319 11369 11372
intro 11373
mp 11322 11323 11374
intro 11375
mp 11249 11250 11376
intro 11377
gen 11378
mp 664 11207 11379
intro 11380
imp 1130 114
imp 3183 11382
all 11383
all 11384
imp 633 11385
all 11386
= 234 353
imp 11388 89
all 11389
imp 11390 89
+ 358 137
= 17 11392
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 11391 11397
imp 11398 89
imp 11399 89
imp 1564 11400
imp 11401 89
imp 11402 89
imp 366 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 1564 437
imp 11412 89
imp 11413 89
imp 366 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 114
imp 11411 11423
all 11424
all 11425
ind 633
imp 1589 201
spec 450 17 1229
spec 11428 1 11429
mp 11422 11430 1229
subst 1133 1 0 11431 8489
spec 11428 5 11429
mp 11411 11433 1229
subst 1846 0 1 11432 11434
intro 11435
intro 11436
gen 11437
gen 11438
mp 11426 11427 11439
= 17 203
imp 3094 11441
imp 3186 1846
imp 11443 89
imp 11442 11444
imp 11445 89
imp 11446 89
imp 1907 11447
imp 11448 89
imp 11449 89
all 11450
imp 639 380
imp 375 11452
all 11453
imp 11454 204
imp 11454 89
imp 11456 114
imp 11457 89
imp 11455 11458
imp 11459 89
imp 11460 89
imp 1967 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 3022 11466
imp 490 587
all 11468
imp 11469 204
imp 11469 89
imp 11471 114
imp 11472 89
imp 11470 11473
imp 11474 89
imp 11475 89
imp 1995 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 3199 11481
all 11482
spec 604 122 1229
spec 11483 17 11484
spec 11467 5 11485
mp 3183 11486 1229
imp 11454 11441
imp 11456 1846
imp 11489 89
imp 11488 11490
imp 11491 89
imp 11492 89
imp 1967 11493
imp 11494 89
imp 11495 89
all 11496
imp 3733 1535
all 11498
all 11499
* 2963 5
s 11501
= 424 11502
imp 11503 89
all 11504
imp 11505 89
* 1 11502
+ 11507 122
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11506 11513
imp 11514 89
imp 11515 89
imp 11500 11516
imp 11517 89
imp 11518 89
imp 366 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 3466 204
imp 3468 114
imp 11529 89
imp 11528 11530
imp 11531 89
imp 11532 89
imp 11527 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 3084 11538
imp 485 1535
all 11540
all 11541
imp 11542 519
imp 11543 89
imp 11544 89
imp 366 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 534 2302
all 11554
all 11555
imp 11556 567
imp 11557 89
imp 11558 89
imp 366 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 539 587
all 11568
imp 11569 204
imp 11569 89
imp 11571 114
imp 11572 89
imp 11570 11573
imp 11574 89
imp 11575 89
imp 11567 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11553 11581
all 11582
spec 604 137 1229
spec 11583 122 11584
spec 11539 5 11585
mp 2998 11586 1229
= 122 17
mp 11489 1229 1229
intro 11589
intro 11590
mp 11491 1229 11591
intro 11592
dne 11593
mp 11456 11594 1229
subst 1629 17 1 11595 1631
= 1657 11502
imp 11597 89
all 11598
imp 11599 89
+ 11507 235
= 17 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
imp 11608 89
imp 11500 11609
imp 11610 89
imp 11611 89
imp 366 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11527 1846
imp 11620 11621
= 179 1476
imp 11623 89
all 11624
imp 11625 89
imp 11626 2302
all 11627
all 11628
* 3025 5
s 11630
= 234 11631
imp 11632 89
all 11633
imp 11634 89
* 1 11631
+ 11636 137
= 17 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11635 11642
imp 11643 89
imp 11644 89
imp 11629 11645
imp 11646 89
imp 11647 89
imp 366 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
= 424 11631
imp 11657 89
all 11658
imp 11659 89
+ 11636 122
= 17 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 11668 89
imp 11629 11669
imp 11670 89
imp 11671 89
imp 366 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 114
imp 11656 11681
all 11682
spec 11683 5 1229
spec 11622 1 11684
mp 1943 11685 1229
mp 1967 11686 1229
subst 1846 1 17 11596 11687
= 122 6
imp 11454 11689
= 122 5
imp 11456 11691
imp 11692 89
imp 11690 11693
mp 11692 1229 1229
intro 11695
intro 11696
mp 11694 1229 11697
intro 11698
dne 11699
mp 11456 11700 1229
subst 5753 5 17 11688 11701
mp 11588 1229 11702
intro 11703
mp 11488 1229 1229
intro 11705
intro 11706
mp 11491 1229 11707
intro 11708
dne 11709
mp 11454 11710 1229
subst 1629 17 203 11711 1631
= 178 203
subst 11713 5 1 11687 1270
subst 1265 203 17 11712 11714
mp 11690 1229 1229
intro 11716
intro 11717
mp 11694 1229 11718
intro 11719
dne 11720
mp 11454 11721 1229
subst 5753 6 17 11715 11722
mp 11588 1229 11723
intro 11724
mp 11456 11704 11725
intro 11726
dne 11727
intro 11728
mp 11492 1229 1229
intro 11730
intro 11731
mp 11494 1229 11732
intro 11733
dne 11734
mp 11492 11729 11735
intro 11736
mp 1967 1229 1229
intro 11738
intro 11739
mp 11494 1229 11740
intro 11741
dne 11742
mp 1967 11737 11743
intro 11744
mp 11495 11745 1229
mp 11588 1229 11746
intro 11747
gen 11748
mp 11497 11587 11749
intro 11750
dne 11751
intro 11752
mp 11446 1229 1229
intro 11754
intro 11755
mp 11448 1229 11756
intro 11757
dne 11758
mp 11446 11753 11759
intro 11760
mp 1907 1229 1229
intro 11762
intro 11763
mp 11448 1229 11764
intro 11765
dne 11766
mp 1907 11761 11767
intro 11768
mp 11449 11769 1229
mp 37 1229 11770
intro 11771
gen 11772
mp 11451 11487 11773
intro 11774
dne 11775
intro 11776
intro 11777
gen 11778
gen 11779
intro 11780
gen 11781
mp 11387 11440 11782
gen 11783
mp 635 11381 11784
intro 11785
imp 11451 89
= 122 203
imp 11454 11788
= 122 1
imp 11456 11790
imp 11791 89
imp 11789 11792
imp 11793 89
imp 11794 89
imp 1967 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
s 9818
= 7 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 5
= 122 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
imp 11814 89
all 11815
imp 3498 89
all 11817
imp 11818 89
all 11819
spec 478 5 1229
spec 11820 1 11821
spec 476 122 11822
= 137 203
imp 3466 11824
imp 3468 5753
imp 11826 89
imp 11825 11827
imp 11828 89
imp 11829 89
imp 11527 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
spec 11833 1 1229
= 137 359
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 357 11841
imp 11842 89
= 480 295
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 293 11848
imp 11849 89
= 480 394
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 392 11855
imp 11856 89
imp 1155 11857
= 480 408
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 407 11863
imp 11864 89
imp 1157 11865
imp 11866 89
imp 11858 11867
imp 11868 89
imp 11850 11869
imp 1853 11870
all 11871
all 11872
= 179 1858
imp 11874 89
all 11875
imp 11876 89
+ 1863 17
= 137 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 11873 11886
imp 11887 89
imp 11888 89
imp 11843 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
spec 1965 17 1229
= 351 3579
imp 11896 89
all 11897
imp 11898 89
+ 3584 0
= 122 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
* 386 137
s 11908
= 385 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 6
= 235 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 541 11922
= 7 11909
imp 11924 89
all 11925
imp 11926 89
+ 11914 5
= 235 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11927 11933
imp 11934 89
imp 543 11935
imp 11936 89
imp 11923 11937
imp 11938 89
imp 1025 11939
imp 534 11940
all 11941
all 11942
imp 11943 11815
imp 11944 89
imp 11945 89
imp 11907 11946
imp 11947 89
spec 11892 5 1229
mp 11907 1229 1229
= 424 2963
imp 11951 89
all 11952
imp 11953 89
* 1059 235
s 11955
= 385 11956
imp 11957 89
all 11958
imp 11959 89
* 1 11956
+ 11961 6
= 480 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11960 11967
imp 11968 89
imp 2428 11969
= 7 11956
imp 11971 89
all 11972
imp 11973 89
+ 11961 5
= 480 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 2430 11982
imp 11983 89
imp 11970 11984
imp 11985 89
imp 4603 11986
imp 11954 11987
* 386 480
s 11989
= 385 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 6
= 371 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 1482 12003
= 7 11990
imp 12005 89
all 12006
imp 12007 89
+ 11995 5
= 371 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 12008 12014
imp 12015 89
imp 1484 12016
imp 12017 89
imp 12004 12018
imp 12019 89
imp 883 12020
imp 3029 12021
all 12022
spec 12023 5 1229
spec 11988 1 12024
= 2652 1095
imp 12026 89
all 12027
imp 12028 89
imp 4844 1247
imp 5110 12030
spec 1260 480 1261
spec 12031 481 12032
mp 534 12033 1229
spec 112 480 1229
mp 12029 12034 12035
mp 1099 12025 12036
mp 1025 12037 1229
intro 12038
intro 12039
gen 12040
gen 12041
mp 11943 1229 12042
mp 11814 12043 1229
intro 12044
mp 11945 11950 12045
intro 12046
mp 11948 11949 12047
intro 12048
mp 11894 11895 12049
intro 12050
mp 1967 1229 12051
* 1103 17
s 12053
= 385 12054
imp 12055 89
all 12056
imp 12057 89
* 1 12054
+ 12059 6
= 122 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12058 12065
imp 12066 89
= 234 12054
imp 12068 89
all 12069
imp 12070 89
+ 12059 137
= 122 12072
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 12071 12077
imp 12078 89
* 2971 122
s 12080
= 1657 12081
imp 12082 89
all 12083
imp 12084 89
* 1 12081
+ 12086 235
= 137 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12085 12092
imp 12093 89
= 7 12081
imp 12095 89
all 12096
imp 12097 89
+ 12086 5
= 137 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12098 12104
imp 12105 89
imp 12106 5753
imp 12094 12107
* 3033 137
s 12109
= 179 12110
imp 12111 89
all 12112
imp 12113 89
* 1 12110
+ 12115 17
= 235 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12114 12121
imp 12122 89
= 7 12110
imp 12124 89
all 12125
imp 12126 89
+ 12115 5
= 235 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12127 12133
imp 12134 89
imp 12135 114
imp 12123 12136
all 12137
imp 4603 114
imp 4591 12139
all 12140
all 12141
= 371 324
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 322 12147
imp 12148 89
= 371 336
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 335 12154
imp 12155 89
imp 12156 114
imp 12149 12157
all 12158
all 12159
all 12160
spec 349 17 1229
spec 12161 5 12162
spec 12142 233 12163
spec 12138 122 12164
spec 12108 203 12165
mp 12079 12166 1229
imp 11454 12067
= 7 12054
imp 12169 89
all 12170
imp 12171 89
+ 12059 5
= 122 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
imp 11456 12180
imp 12181 89
imp 12168 12182
= 1657 236
imp 12184 89
all 12185
imp 12186 89
= 4382 481
imp 12188 89
all 12189
imp 12190 89
* 481 122
s 12192
= 7 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 5
= 137 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
= 385 12081
imp 12207 89
all 12208
imp 12209 89
+ 12086 6
= 137 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12210 12216
imp 12217 89
imp 3466 12218
imp 3468 12106
imp 12220 89
imp 12219 12221
imp 12222 89
imp 12206 12223
imp 12191 12224
imp 1099 11940
all 12226
spec 12227 137 1229
spec 12225 1 12228
spec 102 233 1229
mp 12187 12229 12230
mp 11814 12231 1229
mp 12168 1229 1229
intro 12233
intro 12234
mp 12183 12232 12235
intro 12236
dne 12237
mp 11454 12238 1229
mp 12067 12167 12239
intro 12240
mp 11789 1229 12241
spec 12108 1 12165
mp 12079 12243 1229
mp 12181 1229 1229
intro 12245
intro 12246
mp 12183 12232 12247
intro 12248
dne 12249
mp 11456 12250 1229
mp 12180 12244 12251
intro 12252
mp 11791 12242 12253
intro 12254
mp 11794 12052 12255
intro 12256
mp 11797 11836 12257
intro 12258
mp 11835 1229 12259
intro 12260
gen 12261
mp 11816 11823 12262
intro 12263
dne 12264
intro 12265
mp 518 1229 1229
intro 12267
intro 12268
mp 520 1229 12269
intro 12270
dne 12271
mp 518 12266 12272
intro 12273
mp 502 1229 1229
intro 12275
intro 12276
mp 520 1229 12277
intro 12278
dne 12279
mp 502 12274 12280
intro 12281
mp 521 1229 1229
intro 12283
intro 12284
mp 523 1229 12285
intro 12286
dne 12287
mp 521 12282 12288
intro 12289
mp 523 1229 4336
intro 12291
dne 12292
mp 366 12290 12293
intro 12294
mp 524 12295 1229
mp 11800 1229 12296
intro 12297
gen 12298
mp 526 1229 12299
intro 12300
dne 12301
mp 11787 1229 12302
intro 12303
gen 12304
mp 529 1229 12305
intro 12306
dne 12307
intro 12308
gen 12309
gen 12310
gen 12311
mp 605 11786 12312
intro 12313
imp 311 89
all 12315
+ 831 5
= 12317 17
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 335 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
* 203 5
spec 467 12328 1229
spec 12327 17 12329
imp 343 89
all 12331
imp 12332 89
spec 12331 1 1229
= 12317 235
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 335 12339
imp 12340 89
imp 12341 343
* 761 1
+ 12343 5
= 12344 480
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 3341 12349
imp 12350 89
imp 12351 3350
all 12352
= 304 371
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 293 12358
imp 12359 89
= 371 295
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 293 12365
imp 12366 89
imp 12360 12367
all 12368
all 12369
spec 472 122 1229
spec 12370 17 12371
spec 12353 5 12372
spec 12342 1 12373
mp 311 12374 1229
mp 302 12334 12375
intro 12376
mp 12333 1229 12377
intro 12378
gen 12379
mp 12316 12330 12380
intro 12381
dne 12382
gen 12383
gen 12384
gen 12385
mp 479 12314 12386
intro 12387
mp 293 1229 1229
intro 12389
intro 12390
mp 310 1229 12391
intro 12392
dne 12393
mp 293 1229 12394
mp 308 1229 1229
intro 12396
intro 12397
mp 310 1229 12398
intro 12399
dne 12400
spec 326 1 1229
= 235 1
+ 6037 17
= 12404 42
= 831 323
spec 66 289 1229
spec 12406 1 12407
refl 304
law 12409
subst 12405 303 294 12408 12410
= 1 12404
subst 12412 304 137 1229 12410
subst 12403 304 295 12411 12413
mp 296 12402 12414
intro 12415
mp 328 1229 12416
intro 12417
gen 12418
mp 307 12401 12419
intro 12420
dne 12421
mp 299 12395 12422
intro 12423
intro 12424
gen 12425
gen 12426
gen 12427
gen 12428
mp 473 12388 12429
intro 12430
= 274 178
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 273 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 466 12441
all 12442
= 7 178
imp 12444 89
all 12445
imp 12446 89
+ 9950 5
= 12448 0
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
ind 466
+ 58 0
= 12460 0
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 455 12465
imp 12466 89
spec 12456 0 1229
* 203 0
+ 12469 0
= 12470 0
spec 12462 0 1229
* 6 0
+ 12473 0
= 12474 1
mul0 203
law 12476
add0 12469
law 12478
subst 12475 12469 0 12477 12479
mp 12471 12472 12480
intro 12481
mp 12464 10790 12482
intro 12483
mp 12467 12468 12484
intro 12485
mp 12458 12459 12486
+ 244 5
= 12488 256
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 8261 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
mp 460 1229 1229
intro 12499
intro 12500
mp 462 1229 12501
intro 12502
dne 12503
+ 9356 5
= 12505 233
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 8348 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
= 6 256
imp 12516 89
= 3618 233
imp 12518 89
all 12519
imp 12520 89
+ 244 178
= 12522 256
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 12521 12527
imp 12528 89
spec 12513 6 1229
imp 1265 89
= 1060 5
imp 12532 89
all 12533
imp 12534 89
imp 12531 12535
imp 1247 12536
spec 220 6 1229
spec 12537 256 12538
mp 5274 12539 1229
mp 12517 12540 1229
mp 12521 1229 12541
+ 261 6
= 12543 178
spec 12524 1 1229
+ 241 178
= 12546 1
s 274
+ 241 17
s 12549
= 12550 203
refl 12548
law 12552
subst 12551 274 17 1229 12553
addS 261 5
law 12555
subst 12547 12548 178 12554 12556
mp 12544 12545 12557
intro 12558
mp 12526 12542 12559
intro 12560
mp 12529 12530 12561
intro 12562
mp 12515 1229 12563
intro 12564
+ 244 0
= 12566 256
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 6143 12571
imp 12572 89
spec 12513 0 1229
spec 455 122 1229
mp 6143 1229 12575
* 256 203
+ 12577 0
= 12578 178
spec 12568 203 1229
* 233 6
+ 12581 0
= 12582 1
+ 261 256
+ 241 233
= 12585 1
+ 64 1
+ 64 178
= 12587 12588
= 1 233
subst 10864 6 256 1229 1270
refl 256
law 12592
subst 12590 256 6 12591 12593
+ 58 6
refl 12595
law 12596
subst 12589 6 256 12594 12597
subst 12586 12543 178 12557 12598
mulS 256 1
law 12600
add0 12577
law 12602
subst 12583 12577 12584 12601 12603
subst 12583 12584 178 12599 12604
mp 12579 12580 12605
intro 12606
mp 12570 12576 12607
intro 12608
mp 12573 12574 12609
intro 12610
mp 12515 1229 12611
intro 12612
mp 12517 12565 12613
intro 12614
dne 12615
mp 12515 1229 12616
intro 12617
gen 12618
mp 459 12504 12619
intro 12620
dne 12621
intro 12622
mp 273 1229 1229
intro 12624
intro 12625
mp 462 1229 12626
intro 12627
dne 12628
mp 273 12623 12629
mp 12498 1229 12630
intro 12631
gen 12632
mp 465 1229 12633
intro 12634
dne 12635
intro 12636
gen 12637
mp 12443 12487 12638
gen 12639
mp 468 12431 12640
intro 12641
imp 107 455
spec 185 0 1229
spec 12643 1 12644
mp 107 12645 8243
gen 12646
mp 456 12642 12647
intro 12648
= 5 0
= 17 0
= 234 3579
imp 12652 89
all 12653
imp 12654 89
+ 3584 137
= 122 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 3592 11790
imp 12663 12664
= 179 3541
imp 12666 89
all 12667
imp 12668 89
+ 3546 17
= 137 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
= 7 3541
imp 12678 89
all 12679
imp 12680 89
+ 3546 5
= 137 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12681 12687
imp 12688 89
imp 12689 114
imp 12677 12690
all 12691
= 480 324
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 322 12697
imp 12698 89
= 480 336
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 335 12704
imp 12705 89
imp 12706 114
imp 12699 12707
all 12708
all 12709
all 12710
spec 349 5 1229
spec 12711 1 12712
spec 347 0 12713
spec 12692 17 12714
spec 12665 0 12715
mp 436 12716 1229
mp 366 12717 1229
intro 12718
mp 436 1229 1229
intro 12720
intro 12721
mp 438 1229 12722
intro 12723
dne 12724
mp 436 12719 12725
intro 12726
mp 423 1229 1229
intro 12728
intro 12729
mp 438 1229 12730
intro 12731
dne 12732
mp 423 12727 12733
intro 12734
mp 439 1229 1229
intro 12736
intro 12737
mp 441 1229 12738
intro 12739
dne 12740
mp 439 12735 12741
intro 12742
mp 441 1229 4336
intro 12744
dne 12745
mp 366 12743 12746
intro 12747
mp 442 12748 1229
mp 12651 1229 12749
intro 12750
gen 12751
mp 444 1229 12752
intro 12753
dne 12754
mp 12650 1229 12755
intro 12756
gen 12757
mp 447 1229 12758
intro 12759
dne 12760
intro 12761
gen 12762
gen 12763
mp 451 12649 12764
intro 12765
+ 831 17
= 12767 235
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 322 12772
imp 12773 89
+ 6195 122
= 12775 480
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 6018 12780
imp 12781 89
= 7 5370
imp 12783 89
all 12784
imp 12785 89
+ 6195 5
= 12787 480
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12786 12792
imp 12793 89
imp 12794 1846
imp 12782 12795
+ 6207 17
= 12797 371
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 5405 12802
imp 12803 89
= 7 5401
imp 12805 89
all 12806
imp 12807 89
+ 6207 5
= 12809 371
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 12808 12814
imp 12815 89
imp 12816 114
imp 12804 12817
all 12818
= 262 486
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 260 12824
imp 12825 89
= 274 486
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 273 12831
imp 12832 89
imp 12833 114
imp 12826 12834
all 12835
all 12836
spec 286 137 1229
spec 12837 288 12838
spec 12819 5 12839
spec 12796 1 12840
+ 5375 5
= 480 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12786 12847
imp 12848 89
imp 12849 12794
+ 6229 5
= 12851 371
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 874 12856
imp 12857 89
imp 883 12858
all 12859
= 486 295
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 293 12865
imp 12866 89
= 304 486
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 293 12872
imp 12873 89
imp 12867 12874
all 12875
all 12876
spec 315 137 1229
spec 12877 122 12878
spec 12860 17 12879
spec 12850 5 12880
mp 331 12881 1229
mp 12774 12841 12882
spec 12850 1 12880
mp 343 12884 1229
mp 12341 12883 12885
intro 12886
intro 12887
gen 12888
gen 12889
gen 12890
gen 12891
gen 12892
mp 350 12766 12893
intro 12894
mp 301 1229 12391
intro 12896
dne 12897
mp 293 1229 12898
spec 12769 1 1229
= 12404 1
subst 12901 295 137 5955 12411
mp 305 12900 12902
intro 12903
mp 12771 1229 12904
intro 12905
gen 12906
mp 298 5945 12907
intro 12908
dne 12909
mp 308 12899 12910
intro 12911
intro 12912
gen 12913
gen 12914
gen 12915
gen 12916
mp 316 12895 12917
intro 12918
imp 246 89
all 12920
= 242 12549
= 2790 2558
= 137 122
imp 12923 12924
= 2488 13
= 235 5
imp 12926 12927
all 12928
spec 46 122 1229
spec 12929 17 12930
spec 12925 241 12931
+ 9818 137
= 12933 1
= 480 1
+ 9356 122
+ 9818 122
= 12936 12937
imp 707 1846
imp 131 12939
spec 224 5 1229
spec 12940 1 12941
= 424 236
imp 12943 89
all 12944
imp 12945 89
= 234 481
imp 12947 89
all 12948
imp 12949 89
+ 552 122
= 12951 480
+ 9356 137
= 12953 480
imp 12954 214
imp 12952 12955
imp 12950 12956
= 1657 1095
imp 12958 89
all 12959
imp 12960 89
+ 1857 137
= 12962 371
* 481 1
+ 12964 235
= 12965 371
imp 12966 214
imp 12963 12967
imp 12961 12968
all 12969
= 4382 2963
imp 12971 89
all 12972
imp 12973 89
+ 1917 235
= 12975 486
* 1095 1
+ 12977 17
= 12978 486
imp 12979 214
imp 12976 12980
imp 12974 12981
all 12982
all 12983
= 234 3025
imp 12985 89
all 12986
imp 12987 89
+ 11501 122
= 12989 535
* 2963 1
+ 12991 17
= 12992 535
imp 12993 214
imp 12990 12994
imp 12988 12995
all 12996
all 12997
all 12998
= 242 1149
= 245 1149
imp 13001 214
imp 13000 13002
imp 240 13003
all 13004
all 13005
all 13006
all 13007
spec 254 235 1229
spec 13008 137 13009
spec 12999 17 13010
spec 12984 122 13011
spec 12970 1 13012
spec 12957 5 13013
mp 12946 13014 1229
mp 246 13015 1229
mp 243 13016 1229
mp 118 12942 13017
= 1657 481
imp 13019 89
all 13020
imp 13021 89
= 12933 480
= 12936 480
imp 13024 707
imp 13023 13025
imp 13022 13026
= 4382 1095
imp 13028 89
all 13029
imp 13030 89
+ 1857 235
= 13032 371
+ 12964 137
= 13034 371
imp 13035 214
imp 13033 13036
imp 13031 13037
all 13038
= 4073 2963
imp 13040 89
all 13041
imp 13042 89
+ 1917 480
= 13044 486
imp 13045 12980
imp 13043 13046
all 13047
all 13048
spec 12999 122 13010
spec 13049 17 13050
spec 13039 5 13051
spec 13027 1 13052
mp 240 13053 1229
mp 243 13054 1229
mp 246 13055 1229
mp 214 13018 13056
subst 2047 5 1 13057 2049
subst 1133 1 5 13058 8489
refl 12549
law 13060
subst 12938 5 1 13059 13061
= 1 12951
refl 245
law 13064
subst 13063 245 235 1229 13065
subst 12935 245 12549 13062 13066
subst 12934 235 12549 13067 1229
mp 12922 12932 13068
mp 11588 1229 13069
intro 13070
gen 13071
mp 12921 1229 13072
intro 13073
dne 13074
mp 37 1229 13075
intro 13076
gen 13077
mp 265 1229 13078
intro 13079
dne 13080
intro 13081
mp 278 1229 1229
intro 13083
intro 13084
mp 280 1229 13085
intro 13086
dne 13087
mp 278 13082 13088
intro 13089
mp 280 1229 12626
intro 13091
dne 13092
mp 273 13090 13093
intro 13094
mp 281 13095 1229
intro 13096
mp 266 1229 1229
intro 13098
intro 13099
mp 268 1229 13100
intro 13101
dne 13102
mp 266 13097 13103
intro 13104
mp 260 1229 1229
intro 13106
intro 13107
mp 268 1229 13108
intro 13109
dne 13110
mp 260 13105 13111
intro 13112
mp 269 13113 1229
intro 13114
intro 13115
gen 13116
gen 13117
gen 13118
gen 13119
mp 287 12919 13120
intro 13121
s 12933
+ 13123 1
= 13124 12933
imp 13125 89
all 13126
imp 13127 89
spec 191 242 1229
+ 12951 1
= 13130 12933
imp 13131 89
all 13132
imp 13133 89
= 13124 12951
imp 13135 89
all 13136
imp 13137 89
+ 12192 235
s 13139
+ 13140 1
* 481 17
+ 13142 137
= 13141 13143
imp 13144 89
all 13145
imp 13146 89
+ 13143 1
= 13148 5
imp 13149 89
all 13150
imp 13151 89
= 13141 5
imp 13153 89
all 13154
imp 13155 89
imp 13152 13156
imp 13147 13157
* 1095 137
+ 13159 480
s 13160
+ 13161 1
= 13162 17
imp 13163 89
all 13164
imp 13165 89
= 13162 5
imp 13167 89
all 13168
imp 13169 89
imp 118 13170
imp 13166 13171
all 13172
s 242
spec 135 13174 1229
spec 13173 245 13175
spec 13158 242 13176
+ 9818 236
+ 13178 1
= 13179 12951
imp 13180 89
all 13181
imp 13182 89
= 13124 13178
imp 13184 89
all 13185
imp 13186 89
+ 12192 481
= 13141 13188
imp 13189 89
all 13190
imp 13191 89
+ 13188 1
= 13193 5
imp 13194 89
all 13195
imp 13196 89
imp 13197 13156
imp 13192 13198
spec 13173 12585 13175
spec 13199 245 13200
+ 9818 233
+ 13202 1
= 13203 13178
imp 13204 89
all 13205
imp 13206 89
= 13124 13202
imp 13208 89
all 13209
imp 13210 89
+ 12192 236
= 13141 13212
imp 13213 89
all 13214
imp 13215 89
+ 13212 1
= 13217 5
imp 13218 89
all 13219
imp 13220 89
imp 13221 13156
imp 13216 13222
+ 241 256
spec 13173 13224 13175
spec 13223 12585 13225
= 13174 13224
= 13123 1
imp 13228 13156
spec 120 13174 1229
spec 13229 13224 13230
= 1 13202
addS 241 122
law 13233
refl 13224
law 13235
subst 13232 13224 13174 13234 13236
mp 13227 13231 13237
mp 13211 13226 13238
+ 9818 1
= 13240 9818
imp 13241 89
all 13242
imp 13243 89
+ 12192 1
= 13245 12192
imp 13246 89
all 13247
imp 13248 89
= 1657 5
imp 13250 89
all 13251
imp 13252 89
+ 12192 5
= 13217 13254
imp 13255 89
all 13256
imp 13257 89
imp 13253 13258
imp 13249 13259
+ 13159 1
= 13261 13159
imp 13262 89
all 13263
imp 13264 89
+ 13159 17
+ 13266 1
+ 13159 5
= 13267 13268
imp 13269 89
all 13270
imp 13271 89
imp 118 13272
imp 13265 13273
all 13274
+ 4187 1
= 13276 122
imp 13277 89
all 13278
imp 13279 89
+ 4187 17
+ 13281 1
= 13282 145
imp 13283 89
all 13284
imp 13285 89
imp 118 13286
imp 13280 13287
all 13288
all 13289
spec 154 241 1229
spec 13290 241 13291
spec 13275 256 13292
spec 13260 233 13293
spec 102 241 1229
mp 13244 13294 13295
mp 240 13296 1229
mp 13207 13239 13297
mp 13187 13201 13298
+ 552 1
= 13300 12951
imp 13301 89
all 13302
imp 13303 89
= 13179 552
imp 13305 89
all 13306
imp 13307 89
= 13193 13142
imp 13309 89
all 13310
imp 13311 89
+ 13142 1
= 13313 5
imp 13314 89
all 13315
imp 13316 89
imp 13317 13197
imp 13312 13318
+ 13159 1095
+ 13320 1
= 13321 17
imp 13322 89
all 13323
imp 13324 89
= 13321 5
imp 13326 89
all 13327
imp 13328 89
imp 118 13329
imp 13325 13330
all 13331
spec 135 12585 1229
spec 13332 244 13333
spec 13319 245 13334
* 236 178
+ 13336 1
= 13337 552
imp 13338 89
all 13339
imp 13340 89
= 13179 13336
imp 13342 89
all 13343
imp 13344 89
* 481 256
= 13193 13346
imp 13347 89
all 13348
imp 13349 89
+ 13346 1
= 13351 5
imp 13352 89
all 13353
imp 13354 89
imp 13355 13197
imp 13350 13356
spec 13332 12581 13333
spec 13357 244 13358
= 12585 12581
= 13178 1
imp 13361 13197
spec 120 12585 1229
spec 13362 12581 13363
= 1 13336
mulS 233 5
law 13366
refl 12581
law 13368
subst 13365 12581 12585 13367 13369
mp 13360 13364 13370
mp 13345 13359 13371
= 13351 1857
imp 13373 89
all 13374
imp 13375 89
imp 1247 13376
imp 12191 13377
= 4073 1095
imp 13379 89
all 13380
imp 13381 89
* 1095 17
+ 13383 1
= 13384 1917
imp 13385 89
all 13386
imp 13387 89
imp 118 13388
imp 13382 13389
all 13390
= 4086 122
imp 13392 89
all 13393
imp 13394 89
* 2963 17
+ 13396 1
= 13397 158
imp 13398 89
all 13399
imp 13400 89
imp 118 13401
imp 13395 13402
all 13403
all 13404
spec 167 233 1229
spec 13405 233 13406
spec 13391 6 13407
spec 13378 1 13408
mp 12187 13409 12230
mp 196 13410 1229
mp 13341 13372 13411
mp 13308 13335 13412
= 245 245
spec 13302 17 1229
mp 13414 13415 13065
intro 13416
mp 13304 13413 13417
mp 13183 13299 13418
mp 13138 13177 13419
= 245 242
= 12951 1
imp 13422 13152
spec 120 245 1229
spec 13423 242 13424
= 1 12933
refl 242
law 13427
subst 13426 242 235 1229 13428
subst 13422 235 242 13429 1229
mp 13421 13425 13430
mp 13134 13420 13431
mp 13128 13129 13432
intro 13433
imp 214 89
spec 231 1 1229
spec 230 5 13436
mp 13435 13437 1229
mp 196 13434 13438
intro 13439
dne 13440
intro 13441
intro 13442
intro 13443
gen 13444
gen 13445
gen 13446
gen 13447
gen 13448
gen 13449
mp 255 13122 13450
intro 13451
imp 1133 89
spec 219 5 8470
imp 715 707
spec 216 5 1229
spec 13455 1 13456
mp 210 13457 1229
mp 214 13454 13458
subst 1133 1 5 1229 8489
mp 114 1849 13460
mp 118 1229 13461
intro 13462
mp 13453 13459 13463
intro 13464
gen 13465
gen 13466
mp 232 13452 13467
intro 13468
spec 1260 1 1261
spec 2732 5 13470
spec 3972 1 3973
mp 118 13472 1229
mp 197 13473 1229
mp 196 13471 13474
mp 214 13475 1229
mp 5307 5308 13476
intro 13477
dne 13478
intro 13479
intro 13480
gen 13481
gen 13482
mp 225 13469 13483
intro 13484
mp 202 10728 1229
= 234 122
imp 13487 89
all 13488
imp 13489 89
spec 13488 1 1229
+ 233 5
= 13492 1
= 1 143
refl 145
law 13495
subst 13494 145 17 1229 13496
subst 1629 17 145 13497 1631
= 13492 138
+ 51 2558
+ 122 203
+ 137 6
= 1 13502
= 13502 1
+ 137 1685
= 13505 1
+ 51 2498
= 13507 351
spec 2791 1 2792
refl 2474
law 13510
subst 13508 123 2558 13509 13511
spec 2799 1 2805
subst 13506 2474 13500 13512 13513
= 13502 138
refl 13501
law 13516
subst 13515 203 351 9228 13517
subst 13504 2473 13500 13514 13518
subst 13503 13501 13500 13519 13517
+ 1325 1
+ 1362 5
= 13522 1
+ 1362 1
= 13524 2798
spec 8642 122 8643
spec 13525 1 13526
subst 13523 2474 13500 13512 13527
= 13492 13
refl 424
law 13530
subst 13529 256 1325 7633 13531
subst 13493 13521 13500 13528 13532
subst 13493 13500 13501 13520 13533
subst 13499 203 5 9967 13534
subst 13493 145 17 13498 13535
mp 2727 13491 13536
intro 13537
mp 13490 1229 13538
intro 13539
gen 13540
mp 206 13486 13541
intro 13542
dne 13543
mp 2730 1229 13544
intro 13545
= 122 123
= 1 2566
refl 1835
law 13549
subst 13548 1835 17 2033 13550
subst 13547 0 1 10735 13551
subst 11790 25 5 1229 13552
mp 37 1229 13553
intro 13554
dne 13555
mp 2730 1229 13556
intro 13557
mp 202 13546 13558
intro 13559
dne 13560
mp 2730 1229 13561
intro 13562
gen 13563
mp 117 1229 13564
intro 13565
dne 13566
intro 13567
intro 13568
gen 13569
gen 13570
mp 221 13485 13571
intro 13572
imp 196 89
= 8 178
imp 13575 89
all 13576
imp 13577 89
imp 13574 13578
all 13579
imp 216 13580
all 13581
imp 107 89
imp 13583 10763
all 13584
ind 216
mp 107 1229 8243
intro 13587
dne 13588
intro 13589
gen 13590
mp 13585 13586 13591
= 25 256
imp 13593 89
all 13594
imp 13595 89
spec 184 17 2771
imp 10821 752
spec 13598 1 1229
= 234 6
imp 13600 89
all 13601
imp 13602 89
imp 916 13603
spec 185 17 1229
spec 13604 1 13605
mp 131 13606 1229
subst 1257 203 5 9967 13607
mp 2730 1229 13608
intro 13609
mp 715 13599 13610
mp 707 13597 13611
subst 10817 203 5 9967 13612
mp 13596 1229 13613
intro 13614
gen 13615
mp 206 13486 13616
intro 13617
dne 13618
mp 13578 1229 13619
intro 13620
spec 107 6 1229
subst 10746 0 1 10735 13622
mp 13578 1229 13623
intro 13624
mp 202 13621 13625
intro 13626
dne 13627
intro 13628
gen 13629
intro 13630
gen 13631
mp 13582 13592 13632
mp 217 13573 13633
intro 13634
= 203 0
imp 13636 89
= 6 203
imp 13638 89
all 13639
imp 13640 89
imp 13637 13641
imp 208 13642
all 13643
= 0 0
imp 13645 89
= 0 203
imp 13647 89
all 13648
imp 13649 89
imp 13646 13650
ind 208
refl 0
law 13653
mp 13645 1229 13654
intro 13655
dne 13656
intro 13657
mp 13651 13652 13658
spec 13639 1 1229
mp 2737 13660 2743
intro 13661
intro 13662
intro 13663
gen 13664
mp 13644 13659 13665
mp 209 13635 13666
intro 13667
mp 196 13471 1229
spec 119 5 2039
subst 2047 5 1 1229 2049
mp 1133 13670 13671
mp 214 13669 13672
mp 5307 5308 13673
intro 13674
intro 13675
gen 13676
gen 13677
mp 200 13668 13678
intro 13679
nz 1
law 13681
+ 5 203
= 13683 1713
+ 1 6
= 13685 1711
= 6 0
imp 13686 13687
+ 1 178
= 13689 13
= 178 5
imp 13690 13691
all 13692
spec 46 203 1229
spec 13693 0 13694
spec 13688 5 13695
+ 17 6
= 13697 1
subst 9190 5 1713 2046 1229
+ 17 1685
= 13700 1
+ 17 351
= 13702 9199
spec 6876 51 6877
spec 13703 1 13704
subst 13701 8099 9187 9197 13705
= 13697 25
refl 13683
law 13708
subst 13707 203 351 9228 13709
subst 13698 8098 9187 13706 13710
subst 13698 9187 7 9223 13711
subst 13698 7 1713 13699 13712
mp 13684 13696 13713
mp 13636 13682 13714
mp 89 1229 13715
intro 13716
gen 13717
mp 189 1229 13718
intro 13719
dne 13720
intro 13721
gen 13722
mp 192 13680 13723
intro 13724
spec 11101 1 1229
+ 256 5
= 13727 203
= 1 145
refl 25
law 13730
subst 13729 25 5 1229 13731
subst 2047 5 25 13732 2049
= 13727 1
+ 51 42
s 25
s 145
= 1 13737
= 13737 1
+ 42 51
+ 5 122
+ 13741 51
= 13742 1
+ 1 2533
spec 8100 17 8102
+ 1 2557
+ 5 2562
= 13747 8
refl 13746
law 13749
subst 13748 2557 2533 2561 13750
+ 13741 1
= 13752 6874
spec 22 17 6576
spec 13753 51 13754
subst 13743 13746 13744 13751 13755
subst 13743 13744 13735 13745 13756
s 42
= 1 13742
+ 42 0
s 13760
+ 13741 0
s 13762
= 13763 203
add0 42
law 13765
refl 13761
law 13767
subst 13764 13760 42 13766 13768
addS 42 0
law 13770
subst 13743 13761 13758 13769 13771
refl 13740
law 13773
subst 13759 13740 13758 13772 13774
= 13737 203
spec 2559 1 2560
refl 13736
law 13778
subst 13776 25 42 13777 13779
subst 13739 13758 13740 13775 13780
subst 13739 13740 13735 13757 13781
subst 13738 13736 13735 13782 13779
+ 1325 5
= 13784 1
+ 51 145
= 13786 351
refl 9199
law 13788
subst 13787 25 42 13777 13789
= 13521 2474
spec 8642 17 8643
spec 13791 1 13792
subst 13785 9199 13735 13790 13793
= 13727 13
refl 179
law 13796
subst 13795 178 2533 2578 13797
subst 13734 9198 13735 13794 13798
subst 13734 13735 13736 13783 13799
subst 13728 25 5 13733 13800
mp 180 13726 13801
intro 13802
mp 11103 1229 13803
intro 13804
gen 13805
mp 117 1229 13806
intro 13807
dne 13808
intro 13809
gen 13810
gen 13811
mp 186 13725 13812
intro 13813
spec 140 1 1229
+ 123 5
= 13816 18
= 2499 123
= 2498 122
imp 13818 13819
= 4759 8
= 4758 5
imp 13821 13822
all 13823
spec 40 123 1229
spec 13824 17 13825
spec 13820 5 13826
+ 2498 17
= 13828 1
+ 1 13741
+ 143 5
= 1 13831
= 13831 1
+ 2462 5
= 13834 1
+ 5 2558
spec 32 122 6892
+ 17 2498
= 13838 25
refl 6874
law 13840
subst 13839 123 2558 13509 13841
+ 2462 1
+ 17 138
= 13843 13844
spec 6533 122 6534
spec 13845 1 13846
subst 13835 6874 13836 13842 13847
subst 13835 13836 13830 13837 13848
= 13831 13
spec 2791 5 2792
refl 169
law 13852
subst 13850 145 13741 13851 13853
subst 13833 13752 13830 13849 13854
subst 13832 169 13830 13855 13853
+ 2558 5
+ 5 137
+ 13858 17
= 13859 1
+ 1 145
+ 5 143
= 13862 8
refl 13861
law 13864
subst 13863 145 13741 13851 13865
+ 13858 1
= 13867 2477
spec 22 122 6576
spec 13868 5 13869
subst 13860 13861 13830 13866 13870
= 13828 42
refl 13816
law 13873
subst 13872 123 2558 13509 13874
subst 13829 13857 13830 13871 13875
subst 13829 13830 169 13856 13876
subst 13829 169 18 1229 13877
mp 13817 13827 13878
mp 124 13815 13879
intro 13880
mp 142 1229 13881
intro 13882
gen 13883
mp 172 1229 13884
intro 13885
dne 13886
intro 13887
gen 13888
gen 13889
gen 13890
mp 177 13814 13891
intro 13892
* 235 122
+ 13894 1
= 13895 156
imp 13896 89
all 13897
imp 13898 89
* 480 137
+ 13900 1
= 13901 13894
imp 13902 89
all 13903
imp 13904 89
+ 7249 7120
+ 13894 13906
= 13907 156
spec 13903 13906 1229
+ 7274 64
+ 13900 13910
= 13911 7756
= 1 2642
refl 836
law 13914
subst 13913 836 137 1229 13915
subst 5952 137 836 13916 5954
* 2642 5
+ 7274 13918
+ 13900 13919
* 2642 1
= 13920 13921
= 1 2498
refl 123
law 13924
subst 13923 123 17 1229 13925
subst 1629 17 123 13926 1631
= 13920 1
+ 7249 7383
+ 6457 13929
+ 64 13930
* 836 123
* 2642 2498
= 1 13933
= 13933 1
+ 5 235
* 13936 2558
+ 17 480
* 13938 13858
= 13939 1
+ 64 7249
+ 6457 7383
+ 13941 13942
+ 7273 7274
* 137 480
+ 6476 13945
+ 13944 13946
= 13947 1
+ 7249 13942
+ 64 13949
+ 7274 13946
+ 7273 13951
= 13952 7292
+ 7274 6503
+ 6476 8627
= 13954 13955
spec 9637 6457 9638
spec 13956 7383 13957
refl 13950
law 13959
subst 13953 13949 13930 13958 13960
+ 13944 1
+ 7273 8627
= 13962 13963
spec 7403 7249 7404
spec 13964 13942 13965
subst 13948 13950 13931 13961 13966
* 5 2558
* 235 2558
+ 13968 13969
* 17 13858
* 480 13858
+ 13971 13972
= 13973 1
+ 13941 13969
+ 13944 13972
= 13976 13962
= 13972 1
+ 6789 13894
+ 7093 13900
= 13980 1
+ 6457 13894
+ 6476 13900
= 13983 6503
spec 7100 122 7101
refl 13982
law 13986
subst 13984 13894 7383 13985 13987
+ 1 13900
= 13980 13989
refl 13979
law 13991
subst 13990 6789 6457 7102 13992
subst 13981 13982 13942 13988 13993
* 480 8
+ 7093 7099
= 13995 13996
* 371 8
* 371 5
+ 13999 9781
= 13998 14000
all 14001
spec 74 235 1229
spec 14002 1 14003
spec 13997 122 14004
subst 13978 13979 13942 13994 14005
refl 13975
law 14007
subst 13977 13969 13942 14006 14008
+ 1 13972
= 13973 14010
= 13971 1
+ 59 7249
+ 69 7274
= 14014 9474
refl 14013
law 14016
subst 14015 59 64 8687 14017
spec 6644 1 6645
spec 72 122 14019
subst 14012 14013 13941 14018 14020
refl 13970
law 14022
subst 14011 13968 13941 14021 14023
subst 13974 13975 13943 14009 14024
* 13938 1
+ 70 7099
= 14026 14027
* 145 1
+ 681 59
= 14029 14030
all 14031
spec 80 5 1229
spec 14032 235 14033
spec 14028 2558 14034
subst 13940 13970 13943 14025 14035
subst 13940 13943 13931 13967 14036
* 13936 123
* 13938 2498
= 14039 14026
refl 14038
law 14041
subst 14040 123 2558 13509 14042
* 1 2498
= 13933 14044
spec 6736 5 6737
refl 13932
law 14047
subst 14045 836 13936 14046 14048
subst 13935 14038 13937 14043 14049
subst 13935 13937 13931 14037 14050
subst 13934 13932 13931 14051 14048
+ 6457 7249
+ 64 14053
+ 7383 14054
+ 6476 7274
+ 7273 14056
+ 13945 14057
= 14058 1
+ 7383 14053
+ 64 14060
+ 13945 14056
+ 7273 14062
= 14063 7292
= 14062 1
+ 7383 7249
+ 6457 14066
+ 13945 7274
+ 6476 14068
= 14069 6503
+ 13945 1
+ 1 13945
= 14071 14072
spec 15 7383 1229
spec 14073 7249 14074
refl 14067
law 14076
subst 14070 14066 13929 14075 14077
+ 13945 6503
+ 6476 14071
= 14079 14080
* 235 371
+ 14082 8
+ 14082 1
+ 5 14084
= 14083 14085
all 14086
spec 34 7383 1229
spec 14087 6457 14088
spec 14081 7249 14089
subst 14065 14067 13930 14078 14090
refl 14061
law 14092
subst 14064 14060 13930 14091 14093
+ 13945 7292
+ 7273 14071
= 14095 14096
spec 14087 64 14088
spec 14097 14053 14098
subst 14059 14061 13931 14094 14099
* 836 1
+ 7249 14101
+ 7383 14102
+ 13945 13919
= 14104 14071
= 13919 1
+ 64 6457
+ 7249 14107
+ 7273 6476
+ 7274 14109
= 14110 1
+ 7249 6457
+ 64 14112
+ 7274 6476
+ 7273 14114
= 14115 7292
spec 9475 6457 9476
refl 14113
law 14118
subst 14116 14112 14053 14117 14119
+ 7274 7292
= 14121 13963
spec 9637 64 9638
spec 14122 6457 14123
subst 14111 14113 14054 14120 14124
= 13919 8627
= 13918 1
* 13936 1
* 13938 5
= 14129 1
+ 59 6789
+ 69 7093
= 14132 1
+ 64 6789
+ 7273 7093
= 14135 7292
refl 14134
law 14137
subst 14136 6789 6457 7102 14138
= 14132 7106
refl 14131
law 14141
subst 14140 59 64 8687 14142
subst 14133 14134 14107 14139 14143
spec 14028 1 14034
subst 14130 14131 14107 14144 14145
= 13918 64
refl 14101
law 14148
subst 14147 836 13936 14046 14149
subst 14127 14128 14107 14146 14150
refl 14102
law 14152
subst 14126 14101 14107 14151 14153
subst 14106 14108 14054 14125 14154
refl 14103
law 14156
subst 14105 14102 14054 14155 14157
+ 1 13919
= 13920 14159
+ 13894 14102
refl 14161
law 14162
subst 14160 13894 7383 13985 14163
subst 13928 14103 14055 14158 14164
subst 13928 14055 13931 14100 14165
subst 13928 13931 13932 14052 14166
subst 13922 123 17 13927 14167
subst 13912 836 137 13917 14168
mp 13908 13909 14169
intro 14170
mp 13905 1229 14171
intro 14172
gen 14173
mp 126 1229 14174
intro 14175
dne 14176
mp 13899 1229 14177
intro 14178
gen 14179
mp 141 1229 14180
intro 14181
dne 14182
intro 14183
intro 14184
gen 14185
gen 14186
gen 14187
gen 14188
mp 168 13893 14189
intro 14190
+ 2464 1
= 14192 143
imp 14193 89
all 14194
imp 14195 89
+ 1166 1
= 14197 2464
imp 14198 89
all 14199
imp 14200 89
+ 2464 8
= 14202 143
spec 14199 8 1229
+ 1166 18
= 14205 2558
= 14205 2643
= 14205 1
+ 5 2469
+ 1 14209
+ 836 123
+ 2642 2498
= 1 14212
= 14212 1
+ 13936 2558
+ 13938 13858
= 14216 1
+ 1 2469
+ 5 14218
spec 32 2469 6892
+ 235 2558
+ 5 14221
+ 480 13858
+ 17 14223
= 14224 25
= 14223 1
+ 1 2464
+ 5 1166
= 14228 8
spec 6736 122 6737
refl 14227
law 14231
subst 14229 2464 2469 14230 14232
+ 371 8
+ 5 2652
= 14234 14235
all 14236
spec 34 235 1229
spec 14237 1 14238
spec 2549 122 14239
subst 14226 14227 14218 14233 14240
refl 14222
law 14242
subst 14225 14221 14218 14241 14243
+ 13938 1
+ 17 2547
= 14245 14246
spec 6533 235 6534
spec 14247 2558 14248
subst 14217 14222 14219 14244 14249
subst 14217 14219 14210 14220 14250
+ 13936 123
+ 13938 2498
= 14253 14245
refl 14252
law 14255
subst 14254 123 2558 13509 14256
+ 1 2498
= 14212 14258
refl 14211
law 14260
subst 14259 836 13936 14046 14261
subst 14214 14252 14215 14257 14262
subst 14214 14215 14210 14251 14263
subst 14213 14211 14210 14264 14261
+ 2469 13
+ 137 480
+ 14267 6585
= 14268 1
+ 1 13936
+ 122 14270
+ 5 13938
+ 137 14272
= 14273 1
+ 122 13936
+ 1 14275
+ 137 13938
+ 5 14277
= 14278 8
+ 137 25
= 14280 13844
spec 2803 5 2804
spec 14281 235 14282
refl 14276
law 14284
subst 14279 14275 14209 14283 14285
spec 2478 13936 7036
subst 14274 14276 14210 14286 14287
+ 235 13
+ 122 14289
+ 480 6585
+ 137 14291
= 14292 138
= 14291 1
+ 1 836
+ 5 2642
= 14296 8
refl 14295
law 14298
subst 14297 836 13936 14046 14299
spec 2549 5 14239
subst 14294 14295 14270 14300 14301
refl 14290
law 14303
subst 14293 14289 14270 14302 14304
+ 14267 1
+ 137 2547
= 14306 14307
+ 836 1
= 14309 2800
all 14310
spec 23 122 1229
spec 14311 235 14312
spec 14308 13 14313
subst 14269 14290 14271 14305 14314
subst 14269 14271 14210 14288 14315
+ 2469 8
+ 14267 18
= 14318 14306
refl 14317
law 14320
subst 14319 8 13 6834 14321
+ 1 18
= 14205 14323
refl 14202
law 14325
subst 14324 2464 2469 14230 14326
subst 14208 14317 14266 14322 14327
subst 14208 14266 14210 14316 14328
subst 14208 14210 14211 14265 14329
subst 14207 123 17 13927 14330
subst 14206 836 137 13917 14331
mp 14203 14204 14332
intro 14333
mp 14201 1229 14334
intro 14335
gen 14336
mp 126 1229 14337
intro 14338
dne 14339
mp 14196 1229 14340
intro 14341
gen 14342
mp 141 1229 14343
intro 14344
dne 14345
intro 14346
intro 14347
gen 14348
gen 14349
gen 14350
gen 14351
mp 155 14191 14352
intro 14353
= 2476 17
spec 11015 8 1229
+ 235 18
= 14357 1
= 14357 13
= 1 4758
subst 14360 2498 122 1229 4893
refl 122
law 14362
subst 8426 122 2498 14361 14363
+ 1 13858
+ 4758 5
= 1 14366
= 14366 1
+ 5063 5
= 14369 1
+ 5 2790
spec 32 137 6892
+ 17 836
= 14373 25
spec 2489 1 2490
refl 2477
law 14376
subst 14374 138 2790 14375 14377
+ 5063 1
+ 17 2144
= 14379 14380
spec 6533 137 6534
spec 14381 1 14382
subst 14370 2477 14371 14378 14383
subst 14370 14371 14365 14372 14384
= 14366 13
spec 2489 5 2490
refl 2499
law 14388
subst 14386 2498 13858 14387 14389
subst 14368 13867 14365 14385 14390
subst 14367 2499 14365 14391 14389
+ 137 13
+ 235 6585
= 14394 1
+ 5 4758
= 14396 8
refl 14258
law 14398
subst 14397 2498 13858 14387 14399
spec 2550 1 2551
spec 2802 5 14401
subst 14395 14258 14365 14400 14402
= 14357 2144
refl 2476
law 14405
subst 14404 8 13 6834 14406
subst 14358 14393 14365 14403 14407
subst 14358 14365 2499 14392 14408
subst 14359 2498 122 14364 14409
subst 14358 123 17 13927 14410
mp 14355 14356 14411
intro 14412
mp 11017 1229 14413
intro 14414
gen 14415
mp 126 1229 14416
intro 14417
dne 14418
mp 2119 1229 14419
intro 14420
gen 14421
mp 126 1229 14422
intro 14423
dne 14424
intro 14425
intro 14426
gen 14427
gen 14428
gen 14429
mp 136 14354 14430
intro 14431
= 1713 1
spec 116 0 1229
= 1835 1
subst 14435 5 1 1229 2043
mp 14433 14434 14436
intro 14437
intro 14438
gen 14439
gen 14440
mp 121 14432 14441
intro 14442
= 1705 203
spec 110 51 1229
subst 1131 203 351 9228 2743
subst 1710 351 203 14446 1707
mp 14444 14445 14447
intro 14448
gen 14449
mp 113 14443 14450
intro 14451
spec 105 1 1229
mp 3 14453 1728
intro 14454
gen 14455
mp 108 14452 14456
intro 14457
= 1711 1
spec 100 0 1229
mp 14459 14460 1717
intro 14461
gen 14462
mp 103 14458 14463
intro 14464
* 1 0
= 14466 0
spec 95 0 1229
mul0 1
law 14469
mp 14467 14468 14470
intro 14471
gen 14472
mp 98 14465 14473
intro 14474
spec 90 51 1229
mp 53 14476 6689
intro 14477
gen 14478
mp 93 14475 14479
intro 14480
* 69 203
* 5 203
* 17 14483
= 14482 14484
imp 84 14485
all 14486
* 59 0
* 5 14466
= 14488 14489
ind 84
* 69 0
= 14492 1
* 5 0
* 17 0
= 14495 70
= 1 14494
refl 14466
law 14498
subst 14497 14466 0 14470 14499
refl 14494
law 14501
subst 14496 0 14466 14500 14502
= 1 14495
mul0 5
law 14505
subst 14504 14494 0 14506 14502
subst 10729 14494 14489 14503 14507
mul0 59
law 14509
subst 14493 0 14489 14508 14510
mp 14490 14491 14511
* 737 6
= 14513 1
+ 82 69
* 737 5
+ 14516 737
= 14517 1
+ 83 69
+ 9889 737
= 14520 1
+ 59 5
* 17 14522
+ 69 17
* 122 14524
= 14525 681
* 17 6
= 1 14527
mulS 5 1
law 14529
refl 14483
law 14531
subst 14528 14483 14522 14530 14532
refl 14523
law 14534
subst 14526 14522 14483 14533 14535
= 1 14525
+ 69 1
* 122 14538
+ 9889 681
= 14539 14540
spec 7470 59 7471
spec 14541 5 14542
subst 14537 14523 14519 14543 14535
subst 14521 14523 14484 14536 14544
= 14517 8992
refl 14515
law 14547
subst 14546 82 83 1229 14548
subst 14518 14519 14484 14545 14549
mulS 69 1
law 14551
subst 14514 14515 14484 14550 14552
intro 14553
gen 14554
mp 14487 14512 14555
gen 14556
gen 14557
mp 87 14481 14558
intro 14559
* 1195 5
= 14561 1
* 1 18
* 5 1195
= 14564 1
+ 8595 64
+ 7249 7273
= 14567 1
+ 70 64
+ 158 7273
+ 158 1
= 14570 14571
spec 66 1 1229
spec 65 5 14573
refl 14569
law 14575
subst 14572 64 59 14574 14576
+ 1 7273
= 14567 14578
spec 65 17 14573
refl 14566
law 14581
subst 14579 8595 70 14580 14582
subst 14568 14569 77 14577 14583
* 5 123
+ 7249 59
= 14585 14586
spec 73 17 6681
spec 14587 5 14588
subst 14565 14566 77 14584 14589
* 1195 1
* 1 1195
= 14591 14592
spec 66 18 1229
spec 14593 1 14594
subst 14562 14563 77 14590 14595
gen 14596
gen 14597
gen 14598
mp 81 14560 14599
intro 14600
* 17 13683
* 17 203
+ 69 14603
= 14602 14604
imp 72 14605
all 14606
* 5 1711
+ 59 14494
= 14608 14609
ind 72
* 17 1713
= 14612 1
= 69 1
+ 59 0
+ 69 0
= 14616 14538
refl 14615
law 14618
subst 14617 0 14494 14507 14619
= 1 14616
add0 59
law 14622
subst 14621 14615 59 14623 14619
subst 14614 14615 14609 14620 14624
= 14612 70
refl 14608
law 14627
subst 14626 1711 1 1717 14628
subst 14613 59 14609 14625 14629
mp 14610 14611 14630
* 122 13697
= 14632 1
* 17 9
s 18
* 122 14635
= 14636 1
+ 68 17
* 122 18
+ 14639 122
= 14640 1
+ 71 17
+ 737 158
+ 14643 122
= 14644 1
+ 70 17
+ 69 14646
+ 158 122
+ 737 14648
+ 737 1
= 14649 14650
* 122 6
= 1 14652
mulS 17 1
law 14654
refl 14603
law 14656
subst 14653 14603 14646 14655 14657
refl 14647
law 14659
subst 14651 14646 14603 14658 14660
+ 14643 1
+ 737 14571
= 14662 14663
+ 7244 5
+ 14665 1
+ 7244 8
= 14666 14667
all 14668
spec 23 69 1229
spec 14669 70 14670
spec 14664 17 14671
subst 14645 14647 14604 14661 14672
= 14640 2558
refl 14638
law 14675
subst 14674 68 71 1229 14676
subst 14641 14642 14604 14673 14677
mulS 17 8
law 14679
subst 14637 14638 14604 14678 14680
= 14632 681
addS 5 1
law 14683
refl 14602
law 14685
subst 14682 13683 9 14684 14686
subst 14633 14634 14604 14681 14687
intro 14688
gen 14689
mp 14607 14631 14690
gen 14691
gen 14692
mp 75 14601 14693
intro 14694
= 14483 12328
imp 65 14696
all 14697
= 14466 48
ind 65
= 14494 1
* 0 5
= 1 14702
spec 49 1 1229
refl 48
law 14705
subst 14703 48 0 14704 14706
subst 14701 0 48 14707 14470
mp 14699 14700 14708
= 14527 1
= 14524 1
+ 64 5
* 6 17
= 1 14713
spec 62 1 1229
spec 61 5 14715
refl 12328
law 14717
subst 14714 12328 14712 14716 14718
= 14524 42
refl 14522
law 14721
subst 14720 59 64 1229 14722
subst 14711 14712 12328 14719 14723
subst 14710 14522 12328 14724 14530
intro 14725
gen 14726
mp 14698 14709 14727
gen 14728
mp 67 14695 14729
intro 14730
* 6 203
+ 14483 203
= 14732 14733
imp 61 14734
all 14735
+ 14466 0
= 12469 14737
ind 61
= 12473 1
+ 14494 0
= 1 14741
add0 14466
law 14743
refl 14737
law 14745
subst 14742 14737 14466 14744 14746
subst 10729 14466 14737 14747 14500
subst 14740 0 14737 14748 12477
mp 14738 14739 14749
* 178 6
= 14751 1
+ 9439 178
= 14753 1
+ 60 6
+ 69 5
+ 14756 178
= 14757 1
+ 60 5
s 14759
+ 14756 17
s 14761
= 14762 1
+ 14522 1
s 14764
+ 14524 5
s 14766
= 14767 1
+ 14522 203
+ 14524 6
= 14770 13685
refl 14769
law 14772
subst 14771 14522 14483 14533 14773
= 1 14770
addS 14522 1
law 14776
subst 14775 14769 14765 14777 14773
subst 14768 14769 14733 14774 14778
= 14762 203
+ 14756 1
+ 14538 5
= 14781 14782
+ 819 1
+ 14650 5
= 14784 14785
all 14786
spec 29 59 1229
spec 14787 1 14788
spec 14783 5 14789
refl 14760
law 14791
subst 14780 14759 14764 14790 14792
subst 14763 14765 14733 14779 14793
addS 60 5
law 14795
subst 14758 14760 14733 14794 14796
= 14753 13689
subst 14798 58 60 1229 12597
subst 14754 14755 14733 14797 14799
mulS 6 1
law 14801
subst 14752 12595 14733 14800 14802
intro 14803
gen 14804
mp 14736 14750 14805
gen 14806
mp 63 14731 14807
intro 14808
* 51 203
= 14810 203
imp 56 14811
all 14812
= 11251 0
ind 56
mp 14814 14815 11331
* 51 6
= 14817 1
+ 55 51
+ 352 51
= 14820 1
+ 55 0
s 14822
+ 352 0
s 14824
= 14825 1
s 55
= 353 203
refl 14827
law 14829
subst 14828 55 1 1229 14830
= 14825 203
add0 55
law 14833
refl 14823
law 14835
subst 14832 14822 55 14834 14836
subst 14826 14827 203 14831 14837
addS 55 0
law 14839
subst 14821 14823 203 14838 14840
mulS 51 1
law 14842
subst 14818 14819 203 14841 14843
intro 14844
gen 14845
mp 14813 14816 14846
mp 57 14809 14847
intro 14848
= 6627 1
+ 14466 1
+ 14494 5
= 14852 1
= 14852 13
refl 14851
law 14855
subst 14854 14466 0 14470 14856
subst 14853 2 1 1728 14857
mulS 1 0
law 14859
subst 14850 14851 1 14858 14860
gen 14861
mp 54 14849 14862
intro 14863
* 0 203
= 14865 0
imp 49 14866
all 14867
* 0 0
= 14869 0
ind 49
mul0 0
law 14872
mp 14870 14871 14873
* 0 6
= 14875 1
+ 48 0
+ 14702 0
= 14878 1
add0 48
law 14880
subst 14879 48 0 1229 14881
mulS 0 1
law 14883
subst 14876 14877 0 14882 14884
intro 14885
gen 14886
mp 14868 14874 14887
mp 50 14864 14888
intro 14889
= 123 25
imp 14891 11588
= 138 8
= 137 5
imp 14893 14894
all 14895
spec 40 17 1229
spec 14896 5 14897
spec 14892 1 14898
= 145 1
= 13741 1
spec 14 5 1706
subst 14901 13 8 14902 1229
subst 14900 42 8 14903 13777
mp 36 14899 14904
intro 14905
gen 14906
gen 14907
gen 14908
mp 47 14890 14909
intro 14910
+ 17 203
= 14912 13683
imp 14913 37
imp 38 14914
all 14915
= 1713 1711
imp 14917 114
ind 38
subst 14435 1711 1 1717 1229
subst 1846 1713 1 14920 2046
intro 14921
mp 14918 14919 14922
= 13736 9
inj 25 8
law 14925
+ 122 6
= 14927 1
subst 14928 13683 9 14684 1229
= 1 14927
addS 17 1
law 14931
refl 14912
law 14933
subst 14930 14912 13736 14932 14934
subst 13739 14912 9 14929 14935
mp 14924 14926 14936
mp 36 1229 14937
intro 14938
intro 14939
gen 14940
mp 14916 14923 14941
gen 14942
gen 14943
mp 41 14911 14944
intro 14945
+ 122 18
= 14947 1
+ 1195 5
= 14949 1
+ 6585 1
+ 2780 1
= 14952 7319
spec 6533 17 6534
spec 14953 1 14954
= 14949 13
spec 2559 5 2560
refl 19
law 14958
subst 14956 18 6585 14957 14959
subst 14950 14951 31 14955 14960
= 1 14949
+ 1195 1
= 14963 7318
spec 2501 5 2502
spec 14964 1 14965
subst 14962 19 20 14966 14959
subst 14948 19 31 14961 14967
gen 14968
gen 14969
gen 14970
mp 35 14946 14971
intro 14972
+ 17 13
+ 145 17
= 1 14975
spec 2501 1 2502
spec 6532 5 14977
refl 26
law 14979
subst 14976 26 14974 14978 14980
= 14947 123
refl 20
law 14983
subst 14982 8 13 6834 14984
subst 14948 14974 26 14981 14985
subst 14950 20 26 14986 14966
gen 14987
gen 14988
gen 14989
mp 30 14973 14990
intro 14991
+ 18 203
+ 17 13683
= 14993 14994
imp 21 14995
all 14996
+ 8 0
+ 5 1711
= 14998 14999
ind 21
+ 18 0
= 15002 1
= 18 25
refl 1711
law 15005
subst 2038 1711 1 1717 15006
refl 8
law 15008
subst 15004 1 1711 15007 15009
add0 8
law 15011
subst 15003 8 14999 15010 15012
mp 15000 15001 15013
+ 1195 6
= 15015 1
s 19
s 14949
= 15018 1
s 20
s 14947
= 15021 1
+ 17 9
+ 122 14635
= 15024 123
= 1 13697
subst 15026 13683 9 14684 13709
refl 15023
law 15028
subst 15025 9 13683 15027 15029
= 1 15024
addS 17 8
law 15032
subst 15031 15023 15020 15033 15029
subst 15022 15023 14994 15030 15034
= 15018 203
refl 15017
law 15037
subst 15036 19 20 1229 15038
subst 15019 15020 14994 15035 15039
addS 18 1
law 15041
subst 15016 15017 14994 15040 15042
intro 15043
gen 15044
mp 14997 15014 15045
gen 15046
gen 15047
mp 24 14992 15048
intro 15049
= 13683 9182
imp 14 15051
all 15052
= 1711 2
ind 14
= 1 1273
refl 2
law 15057
subst 15056 2 1 1728 15058
subst 14433 1 2 15059 1717
mp 15054 15055 15060
= 14635 1
s 13
= 1 9185
spec 11 1 1229
spec 10 5 15065
subst 15064 9182 15063 15066 9230
= 14635 203
refl 9
law 15069
subst 15068 8 13 1229 15070
subst 15062 15063 9182 15067 15071
subst 13698 9 9182 15072 14684
intro 15073
gen 15074
mp 15053 15061 15075
gen 15076
mp 16 15050 15077
intro 15078
+ 6 203
s 13683
= 15080 15081
imp 10 15082
all 15083
+ 203 0
= 15085 1712
ind 10
+ 6 0
= 15088 1
subst 13638 1 1711 15007 2743
add0 203
law 15091
subst 15089 203 1712 15090 15092
mp 15086 15087 15093
+ 178 6
= 15095 1
s 7
s 9188
= 15098 1
s 9
s 14635
= 15101 203
refl 15100
law 15103
subst 15102 9 13683 15027 15104
= 15098 203
refl 15097
law 15107
subst 15106 7 9 1229 15108
subst 15099 15100 15081 15105 15109
addS 6 1
law 15111
subst 15096 15097 15081 15110 15112
intro 15113
gen 15114
mp 15084 15094 15115
gen 15116
mp 12 15079 15117
intro 15118
+ 0 203
= 15120 203
imp 3 15121
all 15122
= 11348 0
ind 3
mp 15124 15125 11350
+ 0 6
= 15127 1
subst 1727 2 1 1229 1730
addS 0 1
law 15130
subst 15128 1297 203 15129 15131
intro 15132
gen 15133
mp 15123 15126 15134
mp 4 15119 15135"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) :=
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
