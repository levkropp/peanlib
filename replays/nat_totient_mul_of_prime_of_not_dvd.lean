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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
imp 31 7
+ 1 3
* 1 11
s 34
= 33 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 0
= 5 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
s 5
+ 49 3
v n9
v n8
* 51 52
= 50 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 49 13
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 11
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n10
* 76 51
= 12 77
imp 78 7
all 79
imp 80 7
imp 17 18
imp 81 82
all 83
s 58
+ 85 3
s 49
* 87 13
s 88
= 86 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 58
= 66 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
imp 84 102
imp 84 7
= 59 89
imp 105 7
all 106
imp 107 7
+ 94 11
= 66 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 108 114
imp 115 7
imp 104 116
imp 117 7
imp 103 118
imp 119 7
imp 75 120
imp 57 121
all 122
all 123
v n5
s 125
+ 126 3
v n7
v n6
* 128 129
s 130
* 131 11
s 132
= 127 133
imp 134 7
all 135
imp 136 7
* 3 133
+ 138 125
= 5 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 137 144
imp 145 7
imp 146 7
imp 124 147
imp 148 7
imp 149 7
imp 48 150
imp 151 7
imp 152 7
all 153
imp 154 7
imp 155 7
all 156
imp 157 7
= 33 125
imp 159 7
all 160
imp 161 7
+ 1 11
= 163 66
imp 162 164
+ 125 3
= 166 1
imp 167 7
all 168
imp 169 7
= 11 0
imp 170 171
imp 172 7
imp 165 173
imp 174 7
= 50 52
imp 176 7
all 177
imp 178 7
= 12 51
imp 180 7
all 181
imp 182 7
imp 183 82
all 184
imp 185 102
imp 185 7
imp 187 116
imp 188 7
imp 186 189
imp 190 7
imp 75 191
imp 179 192
all 193
all 194
s 13
+ 196 3
s 129
* 198 11
s 199
= 197 200
imp 201 7
all 202
imp 203 7
* 3 200
+ 205 13
= 5 206
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
imp 213 7
imp 195 214
imp 215 7
imp 216 7
imp 48 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
all 223
imp 224 7
= 5 12
imp 225 226
imp 175 227
imp 158 228
all 229
all 230
all 231
imp 32 232
imp 26 233
all 234
all 235"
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
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 731 401
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 731 731
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 819 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 692 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 701 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 819 1229
imp 1230 89
imp 874 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 249 1249
imp 1250 89
imp 688 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 399 731
imp 606 1261
all 1262
imp 1263 89
imp 731 1264
imp 1265 89
imp 1266 89
imp 399 1267
imp 1268 89
imp 606 731
imp 399 1270
all 1271
imp 1272 89
imp 399 1273
imp 1274 89
imp 1275 89
imp 731 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 701 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 705 1287
all 1288
all 1289
all 1290
imp 1286 705
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 701
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 255 5
+ 142 1309
* 255 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 602 731
imp 606 1379
all 1380
imp 1381 89
imp 606 1382
imp 1383 89
imp 1384 89
imp 399 1385
imp 1386 89
imp 399 1379
all 1388
imp 1389 89
imp 606 1390
imp 1391 89
imp 1392 89
imp 731 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 757 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 874 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 688 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 444 255
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 255
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 255
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 255
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 874 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 701
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 768 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 602 1270
all 1510
imp 1511 89
imp 399 1512
imp 1513 89
imp 1514 89
imp 606 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 779 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 757 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 701 255
imp 1548 89
all 1549
imp 1550 89
= 701 142
imp 1552 89
all 1553
imp 1554 89
imp 602 606
imp 659 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 255
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 731 1598
imp 399 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 757
imp 1611 89
all 1612
imp 1613 89
imp 1614 399
imp 399 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 731 607
all 1624
imp 1614 731
imp 731 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 400 89
imp 1658 1222
imp 606 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 705 89
* 555 391
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 555
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 401
all 1677
imp 1678 421
imp 1678 89
imp 1680 435
imp 1681 89
imp 1679 1682
imp 1683 89
imp 322 1684
imp 1670 1685
all 1686
all 1687
* 391 255
s 1689
* 1690 5
s 1691
= 254 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 386 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 568
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 386 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 598 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 254 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 386 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 568
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 386 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 602 401
all 1825
= 184 506
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 401
all 1837
imp 1838 421
imp 1838 89
imp 1840 435
imp 1841 89
imp 1839 1842
imp 1843 89
imp 322 1844
imp 1830 1845
all 1846
all 1847
* 501 5
s 1849
= 254 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 386 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 401
all 1880
imp 1881 421
imp 1881 89
imp 1883 435
imp 1884 89
imp 1882 1885
imp 1886 89
imp 322 1887
imp 554 1888
all 1889
all 1890
imp 1891 587
imp 1892 89
imp 1893 89
imp 386 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 386 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 506
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 501
* 1942 5
s 1943
= 254 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 386 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 386 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 506
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 506 500
+ 2020 256
s 2021
* 2022 5
s 2023
= 254 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 386 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 444 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 386 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 386 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
= 1653 17
imp 2113 89
all 2114
imp 2115 89
imp 1658 1242
imp 399 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
imp 1167 89
all 1751
imp 2123 2124
imp 2122 2125
all 2126
all 2127
imp 1171 1286
imp 705 2129
all 2130
all 2131
all 2132
+ 127 17
= 59 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 400
imp 399 2139
all 2140
imp 2141 1179
imp 1179 2141
imp 2143 89
imp 2142 2144
imp 2145 89
all 2146
all 2147
imp 983 440
all 2149
all 2150
imp 2151 1059
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 983 568
all 2163
all 2164
imp 2165 1059
imp 2166 89
imp 2167 89
imp 386 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 506 500
= 184 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 568
all 2182
all 2183
+ 255 127
s 2185
+ 2186 1
+ 500 142
s 2188
* 2189 5
s 2190
= 2187 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 2185
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2184 2205
imp 2206 89
imp 2207 89
imp 386 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2176 2216
all 2217
all 2218
imp 2162 2219
all 2220
all 2221
* 255 391
= 184 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 519
all 2228
all 2229
* 127 142
s 2231
+ 2232 1
* 127 255
s 2234
* 2235 5
s 2236
= 2233 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 2231
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 2230 2251
imp 2252 89
imp 2253 89
imp 386 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
imp 2162 2263
all 2264
all 2265
= 1653 142
imp 2267 89
all 2268
imp 2269 89
= 1 142
imp 1658 2271
imp 602 2272
all 2273
imp 2274 89
imp 2270 2275
imp 2276 89
imp 1369 89
imp 554 519
all 2279
all 2280
imp 2281 638
imp 2282 89
imp 2283 89
imp 386 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 506 391
= 184 2293
imp 2294 89
all 2295
imp 2296 89
* 555 506
= 59 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 401
all 2303
imp 2304 421
imp 2304 89
imp 2306 435
imp 2307 89
imp 2305 2308
imp 2309 89
imp 322 2310
imp 2297 2311
all 2312
all 2313
* 500 255
s 2315
* 2316 5
s 2317
= 444 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 127
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2314 2332
imp 2333 89
imp 2334 89
imp 386 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 13 163
imp 2343 2344
imp 2292 2345
imp 2278 2346
imp 2277 2347
all 2348
all 2349
all 2350
all 2351
= 208 127
= 2233 2318
imp 2354 89
all 2355
imp 2356 89
+ 2323 2231
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 2314 2366
imp 2367 89
imp 2368 89
imp 386 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2353 2377
imp 2292 2378
imp 2278 2379
imp 2277 2380
all 2381
all 2382
all 2383
all 2384
= 184 2298
imp 2386 89
all 2387
imp 2388 89
imp 2389 1685
all 2390
all 2391
s 1438
+ 2393 1
* 391 500
s 2395
* 2396 5
s 2397
= 2394 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 1438
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2392 2412
imp 2413 89
imp 2414 89
imp 386 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
+ 256 1
= 2424 2398
imp 2425 89
all 2426
imp 2427 89
+ 2403 255
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 2392 2437
imp 2438 89
imp 2439 89
imp 386 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
= 184 1672
imp 2449 89
all 2450
imp 2451 89
imp 2452 1845
all 2453
all 2454
+ 501 1
s 2293
* 2457 5
s 2458
= 2456 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 500
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2455 2473
imp 2474 89
imp 2475 89
imp 386 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 444 2459
imp 2485 89
all 2486
imp 2487 89
+ 2464 127
= 17 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 89
imp 2455 2497
imp 2498 89
imp 2499 89
imp 386 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
= 127 1
imp 2508 2509
imp 2484 2510
= 184 1832
imp 2512 89
all 2513
imp 2514 89
v n12
* 2516 1831
= 59 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 401
all 2522
imp 2523 421
imp 2523 89
imp 2525 435
imp 2526 89
imp 2524 2527
imp 2528 89
imp 322 2529
imp 2515 2530
all 2531
all 2532
s 2298
* 2534 5
s 2535
= 254 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 142
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2533 2550
imp 2551 89
imp 2552 89
imp 386 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 444 2536
imp 2562 89
all 2563
imp 2564 89
+ 2541 127
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 2573 89
imp 2533 2574
imp 2575 89
imp 2576 89
imp 386 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 119
imp 2561 2586
all 2587
v n13
* 2589 2516
= 59 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 401
all 2595
imp 2596 421
imp 2596 89
imp 2598 435
imp 2599 89
imp 2597 2600
imp 2601 89
imp 322 2602
imp 554 2603
all 2604
all 2605
imp 2606 638
imp 2607 89
imp 2608 89
imp 386 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2606 587
imp 2618 89
imp 2619 89
imp 386 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 119
imp 2617 2629
all 2630
all 2631
hyp
spec 654 1438 2633
spec 2632 1438 2634
spec 2588 17 2635
spec 2511 59 2636
mp 2448 2637 2633
= 6 142
imp 1830 568
all 2640
all 2641
= 444 1850
imp 2643 89
all 2644
imp 2645 89
+ 1855 127
= 17 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 2654 89
imp 2642 2655
imp 2656 89
imp 2657 89
imp 386 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
= 1311 142
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
= 1653 255
imp 2672 89
all 2673
imp 2674 89
= 1 255
imp 1658 2676
imp 659 2677
all 2678
imp 2679 89
imp 2675 2680
imp 2681 89
= 1653 500
imp 2683 89
all 2684
imp 2685 89
= 1 500
imp 1658 2687
imp 395 2688
all 2689
imp 2690 89
imp 2686 2691
imp 2692 89
* 500 1
= 2694 255
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
= 184 555
imp 2700 89
all 2701
imp 2702 89
imp 2703 1888
all 2704
all 2705
* 1115 5
s 2707
= 254 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 142
= 17 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
imp 2721 89
imp 2706 2722
imp 2723 89
imp 2724 89
imp 386 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 208 255
= 2233 2459
imp 2735 89
all 2736
imp 2737 89
+ 2464 2231
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
imp 2746 89
imp 2455 2747
imp 2748 89
imp 2749 89
imp 386 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2734 2758
imp 2733 2759
imp 2699 2760
imp 2693 2761
= 1653 391
imp 2763 89
all 2764
imp 2765 89
= 1 391
imp 1658 2767
imp 510 2768
all 2769
imp 2770 89
imp 2766 2771
imp 2772 89
* 391 1
= 2774 500
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
= 184 1671
imp 2780 89
all 2781
imp 2782 89
= 59 1831
imp 2784 89
all 2785
imp 2786 89
imp 2787 401
all 2788
imp 2789 421
imp 2789 89
imp 2791 435
imp 2792 89
imp 2790 2793
imp 2794 89
imp 322 2795
imp 2783 2796
all 2797
all 2798
* 1934 5
s 2800
= 254 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 142
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2799 2815
imp 2816 89
imp 2817 89
imp 386 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 208 500
= 2233 2536
imp 2828 89
all 2829
imp 2830 89
+ 2541 2231
= 17 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 2839 89
imp 2533 2840
imp 2841 89
imp 2842 89
imp 386 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2827 2851
imp 2826 2852
imp 2779 2853
imp 2773 2854
all 2855
= 1653 506
imp 2857 89
all 2858
imp 2859 89
= 1 506
imp 1658 2861
imp 559 2862
all 2863
imp 2864 89
imp 2860 2865
imp 2866 89
* 506 1
= 2868 127
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
= 208 391
* 2516 391
= 184 2875
imp 2876 89
all 2877
imp 2878 89
* 2589 506
= 59 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 401
all 2885
imp 2886 421
imp 2886 89
imp 2888 435
imp 2889 89
imp 2887 2890
imp 2891 89
imp 322 2892
imp 2879 2893
all 2894
all 2895
* 1671 255
s 2897
* 2898 5
s 2899
= 2233 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 2231
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2913 89
imp 2896 2914
imp 2915 89
imp 2916 89
imp 386 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2874 2925
imp 2292 2926
imp 2873 2927
imp 2867 2928
all 2929
all 2930
spec 2384 142 2633
spec 2931 127 2932
spec 2856 1 2933
spec 2762 5 2934
mp 2682 2935 2633
mp 2671 2936 2633
mp 2666 2937 2633
= 183 1
+ 51 5
= 371 255
imp 2941 89
all 2942
imp 2943 89
= 2940 142
imp 2944 2945
+ 255 1
= 2947 51
imp 2948 89
all 2949
imp 2950 89
imp 2951 1241
imp 2952 89
imp 2946 2953
mp 2946 2633 2633
intro 2955
intro 2956
mp 2954 2633 2957
intro 2958
dne 2959
= 371 1652
imp 2961 89
all 2962
imp 2963 89
= 1653 5
imp 2965 89
all 2966
imp 2967 89
imp 2968 692
imp 2964 2969
imp 123 692
imp 688 2971
all 2972
spec 140 51 2633
spec 2973 1652 2974
spec 2970 142 2975
spec 117 51 2633
mp 2964 2976 2977
mp 2675 2633 2633
intro 2979
intro 2980
mp 2681 2633 2981
intro 2982
dne 2983
mp 2675 2978 2984
mp 2944 2960 2985
+ 5 51
= 25 42
spec 15 5 2633
spec 2988 51 2989
+ 17 51
= 1 2991
= 2991 1
+ 5 0
s 2994
+ 17 0
s 2996
= 2997 208
add0 5
law 2999
refl 2995
law 3001
subst 2998 2994 5 3000 3002
addS 5 0
law 3004
subst 2993 2995 6 3003 3005
refl 2987
law 3007
subst 2992 2987 6 3006 3008
subst 2939 2987 2940 2990 3009
subst 2939 2940 142 2986 3010
mp 2639 2938 3011
mp 2423 2638 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
gen 3018
intro 3019
intro 3020
gen 3021
gen 3022
intro 3023
= 444 2398
imp 3025 89
all 3026
imp 3027 89
+ 2403 127
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 2392 3037
imp 3038 89
imp 3039 89
imp 386 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 983 1845
all 3051
all 3052
imp 3053 1059
imp 3054 89
imp 3055 89
imp 386 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
spec 1113 757 2633
spec 3067 757 3068
* 142 255
s 3070
+ 3071 1
= 3072 2398
imp 3073 89
all 3074
imp 3075 89
+ 2403 3070
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 3084 89
imp 2392 3085
imp 3086 89
imp 3087 89
imp 386 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
* 5 17
+ 3097 17
= 42 3098
+ 1575 1
= 8 3100
= 5 1575
imp 3101 3102
spec 40 1 2633
spec 39 3097 3104
spec 3103 17 3105
+ 5 127
= 3107 1
* 1 127
+ 1575 127
= 3109 3110
= 1 183
refl 6
law 3113
subst 3112 6 142 2633 3114
refl 142
law 3116
subst 2676 142 6 3115 3117
= 308 1
* 2940 17
+ 51 17
* 3121 127
= 3122 1
+ 17 3097
+ 1 127
= 128 3125
spec 15 17 2633
spec 3126 3097 3127
* 51 17
+ 3129 3097
* 51 127
+ 3131 1575
+ 1 1575
= 3132 3133
spec 56 17 2633
refl 3130
law 3136
subst 3134 3129 17 3135 3137
* 3121 1
+ 55 70
= 3139 3140
* 2940 1
+ 55 59
= 3142 3143
all 3144
spec 80 51 2633
spec 3145 5 3146
spec 3141 17 3147
subst 3123 3130 3124 3138 3148
subst 3123 3124 3098 3128 3149
= 308 3109
* 6 17
refl 3152
law 3153
subst 3151 6 2940 3010 3154
subst 3119 3120 3098 3150 3155
subst 3111 6 142 3118 3156
= 2424 1850
imp 3158 89
all 3159
imp 3160 89
+ 1855 255
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3169 89
imp 2642 3170
imp 3171 89
imp 3172 89
imp 386 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 2456 2708
imp 3182 89
all 3183
imp 3184 89
+ 2713 500
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 2706 3194
imp 3195 89
imp 3196 89
imp 386 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
* 255 127
= 3125 3206
imp 2508 3207
imp 3205 3208
imp 2699 3209
imp 2693 3210
* 500 5
= 13 3212
imp 2585 3213
imp 2826 3214
imp 2779 3215
imp 2773 3216
all 3217
= 444 2900
imp 3219 89
all 3220
imp 3221 89
+ 2905 127
= 17 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
imp 3230 89
imp 2896 3231
imp 3232 89
imp 3233 89
imp 386 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
* 391 5
= 13 3243
imp 3242 3244
imp 2292 3245
imp 2873 3246
imp 2867 3247
all 3248
all 3249
spec 2351 142 2633
spec 3250 127 3251
spec 3218 17 3252
spec 3211 1 3253
mp 2682 3254 2633
mp 2671 3255 2633
mp 3181 3256 2633
mp 3048 3257 2633
subst 3108 161 3098 3157 3258
mp 3099 3106 3259
subst 2508 1 3097 3260 2633
mp 3096 2633 3261
intro 3262
gen 3263
mp 3050 3069 3264
intro 3265
dne 3266
intro 3267
intro 3268
intro 3269
intro 3270
gen 3271
gen 3272
gen 3273
gen 3274
mp 2385 3024 3275
intro 3276
imp 2297 519
all 3278
all 3279
* 500 142
s 3281
+ 3282 1
= 3283 2318
imp 3284 89
all 3285
imp 3286 89
+ 2323 3281
= 17 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 3295 89
imp 3280 3296
imp 3297 89
imp 3298 89
imp 386 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
+ 127 142
s 3308
+ 3309 1
= 3310 2318
imp 3311 89
all 3312
imp 3313 89
+ 2323 3308
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
imp 3280 3323
imp 3324 89
imp 3325 89
imp 386 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 2389 568
all 3335
all 3336
+ 142 255
s 3338
+ 3339 1
= 3340 2398
imp 3341 89
all 3342
imp 3343 89
+ 2403 3338
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 3337 3353
imp 3354 89
imp 3355 89
imp 386 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3337 3037
imp 3365 89
imp 3366 89
imp 386 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
+ 5 17
= 3376 1
imp 3375 3377
imp 3364 3378
imp 2452 1888
all 3380
all 3381
= 254 2459
imp 3383 89
all 3384
imp 3385 89
+ 2464 142
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 3382 3395
imp 3396 89
imp 3397 89
imp 386 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3382 2497
imp 3407 89
imp 3408 89
imp 386 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 119
imp 3406 3418
all 3419
imp 554 2796
all 3421
all 3422
imp 3423 638
imp 3424 89
imp 3425 89
imp 386 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3423 587
imp 3435 89
imp 3436 89
imp 386 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 119
imp 3434 3446
all 3447
all 3448
spec 654 17 2633
spec 3449 757 3450
spec 3420 13 3451
spec 3379 163 3452
= 254 2398
imp 3454 89
all 3455
imp 3456 89
+ 2403 142
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 3465 89
imp 2392 3466
imp 3467 89
imp 3468 89
imp 386 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
= 1723 2398
imp 3478 89
all 3479
imp 3480 89
+ 2403 1721
= 17 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
imp 3489 89
imp 3337 3490
imp 3491 89
imp 3492 89
imp 386 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 2666 3501
imp 3477 3502
imp 2455 3395
imp 3504 89
imp 3505 89
imp 386 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 444 2708
imp 3515 89
all 3516
imp 3517 89
+ 2713 127
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 2706 3527
imp 3528 89
imp 3529 89
imp 386 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 1723 2459
imp 3539 89
all 3540
imp 3541 89
+ 2464 1721
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 3382 3551
imp 3552 89
imp 3553 89
imp 386 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3538 3562
imp 3514 3563
all 3564
* 1831 391
= 184 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 2530
all 3571
all 3572
* 555 255
s 3574
* 3575 5
s 3576
= 254 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 142
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3573 3591
imp 3592 89
imp 3593 89
imp 386 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3570 2796
all 3603
all 3604
= 1723 3577
imp 3606 89
all 3607
imp 3608 89
+ 3582 1721
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 3605 3618
imp 3619 89
imp 3620 89
imp 386 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3445 3629
imp 3602 3630
all 3631
all 3632
= 1311 5
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
* 2589 555
= 59 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 401
all 3644
imp 3645 421
imp 3645 89
imp 3647 435
imp 3648 89
imp 3646 3649
imp 3650 89
imp 322 3651
imp 2879 3652
all 3653
all 3654
= 254 2900
imp 3656 89
all 3657
imp 3658 89
+ 2905 142
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 3655 3668
imp 3669 89
imp 3670 89
imp 386 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2879 568
all 3680
all 3681
= 1723 2900
imp 3683 89
all 3684
imp 3685 89
+ 2905 1721
= 17 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
imp 3694 89
imp 3682 3695
imp 3696 89
imp 3697 89
imp 386 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 598 3706
imp 3679 3707
all 3708
all 3709
all 3710
imp 3638 3711
imp 2682 3712
spec 2127 127 2633
spec 3713 17 3714
mp 2277 3715 2633
mp 2278 3716 2633
spec 3633 17 3717
spec 3565 1 3718
spec 3503 5 3719
mp 2343 3720 2633
mp 2292 3721 2633
mp 3334 3453 3722
* 255 506
= 184 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 568
all 3729
all 3730
+ 2235 1
* 127 500
s 3733
* 3734 5
s 3735
= 3732 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 2234
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
imp 3749 89
imp 3731 3750
imp 3751 89
imp 3752 89
imp 386 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
* 255 555
= 184 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 1888
all 3767
all 3768
* 127 391
s 3770
* 3771 5
s 3772
= 2233 3773
imp 3774 89
all 3775
imp 3776 89
* 1 3773
+ 3778 2231
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3777 3784
imp 3785 89
imp 3786 89
imp 3769 3787
imp 3788 89
imp 3789 89
imp 386 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
all 3798
imp 2666 3799
spec 2265 17 2633
spec 3800 5 3801
mp 2292 3802 2633
spec 3761 127 3803
mp 3307 3723 3804
intro 3805
intro 3806
intro 3807
intro 3808
gen 3809
gen 3810
gen 3811
gen 3812
mp 2352 3277 3813
intro 3814
* 256 391
= 184 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 519
all 3821
all 3822
+ 338 1
* 784 5
s 3825
= 3824 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 337
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3823 3840
imp 3841 89
imp 3842 89
imp 386 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 2262 3851
all 3852
* 0 500
= 184 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 440
all 3859
all 3860
* 0 127
s 3862
+ 3863 1
* 0 142
s 3865
* 3866 5
s 3867
= 3864 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 3862
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 3861 3882
imp 3883 89
imp 3884 89
imp 386 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
ind 2262
imp 888 519
all 3895
all 3896
+ 3866 1
* 276 5
s 3899
= 3898 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 3865
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 89
imp 3897 3914
imp 3915 89
imp 3916 89
imp 386 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
* 0 5
* 0 17
= 1 3927
spec 49 5 2633
refl 3926
law 3930
subst 3928 3926 0 3929 3931
imp 390 519
all 3933
all 3934
imp 3935 457
imp 3936 89
imp 3937 89
imp 386 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
= 1 3926
spec 49 1 2633
refl 48
law 3949
subst 3947 48 0 3948 3950
spec 683 5 2633
subst 3946 0 48 3951 3952
subst 3925 0 3926 3932 3953
mp 3893 3894 3954
imp 888 568
all 3956
all 3957
* 253 255
s 3959
+ 3960 1
= 3961 3900
imp 3962 89
all 3963
imp 3964 89
+ 3905 3959
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 3973 89
imp 3958 3974
imp 3975 89
imp 3976 89
imp 386 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
* 1 17
+ 17 3986
* 208 17
* 5 127
+ 127 3989
= 3990 1
+ 3986 17
* 6 127
= 1 3993
= 3993 1
* 371 17
* 2940 127
= 3997 1
spec 3126 3986 3127
+ 3129 3986
+ 3131 3989
+ 1 3989
= 4001 4002
refl 4000
law 4004
subst 4003 3129 17 3135 4005
spec 3145 1 3146
spec 3144 17 4007
subst 3998 4000 3987 4006 4008
subst 3998 3987 3992 3999 4009
= 3993 3109
= 6 1
+ 1 51
spec 15 1 2633
spec 14 51 4014
= 1 2987
= 2987 1
+ 1 0
s 4018
= 2995 208
add0 1
law 4021
refl 4019
law 4023
subst 4020 4018 1 4022 4024
addS 1 0
law 4026
subst 4017 4019 208 4025 4027
refl 4013
law 4029
subst 4016 4013 208 4028 4030
subst 4012 4013 371 4015 4031
refl 3988
law 4033
subst 4011 208 371 4032 4034
subst 3995 3996 3992 4010 4035
subst 3994 3988 3992 4036 4034
subst 3991 3992 3988 4037 3999
* 500 506
+ 506 4039
= 184 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 568
all 4045
all 4046
* 142 500
+ 500 4048
s 4049
* 4050 5
s 4051
= 444 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 127
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4047 4066
imp 4067 89
imp 4068 89
imp 386 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
+ 5 64
* 208 5
= 3124 1
+ 64 5
= 1 3152
= 3152 1
* 371 5
= 3120 1
spec 2988 64 2989
+ 372 64
+ 1 3097
= 3130 4088
spec 56 5 2633
refl 4087
law 4091
subst 4089 372 5 4090 4092
spec 3144 5 4007
subst 4085 4087 4078 4093 4094
subst 4085 4078 4081 4086 4095
= 3152 3986
refl 4079
law 4098
subst 4097 208 371 4032 4099
subst 4083 4084 4081 4096 4100
subst 4082 4079 4081 4101 4099
subst 4080 4081 4079 4102 4086
= 184 4039
imp 4104 89
all 4105
imp 4106 89
imp 4107 568
all 4108
all 4109
s 4048
* 4111 5
s 4112
= 444 4113
imp 4114 89
all 4115
imp 4116 89
* 1 4113
+ 4118 127
= 17 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4117 4124
imp 4125 89
imp 4126 89
imp 4110 4127
imp 4128 89
imp 4129 89
imp 386 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
= 2187 4052
imp 4139 89
all 4140
imp 4141 89
+ 4057 2185
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 4047 4151
imp 4152 89
imp 4153 89
imp 386 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4138 4162
imp 983 1888
all 4164
all 4165
imp 4166 1059
imp 4167 89
imp 4168 89
imp 386 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
+ 555 500
= 184 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 1888
all 4183
all 4184
+ 500 127
s 4186
+ 4187 1
+ 391 142
s 4189
* 4190 5
s 4191
= 4188 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 4186
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
imp 4205 89
imp 4185 4206
imp 4207 89
imp 4208 89
imp 386 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4177 4217
all 4218
imp 983 2796
all 4220
all 4221
imp 4222 1059
imp 4223 89
imp 4224 89
imp 386 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
+ 1671 500
= 184 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 2796
all 4239
all 4240
+ 506 142
s 4242
* 4243 5
s 4244
= 2187 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 2185
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
imp 4258 89
imp 4241 4259
imp 4260 89
imp 4261 89
imp 386 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4233 4270
all 4271
all 4272
imp 2666 4273
spec 2221 17 2633
spec 4274 5 4275
mp 2292 4276 2633
spec 4219 3986 4277
spec 4163 64 4278
mp 2262 4279 2633
subst 4077 4078 4079 4103 4280
subst 3985 3987 3988 4038 4281
intro 4282
gen 4283
mp 3853 3955 4284
intro 4285
gen 4286
gen 4287
mp 2266 3815 4288
intro 4289
imp 505 568
all 4291
all 4292
imp 4293 539
imp 4294 89
imp 4295 89
imp 386 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
+ 506 501
= 184 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 568
all 4310
all 4311
+ 500 253
s 4313
* 4314 5
s 4315
= 2187 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 2185
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 4312 4330
imp 4331 89
imp 4332 89
imp 386 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4304 4341
all 4342
imp 2218 4343
all 4344
+ 391 0
= 184 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 519
all 4351
all 4352
+ 255 0
s 4354
* 4355 5
s 4356
= 1723 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 1721
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4373 89
imp 386 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 3946 4382
all 4383
ind 2218
+ 506 0
= 184 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 568
all 4391
all 4392
+ 500 0
s 4394
* 4395 5
s 4396
= 2187 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 2185
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 89
imp 4393 4411
imp 4412 89
imp 4413 89
imp 386 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 3935 672
imp 4423 89
imp 4424 89
imp 386 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 390 568
all 4434
all 4435
imp 4436 672
imp 4437 89
imp 4438 89
imp 386 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4436 457
imp 4448 89
imp 4449 89
imp 386 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
= 0 1
imp 4458 4459
imp 4447 4460
imp 390 1888
all 4462
all 4463
= 254 373
imp 4465 89
all 4466
imp 4467 89
+ 378 142
= 17 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 89
imp 4464 4477
imp 4478 89
imp 4479 89
imp 386 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4464 457
imp 4489 89
imp 4490 89
imp 386 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 119
imp 4488 4500
all 4501
spec 3449 0 3450
spec 4502 0 4503
spec 4461 1 4504
spec 683 17 2633
mp 4433 4505 4506
mp 3946 4507 2633
+ 4355 1
= 4509 3900
imp 4510 89
all 4511
imp 4512 89
+ 3905 4354
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 3958 4522
imp 4523 89
imp 4524 89
imp 386 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
+ 127 0
= 1 4534
add0 17
law 4536
refl 2996
law 4538
subst 4535 2996 17 4537 4539
= 1 2996
refl 2994
law 4542
subst 4541 2994 5 3000 4543
subst 2666 5 2994 4544 2633
subst 4533 17 2996 4540 4545
subst 4422 0 1 4508 4546
intro 4547
gen 4548
mp 4384 4385 4549
imp 1902 89
all 4551
imp 4233 89
all 4553
imp 4554 89
spec 1113 127 2633
spec 4555 5 4556
+ 555 1115
= 184 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 1888
all 4563
all 4564
+ 2189 1
+ 391 256
s 4567
* 4568 5
s 4569
= 4566 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 2188
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
imp 4583 89
imp 4565 4584
imp 4585 89
imp 4586 89
imp 386 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
+ 555 391
= 184 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 1888
all 4601
all 4602
+ 391 255
s 4604
* 4605 5
s 4606
= 4188 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 4186
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
imp 4620 89
imp 4603 4621
imp 4622 89
imp 4623 89
imp 386 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 659 607
all 4633
imp 4634 89
+ 1671 1934
= 184 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 2796
all 4641
all 4642
+ 391 127
s 4644
+ 4645 1
s 4305
* 4647 5
s 4648
= 4646 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 4644
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
imp 4662 89
imp 4643 4663
imp 4664 89
imp 4665 89
imp 386 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4634 209
imp 4635 119
imp 4676 89
imp 4675 4677
imp 1119 1888
all 4679
all 4680
= 254 1125
imp 4682 89
all 4683
imp 4684 89
+ 1130 142
= 17 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
imp 4693 89
imp 4681 4694
imp 4695 89
imp 4696 89
imp 386 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 1830 2796
all 4706
all 4707
imp 4708 1864
imp 4709 89
imp 4710 89
imp 386 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 1938 2796
all 4720
all 4721
imp 4722 2062
imp 4723 89
imp 4724 89
imp 386 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 602 400
imp 395 4734
all 4735
imp 4736 1151
imp 4736 89
imp 4738 1153
imp 4739 89
imp 4737 4740
imp 4741 89
imp 4733 4742
imp 4719 4743
= 59 2516
imp 4745 89
all 4746
imp 4747 89
imp 4748 401
all 4749
imp 4750 421
imp 4750 89
imp 4752 435
imp 4753 89
imp 4751 4754
imp 4755 89
imp 322 4756
imp 2703 4757
all 4758
all 4759
imp 4760 2722
imp 4761 89
imp 4762 89
imp 386 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
s 555
= 184 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 4757
all 4777
all 4778
s 1115
* 4780 5
s 4781
= 444 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 127
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
imp 4795 89
imp 4779 4796
imp 4797 89
imp 4798 89
imp 386 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 659 400
imp 510 4808
all 4809
imp 4810 1151
imp 4810 89
imp 4812 1153
imp 4813 89
imp 4811 4814
imp 4815 89
imp 4807 4816
imp 4771 4817
all 4818
= 59 2589
imp 4820 89
all 4821
imp 4822 89
imp 4823 401
all 4824
imp 4825 421
imp 4825 89
imp 4827 435
imp 4828 89
imp 4826 4829
imp 4830 89
imp 322 4831
imp 554 4832
all 4833
all 4834
imp 4835 638
imp 4836 89
imp 4837 89
imp 386 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 1119 4832
all 4847
all 4848
imp 4849 1139
imp 4850 89
imp 4851 89
imp 386 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 559 607
all 4861
imp 4862 1151
imp 4862 89
imp 4864 1153
imp 4865 89
imp 4863 4866
imp 4867 89
imp 4860 4868
imp 4846 4869
all 4870
all 4871
spec 1162 142 2633
spec 4872 17 4873
spec 4819 1 4874
spec 4744 5 4875
mp 1902 4876 2633
mp 4705 4877 2633
mp 4676 2633 2633
intro 4879
intro 4880
mp 4678 4878 4881
intro 4882
dne 4883
mp 4635 4884 2633
refl 5
law 4886
subst 1242 5 1 4885 4887
imp 888 2796
all 4889
all 4890
+ 4190 1
= 4892 3900
imp 4893 89
all 4894
imp 4895 89
+ 3905 4189
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 89
imp 4891 4905
imp 4906 89
imp 4907 89
imp 386 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
s 148
+ 142 183
= 2186 1
+ 17 142
+ 51 4920
+ 255 276
= 1 4922
= 4922 1
+ 142 3121
+ 51 127
+ 255 4926
= 4927 1
+ 51 148
+ 51 2185
= 4930 371
+ 1 255
= 2947 4932
spec 15 142 2633
spec 4933 17 4934
refl 4929
law 4936
subst 4931 148 4920 4935 4937
+ 255 371
+ 51 2947
= 4939 4940
+ 500 8
+ 500 1
+ 5 4943
= 4942 4944
all 4945
spec 34 142 2633
spec 4946 51 4947
spec 4941 17 4948
subst 4928 4929 4921 4938 4949
= 4922 2947
= 276 1
spec 3126 51 3127
+ 127 51
= 1 4954
= 4954 1
s 4534
= 4957 208
refl 2997
law 4959
subst 4958 2996 17 4537 4960
addS 17 0
law 4962
subst 4956 2997 183 4961 4963
refl 2991
law 4965
subst 4955 2991 183 4964 4966
subst 4952 2991 3121 4953 4967
refl 4918
law 4969
subst 4951 183 3121 4968 4970
subst 4924 4925 4921 4950 4971
subst 4923 4918 4921 4972 4970
+ 4920 51
+ 127 255
+ 4975 51
= 4976 1
+ 51 142
+ 17 4978
+ 127 371
+ 51 128
= 4980 4981
+ 142 8
+ 5 143
= 4983 4984
all 4985
spec 34 17 2633
spec 4986 51 4987
spec 4982 142 4988
+ 142 51
+ 17 4990
+ 255 51
+ 127 4992
= 4993 128
spec 4933 51 4934
refl 4991
law 4996
subst 4994 4990 4978 4995 4997
+ 4975 1
+ 127 2947
= 4999 5000
+ 142 5
+ 5002 1
= 5003 4983
all 5004
spec 23 17 2633
spec 5005 142 5006
spec 5001 51 5007
subst 4977 4991 4979 4998 5008
subst 4977 4979 4921 4989 5009
s 4920
= 1 4976
+ 4920 0
s 5013
+ 4975 0
s 5015
= 5016 208
add0 4920
law 5018
refl 5014
law 5020
subst 5017 5013 4920 5019 5021
addS 4920 0
law 5023
subst 4977 5014 5011 5022 5024
refl 4974
law 5026
subst 5012 4974 5011 5025 5027
= 2186 208
refl 4917
law 5030
subst 5029 148 4920 4935 5031
subst 4919 5011 4974 5028 5032
subst 4919 4974 4921 5010 5033
subst 4919 4921 4918 4973 5034
+ 1671 506
s 5036
= 184 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 2796
all 5042
all 5043
s 2177
s 5045
* 5046 5
s 5047
= 444 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 127
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
imp 5044 5062
imp 5063 89
imp 5064 89
imp 386 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
refl 128
law 5074
= 59 2188
imp 5076 89
all 5077
imp 5078 89
imp 5079 400
imp 659 5080
all 5081
imp 5082 89
= 184 5036
imp 5084 89
all 5085
imp 5086 89
imp 5087 2796
all 5088
all 5089
* 5045 5
s 5091
= 444 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 127
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
imp 5090 5106
imp 5107 89
imp 5108 89
imp 386 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
= 59 4604
imp 5118 89
all 5119
imp 5120 89
imp 5121 400
imp 395 5122
all 5123
imp 5124 89
imp 5125 5073
imp 5117 5126
imp 983 4757
all 5128
all 5129
imp 5130 1059
imp 5131 89
imp 5132 89
imp 386 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 505 4757
all 5142
all 5143
imp 5144 539
imp 5145 89
imp 5146 89
imp 386 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 514 5155
imp 5141 5156
all 5157
spec 1077 142 2633
spec 5158 148 5159
spec 5127 128 5160
mp 4632 5161 2633
imp 5082 4634
imp 4634 5082
imp 5164 89
imp 5163 5165
+ 391 17
= 59 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 400
imp 395 5172
all 5173
imp 395 1177
all 5175
imp 5174 5176
imp 5176 5174
imp 5178 89
imp 5177 5179
imp 5180 89
spec 2147 142 2633
spec 5181 17 5182
mp 5163 2633 2633
intro 5184
intro 5185
mp 5166 5183 5186
intro 5187
dne 5188
mp 5082 5189 2633
mp 4634 2633 5190
intro 5191
mp 5083 5162 5192
subst 5073 128 128 5075 5193
subst 4916 4917 4918 5035 5194
subst 4674 1 5 4888 5195
mp 4595 2633 5196
intro 5197
mp 4675 2633 2633
intro 5199
intro 5200
mp 4678 4878 5201
intro 5202
dne 5203
mp 4634 5204 2633
subst 1242 5 208 5205 4887
+ 391 253
s 5207
+ 5208 1
= 5209 3900
imp 5210 89
all 5211
imp 5212 89
+ 3905 5207
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
imp 4891 5222
imp 5223 89
imp 5224 89
imp 386 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
s 128
+ 127 208
s 5002
= 5236 1
+ 51 3125
+ 142 6
= 1 5239
= 5239 1
+ 142 2940
= 5242 1
+ 51 5002
= 5244 371
+ 1 142
= 143 5246
spec 15 127 2633
spec 5247 1 5248
refl 4981
law 5250
subst 5245 128 3125 5249 5251
+ 142 371
+ 51 143
= 5253 5254
+ 255 8
+ 5 2947
= 5256 5257
all 5258
spec 34 127 2633
spec 5259 51 5260
spec 5255 1 5261
subst 5243 4981 5238 5252 5262
= 5239 143
refl 5235
law 5265
subst 5264 208 371 4032 5266
subst 5241 4980 5238 5263 5267
subst 5240 5235 5238 5268 5266
+ 3125 51
+ 5 142
+ 5271 51
= 5272 1
+ 1 4926
+ 5 371
+ 51 8
= 5275 5276
spec 34 1 2633
spec 33 51 5278
spec 5277 127 5279
+ 1 4954
+ 5 4990
= 5282 8
spec 5247 51 5248
refl 5281
law 5285
subst 5283 4954 4926 5284 5286
+ 5271 1
= 5288 4984
spec 23 1 2633
spec 22 127 5290
spec 5289 51 5291
subst 5273 5281 5274 5287 5292
subst 5273 5274 5238 5280 5293
s 3125
= 1 5272
+ 3125 0
s 5297
+ 5271 0
s 5299
= 5300 208
add0 3125
law 5302
refl 5298
law 5304
subst 5301 5297 3125 5303 5305
addS 3125 0
law 5307
subst 5273 5298 5295 5306 5308
refl 5270
law 5310
subst 5296 5270 5295 5309 5311
= 5236 208
refl 5234
law 5314
subst 5313 128 3125 5249 5315
subst 5237 5295 5270 5312 5316
subst 5237 5270 5238 5294 5317
subst 5237 5238 5235 5269 5318
= 1080 5048
imp 5320 89
all 5321
imp 5322 89
+ 5053 276
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 89
imp 5044 5332
imp 5333 89
imp 5334 89
imp 386 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5124 5343
imp 5117 5344
imp 5144 1093
imp 5346 89
imp 5347 89
imp 386 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 512 5356
imp 5141 5357
all 5358
spec 1108 142 2633
spec 5359 148 5360
spec 5345 128 5361
mp 4632 5362 2633
mp 5164 2633 2633
intro 5364
intro 5365
mp 5166 5183 5366
intro 5367
dne 5368
mp 4634 5369 2633
mp 5082 5363 5370
subst 5073 5234 5235 5319 5371
subst 5233 4917 4918 5035 5372
subst 4674 208 5 5206 5373
mp 4595 2633 5374
intro 5375
mp 4635 5198 5376
intro 5377
dne 5378
intro 5379
imp 4708 2655
imp 5381 89
imp 5382 89
imp 386 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
= 4646 5092
imp 5392 89
all 5393
imp 5394 89
+ 5097 4644
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 5090 5404
imp 5405 89
imp 5406 89
imp 386 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5391 5415
spec 5416 1 2633
mp 1902 5417 2633
mp 4632 5380 5418
mp 4595 2633 5419
intro 5420
gen 5421
mp 4552 4557 5422
intro 5423
dne 5424
intro 5425
gen 5426
intro 5427
gen 5428
mp 4345 4550 5429
intro 5430
gen 5431
gen 5432
mp 2222 4290 5433
intro 5434
= 59 1721
imp 5436 89
all 5437
imp 5438 89
imp 5439 400
imp 606 5440
spec 5441 1 2633
mp 399 5442 2633
= 70 142
imp 5444 89
all 5445
imp 5446 89
= 70 5002
imp 5448 89
all 5449
imp 5450 89
imp 1167 5451
imp 5447 5452
spec 2132 1 2633
spec 2131 17 5454
spec 5453 5 5455
mp 399 5456 2633
mp 731 5457 2633
mp 2138 5443 5458
intro 5459
intro 5460
gen 5461
intro 5462
mp 2142 2633 5463
spec 1071 1 2633
mp 399 5465 2633
imp 5451 1167
imp 5447 5467
spec 1290 1 2633
spec 1289 17 5469
spec 5468 5 5470
mp 399 5471 2633
mp 2138 5472 2633
mp 731 5466 5473
intro 5474
intro 5475
gen 5476
intro 5477
mp 2143 5464 5478
intro 5479
gen 5480
gen 5481
mp 2148 5435 5482
intro 5483
= 1344 2134
imp 5485 89
all 5486
imp 5487 89
= 1344 17
imp 5489 89
all 5490
= 1311 1721
imp 5492 89
all 5493
imp 5494 89
* 142 8
= 5496 2134
spec 5493 8 2633
* 255 18
= 5499 1
+ 1342 1344
* 255 17
+ 5502 1309
= 5503 1
= 1310 143
refl 1354
law 5506
subst 5505 1344 17 2633 5507
+ 1 1309
= 5503 5509
refl 5501
law 5511
subst 5510 1342 127 2633 5512
subst 5504 1354 2134 5508 5513
* 255 25
+ 5502 1311
= 5515 5516
* 500 8
+ 3212 2694
= 5518 5519
all 5520
spec 74 142 2633
spec 5521 5 5522
spec 5517 1 5523
subst 5500 5501 2134 5514 5524
mp 5497 5498 5525
intro 5526
mp 5495 2633 5527
intro 5528
gen 5529
mp 5491 2633 5530
intro 5531
dne 5532
mp 5488 2633 5533
intro 5534
gen 5535
mp 704 2633 5536
intro 5537
dne 5538
intro 5539
intro 5540
gen 5541
gen 5542
gen 5543
mp 2133 5484 5544
intro 5545
* 555 1115
= 184 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 1685
all 5552
all 5553
* 391 256
s 5555
* 5556 5
s 5557
= 254 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 142
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 5554 5572
imp 5573 89
imp 5574 89
imp 386 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5551 568
all 5584
all 5585
= 1723 5558
imp 5587 89
all 5588
imp 5589 89
+ 5563 1721
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5590 5596
imp 5597 89
imp 5598 89
imp 5586 5599
imp 5600 89
imp 5601 89
imp 386 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 1150 5610
imp 5583 5611
all 5612
all 5613
imp 1751 5614
all 5615
* 506 0
= 184 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 2311
all 5622
all 5623
* 500 0
s 5625
* 5626 5
s 5627
= 254 5628
imp 5629 89
all 5630
imp 5631 89
* 1 5628
+ 5633 142
= 17 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
imp 5641 89
imp 5624 5642
imp 5643 89
imp 5644 89
imp 386 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5621 519
all 5654
all 5655
= 1723 5628
imp 5657 89
all 5658
imp 5659 89
+ 5633 1721
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 89
imp 5656 5669
imp 5670 89
imp 5671 89
imp 386 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 3946 5680
imp 5653 5681
all 5682
all 5683
ind 1751
imp 554 1685
all 5686
all 5687
imp 5688 638
imp 5689 89
imp 5690 89
imp 386 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
= 1723 573
imp 5700 89
all 5701
imp 5702 89
+ 578 1721
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 5711 89
imp 571 5712
imp 5713 89
imp 5714 89
imp 386 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 4458 5723
imp 5699 5724
all 5725
all 5726
* 5 0
* 17 0
= 1 5729
mul0 5
law 5731
refl 5728
law 5733
subst 5730 5728 0 5732 5734
= 1 18
= 13 5
imp 390 2311
all 5738
all 5739
imp 5740 4477
imp 5741 89
imp 5742 89
imp 386 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 390 1685
all 5752
all 5753
imp 5754 457
imp 5755 89
imp 5756 89
imp 386 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 206
spec 470 757 2633
spec 5766 5 5767
mp 5751 5768 2633
subst 1242 5 0 5769 4887
spec 3 1 2633
subst 5737 0 5 5770 5771
refl 8
law 5773
subst 5736 8 1 5772 5774
subst 4458 1 8 5775 2633
intro 5776
intro 5777
gen 5778
gen 5779
subst 5727 0 5728 5735 5780
mp 5684 5685 5781
= 127 208
imp 5783 89
all 5784
spec 213 17 2633
= 0 17
imp 4459 89
imp 692 5788
spec 204 0 2633
spec 5789 17 5790
spec 2970 17 2975
mp 2964 5792 2977
mp 1657 2633 2633
intro 5794
intro 5795
mp 1663 2633 5796
intro 5797
dne 5798
mp 1657 5793 5799
mp 874 5791 5800
refl 17
law 5802
subst 1222 17 0 2633 5803
mp 5787 5801 5804
intro 5805
mp 1542 5786 5806
* 1671 1934
= 184 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 1845
all 5813
all 5814
* 506 501
s 5816
* 5817 5
s 5818
= 254 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 142
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
imp 5832 89
imp 5815 5833
imp 5834 89
imp 5835 89
imp 386 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5812 1888
all 5845
all 5846
= 1723 5819
imp 5848 89
all 5849
imp 5850 89
+ 5824 1721
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 5859 89
imp 5847 5860
imp 5861 89
imp 5862 89
imp 386 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 2073 5871
imp 5844 5872
all 5873
all 5874
imp 554 2530
all 5876
all 5877
imp 5878 638
imp 5879 89
imp 5880 89
imp 386 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 4776 2796
all 5890
all 5891
imp 5892 4796
imp 5893 89
imp 5894 89
imp 386 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 3423 5712
imp 5904 89
imp 5905 89
imp 386 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5903 5914
imp 5889 5915
all 5916
all 5917
+ 163 208
* 127 6
+ 3986 6
* 1 183
= 5921 5922
refl 127
law 5924
subst 2271 127 208 2633 5925
+ 3152 6
= 5927 1
+ 1 4081
+ 51 5929
* 208 6
* 6 183
= 1 5932
= 5932 1
* 371 2940
* 2940 3121
= 5936 1
+ 1 64
+ 2940 5938
+ 5 3097
+ 3121 5940
= 5941 1
+ 5 5938
+ 51 5943
+ 17 5940
+ 51 5945
= 5946 371
= 5945 1
+ 1 4078
+ 5 3124
= 5950 8
refl 5949
law 5952
subst 5951 4078 4081 4086 5953
+ 127 8
+ 5 128
= 5955 5956
all 5957
spec 34 5 2633
spec 5958 1 5959
spec 32 64 5960
subst 5948 5949 5929 5954 5961
refl 5944
law 5963
subst 5947 5943 5929 5962 5964
+ 3121 1
+ 51 25
= 5966 5967
+ 2940 1
= 5969 5276
all 5970
spec 23 51 2633
spec 5971 5 5972
spec 5968 5938 5973
subst 5942 5944 5930 5965 5974
* 51 2940
* 1 2940
+ 5976 5977
* 51 3121
* 5 3121
+ 5979 5980
= 5981 1
+ 2940 5977
+ 3121 5980
= 5984 5966
= 5980 1
+ 52 64
* 5 51
+ 5988 3097
= 5989 4088
spec 53 1 2633
refl 5987
law 5992
subst 5990 52 1 5991 5993
* 5 371
+ 5988 59
= 5995 5996
spec 74 1 2633
spec 73 51 5998
spec 5997 5 5999
subst 5986 5987 5938 5994 6000
refl 5983
law 6002
subst 5985 5977 5938 6001 6003
+ 1 5980
= 5981 6005
= 5979 1
* 51 51
+ 6008 372
+ 6008 3129
= 6010 1
+ 51 372
+ 51 3129
= 6013 371
refl 6012
law 6015
subst 6014 372 5 4090 6016
+ 1 3129
= 6010 6018
spec 56 51 2633
refl 6009
law 6021
subst 6019 6008 51 6020 6022
subst 6011 6012 2940 6017 6023
* 51 371
+ 6008 55
= 6025 6026
* 51 8
+ 372 55
= 6028 6029
all 6030
spec 74 51 2633
spec 6031 51 6032
spec 6027 5 6033
subst 6007 6009 2940 6024 6034
refl 5978
law 6036
subst 6006 5976 2940 6035 6037
subst 5982 5983 5939 6004 6038
spec 3144 2940 4007
subst 5937 5978 5939 6039 6040
subst 5937 5939 5930 5975 6041
* 371 6
* 2940 183
= 6044 3142
refl 6043
law 6046
subst 6045 6 2940 3010 6047
= 5932 5922
refl 5931
law 6050
subst 6049 208 371 4032 6051
subst 5934 6043 5935 6048 6052
subst 5934 5935 5930 6042 6053
subst 5933 5931 5930 6054 6051
+ 4081 371
+ 3098 2940
= 6057 1
+ 51 13
+ 64 6059
+ 51 3376
+ 3097 6061
= 6062 1
+ 64 13
+ 51 6064
+ 3097 3376
+ 51 6066
= 6067 371
+ 3097 8
+ 3097 1
+ 5 6070
= 6069 6071
+ 1575 8
+ 5 3100
= 6073 6074
all 6075
spec 34 64 2633
spec 6076 1 6077
spec 6072 5 6078
refl 6065
law 6080
subst 6068 6064 5929 6079 6081
+ 3097 371
+ 51 6070
= 6083 6084
spec 6076 51 6077
spec 6085 13 6086
subst 6063 6065 5930 6082 6087
+ 64 5275
+ 17 2940
+ 3097 6090
= 6091 6070
= 6090 1
+ 51 18
= 6094 371
spec 2988 1 2989
refl 5276
law 6097
subst 6095 8 13 6096 6098
+ 17 371
= 6100 5967
spec 5958 51 5959
spec 6101 1 6102
subst 6093 5276 6059 6099 6103
refl 6089
law 6105
subst 6092 5275 6059 6104 6106
+ 3098 1
+ 3097 25
= 6108 6109
+ 1575 5
+ 6111 1
= 6112 6073
all 6113
spec 23 64 2633
spec 6114 5 6115
spec 6110 371 6116
subst 6058 6089 6060 6107 6117
subst 6058 6060 5930 6088 6118
+ 4081 208
+ 3098 6
= 6121 6108
refl 6120
law 6123
subst 6122 208 371 4032 6124
+ 1 6
= 5927 6126
+ 4079 208
refl 6128
law 6129
subst 6127 4079 4081 4101 6130
subst 5928 6120 6056 6125 6131
subst 5928 6056 5930 6119 6132
subst 5928 5930 5931 6055 6133
subst 5923 208 127 5926 6134
* 1831 555
+ 6136 1115
= 184 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 2530
all 6142
all 6143
+ 1666 256
s 6145
* 6146 5
s 6147
= 254 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 142
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 89
imp 6144 6162
imp 6163 89
imp 6164 89
imp 386 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6141 2796
all 6174
all 6175
= 1723 6148
imp 6177 89
all 6178
imp 6179 89
+ 6153 1721
= 17 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
imp 6188 89
imp 6176 6189
imp 6190 89
imp 6191 89
imp 386 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 5903 6200
imp 6173 6201
all 6202
all 6203
imp 1447 6204
= 184 2011
imp 6206 89
all 6207
imp 6208 89
imp 6209 1845
all 6210
all 6211
s 2020
* 6213 5
s 6214
= 254 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 142
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
imp 6228 89
imp 6212 6229
imp 6230 89
imp 6231 89
imp 386 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 1905 2655
imp 6241 89
imp 6242 89
imp 386 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6209 1888
all 6252
all 6253
= 1723 6215
imp 6255 89
all 6256
imp 6257 89
+ 6220 1721
= 17 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
imp 6266 89
imp 6254 6267
imp 6268 89
imp 6269 89
imp 386 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6251 6278
imp 6240 6279
all 6280
all 6281
= 7 500
imp 6283 89
all 6284
imp 6285 89
* 2516 506
+ 6287 1115
= 184 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 2603
all 6293
all 6294
* 1671 500
+ 6296 256
s 6297
* 6298 5
s 6299
= 254 6300
imp 6301 89
all 6302
imp 6303 89
* 1 6300
+ 6305 142
= 17 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6304 6311
imp 6312 89
imp 6313 89
imp 6295 6314
imp 6315 89
imp 6316 89
imp 386 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 1938 4757
all 6326
all 6327
imp 6328 2062
imp 6329 89
imp 6330 89
imp 386 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6292 4757
all 6340
all 6341
= 1723 6300
imp 6343 89
all 6344
imp 6345 89
+ 6305 1721
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
imp 6354 89
imp 6342 6355
imp 6356 89
imp 6357 89
imp 386 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6339 6366
imp 6325 6367
all 6368
all 6369
imp 6286 6370
all 6371
imp 3633 6372
imp 2671 6373
imp 2682 6374
= 2694 17
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
= 7 391
imp 6381 89
all 6382
imp 6383 89
+ 2880 1115
= 184 6385
imp 6386 89
all 6387
imp 6388 89
v n14
* 6390 1671
= 59 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 401
all 6396
imp 6397 421
imp 6397 89
imp 6399 435
imp 6400 89
imp 6398 6401
imp 6402 89
imp 322 6403
imp 6389 6404
all 6405
all 6406
* 1831 500
+ 6408 256
s 6409
* 6410 5
s 6411
= 254 6412
imp 6413 89
all 6414
imp 6415 89
* 1 6412
+ 6417 142
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6416 6423
imp 6424 89
imp 6425 89
imp 6407 6426
imp 6427 89
imp 6428 89
imp 386 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6389 1888
all 6438
all 6439
= 1723 6412
imp 6441 89
all 6442
imp 6443 89
+ 6417 1721
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 6440 6453
imp 6454 89
imp 6455 89
imp 386 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 2073 6464
imp 6437 6465
all 6466
all 6467
imp 6384 6468
all 6469
imp 3710 6470
imp 6380 6471
imp 2693 6472
all 6473
spec 2111 127 2633
spec 6474 17 6475
spec 6375 5 6476
mp 2277 6477 2633
mp 2278 6478 2633
mp 6282 6479 2633
spec 6205 1 6480
imp 4012 201
spec 125 208 2633
spec 6482 127 6483
mp 2353 6484 5926
mp 1406 6481 6485
subst 5918 5919 5920 6135 6486
mp 5875 2633 6487
intro 6488
gen 6489
mp 5785 5807 6490
intro 6491
dne 6492
intro 6493
gen 6494
mp 5616 5782 6495
intro 6496
intro 6497
gen 6498
gen 6499
mp 2128 5546 6500
intro 6501
= 405 142
imp 6503 89
all 6504
imp 6505 89
+ 2011 4780
= 184 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 1845
all 6512
all 6513
+ 2020 1123
s 6515
* 6516 5
s 6517
= 254 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 142
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
imp 6531 89
imp 6514 6532
imp 6533 89
imp 6534 89
imp 386 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6511 1888
all 6544
all 6545
= 1723 6518
imp 6547 89
all 6548
imp 6549 89
+ 6523 1721
= 17 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
imp 6558 89
imp 6546 6559
imp 6560 89
imp 6561 89
imp 386 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 2073 6570
imp 6543 6571
all 6572
all 6573
imp 6506 6574
imp 2105 6575
all 6576
+ 1666 51
= 184 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 1685
all 6583
all 6584
+ 1689 51
s 6586
* 6587 5
s 6588
= 254 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 142
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
imp 6602 89
imp 6585 6603
imp 6604 89
imp 6605 89
imp 386 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6582 568
all 6615
all 6616
= 1723 6589
imp 6618 89
all 6619
imp 6620 89
+ 6594 1721
= 17 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
imp 6629 89
imp 6617 6630
imp 6631 89
imp 6632 89
imp 386 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 1150 6641
imp 6614 6642
all 6643
all 6644
imp 874 6645
ind 2105
imp 554 1845
all 6648
all 6649
imp 6650 638
imp 6651 89
imp 6652 89
imp 386 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 1891 5712
imp 6662 89
imp 6663 89
imp 386 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 2073 6672
imp 6661 6673
all 6674
all 6675
+ 70 51
s 163
= 6678 1
+ 51 3986
+ 163 51
= 1 6681
= 6681 1
+ 3986 51
+ 3989 1
= 6685 4002
spec 15 3986 2633
spec 6686 51 6687
= 6681 4013
= 701 3109
spec 66 17 2633
spec 6690 1 6691
refl 6677
law 6693
subst 6689 70 3986 6692 6694
subst 6683 6684 6680 6688 6695
subst 6682 6677 6680 6696 6694
s 3986
+ 3989 51
= 1 6699
= 6699 1
+ 3986 0
s 6702
+ 3989 0
s 6704
= 6705 208
add0 3986
law 6707
refl 6703
law 6709
subst 6706 6702 3986 6708 6710
addS 3986 0
law 6712
subst 6701 6703 6698 6711 6713
refl 6684
law 6715
subst 6700 6684 6698 6714 6716
= 6678 208
refl 802
law 6719
subst 6718 70 3986 6692 6720
subst 6679 6698 6684 6717 6721
subst 6679 6684 6680 6688 6722
subst 6679 6680 6677 6697 6723
* 1671 391
= 184 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 1845
all 6730
all 6731
* 506 255
s 6733
* 6734 5
s 6735
= 254 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 142
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
imp 6732 6750
imp 6751 89
imp 6752 89
imp 386 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6729 1888
all 6762
all 6763
= 1723 6736
imp 6765 89
all 6766
imp 6767 89
+ 6741 1721
= 17 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6768 6774
imp 6775 89
imp 6776 89
imp 6764 6777
imp 6778 89
imp 6779 89
imp 386 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 1902 6788
imp 6761 6789
all 6790
all 6791
s 6725
= 184 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 1845
all 6798
all 6799
s 6734
* 6801 5
s 6802
= 254 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 142
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
imp 6816 89
imp 6800 6817
imp 6818 89
imp 6819 89
imp 386 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 4681 1139
imp 6829 89
imp 6830 89
imp 386 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6797 1888
all 6840
all 6841
= 1723 6803
imp 6843 89
all 6844
imp 6845 89
+ 6808 1721
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 89
imp 6842 6855
imp 6856 89
imp 6857 89
imp 386 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6839 6866
imp 6828 6867
all 6868
all 6869
imp 6792 6870
imp 2278 6871
imp 2277 6872
= 1311 17
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
* 2516 555
= 59 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 401
all 6884
imp 6885 421
imp 6885 89
imp 6887 435
imp 6888 89
imp 6886 6889
imp 6890 89
imp 322 6891
imp 3570 6892
all 6893
all 6894
imp 6895 3591
imp 6896 89
imp 6897 89
imp 386 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 3570 568
all 6907
all 6908
imp 6909 3618
imp 6910 89
imp 6911 89
imp 386 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 598 6920
imp 6906 6921
all 6922
all 6923
s 3566
= 184 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 6892
all 6930
all 6931
s 3575
* 6933 5
s 6934
= 254 6935
imp 6936 89
all 6937
imp 6938 89
* 1 6935
+ 6940 142
= 17 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6939 6946
imp 6947 89
imp 6948 89
imp 6932 6949
imp 6950 89
imp 6951 89
imp 386 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6929 568
all 6961
all 6962
= 1723 6935
imp 6964 89
all 6965
imp 6966 89
+ 6940 1721
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6967 6973
imp 6974 89
imp 6975 89
imp 6963 6976
imp 6977 89
imp 6978 89
imp 386 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 1150 6987
imp 6960 6988
all 6989
all 6990
imp 6924 6991
imp 6878 6992
imp 2682 6993
all 6994
spec 1823 17 2633
spec 6995 5 6996
spec 6873 1 6997
mp 1664 6998 2633
mp 1665 6999 2633
mp 1751 7000 2633
subst 6676 802 6677 6724 7001
intro 7002
mp 6646 6647 7003
s 5919
s 208
+ 163 7006
+ 161 6
s 7008
= 7009 1
+ 51 4002
+ 51 7011
+ 161 404
= 1 7013
= 7013 1
+ 51 371
+ 3989 7016
+ 51 2940
+ 1570 7018
= 7019 1
+ 3989 371
+ 51 7021
+ 1570 2940
+ 51 7023
= 7024 371
= 7023 1
+ 51 6685
+ 1570 5
+ 51 7028
= 7029 371
+ 1570 1
+ 1 1570
= 7031 7032
spec 15 3989 2633
spec 7033 1 7034
refl 7027
law 7036
subst 7030 6685 4002 7035 7037
+ 1570 371
+ 51 7031
= 7039 7040
+ 2234 8
+ 2234 1
+ 5 7043
= 7042 7044
all 7045
spec 34 3989 2633
spec 7046 51 7047
spec 7041 1 7048
subst 7026 7027 7011 7038 7049
refl 7022
law 7051
subst 7025 7021 7011 7050 7052
spec 7041 371 7048
subst 7020 7022 7012 7053 7054
+ 3989 7006
+ 1570 404
= 7057 7031
= 404 1
+ 371 51
+ 2940 51
= 7061 1
+ 51 4013
+ 51 2987
= 7064 371
refl 7063
law 7066
subst 7065 4013 371 4015 7067
spec 5971 1 5972
spec 5970 51 7069
subst 7062 7063 7016 7068 7070
s 371
= 1 7061
+ 371 0
s 7074
+ 2940 0
s 7076
= 7077 208
add0 371
law 7079
refl 7075
law 7081
subst 7078 7074 371 7080 7082
addS 371 0
law 7084
subst 7062 7075 7072 7083 7085
refl 7060
law 7087
subst 7073 7060 7072 7086 7088
= 404 208
refl 7006
law 7091
subst 7090 208 371 4032 7092
subst 7059 7072 7060 7089 7093
subst 7059 7060 7016 7071 7094
refl 7056
law 7096
subst 7058 7006 7016 7095 7097
+ 1 404
= 7013 7099
* 1 142
= 1344 7101
spec 66 127 2633
spec 7102 5 7103
refl 7007
law 7105
subst 7100 163 3989 7104 7106
subst 7015 7056 7017 7098 7107
subst 7015 7017 7012 7055 7108
subst 7014 7007 7012 7109 7106
+ 7011 51
+ 5 1570
+ 51 7112
+ 7113 51
= 7114 1
+ 4002 51
+ 51 7116
+ 7112 51
+ 51 7118
= 7119 371
= 7118 1
+ 51 3989
+ 1 7122
spec 5277 3989 5279
+ 1 6699
+ 1570 51
+ 5 7126
= 7127 8
spec 7033 51 7034
refl 7125
law 7130
subst 7128 6699 7122 7129 7131
+ 7112 1
+ 5 7031
= 7133 7134
spec 22 3989 5290
spec 7135 51 7136
subst 7121 7125 7123 7132 7137
subst 7121 7123 7011 7124 7138
refl 7117
law 7140
subst 7120 7116 7011 7139 7141
+ 7113 1
+ 51 7133
= 7143 7144
spec 5971 4002 5972
spec 7145 51 7146
subst 7115 7117 7012 7142 7147
s 7011
= 1 7114
+ 7011 0
s 7151
+ 7113 0
s 7153
= 7154 208
add0 7011
law 7156
refl 7152
law 7158
subst 7155 7151 7011 7157 7159
addS 7011 0
law 7161
subst 7115 7152 7149 7160 7162
refl 7111
law 7164
subst 7150 7111 7149 7163 7165
= 7009 208
= 7008 1
+ 3989 208
+ 1570 6
= 7170 7031
refl 7169
law 7172
subst 7171 208 371 4032 7173
= 7008 6126
refl 5919
law 7176
subst 7175 163 3989 7104 7177
subst 7168 7169 7021 7174 7178
subst 7168 7021 7011 7050 7179
refl 7005
law 7181
subst 7167 5919 7011 7180 7182
subst 7010 7149 7111 7166 7183
subst 7010 7111 7012 7148 7184
subst 7010 7012 7007 7110 7185
+ 3206 183
= 59 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 400
imp 602 7192
all 7193
+ 3281 276
= 59 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 400
imp 659 7200
all 7201
+ 6136 1934
= 184 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 2530
all 7208
all 7209
+ 1666 501
s 7211
* 7212 5
s 7213
= 254 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 142
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7210 7228
imp 7229 89
imp 7230 89
imp 386 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7207 2796
all 7240
all 7241
= 1723 7214
imp 7243 89
all 7244
imp 7245 89
+ 7219 1721
= 17 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
imp 7254 89
imp 7242 7255
imp 7256 89
imp 7257 89
imp 386 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 3445 7266
imp 7239 7267
all 7268
all 7269
s 7203
= 184 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 2530
all 7276
all 7277
s 7212
* 7279 5
s 7280
= 254 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 142
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
imp 7294 89
imp 7278 7295
imp 7296 89
imp 7297 89
imp 386 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7275 2796
all 7307
all 7308
= 1723 7281
imp 7310 89
all 7311
imp 7312 89
+ 7286 1721
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 89
imp 7309 7322
imp 7323 89
imp 7324 89
imp 386 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 3445 7333
imp 7306 7334
all 7335
all 7336
imp 7270 7337
imp 7202 7338
imp 1830 2603
all 7340
all 7341
imp 7342 1864
imp 7343 89
imp 7344 89
imp 386 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 554 4757
all 7354
all 7355
imp 7356 587
imp 7357 89
imp 7358 89
imp 386 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 1830 4757
all 7368
all 7369
imp 7370 1918
imp 7371 89
imp 7372 89
imp 386 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7367 7381
imp 7353 7382
all 7383
all 7384
imp 1938 2603
all 7386
all 7387
imp 7388 1958
imp 7389 89
imp 7390 89
imp 386 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 6328 1985
imp 7400 89
imp 7401 89
imp 386 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7367 7410
imp 7399 7411
all 7412
all 7413
imp 7385 7414
imp 403 7415
all 7416
imp 1830 6404
all 7418
all 7419
imp 7420 1864
imp 7421 89
imp 7422 89
imp 386 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 1930
all 7432
all 7433
imp 1938 6404
all 7435
all 7436
imp 7437 1958
imp 7438 89
imp 7439 89
imp 386 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 1997
all 7449
all 7450
imp 7434 7451
imp 512 7452
all 7453
all 7454
spec 2005 127 2633
spec 7455 17 7456
spec 7417 5919 7457
spec 7339 6 7458
= 1311 7187
imp 7460 89
all 7461
imp 7462 89
+ 406 1
= 7464 183
imp 7465 89
all 7466
imp 7467 89
spec 196 6 2633
= 2947 183
imp 7470 89
all 7471
imp 7472 89
= 7464 255
imp 7474 89
all 7475
imp 7476 89
= 1080 500
imp 7478 89
all 7479
imp 7480 89
= 4943 5
imp 7482 89
all 7483
imp 7484 89
= 1080 5
imp 7486 89
all 7487
imp 7488 89
imp 7485 7489
imp 7481 7490
+ 523 1
= 7492 17
imp 7493 89
all 7494
imp 7495 89
= 7492 5
imp 7497 89
all 7498
imp 7499 89
imp 123 7500
imp 7496 7501
all 7502
spec 140 404 2633
spec 7503 142 7504
spec 7491 6 7505
mp 7477 7506 2633
= 6 0
imp 7508 89
= 1311 183
imp 7510 89
all 7511
imp 7512 89
= 2694 5
imp 7514 89
all 7515
imp 7516 89
imp 207 7485
imp 7517 7518
spec 2009 142 2633
spec 7519 6 7520
= 1311 3206
imp 7522 89
all 7523
imp 7524 89
= 2694 3281
imp 7526 89
all 7527
imp 7528 89
+ 3281 5
= 2694 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 7517
imp 7529 7535
= 2774 17
imp 7537 89
all 7538
imp 7539 89
= 2774 18
imp 7541 89
all 7542
imp 7543 89
= 2774 5
imp 7545 89
all 7546
imp 7547 89
imp 7544 7548
imp 7540 7549
all 7550
spec 1290 142 2633
spec 7551 161 7552
spec 7536 6 7553
= 161 161
spec 7523 17 2633
refl 161
law 7557
mp 7555 7556 7558
intro 7559
mp 7525 7554 7560
mp 7463 7561 2633
mp 7513 7521 7562
nz 5
law 7564
mp 7509 7563 7565
mp 7473 7507 7566
mp 7468 7469 7567
intro 7568
mp 2679 2633 2633
intro 7570
intro 7571
mp 2681 2633 7572
intro 7573
dne 7574
spec 2678 1 7575
mp 602 7576 2633
mp 1658 7577 2633
subst 7199 1 142 7578 2633
mp 7463 7569 7579
intro 7580
dne 7581
intro 7582
intro 7583
gen 7584
mp 7194 7459 7585
= 7 404
imp 7587 89
all 7588
imp 7589 89
= 184 406
imp 7591 89
all 7592
imp 7593 89
= 7464 5
imp 7595 89
all 7596
imp 7597 89
imp 7598 201
imp 7594 7599
= 444 17
imp 7601 89
all 7602
imp 7603 89
= 444 5
imp 7605 89
all 7606
imp 7607 89
imp 123 7608
imp 7604 7609
all 7610
spec 140 208 2633
spec 7611 7006 7612
spec 7600 127 7613
spec 190 1 2633
spec 189 208 7615
spec 117 1 2633
mp 117 7616 7617
mp 7590 7614 7618
mp 6506 7619 2633
mp 1406 2633 7620
mp 2104 7586 7621
subst 5918 7005 7007 7186 7622
intro 7623
intro 7624
gen 7625
mp 6577 7004 7626
intro 7627
intro 7628
intro 7629
gen 7630
gen 7631
gen 7632
mp 2112 6502 7633
intro 7634
+ 163 1
= 7636 17
imp 7637 89
all 7638
imp 7639 89
= 128 163
imp 7641 89
all 7642
imp 7643 89
= 143 161
imp 7645 89
all 7646
imp 7647 89
= 162 5
imp 7649 89
all 7650
imp 7651 89
imp 7652 936
imp 7648 7653
= 2947 17
imp 7655 89
all 7656
imp 7657 89
= 2947 5
imp 7659 89
all 7660
imp 7661 89
imp 123 7662
imp 7658 7663
all 7664
spec 140 17 2633
spec 7665 70 7666
spec 7654 5 7667
= 143 1342
imp 7669 89
all 7670
imp 7671 89
imp 692 7672
spec 722 17 2633
spec 7673 1 7674
imp 5788 692
imp 112 7676
spec 225 0 2633
spec 7677 1 7678
spec 112 1 2633
mp 112 7679 7680
refl 0
law 7682
subst 206 0 1 2633 7683
mp 206 2633 7684
intro 7685
mp 5788 7681 7686
mp 692 7675 7687
mp 7644 7668 7688
= 163 1
imp 7690 7652
spec 125 70 2633
spec 7691 5 7692
mp 1164 7693 2633
mp 7640 7689 7694
intro 7695
mul0 17
law 7697
= 163 701
refl 70
law 7700
subst 7699 1 0 2633 7701
subst 7690 5729 0 7698 7702
= 1 163
subst 7704 70 5 2633 7701
subst 1454 70 0 7703 7705
mp 1241 2633 7706
intro 7707
mp 207 7696 7708
mp 132 2633 7709
intro 7710
gen 7711
mp 1166 2633 7712
intro 7713
dne 7714
intro 7715
intro 7716
gen 7717
gen 7718
mp 2010 7635 7719
intro 7720
imp 2703 2530
all 7722
all 7723
imp 7724 3527
imp 7725 89
imp 7726 89
imp 386 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 983 2603
all 7738
all 7739
imp 7740 1059
imp 7741 89
imp 7742 89
imp 386 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
* 255 142
spec 1113 7755 2633
spec 7754 127 7756
+ 255 142
s 7758
+ 7759 1
= 7760 4782
imp 7761 89
all 7762
imp 7763 89
+ 4787 7758
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 89
imp 5892 7773
imp 7774 89
imp 7775 89
imp 386 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 2703 2796
all 7785
all 7786
= 3310 2708
imp 7788 89
all 7789
imp 7790 89
+ 2713 3308
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 7787 7800
imp 7801 89
imp 7802 89
imp 386 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 395 4808
all 7812
imp 7813 89
s 1671
= 184 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 4757
all 7820
all 7821
s 1934
* 7823 5
s 7824
= 444 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 127
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
imp 7838 89
imp 7822 7839
imp 7840 89
imp 7841 89
imp 386 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
= 3376 42
= 59 2293
imp 7852 89
all 7853
imp 7854 89
imp 7855 4808
all 7856
imp 7857 89
= 17 208
imp 7857 7859
imp 7858 1454
imp 7861 89
imp 7860 7862
imp 4776 2530
all 7864
all 7865
= 2424 4782
imp 7867 89
all 7868
imp 7869 89
+ 4787 255
= 17 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
imp 7878 89
imp 7866 7879
imp 7880 89
imp 7881 89
imp 386 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 2783 2603
all 7891
all 7892
imp 7893 2815
imp 7894 89
imp 7895 89
imp 386 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7819 2603
all 7905
all 7906
imp 7907 7839
imp 7908 89
imp 7909 89
imp 386 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 395 400
imp 2302 7919
all 7920
imp 7921 1151
imp 7921 89
imp 7923 1153
imp 7924 89
imp 7922 7925
imp 7926 89
imp 7918 7927
imp 7904 7928
= 184 1831
imp 7930 89
all 7931
imp 7932 89
* 6390 2589
= 59 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 401
all 7939
imp 7940 421
imp 7940 89
imp 7942 435
imp 7943 89
imp 7941 7944
imp 7945 89
imp 322 7946
imp 7933 7947
all 7948
all 7949
* 4772 5
s 7951
= 254 7952
imp 7953 89
all 7954
imp 7955 89
* 1 7952
+ 7957 142
= 17 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7956 7963
imp 7964 89
imp 7965 89
imp 7950 7966
imp 7967 89
imp 7968 89
imp 386 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
s 1831
= 184 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 7947
all 7983
all 7984
s 4772
* 7986 5
s 7987
= 444 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 127
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
imp 8001 89
imp 7985 8002
imp 8003 89
imp 8004 89
imp 386 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 510 400
imp 1676 8014
all 8015
imp 8016 1151
imp 8016 89
imp 8018 1153
imp 8019 89
imp 8017 8020
imp 8021 89
imp 8013 8022
imp 7977 8023
all 8024
v n15
* 8026 6390
= 59 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 401
all 8032
imp 8033 421
imp 8033 89
imp 8035 435
imp 8036 89
imp 8034 8037
imp 8038 89
imp 322 8039
imp 554 8040
all 8041
all 8042
imp 8043 638
imp 8044 89
imp 8045 89
imp 386 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 1119 8040
all 8055
all 8056
imp 8057 1139
imp 8058 89
imp 8059 89
imp 386 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 1836 607
all 8069
imp 8070 1151
imp 8070 89
imp 8072 1153
imp 8073 89
imp 8071 8074
imp 8075 89
imp 8068 8076
imp 8054 8077
all 8078
all 8079
spec 1162 2315 2633
spec 8080 142 8081
spec 8025 1 8082
spec 7929 17 8083
mp 7735 8084 2633
mp 7890 8085 2633
mp 7861 2633 2633
intro 8087
intro 8088
mp 7863 8086 8089
intro 8090
dne 8091
= 2694 2395
imp 8093 89
all 8094
imp 8095 89
= 2774 2293
imp 8097 89
all 8098
imp 8099 89
imp 2302 1177
all 8101
imp 510 1177
all 8103
imp 8102 8104
imp 8100 8105
= 2868 17
imp 8107 89
all 8108
imp 8109 89
imp 559 1177
all 8111
imp 1179 8112
imp 8110 8113
all 8114
spec 1185 255 2633
spec 8115 2315 8116
spec 8106 142 8117
* 255 500
= 8119 2315
spec 8094 500 2633
= 1 2395
* 1 391
= 2774 8123
spec 66 500 2633
spec 8124 255 8125
refl 2315
law 8127
subst 8122 2315 8119 8126 8128
mp 8120 8121 8129
intro 8130
mp 8096 8118 8131
mp 7857 8132 2633
mp 7813 2633 8133
intro 8134
mp 7858 8092 8135
subst 1222 17 1 8136 5803
refl 13
law 8138
subst 7851 1 17 8137 8139
imp 2783 4757
all 8141
all 8142
= 444 2801
imp 8144 89
all 8145
imp 8146 89
+ 2806 127
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
imp 8143 8156
imp 8157 89
imp 8158 89
imp 386 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 510 7919
all 8168
imp 8169 89
imp 8170 7850
imp 8167 8171
imp 983 4832
all 8173
all 8174
imp 8175 1059
imp 8176 89
imp 8177 89
imp 386 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 505 4832
all 8187
all 8188
imp 8189 539
imp 8190 89
imp 8191 89
imp 386 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 563 8200
imp 8186 8201
all 8202
spec 1077 255 2633
spec 8203 142 8204
spec 8172 13 8205
mp 7811 8206 2633
mp 7814 8207 2633
subst 7850 13 18 8140 8208
mp 7784 2633 8209
intro 8210
s 13
s 3376
= 8213 42
mp 7860 2633 2633
intro 8215
intro 8216
mp 7863 8086 8217
intro 8218
dne 8219
imp 4810 7814
imp 8221 89
imp 7857 8222
imp 8222 7857
imp 8224 89
imp 8223 8225
imp 8104 89
imp 8112 8227
imp 8228 89
imp 8102 8229
imp 8229 8102
imp 8231 89
imp 8230 8232
imp 8233 89
* 1671 127
= 59 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 1177
all 8240
imp 1879 1177
all 8242
imp 8243 1641
imp 8244 89
imp 8241 8245
imp 8245 8241
imp 8247 89
imp 8246 8248
imp 8249 89
all 8250
spec 1650 500 2633
spec 8251 255 8252
spec 8234 142 8253
mp 8224 2633 2633
intro 8255
intro 8256
mp 8226 8254 8257
intro 8258
dne 8259
mp 4810 2633 2633
mp 7813 8261 2633
intro 8262
mp 8222 8260 8263
mp 7857 8220 8264
subst 1222 17 208 8265 5803
= 8213 1
+ 208 5
+ 6 17
= 1 8269
= 8269 1
+ 371 5
spec 5970 5 7069
= 8269 42
refl 8268
law 8275
subst 8274 208 371 4032 8276
subst 8271 8272 6059 8273 8277
subst 8270 8268 6059 8278 8276
+ 13 51
+ 3376 51
= 8281 1
+ 1 2940
spec 5277 5 5279
+ 1 2987
+ 5 2991
= 8286 8
refl 8285
law 8288
subst 8287 2987 2940 2990 8289
+ 3376 1
= 8291 31
spec 22 5 5290
spec 8292 51 8293
subst 8282 8285 8283 8290 8294
subst 8282 8283 6059 8284 8295
= 1 8281
+ 13 0
s 8298
+ 3376 0
s 8300
= 8301 208
add0 13
law 8303
refl 8299
law 8305
subst 8302 8298 13 8304 8306
addS 13 0
law 8308
subst 8282 8299 8212 8307 8309
refl 8280
law 8311
subst 8297 8280 8212 8310 8312
subst 8267 8280 6059 8296 8313
subst 8267 6059 8268 8279 8314
subst 8214 208 17 8266 8315
= 1080 7825
imp 8317 89
all 8318
imp 8319 89
+ 7830 276
= 17 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8320 8326
imp 8327 89
imp 8328 89
imp 7822 8329
imp 8330 89
imp 8331 89
imp 386 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8169 8340
imp 8167 8341
imp 8189 1093
imp 8343 89
imp 8344 89
imp 386 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 561 8353
imp 8186 8354
all 8355
spec 1108 255 2633
spec 8356 142 8357
spec 8342 13 8358
mp 7811 8359 2633
mp 7813 8360 2633
subst 7850 8212 18 8316 8361
mp 7784 2633 8362
intro 8363
mp 7814 8211 8364
intro 8365
dne 8366
intro 8367
imp 4760 3527
imp 8369 89
imp 8370 89
imp 386 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
= 1723 2801
imp 8380 89
all 8381
imp 8382 89
+ 2806 1721
= 17 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 8391 89
imp 8143 8392
imp 8393 89
imp 8394 89
imp 386 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8379 8403
imp 7904 8404
imp 2783 4832
all 8406
all 8407
imp 8408 8156
imp 8409 89
imp 8410 89
imp 386 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 7933 4832
all 8420
all 8421
= 1723 7952
imp 8423 89
all 8424
imp 8425 89
+ 7957 1721
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
imp 8422 8435
imp 8436 89
imp 8437 89
imp 386 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8419 8446
imp 7977 8447
all 8448
spec 8449 1 2633
spec 8405 5 8450
mp 7735 8451 2633
mp 4719 8452 2633
mp 7811 8368 8453
mp 7784 2633 8454
intro 8455
gen 8456
mp 7737 7757 8457
intro 8458
dne 8459
intro 8460
intro 8461
gen 8462
gen 8463
intro 8464
intro 8465
gen 8466
gen 8467
gen 8468
gen 8469
mp 2006 7721 8470
intro 8471
= 444 6215
imp 8473 89
all 8474
imp 8475 89
+ 6220 127
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 89
imp 6212 8485
imp 8486 89
imp 8487 89
imp 386 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 983 2530
all 8499
all 8500
imp 8501 1059
imp 8502 89
imp 8503 89
imp 386 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
spec 1113 1438 2633
spec 8515 161 8516
s 2011
= 184 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 1888
all 8523
all 8524
s 6213
* 8526 5
s 8527
= 7760 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 7758
= 17 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
imp 8541 89
imp 8525 8542
imp 8543 89
imp 8544 89
imp 386 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 7787 3527
imp 8554 89
imp 8555 89
imp 386 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 5141 89
all 8567
imp 8568 89
spec 1113 142 2633
spec 8569 127 8570
s 6136
= 184 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 2796
all 8577
all 8578
+ 500 255
s 8580
+ 8581 1
s 1752
* 8583 5
s 8584
= 8582 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 8580
= 17 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
imp 8598 89
imp 8579 8599
imp 8600 89
imp 8601 89
imp 386 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
= 184 6136
imp 8611 89
all 8612
imp 8613 89
imp 8614 2796
all 8615
all 8616
* 1752 5
s 8618
= 1723 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 1721
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
imp 8617 8633
imp 8634 89
imp 8635 89
imp 386 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
* 2516 1671
s 8645
= 184 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 4757
all 8651
all 8652
s 8518
* 8654 5
s 8655
= 444 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 127
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
imp 8669 89
imp 8653 8670
imp 8671 89
imp 8672 89
imp 386 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
= 18 3125
= 59 2020
imp 8683 89
all 8684
imp 8685 89
imp 8686 400
imp 7855 8687
all 8688
imp 8689 89
= 127 6
imp 8689 8691
imp 8690 1453
imp 8693 89
imp 8692 8694
imp 8576 2530
all 8696
all 8697
= 2456 8585
imp 8699 89
all 8700
imp 8701 89
+ 8590 500
= 17 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 89
imp 8698 8711
imp 8712 89
imp 8713 89
imp 386 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8614 2530
all 8723
all 8724
= 254 8619
imp 8726 89
all 8727
imp 8728 89
+ 8624 142
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 89
imp 8725 8738
imp 8739 89
imp 8740 89
imp 386 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
= 184 8645
imp 8750 89
all 8751
imp 8752 89
imp 8753 2603
all 8754
all 8755
* 8518 5
s 8757
= 2424 8758
imp 8759 89
all 8760
imp 8761 89
* 1 8758
+ 8763 255
= 17 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8762 8769
imp 8770 89
imp 8771 89
imp 8756 8772
imp 8773 89
imp 8774 89
imp 386 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8650 2603
all 8784
all 8785
imp 8786 8670
imp 8787 89
imp 8788 89
imp 386 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
= 59 1666
imp 8798 89
all 8799
imp 8800 89
imp 8801 400
imp 2302 8802
all 8803
imp 8804 3112
imp 8804 89
imp 8806 1242
imp 8807 89
imp 8805 8808
imp 8809 89
imp 8797 8810
imp 8783 8811
* 2589 1831
= 184 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 7947
all 8818
all 8819
* 8572 5
s 8821
= 254 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 142
= 17 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
imp 8835 89
imp 8820 8836
imp 8837 89
imp 8838 89
imp 386 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
s 8813
= 184 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 7947
all 8853
all 8854
s 8572
* 8856 5
s 8857
= 444 8858
imp 8859 89
all 8860
imp 8861 89
* 1 8858
+ 8863 127
= 17 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8862 8869
imp 8870 89
imp 8871 89
imp 8855 8872
imp 8873 89
imp 8874 89
imp 386 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
= 59 2011
imp 8884 89
all 8885
imp 8886 89
imp 8887 400
imp 1676 8888
all 8889
imp 8890 1151
imp 8890 89
imp 8892 1153
imp 8893 89
imp 8891 8894
imp 8895 89
imp 8883 8896
imp 8847 8897
all 8898
spec 8080 3281 8081
spec 8899 5 8900
spec 8812 127 8901
mp 8749 8902 2633
mp 8722 8903 2633
mp 8693 2633 2633
intro 8905
intro 8906
mp 8695 8904 8907
intro 8908
dne 8909
= 2774 1689
imp 8911 89
all 8912
imp 8913 89
= 500 51
= 51 500
= 51 1
imp 8917 89
imp 2968 8918
spec 204 51 2633
spec 8919 500 8920
mp 2766 2633 2633
intro 8922
intro 8923
mp 2772 2633 8924
intro 8925
dne 8926
mp 2766 8921 8927
refl 500
law 8929
subst 2767 500 51 2633 8930
mp 8916 8928 8931
intro 8932
= 2774 391
imp 8934 89
all 8935
imp 8936 89
imp 510 8687
= 2774 2395
imp 8939 89
all 8940
imp 8941 89
= 2868 2293
imp 8943 89
all 8944
imp 8945 89
imp 8102 8112
imp 8946 8947
* 555 1
= 8949 17
imp 8950 89
all 8951
imp 8952 89
imp 1179 8243
imp 8953 8954
all 8955
spec 1185 500 2633
spec 8956 2315 8957
spec 8948 3281 8958
= 2315 2315
spec 8940 255 2633
mp 8960 8961 8128
intro 8962
mp 8942 8959 8963
mp 8689 8964 2633
spec 8938 500 8965
spec 92 500 2633
mp 8937 8966 8967
mp 8914 8968 2633
mp 8915 8933 8969
intro 8970
= 3281 3281
spec 8912 142 2633
refl 3281
law 8974
mp 8972 8973 8975
intro 8976
mp 8914 8971 8977
intro 8978
mp 8690 8910 8979
subst 2271 127 5 8980 5925
= 18 25
imp 7813 7859
imp 7814 1454
imp 8984 89
imp 8983 8985
imp 5892 7879
imp 8987 89
imp 8988 89
imp 386 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8143 2815
imp 8998 89
imp 8999 89
imp 386 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 8169 1151
imp 8170 1153
imp 9010 89
imp 9009 9011
imp 9012 89
imp 7850 9013
imp 9008 9014
imp 8422 7966
imp 9016 89
imp 9017 89
imp 386 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 7982 4832
all 9027
all 9028
imp 9029 8002
imp 9030 89
imp 9031 89
imp 386 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 559 8014
all 9041
imp 9042 1151
imp 9042 89
imp 9044 1153
imp 9045 89
imp 9043 9046
imp 9047 89
imp 9040 9048
imp 9026 9049
all 9050
= 59 6390
imp 9052 89
all 9053
imp 9054 89
imp 9055 401
all 9056
imp 9057 421
imp 9057 89
imp 9059 435
imp 9060 89
imp 9058 9061
imp 9062 89
imp 322 9063
imp 554 9064
all 9065
all 9066
imp 9067 638
imp 9068 89
imp 9069 89
imp 386 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 1119 9064
all 9079
all 9080
imp 9081 1139
imp 9082 89
imp 9083 89
imp 386 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 1879 607
all 9093
imp 9094 1151
imp 9094 89
imp 9096 1153
imp 9097 89
imp 9095 9098
imp 9099 89
imp 9092 9100
imp 9078 9101
all 9102
all 9103
spec 1162 255 2633
spec 9104 142 9105
spec 9051 1 9106
spec 9015 17 9107
mp 8564 9108 2633
mp 8997 9109 2633
mp 8984 2633 2633
intro 9111
intro 9112
mp 8986 9110 9113
intro 9114
dne 9115
mp 7814 9116 2633
subst 1222 17 1 9117 5803
subst 8982 1 17 9118 5774
subst 8682 5 127 8981 9119
imp 395 8687
all 9121
imp 9122 89
imp 8753 4757
all 9124
all 9125
= 444 8758
imp 9127 89
all 9128
imp 9129 89
+ 8763 127
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 9126 9139
imp 9140 89
imp 9141 89
imp 386 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 510 8802
all 9151
imp 9152 89
imp 9153 8681
imp 9150 9154
spec 8203 3281 8204
spec 9155 8 9156
mp 8644 9157 2633
imp 659 7919
all 9159
imp 731 7919
all 9161
imp 5176 9162
spec 1190 142 2633
spec 9163 255 9164
imp 8686 7919
all 9166
= 1311 1689
imp 9168 89
all 9169
imp 9170 89
= 2694 2020
imp 9172 89
all 9173
imp 9174 89
imp 8801 1177
all 9176
imp 9177 5176
imp 9175 9178
imp 1179 8104
imp 7540 9180
all 9181
spec 1185 142 2633
spec 9182 3281 9183
spec 9179 255 9184
= 4048 3281
spec 9169 500 2633
= 1 1689
spec 8124 142 8125
subst 9188 3281 4048 9189 8975
mp 9186 9187 9190
intro 9191
mp 9171 9185 9192
imp 731 8014
all 9194
imp 8104 9195
spec 1190 255 2633
spec 9196 3281 9197
mp 9122 9198 2633
mp 9167 9193 9199
mp 9160 9165 9200
mp 7813 2633 9201
intro 9202
mp 9123 9158 9203
subst 8681 8 2134 9120 9204
mp 8610 2633 9205
intro 9206
s 18
= 9208 3125
= 9208 25
mp 8983 2633 2633
intro 9211
intro 9212
mp 8986 9110 9213
intro 9214
dne 9215
mp 7813 9216 2633
subst 1222 17 208 9217 5803
= 9208 1
+ 5 208
+ 17 6
= 1 9221
= 9221 1
= 9221 25
refl 9220
law 9225
subst 9224 208 371 4032 9226
subst 9223 5275 6059 6104 9227
subst 9222 9220 6059 9228 9226
= 9208 208
refl 9
law 9231
subst 9230 8 13 6096 9232
subst 9219 8212 8280 8313 9233
subst 9219 8280 6059 8296 9234
subst 9219 6059 9220 9229 9235
subst 9210 208 17 9218 9236
subst 9209 5 127 8981 9237
= 1080 8656
imp 9239 89
all 9240
imp 9241 89
+ 8661 276
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
imp 8653 9251
imp 9252 89
imp 9253 89
imp 386 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9152 9262
imp 9150 9263
spec 8356 3281 8357
spec 9264 8 9265
mp 8644 9266 2633
imp 731 8802
all 9268
imp 9177 9269
spec 1190 3281 2633
spec 9270 255 9271
imp 9160 89
imp 8169 9273
imp 9274 89
imp 9167 9275
imp 9275 9167
imp 9277 89
imp 9276 9278
imp 5176 89
imp 8112 9280
imp 9281 89
imp 9177 9282
imp 9282 9177
imp 9284 89
imp 9283 9285
imp 9286 89
spec 8251 142 8252
spec 9287 255 9288
mp 9277 2633 2633
intro 9290
intro 9291
mp 9279 9289 9292
intro 9293
dne 9294
= 2868 391
imp 9296 89
all 9297
imp 9298 89
mp 2864 2633 2633
intro 9300
intro 9301
mp 2866 2633 9302
intro 9303
dne 9304
spec 2863 1 9305
mp 510 9306 2633
mp 1658 9307 2633
subst 510 1 391 9308 2633
mp 9299 2633 9309
intro 9310
dne 9311
intro 9312
intro 9313
gen 9314
mp 8169 2633 9315
spec 9196 142 9197
mp 7813 9317 2633
mp 9160 9316 9318
intro 9319
mp 9275 9295 9320
mp 9167 9272 9321
mp 9122 9267 9322
subst 8681 9 2134 9238 9323
mp 8610 2633 9324
intro 9325
mp 7814 9207 9326
intro 9327
dne 9328
intro 9329
= 2187 8758
imp 9331 89
all 9332
imp 9333 89
+ 8763 2185
= 17 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9334 9340
imp 9341 89
imp 9342 89
imp 9126 9343
imp 9344 89
imp 9345 89
imp 386 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 8167 9354
imp 8783 9355
= 444 7952
imp 9357 89
all 9358
imp 9359 89
+ 7957 127
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 89
imp 8422 9369
imp 9370 89
imp 9371 89
imp 386 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 8817 4832
all 9381
all 9382
= 1723 8822
imp 9384 89
all 9385
imp 9386 89
+ 8827 1721
= 17 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 9395 89
imp 9383 9396
imp 9397 89
imp 9398 89
imp 386 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9380 9407
imp 8847 9408
all 9409
spec 9410 5 2633
spec 9356 1 9411
mp 8749 9412 2633
mp 8564 9413 2633
mp 8644 9330 9414
mp 8610 2633 9415
intro 9416
gen 9417
mp 8566 8571 9418
intro 9419
dne 9420
mp 8553 2633 9421
intro 9422
gen 9423
mp 8498 8517 9424
intro 9425
dne 9426
intro 9427
intro 9428
gen 9429
gen 9430
intro 9431
intro 9432
intro 9433
gen 9434
gen 9435
gen 9436
mp 1824 8472 9437
intro 9438
= 701 757
imp 9440 89
all 9441
imp 9442 89
= 1344 1438
imp 9444 89
all 9445
imp 9446 89
= 59 7755
imp 9448 89
all 9449
imp 9450 89
imp 9451 1177
all 9452
imp 602 1177
all 9454
imp 9453 9455
imp 9447 9456
imp 659 1177
all 9458
imp 1179 9459
imp 6877 9460
all 9461
spec 1185 17 2633
spec 9462 69 9463
spec 9457 1 9464
= 69 69
spec 9441 5 2633
refl 69
law 9468
mp 9466 9467 9469
intro 9470
mp 9443 9465 9471
mp 1640 9472 2633
mp 1181 2633 9473
= 70 757
imp 9475 89
all 9476
imp 9477 89
= 701 1438
imp 9479 89
all 9480
imp 9481 89
imp 9453 1181
imp 9482 9483
imp 5491 89
imp 1179 9455
imp 9485 9486
all 9487
spec 1185 5 2633
spec 9488 69 9489
spec 9484 1 9490
= 3097 69
spec 9476 17 2633
= 1 757
spec 6690 5 6691
subst 9494 69 3097 9495 9469
mp 9492 9493 9496
intro 9497
mp 9478 9491 9498
mp 1640 9499 2633
mp 1179 9474 9500
intro 9501
intro 9502
mp 1644 2633 9503
imp 1638 399
imp 399 1638
imp 9506 89
imp 9505 9507
imp 731 4734
all 9509
imp 731 4808
all 9511
imp 9451 606
imp 606 9451
imp 9514 89
imp 9513 9515
imp 9516 89
imp 9512 9517
* 500 17
= 59 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 731
imp 731 9523
imp 9525 89
imp 9524 9526
imp 9527 89
imp 9162 9528
all 9529
spec 1633 127 2633
spec 9530 17 9531
spec 9518 1 9532
imp 399 4734
all 9534
= 70 127
imp 9536 89
all 9537
imp 9538 89
imp 1181 1179
imp 9539 9540
spec 1185 1 2633
spec 1184 5 9542
spec 9541 127 9543
mp 731 9544 2633
imp 9459 9512
spec 1190 127 2633
spec 9546 5 9547
mp 1826 9548 2633
mp 9535 9545 9549
mp 9510 9533 9550
mp 9505 2633 2633
intro 9552
intro 9553
mp 9508 9551 9554
intro 9555
dne 9556
mp 1638 9557 2633
mp 399 5465 9558
mp 731 9559 2633
intro 9560
intro 9561
gen 9562
intro 9563
mp 1179 2633 2633
intro 9565
intro 9566
mp 1642 2633 9567
intro 9568
dne 9569
mp 1179 9564 9570
intro 9571
mp 1181 2633 2633
intro 9573
intro 9574
mp 1642 2633 9575
intro 9576
dne 9577
mp 1181 9572 9578
intro 9579
mp 1643 9580 2633
intro 9581
mp 1645 9504 9582
intro 9583
gen 9584
gen 9585
gen 9586
mp 1651 9439 9587
intro 9588
imp 1579 731
imp 731 1579
imp 9591 89
imp 9590 9592
= 59 2231
imp 9594 89
all 9595
imp 9596 89
imp 9597 399
imp 399 9597
imp 9599 89
imp 9598 9600
imp 9601 89
imp 9510 9602
= 59 161
imp 9604 89
all 9605
imp 9606 89
imp 9607 606
imp 606 9607
imp 9609 89
imp 9608 9610
imp 9611 89
imp 1188 9612
all 9613
spec 1622 5 2633
spec 9614 17 9615
spec 9603 1 9616
mp 1625 9617 2633
mp 9590 2633 2633
intro 9619
intro 9620
mp 9593 9618 9621
intro 9622
dne 9623
subst 1167 69 3097 9495 2633
mp 1579 9624 9625
intro 9626
mp 1626 2633 9627
= 70 163
imp 9629 89
all 9630
imp 9631 89
imp 9539 9632
spec 712 1 2633
spec 711 5 9634
spec 9633 17 9635
mp 731 9636 2633
subst 1167 3097 69 9496 9637
intro 9638
mp 1627 9628 9639
intro 9640
intro 9641
gen 9642
gen 9643
gen 9644
mp 1634 9589 9645
intro 9646
* 17 51
spec 53 17 2633
= 59 163
imp 9650 89
all 9651
imp 9652 89
imp 399 1598
imp 731 9654
all 9655
imp 9656 89
imp 1594 9657
imp 9658 89
imp 9659 89
imp 97 9660
imp 9661 89
= 55 127
imp 9663 89
all 9664
imp 9665 89
imp 606 1598
imp 399 9667
all 9668
imp 9669 89
imp 9666 9670
imp 9671 89
imp 9672 89
imp 1594 9673
imp 9674 89
* 142 51
= 59 9676
imp 9677 89
all 9678
imp 9679 89
imp 1638 9680
imp 9607 9681
imp 9675 9682
= 55 142
imp 9684 89
all 9685
imp 9686 89
imp 602 1598
imp 606 9688
all 9689
imp 9690 89
imp 9687 9691
imp 9692 89
imp 9693 89
imp 9666 9694
imp 9695 89
= 59 9648
imp 9697 89
all 9698
imp 9699 89
imp 1574 9700
imp 1579 9701
imp 9696 9702
all 9703
imp 659 606
imp 602 9705
all 9706
imp 9707 89
imp 1551 9708
imp 9709 89
imp 9710 89
imp 1555 9711
imp 9712 89
imp 1569 1579
imp 1574 9714
imp 9713 9715
all 9716
all 9717
spec 1586 1 2633
spec 1585 5 9719
spec 9718 51 9720
spec 9704 17 9721
spec 9683 1 9722
spec 1609 1 2633
spec 1608 5 9724
mp 1188 9725 2633
mp 9662 9723 9726
= 3986 70
spec 9651 17 2633
subst 7704 70 3986 6692 7701
mp 9728 9729 9730
intro 9731
mp 9653 9727 9732
mp 1614 9733 2633
subst 1167 9648 17 9649 9734
intro 9735
mp 1615 2633 9736
= 70 1342
imp 9738 89
all 9739
imp 9740 89
imp 5447 9741
spec 711 17 9634
spec 9742 5 9743
mp 399 9744 2633
intro 9745
mp 1616 9737 9746
intro 9747
intro 9748
gen 9749
gen 9750
gen 9751
mp 1623 9647 9752
intro 9753
spec 97 5 2633
mp 1594 2633 9755
spec 97 1 2633
mp 97 2633 9757
spec 1589 1 2633
spec 1588 51 9759
mp 731 5466 2633
mp 400 9760 9761
intro 9762
intro 9763
gen 9764
mp 1601 9758 9765
intro 9766
mp 1604 9756 9767
intro 9768
intro 9769
gen 9770
gen 9771
mp 1610 9754 9772
intro 9773
spec 92 5 2633
subst 1171 5 1 2633 9775
intro 9776
gen 9777
gen 9778
mp 1590 9774 9779
intro 9780
imp 1241 89
= 59 3733
imp 9783 89
all 9784
imp 9785 89
= 59 2234
imp 9787 89
all 9788
imp 9789 89
* 142 391
= 59 9791
imp 9792 89
all 9793
imp 9794 89
= 59 4048
imp 9796 89
all 9797
imp 9798 89
imp 9799 731
imp 9795 9800
all 9801
imp 9802 89
imp 9790 9803
imp 9804 89
imp 9805 89
imp 9786 9806
imp 9807 89
imp 9808 89
all 9809
= 59 3724
imp 9811 89
all 9812
imp 9813 89
imp 9814 1261
all 9815
imp 9816 89
imp 731 9817
imp 9818 89
imp 9819 89
imp 9795 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
* 5 142
spec 1531 9826 2633
spec 9825 3989 9827
= 70 2231
imp 9829 89
all 9830
imp 9831 89
= 701 2234
imp 9833 89
all 9834
imp 9835 89
= 701 3733
imp 9837 89
all 9838
imp 9839 89
mp 9805 2633 2633
intro 9841
intro 9842
mp 9807 2633 9843
intro 9844
dne 9845
mp 9802 2633 2633
intro 9847
intro 9848
mp 9804 9846 9849
intro 9850
dne 9851
spec 9801 17 9852
= 1565 1565
spec 9838 255 2633
refl 1565
law 9856
mp 9854 9855 9857
intro 9858
mp 9840 9853 9859
= 1570 1570
spec 9834 142 2633
refl 1570
law 9863
mp 9861 9862 9864
intro 9865
mp 9836 9860 9866
= 701 3070
imp 9868 89
all 9869
imp 9870 89
= 70 3070
imp 9872 89
all 9873
imp 9874 89
= 1344 5
imp 9876 89
all 9877
imp 9878 89
imp 1171 9879
imp 1369 9880
imp 1167 3637
imp 6877 9882
all 9883
spec 1175 17 2633
spec 9884 5 9885
spec 9881 2231 9886
= 701 4048
imp 9888 89
all 9889
imp 9890 89
= 701 9791
imp 9892 89
all 9893
imp 9894 89
= 59 2223
imp 9896 89
all 9897
imp 9898 89
imp 9899 399
imp 9814 9900
= 70 4048
imp 9902 89
all 9903
imp 9904 89
all 9901
imp 9906 89
imp 9905 9907
= 70 9791
imp 9909 89
all 9910
imp 9911 89
imp 9908 89
imp 9913 89
imp 9912 9914
mp 9913 2633 2633
intro 9916
intro 9917
mp 9915 2633 9918
intro 9919
dne 9920
mp 9906 2633 2633
intro 9922
intro 9923
mp 9908 9921 9924
intro 9925
dne 9926
spec 9901 17 9927
mp 9895 9928 2633
mp 9891 9929 2633
mp 705 9887 9930
= 59 8119
imp 9932 89
all 9933
imp 9934 89
* 5502 1
= 9936 1309
imp 9937 89
all 9938
imp 9939 89
imp 1167 9940
* 9519 1
= 9942 3212
imp 9943 89
all 9944
imp 9945 89
imp 1167 9946
all 9947
spec 1540 127 2633
spec 9948 1 9949
spec 9941 142 9950
imp 395 659
imp 510 9952
= 1311 500
imp 9954 89
all 9955
imp 9956 89
all 9953
imp 9958 89
imp 9957 9959
= 1311 391
imp 9961 89
all 9962
imp 9963 89
imp 9960 89
imp 9965 89
imp 9964 9966
mp 9965 2633 2633
intro 9968
intro 9969
mp 9967 2633 9970
intro 9971
dne 9972
mp 9958 2633 2633
intro 9974
intro 9975
mp 9960 9973 9976
intro 9977
dne 9978
spec 9953 1 9979
* 1342 1
= 9981 9791
imp 9982 89
all 9983
imp 9984 89
imp 1491 89
= 142 0
imp 9987 89
imp 9940 1167
imp 9988 9989
= 255 0
imp 9991 89
imp 9946 1167
imp 9992 9993
all 9994
spec 1546 127 2633
spec 9995 1 9996
spec 9990 500 9997
mp 9986 9998 2633
= 1 1342
refl 701
law 10001
subst 10000 701 5 2633 10002
mp 9912 2633 2633
intro 10004
intro 10005
mp 9915 2633 10006
intro 10007
dne 10008
subst 9814 5 701 10003 10009
mp 9985 9999 10010
mp 395 9980 10011
= 9981 4048
imp 10013 89
all 10014
imp 10015 89
spec 9990 255 9997
mp 9986 10017 2633
mp 9905 2633 2633
intro 10019
intro 10020
mp 9908 9921 10021
intro 10022
dne 10023
subst 9899 5 701 10003 10024
mp 10016 10018 10025
mp 659 10012 10026
mp 602 9951 10027
subst 9935 701 5 2633 10028
mp 9875 9931 10029
mp 9871 2633 10030
intro 10031
gen 10032
mp 1170 9867 10033
intro 10034
dne 10035
mp 9832 2633 10036
intro 10037
gen 10038
mp 9810 9828 10039
intro 10040
dne 10041
mp 1579 2633 10042
intro 10043
= 1 1575
= 3109 0
subst 1242 5 0 2633 4887
spec 49 17 2633
subst 10046 0 5 10047 10048
refl 3097
law 10050
subst 10045 3097 0 10049 10051
spec 102 1 2633
subst 1167 0 3097 10052 10053
mp 1579 2633 10054
intro 10055
mp 9782 10044 10056
intro 10057
dne 10058
intro 10059
intro 10060
intro 10061
gen 10062
gen 10063
gen 10064
gen 10065
gen 10066
mp 1587 9781 10067
intro 10068
spec 703 1 2633
= 142 208
imp 10071 89
all 10072
spec 213 127 2633
mp 9986 10074 2633
= 163 17
* 163 208
= 10077 235
* 161 208
* 127 208
= 10079 10080
= 161 127
imp 10081 10082
* 3206 208
= 10084 236
= 3206 5
imp 10085 10086
all 10087
spec 244 163 2633
spec 10088 17 10089
spec 10083 1 10090
* 161 1
= 10092 701
* 161 255
= 10094 1
* 1438 5
* 7755 17
= 10097 1
* 1 255
= 1311 10099
spec 66 142 2633
spec 10100 17 10101
subst 10098 161 1570 10102 2633
* 5 2231
= 1 10097
* 2231 5
* 3070 17
= 10107 1
* 127 9826
* 142 1565
= 10110 1
* 3989 142
* 1570 1
* 17 1344
= 10113 10114
* 163 1
* 127 59
= 10116 10117
all 10118
spec 86 5 2633
spec 10119 127 10120
spec 10115 142 10121
* 163 142
= 10094 10099
refl 10123
law 10125
subst 10124 163 3989 7104 10126
= 1 10094
* 142 70
= 10092 10129
* 1309 1
* 255 59
= 10131 10132
all 10133
spec 86 127 2633
spec 10134 5 10135
spec 10130 142 10136
subst 10128 10123 10109 10137 10126
subst 10111 10123 10112 10127 10138
subst 10111 10112 10104 10122 10139
* 127 1342
* 142 5502
= 10142 1344
spec 10100 5 10101
refl 10141
law 10145
subst 10143 1342 9826 10144 10146
* 3070 1
* 142 1311
= 10148 10149
spec 10134 142 10135
spec 10150 5 10151
subst 10108 10141 10109 10147 10152
subst 10108 10109 10104 10140 10153
= 10097 3986
spec 10100 127 10101
refl 10096
law 10157
subst 10155 1438 2231 10156 10158
subst 10098 10106 10104 10154 10159
subst 10105 10096 10104 10160 10158
subst 10095 10112 10104 10122 10127
subst 10095 10104 10096 10161 10162
subst 10095 10096 1570 10103 10163
subst 10093 142 208 2633 10164
mp 10078 10091 10165
mp 10076 2633 10166
intro 10167
gen 10168
mp 10073 10075 10169
intro 10170
dne 10171
mp 1164 10070 10172
intro 10173
mp 705 2633 10174
intro 10175
gen 10176
mp 1536 2633 10177
intro 10178
dne 10179
intro 10180
intro 10181
gen 10182
gen 10183
gen 10184
mp 1547 10069 10185
intro 10186
* 1438 1
= 10188 161
imp 10189 89
all 10190
imp 10191 89
spec 10190 1 2633
= 10096 1
* 127 70
* 142 163
= 10196 1344
refl 10195
law 10198
subst 10197 70 5 2633 10199
* 1 1575
= 1 10196
= 10196 1
* 127 3986
* 142 3989
= 10205 1
* 1 757
* 5 1438
= 10208 59
spec 7102 17 7103
refl 10207
law 10211
subst 10209 757 1575 10210 10212
* 3109 17
* 9826 1
* 5 1344
= 10215 10216
spec 86 1 2633
spec 85 127 10218
spec 10217 17 10219
* 701 17
* 1342 127
= 10222 3109
spec 7102 1 7103
refl 10221
law 10225
subst 10223 701 3109 10224 10226
= 1 10222
* 142 59
= 9981 10229
spec 10134 1 10135
spec 10230 17 10231
subst 10228 10221 10204 10232 10226
subst 10206 10221 10214 10227 10233
subst 10206 10214 10207 10220 10234
subst 10206 10207 10201 10213 10235
subst 10197 70 3986 6692 10199
subst 10203 10204 10201 10236 10237
subst 10202 10195 10201 10238 10199
* 1575 1
= 10106 1
* 17 3109
= 10109 1
* 3986 127
* 3989 1
* 5 701
= 10245 10246
spec 85 17 10218
spec 10247 127 10248
* 70 127
= 10123 7101
refl 10250
law 10252
subst 10251 70 3986 6692 10253
= 1 10123
all 10230
spec 86 17 2633
spec 10256 1 10257
spec 10118 127 10258
subst 10255 10250 10242 10259 10253
subst 10243 10250 10244 10254 10260
subst 10243 10244 10201 10249 10261
* 17 701
= 10141 701
refl 10263
law 10265
subst 10264 701 3109 10224 10266
* 2231 1
* 127 1344
= 10268 10269
spec 10256 127 10257
spec 10270 1 10271
subst 10241 10263 10242 10267 10272
subst 10241 10242 10201 10262 10273
= 10096 64
refl 1533
law 10276
subst 10275 757 1575 10210 10277
subst 10194 10240 10201 10274 10278
subst 10194 10201 10195 10239 10279
subst 10194 10195 163 10200 10280
mp 1534 10193 10281
intro 10282
mp 10192 2633 10283
intro 10284
gen 10285
mp 1166 2633 10286
intro 10287
dne 10288
intro 10289
gen 10290
gen 10291
gen 10292
mp 1541 10187 10293
intro 10294
= 25 17
imp 10296 89
all 10297
imp 10298 89
= 128 127
imp 10300 89
all 10301
imp 10302 89
imp 602 1261
all 10304
imp 10305 89
imp 731 10306
imp 10307 89
imp 10308 89
imp 606 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10303 10314
= 25 142
imp 10316 89
all 10317
imp 10318 89
imp 10319 1526
all 10320
spec 1529 5 2633
spec 10321 5 10322
spec 10315 1 10323
spec 107 5 2633
mp 10299 10324 10325
gen 10326
gen 10327
mp 1532 10295 10328
intro 10329
= 25 276
imp 10331 89
all 10332
imp 10333 89
imp 10334 1526
all 10335
all 10336
imp 1529 10337
all 10338
= 25 0
imp 10340 89
all 10341
imp 10342 89
imp 10343 1526
all 10344
all 10345
ind 1529
imp 399 1197
all 10348
imp 10349 89
imp 92 10350
imp 10351 89
imp 10352 89
imp 731 10353
imp 10354 89
spec 1524 1 2633
= 70 17
imp 10357 89
all 10358
imp 10359 89
imp 399 399
imp 731 10361
all 10362
imp 10363 89
imp 10360 10364
imp 10365 89
imp 10366 89
imp 1167 10367
imp 10368 89
spec 1195 5 2633
mp 10343 10370 2633
subst 1242 5 0 10371 4887
spec 1205 1 2633
subst 10369 0 5 10372 10373
mp 10355 10356 10374
intro 10375
intro 10376
gen 10377
gen 10378
mp 10346 10347 10379
imp 1221 1153
= 1224 17
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 819 10386
imp 10387 89
imp 874 10388
imp 10389 89
imp 10381 10390
imp 10391 89
imp 10392 89
all 10393
spec 1259 1 2633
spec 1258 5 10395
imp 1517 89
all 10397
imp 10398 89
imp 1395 89
all 10400
= 25 255
imp 10402 89
all 10403
imp 10404 89
imp 10405 1526
= 25 500
imp 10407 89
all 10408
imp 10409 89
imp 10410 1526
all 10411
spec 10412 1 2633
spec 10406 17 10413
= 7 253
imp 10415 89
all 10416
imp 10417 89
spec 715 1 2633
spec 714 127 10419
= 128 253
imp 10421 89
all 10422
imp 10423 89
imp 936 201
imp 1497 10425
spec 7611 17 7612
spec 10426 276 10427
mp 10389 2633 2633
intro 10429
intro 10430
mp 10391 2633 10431
intro 10432
dne 10433
imp 5787 89
= 2 127
imp 10436 89
all 10437
imp 10438 89
spec 7677 17 7678
spec 112 17 2633
mp 10439 10440 10441
subst 206 0 17 2633 7683
mp 1221 2633 10443
intro 10444
mp 10435 10442 10445
mp 874 10434 10446
mp 819 2633 2633
intro 10448
intro 10449
mp 10387 10447 10450
intro 10451
dne 10452
mp 819 10428 10453
mp 10424 10454 2633
mp 10418 10420 10455
mp 772 10414 10456
imp 659 1379
all 10458
imp 10459 89
imp 606 10460
imp 10461 89
imp 10462 89
imp 602 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
spec 10466 1 2633
= 17 127
imp 9987 10470
+ 1311 127
= 10472 142
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 1437 10477
imp 10478 89
imp 2944 10479
imp 10480 89
imp 10471 10481
imp 10482 89
imp 659 731
imp 606 10484
all 10485
imp 10486 89
imp 602 10487
imp 10488 89
imp 10489 89
imp 399 10490
imp 10491 89
imp 10492 10465
imp 10483 10493
= 5 142
imp 9991 10495
= 371 500
imp 10497 89
all 10498
imp 10499 89
+ 2694 17
= 10501 255
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 983 10506
imp 10507 89
imp 10500 10508
imp 10509 89
imp 10496 10510
imp 10511 89
imp 395 731
imp 399 10513
all 10514
imp 10515 89
imp 659 10516
imp 10517 89
imp 10518 89
imp 731 10519
imp 10520 89
imp 395 10484
all 10522
imp 10523 89
imp 602 10524
imp 10525 89
imp 10526 89
imp 659 10527
imp 10528 89
imp 10521 10529
imp 10512 10530
all 10531
= 500 0
imp 10533 1492
= 371 391
imp 10535 89
all 10536
imp 10537 89
+ 2774 17
= 10539 127
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 554 10544
imp 10545 89
imp 10538 10546
imp 10547 89
imp 10534 10548
imp 10549 89
imp 510 731
imp 399 10551
all 10552
imp 10553 89
imp 395 10554
imp 10555 89
imp 10556 89
imp 731 10557
imp 10558 89
imp 510 1270
all 10560
imp 10561 89
imp 399 10562
imp 10563 89
imp 10564 89
imp 395 10565
imp 10566 89
imp 10559 10567
imp 10550 10568
all 10569
all 10570
spec 1522 127 2633
spec 10571 17 10572
spec 10532 5 10573
spec 10494 1 10574
mp 1509 10575 2633
mp 1395 10576 2633
mp 1517 10469 10577
intro 10578
mp 10468 2633 10579
intro 10580
gen 10581
mp 10401 10457 10582
intro 10583
dne 10584
mp 10399 2633 10585
intro 10586
gen 10587
mp 10394 10396 10588
intro 10589
dne 10590
mp 1526 2633 10591
intro 10592
subst 10369 0 5 10047 10373
mp 10355 10356 10594
intro 10595
mp 1526 2633 10596
intro 10597
mp 9782 10593 10598
intro 10599
dne 10600
intro 10601
gen 10602
gen 10603
intro 10604
gen 10605
mp 10339 10380 10606
mp 1530 10330 10607
intro 10608
imp 602 10484
all 10610
imp 10611 89
imp 602 10612
imp 10613 89
imp 10614 89
imp 606 10615
imp 10616 89
imp 10617 10465
imp 659 1261
all 10619
imp 10620 89
imp 731 10621
imp 10622 89
imp 10623 89
imp 602 10624
imp 10625 89
imp 399 10484
all 10627
imp 10628 89
imp 602 10629
imp 10630 89
imp 10631 89
imp 731 10632
imp 10633 89
imp 10626 10634
all 10635
spec 1281 17 2633
spec 10636 127 10637
spec 10618 1 10638
+ 142 1311
= 1320 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
+ 142 3212
+ 255 2694
= 10648 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10492 10617
imp 10656 10657
+ 255 3243
+ 127 2774
= 10659 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 602 10513
all 10668
imp 10669 89
imp 659 10670
imp 10671 89
imp 10672 89
imp 606 10673
imp 10674 89
imp 10675 10521
imp 10667 10676
all 10677
* 506 5
+ 142 10679
+ 127 2868
= 10680 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 606 10551
all 10689
imp 10690 89
imp 395 10691
imp 10692 89
imp 10693 89
imp 399 10694
imp 10695 89
imp 10696 10559
imp 10688 10697
all 10698
all 10699
spec 1400 127 2633
spec 10700 5 10701
spec 10678 17 10702
spec 10658 1 10703
imp 9987 1222
+ 1311 5
= 10706 142
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 1447 10711
imp 10712 89
imp 2944 10713
imp 10714 89
imp 10705 10715
imp 10716 89
+ 17 3212
= 10718 10649
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10717 10725
imp 1241 2271
= 1244 255
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 249 10732
imp 10733 89
imp 688 10734
imp 10735 89
imp 10727 10736
imp 10737 89
+ 500 701
= 1297 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10738 10746
all 10747
spec 1489 17 2633
spec 10748 127 10749
spec 10726 5 10750
mp 1509 10751 2633
mp 10647 10704 10752
mp 1395 10753 2633
mp 1387 10639 10754
intro 10755
intro 10756
gen 10757
gen 10758
gen 10759
gen 10760
mp 1523 10609 10761
intro 10762
imp 1221 206
= 7636 142
imp 10765 89
imp 1406 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 874 10771
imp 10772 89
imp 10764 10773
imp 10774 89
imp 10775 89
all 10776
= 1207 255
imp 10778 89
imp 819 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 688 10784
imp 10785 89
imp 1424 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
spec 1432 17 2633
spec 10791 5 10792
+ 255 1344
= 1343 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
spec 10799 1 2633
+ 5 70
+ 127 5729
= 10803 10804
spec 1481 0 2633
= 1297 1
+ 163 17
= 10808 1
* 127 0
+ 142 10810
= 1 10811
= 10811 1
add0 127
law 10814
= 10811 143
refl 10804
law 10817
subst 10816 5729 0 7698 10818
subst 10813 4534 127 10815 10819
subst 10812 10804 127 10820 10818
= 5 127
imp 1221 10822
+ 701 17
= 10824 142
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 1038 10829
imp 10830 89
imp 874 10831
imp 10832 89
imp 10823 10833
imp 10834 89
imp 1491 1241
= 162 255
imp 10837 89
imp 1447 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 768 10843
imp 10844 89
imp 10836 10845
imp 10846 89
imp 1491 2271
+ 1344 5
= 10849 255
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 1406 10854
imp 10855 89
imp 768 10856
imp 10857 89
imp 10848 10858
imp 10859 89
imp 10860 10765
imp 10847 10861
imp 9987 1241
+ 5502 1
= 10864 500
imp 10865 89
imp 6286 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 2944 10871
imp 10872 89
imp 10863 10873
imp 10874 89
imp 9987 2676
= 10706 500
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 1447 10881
imp 10882 89
imp 2944 10883
imp 10884 89
imp 10876 10885
imp 10886 89
imp 10887 1449
imp 10875 10888
all 10889
= 1407 391
imp 10891 89
imp 1406 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 874 10897
imp 10898 89
imp 1402 10899
imp 10900 89
imp 1221 2687
= 1224 391
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 819 10907
imp 10908 89
imp 874 10909
imp 10910 89
imp 10902 10911
imp 10912 89
= 1207 500
imp 10913 10914
imp 10901 10915
all 10916
all 10917
spec 1477 127 2633
spec 10918 17 10919
spec 10890 1 10920
spec 10862 5 10921
mp 10775 10922 2633
mp 10835 10923 2633
subst 10809 127 10804 10821 10924
+ 3986 5
= 1 10808
= 10808 42
refl 1244
law 10929
subst 10928 70 3986 6692 10930
subst 10927 1244 10926 10931 10930
+ 5 3986
spec 2988 3986 2989
= 1297 25
refl 10803
law 10936
subst 10935 70 3986 6692 10937
subst 10807 10933 10926 10934 10938
subst 10807 10926 1244 10932 10939
subst 10807 1244 10804 10925 10940
mp 10805 10806 10941
intro 10942
mp 1483 10802 10943
intro 10944
mp 10801 2633 10945
intro 10946
gen 10947
mp 10777 10793 10948
intro 10949
dne 10950
intro 10951
gen 10952
gen 10953
gen 10954
mp 1490 10763 10955
intro 10956
imp 1491 1221
+ 1438 1
= 10959 255
imp 10960 89
imp 1447 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 768 10966
imp 10967 89
imp 10958 10968
imp 10969 89
imp 10860 1411
imp 10970 10971
imp 768 10972
imp 10887 1452
imp 10875 10974
imp 2944 10975
all 10976
imp 10914 89
imp 819 10978
imp 10979 89
imp 10913 10980
imp 10901 10981
imp 874 10982
all 10983
all 10984
spec 1471 127 2633
spec 10985 17 10986
spec 10977 5 10987
spec 10973 1 10988
mp 874 10989 10446
mp 1418 10990 2633
mp 1235 10991 2633
mp 1208 2633 2633
intro 10993
intro 10994
mp 1210 10992 10995
intro 10996
dne 10997
mp 1208 2633 10998
intro 10999
= 839 1
mp 1223 2633 2633
intro 11002
intro 11003
mp 1234 2633 11004
intro 11005
dne 11006
mp 1221 11007 2633
= 839 13
= 757 1
= 757 3986
subst 11011 17 0 2633 9469
subst 11010 3926 0 3929 11012
refl 1207
law 11014
subst 11009 69 0 11013 11015
subst 11001 2 1 5771 11016
subst 11001 1 127 11008 11017
mp 1208 2633 11018
intro 11019
mp 1542 11000 11020
intro 11021
dne 11022
intro 11023
intro 11024
gen 11025
gen 11026
gen 11027
gen 11028
mp 1478 10957 11029
intro 11030
mp 1415 2633 2633
intro 11032
intro 11033
mp 1417 2633 11034
intro 11035
dne 11036
mp 874 11037 2633
= 839 142
imp 11039 89
imp 1497 11040
imp 11041 89
= 1498 255
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 1497 11047
imp 11048 89
imp 1437 11044
imp 11050 89
+ 7755 1
= 11052 500
imp 11053 89
imp 6286 11054
imp 11055 89
imp 1492 89
imp 2509 11057
+ 1438 5
= 11059 255
imp 11060 89
imp 888 11061
imp 11062 89
= 444 500
imp 11064 89
all 11065
imp 11066 89
+ 7755 17
= 11068 500
imp 11069 89
imp 11067 11070
imp 11071 89
+ 1309 1
= 11073 500
imp 11074 89
imp 6286 11075
imp 11076 89
= 142 5
imp 11078 1455
imp 11079 89
imp 11077 11080
imp 11072 11081
= 254 391
imp 11083 89
all 11084
imp 11085 89
+ 2315 127
= 11087 391
imp 11088 89
imp 11086 11089
imp 11090 89
+ 3212 1
= 11092 391
imp 11093 89
imp 6384 11094
imp 11095 89
= 255 5
imp 2509 89
imp 11097 11098
imp 11099 89
imp 11096 11100
imp 11091 11101
all 11102
= 444 506
imp 11104 89
all 11105
imp 11106 89
+ 2395 17
= 11108 506
imp 11109 89
imp 11107 11110
imp 11111 89
= 7 506
imp 11113 89
all 11114
imp 11115 89
+ 3243 1
= 11117 506
imp 11118 89
imp 11116 11119
imp 11120 89
= 500 5
imp 11122 1455
imp 11123 89
imp 11121 11124
imp 11112 11125
all 11126
all 11127
= 444 555
imp 11129 89
all 11130
imp 11131 89
* 506 127
+ 11133 17
= 11134 555
imp 11135 89
imp 11132 11136
imp 11137 89
= 7 555
imp 11139 89
all 11140
imp 11141 89
+ 10679 1
= 11143 555
imp 11144 89
imp 11142 11145
imp 11146 89
imp 11147 1457
imp 11138 11148
all 11149
all 11150
all 11151
= 1439 1671
imp 11153 89
imp 1437 11154
imp 11155 89
= 1448 1671
imp 11157 89
imp 1447 11158
imp 11159 89
imp 11160 1457
imp 11156 11161
all 11162
all 11163
all 11164
all 11165
spec 1464 255 2633
spec 11166 142 11167
spec 11152 127 11168
spec 11128 5 11169
spec 11103 1 11170
spec 11082 17 11171
mp 11063 11172 2633
mp 11051 11173 2633
mp 1492 2633 2633
intro 11175
intro 11176
mp 11058 11174 11177
intro 11178
dne 11179
subst 11056 5 17 11180 2633
intro 11181
mp 1437 2633 2633
mp 11043 11183 2633
intro 11184
mp 11051 11182 11185
mp 1443 2633 11186
intro 11187
gen 11188
mp 11045 2633 11189
intro 11190
dne 11191
intro 11192
mp 11046 2633 2633
intro 11194
intro 11195
mp 11048 2633 11196
intro 11197
dne 11198
mp 11046 11193 11199
intro 11200
mp 1497 2633 2633
intro 11202
intro 11203
mp 11048 2633 11204
intro 11205
dne 11206
mp 1497 11201 11207
intro 11208
imp 1491 10495
imp 768 11049
imp 11211 89
imp 11210 11212
mp 11211 2633 2633
intro 11214
intro 11215
mp 11213 2633 11216
intro 11217
dne 11218
mp 768 11219 2633
mp 11049 11209 11220
intro 11221
mp 1408 2633 2633
intro 11223
intro 11224
mp 1410 2633 11225
intro 11226
dne 11227
mp 1408 11222 11228
intro 11229
mp 1406 2633 2633
intro 11231
intro 11232
mp 1410 2633 11233
intro 11234
dne 11235
mp 1406 11230 11236
intro 11237
mp 1411 11238 2633
mp 11042 2633 11239
intro 11240
gen 11241
mp 1413 11038 11242
intro 11243
dne 11244
intro 11245
intro 11246
intro 11247
gen 11248
gen 11249
gen 11250
gen 11251
mp 1472 11031 11252
intro 11253
= 255 208
imp 11255 89
all 11256
spec 746 142 2633
= 371 276
imp 11259 89
all 11260
imp 11261 89
= 371 253
imp 11263 89
all 11264
imp 11265 89
= 254 5
imp 11267 89
all 11268
imp 11269 89
imp 11270 692
imp 11266 11271
spec 2973 183 2974
spec 11272 142 11273
imp 112 475
spec 190 0 2633
spec 11275 17 11276
mp 10439 11277 10441
mp 11262 11274 11278
intro 11183
intro 11280
mp 1442 2633 11281
intro 11282
dne 11283
mp 1437 11279 11284
mp 2944 11258 11285
= 142 17
imp 1453 89
imp 11287 11288
imp 11289 89
= 254 6
imp 11291 89
all 11292
imp 11293 89
* 208 142
+ 11295 127
= 11296 500
imp 11297 89
imp 11294 11298
imp 11299 89
+ 3988 5
= 11301 500
imp 11302 89
imp 188 11303
imp 11304 89
= 128 255
imp 11306 89
all 11307
imp 11308 89
= 2947 127
imp 11310 89
all 11311
imp 11312 89
= 8 500
imp 11314 89
all 11315
imp 11316 89
= 255 1
imp 11317 11318
imp 7485 11319
spec 229 142 2633
spec 11320 17 11321
= 444 183
imp 11323 89
all 11324
imp 11325 89
+ 3993 17
= 11327 391
+ 58 142
= 11329 391
imp 11330 772
imp 11328 11331
imp 11326 11332
= 254 276
imp 11334 89
all 11335
imp 11336 89
* 183 5
+ 11338 127
= 11339 506
* 183 1
+ 11341 255
= 11342 506
imp 11343 219
imp 11340 11344
imp 11337 11345
all 11346
= 2424 253
imp 11348 89
all 11349
imp 11350 89
+ 3899 142
= 11352 555
= 282 555
imp 11354 219
imp 11353 11355
imp 11351 11356
all 11357
all 11358
= 262 1671
= 265 1671
imp 11361 219
imp 11360 11362
imp 260 11363
all 11364
all 11365
all 11366
= 262 1831
= 265 1831
imp 11369 219
imp 11368 11370
imp 260 11371
all 11372
all 11373
all 11374
all 11375
spec 274 500 2633
spec 11376 1 11377
spec 11367 5 11378
spec 11359 127 11379
spec 11347 17 11380
spec 11333 142 11381
mp 188 11382 2633
mp 11302 11383 2633
mp 11297 11384 2633
mp 11313 11322 11385
= 2424 183
imp 11387 89
all 11388
imp 11389 89
* 6 255
+ 11391 142
= 11392 391
+ 58 17
= 11394 391
imp 11395 11317
imp 11393 11396
imp 11390 11397
= 2456 276
imp 11399 89
all 11400
imp 11401 89
+ 11338 255
= 11403 506
+ 11341 127
= 11405 506
imp 11406 219
imp 11404 11407
imp 11402 11408
all 11409
+ 1115 1
= 11411 253
imp 11412 89
all 11413
imp 11414 89
+ 3899 500
= 11416 555
imp 11417 11355
imp 11415 11418
all 11419
all 11420
spec 11367 127 11378
spec 11421 5 11422
spec 11410 142 11423
spec 11398 17 11424
mp 11294 11425 2633
mp 11297 11426 2633
mp 11302 11427 2633
mp 11309 11386 11428
mp 11287 2633 11429
+ 11295 5
= 11296 11431
= 5246 42
imp 11433 11287
= 4932 13
imp 11435 11097
all 11436
spec 46 127 2633
spec 11437 5 11438
spec 11434 11295 11439
= 11392 1
= 391 1
= 11327 11394
subst 2676 142 17 11429 3117
refl 11301
law 11445
subst 11443 17 142 11444 11446
= 1 11327
subst 11448 11301 500 2633 11446
subst 11442 11301 11431 11447 11449
subst 11441 500 11431 11450 2633
mp 11432 11440 11451
mp 1453 11430 11452
intro 11453
intro 11454
mp 11302 2633 2633
intro 11456
intro 11457
mp 11304 2633 11458
intro 11459
dne 11460
mp 11302 11455 11461
intro 11462
mp 188 2633 2633
intro 11464
intro 11465
mp 11304 2633 11466
intro 11467
dne 11468
mp 188 11463 11469
intro 11470
+ 3109 17
= 11472 391
imp 11473 89
imp 7608 11474
imp 11475 89
subst 11476 255 208 2633 2633
mp 11305 11471 11477
intro 11478
mp 11297 2633 2633
intro 11480
intro 11481
mp 11299 2633 11482
intro 11483
dne 11484
mp 11297 11479 11485
intro 11486
mp 11294 2633 2633
intro 11488
intro 11489
mp 11299 2633 11490
intro 11491
dne 11492
mp 11294 11487 11493
intro 11494
= 2424 5
imp 11496 89
all 11497
imp 11498 89
+ 10099 142
= 11500 391
imp 11501 89
imp 11499 11502
imp 11503 89
subst 11504 255 208 2633 2633
mp 11300 11495 11505
mp 11290 2633 11506
intro 11507
gen 11508
mp 11257 11286 11509
intro 11510
dne 11511
intro 11512
intro 11513
gen 11514
gen 11515
gen 11516
gen 11517
gen 11518
gen 11519
mp 1465 11254 11520
intro 11521
= 1207 142
imp 11523 89
imp 819 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 692 11532
spec 1219 5 2633
spec 11533 1 11534
mp 692 11535 7687
imp 10777 89
imp 1491 206
imp 1452 89
all 11539
imp 11540 89
imp 768 11541
imp 11542 89
imp 11538 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
spec 11546 5 2633
imp 1411 10970
imp 1452 10875
all 11551
imp 10980 10901
all 11553
all 11554
spec 1422 127 2633
spec 11555 17 11556
spec 11552 5 11557
spec 11550 1 11558
mp 1211 11559 2633
mp 1418 11549 11560
intro 11561
mp 11548 2633 11562
intro 11563
gen 11564
mp 1213 2633 11565
intro 11566
dne 11567
mp 11537 2633 11568
intro 11569
gen 11570
mp 1216 11536 11571
intro 11572
dne 11573
mp 1431 2633 11574
intro 11575
= 0 0
imp 206 11577
+ 5728 1
= 11579 17
imp 11580 89
imp 249 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 692 11586
imp 11587 89
imp 11578 11588
imp 11589 89
spec 1429 0 2633
intro 7683
mp 11578 2633 11592
spec 5789 1 5790
mp 692 11594 2633
refl 1
law 11596
subst 1153 1 0 2633 11597
mp 4459 11595 11598
intro 11599
dne 11600
intro 11601
mp 11587 11593 11602
intro 11603
mp 11590 11591 11604
intro 11605
mp 1431 2633 11606
intro 11607
mp 207 11576 11608
intro 11609
dne 11610
gen 11611
gen 11612
mp 1433 11522 11613
intro 11614
= 371 183
imp 11616 89
all 11617
imp 11618 89
imp 201 692
imp 11619 11620
spec 2973 208 2974
spec 11621 17 11622
spec 11275 1 11276
mp 112 11624 7680
mp 475 11623 11625
mp 1210 2633 10450
intro 11627
dne 11628
mp 819 11626 11629
mp 874 5791 11630
mp 5787 11631 5804
intro 11632
dne 11633
intro 11634
mp 1402 2633 11635
spec 1412 1 2633
mp 1211 11637 2633
intro 11638
intro 11639
mp 1415 11636 11640
intro 11641
intro 11642
gen 11643
gen 11644
gen 11645
gen 11646
mp 1423 11615 11647
intro 11648
+ 127 69
+ 0 70
= 11650 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
spec 1307 1 2633
spec 1306 5 11659
+ 142 69
= 11661 11651
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
+ 142 70
= 11650 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
+ 142 163
+ 255 701
= 11677 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
+ 255 163
+ 17 701
= 11686 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
= 11677 11687
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11694 11701
imp 11685 11702
+ 255 1342
= 11704 1354
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
= 11704 1345
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 1352 11718
imp 11711 11719
all 11720
spec 1340 1 2633
spec 1339 5 11722
spec 11721 17 11723
spec 11703 0 11724
+ 127 70
= 11661 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
= 1297 11678
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11694 11740
spec 1364 1 2633
spec 1363 17 11742
spec 11741 5 11743
= 70 255
imp 11745 89
all 11746
imp 11747 89
+ 255 3212
+ 17 2694
= 11749 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 11694
imp 11748 11758
= 701 500
imp 11760 89
all 11761
imp 11762 89
+ 127 3243
+ 17 2774
= 11764 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 1352
imp 11763 11773
all 11774
spec 1374 1 2633
spec 1373 127 11776
spec 11775 17 11777
spec 11759 5 11778
mp 1384 2633 2633
intro 11780
intro 11781
mp 1386 2633 11782
intro 11783
dne 11784
mp 606 2633 2633
intro 11786
intro 11787
mp 1383 11785 11788
intro 11789
dne 11790
mp 606 11779 11791
mp 1319 11792 2633
mp 11733 11744 11793
mp 11676 11725 11794
spec 1377 1 2633
spec 1376 17 11796
mp 399 2633 2633
intro 11798
intro 11799
mp 1386 2633 11800
intro 11801
dne 11802
mp 399 11797 11803
mp 11668 11795 11804
mp 11658 11660 11805
mp 731 2633 11806
mp 606 2633 11791
imp 659 399
imp 602 11809
all 11810
imp 11811 89
imp 11748 11812
imp 11813 89
imp 11814 89
imp 5447 11815
mp 11814 2633 2633
intro 11817
intro 11818
mp 11816 2633 11819
intro 11820
dne 11821
mp 11811 2633 2633
intro 11823
intro 11824
mp 11813 11822 11825
intro 11826
dne 11827
spec 11810 1 11828
+ 255 69
= 11830 11651
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
spec 1306 127 11659
= 11830 11669
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
+ 500 163
= 11846 11678
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
= 11846 11687
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11694 11860
imp 11853 11861
+ 391 1342
= 11863 1354
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
= 11863 1345
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 1352 11877
imp 11870 11878
all 11879
spec 1339 127 11722
spec 11880 17 11881
spec 11862 0 11882
+ 255 70
= 11661 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
spec 11741 127 11743
= 70 500
imp 11893 89
all 11894
imp 11895 89
= 10659 11765
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 11694
imp 11896 11904
= 701 391
imp 11906 89
all 11907
imp 11908 89
+ 127 10679
+ 17 2868
= 11910 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 1352
imp 11909 11919
all 11920
spec 1373 142 11776
spec 11921 17 11922
spec 11905 127 11923
mp 602 11924 2633
+ 142 2694
= 11749 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
+ 500 3243
= 11934 11765
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
+ 17 3243
+ 500 2774
= 11942 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11941 11950
+ 17 10679
= 11952 10681
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11918 11959
all 11960
spec 1364 142 2633
spec 11961 127 11962
spec 11951 17 11963
mp 11933 11964 2633
mp 10656 11925 11965
mp 11891 11892 11966
mp 11845 11883 11967
mp 399 11797 2633
mp 11668 11968 11969
mp 11837 11838 11970
mp 606 11829 11971
mp 602 11972 2633
intro 11973
intro 11974
gen 11975
mp 1389 11808 11976
intro 11977
mp 1392 11807 11978
intro 11979
intro 11980
intro 11981
gen 11982
gen 11983
gen 11984
gen 11985
mp 1401 11649 11986
intro 11987
+ 0 1344
= 1343 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
+ 17 10810
= 11997 1298
imp 11998 89
all 11999
imp 12000 89
spec 11994 0 2633
+ 5 5729
= 12003 11651
spec 11999 1 2633
= 11997 1
+ 0 163
= 1 12007
= 12007 1
+ 0 3986
spec 3 3986 2633
= 12007 2
refl 11651
law 12013
subst 12012 70 3986 6692 12014
subst 12009 12010 3986 12011 12015
subst 12008 11651 3986 12016 12014
subst 7690 3986 11651 12017 6692
subst 1454 70 11651 12018 7705
= 11997 25
refl 12003
law 12021
subst 12020 5729 0 7698 12022
subst 12006 2994 5 3000 12023
subst 12006 5 11651 12019 12024
mp 12004 12005 12025
intro 12026
mp 12001 12002 12027
intro 12028
mp 11996 2633 12029
intro 12030
gen 12031
mp 1166 2633 12032
intro 12033
dne 12034
intro 12035
gen 12036
gen 12037
mp 1378 11988 12038
intro 12039
+ 127 2694
= 10648 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
+ 142 2774
= 10659 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
+ 500 10679
+ 255 2868
= 12057 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
* 391 757
+ 255 12066
= 12067 12049
imp 12068 89
all 12069
imp 12070 89
spec 12063 69 2633
* 500 69
+ 142 12073
* 500 70
+ 127 12075
= 12074 12076
spec 12069 70 2633
= 12067 1
* 9519 5
+ 142 12080
* 391 127
* 12082 17
+ 255 12083
= 12084 1
+ 255 9519
= 12086 1
= 10648 1
+ 127 9942
* 12082 5
+ 142 12090
= 12091 1
* 17 500
* 1 12093
+ 12094 127
* 391 163
+ 142 12096
= 1 12097
= 12097 1
+ 127 12094
spec 5247 12094 5248
= 12097 143
= 12096 1
* 500 3986
* 391 3989
= 12105 1
* 1 9519
* 5 12082
= 12108 59
spec 8124 17 8125
refl 12107
law 12111
subst 12109 9519 12093 12110 12112
* 1 500
* 12114 17
* 5 391
* 12116 1
* 5 2774
= 12117 12118
spec 85 500 10218
spec 12119 17 12120
* 2694 17
* 3243 127
= 12123 3109
spec 8124 1 8125
refl 12122
law 12126
subst 12124 2694 12114 12125 12127
= 1 12123
* 3243 1
* 391 59
= 12130 12131
* 10679 1
* 506 59
= 12133 12134
all 12135
spec 86 500 2633
spec 12136 1 12137
spec 12132 17 12138
subst 12129 12122 12104 12139 12127
subst 12106 12122 12115 12128 12140
subst 12106 12115 12107 12121 12141
subst 12106 12107 12094 12113 12142
= 12096 2774
refl 12075
law 12145
subst 12144 70 3986 6692 12146
subst 12103 12104 12094 12143 12147
refl 12076
law 12149
subst 12102 12075 12094 12148 12150
subst 12099 12100 12095 12101 12151
subst 12098 12076 12095 12152 12150
= 12091 143
= 12090 1
* 12093 1
* 3770 5
= 12157 1
* 17 12114
* 127 12116
= 12160 1
* 3986 500
spec 10247 500 10248
* 70 500
* 163 391
= 12165 8123
refl 12164
law 12167
subst 12166 70 3986 6692 12168
= 1 12165
spec 10118 500 10258
subst 12170 12164 12159 12171 12168
subst 12161 12164 12162 12169 12172
subst 12161 12162 12094 12163 12173
* 17 2694
* 127 3243
= 12176 701
refl 12175
law 12178
subst 12177 2694 12114 12125 12179
* 3770 1
* 127 2774
= 12181 12182
spec 10256 500 10257
spec 12183 1 12184
subst 12158 12175 12159 12180 12185
subst 12158 12159 12094 12174 12186
= 12090 64
refl 9942
law 12189
subst 12188 9519 12093 12110 12190
subst 12155 12156 12094 12187 12191
refl 12089
law 12193
subst 12154 9942 12094 12192 12194
subst 12092 12100 12095 12101 12195
subst 12092 12095 12076 12153 12196
+ 142 64
= 10648 12198
= 1 12082
refl 9519
law 12201
subst 12200 9519 255 2633 12202
refl 1312
law 12204
subst 12199 255 9519 12203 12205
subst 12088 12089 12076 12197 12206
subst 12087 1312 12076 12207 2633
+ 255 3986
= 12084 12209
refl 12081
law 12211
subst 12210 9519 255 2633 12212
subst 12085 1310 12076 12208 12213
* 5 12093
+ 12215 142
= 1 12084
+ 142 12215
spec 4933 12215 4934
= 12084 2947
= 12083 1
* 12093 5
* 3770 17
= 12223 1
* 5 500
* 17 12225
* 17 391
* 127 12227
= 12228 1
* 3097 500
= 10240 10263
spec 10119 17 10120
spec 12231 500 12232
* 69 500
* 757 391
= 12235 8123
refl 12234
law 12237
subst 12236 69 3097 9495 12238
= 1 12235
= 1533 10195
spec 10256 5 10257
spec 12241 500 12242
subst 12240 12234 12226 12243 12238
subst 12229 12234 12230 12239 12244
subst 12229 12230 12215 12233 12245
* 17 3212
* 391 17
* 127 12248
= 12249 701
spec 8124 5 8125
refl 12247
law 12252
subst 12250 3212 12225 12251 12253
spec 12183 5 12184
subst 12224 12247 12226 12254 12255
subst 12224 12226 12215 12246 12256
= 12083 3986
refl 12080
law 12259
subst 12258 9519 12093 12110 12260
subst 12221 12222 12215 12257 12261
subst 12220 12080 12215 12262 12212
subst 12085 12218 12216 12219 12263
subst 12217 12081 12216 12264 12212
= 12067 2947
= 12066 1
* 500 3097
* 391 1575
= 12269 1
* 5 9519
* 17 12082
= 12272 70
refl 12271
law 12274
subst 12273 9519 12093 12110 12275
* 12225 17
* 12227 1
* 17 2774
= 12278 12279
spec 10119 500 10120
spec 12280 17 12281
* 3212 17
* 12248 127
= 12284 3109
refl 12283
law 12286
subst 12285 3212 12225 12251 12287
= 1 12284
* 12248 1
* 391 70
= 12290 12291
spec 12136 5 12137
spec 12292 17 12293
subst 12289 12283 12268 12294 12287
subst 12270 12283 12277 12288 12295
subst 12270 12277 12271 12282 12296
subst 12270 12271 12215 12276 12297
= 12066 2774
refl 12073
law 12300
subst 12299 69 3097 9495 12301
subst 12267 12268 12215 12298 12302
refl 12074
law 12304
subst 12266 12073 12215 12303 12305
subst 12079 12218 12216 12219 12306
subst 12079 12216 12081 12265 12307
subst 12079 12081 12076 12214 12308
mp 12077 12078 12309
intro 12310
mp 12071 12072 12311
intro 12312
mp 12065 2633 12313
intro 12314
gen 12315
mp 1315 2633 12316
intro 12317
dne 12318
mp 12056 2633 12319
intro 12320
gen 12321
mp 1318 2633 12322
intro 12323
dne 12324
mp 12048 2633 12325
intro 12326
gen 12327
mp 1368 2633 12328
intro 12329
dne 12330
intro 12331
intro 12332
gen 12333
gen 12334
gen 12335
gen 12336
mp 1375 12040 12337
intro 12338
spec 10654 1 2633
= 1345 1343
spec 10642 5 2633
+ 142 5502
= 1 12343
refl 1343
law 12345
subst 12344 1343 1345 2633 12346
mp 12341 12342 12347
intro 12348
mp 10644 12340 12349
intro 12350
mp 10656 2633 12351
intro 12352
gen 12353
mp 1348 2633 12354
intro 12355
dne 12356
mp 10647 2633 12357
intro 12358
gen 12359
mp 1351 2633 12360
intro 12361
dne 12362
intro 12363
gen 12364
gen 12365
gen 12366
mp 1365 12339 12367
intro 12368
= 11749 12041
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
= 11934 12049
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
+ 391 10679
= 12384 12058
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
* 555 5
+ 506 12392
+ 500 8949
= 12393 12394
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
* 506 148
+ 391 12402
= 12403 12058
imp 12404 89
all 12405
imp 12406 89
spec 12399 150 2633
* 391 150
+ 500 12409
* 391 25
+ 142 12411
= 12410 12412
spec 12405 25 2633
= 12403 1
+ 500 12082
+ 12416 3243
* 506 142
+ 391 12418
* 506 17
+ 12419 12420
= 12421 1
+ 255 12248
+ 12423 3243
+ 500 11133
+ 12425 12420
= 12426 1
+ 10659 12248
+ 500 12420
+ 12429 11133
= 12430 1
+ 12049 12248
+ 255 10679
+ 12433 11133
= 12434 1
+ 12227 142
+ 8123 12436
* 506 150
+ 255 12438
= 1 12439
= 12439 1
+ 8123 12227
+ 142 12442
* 5 506
* 127 506
+ 12444 12445
+ 255 12446
= 12447 1
+ 142 12227
+ 8123 12449
+ 255 12445
+ 12444 12451
+ 12444 1
= 12452 12453
spec 4933 12227 4934
refl 12450
law 12456
subst 12454 12449 12436 12455 12457
+ 255 12453
+ 12444 2947
= 12459 12460
spec 4946 8123 4947
spec 12461 12227 12462
subst 12448 12450 12437 12458 12463
= 12439 2947
= 12438 1
* 391 42
* 506 3107
= 12468 1
+ 2774 12248
+ 10679 11133
= 12471 1
+ 8123 12248
+ 12444 11133
= 12474 12453
* 1 506
= 2868 12476
spec 66 391 2633
spec 12477 17 12478
refl 12473
law 12480
subst 12475 12248 12227 12479 12481
+ 1 11133
= 12471 12483
spec 12477 1 12478
refl 12470
law 12486
subst 12484 2774 8123 12485 12487
subst 12472 12473 12442 12482 12488
* 506 8
+ 10679 2868
= 12490 12491
* 555 8
+ 12392 8949
= 12493 12494
all 12495
spec 74 391 2633
spec 12496 1 12497
spec 12492 17 12498
subst 12469 12470 12442 12489 12499
= 12438 2868
spec 3126 1 3127
refl 12411
law 12503
subst 12501 25 42 12502 12504
subst 12466 12467 12442 12500 12505
refl 12412
law 12507
subst 12465 12411 12442 12506 12508
subst 12441 12443 12437 12464 12509
subst 12440 12412 12437 12510 12508
+ 8123 142
+ 12512 12227
+ 12444 255
+ 12514 12445
= 12515 1
+ 12514 1
= 12517 12460
* 17 555
+ 12519 5
+ 12520 1
+ 12519 8
= 12521 12522
all 12523
spec 23 8123 2633
spec 12524 142 12525
spec 12518 12227 12526
subst 12516 12450 12437 12458 12527
+ 12512 12248
+ 12514 11133
= 12530 12517
refl 12529
law 12532
subst 12531 12248 12227 12479 12533
= 12434 12483
= 12433 1
+ 142 8123
spec 4933 8123 4934
= 12433 2947
refl 12049
law 12540
subst 12539 2774 8123 12485 12541
subst 12536 12537 12512 12538 12542
refl 12432
law 12544
subst 12535 12049 12512 12543 12545
subst 12435 12529 12513 12534 12546
subst 12435 12513 12437 12528 12547
subst 12435 12437 12412 12511 12548
= 12430 12483
refl 12428
law 12551
subst 12550 10659 12049 2633 12552
subst 12431 12432 12412 12549 12553
+ 12227 255
+ 12116 12555
= 1 12430
+ 12116 255
+ 12558 12227
* 17 506
+ 12560 500
+ 12561 12445
= 12562 1
+ 255 12227
+ 12116 12564
+ 500 12445
+ 12560 12566
+ 12560 1
= 12567 12568
+ 1 500
= 4943 12570
spec 15 255 2633
spec 12571 12227 12572
refl 12565
law 12574
subst 12569 12564 12555 12573 12575
+ 12561 1
+ 12560 4943
= 12577 12578
* 127 555
+ 12580 5
+ 12581 1
+ 12580 8
= 12582 12583
all 12584
spec 23 12116 2633
spec 12585 255 12586
spec 12579 12227 12587
subst 12563 12565 12556 12576 12588
+ 12558 12248
+ 12561 11133
= 12591 12577
refl 12590
law 12593
subst 12592 12248 12227 12479 12594
= 12429 1
+ 255 12116
spec 12571 12116 12572
= 12429 4943
spec 12477 5 12478
refl 10659
law 12601
subst 12599 3243 12116 12600 12602
subst 12596 12597 12558 12598 12603
subst 12550 10659 12558 12604 12552
subst 12431 12590 12559 12595 12605
subst 12431 12559 12556 12589 12606
subst 12557 12428 12556 12607 12552
+ 12555 12116
+ 12445 500
+ 12610 12560
= 12611 1
+ 12227 12558
+ 12445 12568
+ 12445 1
+ 12560 12615
= 12614 12616
* 142 555
+ 12618 8
+ 12618 1
+ 5 12620
= 12619 12621
all 12622
spec 34 12227 2633
spec 12623 12116 12624
spec 12617 255 12625
+ 12227 12597
+ 500 12560
+ 12445 12628
= 12629 12615
refl 12627
law 12631
subst 12630 12597 12558 12598 12632
+ 12610 1
+ 12445 4943
= 12634 12635
+ 12618 5
+ 12637 1
= 12638 12619
all 12639
spec 23 12227 2633
spec 12640 255 12641
spec 12636 12116 12642
subst 12612 12627 12613 12633 12643
subst 12612 12613 12556 12626 12644
+ 12555 3243
+ 12610 12420
= 12647 12634
refl 12646
law 12649
subst 12648 3243 12116 12600 12650
+ 1 12420
= 12426 12652
= 12425 1
= 12425 4943
refl 12423
law 12656
subst 12655 12248 12227 12479 12657
subst 12654 12564 12555 12573 12658
refl 12424
law 12660
subst 12653 12423 12555 12659 12661
subst 12427 12646 12609 12651 12662
subst 12427 12609 12556 12645 12663
subst 12427 12556 12428 12608 12664
subst 12427 12428 12412 12554 12665
= 12421 12652
refl 12417
law 12668
subst 12667 12416 12423 2633 12669
subst 12422 12424 12412 12666 12670
+ 3770 500
+ 12116 12672
= 1 12421
+ 12672 12116
* 142 506
+ 12676 391
+ 12677 12560
= 12678 1
+ 12116 500
+ 3770 12680
+ 12676 12568
+ 12676 1
+ 12560 12683
= 12682 12684
+ 3762 8
+ 3762 1
+ 5 12687
= 12686 12688
all 12689
spec 34 3770 2633
spec 12690 12116 12691
spec 12685 500 12692
+ 500 12116
+ 3770 12694
+ 391 12560
+ 12676 12696
= 12697 12683
+ 391 1
+ 1 391
= 12699 12700
spec 15 500 2633
spec 12701 12116 12702
refl 12695
law 12704
subst 12698 12694 12680 12703 12705
+ 12677 1
+ 12676 12699
= 12707 12708
+ 3762 5
+ 12710 1
= 12711 12686
all 12712
spec 23 3770 2633
spec 12713 500 12714
spec 12709 12116 12715
subst 12679 12695 12681 12706 12716
subst 12679 12681 12673 12693 12717
+ 12672 3243
+ 12677 12420
= 12720 12707
refl 12719
law 12722
subst 12721 3243 12116 12600 12723
= 12419 1
+ 500 3770
spec 12701 3770 12702
= 12419 12699
spec 12477 127 12478
refl 12416
law 12730
subst 12728 12082 3770 12729 12731
subst 12725 12726 12672 12727 12732
subst 12667 12416 12672 12733 12669
subst 12422 12719 12675 12724 12734
subst 12422 12675 12673 12718 12735
subst 12674 12417 12673 12736 12669
+ 12116 3770
+ 500 12738
+ 12560 12676
+ 391 12740
= 12741 1
+ 12116 12726
+ 391 12676
+ 12560 12744
= 12745 12568
refl 12743
law 12747
subst 12746 12726 12672 12727 12748
+ 391 12568
+ 12560 12699
= 12750 12751
+ 506 8
+ 506 1
+ 5 12754
= 12753 12755
all 12756
spec 34 500 2633
spec 12757 12116 12758
spec 12752 3770 12759
subst 12742 12743 12673 12749 12760
= 12403 12699
= 12402 1
* 391 3107
* 506 4920
= 12765 1
+ 3243 12082
+ 12420 12418
= 12768 1
+ 12116 12082
+ 12560 12418
= 12771 12568
refl 12770
law 12773
subst 12772 12082 3770 12729 12774
+ 1 12418
= 12768 12776
refl 12767
law 12778
subst 12777 3243 12116 12600 12779
subst 12769 12770 12738 12775 12780
* 506 25
+ 12420 2868
= 12782 12783
spec 12496 5 12497
spec 12784 127 12785
subst 12766 12767 12738 12781 12786
= 12402 2868
spec 5247 5 5248
refl 12409
law 12790
subst 12788 150 3107 12789 12791
subst 12763 12764 12738 12787 12792
refl 12410
law 12794
subst 12762 12409 12738 12793 12795
subst 12415 12739 12673 12761 12796
subst 12415 12673 12417 12737 12797
subst 12415 12417 12412 12671 12798
mp 12413 12414 12799
intro 12800
mp 12407 12408 12801
intro 12802
mp 12401 2633 12803
intro 12804
gen 12805
mp 12052 2633 12806
intro 12807
dne 12808
mp 12391 2633 12809
intro 12810
gen 12811
mp 12055 2633 12812
intro 12813
dne 12814
mp 12383 2633 12815
intro 12816
gen 12817
mp 1315 2633 12818
intro 12819
dne 12820
mp 12376 2633 12821
intro 12822
gen 12823
mp 1318 2633 12824
intro 12825
dne 12826
intro 12827
intro 12828
gen 12829
gen 12830
gen 12831
gen 12832
mp 1341 12369 12833
intro 12834
+ 127 161
= 1344 12836
imp 12837 89
all 12838
imp 12839 89
= 1344 161
imp 12841 89
all 12842
imp 12843 89
= 1311 5002
imp 12845 89
all 12846
imp 12847 89
imp 12848 2670
imp 3637 12849
= 2694 18
imp 12851 89
all 12852
imp 12853 89
imp 12854 6379
imp 7517 12855
all 12856
spec 1295 127 2633
spec 12857 17 12858
spec 12850 163 12859
= 163 163
spec 12842 5 2633
refl 163
law 12863
mp 12861 12862 12864
intro 12865
mp 12844 12860 12866
= 701 1297
spec 12838 1 2633
= 1342 1
= 1 12836
refl 1297
law 12872
subst 12871 1297 1298 2633 12873
+ 0 1342
= 1 12875
= 12875 1
+ 0 3109
spec 3 3109 2633
= 12875 2
refl 1298
law 12881
subst 12880 701 3109 10224 12882
subst 12877 12878 3109 12879 12883
subst 12876 1298 3109 12884 12882
subst 12870 3109 1298 12885 10224
subst 12870 1298 1297 12874 12886
mp 12868 12869 12887
intro 12888
mp 12840 12867 12889
mp 1369 2633 12890
intro 12891
gen 12892
mp 1301 2633 12893
intro 12894
dne 12895
mp 705 2633 12896
intro 12897
gen 12898
mp 1304 2633 12899
intro 12900
dne 12901
intro 12902
gen 12903
gen 12904
mp 1308 12835 12905
intro 12906
= 701 3376
imp 12908 89
all 12909
imp 12910 89
= 1344 18
imp 12912 89
all 12913
imp 12914 89
imp 12915 9879
imp 9485 12916
= 1311 18
imp 12918 89
all 12919
imp 12920 89
imp 12921 3637
imp 6877 12922
all 12923
spec 1290 17 2633
spec 12924 1 12925
spec 12917 5 12926
mp 1171 12927 2633
subst 9879 8 13 6096 2633
mp 12911 12928 12929
intro 12930
intro 12931
gen 12932
gen 12933
gen 12934
mp 1296 12907 12935
intro 12936
= 1311 127
imp 12938 89
all 12939
imp 12940 89
+ 1721 1
= 12942 142
imp 12943 89
all 12944
imp 12945 89
spec 102 142 2633
subst 7517 0 17 5804 12947
intro 12948
= 128 0
imp 12950 89
all 12951
imp 12952 89
spec 1195 17 2633
+ 3308 1
+ 0 142
= 12955 12956
imp 12957 89
all 12958
imp 12959 89
+ 0 5
= 5003 12961
imp 12962 89
all 12963
imp 12964 89
= 143 0
imp 12966 89
all 12967
imp 12968 89
imp 12965 12969
+ 856 1
= 12971 18
imp 12972 89
all 12973
imp 12974 89
imp 12975 7658
all 12976
spec 181 17 2633
spec 12977 0 12978
spec 12970 127 12979
= 12942 12956
imp 12981 89
all 12982
imp 12983 89
= 12955 1721
imp 12985 89
all 12986
imp 12987 89
+ 3338 1
= 12989 7758
imp 12990 89
all 12991
imp 12992 89
+ 7758 1
= 12994 5
imp 12995 89
all 12996
imp 12997 89
= 12989 5
imp 12999 89
all 13000
imp 13001 89
imp 12998 13002
imp 12993 13003
+ 0 127
+ 255 500
+ 13006 1
= 13007 17
imp 13008 89
all 13009
imp 13010 89
= 13007 5
imp 13012 89
all 13013
imp 13014 89
imp 123 13015
imp 13011 13016
all 13017
+ 17 127
spec 140 13019 2633
spec 13018 2134 13020
spec 13004 13005 13021
= 13019 2134
= 3308 1
imp 13024 13002
spec 125 13019 2633
spec 13025 2134 13026
= 1 1721
spec 5247 17 5248
refl 2134
law 13030
subst 13028 2134 13019 13029 13031
mp 13023 13027 13032
mp 12988 13022 13033
= 143 12956
imp 13035 89
all 13036
imp 13037 89
= 12994 255
imp 13039 89
all 13040
imp 13041 89
imp 7662 12998
imp 13042 13043
+ 8580 1
= 13045 17
imp 13046 89
all 13047
imp 13048 89
= 13045 5
imp 13050 89
all 13051
imp 13052 89
imp 123 13053
imp 13049 13054
all 13055
spec 140 2134 2633
spec 13056 127 13057
spec 13044 13005 13058
mp 12946 13059 2633
= 127 13005
= 142 1
imp 13062 7662
spec 125 127 2633
spec 13063 13005 13064
= 1 12956
spec 3 127 2633
refl 13005
law 13068
subst 13066 13005 127 13067 13069
mp 13061 13065 13070
mp 13038 13060 13071
mp 12984 13034 13072
mp 12960 12980 13073
mp 12953 12954 13074
mp 1221 12949 13075
intro 13076
= 11073 142
imp 13078 89
all 13079
imp 13080 89
= 12942 1309
imp 13082 89
all 13083
imp 13084 89
= 12994 9519
imp 13086 89
all 13087
imp 13088 89
+ 9519 1
= 13090 5
imp 13091 89
all 13092
imp 13093 89
imp 13094 12998
imp 13089 13095
spec 13056 1344 13057
spec 13096 127 13097
= 2134 1344
= 1721 1
imp 13100 12998
spec 125 2134 2633
spec 13101 1344 13102
= 1 1309
refl 1344
law 13105
subst 13104 1344 2134 2633 13106
mp 13099 13103 13107
mp 13085 13098 13108
= 10864 142
imp 13110 89
all 13111
imp 13112 89
= 11073 5502
imp 13114 89
all 13115
imp 13116 89
* 500 127
= 13090 13118
imp 13119 89
all 13120
imp 13121 89
+ 13118 1
= 13123 5
imp 13124 89
all 13125
imp 13126 89
imp 13127 13094
imp 13122 13128
+ 12082 1
= 13130 17
imp 13131 89
all 13132
imp 13133 89
= 13130 5
imp 13135 89
all 13136
imp 13137 89
imp 123 13138
imp 13134 13139
all 13140
spec 140 1344 2633
spec 13141 1342 13142
spec 13129 127 13143
= 2947 255
imp 13145 89
all 13146
imp 13147 89
= 4943 500
imp 13149 89
all 13150
imp 13151 89
= 13090 3212
imp 13153 89
all 13154
imp 13155 89
imp 123 13156
imp 13152 13157
= 12699 391
imp 13159 89
all 13160
imp 13161 89
+ 12248 1
= 13163 3243
imp 13164 89
all 13165
imp 13166 89
imp 123 13167
imp 13162 13168
all 13169
= 12754 127
imp 13171 89
all 13172
imp 13173 89
+ 12420 1
= 13175 163
imp 13176 89
all 13177
imp 13178 89
imp 123 13179
imp 13174 13180
all 13181
all 13182
spec 172 142 2633
spec 13183 142 13184
spec 13170 1 13185
spec 13158 5 13186
spec 107 142 2633
mp 13148 13187 13188
imp 735 727
spec 221 5 2633
spec 13190 1 13191
mp 215 13192 2633
mp 219 13189 13193
mp 13117 13144 13194
= 1342 127
= 5502 1
imp 13197 13127
spec 125 1342 2633
spec 13198 127 13199
mp 13196 13200 2633
mp 13113 13195 13201
mp 13081 13109 13202
mp 12946 13077 13203
mp 12941 2633 13204
intro 13205
= 2694 142
imp 13207 89
all 13208
imp 13209 89
spec 13208 1 2633
= 10640 1721
+ 1 3212
= 13213 5246
= 3212 142
imp 13214 13215
+ 1 12248
= 13217 13
= 12248 5
imp 13218 13219
all 13220
spec 46 1311 2633
spec 13221 127 13222
spec 13216 142 13223
= 11749 1
+ 13118 3212
= 13226 1
* 500 150
= 13228 1
= 13228 2694
refl 5515
law 13231
subst 13230 25 5 2633 13232
subst 13229 1309 1721 2633 13233
= 1 13228
* 500 128
+ 13118 2694
= 13236 13237
* 391 8
+ 3243 2774
= 13239 13240
all 13241
spec 74 255 2633
spec 13242 17 13243
spec 13238 1 13244
subst 13235 5515 5516 13245 13232
subst 13227 5515 1721 13234 13246
= 11749 13213
= 1 13118
refl 5502
law 13250
subst 13249 5502 142 2633 13251
refl 10640
law 13253
subst 13248 142 5502 13252 13254
subst 13225 5516 1721 13247 13255
mp 13212 13224 13256
mp 12938 13211 13257
intro 13258
mp 13210 2633 13259
intro 13260
gen 13261
mp 122 2633 13262
intro 13263
dne 13264
mp 12941 2633 13265
intro 13266
mp 215 13206 13267
intro 13268
dne 13269
mp 12941 2633 13270
intro 13271
gen 13272
mp 5487 2633 13273
intro 13274
dne 13275
mp 9485 2633 13276
intro 13277
gen 13278
mp 704 2633 13279
intro 13280
dne 13281
intro 13282
intro 13283
gen 13284
gen 13285
gen 13286
mp 1291 12937 13287
intro 13288
mp 1266 2633 2633
intro 13290
intro 13291
mp 1268 2633 13292
intro 13293
dne 13294
mp 731 2633 2633
intro 13296
intro 13297
mp 1265 13295 13298
intro 13299
dne 13300
mp 731 2633 13301
mp 1268 2633 11800
intro 13303
dne 13304
mp 399 2633 13305
imp 606 399
imp 602 13307
all 13308
imp 13309 89
imp 9539 13310
imp 13311 89
imp 13312 89
imp 5447 13313
mp 13312 2633 2633
intro 13315
intro 13316
mp 13314 2633 13317
intro 13318
dne 13319
mp 13309 2633 2633
intro 13321
intro 13322
mp 13311 13320 13323
intro 13324
dne 13325
spec 13308 1 13326
mp 606 13327 2633
mp 399 13328 2633
intro 13329
intro 13330
gen 13331
mp 1272 13306 13332
intro 13333
mp 1275 13302 13334
intro 13335
intro 13336
gen 13337
gen 13338
gen 13339
mp 1282 13289 13340
intro 13341
imp 1235 89
all 13343
imp 13344 89
imp 10860 89
all 13346
imp 13347 89
spec 13346 1 2633
imp 1411 10860
imp 1452 10887
all 13351
imp 10980 10913
all 13353
all 13354
spec 1239 127 2633
spec 13355 17 13356
spec 13352 5 13357
spec 13350 1 13358
mp 1211 13359 2633
mp 1235 13349 13360
intro 13361
mp 13348 2633 13362
intro 13363
gen 13364
mp 1213 2633 13365
intro 13366
dne 13367
mp 13345 2633 13368
intro 13369
gen 13370
mp 1216 11536 13371
intro 13372
dne 13373
mp 1258 2633 13374
intro 13375
= 5 5
imp 206 13377
+ 59 17
= 13379 17
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 201 13384
imp 13385 89
imp 692 13386
imp 13387 89
imp 13378 13388
imp 13389 89
spec 1256 5 2633
intro 4887
mp 13378 2633 13392
mp 13387 13393 11602
intro 13394
mp 13390 13391 13395
intro 13396
mp 1258 2633 13397
intro 13398
mp 207 13376 13399
intro 13400
dne 13401
gen 13402
gen 13403
mp 1260 13342 13404
intro 13405
mp 1223 2633 11635
mp 819 2633 11629
spec 1226 5 2633
mp 1210 2633 10995
intro 13410
dne 13411
mp 1208 13409 13412
intro 13413
mp 1228 13408 13414
intro 13415
intro 13416
mp 1232 13407 13417
intro 13418
intro 13419
gen 13420
gen 13421
gen 13422
gen 13423
mp 1240 13406 13424
intro 13425
spec 746 1 2633
mp 692 13427 2633
imp 10771 89
all 13429
imp 13430 89
imp 10784 89
all 13432
imp 13433 89
subst 1242 5 208 2633 4887
= 7 183
imp 13436 89
all 13437
imp 13438 89
+ 11341 5
= 13440 142
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 89
all 13448
spec 487 1 2633
spec 486 17 13450
+ 3899 1
= 13452 255
imp 13453 89
imp 10418 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
= 7 256
imp 13463 89
all 13464
imp 13465 89
+ 261 1
= 13467 500
imp 13468 89
imp 13466 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
spec 13475 1 2633
imp 280 13442
imp 13479 89
spec 13457 5 2633
mp 280 2633 2633
mp 13441 13482 2633
intro 13483
mp 13480 13481 13484
intro 13485
mp 13459 13478 13486
intro 13487
mp 13477 2633 13488
intro 13489
gen 13490
mp 13443 2633 13491
intro 13492
dne 13493
intro 13494
mp 13444 2633 2633
intro 13496
intro 13497
mp 13446 2633 13498
intro 13499
dne 13500
mp 13444 13495 13501
intro 13502
mp 13439 2633 2633
intro 13504
intro 13505
mp 13446 2633 13506
intro 13507
dne 13508
mp 13439 13503 13509
intro 13510
mp 13447 13511 2633
mp 13462 2633 13512
intro 13513
gen 13514
mp 13449 13451 13515
intro 13516
dne 13517
subst 13434 208 5 13435 13518
mp 13431 2633 13519
intro 13520
gen 13521
mp 211 13428 13522
intro 13523
dne 13524
intro 13525
gen 13526
gen 13527
mp 1220 13426 13528
intro 13529
mp 102 2633 10053
spec 92 1 2633
mp 92 2633 13532
intro 2633
intro 13534
gen 13535
mp 1199 13533 13536
intro 13537
mp 1202 13531 13538
intro 13539
gen 13540
mp 1206 13530 13541
intro 13542
spec 229 1 2633
spec 228 0 13544
mp 1194 13545 2633
mp 112 13546 7680
intro 13547
gen 13548
mp 1196 13543 13549
intro 13550
intro 9761
intro 13552
gen 13553
intro 13554
gen 13555
gen 13556
mp 1191 13551 13557
intro 13558
imp 3637 1167
imp 11748 13560
spec 1175 1 2633
spec 1174 127 13562
spec 13561 17 13563
mp 606 13564 2633
mp 1369 13565 2633
mp 399 5465 13566
mp 731 13567 2633
intro 13568
intro 13569
gen 13570
intro 13571
intro 13572
gen 13573
gen 13574
gen 13575
mp 1186 13559 13576
intro 13577
= 10229 17
spec 12939 59 2633
* 255 69
= 13581 1
* 5502 5
= 13583 1
= 13583 64
refl 9981
law 13586
subst 13585 1342 127 2633 13587
subst 13584 701 17 2633 13588
= 1 13583
* 255 70
= 9936 13591
* 3212 1
* 500 59
= 13593 13594
all 13595
spec 86 142 2633
spec 13596 5 13597
spec 13592 1 13598
subst 13590 9981 10229 13599 13587
subst 13582 9981 17 13589 13600
mp 13579 13580 13601
intro 13602
mp 12941 2633 13603
intro 13604
gen 13605
mp 704 2633 13606
intro 13607
dne 13608
mp 9485 2633 13609
intro 13610
gen 13611
mp 704 2633 13612
intro 13613
dne 13614
intro 13615
intro 13616
gen 13617
gen 13618
gen 13619
mp 1176 13578 13620
intro 13621
= 7492 1125
imp 13623 89
all 13624
imp 13625 89
+ 1130 253
= 17 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13626 13632
imp 13633 89
imp 13634 89
imp 1122 13635
imp 13636 89
imp 13637 89
imp 386 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 1972 1958
imp 13647 89
imp 13648 89
imp 386 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 2073 119
imp 13657 13658
= 254 4782
imp 13660 89
all 13661
imp 13662 89
+ 4787 142
= 17 13664
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 13663 13669
imp 13670 89
imp 13671 89
imp 5892 13672
imp 13673 89
imp 13674 89
imp 386 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 5903 119
imp 13683 13684
all 13685
imp 7356 638
imp 13687 89
imp 13688 89
imp 386 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 7367 119
imp 13697 13698
all 13699
all 13700
spec 654 127 2633
spec 13701 183 13702
spec 13686 1 13703
spec 13659 6 13704
mp 1150 13705 2633
imp 659 4734
all 13707
= 1080 1944
imp 13709 89
all 13710
imp 13711 89
+ 1949 276
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 89
imp 1972 13721
imp 13722 89
imp 13723 89
imp 386 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13708 13732
imp 6251 13733
imp 505 2796
all 13735
all 13736
imp 13737 1093
imp 13738 89
imp 13739 89
imp 386 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 403 13748
imp 4233 13749
all 13750
spec 1108 127 2633
spec 13751 17 13752
spec 13734 5 13753
mp 649 13754 2633
mp 609 13755 2633
mp 13646 13706 13756
intro 13757
mp 1152 2633 13758
imp 1122 4694
imp 13760 89
imp 13761 89
imp 386 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
spec 13659 5 13704
mp 1150 13771 2633
imp 13708 89
imp 13773 2073
imp 6251 13774
imp 13737 539
imp 13776 89
imp 13777 89
imp 386 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 423 13786
imp 4233 13787
all 13788
spec 1077 127 2633
spec 13789 17 13790
spec 13775 5 13791
mp 649 13792 2633
mp 611 13793 2633
mp 13770 13772 13794
intro 13795
mp 1154 13759 13796
intro 13797
intro 13798
intro 13799
gen 13800
gen 13801
gen 13802
gen 13803
mp 1163 13622 13804
intro 13805
imp 550 89
all 13807
imp 13808 89
imp 1112 13809
all 13810
imp 468 89
all 13812
imp 13813 89
ind 1112
spec 13812 0 2633
spec 683 1 2633
mp 683 13816 13817
intro 13818
mp 13814 13815 13819
imp 1150 89
all 13821
imp 13822 89
spec 13821 1 2633
imp 611 1150
imp 598 13825
imp 505 1888
all 13827
all 13828
imp 13829 539
imp 13830 89
imp 13831 89
imp 386 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 663 13840
imp 4177 13841
all 13842
spec 1077 17 2633
spec 13843 5 13844
spec 13826 1 13845
mp 1070 13846 2633
mp 1073 13847 2633
mp 550 13824 13848
intro 13849
mp 13823 2633 13850
intro 13851
spec 13821 208 2633
= 1080 1125
imp 13854 89
all 13855
imp 13856 89
+ 1130 276
= 17 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13857 13863
imp 13864 89
imp 13865 89
imp 1122 13866
imp 13867 89
imp 13868 89
imp 386 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 609 13877
imp 598 13878
imp 13829 1093
imp 13880 89
imp 13881 89
imp 386 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 661 13890
imp 4177 13891
all 13892
spec 1108 17 2633
spec 13893 5 13894
spec 13879 1 13895
mp 1070 13896 2633
mp 1072 13897 2633
mp 1104 13853 13898
intro 13899
mp 13823 2633 13900
intro 13901
mp 1073 13852 13902
intro 13903
dne 13904
mp 13823 2633 13905
intro 13906
gen 13907
mp 1111 2633 13908
intro 13909
dne 13910
intro 13911
gen 13912
mp 13811 13820 13913
gen 13914
mp 1114 13806 13915
intro 13916
+ 1123 1
= 13918 1944
imp 13919 89
all 13920
imp 13921 89
+ 1949 256
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13922 13928
imp 13929 89
imp 13930 89
imp 1972 13931
imp 13932 89
imp 13933 89
imp 386 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
= 7 781
imp 13943 89
all 13944
imp 13945 89
* 1 781
+ 13947 5
= 500 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13946 13953
imp 13954 89
imp 13955 322
imp 1938 13956
all 13957
all 13958
imp 13959 89
imp 13930 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 903 322
imp 4776 13968
all 13969
all 13970
imp 13971 89
imp 4795 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
= 555 991
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 989 13985
imp 13986 89
imp 13987 322
imp 983 13988
all 13989
all 13990
imp 13991 89
imp 979 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
all 14000
all 14001
spec 1014 5 2633
spec 14002 1 14003
spec 1012 276 14004
spec 13980 183 14005
+ 1942 1
= 14007 4782
imp 14008 89
all 14009
imp 14010 89
+ 4787 501
= 17 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14011 14017
imp 14018 89
imp 14019 89
imp 5892 14020
imp 14021 89
imp 14022 89
imp 386 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
+ 4780 1
= 14032 7825
imp 14033 89
all 14034
imp 14035 89
+ 7830 1115
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 7822 14045
imp 14046 89
imp 14047 89
imp 386 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 8169 13930
= 2424 1944
imp 14058 89
all 14059
imp 14060 89
+ 1949 255
= 17 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14061 14067
imp 14068 89
imp 8170 14069
imp 14070 89
imp 14057 14071
imp 14072 89
= 127 379
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 377 14078
imp 14079 89
= 255 315
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 313 14085
imp 14086 89
= 255 414
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 412 14092
imp 14093 89
imp 2789 14094
= 255 428
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 427 14100
imp 14101 89
imp 2791 14102
imp 14103 89
imp 14095 14104
imp 14105 89
imp 14087 14106
imp 4776 14107
all 14108
all 14109
= 127 14012
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14011 14115
imp 14116 89
imp 14117 89
imp 14110 14118
imp 14119 89
imp 14120 89
imp 14080 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
spec 14054 5 2633
spec 14124 1 2633
s 3131
= 371 14129
imp 14130 89
all 14131
imp 14132 89
* 1 14129
+ 14134 0
= 142 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 14133 14140
imp 14141 89
= 371 501
imp 14143 89
all 14144
imp 14145 89
= 371 1115
imp 14147 89
all 14148
imp 14149 89
* 51 142
s 14151
= 7 14152
imp 14153 89
all 14154
imp 14155 89
* 1 14152
+ 14157 5
= 255 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14156 14163
imp 14164 89
s 3129
= 7 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 5
= 127 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
imp 14165 14179
imp 14150 14180
spec 13958 0 2633
spec 14181 0 14182
spec 475 255 2633
mp 14146 14183 14184
mp 14142 14185 2633
mp 386 2633 14186
= 5 391
imp 14188 89
* 406 255
s 14190
= 405 14191
imp 14192 89
all 14193
imp 14194 89
* 1 14191
+ 14196 6
= 500 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14195 14202
imp 14203 89
= 7464 1934
imp 14205 89
all 14206
imp 14207 89
= 1080 4772
imp 14209 89
all 14210
imp 14211 89
* 1079 500
s 14213
= 7 14214
imp 14215 89
all 14216
imp 14217 89
* 1 14214
+ 14219 5
= 391 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14218 14225
imp 14226 89
* 1079 142
s 14228
= 7 14229
imp 14230 89
all 14231
imp 14232 89
* 1 14229
+ 14234 5
= 255 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14233 14240
imp 14241 89
imp 14227 14242
imp 14212 14243
imp 998 13955
imp 7819 14245
all 14246
spec 14247 6 2633
spec 14244 208 14248
= 1080 6
imp 14250 89
all 14251
imp 14252 89
imp 7608 14253
spec 190 6 2633
spec 14254 391 14255
mp 1830 14256 2633
mp 14208 14249 14257
imp 1881 14204
= 7 14191
imp 14260 89
all 14261
imp 14262 89
+ 14196 5
= 500 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
imp 1883 14271
imp 14272 89
imp 14259 14273
* 276 500
s 14275
= 7 14276
imp 14277 89
all 14278
imp 14279 89
* 1 14276
+ 14281 5
= 391 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14280 14287
imp 14288 89
imp 2787 607
all 14290
= 405 14214
imp 14292 89
all 14293
imp 14294 89
+ 14219 6
= 391 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 14291 14303
imp 14291 89
imp 14305 14227
imp 14306 89
imp 14304 14307
imp 14308 89
imp 14289 14309
imp 11132 14310
* 406 391
s 14312
= 405 14313
imp 14314 89
all 14315
imp 14316 89
* 1 14313
+ 14318 6
= 506 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14317 14324
imp 14325 89
imp 4750 14326
= 7 14313
imp 14328 89
all 14329
imp 14330 89
+ 14318 5
= 506 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14331 14337
imp 14338 89
imp 4752 14339
imp 14340 89
imp 14327 14341
imp 14342 89
imp 998 14343
imp 2783 14344
all 14345
spec 14346 5 2633
spec 14311 1 14347
mp 1830 14348 2633
all 14247
imp 7982 1031
all 14351
all 14352
= 444 4772
imp 14354 89
all 14355
imp 14356 89
imp 363 14289
imp 14357 14358
imp 14353 14359
s 2516
= 184 14361
imp 14362 89
all 14363
imp 14364 89
* 183 555
s 14366
= 7 14367
imp 14368 89
all 14369
imp 14370 89
* 1 14367
+ 14372 5
= 1671 14373
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 14371 14378
imp 14379 89
imp 14380 998
imp 14365 14381
all 14382
all 14383
imp 13955 998
imp 7819 14385
imp 14384 14386
all 14387
* 183 1671
s 14389
= 7 14390
imp 14391 89
all 14392
imp 14393 89
* 1 14390
+ 14395 5
= 1831 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14394 14401
imp 14402 89
imp 14403 1030
imp 888 14404
all 14405
all 14406
imp 903 1030
imp 1038 14408
imp 14407 14409
all 14410
all 14411
* 183 1831
s 14413
= 7 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 5
= 2516 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
= 1671 896
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 894 14432
imp 14433 89
imp 14427 14434
imp 888 14435
all 14436
all 14437
= 506 944
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 942 14443
imp 14444 89
imp 14445 14380
imp 1038 14446
imp 14438 14447
all 14448
all 14449
all 14450
* 183 2516
s 14452
= 7 14453
imp 14454 89
all 14455
imp 14456 89
* 1 14453
+ 14458 5
= 2589 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14457 14464
imp 14465 89
imp 14466 903
imp 888 14467
all 14468
all 14469
imp 1045 14403
imp 1038 14471
imp 14470 14472
all 14473
all 14474
all 14475
all 14476
= 6390 1023
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 1021 14482
imp 14483 89
imp 14484 903
imp 888 14485
all 14486
all 14487
= 2516 896
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 894 14493
imp 14494 89
imp 1045 14495
imp 1038 14496
imp 14488 14497
all 14498
all 14499
all 14500
all 14501
all 14502
spec 1054 255 2633
spec 14503 142 14504
spec 14477 127 14505
spec 14451 17 14506
spec 14412 1115 14507
spec 14388 5 14508
spec 14360 1 14509
mp 14350 14510 2633
mp 1938 14511 2633
mp 322 14512 2633
mp 13955 14349 14513
mp 14259 2633 2633
intro 14515
intro 14516
mp 14274 14514 14517
intro 14518
dne 14519
mp 1881 14520 2633
mp 14204 14258 14521
intro 14522
mp 1882 2633 14523
spec 14244 1 14248
mp 14208 14525 14257
mp 14272 2633 2633
intro 14527
intro 14528
mp 14274 14514 14529
intro 14530
dne 14531
mp 1883 14532 2633
mp 14271 14526 14533
intro 14534
mp 1884 14524 14535
intro 14536
intro 14537
= 25 506
imp 14539 89
all 14540
imp 14541 89
imp 1455 7608
imp 136 14543
spec 225 5 2633
spec 14544 391 14545
= 444 6
imp 14547 89
all 14548
imp 14549 89
imp 14550 136
spec 715 5 2633
spec 14551 391 14552
mp 1938 14553 2633
mp 14542 14546 14554
mp 14189 14555 2633
mp 1830 14538 14556
mp 1887 2633 14557
intro 14558
imp 2787 1177
all 14560
* 404 142
s 14562
= 7464 14563
imp 14564 89
all 14565
imp 14566 89
* 1 14563
+ 14568 183
= 255 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14567 14574
imp 14575 89
imp 14561 14576
imp 14561 89
= 184 14563
imp 14579 89
all 14580
imp 14581 89
+ 14568 17
= 255 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14582 14588
imp 14589 89
imp 14578 14590
imp 14591 89
imp 14577 14592
imp 14593 89
subst 1242 5 391 2633 4887
imp 1879 400
imp 2787 14596
all 14597
* 7986 142
s 14599
= 405 14600
imp 14601 89
all 14602
imp 14603 89
* 1 14600
+ 14605 6
= 255 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14604 14611
imp 14612 89
imp 14598 14613
imp 14598 89
= 7 14600
imp 14616 89
all 14617
imp 14618 89
+ 14605 5
= 255 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14619 14625
imp 14626 89
imp 14615 14627
imp 14628 89
imp 14614 14629
imp 14630 89
* 1934 127
s 14632
= 7 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 5
= 142 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
= 11411 14633
imp 14647 89
all 14648
imp 14649 89
+ 14638 391
= 142 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
+ 1934 1
* 4772 142
s 14660
= 14659 14661
imp 14662 89
all 14663
imp 14664 89
* 1 14661
+ 14666 506
= 255 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14665 14672
imp 14673 89
= 7 14661
imp 14675 89
all 14676
imp 14677 89
+ 14666 5
= 255 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14678 14684
imp 14685 89
imp 14686 11442
imp 14674 14687
* 7815 255
s 14689
= 184 14690
imp 14691 89
all 14692
imp 14693 89
* 1 14690
+ 14695 17
= 500 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
= 7 14690
imp 14704 89
all 14705
imp 14706 89
+ 14695 5
= 500 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14707 14713
imp 14714 89
imp 14715 119
imp 14703 14716
all 14717
= 184 14276
imp 14719 89
all 14720
imp 14721 89
+ 14281 17
= 391 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14289 119
imp 14730 14731
all 14732
all 14733
= 506 344
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 342 14739
imp 14740 89
= 506 356
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 355 14746
imp 14747 89
imp 14748 119
imp 14741 14749
all 14750
all 14751
all 14752
spec 369 127 2633
spec 14753 17 14754
spec 14734 391 14755
spec 14718 500 14756
spec 14688 1 14757
* 1934 255
s 14759
= 11411 14760
imp 14761 89
all 14762
imp 14763 89
* 1 14760
+ 14765 391
= 500 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 14764 14771
imp 14772 89
= 14659 1934
imp 14774 89
all 14775
imp 14776 89
+ 4772 1
= 14778 4772
imp 14779 89
all 14780
imp 14781 89
* 4772 500
s 14783
= 7 14784
imp 14785 89
all 14786
imp 14787 89
* 1 14784
+ 14789 5
= 391 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14788 14795
imp 14796 89
imp 14797 14686
imp 14782 14798
spec 14247 391 2633
spec 14799 500 14800
spec 107 1115 2633
mp 14777 14801 14802
mp 14773 14803 2633
mp 14658 14758 14804
= 184 821
imp 14806 89
all 14807
imp 14808 89
* 1 821
+ 14810 17
= 255 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14809 14816
imp 14817 89
subst 14818 5 391 2633 2633
mp 14646 14805 14819
subst 14631 500 1 14820 2633
subst 14594 391 5 14595 14821
mp 1887 2633 14822
intro 14823
mp 14189 14559 14824
intro 14825
dne 14826
intro 14827
intro 14828
gen 14829
gen 14830
mp 1972 2633 14831
mp 13930 14832 2633
intro 14833
mp 13933 14187 14834
intro 14835
mp 13936 14128 14836
intro 14837
mp 14126 14127 14838
intro 14839
intro 14840
mp 14057 2633 13534
mp 8169 2633 2633
intro 14843
dne 14844
intro 14845
mp 14070 14842 14846
intro 14847
mp 14073 14841 14848
intro 14849
mp 13959 2633 2633
intro 14851
intro 14852
mp 13961 2633 14853
intro 14854
dne 14855
mp 13959 14850 14856
intro 14857
mp 13930 2633 2633
intro 14859
intro 14860
mp 13961 2633 14861
intro 14862
dne 14863
mp 13930 14858 14864
intro 14865
mp 13962 14866 2633
mp 14056 2633 14867
intro 14868
gen 14869
mp 13964 2633 14870
intro 14871
dne 14872
mp 14031 2633 14873
intro 14874
gen 14875
mp 13967 14006 14876
intro 14877
dne 14878
intro 14879
mp 979 2633 2633
intro 14881
intro 14882
mp 1060 2633 14883
intro 14884
dne 14885
mp 979 14880 14886
intro 14887
mp 1058 2633 2633
intro 14889
intro 14890
mp 1060 2633 14891
intro 14892
dne 14893
mp 1058 14888 14894
intro 14895
mp 1061 2633 2633
intro 14897
intro 14898
mp 1063 2633 14899
intro 14900
dne 14901
mp 1061 14896 14902
intro 14903
mp 386 2633 2633
intro 14905
intro 14906
mp 1063 2633 14907
intro 14908
dne 14909
mp 386 14904 14910
intro 14911
mp 1064 14912 2633
mp 13942 2633 14913
intro 14914
gen 14915
mp 1066 2633 14916
intro 14917
dne 14918
mp 13646 2633 14919
intro 14920
gen 14921
mp 1069 2633 14922
intro 14923
dne 14924
intro 14925
intro 14926
gen 14927
gen 14928
gen 14929
mp 1109 13917 14930
intro 14931
imp 14069 89
imp 1972 14933
imp 14934 89
imp 14935 89
imp 386 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14069 13960
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
spec 13980 17 14005
= 2456 4782
imp 14953 89
all 14954
imp 14955 89
+ 4787 500
= 17 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14956 14962
imp 14963 89
imp 14964 89
imp 5892 14965
imp 14966 89
imp 14967 89
imp 386 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
= 11411 7825
imp 14977 89
all 14978
imp 14979 89
+ 7830 391
= 17 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14980 14986
imp 14987 89
imp 14988 89
imp 7822 14989
imp 14990 89
imp 14991 89
imp 386 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
= 127 14957
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14956 15005
imp 15006 89
imp 15007 89
imp 14110 15008
imp 15009 89
imp 15010 89
imp 14080 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
spec 14998 5 2633
spec 15014 1 2633
mp 14069 14832 2633
intro 15019
mp 14935 14187 15020
intro 15021
mp 14938 15018 15022
intro 15023
mp 15016 15017 15024
intro 15025
intro 15026
mp 14057 2633 14846
mp 14070 15028 13534
intro 15029
mp 14073 15027 15030
intro 15031
mp 14945 2633 14853
intro 15033
dne 15034
mp 13959 15032 15035
intro 15036
mp 14069 2633 2633
intro 15038
intro 15039
mp 14945 2633 15040
intro 15041
dne 15042
mp 14069 15037 15043
intro 15044
mp 14946 15045 2633
mp 15000 2633 15046
intro 15047
gen 15048
mp 14948 2633 15049
intro 15050
dne 15051
mp 14976 2633 15052
intro 15053
gen 15054
mp 14951 14952 15055
intro 15056
dne 15057
intro 15058
mp 979 15059 14886
intro 15060
mp 1058 15061 14894
intro 15062
mp 1061 15063 14902
intro 15064
mp 386 15065 14910
intro 15066
mp 1064 15067 2633
mp 14944 2633 15068
intro 15069
gen 15070
mp 1066 2633 15071
intro 15072
dne 15073
mp 13770 2633 15074
intro 15075
gen 15076
mp 1069 2633 15077
intro 15078
dne 15079
intro 15080
intro 15081
gen 15082
gen 15083
gen 15084
mp 1078 14932 15085
intro 15086
* 276 391
s 15088
= 7 15089
imp 15090 89
all 15091
imp 15092 89
* 1 15089
+ 15094 5
= 506 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15093 15100
imp 15101 89
imp 15102 89
all 15103
imp 1030 89
all 15105
imp 15106 89
= 1671 315
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 313 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
all 15117
spec 498 500 2633
spec 15118 255 15119
spec 15107 5 15120
= 184 15089
imp 15122 89
all 15123
imp 15124 89
+ 15094 17
= 506 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 15125 15131
imp 15132 89
* 253 506
s 15134
= 7 15135
imp 15136 89
all 15137
imp 15138 89
* 1 15135
+ 15140 5
= 555 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15139 15146
imp 15147 89
= 184 784
imp 15149 89
all 15150
imp 15151 89
* 1 784
+ 15153 17
= 500 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
= 7 784
imp 15162 89
all 15163
imp 15164 89
+ 15153 5
= 500 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15165 15171
imp 15172 89
* 253 500
s 15174
= 184 15175
imp 15176 89
all 15177
imp 15178 89
* 1 15175
+ 15180 17
= 391 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 15179 15186
imp 15187 89
= 7 15175
imp 15189 89
all 15190
imp 15191 89
+ 15180 5
= 391 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15192 15198
imp 15199 89
imp 15200 119
imp 15188 15201
s 3816
= 184 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 17
= 506 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
= 7 15203
imp 15217 89
all 15218
imp 15219 89
+ 15208 5
= 506 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15220 15226
imp 15227 89
imp 15228 119
imp 15216 15229
all 15230
* 276 506
s 15232
= 184 15233
imp 15234 89
all 15235
imp 15236 89
* 1 15233
+ 15238 17
= 555 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 15237 15244
imp 15245 89
= 7 15233
imp 15247 89
all 15248
imp 15249 89
+ 15238 5
= 555 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15250 15256
imp 15257 89
imp 15258 119
imp 15246 15259
all 15260
all 15261
= 1671 344
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 342 15267
imp 15268 89
= 1671 356
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 355 15274
imp 15275 89
imp 15276 119
imp 15269 15277
all 15278
all 15279
all 15280
spec 369 255 2633
spec 15281 142 15282
spec 15262 17 15283
spec 15231 1 15284
spec 15202 5 15285
= 444 142
imp 15287 89
all 15288
imp 15289 89
= 254 255
imp 15291 89
all 15292
imp 15293 89
imp 15148 15200
imp 15294 15295
imp 983 14381
all 15297
spec 15298 17 2633
spec 15296 1 15299
mp 15290 15300 2633
mp 15102 15301 2633
mp 15173 15286 15302
mp 15161 15303 2633
subst 15148 1 5 15304 2633
mp 15133 2633 15305
intro 15306
gen 15307
mp 15104 15121 15308
intro 15309
dne 15310
intro 15311
intro 15312
intro 15313
gen 15314
gen 15315
gen 15316
gen 15317
gen 15318
gen 15319
gen 15320
mp 1055 15087 15321
intro 15322
imp 772 731
imp 692 15324
all 15325
+ 255 17
+ 15327 1
= 15328 5
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15326 15333
imp 15334 89
imp 15335 89
imp 692 15336
imp 15337 89
imp 15338 89
all 15339
+ 4186 1
= 15341 5
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 734 15346
imp 15347 89
imp 15348 89
imp 692 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
spec 744 128 2633
spec 15354 5 15355
imp 1030 322
imp 554 15357
all 15358
all 15359
imp 15360 89
imp 637 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 998 951
imp 983 15370
all 15371
all 15372
imp 15373 89
all 15374
= 8 255
imp 15376 89
all 15377
imp 15378 89
imp 15379 731
imp 692 15380
all 15381
imp 1030 951
imp 554 15383
all 15384
all 15385
imp 15386 89
all 15387
imp 15388 89
imp 7485 15389
imp 15382 15390
imp 692 15391
= 12699 5
imp 15393 89
all 15394
imp 15395 89
imp 14380 951
imp 888 15397
all 15398
all 15399
imp 15400 89
all 15401
imp 15402 89
imp 15396 15403
imp 734 15404
imp 692 15405
all 15406
= 12754 5
imp 15408 89
all 15409
imp 15410 89
= 1831 896
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 894 15416
imp 15417 89
imp 15418 951
imp 888 15419
all 15420
all 15421
imp 15422 89
all 15423
imp 15424 89
imp 15411 15425
imp 734 15426
imp 692 15427
all 15428
all 15429
spec 964 142 2633
spec 15430 127 15431
spec 15407 17 15432
spec 15392 1 15433
mp 692 15434 2633
mp 15326 15435 2633
= 2947 15327
imp 15437 89
all 15438
imp 15439 89
= 4943 4186
imp 15441 89
all 15442
imp 15443 89
imp 15345 7485
imp 15444 15445
= 12699 17
imp 15447 89
all 15448
imp 15449 89
imp 123 15396
imp 15450 15451
all 15452
spec 140 142 2633
spec 15453 5002 15454
spec 15446 1 15455
= 5002 5002
spec 15438 5 2633
refl 5002
law 15459
mp 15457 15458 15460
intro 15461
mp 15440 15456 15462
mp 15332 15463 2633
mp 7662 15436 15464
imp 14380 322
imp 1830 15466
all 15467
all 15468
imp 15469 89
imp 3169 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
* 256 127
s 15479
= 254 15480
imp 15481 89
all 15482
imp 15483 89
* 1 15480
+ 15485 142
= 5 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15484 15491
imp 15492 89
= 142 13948
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 13946 15498
imp 15499 89
= 127 13948
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 13946 15505
imp 15506 89
imp 15500 15507
imp 554 15508
all 15509
all 15510
imp 15511 89
imp 15493 15512
imp 15513 89
imp 15514 89
all 15515
imp 15379 399
imp 692 15517
all 15518
imp 11317 606
imp 692 15520
all 15521
* 501 142
s 15523
= 184 15524
imp 15525 89
all 15526
imp 15527 89
* 1 15524
+ 15529 17
= 5 15530
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 15528 15535
imp 15536 89
= 255 896
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 894 15542
imp 15543 89
imp 15544 910
imp 1830 15545
all 15546
all 15547
imp 15548 89
imp 15537 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 727 15554
imp 15522 15555
imp 874 15556
imp 727 602
imp 692 15558
all 15559
= 5 15154
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15152 15565
imp 15566 89
= 500 991
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 989 15572
imp 15573 89
= 127 991
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 989 15579
imp 15580 89
imp 15574 15581
imp 888 15582
all 15583
all 15584
imp 15585 89
imp 15567 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 772 15591
imp 15560 15592
imp 768 15593
all 15594
spec 926 1 2633
spec 925 5 15596
spec 15595 127 15597
spec 15557 17 15598
mp 688 15599 2633
mp 15519 15600 2633
= 15341 17
imp 15602 89
all 15603
imp 15604 89
= 128 4186
imp 15606 89
all 15607
imp 15608 89
= 143 4189
imp 15610 89
all 15611
imp 15612 89
+ 4189 1
= 15614 5
imp 15615 89
all 15616
imp 15617 89
imp 15618 936
imp 15613 15619
spec 7665 15327 7666
spec 15620 5 15621
+ 17 255
= 15623 15327
spec 15607 255 2633
spec 3126 255 3127
mp 15624 15625 15626
intro 15627
mp 15609 15622 15628
mp 15605 15629 2633
mp 132 15601 15630
imp 14403 322
imp 2703 15632
all 15633
all 15634
imp 15635 89
imp 3193 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
spec 15642 1 2633
imp 1030 15507
imp 554 15646
all 15647
all 15648
imp 15649 89
imp 15493 15650
imp 15651 89
spec 15473 17 2633
mp 15493 2633 2633
= 255 14282
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 14280 15659
imp 15660 89
= 142 14282
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 14280 15666
imp 15667 89
imp 15661 15668
imp 11107 15669
= 255 991
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 989 15675
imp 15676 89
imp 15574 15677
imp 2703 15678
all 15679
spec 15680 5 2633
spec 15670 1 15681
mp 554 15682 2633
* 276 555
s 15684
= 7 15685
imp 15686 89
all 15687
imp 15688 89
* 1 15685
+ 15690 5
= 1671 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15689 15696
imp 15697 89
imp 15698 15661
imp 11107 15699
imp 14403 15574
imp 2703 15701
all 15702
spec 15703 5 2633
spec 15700 1 15704
mp 554 15705 2633
mp 1030 15706 2633
mp 15500 15683 15707
intro 15708
intro 15709
gen 15710
gen 15711
mp 15649 15654 15712
intro 15713
mp 15652 15653 15714
intro 15715
mp 15475 15645 15716
intro 15717
intro 15718
mp 15511 2633 2633
intro 15720
intro 15721
mp 15513 2633 15722
intro 15723
dne 15724
mp 15511 15719 15725
intro 15726
intro 15654
intro 15728
mp 15513 2633 15729
intro 15730
dne 15731
mp 15493 15727 15732
intro 15733
mp 15514 15734 2633
mp 15644 2633 15735
intro 15736
gen 15737
mp 15516 15631 15738
intro 15739
dne 15740
mp 15478 2633 15741
intro 15742
gen 15743
mp 15375 15465 15744
intro 15745
dne 15746
intro 15747
mp 15332 2633 2633
intro 15749
intro 15750
mp 15334 2633 15751
intro 15752
dne 15753
mp 15332 15748 15754
intro 15755
mp 15326 2633 2633
intro 15757
intro 15758
mp 15334 2633 15759
intro 15760
dne 15761
mp 15326 15756 15762
intro 15763
mp 15335 2633 2633
intro 15765
intro 15766
mp 15337 2633 15767
intro 15768
dne 15769
mp 15335 15764 15770
intro 15771
mp 692 2633 2633
intro 15773
intro 15774
mp 15337 2633 15775
intro 15776
dne 15777
mp 692 15772 15778
intro 15779
mp 15338 15780 2633
mp 15369 2633 15781
intro 15782
gen 15783
mp 15340 15356 15784
intro 15785
dne 15786
gen 15787
gen 15788
gen 15789
gen 15790
mp 1015 15323 15791
intro 15792
imp 998 15507
imp 1497 15794
all 15795
all 15796
imp 15797 89
all 15798
imp 15799 89
imp 727 15800
all 15801
spec 15801 5 2633
mp 10299 15803 10325
intro 15804
= 184 253
imp 15806 89
all 15807
imp 15808 89
imp 15809 15794
all 15810
all 15811
imp 15812 89
all 15813
imp 15814 89
imp 819 15815
imp 15801 15816
all 15817
= 2 17
imp 15819 89
all 15820
imp 15821 89
imp 390 952
all 15823
all 15824
imp 15825 89
all 15826
imp 15827 89
imp 15822 15828
ind 15801
= 0 315
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 313 15835
imp 15836 89
imp 13955 15837
imp 390 15838
all 15839
all 15840
spec 15826 0 2633
= 184 17
imp 15843 89
all 15844
imp 15845 89
spec 196 5 2633
= 444 0
imp 15848 89
all 15849
imp 15850 89
imp 112 7608
imp 15851 15852
= 254 17
imp 15854 89
all 15855
imp 15856 89
imp 123 11270
imp 15857 15858
all 15859
spec 140 6 2633
spec 15860 0 15861
spec 15853 5 15862
mp 390 15863 2633
spec 112 5 2633
mp 15822 15864 15865
mp 15846 15847 15866
intro 15867
dne 15868
intro 15869
intro 15870
gen 15871
gen 15872
mp 15841 15842 15873
intro 15874
intro 15875
mp 15829 15830 15876
mp 727 2633 2633
= 184 256
imp 15879 89
all 15880
imp 15881 89
imp 1030 910
imp 15882 15883
all 15884
all 15885
imp 15886 89
all 15887
imp 15888 89
imp 14289 89
all 15890
imp 998 89
all 15892
imp 15893 89
= 555 315
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 313 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
all 15904
spec 498 255 2633
spec 15905 142 15906
spec 15894 5 15907
imp 14380 15581
imp 505 15909
all 15910
all 15911
imp 15912 89
all 15913
imp 15914 89
= 184 3960
imp 15916 89
all 15917
imp 15918 89
* 1 3960
+ 15920 17
= 5 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15919 15926
imp 15927 89
imp 15677 15581
imp 983 15929
all 15930
all 15931
imp 15932 89
imp 15928 15933
imp 15934 89
imp 15935 89
all 15936
imp 15379 659
imp 692 15938
all 15939
* 256 500
s 15941
= 184 15942
imp 15943 89
all 15944
imp 15945 89
* 1 15942
+ 15947 17
= 5 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15946 15953
imp 15954 89
= 500 1023
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 1021 15960
imp 15961 89
= 127 1023
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 1021 15967
imp 15968 89
imp 15962 15969
imp 554 15970
all 15971
all 15972
imp 15973 89
imp 15955 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15379 15979
imp 15940 15980
imp 2944 15981
imp 727 395
imp 692 15983
all 15984
= 5 15126
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15125 15990
imp 15991 89
= 391 14373
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 14371 15997
imp 15998 89
= 127 14373
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 14371 16004
imp 16005 89
imp 15999 16006
imp 888 16007
all 16008
all 16009
imp 16010 89
imp 15992 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 11317 16016
imp 15985 16017
imp 10500 16018
all 16019
= 506 896
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 894 16025
imp 16026 89
imp 16027 910
imp 888 16028
all 16029
all 16030
imp 16031 89
imp 884 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 727 16037
imp 877 16038
imp 874 16039
all 16040
all 16041
spec 926 5 2633
spec 16042 127 16043
spec 16020 17 16044
spec 15982 1 16045
mp 768 16046 2633
= 8 391
imp 16048 89
all 16049
imp 16050 89
imp 16051 659
imp 692 16052
spec 16053 1 2633
mp 692 16054 2633
= 143 500
imp 16056 89
all 16057
imp 16058 89
imp 7662 123
imp 10405 16060
spec 140 1 2633
spec 139 127 16062
spec 16061 255 16063
mp 772 16064 2633
mp 16059 16065 2633
mp 11317 16055 16066
intro 16067
intro 16068
gen 16069
mp 775 16047 16070
= 12699 142
imp 16072 89
all 16073
imp 16074 89
imp 15411 123
imp 14542 16076
spec 139 500 16062
spec 16077 127 16078
* 253 391
s 16080
= 7 16081
imp 16082 89
all 16083
imp 16084 89
* 1 16081
+ 16086 5
= 506 16087
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 16085 16092
imp 16093 89
= 8 506
imp 16095 89
all 16096
imp 16097 89
imp 16094 16098
= 8 555
imp 16100 89
all 16101
imp 16102 89
imp 1030 16103
all 16104
= 8 1671
imp 16106 89
all 16107
imp 16108 89
imp 15114 16109
all 16110
all 16111
spec 931 500 2633
spec 16112 255 16113
spec 16105 17 16114
spec 16099 1 16115
mp 14289 16116 2633
mp 16051 16079 16117
mp 16075 16118 2633
mp 772 16071 16119
imp 14403 15969
imp 1119 16121
all 16122
all 16123
imp 16124 89
all 16125
imp 16126 89
spec 16125 1 2633
= 5 255
imp 16129 89
= 444 391
imp 16131 89
all 16132
imp 16133 89
= 500 15251
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 15250 16139
imp 16140 89
= 142 15251
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 15250 16146
imp 16147 89
imp 16141 16148
imp 16134 16149
= 255 14373
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 14371 16155
imp 16156 89
imp 15999 16157
imp 1830 16158
all 16159
spec 16160 5 2633
spec 16150 1 16161
mp 983 16162 2633
* 276 1671
s 16164
= 7 16165
imp 16166 89
all 16167
imp 16168 89
* 1 16165
+ 16170 5
= 1831 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16169 16176
imp 16177 89
imp 16178 16141
imp 16134 16179
imp 14427 15999
imp 1830 16181
all 16182
spec 16183 5 2633
spec 16180 1 16184
mp 983 16185 2633
mp 14380 16186 2633
mp 15677 16163 16187
intro 16188
spec 14544 255 14545
spec 14551 255 14552
mp 505 16191 2633
mp 10410 16190 16192
mp 16130 16193 2633
mp 983 16189 16194
mp 15581 2633 16195
intro 16196
* 6 506
s 16198
= 184 16199
imp 16200 89
all 16201
imp 16202 89
* 1 16199
+ 16204 17
= 142 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16203 16210
imp 16211 89
subst 1242 5 255 2633 4887
* 501 555
s 16214
= 7 16215
imp 16216 89
all 16217
imp 16218 89
* 1 16215
+ 16220 5
= 1671 16221
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 16219 16226
imp 16227 89
* 1115 506
s 16229
= 7 16230
imp 16231 89
all 16232
imp 16233 89
* 1 16230
+ 16235 5
= 142 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 16234 16241
imp 16242 89
= 254 16215
imp 16244 89
all 16245
imp 16246 89
+ 16220 142
= 1671 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16247 16253
imp 16254 89
* 1115 1671
s 16256
= 2424 16257
imp 16258 89
all 16259
imp 16260 89
* 1 16257
+ 16262 255
= 1831 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 16261 16268
imp 16269 89
= 7 16257
imp 16271 89
all 16272
imp 16273 89
+ 16262 5
= 1831 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16274 16280
imp 16281 89
imp 16282 13062
imp 16270 16283
* 1934 1831
s 16285
= 184 16286
imp 16287 89
all 16288
imp 16289 89
* 1 16286
+ 16291 17
= 2516 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16290 16297
imp 16298 89
= 7 16286
imp 16300 89
all 16301
imp 16302 89
+ 16291 5
= 2516 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 16311 119
imp 16299 16312
all 16313
* 276 2516
s 16315
= 184 16316
imp 16317 89
all 16318
imp 16319 89
* 1 16316
+ 16321 17
= 2589 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16320 16327
imp 16328 89
= 7 16316
imp 16330 89
all 16331
imp 16332 89
+ 16321 5
= 2589 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16341 119
imp 16329 16342
all 16343
all 16344
= 6390 344
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 342 16350
imp 16351 89
= 6390 356
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 355 16357
imp 16358 89
imp 16359 119
imp 16352 16360
all 16361
all 16362
all 16363
spec 369 555 2633
spec 16364 506 16365
spec 16345 255 16366
spec 16314 127 16367
spec 16284 1 16368
mp 16255 16369 2633
mp 16228 16370 2633
subst 16243 127 1 16371 2633
intro 16372
* 6 1671
s 16374
= 184 16375
imp 16376 89
all 16377
imp 16378 89
* 1 16375
+ 16380 17
= 1831 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16379 16386
imp 16387 89
refl 255
law 16389
subst 2687 255 5 16213 16390
subst 16388 5 255 16391 2633
mp 16228 16373 16392
subst 16212 255 5 16213 16393
mp 15581 2633 16394
intro 16395
mp 16130 16197 16396
intro 16397
dne 16398
intro 16399
intro 16400
gen 16401
gen 16402
mp 15912 16128 16403
intro 16404
intro 16405
mp 15932 2633 2633
intro 16407
intro 16408
mp 15934 2633 16409
intro 16410
dne 16411
mp 15932 16406 16412
intro 16413
mp 15928 2633 2633
intro 16415
intro 16416
mp 15934 2633 16417
intro 16418
dne 16419
mp 15928 16414 16420
intro 16421
mp 15935 16422 2633
mp 16127 2633 16423
intro 16424
gen 16425
mp 15937 16120 16426
intro 16427
dne 16428
mp 15915 2633 16429
intro 16430
gen 16431
mp 15891 15908 16432
intro 16433
dne 16434
mp 15889 2633 16435
intro 16436
gen 16437
mp 15799 15878 16438
intro 16439
dne 16440
intro 16441
= 25 183
imp 16443 89
all 16444
imp 16445 89
imp 201 123
imp 16446 16447
spec 139 208 16062
spec 16448 17 16449
mp 117 16450 7617
mp 819 16451 2633
mp 727 16442 16452
intro 16453
intro 16454
gen 16455
mp 15818 15877 16456
mp 15802 15805 16457
intro 16458
intro 16459
intro 16460
gen 16461
gen 16462
gen 16463
gen 16464
mp 965 15793 16465
intro 16466
mp 319 2633 2633
intro 16468
intro 16469
mp 321 2633 16470
intro 16471
dne 16472
+ 5 314
= 16474 142
spec 10403 314 2633
* 5 338
+ 17 16477
= 16478 1
subst 2676 142 315 2633 3117
spec 2988 314 2989
subst 16479 315 142 16480 16481
mp 16475 16476 16482
intro 16483
mp 10405 2633 16484
intro 16485
gen 16486
mp 318 16473 16487
intro 16488
dne 16489
intro 16490
gen 16491
gen 16492
gen 16493
gen 16494
mp 932 16467 16495
intro 16496
s 11391
* 16498 1
* 3960 17
s 16500
= 16499 16501
imp 16502 89
all 16503
imp 16504 89
imp 1406 16505
all 16506
imp 16507 89
all 16508
imp 219 602
imp 692 16510
all 16511
* 6 500
s 16513
* 16514 1
* 14276 17
s 16516
= 16515 16517
imp 16518 89
all 16519
imp 16520 89
imp 819 16521
all 16522
imp 16523 89
all 16524
imp 16525 89
imp 16512 16526
imp 768 16527
spec 836 17 2633
spec 16528 5 16529
mp 874 16530 2633
mp 877 16531 2633
= 444 3960
imp 16533 89
all 16534
imp 16535 89
+ 15920 127
= 5 16537
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 16536 16542
imp 16543 89
imp 998 15581
imp 983 16545
all 16546
all 16547
imp 16548 89
imp 16544 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
* 338 5
s 16555
* 337 255
+ 16557 17
* 16556 16558
+ 255 16559
= 16560 344
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 342 16565
imp 16566 89
* 15942 127
s 16568
* 15941 391
+ 16570 142
* 16569 16571
+ 391 16572
= 16573 896
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 894 16578
imp 16579 89
imp 903 16580
imp 888 16581
all 16582
all 16583
imp 16584 89
imp 16567 16585
imp 16586 89
s 323
* 308 142
+ 16589 5
* 16588 16590
+ 142 16591
spec 16552 16592 2633
= 25 337
imp 16594 89
all 16595
imp 16596 89
imp 136 14550
spec 190 5 2633
spec 16598 308 16599
= 143 337
imp 16601 89
all 16602
imp 16603 89
imp 7662 136
imp 11309 16605
= 143 17
imp 16607 89
all 16608
imp 16609 89
imp 123 936
imp 16610 16611
all 16612
spec 140 5 2633
spec 16613 127 16614
spec 16606 308 16615
mp 10319 16616 2633
+ 14151 1
= 16618 337
imp 16619 89
all 16620
imp 16621 89
= 143 14151
imp 16623 89
all 16624
imp 16625 89
* 51 255
= 2947 16627
imp 16628 89
all 16629
imp 16630 89
+ 16627 1
= 16632 5
imp 16633 89
all 16634
imp 16635 89
imp 16636 7662
imp 16631 16637
= 4943 17
imp 16639 89
all 16640
imp 16641 89
imp 123 7485
imp 16642 16643
all 16644
spec 140 127 2633
spec 16645 3131 16646
spec 16638 308 16647
= 127 3131
spec 13063 3131 13064
= 1 14151
spec 56 127 2633
refl 3131
law 16653
subst 16651 3131 127 16652 16654
mp 16649 16650 16655
mp 16626 16648 16656
= 143 142
imp 16658 89
all 16659
imp 16660 89
= 16632 261
imp 16662 89
all 16663
imp 16664 89
imp 7662 16665
imp 11266 16666
= 371 256
imp 16668 89
all 16669
imp 16670 89
+ 3129 1
= 16672 572
imp 16673 89
all 16674
imp 16675 89
imp 123 16676
imp 16671 16677
all 16678
= 16672 163
imp 16680 89
all 16681
imp 16682 89
imp 123 16683
imp 874 16684
all 16685
all 16686
spec 172 51 2633
spec 16687 183 16688
spec 16679 127 16689
spec 16667 127 16690
spec 475 17 2633
mp 11262 16691 16692
spec 107 127 2633
mp 16661 16693 16694
mp 16622 16657 16695
mp 16604 16617 16696
mp 16597 16600 16697
mp 342 2633 16698
* 1 16590
+ 16700 142
* 16701 309
+ 16702 5
= 16592 16703
spec 16562 16701 2633
s 851
* 16706 16558
+ 255 16707
* 1 16558
+ 16709 255
* 16710 338
+ 16711 17
= 16708 16712
* 3960 1
s 16714
* 3959 500
+ 16716 5
* 16715 16717
+ 500 16718
* 1 16717
+ 16720 500
* 16721 3960
+ 16722 5
= 16719 16723
all 16724
* 15942 1
s 16726
* 15941 17
+ 16728 5
* 16727 16729
+ 17 16730
* 1 16729
+ 16732 17
* 16733 15942
+ 16734 5
= 16731 16735
all 16736
all 16737
spec 849 308 2633
spec 16738 142 16739
spec 16725 5 16740
spec 16713 1 16741
mp 16704 16705 16742
intro 16743
mp 16564 16699 16744
intro 16745
mp 16567 2633 16746
* 890 1
= 16748 16572
imp 16749 89
all 16750
imp 16751 89
* 15089 1
= 16753 5
imp 16754 89
all 16755
imp 16756 89
+ 506 5
= 16758 15126
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 15125 16763
imp 16764 89
imp 16757 16765
imp 15133 16766
+ 16716 127
* 16501 16768
= 184 15135
imp 16770 89
all 16771
imp 16772 89
+ 15140 17
= 555 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16773 16779
imp 16780 89
* 15135 1
= 16782 5
imp 16783 89
all 16784
imp 16785 89
+ 555 5
= 16787 16774
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16773 16792
imp 16793 89
imp 16786 16794
imp 16781 16795
all 16796
= 184 15685
imp 16798 89
all 16799
imp 16800 89
+ 15690 17
= 1671 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16801 16807
imp 16808 89
* 15685 1
= 16810 5
imp 16811 89
all 16812
imp 16813 89
+ 1671 5
= 16815 16802
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16801 16820
imp 16821 89
imp 16814 16822
imp 16809 16823
all 16824
all 16825
= 1831 344
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 342 16831
imp 16832 89
+ 1831 5
= 16834 344
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 342 16839
imp 16840 89
imp 855 16841
imp 16833 16842
all 16843
all 16844
all 16845
spec 869 500 2633
spec 16846 255 16847
spec 16826 5 16848
spec 16797 1 16849
spec 16767 16769 16850
mp 903 16851 2633
= 16748 16569
imp 16853 89
all 16854
imp 16855 89
* 501 391
s 16857
* 16858 142
s 16859
= 16753 16860
imp 16861 89
all 16862
imp 16863 89
* 16860 5
= 16753 16865
imp 16866 89
all 16867
imp 16868 89
imp 16864 16869
= 16782 17
imp 16871 89
all 16872
imp 16873 89
= 16782 69
imp 16875 89
all 16876
imp 16877 89
imp 16874 16878
all 16879
spec 712 16498 2633
spec 16880 16501 16881
spec 16870 16768 16882
* 6 391
s 16884
* 16885 1
= 16886 16860
imp 16887 89
all 16888
imp 16889 89
imp 6286 16890
spec 16891 5 2633
mp 888 16892 2633
mp 16856 16883 16893
mp 16752 16852 16894
intro 16895
intro 16896
gen 16897
gen 16898
mp 16584 16747 16899
intro 16900
mp 16587 16593 16901
intro 16902
mp 16554 2633 16903
intro 16904
gen 16905
mp 16509 16532 16906
intro 16907
dne 16908
intro 16909
intro 16910
intro 16911
gen 16912
gen 16913
gen 16914
gen 16915
mp 927 16497 16916
intro 16917
mp 342 2633 2633
intro 16919
intro 16920
mp 350 2633 16921
intro 16922
dne 16923
mp 342 2633 16924
mp 348 2633 2633
intro 16926
intro 16927
mp 350 2633 16928
intro 16929
dne 16930
+ 500 17
= 16932 16537
imp 16933 89
all 16934
imp 16935 89
= 16714 17
imp 16937 89
all 16938
+ 15947 142
= 4644 16940
imp 16941 89
all 16942
imp 16943 89
* 8 3960
+ 16945 127
= 16932 16946
spec 16942 8 2633
* 18 15942
+ 16949 142
= 3125 16950
* 5 3960
+ 16952 127
subst 2767 500 16953 2633 8930
* 17 15942
+ 16955 142
+ 16956 1
= 16957 16950
* 15942 5
= 1 16959
refl 16714
law 16961
subst 16960 16714 17 2633 16962
subst 1222 17 16714 16963 5803
+ 16956 16959
= 16965 1
* 1 3070
* 5 3070
* 5 255
+ 16969 127
+ 16968 16970
+ 5 16971
+ 10099 16972
+ 16967 16973
+ 1 16974
= 1 16950
= 16950 1
+ 16968 16969
+ 5 16978
+ 10099 16979
+ 16967 16980
+ 1 16981
+ 16982 127
* 5 8119
* 17 8119
+ 16985 12093
+ 17 16986
+ 12225 16987
+ 16984 16988
+ 5 16989
+ 16990 142
= 16991 1
+ 16981 127
+ 1 16993
+ 16989 142
+ 5 16995
= 16996 8
= 16995 1
+ 16980 127
+ 16967 16999
+ 16988 142
+ 16984 17001
+ 16984 1
= 17002 17003
= 17001 1
+ 16979 127
+ 10099 17006
+ 16987 142
+ 12225 17008
+ 12225 1
= 17009 17010
= 17008 1
+ 16978 127
+ 5 17013
+ 16986 142
+ 17 17015
= 17016 25
+ 16986 1
+ 12093 1
+ 16985 17019
= 17018 17020
* 500 391
* 127 17022
+ 17023 5
+ 17024 1
+ 17023 8
= 17025 17026
all 17027
spec 23 16968 2633
spec 17028 16969 17029
spec 17021 127 17030
refl 17014
law 17032
subst 17017 17013 16971 17031 17033
+ 16987 1
+ 17 17018
= 17035 17036
= 174 5955
all 17038
spec 23 5 2633
spec 17039 16978 17040
spec 17037 127 17041
subst 17012 17014 16972 17034 17042
refl 17007
law 17044
subst 17011 17006 16972 17043 17045
+ 16988 1
+ 12225 17035
= 17047 17048
+ 12227 5
+ 17050 1
+ 12227 8
= 17051 17052
all 17053
spec 23 10099 2633
spec 17054 16979 17055
spec 17049 127 17056
subst 17005 17007 16973 17046 17057
refl 17000
law 17059
subst 17004 16999 16973 17058 17060
+ 16989 1
+ 16984 17047
= 17062 17063
* 17 17022
+ 17065 5
+ 17066 1
+ 17065 8
= 17067 17068
all 17069
spec 23 16967 2633
spec 17070 16980 17071
spec 17064 127 17072
subst 16998 17000 16974 17061 17073
refl 16994
law 17075
subst 16997 16993 16974 17074 17076
+ 16990 1
+ 5 17062
= 17078 17079
spec 22 16981 5290
spec 17080 127 17081
subst 16992 16994 16975 17077 17082
= 16950 5246
= 16949 1
+ 3070 255
+ 51 17086
* 13 17087
+ 8119 500
+ 51 17089
* 3376 17090
= 17091 1
+ 16967 10099
+ 1 17093
+ 17094 16979
+ 16984 12225
+ 5 17096
+ 17097 16987
= 17098 1
+ 17093 16979
+ 1 17100
+ 17096 16987
+ 5 17102
= 17103 8
+ 17096 1
+ 16984 17010
= 17105 17106
spec 17070 10099 17071
spec 17107 16979 17108
refl 17101
law 17110
subst 17104 17100 16981 17109 17111
+ 17097 1
+ 5 17105
= 17113 17114
spec 22 17093 5290
spec 17115 16979 17116
subst 17099 17101 16982 17112 17117
* 1 17087
* 5 17087
+ 17119 17120
* 5 17090
* 17 17090
+ 17122 17123
= 17124 1
+ 17094 17120
+ 17097 17123
= 17127 17113
= 17123 1
* 5 17086
+ 5988 17130
* 17 17089
+ 9648 17132
= 17133 1
+ 5 17130
+ 17 17132
= 17136 25
+ 8119 1
* 17 17138
+ 16985 70
= 17139 17140
* 127 8
+ 163 701
= 17142 17143
all 17144
spec 74 5 2633
spec 17145 3070 17146
spec 17141 255 17147
refl 17135
law 17149
subst 17137 17130 16978 17148 17150
+ 1 17132
= 17133 17152
spec 53 5 2633
refl 17131
law 17155
subst 17153 5988 5 17154 17156
subst 17134 17135 16979 17151 17157
* 17 371
+ 9648 70
= 17159 17160
spec 17145 51 17146
spec 17161 17086 17162
subst 17129 17131 16979 17158 17163
refl 17126
law 17165
subst 17128 17120 16979 17164 17166
+ 1 17123
= 17124 17168
= 17122 1
* 1 17086
+ 52 17171
* 5 17089
+ 5988 17173
= 17174 1
+ 1 17171
+ 5 17173
= 17177 8
* 5 17138
+ 16984 59
= 17179 17180
spec 73 3070 5998
spec 17181 255 17182
refl 17176
law 17184
subst 17178 17171 17093 17183 17185
+ 1 17173
= 17174 17187
refl 17172
law 17189
subst 17188 52 1 5991 17190
subst 17175 17176 17094 17186 17191
spec 5997 17086 5999
subst 17170 17172 17094 17192 17193
refl 17121
law 17195
subst 17169 17119 17094 17194 17196
subst 17125 17126 17095 17167 17197
* 3376 1
+ 59 70
= 17199 17200
spec 80 1 2633
spec 79 5 17202
spec 17201 17087 17203
subst 17092 17121 17095 17198 17204
subst 17092 17095 16982 17118 17205
* 13 3960
* 3376 15942
= 17208 17199
= 15942 1
+ 17086 51
+ 17089 51
= 17212 1
+ 51 255
+ 3070 17214
+ 8119 371
+ 51 17138
= 17216 17217
+ 17022 8
+ 17022 1
+ 5 17220
= 17219 17221
all 17222
spec 34 3070 2633
spec 17223 51 17224
spec 17218 255 17225
+ 3070 4992
+ 500 51
+ 8119 17228
= 17229 17138
spec 12571 51 12572
refl 17227
law 17232
subst 17230 4992 17214 17231 17233
+ 17089 1
+ 8119 4943
= 17235 17236
+ 17022 5
+ 17238 1
= 17239 17219
all 17240
spec 23 3070 2633
spec 17241 255 17242
spec 17237 51 17243
subst 17213 17227 17215 17234 17244
subst 17213 17215 17087 17226 17245
s 17086
= 1 17212
+ 17086 0
s 17249
+ 17089 0
s 17251
= 17252 208
add0 17086
law 17254
refl 17250
law 17256
subst 17253 17249 17086 17255 17257
addS 17086 0
law 17259
subst 17213 17250 17247 17258 17260
refl 17211
law 17262
subst 17248 17211 17247 17261 17263
= 15942 208
= 15941 1
* 4978 255
* 17214 500
= 17268 1
+ 255 3070
spec 12571 3070 12572
+ 16627 3070
* 51 500
+ 17273 8119
+ 1 8119
= 17274 17275
spec 56 255 2633
refl 17272
law 17278
subst 17276 16627 255 17277 17279
* 17214 1
+ 55 1311
= 17281 17282
spec 3145 142 3146
spec 17283 255 17284
subst 17269 17272 17270 17280 17285
subst 17269 17270 17086 17271 17286
= 15941 12114
= 256 1
= 1 4992
= 4992 1
+ 142 0
s 17292
= 4355 208
add0 142
law 17295
refl 17293
law 17297
subst 17294 17292 142 17296 17298
addS 142 0
law 17300
subst 17291 17293 253 17299 17301
refl 4990
law 17303
subst 17290 4990 253 17302 17304
subst 17289 4990 4978 4995 17305
refl 3959
law 17307
subst 17288 253 4978 17306 17308
subst 17266 17267 17086 17287 17309
refl 3960
law 17311
subst 17265 3959 17086 17310 17312
subst 17210 17247 17211 17264 17313
subst 17210 17211 17087 17246 17314
refl 17207
law 17316
subst 17209 3960 17087 17315 17317
= 16949 15947
refl 16945
law 17320
subst 17319 8 13 6096 17321
subst 17085 17207 17088 17318 17322
subst 17085 17088 16982 17206 17323
refl 16946
law 17325
subst 17084 16945 16982 17324 17326
subst 16977 16983 16975 17083 17327
subst 16976 16946 16975 17328 17326
+ 16972 17094
+ 12093 142
+ 16985 17331
+ 17 17332
+ 17333 17097
= 17334 1
+ 10099 16971
+ 16967 17336
+ 1 17337
+ 5 17338
+ 12225 17332
+ 16984 17340
+ 5 17341
+ 17 17342
= 17343 1
+ 5 17337
+ 1 17345
+ 17 17341
+ 5 17347
= 17348 8
= 17347 1
+ 5 17336
+ 16967 17351
+ 17 17340
+ 16984 17353
= 17354 17003
+ 17 17010
+ 12225 25
= 17356 17357
spec 5958 10099 5959
spec 17358 16971 17359
refl 17352
law 17361
subst 17355 17351 16973 17360 17362
+ 17 17003
+ 16984 25
= 17364 17365
spec 5958 16967 5959
spec 17366 17336 17367
subst 17350 17352 16974 17363 17368
refl 17346
law 17370
subst 17349 17345 16974 17369 17371
spec 32 17337 5960
subst 17344 17346 16975 17372 17373
+ 16971 17094
+ 5 17375
+ 17332 17097
+ 17 17377
= 17378 25
= 17377 1
+ 10099 16970
+ 16967 17381
+ 1 17382
+ 16968 17383
+ 12225 17331
+ 16984 17385
+ 5 17386
+ 16985 17387
= 17388 1
+ 16968 17382
+ 1 17390
+ 16985 17386
+ 5 17392
= 17393 8
= 17392 1
+ 16968 17381
+ 16967 17396
+ 16985 17385
+ 16984 17398
= 17399 17003
+ 16985 17010
+ 16985 1
+ 12225 17402
= 17401 17403
+ 17023 1
+ 5 17405
= 17026 17406
all 17407
spec 34 16968 2633
spec 17408 10099 17409
spec 17404 16970 17410
refl 17397
law 17412
subst 17400 17396 17336 17411 17413
+ 16985 17003
+ 16984 17402
= 17415 17416
spec 17408 16967 17409
spec 17417 17381 17418
subst 17395 17397 17337 17414 17419
refl 17391
law 17421
subst 17394 17390 17337 17420 17422
+ 16985 8
+ 5 17402
= 17424 17425
spec 17408 1 17409
spec 17426 17382 17427
subst 17389 17391 17338 17423 17428
+ 16970 17094
+ 16968 17430
+ 17331 17097
+ 16985 17432
= 17433 17402
= 17432 1
+ 10099 127
+ 16967 17436
+ 1 17437
+ 16969 17438
+ 12225 142
+ 16984 17440
+ 5 17441
+ 12093 17442
= 17443 1
+ 16969 17437
+ 1 17445
+ 12093 17441
+ 5 17447
= 17448 8
= 17447 1
+ 16969 17436
+ 16967 17451
+ 12093 17440
+ 16984 17453
= 17454 17003
+ 12093 17010
+ 12225 17019
= 17456 17457
+ 3770 8
+ 3770 1
+ 5 17460
= 17459 17461
all 17462
spec 34 16969 2633
spec 17463 10099 17464
spec 17458 127 17465
refl 17452
law 17467
subst 17455 17451 17381 17466 17468
+ 12093 17003
+ 16984 17019
= 17470 17471
spec 17463 16967 17464
spec 17472 17436 17473
subst 17450 17452 17382 17469 17474
refl 17446
law 17476
subst 17449 17445 17382 17475 17477
+ 12093 8
+ 5 17019
= 17479 17480
spec 17463 1 17464
spec 17481 17437 17482
subst 17444 17446 17383 17478 17483
+ 127 17094
+ 16969 17485
+ 142 17097
+ 12093 17487
= 17488 17019
= 17487 1
+ 127 17093
+ 1 17491
+ 142 17096
+ 5 17493
= 17494 8
= 17493 1
+ 127 10099
+ 16967 17497
+ 142 12225
+ 16984 17499
= 17500 17003
spec 5247 10099 5248
refl 17498
law 17503
subst 17501 17497 17436 17502 17504
+ 142 17003
+ 16984 143
= 17506 17507
spec 5259 16967 5260
spec 17508 10099 17509
subst 17496 17498 17437 17505 17510
refl 17492
law 17512
subst 17495 17491 17437 17511 17513
spec 5259 1 5260
spec 4985 17093 17515
subst 17490 17492 17438 17514 17516
refl 17486
law 17518
subst 17489 17485 17438 17517 17519
+ 17331 1
+ 12093 143
= 17521 17522
+ 3770 5
+ 17524 1
= 17525 17459
all 17526
spec 23 16969 2633
spec 17527 127 17528
spec 17523 17094 17529
subst 17435 17486 17439 17520 17530
subst 17435 17439 17383 17484 17531
refl 17431
law 17533
subst 17434 17430 17383 17532 17534
+ 17332 1
+ 16985 17521
= 17536 17537
spec 17028 16970 17029
spec 17538 17094 17539
subst 17380 17431 17384 17535 17540
subst 17380 17384 17338 17429 17541
refl 17376
law 17543
subst 17379 17375 17338 17542 17544
+ 17333 1
+ 17 17536
= 17546 17547
spec 17039 16971 17040
spec 17548 17094 17549
subst 17335 17376 17339 17545 17550
subst 17335 17339 16975 17374 17551
+ 16972 16714
+ 17333 16959
= 17554 17546
= 16959 1
* 17087 1
* 17090 5
= 17558 1
* 17086 1
+ 55 17560
* 17089 5
+ 372 17562
= 17563 1
+ 1 17560
+ 5 17562
= 17566 8
= 17562 1
+ 10148 1311
* 8119 5
+ 17570 3212
= 17571 1
+ 16967 1311
+ 16984 3212
= 17574 17003
= 2694 12114
spec 66 255 2633
spec 17576 1 17577
refl 17573
law 17579
subst 17575 1311 10099 17578 17580
= 17571 13213
= 17570 1
* 142 10099
* 255 12225
= 17585 1
* 7101 255
* 16969 1
* 5 1311
= 17588 17589
spec 85 142 10218
spec 17590 255 17591
* 1344 255
* 1309 500
= 17594 12114
spec 10100 1 10101
refl 17593
law 17597
subst 17595 1344 7101 17596 17598
= 1 17594
spec 13596 1 13597
spec 10133 255 17601
subst 17600 17593 17584 17602 17598
subst 17586 17593 17587 17599 17603
subst 17586 17587 16967 17592 17604
* 255 3212
= 17606 1311
refl 10149
law 17608
subst 17607 1311 10099 17578 17609
* 8119 1
* 255 2694
= 17611 17612
spec 13596 255 13597
spec 17613 1 17614
subst 17583 10149 17584 17610 17615
subst 17583 17584 16967 17605 17616
refl 17569
law 17618
subst 17582 10148 16967 17617 17619
subst 17572 17573 17093 17581 17620
* 17089 1
+ 17611 2694
= 17622 17623
* 17238 1
* 17022 1
+ 17626 59
= 17625 17627
all 17628
spec 80 3070 2633
spec 17629 255 17630
spec 17624 1 17631
subst 17568 17569 17093 17621 17632
refl 17565
law 17634
subst 17567 17560 17093 17633 17635
+ 1 17562
= 17563 17637
spec 56 1 2633
refl 17561
law 17640
subst 17638 55 1 17639 17641
subst 17564 17565 17094 17636 17642
* 17090 1
+ 55 17622
= 17644 17645
spec 3145 17086 3146
spec 17646 1 17647
subst 17559 17561 17094 17643 17648
= 16959 64
subst 17650 3960 17087 17315 16962
subst 17556 17557 17094 17649 17651
refl 17553
law 17653
subst 17555 16714 17094 17652 17654
+ 1 16959
= 16965 17656
= 16956 1
= 16956 5246
= 16955 1
= 16955 70
refl 16952
law 17662
subst 17661 3960 17087 17315 17663
subst 17660 17120 16979 17164 17664
refl 16953
law 17666
subst 17659 16952 16979 17665 17667
subst 17658 17006 16972 17043 17668
+ 16953 16714
refl 17670
law 17671
subst 17657 16953 16972 17669 17672
subst 16966 17553 17330 17655 17673
subst 16966 17330 16975 17552 17674
subst 16966 16975 16946 17329 17675
subst 16958 16714 17 16964 17676
subst 16951 16953 500 16954 17677
mp 16947 16948 17678
intro 17679
mp 16944 2633 17680
intro 17681
gen 17682
mp 16939 2633 17683
intro 17684
dne 17685
mp 16936 2633 17686
intro 17687
gen 17688
mp 347 16931 17689
intro 17690
dne 17691
mp 860 16925 17692
intro 17693
intro 17694
intro 17695
gen 17696
gen 17697
gen 17698
gen 17699
gen 17700
mp 870 16918 17701
intro 17702
* 966 1439
+ 127 17704
= 17705 1
* 1 3989
* 127 127
* 17 17708
* 1 17709
+ 17 1575
+ 5 17711
+ 17710 17712
+ 10201 17713
+ 17707 17714
+ 64 17715
* 5 1439
+ 17717 127
* 17718 253
+ 17719 17
= 1 17720
= 17720 1
+ 17710 17711
+ 10201 17723
+ 17707 17724
+ 64 17725
+ 17726 5
* 5 1570
* 142 142
* 127 17729
* 5 17730
+ 127 2231
+ 17731 17732
+ 10104 17733
+ 17728 17734
+ 3097 17735
+ 17736 17
= 17737 1
+ 17725 5
+ 64 17739
+ 17735 17
+ 3097 17741
= 17742 6070
= 17741 1
+ 17724 5
+ 17707 17745
+ 17734 17
+ 17728 17747
+ 17728 1
= 17748 17749
= 17747 1
+ 17723 5
+ 10201 17752
+ 17733 17
+ 10104 17754
+ 10104 1
= 17755 17756
= 17754 1
+ 17711 5
+ 17710 17759
+ 17732 17
+ 17731 17761
+ 17731 1
= 17762 17763
= 17761 1
+ 5 1575
+ 17 17766
+ 127 25
+ 17 128
= 17768 17769
spec 4986 5 4987
spec 17770 1575 17771
+ 17 6111
+ 2231 17
+ 127 17774
= 17775 128
+ 2231 1
+ 1 2231
= 17777 17778
spec 15 1575 2633
spec 17779 5 17780
refl 17773
law 17782
subst 17776 6111 17766 17781 17783
+ 17732 1
+ 127 17777
= 17785 17786
spec 5005 1575 5006
spec 17787 5 17788
subst 17765 17773 17767 17784 17789
subst 17765 17767 17712 17772 17790
refl 17760
law 17792
subst 17764 17759 17712 17791 17793
+ 17733 1
+ 17731 17785
= 17795 17796
* 255 255
* 142 17798
* 17 17799
+ 17800 5
+ 17801 1
+ 17800 8
= 17802 17803
all 17804
spec 23 17710 2633
spec 17805 17711 17806
spec 17797 5 17807
subst 17758 17760 17713 17794 17808
refl 17753
law 17810
subst 17757 17752 17713 17809 17811
+ 17734 1
+ 10104 17795
= 17813 17814
* 17 3070
+ 17816 5
+ 17817 1
+ 17816 8
= 17818 17819
all 17820
spec 23 10201 2633
spec 17821 17723 17822
spec 17815 5 17823
subst 17751 17753 17714 17812 17824
refl 17746
law 17826
subst 17750 17745 17714 17825 17827
+ 17735 1
+ 17728 17813
= 17829 17830
* 17 2234
+ 17832 5
+ 17833 1
+ 17832 8
= 17834 17835
all 17836
spec 23 17707 2633
spec 17837 17724 17838
spec 17831 5 17839
subst 17744 17746 17715 17828 17840
refl 17740
law 17842
subst 17743 17739 17715 17841 17843
+ 17736 1
+ 3097 17829
= 17845 17846
spec 6114 17725 6115
spec 17847 5 17848
subst 17738 17740 17716 17844 17849
= 17720 42
= 17719 1
+ 10201 17
+ 64 17853
* 17854 4926
+ 10104 127
+ 3097 17856
* 17857 4978
= 17858 1
+ 64 17707
+ 17860 17724
+ 3097 17728
+ 17862 1
+ 3097 17749
= 17863 17864
spec 6114 17707 6115
spec 17865 17724 17866
* 64 4926
* 17853 4926
+ 17868 17869
* 3097 4978
* 17856 4978
+ 17871 17872
= 17873 1
+ 17860 17869
+ 17862 17872
= 17876 17863
= 17872 1
+ 10201 17710
+ 17879 17711
+ 10104 17731
+ 17881 1
+ 10104 17763
= 17882 17883
spec 17821 17710 17822
spec 17884 17711 17885
* 10201 4926
* 17 4926
+ 17887 17888
* 10104 4978
* 127 4978
+ 17890 17891
= 17892 1
+ 17879 17888
+ 17881 17891
= 17895 17882
= 17891 1
+ 9648 1575
* 127 51
+ 17899 2231
= 17900 17778
refl 17898
law 17902
subst 17901 9648 17 9649 17903
* 127 371
+ 17899 701
= 17905 17906
= 5496 5501
all 17908
spec 74 17 2633
spec 17909 51 17910
spec 17907 127 17911
subst 17897 17898 17711 17904 17912
refl 17894
law 17914
subst 17896 17888 17711 17913 17915
+ 1 17891
= 17892 17917
= 17890 1
* 10201 51
* 10201 127
+ 17920 17921
* 10104 51
* 10104 142
+ 17923 17924
= 17925 1
+ 10201 17921
+ 10104 17924
= 17928 17756
= 17924 1
* 1575 127
* 1 17931
* 2231 142
* 5 17933
= 17934 59
spec 10270 127 10271
refl 17932
law 17937
subst 17935 17931 17709 17936 17938
* 10104 1
* 5 10268
= 17940 17941
spec 85 1575 10218
spec 17942 127 17943
subst 17930 17932 17710 17939 17944
refl 17927
law 17946
subst 17929 17921 17710 17945 17947
+ 1 17924
= 17925 17949
spec 53 10201 2633
refl 17922
law 17952
subst 17950 17920 10201 17951 17953
subst 17926 17927 17879 17948 17954
* 10104 371
+ 17923 17940
= 17956 17957
* 17816 8
* 17816 5
* 17816 1
+ 17960 17961
= 17959 17962
all 17963
spec 74 10201 2633
spec 17964 51 17965
spec 17958 127 17966
subst 17919 17922 17879 17955 17967
refl 17889
law 17969
subst 17918 17887 17879 17968 17970
subst 17893 17894 17880 17916 17971
* 17856 1
+ 17940 701
= 17973 17974
* 17817 1
+ 17961 59
= 17976 17977
all 17978
spec 80 10201 2633
spec 17979 17 17980
spec 17975 4926 17981
subst 17878 17889 17880 17972 17982
subst 17878 17880 17724 17886 17983
refl 17875
law 17985
subst 17877 17869 17724 17984 17986
+ 1 17872
= 17873 17988
= 17871 1
* 64 51
* 64 127
+ 17991 17992
* 3097 51
* 3097 142
+ 17994 17995
= 17996 1
+ 64 17992
+ 3097 17995
= 17999 6070
* 3097 1
* 5 70
= 18001 18002
spec 85 5 10218
spec 18003 127 18004
refl 17998
law 18006
subst 18000 17992 17707 18005 18007
+ 1 17995
= 17996 18009
spec 53 64 2633
refl 17993
law 18012
subst 18010 17991 64 18011 18013
subst 17997 17998 17860 18008 18014
* 3097 371
+ 17994 18001
= 18016 18017
* 1575 8
* 1575 5
+ 18020 10240
= 18019 18021
all 18022
spec 74 64 2633
spec 18023 51 18024
spec 18018 127 18025
subst 17990 17993 17860 18015 18026
refl 17870
law 18028
subst 17989 17868 17860 18027 18029
subst 17874 17875 17861 17987 18030
* 17857 1
+ 18001 17973
= 18032 18033
* 6111 1
+ 10240 59
= 18035 18036
all 18037
spec 80 64 2633
spec 18038 17853 18039
spec 18034 4926 18040
subst 17859 17870 17861 18031 18041
subst 17859 17861 17726 17867 18042
* 17854 276
* 17857 253
= 18045 18032
= 253 1
= 1 4990
= 4990 1
= 17293 208
refl 4957
law 18051
subst 18050 4534 127 10815 18052
addS 127 0
law 18054
subst 18049 4957 276 18053 18055
refl 4954
law 18057
subst 18048 4954 276 18056 18058
subst 18047 4954 4926 5284 18059
refl 18044
law 18061
subst 18046 276 4926 18060 18062
* 1 253
= 17719 18064
= 17718 1
+ 64 10201
+ 18067 17
+ 3097 10104
+ 18069 1
+ 3097 17756
= 18070 18071
spec 6114 10201 6115
spec 18072 17 18073
= 17718 3125
= 17717 1
* 1 17766
* 5 25
+ 3097 59
= 18078 18079
spec 73 5 5998
spec 18080 1575 18081
= 17717 59
= 1439 1
= 1439 42
refl 839
law 18086
subst 18085 757 1575 10210 18087
subst 18084 6111 17766 17781 18088
refl 842
law 18090
subst 18083 839 17766 18089 18091
subst 18076 18077 18067 18082 18092
refl 843
law 18094
subst 18075 842 18067 18093 18095
subst 18066 18068 17854 18074 18096
refl 844
law 18098
subst 18065 843 17854 18097 18099
subst 17852 18044 17855 18063 18100
subst 17852 17855 17726 18043 18101
refl 845
law 18103
subst 17851 844 17726 18102 18104
subst 17722 17727 17716 17850 18105
subst 17721 845 17716 18106 18104
+ 17710 17766
+ 10201 18108
+ 17707 18109
+ 64 18110
+ 17 18111
+ 17 2231
+ 17731 18113
+ 10104 18114
+ 17728 18115
+ 3097 18116
+ 127 18117
= 18118 1
+ 17 18110
+ 64 18120
+ 127 18116
+ 3097 18122
= 18123 6070
= 18122 1
+ 17 18109
+ 17707 18126
+ 127 18115
+ 17728 18128
= 18129 17749
= 18128 1
+ 17 18108
+ 10201 18132
+ 127 18114
+ 10104 18134
= 18135 17756
= 18134 1
+ 17710 17767
+ 127 18113
+ 17731 18139
= 18140 17763
refl 18138
law 18142
subst 18141 17767 17712 17772 18143
+ 127 17763
+ 17731 128
= 18145 18146
spec 4986 17710 4987
spec 18147 17766 18148
subst 18137 18138 17713 18144 18149
refl 18133
law 18151
subst 18136 18132 17713 18150 18152
+ 127 17756
+ 10104 128
= 18154 18155
spec 4986 10201 4987
spec 18156 18108 18157
subst 18131 18133 17714 18153 18158
refl 18127
law 18160
subst 18130 18126 17714 18159 18161
+ 127 17749
+ 17728 128
= 18163 18164
spec 4986 17707 4987
spec 18165 18109 18166
subst 18125 18127 17715 18162 18167
refl 18121
law 18169
subst 18124 18120 17715 18168 18170
+ 127 6070
+ 3097 128
= 18172 18173
spec 4986 64 4987
spec 18174 18110 18175
subst 18119 18121 17716 18171 18176
= 17705 128
= 17704 1
+ 1 3109
+ 51 18180
* 18181 17766
+ 5 9826
+ 51 18183
* 18184 18113
= 18185 1
+ 17707 17879
+ 64 18187
+ 17766 18188
+ 17728 17881
+ 3097 18190
+ 18113 18191
= 18192 1
+ 17710 1575
+ 10201 18194
+ 17707 18195
+ 64 18196
+ 5 18197
+ 17731 2231
+ 10104 18199
+ 17728 18200
+ 3097 18201
+ 17 18202
= 18203 1
+ 5 18196
+ 64 18205
+ 17 18201
+ 3097 18207
= 18208 6070
= 18207 1
+ 5 18195
+ 17707 18211
+ 17 18200
+ 17728 18213
= 18214 17749
= 18213 1
+ 5 18194
+ 10201 18217
+ 17 18199
+ 10104 18219
= 18220 17756
+ 17 17763
+ 17731 25
= 18222 18223
spec 5958 17710 5959
spec 18224 1575 18225
refl 18218
law 18227
subst 18221 18217 18108 18226 18228
+ 17 17756
+ 10104 25
= 18230 18231
spec 5958 10201 5959
spec 18232 18194 18233
subst 18216 18218 18109 18229 18234
refl 18212
law 18236
subst 18215 18211 18109 18235 18237
+ 17 17749
+ 17728 25
= 18239 18240
spec 5958 17707 5959
spec 18241 18195 18242
subst 18210 18212 18110 18238 18243
refl 18206
law 18245
subst 18209 18205 18110 18244 18246
+ 17 6070
= 18248 6109
spec 5958 64 5959
spec 18249 18196 18250
subst 18204 18206 18111 18247 18251
+ 1575 18188
+ 5 18253
+ 2231 18191
+ 17 18255
= 18256 25
= 18255 1
+ 1575 18187
+ 64 18259
+ 2231 18190
+ 3097 18261
= 18262 6070
= 18261 1
+ 1575 17879
+ 17707 18265
+ 2231 17881
+ 17728 18267
= 18268 17749
= 18267 1
+ 1575 17710
+ 10201 18271
+ 2231 17731
+ 10104 18273
= 18274 17756
spec 17779 17710 17780
refl 18272
law 18277
subst 18275 18271 18194 18276 18278
+ 2231 17756
+ 10104 17777
= 18280 18281
+ 3070 8
+ 3070 1
+ 5 18284
= 18283 18285
all 18286
spec 34 1575 2633
spec 18287 10201 18288
spec 18282 17710 18289
subst 18270 18272 18195 18279 18290
refl 18266
law 18292
subst 18269 18265 18195 18291 18293
+ 2231 17749
+ 17728 17777
= 18295 18296
spec 18287 17707 18288
spec 18297 17879 18298
subst 18264 18266 18196 18294 18299
refl 18260
law 18301
subst 18263 18259 18196 18300 18302
+ 2231 6070
+ 3097 17777
= 18304 18305
spec 18287 64 18288
spec 18306 18187 18307
subst 18258 18260 18197 18303 18308
refl 18254
law 18310
subst 18257 18253 18197 18309 18311
+ 18113 1
+ 17 17777
= 18313 18314
spec 17039 1575 17040
spec 18315 18188 18316
subst 18193 18254 18198 18312 18317
subst 18193 18198 18111 18252 18318
* 51 17766
* 18180 17766
+ 18320 18321
* 51 18113
* 18183 18113
+ 18323 18324
= 18325 1
+ 17766 18321
+ 18113 18324
= 18328 18313
= 18324 1
+ 17707 17710
+ 18067 18331
+ 17728 17731
+ 18069 18333
= 18334 1
+ 10201 18331
+ 64 18336
+ 10104 18333
+ 3097 18338
= 18339 6070
+ 10104 17749
+ 17728 17756
= 18341 18342
+ 17816 1
+ 5 18344
= 17819 18345
all 18346
spec 34 10201 2633
spec 18347 17707 18348
spec 18343 17710 18349
refl 18337
law 18351
subst 18340 18336 18187 18350 18352
spec 18072 18331 18073
subst 18335 18337 18188 18353 18354
* 3109 17766
+ 18077 18356
* 5 18113
* 9826 18113
+ 18358 18359
= 18360 1
+ 18067 18356
+ 18069 18359
= 18363 18070
= 18359 1
* 3109 5
* 3109 1575
+ 18366 18367
* 9826 17
* 9826 2231
+ 18369 18370
= 18371 1
+ 17707 18367
+ 17728 18370
= 18374 17749
= 18370 1
* 127 1575
* 1 18377
* 142 2231
* 5 18379
= 18380 59
= 18379 1
* 757 127
* 1438 142
= 18384 7101
refl 18383
law 18386
subst 18385 757 1575 10210 18387
= 1 18384
* 142 701
= 10188 18390
spec 10134 17 10135
spec 18391 127 18392
subst 18389 18383 18377 18393 18387
subst 18382 18383 17931 18388 18394
subst 18382 17931 17709 17936 18395
refl 18378
law 18397
subst 18381 18377 17709 18396 18398
spec 10217 1575 10219
subst 18376 18378 17710 18399 18400
refl 18373
law 18402
subst 18375 18367 17710 18401 18403
+ 1 18370
= 18371 18405
= 18369 1
* 1 163
* 5 161
= 18409 59
refl 18408
law 18411
subst 18410 163 3989 7104 18412
spec 10217 5 10219
subst 18407 18408 17707 18413 18414
refl 18368
law 18416
subst 18406 18366 17707 18415 18417
subst 18372 18373 18331 18404 18418
* 9826 25
+ 18369 10215
= 18420 18421
* 1565 8
* 1565 5
* 1565 1
+ 18424 18425
= 18423 18426
all 18427
spec 74 3109 2633
spec 18428 5 18429
spec 18422 1575 18430
subst 18365 18368 18331 18419 18431
refl 18362
law 18433
subst 18364 18356 18331 18432 18434
+ 1 18359
= 18360 18436
refl 18357
law 18438
subst 18437 18077 18067 18082 18439
subst 18361 18362 18332 18435 18440
* 18183 1
+ 59 10215
= 18442 18443
spec 79 3109 17202
spec 18444 17766 18445
subst 18330 18357 18332 18441 18446
subst 18330 18332 18188 18355 18447
refl 18327
law 18449
subst 18329 18321 18188 18448 18450
+ 1 18324
= 18325 18452
= 18323 1
* 51 1575
+ 372 18455
* 51 2231
+ 3129 18457
= 18458 1
+ 5 18455
+ 17 18457
= 18461 25
spec 56 1575 2633
refl 18460
law 18464
subst 18462 18455 1575 18463 18465
+ 1 18457
= 18458 18467
refl 18456
law 18469
subst 18468 372 5 4090 18470
subst 18459 18460 17766 18466 18471
* 51 25
+ 3129 55
= 18473 18474
spec 6031 5 6032
spec 18475 1575 18476
subst 18454 18456 17766 18472 18477
refl 18322
law 18479
subst 18453 18320 17766 18478 18480
subst 18326 18327 18189 18451 18481
* 18184 1
+ 55 18442
= 18483 18484
spec 3145 18180 3146
spec 18485 17766 18486
subst 18186 18322 18189 18482 18487
subst 18186 18189 18111 18319 18488
* 18181 839
* 18184 1439
= 18491 18483
refl 18490
law 18493
subst 18492 839 17766 18089 18494
* 1 1439
= 17704 18496
= 966 1
+ 18180 51
+ 18183 51
= 18500 1
+ 51 3109
+ 1 18502
spec 5277 3109 5279
+ 3109 51
+ 1 18505
+ 9826 51
+ 5 18507
= 18508 8
+ 9826 1
+ 1 9826
= 18510 18511
spec 15 3109 2633
spec 18512 51 18513
refl 18506
law 18515
subst 18509 18505 18502 18514 18516
+ 18183 1
+ 5 18510
= 18518 18519
spec 22 3109 5290
spec 18520 51 18521
subst 18501 18506 18503 18517 18522
subst 18501 18503 18181 18504 18523
s 18180
= 1 18500
+ 18180 0
s 18527
+ 18183 0
s 18529
= 18530 208
add0 18180
law 18532
refl 18528
law 18534
subst 18531 18527 18180 18533 18535
addS 18180 0
law 18537
subst 18501 18528 18525 18536 18538
refl 18499
law 18540
subst 18526 18499 18525 18539 18541
= 966 208
= 261 1
* 4926 1
* 4978 5
= 18546 1
+ 55 701
+ 372 1342
= 18549 1
+ 1 701
+ 5 1342
= 18552 8
refl 18551
law 18554
subst 18553 701 3109 10224 18555
+ 1 1342
= 18549 18557
refl 18548
law 18559
subst 18558 55 1 17639 18560
subst 18550 18551 18180 18556 18561
* 4978 1
+ 55 1344
= 18563 18564
spec 3145 127 3146
spec 18565 1 18566
subst 18547 18548 18180 18562 18567
= 261 64
refl 281
law 18570
subst 18569 276 4926 18060 18571
subst 18544 18545 18180 18568 18572
refl 838
law 18574
subst 18543 281 18180 18573 18575
subst 18498 18525 18499 18542 18576
subst 18498 18499 18181 18524 18577
refl 840
law 18579
subst 18497 838 18181 18578 18580
subst 18179 18490 18182 18495 18581
subst 18179 18182 18111 18489 18582
refl 841
law 18584
subst 18178 840 18111 18583 18585
subst 17706 18112 17716 18177 18586
subst 17706 17716 845 18107 18587
gen 18588
gen 18589
gen 18590
gen 18591
mp 850 17703 18592
intro 18593
imp 819 16505
all 18595
imp 18596 89
all 18597
imp 18598 89
imp 219 18599
all 18600
spec 18600 1 2633
spec 107 1 2633
mp 107 18602 18603
intro 18604
imp 293 16505
all 18606
imp 18607 89
all 18608
imp 18609 89
imp 249 18610
imp 18600 18611
all 18612
= 7 0
imp 18614 89
all 18615
imp 18616 89
imp 18617 828
all 18618
imp 18619 89
all 18620
imp 18621 89
imp 112 18622
ind 18600
s 3993
* 18625 1
* 309 0
s 18627
= 18626 18628
imp 18629 89
all 18630
imp 18631 89
imp 18617 18632
all 18633
spec 18620 0 2633
spec 196 1 2633
imp 112 201
imp 390 18637
spec 7611 0 7612
spec 18638 1 18639
mp 18617 18640 2633
mp 112 18641 7680
mp 195 18636 18642
intro 18643
dne 18644
intro 18645
gen 18646
mp 18634 18635 18647
intro 18648
intro 18649
mp 18623 18624 18650
spec 16448 5 16449
mp 117 18652 7617
mp 249 18653 2633
mp 219 2633 18654
* 15942 17
s 18656
= 16515 18657
imp 18658 89
all 18659
imp 18660 89
imp 10418 18661
all 18662
imp 18663 89
all 18664
imp 18665 89
= 3825 16715
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
* 890 5
= 18673 16727
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 1406 18680
imp 16661 18681
imp 15940 18682
imp 2944 18683
imp 11317 395
imp 692 18685
all 18686
* 985 5
s 16753
= 18688 18689
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 249 18696
imp 10405 18697
imp 18687 18698
imp 10500 18699
all 18700
imp 772 510
imp 692 18702
all 18703
* 1017 5
* 15233 1
s 18706
= 18705 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 249 18714
imp 779 18715
imp 18704 18716
imp 10538 18717
all 18718
all 18719
spec 800 127 2633
spec 18720 17 18721
spec 18701 17 18722
spec 18684 5 18723
mp 768 18724 2633
mp 775 18725 2633
spec 107 17 2633
mp 10303 18726 18727
mp 1038 18728 2633
* 16858 17
s 18730
= 16886 18731
imp 18732 89
all 18733
imp 18734 89
imp 13466 18735
all 18736
imp 18737 89
all 18738
imp 18739 89
= 7 501
imp 18741 89
all 18742
imp 18743 89
* 16199 1
* 16230 17
s 18746
= 18745 18747
imp 18748 89
all 18749
imp 18750 89
imp 18744 18751
all 18752
imp 18753 89
all 18754
imp 18755 89
* 142 18731
+ 18757 17
* 16858 18758
s 18759
= 16886 18760
imp 18761 89
all 18762
imp 18763 89
imp 13466 18764
all 18765
* 17 16715
+ 18767 1
spec 18754 18768 2633
* 1017 1
= 18770 5
imp 18771 89
all 18772
imp 18773 89
s 16959
* 16569 18775
* 127 18775
+ 18777 5
* 15942 18778
s 18779
= 1 18760
* 16858 1
s 18782
* 142 18783
+ 18784 1
* 16858 18785
s 18786
* 16860 18783
= 18787 18788
* 16230 1
s 18790
* 5 18791
+ 18792 1
* 16230 18793
s 18794
* 16230 5
s 18796
* 18797 18791
= 18795 18798
all 18799
spec 811 15942 2633
spec 18800 127 18801
spec 18789 5 18802
refl 18780
law 18804
subst 18781 18780 18776 18803 18805
imp 2271 89
* 16860 18731
= 16886 18808
imp 18809 89
all 18810
imp 18811 89
* 16230 255
s 18813
= 18770 18814
imp 18815 89
all 18816
imp 18817 89
* 18814 5
= 18770 18819
imp 18820 89
all 18821
imp 18822 89
imp 18818 18823
= 16810 17
imp 18825 89
all 18826
imp 18827 89
= 16810 69
imp 18829 89
all 18830
imp 18831 89
imp 18828 18832
all 18833
* 208 500
s 18835
spec 712 18836 2633
spec 18834 16569 18837
spec 18824 18775 18838
= 18745 18814
imp 18840 89
all 18841
imp 18842 89
imp 6286 18843
spec 18844 1 2633
spec 225 1 2633
spec 224 142 18846
spec 714 142 10419
mp 13466 18848 2633
mp 15379 18847 18849
mp 18807 18850 2633
mp 1447 18845 18851
mp 16890 18839 18852
mp 18812 2633 18853
intro 18854
* 16230 127
s 18856
* 18814 18857
= 18745 18858
imp 18859 89
all 18860
imp 18861 89
subst 1153 1 142 2633 11597
* 501 506
s 18864
* 18865 1
= 18866 5
imp 18867 89
all 18868
imp 18869 89
* 18775 16569
= 1 18808
* 16860 1
* 1 16860
= 18873 18874
spec 66 16569 2633
spec 18875 18775 18876
refl 18776
law 18878
subst 18872 18776 18871 18877 18879
* 15203 1
= 18881 18731
imp 18882 89
all 18883
imp 18884 89
= 18866 18857
imp 18886 89
all 18887
imp 18888 89
* 18857 5
= 18866 18890
imp 18891 89
all 18892
imp 18893 89
imp 18889 18894
* 1115 555
s 18896
* 18897 1
= 18898 17
imp 18899 89
all 18900
imp 18901 89
= 18898 69
imp 18903 89
all 18904
imp 18905 89
imp 18902 18906
all 18907
spec 712 15175 2633
spec 18908 18775 18909
spec 18895 16569 18910
* 15175 17
= 18912 18775
spec 18883 17 2633
mp 18913 18914 2633
intro 18915
mp 18885 18911 18916
subst 18870 18871 18776 18880 18917
subst 18862 142 1 18863 18918
mp 18812 2633 18919
intro 18920
mp 18807 18855 18921
intro 18922
dne 18923
subst 18774 18776 18780 18806 18924
intro 18925
gen 18926
mp 18766 18769 18927
intro 18928
mp 18756 2633 18929
intro 18930
gen 18931
mp 18669 2633 18932
intro 18933
dne 18934
mp 18740 2633 18935
intro 18936
gen 18937
mp 18672 18729 18938
intro 18939
dne 18940
mp 18666 2633 18941
intro 18942
gen 18943
mp 18598 18655 18944
intro 18945
dne 18946
intro 18947
intro 18948
gen 18949
mp 18613 18651 18950
mp 18601 18605 18951
intro 18952
intro 18953
gen 18954
gen 18955
mp 837 18594 18956
intro 18957
* 17 6678
+ 18959 5
* 127 18960
s 18961
= 18962 1
* 17 17
* 5 18964
* 1 18965
+ 3986 3097
+ 18966 18967
+ 51 18968
s 757
* 18970 6678
= 1 18971
= 18971 1
+ 51 3097
* 18974 6680
+ 51 1575
* 18976 7122
= 18977 1
+ 18966 3097
+ 6680 18979
* 5 17709
+ 18981 1575
+ 7122 18982
= 18983 1
+ 3986 18979
+ 51 18985
+ 3989 18982
+ 51 18987
= 18988 371
+ 18981 1
+ 3989 18990
+ 18981 6685
= 18991 18992
+ 1570 8
= 18994 7134
all 18995
spec 34 3986 2633
spec 18996 18966 18997
spec 18993 3097 18998
refl 18986
law 19000
subst 18989 18985 18968 18999 19001
+ 7122 1
= 19003 7027
spec 5971 3986 5972
spec 19004 18979 19005
subst 18984 18986 18969 19002 19006
* 51 6680
* 3097 6680
+ 19008 19009
* 51 7122
* 1575 7122
+ 19011 19012
= 19013 1
+ 6680 19009
+ 7122 19012
= 19016 19003
= 19012 1
+ 3097 18966
= 3100 3133
spec 15 3097 2633
spec 19020 18966 19021
* 3097 3986
+ 17994 19023
* 1575 51
* 1575 3989
+ 19025 19026
= 19027 1
+ 3097 19023
+ 1575 19026
= 19030 3100
= 19026 1
* 1 18964
* 5 19033
* 5 17708
* 17 19035
= 19036 1
* 64 18964
spec 18003 18964 18004
* 59 18964
* 69 17708
* 1 17708
= 19041 19042
= 70 3986
spec 66 5 2633
spec 19044 1 19045
refl 19040
law 19047
subst 19043 59 64 19046 19048
= 1 19041
spec 10119 1 10120
spec 84 18964 19051
subst 19050 19040 19034 19052 19048
subst 19037 19040 19038 19049 19053
subst 19037 19038 18966 19039 19054
* 17 3986
* 5 19056
* 127 3989
* 17 19058
= 19059 70
= 19058 1
* 3986 17
spec 10247 17 10248
* 70 17
* 163 127
= 19065 3109
refl 19064
law 19067
subst 19066 70 3986 6692 19068
= 1 19065
spec 10118 17 10258
subst 19070 19064 19056 19071 19068
subst 19061 19064 19062 19069 19072
subst 19061 19062 19033 19063 19073
refl 19057
law 19075
subst 19060 19056 19033 19074 19076
spec 12231 3986 12232
subst 19032 19057 19034 19077 19078
subst 19032 19034 18966 19055 19079
refl 19029
law 19081
subst 19031 19023 18966 19080 19082
+ 1 19026
= 19027 19084
spec 53 3097 2633
refl 19024
law 19087
subst 19085 17994 3097 19086 19088
subst 19028 19029 19019 19083 19089
* 1575 371
+ 19025 10240
= 19091 19092
* 2231 8
+ 10106 10268
= 19094 19095
all 19096
spec 74 3097 2633
spec 19097 51 19098
spec 19093 3986 19099
subst 19018 19024 19019 19090 19100
subst 19018 19019 18979 19022 19101
refl 19015
law 19103
subst 19017 19009 18979 19102 19104
+ 1 19012
= 19013 19106
= 19011 1
* 51 3986
+ 6008 19109
* 51 3989
+ 6008 19111
= 19112 1
+ 51 19109
+ 51 19111
= 19115 371
spec 56 3986 2633
refl 19114
law 19118
subst 19116 19109 3986 19117 19119
+ 1 19111
= 19112 19121
refl 19110
law 19123
subst 19122 6008 51 6020 19124
subst 19113 19114 6680 19120 19125
spec 6027 3986 6033
subst 19108 19110 6680 19126 19127
refl 19010
law 19129
subst 19107 19008 6680 19128 19130
subst 19014 19015 18980 19105 19131
* 18976 1
+ 55 10240
= 19133 19134
spec 3145 3097 3146
spec 19135 6680 19136
subst 18978 19010 18980 19132 19137
subst 18978 18980 18969 19007 19138
* 18974 802
* 18976 6678
= 19141 19133
refl 19140
law 19143
subst 19142 802 6680 6723 19144
* 1 6678
= 18971 19146
= 18970 1
+ 3097 51
spec 19020 51 19021
s 3097
+ 1575 51
= 1 19152
= 19152 1
+ 3097 0
s 19155
+ 1575 0
s 19157
= 19158 208
add0 3097
law 19160
refl 19156
law 19162
subst 19159 19155 3097 19161 19163
addS 3097 0
law 19165
subst 19154 19156 19151 19164 19166
refl 19149
law 19168
subst 19153 19149 19151 19167 19169
= 18970 208
refl 807
law 19172
subst 19171 69 3097 9495 19173
subst 19148 19151 19149 19170 19174
subst 19148 19149 18974 19150 19175
refl 808
law 19177
subst 19147 807 18974 19176 19178
subst 18973 19140 18975 19145 19179
subst 18973 18975 18969 19139 19180
subst 18972 808 18969 19181 19178
+ 18968 51
+ 3989 1575
+ 18981 19184
+ 19185 51
= 19186 1
+ 51 18967
+ 18966 19188
+ 18981 371
+ 51 18990
= 19190 19191
* 17 17730
+ 19193 8
+ 19193 1
+ 5 19195
= 19194 19196
all 19197
spec 34 18966 2633
spec 19198 51 19199
spec 19192 18967 19200
+ 18967 51
+ 18966 19202
+ 19184 51
+ 18981 19204
= 19205 18990
= 19204 1
+ 3986 18974
= 7021 7027
spec 18996 51 18997
spec 19209 3097 19210
+ 3986 19149
+ 3989 19152
= 19213 6685
refl 19212
law 19215
subst 19214 19149 18974 19150 19216
+ 19184 1
+ 3989 3100
= 19218 19219
+ 7028 1
= 19221 18994
all 19222
spec 23 3986 2633
spec 19223 3097 19224
spec 19220 51 19225
subst 19207 19212 19208 19217 19226
subst 19207 19208 19188 19211 19227
refl 19203
law 19229
subst 19206 19202 19188 19228 19230
+ 19185 1
+ 18981 19218
= 19232 19233
+ 19193 5
+ 19235 1
= 19236 19194
all 19237
spec 23 18966 2633
spec 19238 18967 19239
spec 19234 51 19240
subst 19187 19203 19189 19231 19241
subst 19187 19189 18969 19201 19242
s 18968
= 1 19186
+ 18968 0
s 19246
+ 19185 0
s 19248
= 19249 208
add0 18968
law 19251
refl 19247
law 19253
subst 19250 19246 18968 19252 19254
addS 18968 0
law 19256
subst 19187 19247 19244 19255 19257
refl 19183
law 19259
subst 19245 19183 19244 19258 19260
= 18962 208
= 18961 1
* 1 3097
+ 19264 5
+ 1 19265
* 17 19266
* 5 1575
+ 19268 17
+ 5 19269
* 127 19270
= 19271 1
* 17 19265
+ 70 19273
* 127 19269
+ 163 19275
= 19276 1
+ 3986 19273
+ 3989 19275
= 19279 6685
= 19275 1
* 17 19264
+ 19282 69
* 127 19268
+ 19284 757
= 19285 1
+ 18966 69
+ 18981 757
= 19288 18990
refl 19287
law 19290
subst 19289 69 3097 9495 19291
+ 1 757
= 19285 19293
= 19284 1
* 17 3097
* 1 19296
* 5 18377
= 19298 59
= 18377 1
* 3097 17
spec 12231 17 12232
* 69 17
= 18383 3109
refl 19303
law 19305
subst 19304 69 3097 9495 19306
= 1 18383
spec 12241 17 12242
subst 19308 19303 19296 19309 19306
subst 19300 19303 19301 19307 19310
subst 19300 19301 18965 19302 19311
refl 19297
law 19313
subst 19299 19296 18965 19312 19314
* 3986 3097
spec 10247 3097 10248
* 70 3097
* 163 1575
= 19319 10201
refl 19318
law 19321
subst 19320 70 3986 6692 19322
= 1 19319
spec 10118 3097 10258
subst 19324 19318 19282 19325 19322
subst 19295 19318 19316 19323 19326
subst 19295 19316 19297 19317 19327
subst 19295 19297 18966 19315 19328
refl 19283
law 19330
subst 19294 19282 18966 19329 19331
subst 19286 19287 18979 19292 19332
+ 19268 1
* 127 19334
+ 19284 701
= 19335 19336
spec 17909 19264 17910
spec 19337 5 19338
subst 19281 19283 18979 19333 19339
refl 19278
law 19341
subst 19280 19273 18979 19340 19342
+ 1 19275
= 19276 19344
refl 19274
law 19346
subst 19345 70 3986 6692 19347
subst 19277 19278 18985 19343 19348
spec 17909 1 17910
spec 17144 19265 19350
subst 19272 19274 18985 19349 19351
subst 19272 18985 18968 18999 19352
= 18961 701
= 18960 1
+ 19265 1
+ 19269 5
= 19357 1
+ 19264 13
+ 19268 8
+ 5 19334
= 19360 19361
* 17 2231
+ 19363 8
+ 19363 1
+ 5 19365
= 19364 19366
all 19367
spec 34 19264 2633
spec 19368 1 19369
spec 19362 5 19370
+ 19264 8
+ 19268 18
= 19373 19334
refl 19372
law 19375
subst 19374 8 13 6096 19376
+ 19269 1
+ 19268 25
= 19378 19379
+ 19363 5
+ 19381 1
= 19382 19364
all 19383
spec 23 19264 2633
spec 19384 5 19385
spec 19380 1 19386
subst 19358 19372 19359 19377 19387
subst 19358 19359 19266 19371 19388
= 18960 13
= 18959 1
* 5 6680
* 17 7122
= 19393 1
+ 5 19264
spec 2988 19264 2989
* 5 3986
+ 5988 19397
* 17 3989
+ 9648 19399
= 19400 1
+ 5 19397
+ 17 19399
= 19403 25
= 19399 1
* 64 17
spec 18003 17 18004
* 59 17
* 69 127
= 19409 3109
refl 19408
law 19411
subst 19410 59 64 19046 19412
= 1 19409
spec 84 17 19051
subst 19414 19408 19397 19415 19412
subst 19405 19408 19406 19413 19416
subst 19405 19406 19264 19407 19417
refl 19402
law 19419
subst 19404 19397 19264 19418 19420
+ 1 19399
= 19400 19422
refl 19398
law 19424
subst 19423 5988 5 17154 19425
subst 19401 19402 19395 19421 19426
spec 17161 3986 17162
subst 19394 19398 19395 19427 19428
subst 19394 19395 19265 19396 19429
= 18959 70
refl 803
law 19432
subst 19431 802 6680 6723 19433
subst 19391 19392 19265 19430 19434
refl 804
law 19436
subst 19390 803 19265 19435 19437
subst 19355 19356 19266 19389 19438
refl 805
law 19440
subst 19354 804 19266 19439 19441
subst 19263 19267 18968 19353 19442
refl 806
law 19444
subst 19262 805 18968 19443 19445
subst 18963 19244 19183 19261 19446
subst 18963 19183 18969 19243 19447
subst 18963 18969 808 19182 19448
gen 19449
gen 19450
gen 19451
mp 812 18958 19452
intro 19453
* 14276 5
* 15175 1
s 19456
= 19455 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
= 58 255
imp 19465 89
all 19466
spec 15939 208 2633
spec 475 1 2633
mp 475 19468 19469
= 128 142
imp 19471 89
all 19472
imp 19473 89
spec 10426 127 10427
= 8268 17
spec 817 5 2633
+ 183 5
= 1 19478
= 19478 1
+ 3121 5
= 19481 1
spec 5968 1 5973
subst 19482 5276 6059 6099 19483
= 19478 13
refl 7
law 19486
subst 19485 6 2940 3010 19487
subst 19480 5969 6059 19484 19488
subst 19479 7 6059 19489 19487
subst 8271 6059 7 19490 8278
subst 8271 7 17 2633 19491
mp 19476 19477 19492
intro 19493
mp 819 19475 19494
mp 19474 19495 2633
mp 1406 19470 19496
* 16081 5
s 18881
= 19498 19499
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
* 14276 1
* 14275 14275
* 14275 19508
s 19509
= 19507 19510
imp 19511 89
all 19512
= 371 14275
imp 19514 89
all 19515
imp 19516 89
spec 755 780 2633
= 371 261
imp 19519 89
all 19520
imp 19521 89
imp 692 19522
imp 11266 19523
spec 699 183 2633
spec 19524 255 19525
mp 11262 19526 16692
mp 10500 19527 2633
mp 19517 19518 19528
* 256 506
s 19530
* 19531 5
s 18866
= 19532 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
* 253 17
* 253 16080
* 19541 19542
+ 19543 5
* 16081 19544
= 19545 19499
imp 19546 89
all 19547
imp 19548 89
* 276 14275
* 3899 19550
+ 19551 1
spec 19538 19552 2633
* 14276 19552
* 15175 19551
s 19555
= 19554 19556
spec 19547 19551 2633
= 19545 1
* 14276 19551
+ 19560 19507
* 16081 19543
+ 19562 19498
= 19563 1
+ 19560 19510
* 16080 16080
* 16080 19566
s 19567
+ 19562 19568
= 19569 1
* 889 19551
s 19571
+ 19560 19572
* 15088 19543
s 19574
+ 19562 19575
= 19576 1
+ 14276 889
* 19578 19551
s 19579
+ 16081 15088
* 19581 19543
s 19582
* 1 19543
s 19584
= 19583 19585
= 1 15203
= 15203 1
+ 276 183
* 19589 500
s 19590
+ 253 276
* 19592 391
s 19593
= 19594 1
+ 14275 889
s 19596
= 1 19581
+ 16081 1
+ 16080 1
s 19600
= 19599 19601
spec 11 14275 2633
spec 19602 889 19603
refl 19578
law 19605
subst 19598 19578 19597 19604 19606
= 19594 208
* 19592 1
+ 264 281
= 19609 19610
+ 256 5
* 19612 1
* 256 1
+ 19614 59
= 19613 19615
all 19616
spec 80 276 2633
spec 19617 183 19618
spec 19611 500 19619
refl 19591
law 19621
subst 19608 19590 19596 19620 19622
subst 19595 19597 19578 19607 19623
s 8123
= 15203 19625
+ 276 17
s 19627
= 1 19592
addS 276 17
law 19630
refl 19589
law 19632
subst 19629 19589 19628 19631 19633
= 256 208
+ 253 127
= 1 19636
refl 19627
law 19638
subst 19637 19627 142 2633 19639
refl 253
law 19641
subst 19635 142 19627 19640 19642
subst 17289 19628 19589 19634 19643
refl 15175
law 19645
subst 19626 253 19589 19644 19646
subst 19588 19591 19578 19624 19647
subst 19587 15175 19578 19648 19646
refl 19580
law 19650
subst 19586 19578 15175 19649 19651
+ 19560 19571
s 19653
+ 19562 19574
s 19655
= 19656 208
= 1 19582
* 19581 1
* 16081 1
* 15088 1
+ 19660 19661
= 19659 19662
+ 19531 5
* 19664 1
* 19531 1
+ 19666 59
= 19665 19667
all 19668
spec 80 14276 2633
spec 19669 889 19670
spec 19663 19551 19671
refl 19579
law 19673
subst 19658 19579 19653 19672 19674
refl 19654
law 19676
subst 19657 19653 19579 19675 19677
addS 19560 19571
law 19679
subst 19577 19654 19580 19678 19680
subst 19577 19580 19556 19652 19681
+ 19562 208
= 19569 19683
= 1 19574
= 19574 1
* 183 3899
* 500 19550
* 19687 19688
* 391 19542
* 1 19690
= 19691 19567
* 276 19541
= 1 19693
= 19693 1
* 276 11338
* 276 17
* 253 19697
= 19698 264
refl 19696
law 19700
subst 19699 11338 500 2633 19701
+ 19268 3989
+ 3097 19703
+ 5 19704
= 1 19698
= 19698 1
* 4926 5940
* 4978 17711
= 19709 1
+ 5940 19703
+ 17711 1
+ 17 3100
= 19712 19713
spec 17039 3097 17040
spec 19714 19703 19715
* 51 5940
* 127 5940
+ 19717 19718
* 51 17711
* 142 17711
+ 19720 19721
= 19722 1
+ 5940 19718
+ 17711 19721
= 19725 19712
= 19721 1
+ 3989 19268
spec 7033 19268 7034
* 127 3097
+ 163 19730
* 142 1575
+ 161 19732
= 19733 1
+ 3989 19730
+ 1570 19732
= 19736 7031
= 19732 1
* 5 757
* 17 1438
= 19740 70
refl 19739
law 19742
subst 19741 757 1575 10210 19743
* 3989 17
spec 10115 17 10121
* 163 17
* 161 127
= 19748 3109
refl 19747
law 19750
subst 19749 163 3989 7104 19751
= 1 19748
spec 10130 17 10136
subst 19753 19747 19730 19754 19751
subst 19738 19747 19745 19752 19755
subst 19738 19745 19739 19746 19756
subst 19738 19739 19268 19744 19757
refl 19735
law 19759
subst 19737 19730 19268 19758 19760
+ 1 19732
= 19733 19762
refl 19731
law 19764
subst 19763 163 3989 7104 19765
subst 19734 19735 19728 19761 19766
* 142 25
+ 161 1344
= 19768 19769
* 255 8
+ 1309 1311
= 19771 19772
all 19773
spec 74 127 2633
spec 19774 5 19775
spec 19770 3097 19776
subst 19727 19731 19728 19767 19777
subst 19727 19728 19703 19729 19778
refl 19724
law 19780
subst 19726 19718 19703 19779 19781
+ 1 19721
= 19722 19783
= 19720 1
* 51 3097
+ 372 19786
+ 3129 18455
= 19788 1
+ 5 19786
+ 17 18455
= 19791 25
spec 56 3097 2633
refl 19790
law 19794
subst 19792 19786 3097 19793 19795
+ 1 18455
= 19788 19797
refl 19787
law 19799
subst 19798 372 5 4090 19800
subst 19789 19790 5940 19796 19801
spec 18475 3097 18476
subst 19785 19787 5940 19802 19803
refl 19719
law 19805
subst 19784 19717 5940 19804 19806
subst 19723 19724 19711 19782 19807
spec 18565 5940 18566
subst 19710 19719 19711 19808 19809
subst 19710 19711 19705 19716 19810
* 4926 11338
* 4978 19697
= 19813 18563
= 19697 1
* 3121 5
* 4926 17
= 19817 1
+ 372 69
+ 3129 757
= 19820 1
+ 5 69
+ 17 757
= 19823 25
refl 19822
law 19825
subst 19824 69 3097 9495 19826
= 19820 19293
refl 19819
law 19829
subst 19828 372 5 4090 19830
subst 19821 19822 5940 19827 19831
= 18545 18548
spec 3145 17 3146
spec 19833 5 19834
subst 19818 19819 5940 19832 19835
= 19697 3986
refl 11338
law 19838
subst 19837 183 3121 4968 19839
subst 19815 19816 5940 19836 19840
refl 19812
law 19842
subst 19814 11338 5940 19841 19843
* 1 19697
= 19698 19845
subst 19846 276 4926 18060 19701
subst 19707 19812 19708 19844 19847
subst 19707 19708 19705 19811 19848
subst 19706 19696 19705 19849 19701
+ 5 3989
* 3121 19851
+ 17 1570
* 4926 19853
= 19854 1
+ 3097 19268
+ 19851 19856
+ 1575 19363
+ 19853 19858
= 19859 1
+ 3989 19856
+ 5 19861
+ 1570 19858
+ 17 19863
= 19864 25
= 19863 1
+ 3097 19728
+ 1570 19363
+ 1575 19868
= 19869 3100
refl 19867
law 19871
subst 19870 19728 19703 19729 19872
+ 1570 3100
+ 1575 7031
= 19874 19875
spec 7046 3097 7047
spec 19876 19268 19877
subst 19866 19867 19704 19873 19878
refl 19862
law 19880
subst 19865 19861 19704 19879 19881
+ 19853 1
+ 17 7031
= 19883 19884
spec 17039 3989 17040
spec 19885 19856 19886
subst 19860 19862 19705 19882 19887
* 51 19851
* 17 19851
+ 19889 19890
* 51 19853
* 127 19853
+ 19892 19893
= 19894 1
+ 19851 19890
+ 19853 19893
= 19897 19883
= 19893 1
+ 69 19399
* 127 1570
+ 757 19901
= 19902 1
+ 3097 19399
+ 1575 19901
= 19905 3100
= 19901 1
* 3097 127
spec 12231 127 12232
* 757 142
= 19910 7101
refl 19409
law 19912
subst 19911 69 3097 9495 19913
= 1 19910
spec 12241 127 12242
subst 19915 19409 19399 19916 19913
subst 19907 19409 19908 19914 19917
subst 19907 19908 19268 19909 19918
refl 19904
law 19920
subst 19906 19399 19268 19919 19921
+ 1 19901
= 19902 19923
refl 19900
law 19925
subst 19924 69 3097 9495 19926
subst 19903 19904 19856 19922 19927
* 127 25
+ 757 701
= 19929 19930
spec 17909 5 17910
spec 19931 3989 19932
subst 19899 19900 19856 19928 19933
refl 19896
law 19935
subst 19898 19890 19856 19934 19936
+ 1 19893
= 19894 19938
= 19892 1
+ 372 19111
* 51 1570
+ 3129 19942
= 19943 1
+ 5 19111
+ 17 19942
= 19946 25
spec 56 3989 2633
refl 19945
law 19949
subst 19947 19111 3989 19948 19950
+ 1 19942
= 19943 19952
refl 19941
law 19954
subst 19953 372 5 4090 19955
subst 19944 19945 19851 19951 19956
spec 18475 3989 18476
subst 19940 19941 19851 19957 19958
refl 19891
law 19960
subst 19939 19889 19851 19959 19961
subst 19895 19896 19857 19937 19962
spec 19833 19851 19834
subst 19855 19891 19857 19963 19964
subst 19855 19857 19705 19888 19965
* 3121 3899
* 4926 19541
= 19968 18545
= 19541 1
* 4926 5
* 4978 17
= 19972 1
+ 372 163
+ 3129 161
= 19975 1
+ 5 163
+ 17 161
= 19978 25
refl 19977
law 19980
subst 19979 163 3989 7104 19981
+ 1 161
= 19975 19983
refl 19974
law 19985
subst 19984 372 5 4090 19986
subst 19976 19977 19851 19982 19987
spec 18565 5 18566
subst 19973 19974 19851 19988 19989
= 19541 3986
refl 3899
law 19992
subst 19991 276 4926 18060 19993
subst 19970 19971 19851 19990 19994
refl 19967
law 19996
subst 19969 3899 19851 19995 19997
* 1 19541
= 19693 19999
refl 19687
law 20001
subst 20000 183 3121 4968 20002
subst 19695 19967 19852 19998 20003
subst 19695 19852 19705 19966 20004
subst 19695 19705 19696 19850 20005
subst 19695 19696 14275 19702 20006
subst 19694 19687 14275 20007 20002
* 16080 1
= 20009 19567
= 1 19690
= 19690 1
* 500 276
* 20013 14275
* 391 253
* 20015 16080
* 1 16080
= 20016 20017
spec 8124 276 8125
refl 20014
law 20020
subst 20018 20013 14275 20019 20021
= 1 20016
* 20015 1
* 391 264
= 20024 20025
spec 12136 276 12137
spec 20026 14275 20027
subst 20023 20014 19688 20028 20021
subst 20012 20014 19508 20022 20029
refl 19688
law 20031
subst 20011 19688 19508 20030 20032
refl 19509
law 20034
subst 20010 19508 19688 20033 20035
subst 19692 14275 19687 20008 20036
* 19541 1
* 15088 20038
* 19693 2774
= 20039 20040
* 15134 59
* 261 2868
= 20042 20043
all 20044
* 256 17
* 20046 59
* 572 70
= 20047 20048
all 20049
all 20050
spec 763 183 2633
spec 20051 500 20052
spec 20045 3899 20053
spec 20041 19550 20054
subst 19686 19689 19509 20037 20055
refl 19571
law 20057
subst 19685 19571 19509 20056 20058
refl 19565
law 20060
subst 19684 19509 19571 20059 20061
subst 19570 19573 19556 19682 20062
+ 19562 1
= 19563 20064
refl 19561
law 20066
subst 20065 19507 19510 2633 20067
subst 19564 19565 19556 20063 20068
+ 19543 1
* 16081 20070
+ 19562 19660
= 20071 20072
* 19531 8
+ 19532 19666
= 20074 20075
all 20076
spec 74 14276 2633
spec 20077 19551 20078
spec 20073 1 20079
subst 19559 19561 19556 20069 20080
mp 19557 19558 20081
intro 20082
mp 19549 19553 20083
intro 20084
mp 19540 2633 20085
intro 20086
gen 20087
mp 19513 19529 20088
intro 20089
dne 20090
mp 19506 2633 20091
intro 20092
gen 20093
mp 19467 19497 20094
intro 20095
dne 20096
mp 19464 2633 20097
intro 20098
gen 20099
mp 248 2633 20100
intro 20101
dne 20102
intro 20103
intro 20104
intro 20105
intro 20106
gen 20107
gen 20108
gen 20109
gen 20110
mp 801 19454 20111
intro 20112
* 1438 69
= 20114 1
* 127 83
* 127 69
* 142 20117
= 20118 1
* 127 18002
* 161 163
= 1 20121
spec 10130 70 10136
refl 759
law 20124
subst 20122 759 20120 20123 20125
= 20118 1344
= 20117 1
* 17 163
= 1 20129
= 20129 1
= 20129 70
refl 18002
law 20133
subst 20132 70 3986 6692 20134
subst 20131 19397 19264 19418 20135
subst 20130 18002 19264 20136 20134
* 17 64
= 19730 1
* 1 69
= 19739 59
refl 20140
law 20142
subst 20141 69 3097 9495 20143
* 3986 5
spec 10247 5 10248
* 70 5
= 19747 3986
refl 20147
law 20149
subst 20148 70 3986 6692 20150
= 1 19747
spec 10118 5 10258
subst 20152 20147 20138 20153 20150
subst 20139 20147 20145 20151 20154
subst 20139 20145 20140 20146 20155
subst 20139 20140 19264 20144 20156
= 20117 701
refl 83
law 20159
subst 20158 59 64 19046 20160
subst 20128 20138 19264 20157 20161
subst 20128 19264 18002 20137 20162
refl 20116
law 20164
subst 20127 83 18002 20163 20165
subst 20119 20120 759 20126 20166
spec 18391 59 18392
subst 20115 20116 759 20167 20168
gen 20169
gen 20170
gen 20171
gen 20172
mp 764 20113 20173
intro 20174
* 17 18964
s 20176
= 11341 20177
imp 20178 89
all 20179
imp 20180 89
s 59
* 6 20182
= 20183 750
spec 20179 20182 2633
s 64
* 208 20186
* 1 1
* 1 20188
s 20189
= 20187 20190
* 6 5
s 20192
* 404 20193
= 20194 1
+ 20188 20189
+ 20188 20196
+ 20188 20197
+ 1 20198
+ 1 20199
+ 1 20200
+ 51 20201
+ 51 20202
* 208 208
* 208 20204
s 20205
* 6 6
* 6 20207
s 20208
= 1 20209
= 20209 1
+ 20202 51
+ 748 749
+ 748 20213
+ 748 20214
+ 5 20215
+ 5 20216
+ 5 20217
+ 51 20218
+ 20219 51
= 20220 1
+ 20201 51
+ 51 20222
+ 20218 51
+ 51 20224
= 20225 371
= 20224 1
+ 51 20200
+ 1 20228
spec 5277 20200 5279
+ 20200 51
+ 1 20231
+ 20217 51
+ 5 20233
= 20234 8
= 20233 1
+ 51 20199
+ 1 20237
spec 5277 20199 5279
+ 20199 51
+ 1 20240
+ 20216 51
+ 5 20242
= 20243 8
= 20242 1
+ 51 20198
+ 1 20246
spec 5277 20198 5279
+ 20198 51
+ 1 20249
+ 20215 51
+ 5 20251
= 20252 8
= 20251 1
+ 51 20197
+ 20188 20255
+ 748 371
+ 748 1
+ 51 20258
= 20257 20259
+ 18964 8
+ 18964 1
+ 5 20262
= 20261 20263
all 20264
spec 34 20188 2633
spec 20265 51 20266
spec 20260 20197 20267
+ 20197 51
+ 20188 20269
+ 20214 51
+ 748 20271
= 20272 20258
= 20271 1
+ 51 20196
+ 20188 20275
spec 20260 20196 20267
+ 20196 51
+ 20188 20278
+ 20213 51
+ 748 20280
= 20281 20258
= 20280 1
+ 51 20189
+ 20188 20284
spec 20260 20189 20267
+ 20189 51
+ 20188 20287
+ 749 51
+ 748 20289
= 20290 20258
+ 749 1
+ 1 749
= 20292 20293
spec 15 20189 2633
spec 20294 51 20295
refl 20288
law 20297
subst 20291 20287 20284 20296 20298
+ 20213 1
+ 748 20292
= 20300 20301
+ 18964 5
+ 20303 1
= 20304 20261
all 20305
spec 23 20188 2633
spec 20306 20189 20307
spec 20302 51 20308
subst 20283 20288 20285 20299 20309
subst 20283 20285 20275 20286 20310
refl 20279
law 20312
subst 20282 20278 20275 20311 20313
+ 20214 1
+ 748 20300
= 20315 20316
spec 20306 20196 20307
spec 20317 51 20318
subst 20274 20279 20276 20314 20319
subst 20274 20276 20255 20277 20320
refl 20270
law 20322
subst 20273 20269 20255 20321 20323
+ 20215 1
+ 748 20315
= 20325 20326
spec 20306 20197 20307
spec 20327 51 20328
subst 20254 20270 20256 20324 20329
subst 20254 20256 20246 20268 20330
refl 20250
law 20332
subst 20253 20249 20246 20331 20333
+ 20216 1
+ 5 20325
= 20335 20336
spec 22 20198 5290
spec 20337 51 20338
subst 20245 20250 20247 20334 20339
subst 20245 20247 20237 20248 20340
refl 20241
law 20342
subst 20244 20240 20237 20341 20343
+ 20217 1
+ 5 20335
= 20345 20346
spec 22 20199 5290
spec 20347 51 20348
subst 20236 20241 20238 20344 20349
subst 20236 20238 20228 20239 20350
refl 20232
law 20352
subst 20235 20231 20228 20351 20353
+ 20218 1
+ 5 20345
= 20355 20356
spec 22 20200 5290
spec 20357 51 20358
subst 20227 20232 20229 20354 20359
subst 20227 20229 20202 20230 20360
refl 20223
law 20362
subst 20226 20222 20202 20361 20363
+ 20219 1
+ 51 20355
= 20365 20366
spec 5971 20201 5972
spec 20367 51 20368
subst 20221 20223 20203 20364 20369
s 20202
= 1 20220
+ 20202 0
s 20373
+ 20219 0
s 20375
= 20376 208
add0 20202
law 20378
refl 20374
law 20380
subst 20377 20373 20202 20379 20381
addS 20202 0
law 20383
subst 20221 20374 20371 20382 20384
refl 20212
law 20386
subst 20372 20212 20371 20385 20387
= 20209 208
= 20208 1
+ 1 20188
+ 1 20391
+ 51 20392
* 371 20393
+ 5 748
+ 5 20395
+ 51 20396
* 2940 20397
= 20398 1
+ 1 20197
+ 20393 20400
+ 5 20214
+ 20397 20402
= 20403 1
+ 20392 20400
+ 51 20405
+ 20396 20402
+ 51 20407
= 20408 371
= 20407 1
+ 20391 20400
+ 1 20411
+ 20395 20402
+ 5 20413
= 20414 8
= 20413 1
+ 20188 20400
+ 1 20417
+ 748 20402
+ 5 20419
= 20420 8
+ 748 8
+ 5 20258
= 20422 20423
spec 20265 1 20266
spec 20424 20197 20425
refl 20418
law 20427
subst 20421 20417 20199 20426 20428
+ 20395 1
= 20430 20423
spec 22 20188 5290
spec 20431 20400 20432
subst 20416 20418 20200 20429 20433
refl 20412
law 20435
subst 20415 20411 20200 20434 20436
+ 20396 1
+ 5 20430
= 20438 20439
spec 22 20391 5290
spec 20440 20400 20441
subst 20410 20412 20201 20437 20442
refl 20406
law 20444
subst 20409 20405 20201 20443 20445
+ 20397 1
+ 51 20438
= 20447 20448
spec 5971 20392 5972
spec 20449 20400 20450
subst 20404 20406 20202 20446 20451
* 51 20393
* 1 20393
+ 20453 20454
* 51 20397
* 5 20397
+ 20456 20457
= 20458 1
+ 20393 20454
+ 20397 20457
= 20461 20447
= 20457 1
* 1 20392
+ 52 20464
* 5 20396
+ 5988 20466
= 20467 1
+ 1 20464
+ 5 20466
= 20470 8
= 20466 1
* 1 20391
+ 20188 20473
* 5 20395
+ 748 20475
= 20476 20258
* 5 8
+ 748 59
= 20478 20479
spec 73 1 5998
spec 20480 20188 20481
refl 20474
law 20483
subst 20477 20473 20196 20482 20484
spec 20480 20391 20481
subst 20472 20474 20197 20485 20486
refl 20469
law 20488
subst 20471 20464 20197 20487 20489
+ 1 20466
= 20467 20491
refl 20465
law 20493
subst 20492 52 1 5991 20494
subst 20468 20469 20400 20490 20495
spec 5997 20392 5999
subst 20463 20465 20400 20496 20497
refl 20460
law 20499
subst 20462 20454 20400 20498 20500
+ 1 20457
= 20458 20502
= 20456 1
* 51 20392
+ 6008 20505
* 51 20396
+ 6008 20507
= 20508 1
+ 51 20505
+ 51 20507
= 20511 371
= 20507 1
* 51 20391
+ 55 20514
* 51 20395
+ 372 20516
= 20517 1
+ 1 20514
+ 5 20516
= 20520 8
= 20516 1
* 51 20188
+ 55 20523
* 51 748
+ 372 20525
= 20526 1
+ 1 20523
+ 5 20525
= 20529 8
spec 56 20188 2633
refl 20528
law 20532
subst 20530 20523 20188 20531 20533
+ 1 20525
= 20526 20535
refl 20524
law 20537
subst 20536 55 1 17639 20538
subst 20527 20528 20391 20534 20539
spec 6031 1 6032
spec 6030 20188 20541
subst 20522 20524 20391 20540 20542
refl 20519
law 20544
subst 20521 20514 20391 20543 20545
+ 1 20516
= 20517 20547
refl 20515
law 20549
subst 20548 55 1 17639 20550
subst 20518 20519 20392 20546 20551
spec 6030 20391 20541
subst 20513 20515 20392 20552 20553
refl 20510
law 20555
subst 20512 20505 20392 20554 20556
+ 1 20507
= 20508 20558
refl 20506
law 20560
subst 20559 6008 51 6020 20561
subst 20509 20510 20393 20557 20562
spec 6027 20392 6033
subst 20504 20506 20393 20563 20564
refl 20455
law 20566
subst 20503 20453 20393 20565 20567
subst 20459 20460 20401 20501 20568
spec 3144 20393 4007
subst 20399 20455 20401 20569 20570
subst 20399 20401 20202 20452 20571
* 371 20204
* 2940 20207
= 20574 3142
= 20207 1
* 371 371
* 2940 2940
= 20578 1
+ 371 20391
spec 5970 20391 7069
* 1 371
+ 6025 20582
* 5 2940
+ 5976 20584
= 20585 1
+ 371 20582
+ 2940 20584
= 20588 5969
= 20584 1
+ 52 20188
+ 5988 748
+ 1 748
= 20592 20593
refl 20591
law 20595
subst 20594 52 1 5991 20596
spec 5997 1 5999
subst 20590 20591 20391 20597 20598
refl 20587
law 20600
subst 20589 20582 20391 20599 20601
+ 1 20584
= 20585 20603
= 5976 1
= 6009 1
+ 51 55
= 6012 371
refl 20607
law 20609
subst 20608 55 1 17639 20610
+ 1 372
= 6009 20612
refl 6026
law 20614
subst 20613 6008 51 6020 20615
subst 20606 20607 371 20611 20616
spec 6027 1 6033
subst 20605 6026 371 20617 20618
refl 20583
law 20620
subst 20604 6025 371 20619 20621
subst 20586 20587 20580 20602 20622
spec 3144 371 4007
subst 20579 20583 20580 20623 20624
subst 20579 20580 20393 20581 20625
* 371 208
* 2940 6
= 20628 3142
refl 20627
law 20630
subst 20629 208 371 4032 20631
* 1 6
= 20207 20633
refl 20204
law 20635
subst 20634 208 371 4032 20636
subst 20576 20627 20577 20632 20637
subst 20576 20577 20393 20626 20638
refl 20573
law 20640
subst 20575 20204 20393 20639 20641
* 1 20207
= 20208 20643
refl 20205
law 20645
subst 20644 208 371 4032 20646
subst 20390 20573 20394 20642 20647
subst 20390 20394 20202 20572 20648
refl 20206
law 20650
subst 20389 20205 20202 20649 20651
subst 20211 20371 20212 20388 20652
subst 20211 20212 20203 20370 20653
subst 20210 20206 20203 20654 20651
+ 51 20391
* 7016 20656
+ 51 20395
* 7018 20658
= 20659 1
+ 1 20400
+ 51 20661
+ 20656 20662
+ 5 20402
+ 51 20664
+ 20658 20665
= 20666 1
+ 20391 20662
+ 51 20668
+ 20395 20665
+ 51 20670
= 20671 371
= 20670 1
+ 20188 20662
+ 1 20674
+ 748 20665
+ 5 20676
= 20677 8
= 20676 1
+ 20188 20661
+ 51 20680
+ 748 20664
+ 51 20682
= 20683 371
= 20682 1
spec 20424 20400 20425
subst 20685 20418 20200 20429 20686
refl 20681
law 20688
subst 20684 20680 20200 20687 20689
spec 20260 20661 20267
subst 20679 20681 20228 20690 20691
refl 20675
law 20693
subst 20678 20674 20228 20692 20694
spec 20431 20662 20432
subst 20673 20675 20229 20695 20696
subst 20673 20229 20202 20230 20697
refl 20669
law 20699
subst 20672 20668 20202 20698 20700
+ 20658 1
+ 51 20430
= 20702 20703
spec 5971 20391 5972
spec 20704 20662 20705
subst 20667 20669 20203 20701 20706
* 51 20656
* 371 20656
+ 20708 20709
* 51 20658
* 2940 20658
+ 20711 20712
= 20713 1
+ 20656 20709
+ 20658 20712
= 20716 20702
= 20712 1
+ 1 20196
+ 20656 20719
+ 5 20213
+ 20658 20721
= 20722 1
+ 20391 20719
+ 51 20724
+ 20395 20721
+ 51 20726
= 20727 371
= 20726 1
+ 20188 20719
+ 1 20730
+ 748 20721
+ 5 20732
= 20733 8
spec 20424 20196 20425
refl 20731
law 20736
subst 20734 20730 20400 20735 20737
spec 20431 20719 20432
subst 20729 20731 20661 20738 20739
refl 20725
law 20741
subst 20728 20724 20661 20740 20742
spec 20704 20719 20705
subst 20723 20725 20662 20743 20744
* 1 20656
+ 20708 20746
* 5 20658
+ 20711 20748
= 20749 1
+ 20656 20746
+ 20658 20748
= 20752 20702
= 20748 1
+ 52 20473
+ 5988 20475
= 20756 1
+ 1 20473
+ 5 20475
= 20759 8
refl 20758
law 20761
subst 20760 20473 20196 20482 20762
+ 1 20475
= 20756 20764
refl 20755
law 20766
subst 20765 52 1 5991 20767
subst 20757 20758 20719 20763 20768
spec 5997 20391 5999
subst 20754 20755 20719 20769 20770
refl 20751
law 20772
subst 20753 20746 20719 20771 20773
+ 1 20748
= 20749 20775
= 20711 1
+ 6008 20514
+ 6008 20516
= 20779 1
+ 51 20514
+ 51 20516
= 20782 371
refl 20781
law 20784
subst 20783 20514 20391 20543 20785
= 20779 20547
refl 20778
law 20788
subst 20787 6008 51 6020 20789
subst 20780 20781 20656 20786 20790
spec 6027 20391 6033
subst 20777 20778 20656 20791 20792
refl 20747
law 20794
subst 20776 20708 20656 20793 20795
subst 20750 20751 20720 20774 20796
spec 3144 20656 4007
subst 20718 20747 20720 20797 20798
subst 20718 20720 20662 20745 20799
refl 20715
law 20801
subst 20717 20709 20662 20800 20802
+ 1 20712
= 20713 20804
refl 20710
law 20806
subst 20805 20708 20656 20793 20807
subst 20714 20715 20663 20803 20808
* 7018 1
+ 55 3142
= 20810 20811
spec 3145 371 3146
spec 20812 20656 20813
subst 20660 20710 20663 20809 20814
subst 20660 20663 20203 20707 20815
* 208 1
s 20817
* 7016 20818
* 7018 20193
= 20820 20810
= 20193 1
+ 20391 51
+ 20395 51
= 20824 1
+ 51 20188
+ 1 20826
spec 5277 20188 5279
+ 20188 51
+ 1 20829
+ 748 51
+ 5 20831
= 20832 8
= 20258 20593
spec 15 20188 2633
spec 20834 51 20835
refl 20830
law 20837
subst 20833 20829 20826 20836 20838
spec 20431 51 20432
subst 20825 20830 20827 20839 20840
subst 20825 20827 20656 20828 20841
s 20391
= 1 20824
+ 20391 0
s 20845
+ 20395 0
s 20847
= 20848 208
add0 20391
law 20850
refl 20846
law 20852
subst 20849 20845 20391 20851 20853
addS 20391 0
law 20855
subst 20825 20846 20843 20854 20856
refl 20823
law 20858
subst 20844 20823 20843 20857 20859
= 20193 208
= 20192 1
* 371 1
* 2940 5
= 20864 1
+ 55 20188
+ 372 748
= 20867 20593
refl 20866
law 20869
subst 20868 55 1 17639 20870
spec 3144 1 4007
subst 20865 20866 20391 20871 20872
= 20192 64
refl 20817
law 20875
subst 20874 208 371 4032 20876
subst 20862 20863 20391 20873 20877
refl 20818
law 20879
subst 20861 20817 20391 20878 20880
subst 20822 20843 20823 20860 20881
subst 20822 20823 20656 20842 20882
refl 20819
law 20884
subst 20821 20818 20656 20883 20885
* 1 20193
= 20194 20887
* 7006 20818
refl 20889
law 20890
subst 20888 7006 7016 7095 20891
subst 20195 20819 20657 20886 20892
subst 20195 20657 20203 20816 20893
subst 20195 20203 20206 20655 20894
subst 20191 208 5 13435 20895
mp 20184 20185 20896
intro 20897
mp 20181 2633 20898
intro 20899
gen 20900
mp 211 13428 20901
intro 20902
dne 20903
intro 20904
gen 20905
mp 756 20175 20906
intro 20907
spec 213 1 2633
mp 207 20909 11600
intro 20910
gen 20911
mp 747 20908 20912
intro 20913
= 8 276
imp 20915 89
all 20916
imp 20917 89
imp 20918 731
imp 692 20919
all 20920
imp 20921 735
imp 20922 89
imp 20923 89
imp 692 20924
imp 20925 89
imp 20926 89
all 20927
imp 20928 89
imp 743 20929
all 20930
imp 1194 731
imp 692 20932
all 20933
imp 20934 215
imp 20935 89
imp 20936 89
imp 692 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
ind 743
= 59 183
imp 20944 89
all 20945
imp 20946 89
imp 1194 20947
imp 692 20948
all 20949
imp 117 89
imp 20950 20951
imp 20952 89
imp 20953 89
imp 475 20954
imp 20955 89
spec 20940 208 2633
mp 475 2633 19469
= 371 0
imp 20959 89
all 20960
imp 20961 89
spec 196 0 2633
spec 2973 1 2974
spec 2972 0 20964
mp 692 20965 2633
mp 1194 20966 2633
mp 20962 20963 20967
intro 20968
dne 20969
intro 20970
intro 20971
gen 20972
mp 20950 2633 20973
mp 117 20974 7617
intro 20975
mp 20953 20958 20976
intro 20977
mp 20956 20957 20978
intro 20979
mp 20942 20943 20980
= 8 253
imp 20982 89
all 20983
imp 20984 89
imp 20985 731
imp 692 20986
all 20987
imp 936 89
imp 20988 20989
imp 20990 89
imp 20991 89
imp 692 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
* 5 183
= 371 20998
imp 20999 89
all 21000
imp 21001 89
* 17 276
= 59 21003
imp 21004 89
all 21005
imp 21006 89
imp 20918 21007
imp 692 21008
all 21009
= 128 20998
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
imp 21010 21015
imp 21016 89
imp 21017 89
imp 21002 21018
imp 21019 89
spec 20995 20633 2633
spec 699 1 2633
spec 698 6 21022
mp 692 21023 2633
spec 475 5 2633
mp 11619 21024 21025
mp 21002 2633 21026
imp 3112 89
spec 9633 183 9635
imp 772 399
imp 692 21030
spec 21031 1 2633
mp 692 21032 2633
spec 714 17 10419
spec 224 183 18846
mp 20918 21035 2633
mp 21028 21036 2633
mp 293 21034 21037
mp 727 21033 21038
mp 731 21029 21039
mp 21007 2633 21040
intro 21041
= 64 20998
spec 21005 5 2633
= 3986 21003
subst 1153 1 183 2633 11597
* 1 276
= 281 21047
spec 66 183 2633
spec 21048 5 21049
subst 21045 183 1 21046 21050
mp 21043 21044 21051
intro 21052
mp 21007 2633 21053
intro 21054
mp 21028 21042 21055
intro 21056
dne 21057
intro 21058
intro 21059
gen 21060
mp 21010 2633 21061
= 8 20998
imp 21063 89
all 21064
imp 21065 89
spec 7665 1 7666
spec 16612 20633 21067
mp 136 21068 2633
spec 722 1 2633
spec 721 6 21070
mp 11619 21071 21025
mp 21066 21069 21072
mp 21014 21062 21073
intro 21074
mp 21017 21027 21075
intro 21076
mp 21020 21021 21077
intro 21078
intro 21079
mp 136 2633 2633
intro 21081
intro 21082
mp 736 2633 21083
intro 21084
dne 21085
mp 136 21080 21086
intro 21087
mp 734 2633 2633
intro 21089
intro 21090
mp 736 2633 21091
intro 21092
dne 21093
mp 734 21088 21094
intro 21095
mp 737 2633 2633
intro 21097
intro 21098
mp 739 2633 21099
intro 21100
dne 21101
mp 737 21096 21102
intro 21103
mp 739 2633 15775
intro 21105
dne 21106
mp 692 21104 21107
intro 21108
mp 740 21109 2633
mp 20997 2633 21110
intro 21111
gen 21112
mp 742 2633 21113
intro 21114
dne 21115
intro 21116
gen 21117
mp 20931 20981 21118
gen 21119
mp 745 20914 21120
intro 21121
+ 9648 1
= 21123 69
imp 21124 89
all 21125
imp 21126 89
= 25 9648
imp 21128 89
all 21129
imp 21130 89
= 128 17899
imp 21132 89
all 21133
imp 21134 89
+ 17899 1
= 21136 5
imp 21137 89
all 21138
imp 21139 89
imp 21140 136
imp 21135 21141
spec 16613 5988 16614
spec 21142 59 21143
= 5 5988
imp 1454 136
spec 125 5 2633
spec 21146 5988 21147
= 1 9648
refl 5988
law 21150
subst 21149 5988 5 17154 21151
mp 21145 21148 21152
mp 21131 21144 21153
= 21136 163
imp 21155 89
all 21156
imp 21157 89
imp 692 21158
imp 10303 21159
= 162 1342
imp 21161 89
all 21162
imp 21163 89
imp 123 21164
imp 16661 21165
all 21166
= 10864 163
imp 21168 89
all 21169
imp 21170 89
imp 123 21171
imp 11313 21172
all 21173
all 21174
spec 172 5 2633
spec 21175 5 21176
spec 21167 51 21177
spec 21160 1 21178
mp 10299 21179 10325
mp 692 21180 2633
mp 21127 21154 21181
intro 21182
gen 21183
gen 21184
mp 723 21122 21185
intro 21186
+ 2991 1
= 21188 2987
imp 21189 89
all 21190
imp 21191 89
= 5003 18
imp 21193 89
all 21194
imp 21195 89
imp 21196 16610
all 21197
spec 181 5 2633
spec 21198 1 21199
spec 179 51 21200
= 184 2987
imp 21202 89
all 21203
imp 21204 89
= 21188 183
imp 21206 89
all 21207
imp 21208 89
+ 4954 1
= 21210 276
imp 21211 89
all 21212
imp 21213 89
= 21210 5
imp 21215 89
all 21216
imp 21217 89
imp 7608 21218
imp 21214 21219
+ 4990 1
= 21221 17
imp 21222 89
all 21223
imp 21224 89
= 21221 5
imp 21226 89
all 21227
imp 21228 89
imp 123 21229
imp 21225 21230
all 21231
spec 140 2987 2633
spec 21232 6 21233
spec 21220 4013 21234
= 2987 6
imp 2993 21218
spec 125 2987 2633
spec 21237 6 21238
subst 3112 6 2940 3010 3114
subst 2993 2940 6 21240 2990
mp 21236 21239 21241
mp 21209 21235 21242
= 7 2987
imp 21244 89
all 21245
imp 21246 89
imp 201 7608
imp 11326 21248
spec 15860 208 15861
spec 21249 4013 21250
mp 188 21251 2633
= 208 4013
spec 6482 4013 6483
subst 4016 4013 371 4015 4030
subst 4012 371 4013 21255 4032
mp 21253 21254 21256
mp 21247 21252 21257
mp 21205 21243 21258
mp 21192 21201 21259
intro 21260
gen 21261
gen 21262
mp 716 21187 21263
intro 21264
= 1344 757
imp 21266 89
all 21267
imp 21268 89
* 127 64
= 21270 69
spec 21267 64 2633
* 142 3097
= 21273 1
* 701 5
* 1342 17
= 21276 3986
refl 21275
law 21278
subst 21277 701 17 2633 21279
= 1 21276
spec 10230 5 10231
subst 21281 21275 21270 21282 21279
subst 21274 21275 69 21280 21283
mp 21271 21272 21284
intro 21285
mp 21269 2633 21286
intro 21287
gen 21288
mp 704 2633 21289
intro 21290
dne 21291
intro 21292
gen 21293
gen 21294
gen 21295
mp 713 21265 21296
intro 21297
+ 6008 1
= 21299 69
imp 21300 89
all 21301
imp 21302 89
= 371 6008
imp 21304 89
all 21305
imp 21306 89
= 21299 5
imp 21308 89
all 21309
imp 21310 89
imp 21311 692
imp 21307 21312
spec 2973 6008 2974
spec 21313 59 21314
= 51 6008
imp 8917 692
spec 125 51 2633
spec 21317 6008 21318
= 1 6008
refl 6008
law 21321
subst 21320 6008 51 6020 21322
mp 21316 21319 21323
mp 21307 21315 21324
= 21299 163
imp 21326 89
all 21327
imp 21328 89
imp 692 21329
imp 874 21330
= 16672 1342
imp 21332 89
all 21333
imp 21334 89
imp 123 21335
imp 768 21336
all 21337
spec 16687 5 16688
spec 21338 51 21339
spec 21331 1 21340
mp 688 21341 2633
mp 692 21342 2633
mp 21303 21325 21343
intro 21344
intro 21345
gen 21346
gen 21347
mp 700 21298 21348
intro 21349
= 0 379
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 377 21355
imp 21356 89
= 0 414
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 412 21362
imp 21363 89
imp 1826 21364
imp 1826 89
= 0 428
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 427 21371
imp 21372 89
imp 21366 21373
imp 21374 89
imp 21365 21375
imp 21376 89
imp 15837 21377
imp 390 21378
all 21379
all 21380
imp 21357 89
imp 21381 21382
imp 21383 89
imp 21384 89
imp 21357 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
spec 681 0 2633
* 51 0
s 21392
= 371 21393
imp 21394 89
all 21395
imp 21396 89
* 1 21393
+ 21398 0
= 0 21399
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
imp 21397 21404
imp 21405 89
* 183 0
s 21407
= 7 21408
imp 21409 89
all 21410
imp 21411 89
* 1 21408
+ 21413 5
= 0 21414
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
imp 21412 21419
imp 21420 89
* 406 0
s 21422
= 405 21423
imp 21424 89
all 21425
imp 21426 89
* 1 21423
+ 21428 6
= 0 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 21427 21434
imp 21435 89
imp 1072 21436
= 7 21423
imp 21438 89
all 21439
imp 21440 89
+ 21428 5
= 0 21442
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
imp 21441 21447
imp 21448 89
imp 1073 21449
imp 21450 89
imp 21437 21451
imp 21452 89
imp 21421 21453
imp 390 21454
all 21455
all 21456
imp 21406 89
imp 21457 21458
imp 21459 89
imp 21460 89
imp 21406 21461
imp 21462 89
spec 21388 0 2633
+ 51 0
= 21465 21393
spec 21395 0 2633
= 21465 1
= 1 21393
= 21393 208
mul0 51
law 21471
refl 21393
law 21473
subst 21470 21392 0 21472 21474
subst 21469 21393 51 21475 21474
add0 51
law 21477
subst 21468 51 21393 21476 21478
mp 21466 21467 21479
intro 21480
mp 21397 2633 21481
* 0 21393
+ 21483 0
= 0 21484
spec 21401 0 2633
= 1 21484
= 21484 1
+ 0 0
add0 0
law 21490
= 21484 4018
= 21483 1
* 0 51
spec 49 51 2633
= 21483 48
refl 21483
law 21497
subst 21496 21393 51 21475 21498
subst 21493 21494 0 21495 21499
refl 21484
law 21501
subst 21492 21483 0 21500 21502
subst 21488 21489 0 21491 21503
subst 21487 21484 0 21504 21502
mp 21485 21486 21505
intro 21506
mp 21403 21482 21507
intro 21508
mp 21406 2633 21509
mp 21457 2633 15873
mp 21406 21511 21509
intro 21512
mp 21460 21510 21513
intro 21514
mp 21463 21464 21515
intro 21516
mp 21390 21391 21517
intro 21518
gen 21519
mp 684 21350 21520
intro 21521
imp 1150 119
imp 13770 21523
all 21524
all 21525
imp 653 21526
all 21527
imp 3935 4477
imp 21529 89
imp 21530 89
imp 386 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 3946 119
imp 21539 21540
all 21541
all 21542
ind 653
imp 4458 206
spec 470 17 2633
spec 21545 1 21546
mp 3946 21547 2633
subst 1153 1 0 21548 11597
spec 21545 5 21546
mp 21539 21550 2633
subst 1454 0 1 21549 21551
intro 21552
intro 21553
gen 21554
gen 21555
mp 21543 21544 21556
imp 13708 7859
imp 13773 1454
imp 21559 89
imp 21558 21560
imp 21561 89
imp 21562 89
imp 6251 21563
imp 21564 89
imp 21565 89
all 21566
imp 7813 209
imp 7814 119
imp 21569 89
imp 21568 21570
imp 21571 89
imp 21572 89
imp 8564 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 2073 21578
imp 510 607
all 21580
imp 21581 209
imp 21581 89
imp 21583 119
imp 21584 89
imp 21582 21585
imp 21586 89
imp 21587 89
imp 7367 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 13786 21593
all 21594
spec 624 127 2633
spec 21595 17 21596
spec 21579 5 21597
mp 13770 21598 2633
imp 8986 89
imp 21600 89
imp 8564 21601
imp 21602 89
imp 21603 89
all 21604
imp 8169 209
imp 8170 119
imp 21607 89
imp 21606 21608
imp 21609 89
imp 21610 89
imp 8167 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 5903 21616
imp 4835 587
imp 21618 89
imp 21619 89
imp 386 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
imp 4862 209
imp 4864 119
imp 21630 89
imp 21629 21631
imp 21632 89
imp 21633 89
imp 21628 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 5155 21639
all 21640
spec 624 142 2633
spec 21641 127 21642
spec 21617 5 21643
mp 13657 21644 2633
= 127 17
mp 8986 2633 9113
intro 21647
dne 21648
mp 7814 21649 2633
subst 1222 17 1 21650 5803
imp 7787 2722
imp 21652 89
imp 21653 89
imp 386 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
= 2424 2801
imp 21663 89
all 21664
imp 21665 89
+ 2806 255
= 17 21667
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 21666 21672
imp 21673 89
imp 21674 89
imp 8143 21675
imp 21676 89
imp 21677 89
imp 386 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 8167 1454
imp 21686 21687
imp 9380 119
imp 9026 21689
all 21690
spec 21691 5 2633
spec 21688 1 21692
mp 21662 21693 2633
mp 8564 21694 2633
subst 1454 1 17 21651 21695
imp 7813 8691
imp 7814 1453
imp 21698 89
imp 21697 21699
mp 21698 2633 2633
intro 21701
intro 21702
mp 21700 2633 21703
intro 21704
dne 21705
mp 7814 21706 2633
subst 13062 5 17 21696 21707
mp 21646 2633 21708
intro 21709
mp 8986 2633 9213
intro 21711
dne 21712
mp 7813 21713 2633
subst 1222 17 208 21714 5803
= 183 208
subst 21716 5 1 21695 3114
subst 2939 208 17 21715 21717
mp 21697 2633 2633
intro 21719
intro 21720
mp 21700 2633 21721
intro 21722
dne 21723
mp 7813 21724 2633
subst 13062 6 17 21718 21725
mp 21646 2633 21726
intro 21727
mp 7814 21710 21728
intro 21729
dne 21730
intro 21731
mp 21600 2633 2633
intro 21733
intro 21734
mp 21602 2633 21735
intro 21736
dne 21737
mp 21600 21732 21738
intro 21739
mp 8564 2633 2633
intro 21741
intro 21742
mp 21602 2633 21743
intro 21744
dne 21745
mp 8564 21740 21746
intro 21747
mp 21603 21748 2633
mp 21646 2633 21749
intro 21750
gen 21751
mp 21605 21645 21752
intro 21753
dne 21754
intro 21755
mp 21562 2633 2633
intro 21757
intro 21758
mp 21564 2633 21759
intro 21760
dne 21761
mp 21562 21756 21762
intro 21763
mp 6251 2633 2633
intro 21765
intro 21766
mp 21564 2633 21767
intro 21768
dne 21769
mp 6251 21764 21770
intro 21771
mp 21565 21772 2633
mp 37 2633 21773
intro 21774
gen 21775
mp 21567 21599 21776
intro 21777
dne 21778
intro 21779
intro 21780
gen 21781
gen 21782
intro 21783
gen 21784
mp 21528 21557 21785
gen 21786
mp 655 21522 21787
intro 21788
imp 21567 89
imp 7813 5783
imp 7814 2509
imp 21792 89
imp 21791 21793
imp 21794 89
imp 21795 89
imp 8564 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
s 20046
= 7 21802
imp 21803 89
all 21804
imp 21805 89
* 1 21802
+ 21807 5
= 127 21808
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
imp 21806 21813
imp 21814 89
imp 21815 89
all 21816
imp 14087 89
all 21818
imp 21819 89
all 21820
spec 498 5 2633
spec 21821 1 21822
spec 496 127 21823
imp 8169 10071
imp 8170 13062
imp 21826 89
imp 21825 21827
imp 21828 89
imp 21829 89
imp 8167 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
spec 21833 1 2633
= 142 379
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 377 21841
imp 21842 89
= 500 315
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
imp 313 21848
imp 21849 89
= 500 414
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 412 21855
imp 21856 89
imp 1881 21857
= 500 428
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
imp 427 21863
imp 21864 89
imp 1883 21865
imp 21866 89
imp 21858 21867
imp 21868 89
imp 21850 21869
imp 1830 21870
all 21871
all 21872
= 184 1850
imp 21874 89
all 21875
imp 21876 89
+ 1855 17
= 142 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 21877 21883
imp 21884 89
imp 21885 89
imp 21873 21886
imp 21887 89
imp 21888 89
imp 21843 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
spec 8562 17 2633
= 371 14166
imp 21896 89
all 21897
imp 21898 89
+ 14171 0
= 127 21900
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 21899 21905
imp 21906 89
* 406 142
s 21908
= 405 21909
imp 21910 89
all 21911
imp 21912 89
* 1 21909
+ 21914 6
= 255 21915
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
imp 21913 21920
imp 21921 89
imp 561 21922
= 7 21909
imp 21924 89
all 21925
imp 21926 89
+ 21914 5
= 255 21928
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
imp 21927 21933
imp 21934 89
imp 563 21935
imp 21936 89
imp 21923 21937
imp 21938 89
imp 1045 21939
imp 554 21940
all 21941
all 21942
imp 21943 21816
imp 21944 89
imp 21945 89
imp 21907 21946
imp 21947 89
spec 21892 5 2633
mp 21907 2633 2633
= 444 1934
imp 21951 89
all 21952
imp 21953 89
* 1079 255
s 21955
= 405 21956
imp 21957 89
all 21958
imp 21959 89
* 1 21956
+ 21961 6
= 500 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21960 21967
imp 21968 89
imp 9094 21969
= 7 21956
imp 21971 89
all 21972
imp 21973 89
+ 21961 5
= 500 21975
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
imp 21974 21980
imp 21981 89
imp 9096 21982
imp 21983 89
imp 21970 21984
imp 21985 89
imp 15173 21986
imp 21954 21987
* 406 500
s 21989
= 405 21990
imp 21991 89
all 21992
imp 21993 89
* 1 21990
+ 21995 6
= 391 21996
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 21994 22001
imp 22002 89
imp 2789 22003
= 7 21990
imp 22005 89
all 22006
imp 22007 89
+ 21995 5
= 391 22009
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
imp 22008 22014
imp 22015 89
imp 2791 22016
imp 22017 89
imp 22004 22018
imp 22019 89
imp 903 22020
imp 4776 22021
all 22022
spec 22023 5 2633
spec 21988 1 22024
= 12699 1115
imp 22026 89
all 22027
imp 22028 89
imp 15411 7608
imp 11107 22030
spec 15860 500 15861
spec 22031 501 22032
mp 554 22033 2633
spec 117 500 2633
mp 22029 22034 22035
mp 1119 22025 22036
mp 1045 22037 2633
intro 22038
intro 22039
gen 22040
gen 22041
mp 21943 2633 22042
mp 21815 22043 2633
intro 22044
mp 21945 21950 22045
intro 22046
mp 21948 21949 22047
intro 22048
mp 21894 21895 22049
intro 22050
mp 8564 2633 22051
* 1123 17
s 22053
= 405 22054
imp 22055 89
all 22056
imp 22057 89
* 1 22054
+ 22059 6
= 127 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 22058 22065
imp 22066 89
= 254 22054
imp 22068 89
all 22069
imp 22070 89
+ 22059 142
= 127 22072
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
imp 22071 22077
imp 22078 89
* 1942 127
s 22080
= 2424 22081
imp 22082 89
all 22083
imp 22084 89
* 1 22081
+ 22086 255
= 142 22087
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
imp 22085 22092
imp 22093 89
= 7 22081
imp 22095 89
all 22096
imp 22097 89
+ 22086 5
= 142 22099
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 22098 22104
imp 22105 89
imp 22106 13062
imp 22094 22107
* 4780 142
s 22109
= 184 22110
imp 22111 89
all 22112
imp 22113 89
* 1 22110
+ 22115 17
= 255 22116
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
imp 22114 22121
imp 22122 89
= 7 22110
imp 22124 89
all 22125
imp 22126 89
+ 22115 5
= 255 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22127 22133
imp 22134 89
imp 22135 119
imp 22123 22136
all 22137
imp 15173 119
imp 15161 22139
all 22140
all 22141
= 391 344
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 342 22147
imp 22148 89
= 391 356
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
imp 355 22154
imp 22155 89
imp 22156 119
imp 22149 22157
all 22158
all 22159
all 22160
spec 369 17 2633
spec 22161 5 22162
spec 22142 253 22163
spec 22138 127 22164
spec 22108 208 22165
mp 22079 22166 2633
imp 7813 22067
= 7 22054
imp 22169 89
all 22170
imp 22171 89
+ 22059 5
= 127 22173
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22172 22178
imp 22179 89
imp 7814 22180
imp 22181 89
imp 22168 22182
= 2424 256
imp 22184 89
all 22185
imp 22186 89
= 2456 501
imp 22188 89
all 22189
imp 22190 89
* 501 127
s 22192
= 7 22193
imp 22194 89
all 22195
imp 22196 89
* 1 22193
+ 22198 5
= 142 22199
imp 22200 89
all 22201
imp 22202 89
imp 22203 89
imp 22197 22204
imp 22205 89
= 405 22081
imp 22207 89
all 22208
imp 22209 89
+ 22086 6
= 142 22211
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 22210 22216
imp 22217 89
imp 8169 22218
imp 8170 22106
imp 22220 89
imp 22219 22221
imp 22222 89
imp 22206 22223
imp 22191 22224
imp 1119 21940
all 22226
spec 22227 142 2633
spec 22225 1 22228
spec 107 253 2633
mp 22187 22229 22230
mp 21815 22231 2633
mp 22168 2633 2633
intro 22233
intro 22234
mp 22183 22232 22235
intro 22236
dne 22237
mp 7813 22238 2633
mp 22067 22167 22239
intro 22240
mp 21791 2633 22241
spec 22108 1 22165
mp 22079 22243 2633
mp 22181 2633 2633
intro 22245
intro 22246
mp 22183 22232 22247
intro 22248
dne 22249
mp 7814 22250 2633
mp 22180 22244 22251
intro 22252
mp 21792 22242 22253
intro 22254
mp 21795 22052 22255
intro 22256
mp 21798 21836 22257
intro 22258
mp 21835 2633 22259
intro 22260
gen 22261
mp 21817 21824 22262
intro 22263
dne 22264
intro 22265
mp 538 2633 2633
intro 22267
intro 22268
mp 540 2633 22269
intro 22270
dne 22271
mp 538 22266 22272
intro 22273
mp 522 2633 2633
intro 22275
intro 22276
mp 540 2633 22277
intro 22278
dne 22279
mp 522 22274 22280
intro 22281
mp 541 2633 2633
intro 22283
intro 22284
mp 543 2633 22285
intro 22286
dne 22287
mp 541 22282 22288
intro 22289
mp 543 2633 14907
intro 22291
dne 22292
mp 386 22290 22293
intro 22294
mp 544 22295 2633
mp 21801 2633 22296
intro 22297
gen 22298
mp 546 2633 22299
intro 22300
dne 22301
mp 21790 2633 22302
intro 22303
gen 22304
mp 549 2633 22305
intro 22306
dne 22307
intro 22308
gen 22309
gen 22310
gen 22311
mp 625 21789 22312
intro 22313
imp 331 89
all 22315
+ 851 5
= 22317 17
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
imp 355 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
spec 487 4079 2633
spec 22327 17 22328
imp 363 89
all 22330
imp 22331 89
spec 22330 1 2633
= 22317 255
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
imp 355 22338
imp 22339 89
imp 22340 363
* 781 1
+ 22342 5
= 22343 500
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
imp 13946 22348
imp 22349 89
imp 22350 13955
all 22351
= 324 391
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
imp 313 22357
imp 22358 89
= 391 315
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
imp 313 22364
imp 22365 89
imp 22359 22366
all 22367
all 22368
spec 492 127 2633
spec 22369 17 22370
spec 22352 5 22371
spec 22341 1 22372
mp 331 22373 2633
mp 322 22333 22374
intro 22375
mp 22332 2633 22376
intro 22377
gen 22378
mp 22316 22329 22379
intro 22380
dne 22381
gen 22382
gen 22383
gen 22384
mp 499 22314 22385
intro 22386
mp 313 2633 2633
intro 22388
intro 22389
mp 330 2633 22390
intro 22391
dne 22392
mp 313 2633 22393
mp 328 2633 2633
intro 22395
intro 22396
mp 330 2633 22397
intro 22398
dne 22399
spec 346 1 2633
+ 16555 17
= 22402 42
= 851 343
spec 66 309 2633
spec 22404 1 22405
refl 324
law 22407
subst 22403 323 314 22406 22408
= 1 22402
subst 22410 324 142 2633 22408
subst 11318 324 315 22409 22411
mp 316 22401 22412
intro 22413
mp 348 2633 22414
intro 22415
gen 22416
mp 327 22400 22417
intro 22418
dne 22419
mp 319 22394 22420
intro 22421
intro 22422
gen 22423
gen 22424
gen 22425
gen 22426
mp 493 22387 22427
intro 22428
= 294 183
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 293 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 486 22439
all 22440
= 13440 0
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 13439 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
ind 486
+ 58 0
= 22453 0
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 475 22458
imp 22459 89
spec 22449 0 2633
* 208 0
+ 22462 0
= 22463 0
spec 22455 0 2633
* 6 0
+ 22466 0
= 22467 1
mul0 208
law 22469
add0 22462
law 22471
subst 22468 22462 0 22470 22472
mp 22464 22465 22473
intro 22474
mp 22457 20958 22475
intro 22476
mp 22460 22461 22477
intro 22478
mp 22451 22452 22479
+ 264 5
= 22481 276
imp 22482 89
all 22483
imp 22484 89
imp 22485 89
imp 10418 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
mp 480 2633 2633
intro 22492
intro 22493
mp 482 2633 22494
intro 22495
dne 22496
+ 19614 5
= 22498 253
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 13466 22503
imp 22504 89
imp 22505 89
all 22506
imp 22507 89
= 6 276
imp 22509 89
= 7464 253
imp 22511 89
all 22512
imp 22513 89
+ 264 183
= 22515 276
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
imp 22514 22520
imp 22521 89
spec 22506 6 2633
imp 2939 89
imp 22524 7489
imp 7608 22525
spec 225 6 2633
spec 22526 276 22527
mp 15809 22528 2633
mp 22510 22529 2633
mp 22514 2633 22530
+ 281 6
= 22532 183
spec 22517 1 2633
+ 261 183
= 22535 1
s 294
+ 261 17
s 22538
= 22539 208
refl 22537
law 22541
subst 22540 294 17 2633 22542
addS 281 5
law 22544
subst 22536 22537 183 22543 22545
mp 22533 22534 22546
intro 22547
mp 22519 22531 22548
intro 22549
mp 22522 22523 22550
intro 22551
mp 22508 2633 22552
intro 22553
+ 264 0
= 22555 276
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 11266 22560
imp 22561 89
spec 22506 0 2633
spec 475 127 2633
mp 11266 2633 22564
* 276 208
+ 22566 0
= 22567 183
spec 22557 208 2633
* 253 6
+ 22570 0
= 22571 1
+ 281 276
+ 261 253
= 22574 1
+ 64 1
+ 64 183
= 22576 22577
= 1 253
subst 3112 6 276 2633 3114
refl 276
law 22581
subst 22579 276 6 22580 22582
+ 58 6
refl 22584
law 22585
subst 22578 6 276 22583 22586
subst 22575 22532 183 22546 22587
mulS 276 1
law 22589
add0 22566
law 22591
subst 22572 22566 22573 22590 22592
subst 22572 22573 183 22588 22593
mp 22568 22569 22594
intro 22595
mp 22559 22565 22596
intro 22597
mp 22562 22563 22598
intro 22599
mp 22508 2633 22600
intro 22601
mp 22510 22554 22602
intro 22603
dne 22604
mp 22508 2633 22605
intro 22606
gen 22607
mp 479 22497 22608
intro 22609
dne 22610
intro 22611
mp 293 2633 2633
intro 22613
intro 22614
mp 482 2633 22615
intro 22616
dne 22617
mp 293 22612 22618
mp 22491 2633 22619
intro 22620
gen 22621
mp 485 2633 22622
intro 22623
dne 22624
intro 22625
gen 22626
mp 22441 22480 22627
gen 22628
mp 488 22429 22629
intro 22630
gen 11625
mp 476 22631 22632
intro 22633
= 254 14166
imp 22635 89
all 22636
imp 22637 89
+ 14171 142
= 127 22639
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
imp 22638 22644
imp 22645 89
imp 14179 2509
imp 22646 22647
= 184 14129
imp 22649 89
all 22650
imp 22651 89
+ 14134 17
= 142 22653
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
imp 22652 22658
imp 22659 89
= 7 14129
imp 22661 89
all 22662
imp 22663 89
+ 14134 5
= 142 22665
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 22664 22670
imp 22671 89
imp 22672 119
imp 22660 22673
all 22674
= 500 344
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
imp 342 22680
imp 22681 89
= 500 356
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 355 22687
imp 22688 89
imp 22689 119
imp 22682 22690
all 22691
all 22692
all 22693
spec 369 5 2633
spec 22694 1 22695
spec 367 0 22696
spec 22675 17 22697
spec 22648 0 22698
mp 456 22699 2633
mp 386 22700 2633
intro 22701
mp 456 2633 2633
intro 22703
intro 22704
mp 458 2633 22705
intro 22706
dne 22707
mp 456 22702 22708
intro 22709
mp 443 2633 2633
intro 22711
intro 22712
mp 458 2633 22713
intro 22714
dne 22715
mp 443 22710 22716
intro 22717
mp 459 2633 2633
intro 22719
intro 22720
mp 461 2633 22721
intro 22722
dne 22723
mp 459 22718 22724
intro 22725
mp 461 2633 14907
intro 22727
dne 22728
mp 386 22726 22729
intro 22730
mp 462 22731 2633
mp 1221 2633 22732
intro 22733
gen 22734
mp 464 2633 22735
intro 22736
dne 22737
mp 1241 2633 22738
intro 22739
gen 22740
mp 467 2633 22741
intro 22742
dne 22743
intro 22744
gen 22745
gen 22746
mp 471 22634 22747
intro 22748
+ 851 17
= 22750 255
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
imp 342 22755
imp 22756 89
+ 16714 127
= 22758 500
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 16536 22763
imp 22764 89
= 7 3960
imp 22766 89
all 22767
imp 22768 89
+ 16714 5
= 22770 500
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
imp 22769 22775
imp 22776 89
imp 22777 1454
imp 22765 22778
+ 16726 17
= 22780 391
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 15946 22785
imp 22786 89
= 7 15942
imp 22788 89
all 22789
imp 22790 89
+ 16726 5
= 22792 391
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 22791 22797
imp 22798 89
imp 22799 119
imp 22787 22800
all 22801
= 282 506
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
imp 280 22807
imp 22808 89
= 294 506
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
imp 293 22814
imp 22815 89
imp 22816 119
imp 22809 22817
all 22818
all 22819
spec 306 142 2633
spec 22820 308 22821
spec 22802 5 22822
spec 22779 1 22823
+ 15920 5
= 500 22825
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
imp 22769 22830
imp 22831 89
imp 22832 22777
+ 16748 5
= 22834 391
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
imp 894 22839
imp 22840 89
imp 903 22841
all 22842
= 506 315
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
imp 313 22848
imp 22849 89
= 324 506
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
imp 313 22855
imp 22856 89
imp 22850 22857
all 22858
all 22859
spec 335 142 2633
spec 22860 127 22861
spec 22843 17 22862
spec 22833 5 22863
mp 351 22864 2633
mp 22757 22824 22865
spec 22833 1 22863
mp 363 22867 2633
mp 22340 22866 22868
intro 22869
intro 22870
gen 22871
gen 22872
gen 22873
gen 22874
gen 22875
mp 370 22749 22876
intro 22877
mp 321 2633 22390
intro 22879
dne 22880
mp 313 2633 22881
spec 22752 1 2633
= 22402 1
subst 22884 315 142 16480 22409
mp 325 22883 22885
intro 22886
mp 22754 2633 22887
intro 22888
gen 22889
mp 318 16473 22890
intro 22891
dne 22892
mp 328 22882 22893
intro 22894
intro 22895
gen 22896
gen 22897
gen 22898
gen 22899
mp 336 22878 22900
intro 22901
imp 266 89
all 22903
= 262 22538
= 5246 3125
= 142 127
imp 22906 22907
spec 11437 17 11438
spec 22908 261 22909
+ 20046 142
= 22911 1
= 500 1
+ 19614 127
+ 20046 127
= 22914 22915
imp 727 1454
imp 136 22917
spec 229 5 2633
spec 22918 1 22919
= 444 256
imp 22921 89
all 22922
imp 22923 89
= 254 501
imp 22925 89
all 22926
imp 22927 89
+ 572 127
= 22929 500
+ 19614 142
= 22931 500
imp 22932 219
imp 22930 22933
imp 22928 22934
= 2424 1115
imp 22936 89
all 22937
imp 22938 89
+ 1849 142
= 22940 391
* 501 1
+ 22942 255
= 22943 391
imp 22944 219
imp 22941 22945
imp 22939 22946
all 22947
= 2456 1934
imp 22949 89
all 22950
imp 22951 89
+ 2707 255
= 22953 506
* 1115 1
+ 22955 17
= 22956 506
imp 22957 219
imp 22954 22958
imp 22952 22959
all 22960
all 22961
= 254 4772
imp 22963 89
all 22964
imp 22965 89
+ 2800 127
= 22967 555
* 1934 1
+ 22969 17
= 22970 555
imp 22971 219
imp 22968 22972
imp 22966 22973
all 22974
all 22975
all 22976
all 11367
spec 274 255 2633
spec 22978 142 22979
spec 22977 17 22980
spec 22962 127 22981
spec 22948 1 22982
spec 22935 5 22983
mp 22924 22984 2633
mp 266 22985 2633
mp 263 22986 2633
mp 123 22920 22987
= 2424 501
imp 22989 89
all 22990
imp 22991 89
= 22911 500
= 22914 500
imp 22994 727
imp 22993 22995
imp 22992 22996
= 2456 1115
imp 22998 89
all 22999
imp 23000 89
+ 1849 255
= 23002 391
+ 22942 142
= 23004 391
imp 23005 219
imp 23003 23006
imp 23001 23007
all 23008
= 11411 1934
imp 23010 89
all 23011
imp 23012 89
+ 2707 500
= 23014 506
imp 23015 22958
imp 23013 23016
all 23017
all 23018
spec 22977 127 22980
spec 23019 17 23020
spec 23009 5 23021
spec 22997 1 23022
mp 260 23023 2633
mp 263 23024 2633
mp 266 23025 2633
mp 219 22988 23026
subst 1242 5 1 23027 4887
subst 1153 1 5 23028 11597
refl 22538
law 23030
subst 22916 5 1 23029 23031
= 1 22929
refl 265
law 23034
subst 23033 265 255 2633 23035
subst 22913 265 22538 23032 23036
subst 22912 255 22538 23037 2633
mp 22905 22910 23038
mp 21646 2633 23039
intro 23040
gen 23041
mp 22904 2633 23042
intro 23043
dne 23044
mp 37 2633 23045
intro 23046
gen 23047
mp 285 2633 23048
intro 23049
dne 23050
intro 23051
mp 298 2633 2633
intro 23053
intro 23054
mp 300 2633 23055
intro 23056
dne 23057
mp 298 23052 23058
intro 23059
mp 300 2633 22615
intro 23061
dne 23062
mp 293 23060 23063
intro 23064
mp 301 23065 2633
intro 23066
mp 286 2633 2633
intro 23068
intro 23069
mp 288 2633 23070
intro 23071
dne 23072
mp 286 23067 23073
intro 23074
intro 13482
intro 23076
mp 288 2633 23077
intro 23078
dne 23079
mp 280 23075 23080
intro 23081
mp 289 23082 2633
intro 23083
intro 23084
gen 23085
gen 23086
gen 23087
gen 23088
mp 307 22902 23089
intro 23090
s 22911
+ 23092 1
= 23093 22911
imp 23094 89
all 23095
imp 23096 89
spec 196 262 2633
+ 22929 1
= 23099 22911
imp 23100 89
all 23101
imp 23102 89
= 23093 22929
imp 23104 89
all 23105
imp 23106 89
+ 22192 255
s 23108
+ 23109 1
* 501 17
+ 23111 142
= 23110 23112
imp 23113 89
all 23114
imp 23115 89
+ 23112 1
= 23117 5
imp 23118 89
all 23119
imp 23120 89
= 23110 5
imp 23122 89
all 23123
imp 23124 89
imp 23121 23125
imp 23116 23126
* 1115 142
+ 23128 500
s 23129
+ 23130 1
= 23131 17
imp 23132 89
all 23133
imp 23134 89
= 23131 5
imp 23136 89
all 23137
imp 23138 89
imp 123 23139
imp 23135 23140
all 23141
s 262
spec 140 23143 2633
spec 23142 265 23144
spec 23127 262 23145
+ 20046 256
+ 23147 1
= 23148 22929
imp 23149 89
all 23150
imp 23151 89
= 23093 23147
imp 23153 89
all 23154
imp 23155 89
+ 22192 501
= 23110 23157
imp 23158 89
all 23159
imp 23160 89
+ 23157 1
= 23162 5
imp 23163 89
all 23164
imp 23165 89
imp 23166 23125
imp 23161 23167
spec 23142 22574 23144
spec 23168 265 23169
+ 20046 253
+ 23171 1
= 23172 23147
imp 23173 89
all 23174
imp 23175 89
= 23093 23171
imp 23177 89
all 23178
imp 23179 89
+ 22192 256
= 23110 23181
imp 23182 89
all 23183
imp 23184 89
+ 23181 1
= 23186 5
imp 23187 89
all 23188
imp 23189 89
imp 23190 23125
imp 23185 23191
+ 261 276
spec 23142 23193 23144
spec 23192 22574 23194
= 23143 23193
= 23092 1
imp 23197 23125
spec 125 23143 2633
spec 23198 23193 23199
= 1 23171
addS 261 127
law 23202
refl 23193
law 23204
subst 23201 23193 23143 23203 23205
mp 23196 23200 23206
mp 23180 23195 23207
+ 20046 1
= 23209 20046
imp 23210 89
all 23211
imp 23212 89
+ 22192 1
= 23214 22192
imp 23215 89
all 23216
imp 23217 89
+ 22192 5
= 23186 23219
imp 23220 89
all 23221
imp 23222 89
imp 11499 23223
imp 23218 23224
+ 23128 1
= 23226 23128
imp 23227 89
all 23228
imp 23229 89
+ 23128 17
+ 23231 1
+ 23128 5
= 23232 23233
imp 23234 89
all 23235
imp 23236 89
imp 123 23237
imp 23230 23238
all 23239
+ 14759 1
= 23241 127
imp 23242 89
all 23243
imp 23244 89
+ 14759 17
+ 23246 1
= 23247 150
imp 23248 89
all 23249
imp 23250 89
imp 123 23251
imp 23245 23252
all 23253
all 23254
spec 159 261 2633
spec 23255 261 23256
spec 23240 276 23257
spec 23225 253 23258
spec 107 261 2633
mp 23213 23259 23260
mp 260 23261 2633
mp 23176 23208 23262
mp 23156 23170 23263
+ 572 1
= 23265 22929
imp 23266 89
all 23267
imp 23268 89
= 23148 572
imp 23270 89
all 23271
imp 23272 89
= 23162 23111
imp 23274 89
all 23275
imp 23276 89
+ 23111 1
= 23278 5
imp 23279 89
all 23280
imp 23281 89
imp 23282 23166
imp 23277 23283
+ 23128 1115
+ 23285 1
= 23286 17
imp 23287 89
all 23288
imp 23289 89
= 23286 5
imp 23291 89
all 23292
imp 23293 89
imp 123 23294
imp 23290 23295
all 23296
spec 140 22574 2633
spec 23297 264 23298
spec 23284 265 23299
* 256 183
+ 23301 1
= 23302 572
imp 23303 89
all 23304
imp 23305 89
= 23148 23301
imp 23307 89
all 23308
imp 23309 89
* 501 276
= 23162 23311
imp 23312 89
all 23313
imp 23314 89
+ 23311 1
= 23316 5
imp 23317 89
all 23318
imp 23319 89
imp 23320 23166
imp 23315 23321
spec 23297 22570 23298
spec 23322 264 23323
= 22574 22570
= 23147 1
imp 23326 23166
spec 125 22574 2633
spec 23327 22570 23328
= 1 23301
mulS 253 5
law 23331
refl 22570
law 23333
subst 23330 22570 22574 23332 23334
mp 23325 23329 23335
mp 23310 23324 23336
= 23316 1849
imp 23338 89
all 23339
imp 23340 89
imp 7608 23341
imp 22191 23342
= 11411 1115
imp 23344 89
all 23345
imp 23346 89
* 1115 17
+ 23348 1
= 23349 2707
imp 23350 89
all 23351
imp 23352 89
imp 123 23353
imp 23347 23354
all 23355
= 14659 127
imp 23357 89
all 23358
imp 23359 89
* 1934 17
+ 23361 1
= 23362 163
imp 23363 89
all 23364
imp 23365 89
imp 123 23366
imp 23360 23367
all 23368
all 23369
spec 172 253 2633
spec 23370 253 23371
spec 23356 6 23372
spec 23343 1 23373
mp 22187 23374 22230
mp 201 23375 2633
mp 23306 23337 23376
mp 23273 23300 23377
= 265 265
spec 23267 17 2633
mp 23379 23380 23035
intro 23381
mp 23269 23378 23382
mp 23152 23264 23383
mp 23107 23146 23384
= 265 262
= 22929 1
imp 23387 23121
spec 125 265 2633
spec 23388 262 23389
= 1 22911
refl 262
law 23392
subst 23391 262 255 2633 23393
subst 23387 255 262 23394 2633
mp 23386 23390 23395
mp 23103 23385 23396
mp 23097 23098 23397
intro 23398
imp 219 89
spec 251 1 2633
spec 250 5 23401
mp 23400 23402 2633
mp 201 23399 23403
intro 23404
dne 23405
intro 23406
intro 23407
intro 23408
gen 23409
gen 23410
gen 23411
gen 23412
gen 23413
gen 23414
mp 275 23091 23415
intro 23416
imp 1153 89
spec 224 5 18846
mp 219 23419 13193
spec 21146 1 21147
subst 1153 1 5 2633 11597
mp 119 23421 23422
mp 123 2633 23423
intro 23424
mp 23418 23420 23425
intro 23426
gen 23427
gen 23428
mp 252 23417 23429
intro 23430
imp 132 89
= 236 235
= 235 10080
imp 23434 10470
imp 19474 23435
= 10080 236
imp 23437 1453
imp 16610 23438
all 23439
spec 241 5 2633
spec 23440 17 23441
spec 23436 1 23442
imp 20989 772
spec 221 17 2633
spec 23444 5 23445
mp 23432 23446 2633
mp 779 23443 23447
= 1 5920
refl 235
law 23450
subst 23449 235 236 2633 23451
mp 23433 23448 23452
subst 1242 5 17 23453 4887
mp 37 2633 23454
intro 23455
= 10080 235
imp 23457 21646
imp 147 23458
* 142 208
= 23460 236
imp 23461 11078
imp 7658 23462
all 23463
spec 241 17 2633
spec 23464 5 23465
spec 23459 1 23466
mp 132 23467 2633
mp 237 23468 2633
mp 37 2633 23469
intro 23470
mp 23432 23456 23471
intro 23472
dne 23473
intro 23474
gen 23475
gen 23476
gen 23477
mp 245 23431 23478
intro 23479
= 20633 0
= 142 143
= 1 17292
refl 4534
law 23484
subst 23483 4534 127 10815 23485
subst 23482 0 1 11598 23486
subst 13062 128 17 2633 23487
intro 23488
= 22576 0
= 6070 0
imp 23491 206
spec 233 64 2633
spec 23492 1 23493
+ 3097 5
= 23495 1
= 1 20998
mulS 1 5
law 23498
refl 20633
law 23500
subst 23497 20633 22576 23499 23501
subst 23496 20633 0 2633 23502
mp 23490 23494 23503
mp 206 23489 23504
intro 23505
+ 5920 20633
+ 5920 0
= 23507 23508
+ 1 20998
= 23510 4018
= 20998 0
imp 23511 23512
+ 1 21003
= 23514 13
= 21003 5
imp 23515 23516
all 23517
spec 46 20633 2633
spec 23518 0 23519
spec 23513 5920 23520
* 142 183
+ 23522 20998
= 23523 1
* 128 6
* 5002 183
= 23526 1
* 17 6
* 127 183
= 23529 1
+ 23522 0
= 1 23531
add0 5920
law 23533
refl 23508
law 23535
subst 23532 23508 5920 23534 23536
= 1 23522
refl 5920
law 23539
subst 23538 5920 23528 2633 23540
subst 23530 5920 23508 23537 23541
= 23526 5922
refl 23525
law 23544
subst 23543 128 17 2633 23545
subst 23527 23528 23508 23542 23546
+ 3989 127
+ 64 23548
+ 1 23549
= 1 23526
* 3125 2940
* 5271 3121
= 23553 1
+ 5938 23548
+ 5940 1
= 23556 6071
spec 22 64 5290
spec 23557 23548 23558
* 127 2940
+ 5977 23560
* 142 3121
+ 5980 23562
= 23563 1
+ 5938 23560
+ 5940 23562
= 23566 23556
= 23562 1
spec 5247 3989 5248
+ 17899 163
+ 9676 161
= 23571 1
+ 127 163
+ 142 161
= 23574 143
refl 23573
law 23576
subst 23575 163 3989 7104 23577
= 23571 19983
spec 53 127 2633
refl 23570
law 23581
subst 23579 17899 127 23580 23582
subst 23572 23573 3990 23578 23583
* 142 371
+ 9676 1344
= 23585 23586
spec 19774 51 19775
spec 23587 5 23588
subst 23568 23570 3990 23584 23589
subst 23568 3990 23548 23569 23590
refl 23565
law 23592
subst 23567 23560 23548 23591 23593
+ 1 23562
= 23563 23595
refl 23561
law 23597
subst 23596 5977 5938 6001 23598
subst 23564 23565 23555 23594 23599
* 5271 1
+ 59 1344
= 23601 23602
spec 79 127 17202
spec 23603 2940 23604
subst 23554 23561 23555 23600 23605
subst 23554 23555 23550 23559 23606
* 3125 6
* 5271 183
= 23609 23601
refl 23608
law 23611
subst 23610 6 2940 3010 23612
subst 23543 128 3125 5249 23545
subst 23527 23608 23552 23613 23614
subst 23527 23552 23550 23607 23615
subst 23551 23525 23550 23616 23545
+ 23548 5938
+ 1570 142
+ 23619 5940
= 23620 1
+ 64 127
+ 1 23622
+ 3989 23623
+ 3097 142
+ 5 23625
+ 1570 23626
= 23627 1
+ 3989 23622
+ 1 23629
+ 1570 23625
+ 5 23631
= 23632 8
+ 1570 6070
+ 3097 7031
= 23634 23635
spec 7046 64 7047
spec 23636 127 23637
refl 23630
law 23639
subst 23633 23629 23549 23638 23640
spec 7046 1 7047
spec 18995 23622 23642
subst 23628 23630 23550 23641 23643
+ 127 5938
+ 3989 23645
+ 142 5940
+ 1570 23647
= 23648 7031
= 23647 1
+ 127 64
+ 1 23651
+ 142 3097
+ 5 23653
= 23654 8
spec 5247 64 5248
refl 23652
law 23657
subst 23655 23651 23622 23656 23658
spec 4985 64 17515
subst 23650 23652 23623 23659 23660
refl 23646
law 23662
subst 23649 23645 23623 23661 23663
+ 23619 1
+ 1570 143
= 23665 23666
+ 2234 5
+ 23668 1
= 23669 7042
all 23670
spec 23 3989 2633
spec 23671 127 23672
spec 23667 5938 23673
subst 23621 23646 23624 23664 23674
subst 23621 23624 23550 23644 23675
+ 23548 20633
+ 23619 20998
= 23678 23665
= 20998 1
= 20998 59
subst 23681 6 2940 3010 23501
subst 23680 5977 5938 6001 23682
refl 23677
law 23684
subst 23679 20633 5938 23683 23685
= 23523 23510
= 23522 1
= 23522 1344
subst 23689 6 2940 3010 23540
subst 23688 23560 23548 23591 23690
refl 23507
law 23692
subst 23687 5920 23548 23691 23693
subst 23524 23677 23618 23686 23694
subst 23524 23618 23550 23676 23695
subst 23524 23550 23525 23617 23696
subst 23524 23525 23508 23547 23697
mp 23509 23521 23698
mp 23481 23506 23699
mp 21646 2633 23700
intro 23701
gen 23702
mp 131 2633 23703
intro 23704
dne 23705
intro 23706
intro 23707
gen 23708
gen 23709
gen 23710
mp 242 23480 23711
intro 23712
= 9220 0
= 208 0
imp 23714 23715
imp 232 23716
all 23717
= 4018 0
imp 23719 11577
ind 232
mp 23720 23721 11592
= 9 0
nz 8
law 23724
addS 5 1
law 23726
subst 9222 9220 9 23727 9226
subst 9219 9220 0 2633 23728
mp 23723 23725 23729
intro 23730
dne 23731
intro 23732
intro 23733
gen 23734
mp 23718 23722 23735
gen 23736
mp 234 23713 23737
intro 23738
spec 15860 1 15861
spec 7610 5 23740
spec 14544 1 14545
mp 123 23742 2633
mp 202 23743 2633
mp 201 23741 23744
mp 219 23745 2633
mp 15846 15847 23746
intro 23747
dne 23748
intro 23749
intro 23750
gen 23751
gen 23752
mp 230 23739 23753
intro 23754
mp 207 20909 2633
= 254 127
imp 23757 89
all 23758
imp 23759 89
spec 23758 1 2633
+ 253 5
= 23762 1
= 1 148
refl 150
law 23765
subst 23764 150 17 2633 23766
subst 1222 17 150 23767 5803
= 23762 143
+ 4926 1
+ 4978 5
= 23771 1
+ 4978 1
= 23773 5254
spec 5971 127 5972
spec 23774 1 23775
subst 23772 4981 5238 5252 23776
= 23762 13
refl 444
law 23779
subst 23778 276 4926 18060 23780
subst 23763 23770 5238 23777 23781
subst 23763 5238 5235 5269 23782
subst 23769 208 5 13435 23783
subst 23763 150 17 23768 23784
mp 7601 23761 23785
intro 23786
mp 23760 2633 23787
intro 23788
gen 23789
mp 211 23756 23790
intro 23791
dne 23792
mp 7604 2633 23793
intro 23794
= 127 128
subst 23796 0 1 11598 4540
subst 2509 25 5 2633 23797
mp 37 2633 23798
intro 23799
dne 23800
mp 7604 2633 23801
intro 23802
mp 207 23795 23803
intro 23804
dne 23805
mp 7604 2633 23806
intro 23807
gen 23808
mp 122 2633 23809
intro 23810
dne 23811
intro 23812
intro 23813
gen 23814
gen 23815
mp 226 23755 23816
intro 23817
imp 201 89
= 8 183
imp 23820 89
all 23821
imp 23822 89
imp 23819 23823
all 23824
imp 221 23825
all 23826
imp 112 89
imp 23828 1194
all 23829
ind 221
mp 112 2633 7680
intro 23832
dne 23833
intro 23834
gen 23835
mp 23830 23831 23836
spec 189 17 7615
spec 23444 1 2633
imp 936 11294
spec 190 17 2633
spec 23840 1 23841
mp 136 23842 2633
subst 11270 208 5 13435 23843
mp 7604 2633 23844
intro 23845
mp 735 23839 23846
mp 727 23838 23847
subst 20985 208 5 13435 23848
mp 10334 2633 23849
intro 23850
gen 23851
mp 211 23756 23852
intro 23853
dne 23854
mp 23823 2633 23855
intro 23856
spec 112 6 2633
subst 20918 0 1 11598 23858
mp 23823 2633 23859
intro 23860
mp 207 23857 23861
intro 23862
dne 23863
intro 23864
gen 23865
intro 23866
gen 23867
mp 23827 23837 23868
mp 222 23818 23869
intro 23870
imp 23715 89
= 6 208
imp 23873 89
all 23874
imp 23875 89
imp 23872 23876
imp 213 23877
all 23878
imp 11577 89
= 0 208
imp 23881 89
all 23882
imp 23883 89
imp 23880 23884
ind 213
mp 11577 2633 7683
intro 23887
dne 23888
intro 23889
mp 23885 23886 23890
= 208 208
spec 23874 1 2633
refl 208
law 23894
mp 23892 23893 23895
intro 23896
intro 23897
intro 23898
gen 23899
mp 23879 23891 23900
mp 214 23871 23901
intro 23902
mp 201 23741 2633
spec 125 1 2633
spec 124 5 23905
subst 1242 5 1 2633 4887
mp 1153 23906 23907
mp 219 23904 23908
mp 15846 15847 23909
intro 23910
intro 23911
gen 23912
gen 23913
mp 205 23903 23914
intro 23915
nz 1
law 23917
= 9220 2994
= 6126 4018
imp 23920 7508
+ 1 183
= 23922 13
= 183 5
imp 23923 23924
all 23925
spec 46 208 2633
spec 23926 0 23927
spec 23921 5 23928
subst 19480 5 2994 4544 2633
subst 9223 6059 7 19490 9228
subst 9223 7 2994 23930 23931
mp 23919 23929 23932
mp 23715 23918 23933
mp 89 2633 23934
intro 23935
gen 23936
mp 194 2633 23937
intro 23938
dne 23939
intro 23940
gen 23941
mp 197 23916 23942
intro 23943
spec 11324 1 2633
+ 276 5
= 23946 208
= 1 150
refl 25
law 23949
subst 23948 25 5 2633 23950
subst 1242 5 25 23951 4887
= 23946 1
+ 51 42
s 25
s 150
= 1 23956
= 23956 1
+ 42 51
+ 3107 51
= 23960 1
+ 1 3121
spec 5277 17 5279
+ 1 2991
+ 5 4954
= 23965 8
refl 23964
law 23967
subst 23966 2991 3121 4953 23968
+ 3107 1
= 23970 5956
spec 22 17 5290
spec 23971 51 23972
subst 23961 23964 23962 23969 23973
subst 23961 23962 23954 23963 23974
s 42
= 1 23960
+ 42 0
s 23978
+ 3107 0
s 23980
= 23981 208
add0 42
law 23983
refl 23979
law 23985
subst 23982 23978 42 23984 23986
addS 42 0
law 23988
subst 23961 23979 23976 23987 23989
refl 23959
law 23991
subst 23977 23959 23976 23990 23992
= 23956 208
refl 23955
law 23995
subst 23994 25 42 12502 23996
subst 23958 23976 23959 23993 23997
subst 23958 23959 23954 23975 23998
subst 23957 23955 23954 23999 23996
+ 4926 5
= 24001 1
+ 51 150
= 24003 371
refl 5967
law 24005
subst 24004 25 42 12502 24006
= 23770 4981
spec 5971 17 5972
spec 24008 1 24009
subst 24002 5967 23954 24007 24010
= 23946 13
refl 184
law 24013
subst 24012 183 3121 4968 24014
subst 23953 5966 23954 24011 24015
subst 23953 23954 23955 24000 24016
subst 23947 25 5 23952 24017
mp 185 23945 24018
intro 24019
mp 11326 2633 24020
intro 24021
gen 24022
mp 122 2633 24023
intro 24024
dne 24025
intro 24026
gen 24027
gen 24028
mp 191 23944 24029
intro 24030
spec 145 1 2633
+ 128 5
= 24033 18
= 5003 128
= 5002 127
imp 24035 24036
= 15328 8
= 15327 5
imp 24038 24039
all 24040
spec 40 128 2633
spec 24041 17 24042
spec 24037 5 24043
+ 5002 17
= 24045 1
+ 1 3107
+ 148 5
= 1 24048
= 24048 1
+ 4920 5
= 24051 1
+ 5 3125
spec 32 127 5960
+ 17 5002
= 24055 25
refl 5956
law 24057
subst 24056 128 3125 5249 24058
+ 4920 1
+ 17 143
= 24060 24061
spec 17039 127 17040
spec 24062 1 24063
subst 24052 5956 24053 24059 24064
subst 24052 24053 24047 24054 24065
= 24048 13
refl 174
law 24068
subst 24067 150 3107 12789 24069
subst 24050 23970 24047 24066 24070
subst 24049 174 24047 24071 24069
+ 3125 5
+ 5271 17
= 24074 1
+ 1 150
+ 5 148
= 24077 8
refl 24076
law 24079
subst 24078 150 3107 12789 24080
spec 5289 5 5291
subst 24075 24076 24047 24081 24082
= 24045 42
refl 24033
law 24085
subst 24084 128 3125 5249 24086
subst 24046 24073 24047 24083 24087
subst 24046 24047 174 24072 24088
subst 24046 174 18 2633 24089
mp 24034 24044 24090
mp 129 24032 24091
intro 24092
mp 147 2633 24093
intro 24094
gen 24095
mp 177 2633 24096
intro 24097
dne 24098
intro 24099
gen 24100
gen 24101
gen 24102
mp 182 24031 24103
intro 24104
+ 3206 1
= 24106 161
imp 24107 89
all 24108
imp 24109 89
+ 3281 1
= 24111 3206
imp 24112 89
all 24113
imp 24114 89
+ 3989 1344
+ 3206 24116
= 24117 161
spec 24113 24116 2633
+ 1570 64
+ 3281 24120
= 24121 3109
= 1 16932
refl 856
law 24124
subst 24123 856 142 2633 24125
subst 2676 142 856 24126 3117
* 16932 5
+ 1570 24128
+ 3281 24129
* 16932 1
= 24130 24131
= 1 5002
subst 24133 128 17 2633 5075
subst 1222 17 128 24134 5803
= 24130 1
+ 3989 2234
+ 10099 24137
+ 64 24138
* 856 128
* 16932 5002
= 1 24141
= 24141 1
+ 5 255
* 24144 3125
+ 17 500
* 24146 5271
= 24147 1
+ 64 3989
+ 10099 2234
+ 24149 24150
+ 3097 1570
+ 12225 4048
+ 24152 24153
= 24154 1
+ 3989 24150
+ 64 24156
+ 1570 24153
+ 3097 24158
= 24159 6070
+ 1570 17010
+ 12225 7031
= 24161 24162
spec 7046 10099 7047
spec 24163 2234 24164
refl 24157
law 24166
subst 24160 24156 24138 24165 24167
+ 24152 1
= 24169 23635
spec 6114 3989 6115
spec 24170 24150 24171
subst 24155 24157 24139 24168 24172
* 5 3125
* 255 3125
+ 24174 24175
* 17 5271
* 500 5271
+ 24177 24178
= 24179 1
+ 24149 24175
+ 24152 24178
= 24182 24169
= 24178 1
+ 1311 3206
+ 3212 3281
= 24186 1
+ 10099 3206
+ 12225 3281
= 24189 17010
spec 17576 127 17577
refl 24188
law 24192
subst 24190 3206 2234 24191 24193
+ 1 3281
= 24186 24195
refl 24185
law 24197
subst 24196 1311 10099 17578 24198
subst 24187 24188 24150 24194 24199
spec 13242 1 13243
spec 5520 127 24201
subst 24184 24185 24150 24200 24202
refl 24181
law 24204
subst 24183 24175 24150 24203 24205
+ 1 24178
= 24179 24207
= 24177 1
+ 59 3989
+ 69 1570
= 24211 7032
refl 24210
law 24213
subst 24212 59 64 19046 24214
spec 17145 1 17146
spec 72 127 24216
subst 24209 24210 24149 24215 24217
refl 24176
law 24219
subst 24208 24174 24149 24218 24220
subst 24180 24181 24151 24206 24221
* 24146 1
+ 70 2694
= 24223 24224
* 150 1
+ 701 59
= 24226 24227
all 24228
spec 80 5 2633
spec 24229 255 24230
spec 24225 3125 24231
subst 24148 24176 24151 24222 24232
subst 24148 24151 24139 24173 24233
* 24144 128
* 24146 5002
= 24236 24223
refl 24235
law 24238
subst 24237 128 3125 5249 24239
* 1 5002
= 24141 24241
spec 12571 5 12572
refl 24140
law 24244
subst 24242 856 24144 24243 24245
subst 24143 24235 24145 24240 24246
subst 24143 24145 24139 24234 24247
subst 24142 24140 24139 24248 24245
+ 10099 3989
+ 64 24250
+ 2234 24251
+ 12225 1570
+ 3097 24253
+ 4048 24254
= 24255 1
+ 2234 24250
+ 64 24257
+ 4048 24253
+ 3097 24259
= 24260 6070
= 24259 1
+ 2234 3989
+ 10099 24263
+ 4048 1570
+ 12225 24265
= 24266 17010
+ 4048 1
+ 1 4048
= 24268 24269
spec 15 2234 2633
spec 24270 3989 24271
refl 24264
law 24273
subst 24267 24263 24137 24272 24274
+ 4048 17010
+ 12225 24268
= 24276 24277
+ 2223 8
+ 2223 1
+ 5 24280
= 24279 24281
all 24282
spec 34 2234 2633
spec 24283 10099 24284
spec 24278 3989 24285
subst 24262 24264 24138 24275 24286
refl 24258
law 24288
subst 24261 24257 24138 24287 24289
+ 4048 6070
+ 3097 24268
= 24291 24292
spec 24283 64 24284
spec 24293 24250 24294
subst 24256 24258 24139 24290 24295
* 856 1
+ 3989 24297
+ 2234 24298
+ 4048 24129
= 24300 24268
= 24129 1
+ 64 10099
+ 3989 24303
+ 3097 12225
+ 1570 24305
= 24306 1
+ 3989 10099
+ 64 24308
+ 1570 12225
+ 3097 24310
= 24311 6070
spec 7033 10099 7034
refl 24309
law 24314
subst 24312 24308 24250 24313 24315
spec 23636 10099 23637
subst 24307 24309 24251 24316 24317
= 24129 7031
= 24128 1
* 24144 1
* 24146 5
= 24322 1
+ 59 1311
+ 69 3212
= 24325 1
+ 64 1311
+ 3097 3212
= 24328 6070
refl 24327
law 24330
subst 24329 1311 10099 17578 24331
= 24325 13213
refl 24324
law 24334
subst 24333 59 64 19046 24335
subst 24326 24327 24303 24332 24336
spec 24225 1 24231
subst 24323 24324 24303 24337 24338
= 24128 64
refl 24297
law 24341
subst 24340 856 24144 24243 24342
subst 24320 24321 24303 24339 24343
refl 24298
law 24345
subst 24319 24297 24303 24344 24346
subst 24302 24304 24251 24318 24347
refl 24299
law 24349
subst 24301 24298 24251 24348 24350
+ 1 24129
= 24130 24352
+ 3206 24298
refl 24354
law 24355
subst 24353 3206 2234 24191 24356
subst 24136 24299 24252 24351 24357
subst 24136 24252 24139 24296 24358
subst 24136 24139 24140 24249 24359
subst 24132 128 17 24135 24360
subst 24122 856 142 24127 24361
mp 24118 24119 24362
intro 24363
mp 24115 2633 24364
intro 24365
gen 24366
mp 131 2633 24367
intro 24368
dne 24369
mp 24110 2633 24370
intro 24371
gen 24372
mp 146 2633 24373
intro 24374
dne 24375
intro 24376
intro 24377
gen 24378
gen 24379
gen 24380
gen 24381
mp 173 24105 24382
intro 24383
+ 2185 1
= 24385 148
imp 24386 89
all 24387
imp 24388 89
+ 2188 1
= 24390 2185
imp 24391 89
all 24392
imp 24393 89
+ 2185 8
= 24395 148
spec 24392 8 2633
+ 2188 18
= 24398 3125
+ 16932 1
= 24398 24400
= 24398 1
+ 5 4975
+ 1 24403
+ 856 128
+ 16932 5002
= 1 24406
= 24406 1
+ 24144 3125
+ 24146 5271
= 24410 1
+ 1 4975
+ 5 24412
spec 32 4975 5960
+ 255 3125
+ 5 24415
+ 500 5271
+ 17 24417
= 24418 25
= 24417 1
+ 1 2185
+ 5 2188
= 24422 8
spec 12571 127 12572
refl 24421
law 24425
subst 24423 2185 4975 24424 24426
+ 391 8
+ 5 12699
= 24428 24429
all 24430
spec 34 255 2633
spec 24431 1 24432
spec 4945 127 24433
subst 24420 24421 24412 24427 24434
refl 24416
law 24436
subst 24419 24415 24412 24435 24437
+ 24146 1
+ 17 4943
= 24439 24440
spec 17039 255 17040
spec 24441 3125 24442
subst 24411 24416 24413 24438 24443
subst 24411 24413 24404 24414 24444
+ 24144 128
+ 24146 5002
= 24447 24439
refl 24446
law 24449
subst 24448 128 3125 5249 24450
+ 1 5002
= 24406 24452
refl 24405
law 24454
subst 24453 856 24144 24243 24455
subst 24408 24446 24409 24451 24456
subst 24408 24409 24404 24445 24457
subst 24407 24405 24404 24458 24455
+ 4975 13
+ 142 500
+ 24461 3376
= 24462 1
+ 1 24144
+ 127 24464
+ 5 24146
+ 142 24466
= 24467 1
+ 127 24144
+ 1 24469
+ 142 24146
+ 5 24471
= 24472 8
+ 142 25
= 24474 24061
spec 5259 5 5260
spec 24475 255 24476
refl 24470
law 24478
subst 24473 24469 24403 24477 24479
spec 4985 24144 17515
subst 24468 24470 24404 24480 24481
+ 255 13
+ 127 24483
+ 500 3376
+ 142 24485
= 24486 143
= 24485 1
+ 1 856
+ 5 16932
= 24490 8
refl 24489
law 24492
subst 24491 856 24144 24243 24493
spec 4945 5 24433
subst 24488 24489 24464 24494 24495
refl 24484
law 24497
subst 24487 24483 24464 24496 24498
+ 24461 1
+ 142 4943
= 24500 24501
= 12971 5256
all 24503
spec 23 127 2633
spec 24504 255 24505
spec 24502 13 24506
subst 24463 24484 24465 24499 24507
subst 24463 24465 24404 24482 24508
+ 4975 8
+ 24461 18
= 24511 24500
refl 24510
law 24513
subst 24512 8 13 6096 24514
+ 1 18
= 24398 24516
refl 24395
law 24518
subst 24517 2185 4975 24424 24519
subst 24402 24510 24460 24515 24520
subst 24402 24460 24404 24509 24521
subst 24402 24404 24405 24459 24522
subst 24401 128 17 24135 24523
subst 24399 856 142 24127 24524
mp 24396 24397 24525
intro 24526
mp 24394 2633 24527
intro 24528
gen 24529
mp 131 2633 24530
intro 24531
dne 24532
mp 24389 2633 24533
intro 24534
gen 24535
mp 146 2633 24536
intro 24537
dne 24538
intro 24539
intro 24540
gen 24541
gen 24542
gen 24543
gen 24544
mp 160 24384 24545
intro 24546
= 4983 17
spec 11311 8 2633
+ 255 18
= 24550 1
= 24550 13
= 1 15327
subst 24553 5002 127 2633 15460
subst 2271 127 5002 24554 5925
+ 1 5271
+ 15327 5
= 1 24557
= 24557 1
+ 15623 5
= 24560 1
+ 5 5246
spec 32 142 5960
+ 17 856
= 24564 25
spec 4933 1 4934
refl 4984
law 24567
subst 24565 143 5246 24566 24568
+ 15623 1
+ 17 2947
= 24570 24571
spec 17039 142 17040
spec 24572 1 24573
subst 24561 4984 24562 24569 24574
subst 24561 24562 24556 24563 24575
= 24557 13
spec 4933 5 4934
refl 5003
law 24579
subst 24577 5002 5271 24578 24580
subst 24559 5288 24556 24576 24581
subst 24558 5003 24556 24582 24580
+ 142 13
+ 255 3376
= 24585 1
+ 5 15327
= 24587 8
refl 24452
law 24589
subst 24588 5002 5271 24578 24590
spec 4946 1 4947
spec 5258 5 24592
subst 24586 24452 24556 24591 24593
= 24550 2947
refl 4983
law 24596
subst 24595 8 13 6096 24597
subst 24551 24584 24556 24594 24598
subst 24551 24556 5003 24583 24599
subst 24552 5002 127 24555 24600
subst 24551 128 17 24135 24601
mp 24548 24549 24602
intro 24603
mp 11313 2633 24604
intro 24605
gen 24606
mp 131 2633 24607
intro 24608
dne 24609
mp 16610 2633 24610
intro 24611
gen 24612
mp 131 2633 24613
intro 24614
dne 24615
intro 24616
intro 24617
gen 24618
gen 24619
gen 24620
mp 141 24547 24621
intro 24622
= 2994 1
spec 121 0 2633
= 2996 1
subst 24626 5 1 2633 3000
mp 24624 24625 24627
intro 24628
intro 24629
gen 24630
gen 24631
mp 126 24623 24632
intro 24633
= 4013 208
spec 115 51 2633
subst 1151 208 371 4032 23895
subst 4017 371 208 24637 4015
mp 24635 24636 24638
intro 24639
gen 24640
mp 118 24634 24641
intro 24642
spec 110 1 2633
mp 3 24644 5771
intro 24645
gen 24646
mp 113 24643 24647
intro 24648
= 4018 1
spec 105 0 2633
mp 24650 24651 4022
intro 24652
gen 24653
mp 108 24649 24654
intro 24655
* 1 0
= 24657 0
spec 100 0 2633
mul0 1
law 24660
mp 24658 24659 24661
intro 24662
gen 24663
mp 103 24656 24664
intro 24665
spec 95 1 2633
mp 56 24667 17639
intro 24668
gen 24669
mp 98 24666 24670
intro 24671
spec 90 51 2633
mp 53 24673 5991
intro 24674
gen 24675
mp 93 24672 24676
intro 24677
* 69 208
* 17 236
= 24679 24680
imp 84 24681
all 24682
* 59 0
* 5 24657
= 24684 24685
ind 84
* 69 0
= 24688 1
= 5729 70
= 1 5728
refl 24657
law 24692
subst 24691 24657 0 24661 24693
subst 24690 0 24657 24694 5734
subst 4459 5728 24685 24695 5735
mul0 59
law 24697
subst 24689 0 24685 24696 24698
mp 24686 24687 24699
* 757 6
= 24701 1
+ 82 69
* 757 5
+ 24704 757
= 24705 1
+ 83 69
+ 20117 757
= 24708 1
+ 59 5
* 17 24710
+ 69 17
* 127 24712
= 24713 701
= 1 23528
mulS 5 1
law 24716
refl 236
law 24718
subst 24715 236 24710 24717 24719
refl 24711
law 24721
subst 24714 24710 236 24720 24722
= 1 24713
* 127 1207
+ 20117 701
= 24725 24726
spec 17909 59 17910
spec 24727 5 24728
subst 24724 24711 24707 24729 24722
subst 24709 24711 24680 24723 24730
= 24705 19293
refl 24703
law 24733
subst 24732 82 83 2633 24734
subst 24706 24707 24680 24731 24735
mulS 69 1
law 24737
subst 24702 24703 24680 24736 24738
intro 24739
gen 24740
mp 24683 24700 24741
gen 24742
gen 24743
mp 87 24678 24744
intro 24745
* 2134 5
= 24747 1
* 1 18
* 5 2134
= 24750 1
+ 3986 64
+ 3989 3097
= 24753 1
+ 70 64
+ 163 3097
= 24756 7636
spec 66 1 2633
spec 65 5 24758
refl 24755
law 24760
subst 24757 64 59 24759 24761
= 24753 4088
spec 65 17 24758
refl 24752
law 24765
subst 24763 3986 70 24764 24766
subst 24754 24755 77 24762 24767
* 5 128
+ 3989 59
= 24769 24770
spec 73 17 5998
spec 24771 5 24772
subst 24751 24752 77 24768 24773
* 2134 1
* 1 2134
= 24775 24776
spec 66 18 2633
spec 24777 1 24778
subst 24748 24749 77 24774 24779
gen 24780
gen 24781
gen 24782
mp 81 24746 24783
intro 24784
* 17 9220
+ 69 235
= 24786 24787
imp 72 24788
all 24789
* 5 4018
+ 59 5728
= 24791 24792
ind 72
* 17 2994
= 24795 1
= 69 1
+ 59 0
+ 69 0
= 24799 1207
refl 24798
law 24801
subst 24800 0 5728 5735 24802
= 1 24799
add0 59
law 24805
subst 24804 24798 59 24806 24802
subst 24797 24798 24792 24803 24807
= 24795 70
refl 24791
law 24810
subst 24809 4018 1 4022 24811
subst 24796 59 24792 24808 24812
mp 24793 24794 24813
* 127 9221
= 24815 1
* 17 9
* 127 9208
= 24818 1
+ 68 17
* 127 18
+ 24821 127
= 24822 1
+ 71 17
+ 757 163
+ 24825 127
= 24826 1
+ 70 17
+ 69 24828
+ 163 127
+ 757 24830
= 24831 1407
mulS 17 1
law 24833
subst 23449 235 24828 24834 23451
refl 24829
law 24836
subst 24832 24828 235 24835 24837
+ 24825 1
+ 757 7636
= 24839 24840
+ 11059 1
+ 1438 8
= 24842 24843
all 24844
spec 23 69 2633
spec 24845 70 24846
spec 24841 17 24847
subst 24827 24829 24787 24838 24848
= 24822 3125
refl 24820
law 24851
subst 24850 68 71 2633 24852
subst 24823 24824 24787 24849 24853
mulS 17 8
law 24855
subst 24819 24820 24787 24854 24856
= 24815 701
refl 24786
law 24859
subst 24858 9220 9 23727 24860
subst 24816 24817 24787 24857 24861
intro 24862
gen 24863
mp 24790 24814 24864
gen 24865
gen 24866
mp 75 24785 24867
intro 24868
= 236 4079
imp 65 24870
all 24871
= 24657 48
ind 65
= 5728 1
subst 24875 0 48 3951 24661
mp 24873 24874 24876
= 23528 1
= 24712 1
spec 62 1 2633
spec 61 5 24880
subst 4082 4079 4081 24881 4099
= 24712 42
refl 24710
law 24884
subst 24883 59 64 2633 24885
subst 24879 4081 4079 24882 24886
subst 24878 24710 4079 24887 24717
intro 24888
gen 24889
mp 24872 24877 24890
gen 24891
mp 67 24869 24892
intro 24893
* 6 208
+ 236 208
= 24895 24896
imp 61 24897
all 24898
+ 24657 0
= 22462 24900
ind 61
= 22466 1
+ 5728 0
= 1 24904
add0 24657
law 24906
refl 24900
law 24908
subst 24905 24900 24657 24907 24909
subst 4459 24657 24900 24910 24694
subst 24903 0 24900 24911 22470
mp 24901 24902 24912
* 183 6
= 24914 1
+ 11338 183
= 24916 1
+ 60 6
+ 69 5
+ 24919 183
= 24920 1
+ 60 5
s 24922
+ 24919 17
s 24924
= 24925 1
+ 24710 1
s 24927
+ 24712 5
s 24929
= 24930 1
+ 24710 208
+ 24712 6
= 24933 6126
refl 24932
law 24935
subst 24934 24710 236 24720 24936
= 1 24933
addS 24710 1
law 24939
subst 24938 24932 24928 24940 24936
subst 24931 24932 24896 24937 24941
= 24925 208
+ 24919 1
+ 1207 5
= 24944 24945
+ 839 1
+ 1407 5
= 24947 24948
all 24949
spec 29 59 2633
spec 24950 1 24951
spec 24946 5 24952
refl 24923
law 24954
subst 24943 24922 24927 24953 24955
subst 24926 24928 24896 24942 24956
addS 60 5
law 24958
subst 24921 24923 24896 24957 24959
= 24916 23922
subst 24961 58 60 2633 22586
subst 24917 24918 24896 24960 24962
mulS 6 1
law 24964
subst 24915 22584 24896 24963 24965
intro 24966
gen 24967
mp 24899 24913 24968
gen 24969
mp 63 24894 24970
intro 24971
* 51 208
= 24973 208
imp 56 24974
all 24975
= 21392 0
ind 56
mp 24977 24978 21472
* 51 6
= 24980 1
+ 55 51
+ 372 51
= 24983 1
+ 55 0
s 24985
+ 372 0
s 24987
= 24988 1
s 55
= 373 208
refl 24990
law 24992
subst 24991 55 1 2633 24993
= 24988 208
add0 55
law 24996
refl 24986
law 24998
subst 24995 24985 55 24997 24999
subst 24989 24990 208 24994 25000
addS 55 0
law 25002
subst 24984 24986 208 25001 25003
mulS 51 1
law 25005
subst 24981 24982 208 25004 25006
intro 25007
gen 25008
mp 24976 24979 25009
mp 57 24972 25010
intro 25011
= 5988 1
+ 24657 1
+ 5728 5
= 25015 1
= 25015 13
refl 25014
law 25018
subst 25017 24657 0 24661 25019
subst 25016 2 1 5771 25020
mulS 1 0
law 25022
subst 25013 25014 1 25021 25023
gen 25024
mp 54 25012 25025
intro 25026
* 0 208
= 25028 0
imp 49 25029
all 25030
* 0 0
= 25032 0
ind 49
mul0 0
law 25035
mp 25033 25034 25036
* 0 6
= 25038 1
+ 48 0
+ 3926 0
= 25041 1
add0 48
law 25043
subst 25042 48 0 2633 25044
mulS 0 1
law 25046
subst 25039 25040 0 25045 25047
intro 25048
gen 25049
mp 25031 25037 25050
mp 50 25027 25051
intro 25052
= 128 25
imp 25054 21646
= 143 8
imp 25056 11078
all 25057
spec 40 17 2633
spec 25058 5 25059
spec 25055 1 25060
= 150 1
spec 14 5 4014
subst 3108 13 8 25063 2633
subst 25062 42 8 25064 12502
mp 36 25061 25065
intro 25066
gen 25067
gen 25068
gen 25069
mp 47 25053 25070
intro 25071
+ 17 208
= 25073 9220
imp 25074 37
imp 38 25075
all 25076
= 2994 4018
imp 25078 119
ind 38
subst 24626 4018 1 4022 2633
subst 1454 2994 1 25081 4544
intro 25082
mp 25079 25080 25083
= 23955 9
inj 25 8
law 25086
+ 127 6
= 25088 1
subst 25089 9220 9 23727 2633
= 1 25088
addS 17 1
law 25092
refl 25073
law 25094
subst 25091 25073 23955 25093 25095
subst 23958 25073 9 25090 25096
mp 25085 25087 25097
mp 36 2633 25098
intro 25099
intro 25100
gen 25101
mp 25077 25084 25102
gen 25103
gen 25104
mp 41 25072 25105
intro 25106
+ 127 18
= 25108 1
+ 2134 5
= 25110 1
+ 13019 1
= 25112 17769
spec 17039 17 17040
spec 25113 1 25114
= 25110 13
spec 3126 5 3127
refl 19
law 25118
subst 25116 18 3376 25117 25119
subst 25111 8291 31 25115 25120
= 1 25110
+ 2134 1
= 25123 17768
spec 5005 5 5006
spec 25124 1 25125
subst 25122 19 20 25126 25119
subst 25109 19 31 25121 25127
gen 25128
gen 25129
gen 25130
mp 35 25107 25131
intro 25132
+ 17 13
+ 150 17
= 1 25135
spec 5005 1 5006
spec 17038 5 25137
refl 26
law 25139
subst 25136 26 25134 25138 25140
= 25108 128
refl 20
law 25143
subst 25142 8 13 6096 25144
subst 25109 25134 26 25141 25145
subst 25111 20 26 25146 25126
gen 25147
gen 25148
gen 25149
mp 30 25133 25150
intro 25151
+ 18 208
+ 17 9220
= 25153 25154
imp 21 25155
all 25156
+ 8 0
+ 5 4018
= 25158 25159
ind 21
+ 18 0
= 25162 1
= 1 2994
refl 4018
law 25165
subst 25164 4018 1 4022 25166
subst 8982 1 4018 25167 5774
add0 8
law 25169
subst 25163 8 25159 25168 25170
mp 25160 25161 25171
+ 2134 6
= 25173 1
s 19
s 25110
= 25176 1
s 20
s 25108
= 25179 1
+ 17 9
+ 127 9208
= 25182 128
refl 25181
law 25184
subst 25183 9 9220 23728 25185
= 1 25182
addS 17 8
law 25188
subst 25187 25181 25178 25189 25185
subst 25180 25181 25154 25186 25190
= 25176 208
refl 25175
law 25193
subst 25192 19 20 2633 25194
subst 25177 25178 25154 25191 25195
addS 18 1
law 25197
subst 25174 25175 25154 25196 25198
intro 25199
gen 25200
mp 25157 25172 25201
gen 25202
gen 25203
mp 24 25152 25204
intro 25205
= 9220 8268
imp 14 25207
all 25208
= 4018 2
ind 14
= 1 12961
refl 2
law 25213
subst 25212 2 1 5771 25214
subst 24624 1 2 25215 4022
mp 25210 25211 25216
spec 11 1 2633
spec 10 5 25218
subst 8270 8268 8212 25219 8276
subst 9230 8 13 2633 9232
subst 9219 8212 8268 25220 25221
subst 9223 9 8268 25222 23727
intro 25223
gen 25224
mp 25209 25217 25225
gen 25226
mp 16 25206 25227
intro 25228
+ 6 208
s 9220
= 25230 25231
imp 10 25232
all 25233
+ 208 0
= 25235 4019
ind 10
+ 6 0
= 25238 1
subst 23873 1 4018 25167 23895
add0 208
law 25241
subst 25239 208 4019 25240 25242
mp 25236 25237 25243
+ 183 6
= 25245 1
s 7
s 19478
= 25248 1
s 9
s 9208
= 25251 208
refl 25250
law 25253
subst 25252 9 9220 23728 25254
= 25248 208
refl 25247
law 25257
subst 25256 7 9 2633 25258
subst 25249 25250 25231 25255 25259
addS 6 1
law 25261
subst 25246 25247 25231 25260 25262
intro 25263
gen 25264
mp 25234 25244 25265
gen 25266
mp 12 25229 25267
intro 25268
+ 0 208
= 25270 208
imp 3 25271
all 25272
= 21489 0
ind 3
mp 25274 25275 21491
+ 0 6
= 25277 1
s 2
s 12961
= 25280 208
refl 25279
law 25282
subst 25281 2 1 2633 25283
addS 0 1
law 25285
subst 25278 25279 208 25284 25286
intro 25287
gen 25288
mp 25273 25276 25289
mp 4 25269 25290"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 4 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 * n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (n2 = (n3 * n4)))))))))))) :=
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
