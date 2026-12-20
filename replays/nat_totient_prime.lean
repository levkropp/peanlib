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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 1 3
* 1 5
s 27
= 26 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 0
= 12 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 12
+ 42 3
v n7
= 43 44
imp 45 7
all 46
imp 47 7
s 5
+ 49 3
v n3
* 42 51
s 52
= 50 53
imp 54 7
all 55
imp 56 7
v n4
* 3 53
+ 59 5
= 58 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 57 65
imp 66 7
v n8
= 11 68
imp 69 7
all 70
imp 71 7
= 11 51
imp 73 7
all 74
imp 75 7
imp 76 17
imp 72 77
all 78
s 49
+ 80 3
s 42
* 82 51
s 83
= 81 84
imp 85 7
all 86
imp 87 7
* 3 84
+ 89 49
= 58 90
imp 91 7
all 92
imp 93 7
imp 94 7
imp 88 95
imp 96 7
imp 79 97
imp 79 7
= 50 84
imp 100 7
all 101
imp 102 7
+ 89 5
= 58 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 103 109
imp 110 7
imp 99 111
imp 112 7
imp 98 113
imp 114 7
imp 67 115
imp 48 116
all 117
all 118
s 58
+ 120 3
v n5
s 122
* 123 5
s 124
= 121 125
imp 126 7
all 127
imp 128 7
* 3 125
+ 130 58
= 12 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 119 139
imp 140 7
imp 141 7
imp 41 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
= 26 51
imp 151 7
all 152
imp 153 7
= 26 12
imp 154 155
+ 51 3
= 157 1
imp 158 7
all 159
imp 160 7
= 3 0
imp 161 162
imp 163 7
imp 156 164
imp 165 7
= 5 3
imp 166 167
imp 150 168
all 169
all 170
imp 25 171
all 172"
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
= 48 5
imp 2386 89
all 2387
imp 2388 89
imp 2389 206
all 2390
imp 731 119
imp 1167 2392
all 2393
all 2394
imp 1598 400
all 2396
= 1653 5
imp 2398 89
all 2399
imp 2400 89
imp 1658 1153
imp 731 2402
all 2403
imp 2404 89
imp 2401 2405
imp 2406 89
imp 1598 89
imp 2407 2408
all 2409
imp 1598 1177
all 2411
imp 89 89
imp 2412 2413
imp 2413 2412
imp 2415 89
imp 2414 2416
imp 2417 89
all 2418
imp 2281 587
imp 2420 89
imp 2421 89
imp 386 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 1830 568
all 2431
all 2432
+ 256 1
= 2434 1850
imp 2435 89
all 2436
imp 2437 89
+ 1855 255
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 2433 2447
imp 2448 89
imp 2449 89
imp 386 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 444 1850
imp 2459 89
all 2460
imp 2461 89
+ 1855 127
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 2433 2471
imp 2472 89
imp 2473 89
imp 386 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 1454
imp 2458 2483
= 184 555
imp 2485 89
all 2486
imp 2487 89
imp 2488 1888
all 2489
all 2490
* 1115 5
s 2492
= 254 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 142
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
imp 2506 89
imp 2491 2507
imp 2508 89
imp 2509 89
imp 386 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 444 2493
imp 2519 89
all 2520
imp 2521 89
+ 2498 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 2530 89
imp 2491 2531
imp 2532 89
imp 2533 89
imp 386 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 119
imp 2518 2543
all 2544
= 59 1831
imp 2546 89
all 2547
imp 2548 89
imp 2549 401
all 2550
imp 2551 421
imp 2551 89
imp 2553 435
imp 2554 89
imp 2552 2555
imp 2556 89
imp 322 2557
imp 554 2558
all 2559
all 2560
imp 2561 638
imp 2562 89
imp 2563 89
imp 386 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2561 587
imp 2573 89
imp 2574 89
imp 386 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 119
imp 2572 2584
all 2585
all 2586
hyp
spec 654 17 2588
spec 2587 17 2589
spec 2545 5 2590
spec 2484 1 2591
mp 2292 2592 2588
imp 888 668
all 2594
all 2595
* 276 5
s 2597
= 254 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 142
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2596 2612
imp 2613 89
imp 2614 89
imp 386 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
* 17 51
spec 53 17 2588
* 506 51
= 184 2626
imp 2627 89
all 2628
imp 2629 89
* 555 51
= 59 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 401
all 2636
imp 2637 421
imp 2637 89
imp 2639 435
imp 2640 89
imp 2638 2641
imp 2642 89
imp 322 2643
imp 2630 2644
all 2645
all 2646
* 500 51
s 2648
* 2649 5
s 2650
= 444 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 127
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
imp 2647 2665
imp 2666 89
imp 2667 89
imp 386 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
spec 53 1 2588
= 208 17
= 184 51
imp 2679 89
all 2680
imp 2681 89
imp 1598 401
all 2683
imp 2684 421
imp 2684 89
imp 2686 435
imp 2687 89
imp 2685 2688
imp 2689 89
imp 322 2690
imp 2682 2691
all 2692
all 2693
* 1652 5
s 2695
= 1653 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 51
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2694 2710
imp 2711 89
imp 2712 89
imp 386 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 701 51
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
= 1344 51
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
* 127 51
s 2732
+ 2733 1
= 2734 2651
imp 2735 89
all 2736
imp 2737 89
+ 2656 2732
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
imp 2746 89
imp 2647 2747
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
imp 2353 2758
imp 2721 2759
imp 2731 2760
imp 2277 2761
= 1653 255
imp 2763 89
all 2764
imp 2765 89
= 1 255
imp 1658 2767
imp 659 2768
all 2769
imp 2770 89
imp 2766 2771
imp 2772 89
= 1311 51
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
= 254 2696
imp 2779 89
all 2780
imp 2781 89
+ 2701 142
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 2694 2791
imp 2792 89
imp 2793 89
imp 386 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
= 208 142
= 184 2631
imp 2804 89
all 2805
imp 2806 89
* 1671 51
= 59 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 401
all 2813
imp 2814 421
imp 2814 89
imp 2816 435
imp 2817 89
imp 2815 2818
imp 2819 89
imp 322 2820
imp 2807 2821
all 2822
all 2823
* 391 51
s 2825
* 2826 5
s 2827
= 2233 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 2231
= 17 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
imp 2841 89
imp 2824 2842
imp 2843 89
imp 2844 89
imp 386 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2803 2853
imp 2802 2854
imp 2778 2855
imp 2773 2856
all 2857
= 1653 500
imp 2859 89
all 2860
imp 2861 89
= 1 500
imp 1658 2863
imp 395 2864
all 2865
imp 2866 89
imp 2862 2867
imp 2868 89
* 500 1
= 2870 127
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
= 208 255
* 1671 391
= 184 2877
imp 2878 89
all 2879
imp 2880 89
* 1831 506
= 59 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 401
all 2887
imp 2888 421
imp 2888 89
imp 2890 435
imp 2891 89
imp 2889 2892
imp 2893 89
imp 322 2894
imp 2881 2895
all 2896
all 2897
* 506 255
s 2899
* 2900 5
s 2901
= 2233 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 2231
= 17 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
imp 2915 89
imp 2898 2916
imp 2917 89
imp 2918 89
imp 386 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2876 2927
imp 2292 2928
imp 2875 2929
imp 2869 2930
all 2931
all 2932
spec 2384 17 2588
spec 2933 51 2934
spec 2858 51 2935
spec 2762 1 2936
mp 1664 2937 2588
spec 2409 17 2588
mp 1664 2939 2588
mp 2726 2938 2940
imp 102 400
imp 1598 2942
all 2943
imp 390 2691
all 2945
all 2946
imp 2947 672
imp 2948 89
imp 2949 89
imp 386 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2947 457
imp 2959 89
imp 2960 89
imp 386 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
= 1080 2696
imp 2970 89
all 2971
imp 2972 89
+ 2701 276
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2981 89
imp 2694 2982
imp 2983 89
imp 2984 89
imp 386 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2944 2993
imp 2969 2994
imp 983 2691
all 2996
all 2997
imp 2998 1059
imp 2999 89
imp 3000 89
imp 386 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 505 2691
all 3010
all 3011
imp 3012 1093
imp 3013 89
imp 3014 89
imp 386 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 2684 3023
imp 3009 3024
all 3025
spec 1108 51 2588
spec 3026 0 3027
spec 2995 0 3028
spec 683 51 2588
mp 2958 3029 3030
imp 2944 2413
imp 2413 2944
imp 3033 89
imp 3032 3034
spec 2418 0 2588
mp 3033 2588 2588
intro 3037
intro 3038
mp 3035 3036 3039
intro 3040
dne 3041
intro 2588
mp 2413 3042 3043
mp 2944 3031 3044
mp 2721 2941 3045
= 6 1
imp 874 685
= 128 51
imp 3049 89
all 3050
imp 3051 89
imp 3052 206
imp 3053 89
imp 3048 3054
mp 3048 2588 2588
intro 3056
intro 3057
mp 3055 2588 3058
intro 3059
dne 3060
= 371 1652
imp 3062 89
all 3063
imp 3064 89
imp 2401 692
imp 3065 3066
imp 123 692
imp 688 3068
all 3069
spec 140 51 2588
spec 3070 1652 3071
spec 3067 17 3072
spec 117 51 2588
mp 3065 3073 3074
mp 1657 2588 2588
intro 3076
intro 3077
mp 1663 2588 3078
intro 3079
dne 3080
mp 1657 3075 3081
mp 874 3061 3082
+ 1 51
spec 15 1 2588
spec 14 51 3085
+ 5 51
= 1 3087
= 3087 1
+ 1 0
s 3090
+ 5 0
s 3092
= 3093 208
add0 1
law 3095
refl 3091
law 3097
subst 3094 3090 1 3096 3098
addS 1 0
law 3100
subst 3089 3091 208 3099 3101
refl 3084
law 3103
subst 3088 3084 208 3102 3104
subst 3047 3084 371 3086 3105
subst 3047 371 17 3083 3106
mp 2678 3046 3107
subst 2676 52 1 2677 3108
subst 2623 2624 17 2625 3109
mp 2430 2593 3110
intro 3111
intro 3112
gen 3113
gen 3114
intro 3115
gen 3116
intro 3117
intro 3043
mp 2414 2588 3119
spec 2396 1 2588
mp 1598 3121 2588
intro 3122
intro 3123
gen 3124
intro 3125
mp 2415 3120 3126
intro 3127
gen 3128
mp 2419 3118 3129
intro 3130
= 51 1
imp 3132 89
imp 2401 3133
spec 204 51 2588
spec 3134 1 3135
mp 2401 2588 2588
intro 3137
intro 3138
mp 2406 2588 3139
intro 3140
dne 3141
mp 2401 3136 3142
refl 1
law 3144
subst 1153 1 51 2588 3145
mp 3132 3143 3146
intro 3147
mp 400 3148 3122
intro 3149
intro 3150
gen 3151
mp 2410 3131 3152
intro 3153
spec 2394 1 2588
spec 2393 51 3155
mp 1598 3156 2588
spec 97 1 2588
mp 97 3157 3158
intro 3159
gen 3160
mp 2397 3154 3161
intro 3162
imp 1241 89
imp 727 1454
imp 136 3165
spec 229 5 2588
spec 3166 1 3167
imp 207 136
imp 1171 3169
spec 2009 5 2588
spec 3170 1 3171
mp 1167 3172 2588
mp 207 3173 2588
mp 123 3168 3174
spec 2009 1 2588
spec 2008 5 3176
mp 731 3177 2588
mp 3164 3178 2588
mp 219 3175 3179
mp 119 2588 3180
intro 3181
refl 5
law 3183
subst 1242 5 0 2588 3184
subst 119 0 5 3185 2588
intro 3186
= 48 17
imp 3188 89
all 3189
imp 3190 89
spec 2390 5 2588
subst 399 1 0 2588 2588
mp 3191 3192 3193
mp 1241 3187 3194
subst 1153 1 5 3195 3145
mp 119 2588 3196
intro 3197
mp 207 3182 3198
intro 3199
dne 3200
mp 119 2588 3201
intro 3202
subst 1153 1 0 2588 3145
subst 1454 0 1 3204 2588
intro 3205
spec 2390 1 2588
subst 731 5 0 2588 2588
mp 2389 3207 3208
mp 206 3206 3209
mp 119 2588 3210
intro 3211
mp 3164 3203 3212
intro 3213
dne 3214
intro 3215
intro 3216
gen 3217
gen 3218
mp 2395 3163 3219
intro 3220
spec 49 1 2588
* 0 5
= 1 3223
refl 48
law 3225
subst 3224 48 5 2588 3226
subst 1454 48 0 3222 3227
mp 1241 2588 3228
intro 3229
gen 3230
mp 2388 2588 3231
intro 3232
dne 3233
intro 3234
gen 3235
mp 2391 3221 3236
intro 3237
= 184 2298
imp 3239 89
all 3240
imp 3241 89
imp 3242 1685
all 3243
all 3244
* 391 500
s 3246
* 3247 5
s 3248
= 444 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 127
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3245 3263
imp 3264 89
imp 3265 89
imp 386 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 983 1845
all 3277
all 3278
imp 3279 1059
imp 3280 89
imp 3281 89
imp 386 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
spec 1113 757 2588
spec 3293 757 3294
* 142 255
s 3296
+ 3297 1
= 3298 3249
imp 3299 89
all 3300
imp 3301 89
+ 3254 3296
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 3245 3311
imp 3312 89
imp 3313 89
imp 386 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
= 184 1672
imp 3323 89
all 3324
imp 3325 89
imp 3326 1845
all 3327
all 3328
s 2293
* 3330 5
s 3331
= 444 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 127
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3329 3346
imp 3347 89
imp 3348 89
imp 386 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
* 5 17
+ 3358 17
= 42 3359
+ 1575 1
= 8 3361
= 5 1575
imp 3362 3363
spec 40 1 2588
spec 39 3358 3365
spec 3364 17 3366
+ 5 127
= 3368 1
* 1 127
+ 1575 127
= 3370 3371
= 1 183
refl 6
law 3374
subst 3373 6 142 2588 3375
refl 142
law 3377
subst 2767 142 6 3376 3378
= 308 1
+ 51 5
* 3381 17
+ 51 17
* 3383 127
= 3384 1
+ 17 3358
+ 1 127
= 128 3387
spec 15 17 2588
spec 3388 3358 3389
* 51 17
+ 3391 3358
* 51 127
+ 3393 1575
+ 1 1575
= 3394 3395
spec 56 17 2588
refl 3392
law 3398
subst 3396 3391 17 3397 3399
* 3383 1
+ 55 70
= 3401 3402
* 3381 1
+ 55 59
= 3404 3405
all 3406
spec 80 51 2588
spec 3407 5 3408
spec 3403 17 3409
subst 3385 3392 3386 3400 3410
subst 3385 3386 3359 3390 3411
= 308 3370
= 183 1
= 25 42
spec 15 5 2588
spec 3415 51 3416
+ 17 51
= 1 3418
= 3418 1
+ 17 0
s 3421
= 3422 208
add0 5
law 3424
refl 3093
law 3426
subst 3423 3092 5 3425 3427
addS 5 0
law 3429
subst 3420 3093 6 3428 3430
refl 3087
law 3432
subst 3419 3087 6 3431 3433
subst 3414 3087 3381 3417 3434
* 6 17
refl 3436
law 3437
subst 3413 6 3381 3435 3438
subst 3380 3382 3359 3412 3439
subst 3372 6 142 3379 3440
= 1311 142
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
= 2870 255
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
+ 501 1
= 3452 2493
imp 3453 89
all 3454
imp 3455 89
+ 2498 500
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3464 89
imp 2491 3465
imp 3466 89
imp 3467 89
imp 386 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
* 255 127
= 3387 3477
imp 3357 3478
imp 3476 3479
imp 3451 3480
imp 2869 3481
= 1653 391
imp 3483 89
all 3484
imp 3485 89
= 1 391
imp 1658 3487
imp 510 3488
all 3489
imp 3490 89
imp 3486 3491
imp 3492 89
* 391 1
= 3494 500
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
= 184 1671
imp 3500 89
all 3501
imp 3502 89
imp 3503 2558
all 3504
all 3505
* 1934 5
s 3507
= 254 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 142
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3506 3522
imp 3523 89
imp 3524 89
imp 386 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
= 184 1832
imp 3534 89
all 3535
imp 3536 89
v n12
* 3538 1831
= 59 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 401
all 3544
imp 3545 421
imp 3545 89
imp 3547 435
imp 3548 89
imp 3546 3549
imp 3550 89
imp 322 3551
imp 3537 3552
all 3553
all 3554
s 2298
* 3556 5
s 3557
= 444 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 127
= 17 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
imp 3571 89
imp 3555 3572
imp 3573 89
imp 3574 89
imp 386 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
* 500 5
= 13 3584
imp 3583 3585
imp 3533 3586
imp 3499 3587
imp 3493 3588
all 3589
= 1653 506
imp 3591 89
all 3592
imp 3593 89
= 1 506
imp 1658 3595
imp 559 3596
all 3597
imp 3598 89
imp 3594 3599
imp 3600 89
* 506 1
= 3602 127
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
* 3538 391
= 184 3608
imp 3609 89
all 3610
imp 3611 89
v n13
* 3613 506
= 59 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 401
all 3619
imp 3620 421
imp 3620 89
imp 3622 435
imp 3623 89
imp 3621 3624
imp 3625 89
imp 322 3626
imp 3612 3627
all 3628
all 3629
* 1671 255
s 3631
* 3632 5
s 3633
= 444 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 127
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 89
imp 3630 3648
imp 3649 89
imp 3650 89
imp 386 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
* 391 5
= 13 3660
imp 3659 3661
imp 2292 3662
imp 3607 3663
imp 3601 3664
all 3665
all 3666
spec 2351 142 2588
spec 3667 127 3668
spec 3590 17 3669
spec 3482 1 3670
mp 2773 3671 2588
mp 3446 3672 2588
mp 2458 3673 2588
mp 3274 3674 2588
subst 3369 161 3359 3441 3675
mp 3360 3367 3676
subst 3357 1 3358 3677 2588
mp 3322 2588 3678
intro 3679
gen 3680
mp 3276 3295 3681
intro 3682
dne 3683
intro 3684
intro 3685
intro 3686
intro 3687
gen 3688
gen 3689
gen 3690
gen 3691
mp 2385 3238 3692
intro 3693
imp 2297 519
all 3695
all 3696
* 500 142
s 3698
+ 3699 1
= 3700 2318
imp 3701 89
all 3702
imp 3703 89
+ 2323 3698
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3711 89
imp 3712 89
imp 3697 3713
imp 3714 89
imp 3715 89
imp 386 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
+ 127 142
s 3725
+ 3726 1
= 3727 2318
imp 3728 89
all 3729
imp 3730 89
+ 2323 3725
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 3697 3740
imp 3741 89
imp 3742 89
imp 386 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3242 568
all 3752
all 3753
+ 142 255
s 3755
+ 3756 1
= 3757 3249
imp 3758 89
all 3759
imp 3760 89
+ 3254 3755
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
imp 3769 89
imp 3754 3770
imp 3771 89
imp 3772 89
imp 386 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3754 3263
imp 3782 89
imp 3783 89
imp 386 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
+ 5 17
= 3793 1
imp 3792 3794
imp 3781 3795
imp 3326 1888
all 3797
all 3798
= 254 3332
imp 3800 89
all 3801
imp 3802 89
+ 3337 142
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 3811 89
imp 3799 3812
imp 3813 89
imp 3814 89
imp 386 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3799 3346
imp 3824 89
imp 3825 89
imp 386 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 119
imp 3823 3835
all 3836
spec 2587 757 2589
spec 3837 13 3838
spec 3796 163 3839
= 254 3249
imp 3841 89
all 3842
imp 3843 89
+ 3254 142
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
imp 3852 89
imp 3245 3853
imp 3854 89
imp 3855 89
imp 386 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
= 1723 3249
imp 3865 89
all 3866
imp 3867 89
+ 3254 1721
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3876 89
imp 3754 3877
imp 3878 89
imp 3879 89
imp 386 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 2482 3888
imp 3864 3889
imp 3329 3812
imp 3891 89
imp 3892 89
imp 386 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
= 1723 3332
imp 3902 89
all 3903
imp 3904 89
+ 3337 1721
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 3799 3914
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
imp 2542 3925
imp 3901 3926
all 3927
* 1831 391
= 184 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 3552
all 3934
all 3935
* 555 255
s 3937
* 3938 5
s 3939
= 254 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 142
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3956 89
imp 386 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3933 2558
all 3966
all 3967
= 1723 3940
imp 3969 89
all 3970
imp 3971 89
+ 3945 1721
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 3980 89
imp 3968 3981
imp 3982 89
imp 3983 89
imp 386 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2583 3992
imp 3965 3993
all 3994
all 3995
= 1311 5
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
* 3613 555
= 59 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 401
all 4007
imp 4008 421
imp 4008 89
imp 4010 435
imp 4011 89
imp 4009 4012
imp 4013 89
imp 322 4014
imp 3612 4015
all 4016
all 4017
= 254 3634
imp 4019 89
all 4020
imp 4021 89
+ 3639 142
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4022 4028
imp 4029 89
imp 4030 89
imp 4018 4031
imp 4032 89
imp 4033 89
imp 386 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 3612 568
all 4043
all 4044
= 1723 3634
imp 4046 89
all 4047
imp 4048 89
+ 3639 1721
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 4045 4058
imp 4059 89
imp 4060 89
imp 386 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 598 4069
imp 4042 4070
all 4071
all 4072
all 4073
imp 4001 4074
imp 2773 4075
spec 2127 127 2588
spec 4076 17 4077
mp 2277 4078 2588
mp 2278 4079 2588
spec 3996 17 4080
spec 3928 1 4081
spec 3890 5 4082
mp 2343 4083 2588
mp 2292 4084 2588
mp 3751 3840 4085
* 255 506
= 184 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 568
all 4092
all 4093
+ 2235 1
* 127 500
s 4096
* 4097 5
s 4098
= 4095 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 2234
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4094 4113
imp 4114 89
imp 4115 89
imp 386 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
* 255 555
= 184 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 1888
all 4130
all 4131
* 127 391
s 4133
* 4134 5
s 4135
= 2233 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 2231
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 89
imp 4132 4150
imp 4151 89
imp 4152 89
imp 386 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
all 4161
imp 2482 4162
spec 2265 17 2588
spec 4163 5 4164
mp 2292 4165 2588
spec 4124 127 4166
mp 3724 4086 4167
intro 4168
intro 4169
intro 4170
intro 4171
gen 4172
gen 4173
gen 4174
gen 4175
mp 2352 3694 4176
intro 4177
* 256 391
= 184 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 519
all 4184
all 4185
+ 338 1
* 784 5
s 4188
= 4187 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 337
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4202 89
imp 4186 4203
imp 4204 89
imp 4205 89
imp 386 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 2262 4214
all 4215
* 0 500
= 184 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 440
all 4222
all 4223
* 0 127
s 4225
+ 4226 1
* 0 142
s 4228
* 4229 5
s 4230
= 4227 4231
imp 4232 89
all 4233
imp 4234 89
* 1 4231
+ 4236 4225
= 17 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4235 4242
imp 4243 89
imp 4244 89
imp 4224 4245
imp 4246 89
imp 4247 89
imp 386 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
ind 2262
imp 888 519
all 4258
all 4259
+ 4229 1
= 4261 2598
imp 4262 89
all 4263
imp 4264 89
+ 2603 4228
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 4260 4274
imp 4275 89
imp 4276 89
imp 386 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
* 0 17
= 1 4286
spec 49 5 2588
refl 3223
law 4289
subst 4287 3223 0 4288 4290
imp 390 519
all 4292
all 4293
imp 4294 457
imp 4295 89
imp 4296 89
imp 386 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
subst 3224 48 0 3222 3226
spec 683 5 2588
subst 4305 0 48 4306 4307
subst 4285 0 3223 4291 4308
mp 4256 4257 4309
imp 888 568
all 4311
all 4312
* 253 255
s 4314
+ 4315 1
= 4316 2598
imp 4317 89
all 4318
imp 4319 89
+ 2603 4314
= 17 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
imp 4328 89
imp 4313 4329
imp 4330 89
imp 4331 89
imp 386 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
* 1 17
+ 17 4341
* 208 17
* 5 127
+ 127 4344
= 4345 1
+ 4341 17
* 6 127
= 1 4348
= 4348 1
* 371 17
* 3381 127
= 4352 1
spec 3388 4341 3389
+ 3391 4341
+ 3393 4344
+ 1 4344
= 4356 4357
refl 4355
law 4359
subst 4358 3391 17 3397 4360
spec 3407 1 3408
spec 3406 17 4362
subst 4353 4355 4342 4361 4363
subst 4353 4342 4347 4354 4364
= 4348 3370
refl 4343
law 4367
subst 4366 208 371 3106 4368
subst 4350 4351 4347 4365 4369
subst 4349 4343 4347 4370 4368
subst 4346 4347 4343 4371 4354
* 500 506
+ 506 4373
= 184 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 568
all 4379
all 4380
* 142 500
+ 500 4382
s 4383
* 4384 5
s 4385
= 444 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 127
= 17 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
imp 4399 89
imp 4381 4400
imp 4401 89
imp 4402 89
imp 386 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
+ 5 64
* 208 5
= 3386 1
+ 64 5
= 1 3436
= 3436 1
* 371 5
= 3382 1
spec 3415 64 3416
+ 372 64
+ 1 3358
= 3392 4422
spec 56 5 2588
refl 4421
law 4425
subst 4423 372 5 4424 4426
spec 3406 5 4362
subst 4419 4421 4412 4427 4428
subst 4419 4412 4415 4420 4429
= 3436 4341
refl 4413
law 4432
subst 4431 208 371 3106 4433
subst 4417 4418 4415 4430 4434
subst 4416 4413 4415 4435 4433
subst 4414 4415 4413 4436 4420
= 184 4373
imp 4438 89
all 4439
imp 4440 89
imp 4441 568
all 4442
all 4443
s 4382
* 4445 5
s 4446
= 444 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 127
= 17 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
imp 4460 89
imp 4444 4461
imp 4462 89
imp 4463 89
imp 386 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
= 2187 4386
imp 4473 89
all 4474
imp 4475 89
+ 4391 2185
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
imp 4484 89
imp 4381 4485
imp 4486 89
imp 4487 89
imp 386 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4472 4496
imp 983 1888
all 4498
all 4499
imp 4500 1059
imp 4501 89
imp 4502 89
imp 386 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
+ 555 500
= 184 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 1888
all 4517
all 4518
+ 500 127
s 4520
+ 4521 1
+ 391 142
s 4523
* 4524 5
s 4525
= 4522 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 4520
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
imp 4519 4540
imp 4541 89
imp 4542 89
imp 386 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4511 4551
all 4552
imp 983 2558
all 4554
all 4555
imp 4556 1059
imp 4557 89
imp 4558 89
imp 386 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
+ 1671 500
= 184 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 2558
all 4573
all 4574
+ 506 142
s 4576
* 4577 5
s 4578
= 2187 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 2185
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
imp 4592 89
imp 4575 4593
imp 4594 89
imp 4595 89
imp 386 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4567 4604
all 4605
all 4606
imp 2482 4607
spec 2221 17 2588
spec 4608 5 4609
mp 2292 4610 2588
spec 4553 4341 4611
spec 4497 64 4612
mp 2262 4613 2588
subst 4411 4412 4413 4437 4614
subst 4340 4342 4343 4372 4615
intro 4616
gen 4617
mp 4216 4310 4618
intro 4619
gen 4620
gen 4621
mp 2266 4178 4622
intro 4623
imp 505 568
all 4625
all 4626
imp 4627 539
imp 4628 89
imp 4629 89
imp 386 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
+ 506 501
= 184 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 568
all 4644
all 4645
+ 500 253
s 4647
* 4648 5
s 4649
= 2187 4650
imp 4651 89
all 4652
imp 4653 89
* 1 4650
+ 4655 2185
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4654 4661
imp 4662 89
imp 4663 89
imp 4646 4664
imp 4665 89
imp 4666 89
imp 386 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4638 4675
all 4676
imp 2218 4677
all 4678
+ 391 0
= 184 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 519
all 4685
all 4686
+ 255 0
s 4688
* 4689 5
s 4690
= 1723 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 1721
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 89
imp 4687 4705
imp 4706 89
imp 4707 89
imp 386 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4305 4716
all 4717
ind 2218
+ 506 0
= 184 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 568
all 4725
all 4726
+ 500 0
s 4728
* 4729 5
s 4730
= 2187 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 2185
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4727 4745
imp 4746 89
imp 4747 89
imp 386 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4294 672
imp 4757 89
imp 4758 89
imp 386 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 390 568
all 4768
all 4769
imp 4770 672
imp 4771 89
imp 4772 89
imp 386 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4770 457
imp 4782 89
imp 4783 89
imp 386 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
= 0 1
imp 4792 4793
imp 4781 4794
imp 390 1888
all 4796
all 4797
= 254 373
imp 4799 89
all 4800
imp 4801 89
+ 378 142
= 17 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 89
imp 4798 4811
imp 4812 89
imp 4813 89
imp 386 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4798 457
imp 4823 89
imp 4824 89
imp 386 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 119
imp 4822 4834
all 4835
spec 2587 0 2589
spec 4836 0 4837
spec 4795 1 4838
spec 683 17 2588
mp 4767 4839 4840
mp 4305 4841 2588
+ 4689 1
= 4843 2598
imp 4844 89
all 4845
imp 4846 89
+ 2603 4688
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 4313 4856
imp 4857 89
imp 4858 89
imp 386 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
+ 127 0
= 1 4868
add0 17
law 4870
refl 3421
law 4872
subst 4869 3421 17 4871 4873
= 1 3421
refl 3092
law 4876
subst 4875 3092 5 3425 4877
subst 2482 5 3092 4878 2588
subst 4867 17 3421 4874 4879
subst 4756 0 1 4842 4880
intro 4881
gen 4882
mp 4718 4719 4883
imp 1902 89
all 4885
imp 4567 89
all 4887
imp 4888 89
spec 1113 127 2588
spec 4889 5 4890
+ 555 1115
= 184 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 1888
all 4897
all 4898
+ 2189 1
+ 391 256
s 4901
* 4902 5
s 4903
= 4900 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 2188
= 17 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
imp 4917 89
imp 4899 4918
imp 4919 89
imp 4920 89
imp 386 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
+ 555 391
= 184 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 1888
all 4935
all 4936
+ 391 255
s 4938
* 4939 5
s 4940
= 4522 4941
imp 4942 89
all 4943
imp 4944 89
* 1 4941
+ 4946 4520
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4945 4952
imp 4953 89
imp 4954 89
imp 4937 4955
imp 4956 89
imp 4957 89
imp 386 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 659 607
all 4967
imp 4968 89
+ 1671 1934
= 184 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 2558
all 4975
all 4976
+ 391 127
s 4978
+ 4979 1
s 4639
* 4981 5
s 4982
= 4980 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 4978
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
imp 4996 89
imp 4977 4997
imp 4998 89
imp 4999 89
imp 386 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 4968 209
imp 4969 119
imp 5010 89
imp 5009 5011
imp 1119 1888
all 5013
all 5014
= 254 1125
imp 5016 89
all 5017
imp 5018 89
+ 1130 142
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5019 5025
imp 5026 89
imp 5027 89
imp 5015 5028
imp 5029 89
imp 5030 89
imp 386 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 1830 2558
all 5040
all 5041
imp 5042 1864
imp 5043 89
imp 5044 89
imp 386 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 1938 2558
all 5054
all 5055
imp 5056 2062
imp 5057 89
imp 5058 89
imp 386 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 602 400
imp 395 5068
all 5069
imp 5070 1151
imp 5070 89
imp 5072 1153
imp 5073 89
imp 5071 5074
imp 5075 89
imp 5067 5076
imp 5053 5077
= 59 3538
imp 5079 89
all 5080
imp 5081 89
imp 5082 401
all 5083
imp 5084 421
imp 5084 89
imp 5086 435
imp 5087 89
imp 5085 5088
imp 5089 89
imp 322 5090
imp 2488 5091
all 5092
all 5093
imp 5094 2507
imp 5095 89
imp 5096 89
imp 386 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
s 555
= 184 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 5091
all 5111
all 5112
s 1115
* 5114 5
s 5115
= 444 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 127
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 5129 89
imp 5113 5130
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
imp 659 400
imp 510 5142
all 5143
imp 5144 1151
imp 5144 89
imp 5146 1153
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5141 5150
imp 5105 5151
all 5152
= 59 3613
imp 5154 89
all 5155
imp 5156 89
imp 5157 401
all 5158
imp 5159 421
imp 5159 89
imp 5161 435
imp 5162 89
imp 5160 5163
imp 5164 89
imp 322 5165
imp 554 5166
all 5167
all 5168
imp 5169 638
imp 5170 89
imp 5171 89
imp 386 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 1119 5166
all 5181
all 5182
imp 5183 1139
imp 5184 89
imp 5185 89
imp 386 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 559 607
all 5195
imp 5196 1151
imp 5196 89
imp 5198 1153
imp 5199 89
imp 5197 5200
imp 5201 89
imp 5194 5202
imp 5180 5203
all 5204
all 5205
spec 1162 142 2588
spec 5206 17 5207
spec 5153 1 5208
spec 5078 5 5209
mp 1902 5210 2588
mp 5039 5211 2588
mp 5010 2588 2588
intro 5213
intro 5214
mp 5012 5212 5215
intro 5216
dne 5217
mp 4969 5218 2588
subst 1242 5 1 5219 3184
imp 888 2558
all 5221
all 5222
+ 4524 1
= 5224 2598
imp 5225 89
all 5226
imp 5227 89
+ 2603 4523
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 5223 5237
imp 5238 89
imp 5239 89
imp 386 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
s 148
+ 142 183
= 2186 1
+ 17 142
+ 51 5252
+ 255 276
= 1 5254
= 5254 1
+ 142 3383
+ 51 127
+ 255 5258
= 5259 1
+ 51 148
+ 51 2185
= 5262 371
+ 255 1
+ 1 255
= 5264 5265
spec 15 142 2588
spec 5266 17 5267
refl 5261
law 5269
subst 5263 148 5252 5268 5270
+ 255 371
+ 51 5264
= 5272 5273
+ 500 8
+ 500 1
+ 5 5276
= 5275 5277
all 5278
spec 34 142 2588
spec 5279 51 5280
spec 5274 17 5281
subst 5260 5261 5253 5271 5282
= 5254 5264
= 276 1
spec 3388 51 3389
+ 127 51
= 1 5287
= 5287 1
s 4868
= 5290 208
refl 3422
law 5292
subst 5291 3421 17 4871 5293
addS 17 0
law 5295
subst 5289 3422 183 5294 5296
refl 3418
law 5298
subst 5288 3418 183 5297 5299
subst 5285 3418 3383 5286 5300
refl 5250
law 5302
subst 5284 183 3383 5301 5303
subst 5256 5257 5253 5283 5304
subst 5255 5250 5253 5305 5303
+ 5252 51
+ 127 255
+ 5308 51
= 5309 1
+ 51 142
+ 17 5311
+ 127 371
+ 51 128
= 5313 5314
+ 142 8
+ 5 143
= 5316 5317
all 5318
spec 34 17 2588
spec 5319 51 5320
spec 5315 142 5321
+ 142 51
+ 17 5323
+ 255 51
+ 127 5325
= 5326 128
spec 5266 51 5267
refl 5324
law 5329
subst 5327 5323 5311 5328 5330
+ 5308 1
+ 127 5264
= 5332 5333
+ 142 5
+ 5335 1
= 5336 5316
all 5337
spec 23 17 2588
spec 5338 142 5339
spec 5334 51 5340
subst 5310 5324 5312 5331 5341
subst 5310 5312 5253 5322 5342
s 5252
= 1 5309
+ 5252 0
s 5346
+ 5308 0
s 5348
= 5349 208
add0 5252
law 5351
refl 5347
law 5353
subst 5350 5346 5252 5352 5354
addS 5252 0
law 5356
subst 5310 5347 5344 5355 5357
refl 5307
law 5359
subst 5345 5307 5344 5358 5360
= 2186 208
refl 5249
law 5363
subst 5362 148 5252 5268 5364
subst 5251 5344 5307 5361 5365
subst 5251 5307 5253 5343 5366
subst 5251 5253 5250 5306 5367
+ 1671 506
s 5369
= 184 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 2558
all 5375
all 5376
s 2177
s 5378
* 5379 5
s 5380
= 444 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 127
= 17 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
imp 5394 89
imp 5377 5395
imp 5396 89
imp 5397 89
imp 386 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
refl 128
law 5407
= 59 2188
imp 5409 89
all 5410
imp 5411 89
imp 5412 400
imp 659 5413
all 5414
imp 5415 89
= 184 5369
imp 5417 89
all 5418
imp 5419 89
imp 5420 2558
all 5421
all 5422
* 5378 5
s 5424
= 444 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 127
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 89
imp 5423 5439
imp 5440 89
imp 5441 89
imp 386 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
= 59 4938
imp 5451 89
all 5452
imp 5453 89
imp 5454 400
imp 395 5455
all 5456
imp 5457 89
imp 5458 5406
imp 5450 5459
imp 983 5091
all 5461
all 5462
imp 5463 1059
imp 5464 89
imp 5465 89
imp 386 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 505 5091
all 5475
all 5476
imp 5477 539
imp 5478 89
imp 5479 89
imp 386 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 514 5488
imp 5474 5489
all 5490
spec 1077 142 2588
spec 5491 148 5492
spec 5460 128 5493
mp 4966 5494 2588
imp 5415 4968
imp 4968 5415
imp 5497 89
imp 5496 5498
+ 391 17
= 59 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 400
imp 395 5505
all 5506
imp 395 1177
all 5508
imp 5507 5509
imp 5509 5507
imp 5511 89
imp 5510 5512
imp 5513 89
spec 2147 142 2588
spec 5514 17 5515
mp 5496 2588 2588
intro 5517
intro 5518
mp 5499 5516 5519
intro 5520
dne 5521
mp 5415 5522 2588
mp 4968 2588 5523
intro 5524
mp 5416 5495 5525
subst 5406 128 128 5408 5526
subst 5248 5249 5250 5368 5527
subst 5008 1 5 5220 5528
mp 4929 2588 5529
intro 5530
mp 5009 2588 2588
intro 5532
intro 5533
mp 5012 5212 5534
intro 5535
dne 5536
mp 4968 5537 2588
subst 1242 5 208 5538 3184
+ 391 253
s 5540
+ 5541 1
= 5542 2598
imp 5543 89
all 5544
imp 5545 89
+ 2603 5540
= 17 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5546 5552
imp 5553 89
imp 5554 89
imp 5223 5555
imp 5556 89
imp 5557 89
imp 386 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
s 128
+ 127 208
s 5335
= 5569 1
+ 51 3387
+ 142 6
= 1 5572
= 5572 1
+ 142 3381
= 5575 1
+ 51 5335
= 5577 371
+ 1 142
= 143 5579
spec 15 127 2588
spec 5580 1 5581
refl 5314
law 5583
subst 5578 128 3387 5582 5584
+ 142 371
+ 51 143
= 5586 5587
+ 255 8
+ 5 5264
= 5589 5590
all 5591
spec 34 127 2588
spec 5592 51 5593
spec 5588 1 5594
subst 5576 5314 5571 5585 5595
= 5572 143
refl 5568
law 5598
subst 5597 208 371 3106 5599
subst 5574 5313 5571 5596 5600
subst 5573 5568 5571 5601 5599
+ 3387 51
+ 5 142
+ 5604 51
= 5605 1
+ 1 5258
+ 5 371
+ 51 8
= 5608 5609
spec 34 1 2588
spec 33 51 5611
spec 5610 127 5612
+ 1 5287
+ 5 5323
= 5615 8
spec 5580 51 5581
refl 5614
law 5618
subst 5616 5287 5258 5617 5619
+ 5604 1
= 5621 5317
spec 23 1 2588
spec 22 127 5623
spec 5622 51 5624
subst 5606 5614 5607 5620 5625
subst 5606 5607 5571 5613 5626
s 3387
= 1 5605
+ 3387 0
s 5630
+ 5604 0
s 5632
= 5633 208
add0 3387
law 5635
refl 5631
law 5637
subst 5634 5630 3387 5636 5638
addS 3387 0
law 5640
subst 5606 5631 5628 5639 5641
refl 5603
law 5643
subst 5629 5603 5628 5642 5644
= 5569 208
refl 5567
law 5647
subst 5646 128 3387 5582 5648
subst 5570 5628 5603 5645 5649
subst 5570 5603 5571 5627 5650
subst 5570 5571 5568 5602 5651
= 1080 5381
imp 5653 89
all 5654
imp 5655 89
+ 5386 276
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5664 89
imp 5377 5665
imp 5666 89
imp 5667 89
imp 386 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5457 5676
imp 5450 5677
imp 5477 1093
imp 5679 89
imp 5680 89
imp 386 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 512 5689
imp 5474 5690
all 5691
spec 1108 142 2588
spec 5692 148 5693
spec 5678 128 5694
mp 4966 5695 2588
mp 5497 2588 2588
intro 5697
intro 5698
mp 5499 5516 5699
intro 5700
dne 5701
mp 4968 5702 2588
mp 5415 5696 5703
subst 5406 5567 5568 5652 5704
subst 5566 5249 5250 5368 5705
subst 5008 208 5 5539 5706
mp 4929 2588 5707
intro 5708
mp 4969 5531 5709
intro 5710
dne 5711
intro 5712
imp 5042 2471
imp 5714 89
imp 5715 89
imp 386 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 4980 5425
imp 5725 89
all 5726
imp 5727 89
+ 5430 4978
= 17 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5728 5734
imp 5735 89
imp 5736 89
imp 5423 5737
imp 5738 89
imp 5739 89
imp 386 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5724 5748
spec 5749 1 2588
mp 1902 5750 2588
mp 4966 5713 5751
mp 4929 2588 5752
intro 5753
gen 5754
mp 4886 4891 5755
intro 5756
dne 5757
intro 5758
gen 5759
intro 5760
gen 5761
mp 4679 4884 5762
intro 5763
gen 5764
gen 5765
mp 2222 4624 5766
intro 5767
= 59 1721
imp 5769 89
all 5770
imp 5771 89
imp 5772 400
imp 606 5773
spec 5774 1 2588
mp 399 5775 2588
= 70 142
imp 5777 89
all 5778
imp 5779 89
= 70 5335
imp 5781 89
all 5782
imp 5783 89
imp 1167 5784
imp 5780 5785
spec 2132 1 2588
spec 2131 17 5787
spec 5786 5 5788
mp 399 5789 2588
mp 731 5790 2588
mp 2138 5776 5791
intro 5792
intro 5793
gen 5794
intro 5795
mp 2142 2588 5796
spec 1071 1 2588
mp 399 5798 2588
imp 5784 1167
imp 5780 5800
spec 1290 1 2588
spec 1289 17 5802
spec 5801 5 5803
mp 399 5804 2588
mp 2138 5805 2588
mp 731 5799 5806
intro 5807
intro 5808
gen 5809
intro 5810
mp 2143 5797 5811
intro 5812
gen 5813
gen 5814
mp 2148 5768 5815
intro 5816
= 1344 2134
imp 5818 89
all 5819
imp 5820 89
= 1344 17
imp 5822 89
all 5823
= 1311 1721
imp 5825 89
all 5826
imp 5827 89
* 142 8
= 5829 2134
spec 5826 8 2588
* 255 18
= 5832 1
+ 1342 1344
* 255 17
+ 5835 1309
= 5836 1
= 1310 143
refl 1354
law 5839
subst 5838 1344 17 2588 5840
+ 1 1309
= 5836 5842
refl 5834
law 5844
subst 5843 1342 127 2588 5845
subst 5837 1354 2134 5841 5846
* 255 25
+ 5835 1311
= 5848 5849
* 500 8
+ 3584 2870
= 5851 5852
all 5853
spec 74 142 2588
spec 5854 5 5855
spec 5850 1 5856
subst 5833 5834 2134 5847 5857
mp 5830 5831 5858
intro 5859
mp 5828 2588 5860
intro 5861
gen 5862
mp 5824 2588 5863
intro 5864
dne 5865
mp 5821 2588 5866
intro 5867
gen 5868
mp 704 2588 5869
intro 5870
dne 5871
intro 5872
intro 5873
gen 5874
gen 5875
gen 5876
mp 2133 5817 5877
intro 5878
* 555 1115
= 184 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 1685
all 5885
all 5886
* 391 256
s 5888
* 5889 5
s 5890
= 254 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 142
= 17 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
imp 5904 89
imp 5887 5905
imp 5906 89
imp 5907 89
imp 386 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5884 568
all 5917
all 5918
= 1723 5891
imp 5920 89
all 5921
imp 5922 89
+ 5896 1721
= 17 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 89
imp 5919 5932
imp 5933 89
imp 5934 89
imp 386 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 1150 5943
imp 5916 5944
all 5945
all 5946
imp 1751 5947
all 5948
* 506 0
= 184 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 2311
all 5955
all 5956
* 500 0
s 5958
* 5959 5
s 5960
= 254 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 142
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5974 89
imp 5957 5975
imp 5976 89
imp 5977 89
imp 386 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5954 519
all 5987
all 5988
= 1723 5961
imp 5990 89
all 5991
imp 5992 89
+ 5966 1721
= 17 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 6001 89
imp 5989 6002
imp 6003 89
imp 6004 89
imp 386 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 4305 6013
imp 5986 6014
all 6015
all 6016
ind 1751
imp 554 1685
all 6019
all 6020
imp 6021 638
imp 6022 89
imp 6023 89
imp 386 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
= 1723 573
imp 6033 89
all 6034
imp 6035 89
+ 578 1721
= 17 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
imp 6044 89
imp 571 6045
imp 6046 89
imp 6047 89
imp 386 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 4792 6056
imp 6032 6057
all 6058
all 6059
* 5 0
* 17 0
= 1 6062
mul0 5
law 6064
refl 6061
law 6066
subst 6063 6061 0 6065 6067
= 1 18
= 13 5
imp 390 2311
all 6071
all 6072
imp 6073 4811
imp 6074 89
imp 6075 89
imp 386 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 390 1685
all 6085
all 6086
imp 6087 457
imp 6088 89
imp 6089 89
imp 386 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 206
spec 470 757 2588
spec 6099 5 6100
mp 6084 6101 2588
subst 1242 5 0 6102 3184
spec 3 1 2588
subst 6070 0 5 6103 6104
refl 8
law 6106
subst 6069 8 1 6105 6107
subst 4792 1 8 6108 2588
intro 6109
intro 6110
gen 6111
gen 6112
subst 6060 0 6061 6068 6113
mp 6017 6018 6114
= 127 208
imp 6116 89
all 6117
spec 213 17 2588
= 0 17
imp 4793 89
imp 692 6121
spec 204 0 2588
spec 6122 17 6123
mp 874 6124 3082
refl 17
law 6126
subst 1222 17 0 2588 6127
mp 6120 6125 6128
intro 6129
mp 1542 6119 6130
* 1671 1934
= 184 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 1845
all 6137
all 6138
* 506 501
s 6140
* 6141 5
s 6142
= 254 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 142
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 6139 6157
imp 6158 89
imp 6159 89
imp 386 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6136 1888
all 6169
all 6170
= 1723 6143
imp 6172 89
all 6173
imp 6174 89
+ 6148 1721
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 89
imp 6171 6184
imp 6185 89
imp 6186 89
imp 386 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 2073 6195
imp 6168 6196
all 6197
all 6198
imp 554 3552
all 6200
all 6201
imp 6202 638
imp 6203 89
imp 6204 89
imp 386 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 5110 2558
all 6214
all 6215
imp 6216 5130
imp 6217 89
imp 6218 89
imp 386 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 2561 6045
imp 6228 89
imp 6229 89
imp 386 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6227 6238
imp 6213 6239
all 6240
all 6241
+ 163 208
* 127 6
+ 4341 6
* 1 183
= 6245 6246
refl 127
law 6248
subst 2271 127 208 2588 6249
+ 3436 6
= 6251 1
+ 1 4415
+ 51 6253
* 208 6
* 6 183
= 1 6256
= 6256 1
* 371 3381
* 3381 3383
= 6260 1
+ 1 64
+ 3381 6262
+ 5 3358
+ 3383 6264
= 6265 1
+ 5 6262
+ 51 6267
+ 17 6264
+ 51 6269
= 6270 371
= 6269 1
+ 1 4412
+ 5 3386
= 6274 8
refl 6273
law 6276
subst 6275 4412 4415 4420 6277
+ 127 8
+ 5 128
= 6279 6280
all 6281
spec 34 5 2588
spec 6282 1 6283
spec 32 64 6284
subst 6272 6273 6253 6278 6285
refl 6268
law 6287
subst 6271 6267 6253 6286 6288
+ 3383 1
+ 51 25
= 6290 6291
+ 3381 1
= 6293 5609
all 6294
spec 23 51 2588
spec 6295 5 6296
spec 6292 6262 6297
subst 6266 6268 6254 6289 6298
* 51 3381
* 1 3381
+ 6300 6301
* 51 3383
* 5 3383
+ 6303 6304
= 6305 1
+ 3381 6301
+ 3383 6304
= 6308 6290
= 6304 1
+ 52 64
* 5 51
+ 6312 3358
= 6313 4422
refl 6311
law 6315
subst 6314 52 1 2677 6316
* 5 371
+ 6312 59
= 6318 6319
spec 74 1 2588
spec 73 51 6321
spec 6320 5 6322
subst 6310 6311 6262 6317 6323
refl 6307
law 6325
subst 6309 6301 6262 6324 6326
+ 1 6304
= 6305 6328
= 6303 1
* 51 51
+ 6331 372
+ 6331 3391
= 6333 1
+ 51 372
+ 51 3391
= 6336 371
refl 6335
law 6338
subst 6337 372 5 4424 6339
+ 1 3391
= 6333 6341
spec 56 51 2588
refl 6332
law 6344
subst 6342 6331 51 6343 6345
subst 6334 6335 3381 6340 6346
* 51 371
+ 6331 55
= 6348 6349
* 51 8
+ 372 55
= 6351 6352
all 6353
spec 74 51 2588
spec 6354 51 6355
spec 6350 5 6356
subst 6330 6332 3381 6347 6357
refl 6302
law 6359
subst 6329 6300 3381 6358 6360
subst 6306 6307 6263 6327 6361
spec 3406 3381 4362
subst 6261 6302 6263 6362 6363
subst 6261 6263 6254 6299 6364
* 371 6
* 3381 183
= 6367 3404
refl 6366
law 6369
subst 6368 6 3381 3435 6370
= 6256 6246
refl 6255
law 6373
subst 6372 208 371 3106 6374
subst 6258 6366 6259 6371 6375
subst 6258 6259 6254 6365 6376
subst 6257 6255 6254 6377 6374
+ 4415 371
+ 3359 3381
= 6380 1
+ 51 13
+ 64 6382
+ 51 3793
+ 3358 6384
= 6385 1
+ 64 13
+ 51 6387
+ 3358 3793
+ 51 6389
= 6390 371
+ 3358 8
+ 3358 1
+ 5 6393
= 6392 6394
+ 1575 8
+ 5 3361
= 6396 6397
all 6398
spec 34 64 2588
spec 6399 1 6400
spec 6395 5 6401
refl 6388
law 6403
subst 6391 6387 6253 6402 6404
+ 3358 371
+ 51 6393
= 6406 6407
spec 6399 51 6400
spec 6408 13 6409
subst 6386 6388 6254 6405 6410
+ 64 5608
+ 17 3381
+ 3358 6413
= 6414 6393
= 6413 1
+ 51 18
= 6417 371
spec 3415 1 3416
refl 5609
law 6420
subst 6418 8 13 6419 6421
+ 17 371
= 6423 6291
spec 6282 51 6283
spec 6424 1 6425
subst 6416 5609 6382 6422 6426
refl 6412
law 6428
subst 6415 5608 6382 6427 6429
+ 3359 1
+ 3358 25
= 6431 6432
+ 1575 5
+ 6434 1
= 6435 6396
all 6436
spec 23 64 2588
spec 6437 5 6438
spec 6433 371 6439
subst 6381 6412 6383 6430 6440
subst 6381 6383 6254 6411 6441
+ 4415 208
+ 3359 6
= 6444 6431
refl 6443
law 6446
subst 6445 208 371 3106 6447
+ 1 6
= 6251 6449
+ 4413 208
refl 6451
law 6452
subst 6450 4413 4415 4435 6453
subst 6252 6443 6379 6448 6454
subst 6252 6379 6254 6442 6455
subst 6252 6254 6255 6378 6456
subst 6247 208 127 6250 6457
* 1831 555
+ 6459 1115
= 184 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 3552
all 6465
all 6466
+ 1666 256
s 6468
* 6469 5
s 6470
= 254 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 142
= 17 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
imp 6484 89
imp 6467 6485
imp 6486 89
imp 6487 89
imp 386 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6464 2558
all 6497
all 6498
= 1723 6471
imp 6500 89
all 6501
imp 6502 89
+ 6476 1721
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 6511 89
imp 6499 6512
imp 6513 89
imp 6514 89
imp 386 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6227 6523
imp 6496 6524
all 6525
all 6526
imp 1447 6527
= 184 2011
imp 6529 89
all 6530
imp 6531 89
imp 6532 1845
all 6533
all 6534
s 2020
* 6536 5
s 6537
= 254 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 142
= 17 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
imp 6551 89
imp 6535 6552
imp 6553 89
imp 6554 89
imp 386 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 1905 2471
imp 6564 89
imp 6565 89
imp 386 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6532 1888
all 6575
all 6576
= 1723 6538
imp 6578 89
all 6579
imp 6580 89
+ 6543 1721
= 17 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
imp 6589 89
imp 6577 6590
imp 6591 89
imp 6592 89
imp 386 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6574 6601
imp 6563 6602
all 6603
all 6604
= 7 500
imp 6606 89
all 6607
imp 6608 89
* 3538 506
+ 6610 1115
= 184 6611
imp 6612 89
all 6613
imp 6614 89
* 3613 3538
= 59 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 401
all 6621
imp 6622 421
imp 6622 89
imp 6624 435
imp 6625 89
imp 6623 6626
imp 6627 89
imp 322 6628
imp 6615 6629
all 6630
all 6631
* 1671 500
+ 6633 256
s 6634
* 6635 5
s 6636
= 254 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 142
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
imp 6650 89
imp 6632 6651
imp 6652 89
imp 6653 89
imp 386 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 1938 5091
all 6663
all 6664
imp 6665 2062
imp 6666 89
imp 6667 89
imp 386 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6615 5091
all 6677
all 6678
= 1723 6637
imp 6680 89
all 6681
imp 6682 89
+ 6642 1721
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
imp 6679 6692
imp 6693 89
imp 6694 89
imp 386 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6676 6703
imp 6662 6704
all 6705
all 6706
imp 6609 6707
all 6708
imp 3996 6709
imp 3446 6710
imp 2773 6711
= 2870 17
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
= 7 391
imp 6718 89
all 6719
imp 6720 89
+ 3614 1115
= 184 6722
imp 6723 89
all 6724
imp 6725 89
v n14
* 6727 1671
= 59 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 401
all 6733
imp 6734 421
imp 6734 89
imp 6736 435
imp 6737 89
imp 6735 6738
imp 6739 89
imp 322 6740
imp 6726 6741
all 6742
all 6743
* 1831 500
+ 6745 256
s 6746
* 6747 5
s 6748
= 254 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 142
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 6744 6763
imp 6764 89
imp 6765 89
imp 386 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6726 1888
all 6775
all 6776
= 1723 6749
imp 6778 89
all 6779
imp 6780 89
+ 6754 1721
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 6777 6790
imp 6791 89
imp 6792 89
imp 386 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 2073 6801
imp 6774 6802
all 6803
all 6804
imp 6721 6805
all 6806
imp 4073 6807
imp 6717 6808
imp 2869 6809
all 6810
spec 2111 127 2588
spec 6811 17 6812
spec 6712 5 6813
mp 2277 6814 2588
mp 2278 6815 2588
mp 6605 6816 2588
spec 6528 1 6817
imp 3047 201
spec 125 208 2588
spec 6819 127 6820
mp 2353 6821 6250
mp 1406 6818 6822
subst 6242 6243 6244 6458 6823
mp 6199 2588 6824
intro 6825
gen 6826
mp 6118 6131 6827
intro 6828
dne 6829
intro 6830
gen 6831
mp 5949 6115 6832
intro 6833
intro 6834
gen 6835
gen 6836
mp 2128 5879 6837
intro 6838
= 405 142
imp 6840 89
all 6841
imp 6842 89
+ 2011 5114
= 184 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 1845
all 6849
all 6850
+ 2020 1123
s 6852
* 6853 5
s 6854
= 254 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 142
= 17 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
imp 6868 89
imp 6851 6869
imp 6870 89
imp 6871 89
imp 386 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6848 1888
all 6881
all 6882
= 1723 6855
imp 6884 89
all 6885
imp 6886 89
+ 6860 1721
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 6883 6896
imp 6897 89
imp 6898 89
imp 386 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 2073 6907
imp 6880 6908
all 6909
all 6910
imp 6843 6911
imp 2105 6912
all 6913
+ 1666 51
= 184 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 1685
all 6920
all 6921
+ 1689 51
s 6923
* 6924 5
s 6925
= 254 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 142
= 17 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6939 89
imp 6922 6940
imp 6941 89
imp 6942 89
imp 386 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6919 568
all 6952
all 6953
= 1723 6926
imp 6955 89
all 6956
imp 6957 89
+ 6931 1721
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
imp 6954 6967
imp 6968 89
imp 6969 89
imp 386 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 1150 6978
imp 6951 6979
all 6980
all 6981
imp 874 6982
ind 2105
imp 554 1845
all 6985
all 6986
imp 6987 638
imp 6988 89
imp 6989 89
imp 386 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 1891 6045
imp 6999 89
imp 7000 89
imp 386 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 2073 7009
imp 6998 7010
all 7011
all 7012
+ 70 51
s 163
= 7015 1
+ 51 4341
+ 163 51
= 1 7018
= 7018 1
+ 4341 51
+ 4344 1
= 7022 4357
spec 15 4341 2588
spec 7023 51 7024
= 7018 3084
= 701 3370
spec 66 17 2588
spec 7027 1 7028
refl 7014
law 7030
subst 7026 70 4341 7029 7031
subst 7020 7021 7017 7025 7032
subst 7019 7014 7017 7033 7031
s 4341
+ 4344 51
= 1 7036
= 7036 1
+ 4341 0
s 7039
+ 4344 0
s 7041
= 7042 208
add0 4341
law 7044
refl 7040
law 7046
subst 7043 7039 4341 7045 7047
addS 4341 0
law 7049
subst 7038 7040 7035 7048 7050
refl 7021
law 7052
subst 7037 7021 7035 7051 7053
= 7015 208
refl 802
law 7056
subst 7055 70 4341 7029 7057
subst 7016 7035 7021 7054 7058
subst 7016 7021 7017 7025 7059
subst 7016 7017 7014 7034 7060
imp 2881 1845
all 7062
all 7063
= 254 2902
imp 7065 89
all 7066
imp 7067 89
+ 2907 142
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7068 7074
imp 7075 89
imp 7076 89
imp 7064 7077
imp 7078 89
imp 7079 89
imp 386 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 2881 1888
all 7089
all 7090
= 1723 2902
imp 7092 89
all 7093
imp 7094 89
+ 2907 1721
= 17 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7095 7101
imp 7102 89
imp 7103 89
imp 7091 7104
imp 7105 89
imp 7106 89
imp 386 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 1902 7115
imp 7088 7116
all 7117
all 7118
s 2877
= 184 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 1845
all 7125
all 7126
s 2900
* 7128 5
s 7129
= 254 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 142
= 17 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
imp 7143 89
imp 7127 7144
imp 7145 89
imp 7146 89
imp 386 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 5015 1139
imp 7156 89
imp 7157 89
imp 386 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7124 1888
all 7167
all 7168
= 1723 7130
imp 7170 89
all 7171
imp 7172 89
+ 7135 1721
= 17 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7181 89
imp 7169 7182
imp 7183 89
imp 7184 89
imp 386 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7166 7193
imp 7155 7194
all 7195
all 7196
imp 7119 7197
imp 2278 7198
imp 2277 7199
= 1311 17
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
* 3538 555
= 59 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 401
all 7211
imp 7212 421
imp 7212 89
imp 7214 435
imp 7215 89
imp 7213 7216
imp 7217 89
imp 322 7218
imp 3933 7219
all 7220
all 7221
imp 7222 3954
imp 7223 89
imp 7224 89
imp 386 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 3933 568
all 7234
all 7235
imp 7236 3981
imp 7237 89
imp 7238 89
imp 386 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 598 7247
imp 7233 7248
all 7249
all 7250
s 3929
= 184 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 7219
all 7257
all 7258
s 3938
* 7260 5
s 7261
= 254 7262
imp 7263 89
all 7264
imp 7265 89
* 1 7262
+ 7267 142
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
imp 7275 89
imp 7259 7276
imp 7277 89
imp 7278 89
imp 386 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7256 568
all 7288
all 7289
= 1723 7262
imp 7291 89
all 7292
imp 7293 89
+ 7267 1721
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 89
imp 7290 7303
imp 7304 89
imp 7305 89
imp 386 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 1150 7314
imp 7287 7315
all 7316
all 7317
imp 7251 7318
imp 7205 7319
imp 2773 7320
all 7321
spec 1823 17 2588
spec 7322 5 7323
spec 7200 1 7324
mp 1664 7325 2588
mp 1665 7326 2588
mp 1751 7327 2588
subst 7013 802 7014 7061 7328
intro 7329
mp 6983 6984 7330
s 6243
s 208
+ 163 7333
+ 161 6
s 7335
= 7336 1
+ 51 4357
+ 51 7338
+ 161 404
= 1 7340
= 7340 1
+ 51 371
+ 4344 7343
+ 51 3381
+ 1570 7345
= 7346 1
+ 4344 371
+ 51 7348
+ 1570 3381
+ 51 7350
= 7351 371
= 7350 1
+ 51 7022
+ 1570 5
+ 51 7355
= 7356 371
+ 1570 1
+ 1 1570
= 7358 7359
spec 15 4344 2588
spec 7360 1 7361
refl 7354
law 7363
subst 7357 7022 4357 7362 7364
+ 1570 371
+ 51 7358
= 7366 7367
+ 2234 8
+ 2234 1
+ 5 7370
= 7369 7371
all 7372
spec 34 4344 2588
spec 7373 51 7374
spec 7368 1 7375
subst 7353 7354 7338 7365 7376
refl 7349
law 7378
subst 7352 7348 7338 7377 7379
spec 7368 371 7375
subst 7347 7349 7339 7380 7381
+ 4344 7333
+ 1570 404
= 7384 7358
= 404 1
+ 371 51
+ 3381 51
= 7388 1
+ 51 3084
+ 51 3087
= 7391 371
refl 7390
law 7393
subst 7392 3084 371 3086 7394
spec 6295 1 6296
spec 6294 51 7396
subst 7389 7390 7343 7395 7397
s 371
= 1 7388
+ 371 0
s 7401
+ 3381 0
s 7403
= 7404 208
add0 371
law 7406
refl 7402
law 7408
subst 7405 7401 371 7407 7409
addS 371 0
law 7411
subst 7389 7402 7399 7410 7412
refl 7387
law 7414
subst 7400 7387 7399 7413 7415
= 404 208
refl 7333
law 7418
subst 7417 208 371 3106 7419
subst 7386 7399 7387 7416 7420
subst 7386 7387 7343 7398 7421
refl 7383
law 7423
subst 7385 7333 7343 7422 7424
+ 1 404
= 7340 7426
* 1 142
= 1344 7428
spec 66 127 2588
spec 7429 5 7430
refl 7334
law 7432
subst 7427 163 4344 7431 7433
subst 7342 7383 7344 7425 7434
subst 7342 7344 7339 7382 7435
subst 7341 7334 7339 7436 7433
+ 7338 51
+ 5 1570
+ 51 7439
+ 7440 51
= 7441 1
+ 4357 51
+ 51 7443
+ 7439 51
+ 51 7445
= 7446 371
= 7445 1
+ 51 4344
+ 1 7449
spec 5610 4344 5612
+ 1 7036
+ 1570 51
+ 5 7453
= 7454 8
spec 7360 51 7361
refl 7452
law 7457
subst 7455 7036 7449 7456 7458
+ 7439 1
+ 5 7358
= 7460 7461
spec 22 4344 5623
spec 7462 51 7463
subst 7448 7452 7450 7459 7464
subst 7448 7450 7338 7451 7465
refl 7444
law 7467
subst 7447 7443 7338 7466 7468
+ 7440 1
+ 51 7460
= 7470 7471
spec 6295 4357 6296
spec 7472 51 7473
subst 7442 7444 7339 7469 7474
s 7338
= 1 7441
+ 7338 0
s 7478
+ 7440 0
s 7480
= 7481 208
add0 7338
law 7483
refl 7479
law 7485
subst 7482 7478 7338 7484 7486
addS 7338 0
law 7488
subst 7442 7479 7476 7487 7489
refl 7438
law 7491
subst 7477 7438 7476 7490 7492
= 7336 208
= 7335 1
+ 4344 208
+ 1570 6
= 7497 7358
refl 7496
law 7499
subst 7498 208 371 3106 7500
= 7335 6449
refl 6243
law 7503
subst 7502 163 4344 7431 7504
subst 7495 7496 7348 7501 7505
subst 7495 7348 7338 7377 7506
refl 7332
law 7508
subst 7494 6243 7338 7507 7509
subst 7337 7476 7438 7493 7510
subst 7337 7438 7339 7475 7511
subst 7337 7339 7334 7437 7512
+ 3477 183
= 59 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 400
imp 602 7519
all 7520
+ 3698 276
= 59 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 400
imp 659 7527
all 7528
+ 6459 1934
= 184 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 3552
all 7535
all 7536
+ 1666 501
s 7538
* 7539 5
s 7540
= 254 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 142
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
imp 7554 89
imp 7537 7555
imp 7556 89
imp 7557 89
imp 386 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7534 2558
all 7567
all 7568
= 1723 7541
imp 7570 89
all 7571
imp 7572 89
+ 7546 1721
= 17 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7573 7579
imp 7580 89
imp 7581 89
imp 7569 7582
imp 7583 89
imp 7584 89
imp 386 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 2583 7593
imp 7566 7594
all 7595
all 7596
s 7530
= 184 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 3552
all 7603
all 7604
s 7539
* 7606 5
s 7607
= 254 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 142
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
imp 7621 89
imp 7605 7622
imp 7623 89
imp 7624 89
imp 386 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7602 2558
all 7634
all 7635
= 1723 7608
imp 7637 89
all 7638
imp 7639 89
+ 7613 1721
= 17 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
imp 7648 89
imp 7636 7649
imp 7650 89
imp 7651 89
imp 386 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 2583 7660
imp 7633 7661
all 7662
all 7663
imp 7597 7664
imp 7529 7665
imp 1830 6629
all 7667
all 7668
imp 7669 1864
imp 7670 89
imp 7671 89
imp 386 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 554 5091
all 7681
all 7682
imp 7683 587
imp 7684 89
imp 7685 89
imp 386 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 1830 5091
all 7695
all 7696
imp 7697 1918
imp 7698 89
imp 7699 89
imp 386 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7694 7708
imp 7680 7709
all 7710
all 7711
imp 1938 6629
all 7713
all 7714
imp 7715 1958
imp 7716 89
imp 7717 89
imp 386 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 6665 1985
imp 7727 89
imp 7728 89
imp 386 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7694 7737
imp 7726 7738
all 7739
all 7740
imp 7712 7741
imp 403 7742
all 7743
imp 1830 6741
all 7745
all 7746
imp 7747 1864
imp 7748 89
imp 7749 89
imp 386 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 1930
all 7759
all 7760
imp 1938 6741
all 7762
all 7763
imp 7764 1958
imp 7765 89
imp 7766 89
imp 386 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 1997
all 7776
all 7777
imp 7761 7778
imp 512 7779
all 7780
all 7781
spec 2005 127 2588
spec 7782 17 7783
spec 7744 6243 7784
spec 7666 6 7785
= 1311 7514
imp 7787 89
all 7788
imp 7789 89
+ 406 1
= 7791 183
imp 7792 89
all 7793
imp 7794 89
spec 196 6 2588
= 5264 183
imp 7797 89
all 7798
imp 7799 89
= 7791 255
imp 7801 89
all 7802
imp 7803 89
= 1080 500
imp 7805 89
all 7806
imp 7807 89
= 5276 5
imp 7809 89
all 7810
imp 7811 89
= 1080 5
imp 7813 89
all 7814
imp 7815 89
imp 7812 7816
imp 7808 7817
+ 523 1
= 7819 17
imp 7820 89
all 7821
imp 7822 89
= 7819 5
imp 7824 89
all 7825
imp 7826 89
imp 123 7827
imp 7823 7828
all 7829
spec 140 404 2588
spec 7830 142 7831
spec 7818 6 7832
mp 7804 7833 2588
= 6 0
imp 7835 89
= 1311 183
imp 7837 89
all 7838
imp 7839 89
= 2870 5
imp 7841 89
all 7842
imp 7843 89
imp 207 7812
imp 7844 7845
spec 2009 142 2588
spec 7846 6 7847
= 1311 3477
imp 7849 89
all 7850
imp 7851 89
= 2870 3698
imp 7853 89
all 7854
imp 7855 89
+ 3698 5
= 2870 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 7844
imp 7856 7862
= 3494 17
imp 7864 89
all 7865
imp 7866 89
= 3494 18
imp 7868 89
all 7869
imp 7870 89
= 3494 5
imp 7872 89
all 7873
imp 7874 89
imp 7871 7875
imp 7867 7876
all 7877
spec 1290 142 2588
spec 7878 161 7879
spec 7863 6 7880
= 161 161
spec 7850 17 2588
refl 161
law 7884
mp 7882 7883 7885
intro 7886
mp 7852 7881 7887
mp 7790 7888 2588
mp 7840 7848 7889
nz 5
law 7891
mp 7836 7890 7892
mp 7800 7834 7893
mp 7795 7796 7894
intro 7895
mp 2770 2588 2588
intro 7897
intro 7898
mp 2772 2588 7899
intro 7900
dne 7901
spec 2769 1 7902
mp 602 7903 2588
mp 1658 7904 2588
subst 7526 1 142 7905 2588
mp 7790 7896 7906
intro 7907
dne 7908
intro 7909
intro 7910
gen 7911
mp 7521 7786 7912
= 7 404
imp 7914 89
all 7915
imp 7916 89
= 184 406
imp 7918 89
all 7919
imp 7920 89
= 7791 5
imp 7922 89
all 7923
imp 7924 89
imp 7925 201
imp 7921 7926
= 444 17
imp 7928 89
all 7929
imp 7930 89
= 444 5
imp 7932 89
all 7933
imp 7934 89
imp 123 7935
imp 7931 7936
all 7937
spec 140 208 2588
spec 7938 7333 7939
spec 7927 127 7940
spec 190 1 2588
spec 189 208 7942
spec 117 1 2588
mp 117 7943 7944
mp 7917 7941 7945
mp 6843 7946 2588
mp 1406 2588 7947
mp 2104 7913 7948
subst 6242 7332 7334 7513 7949
intro 7950
intro 7951
gen 7952
mp 6914 7331 7953
intro 7954
intro 7955
intro 7956
gen 7957
gen 7958
gen 7959
mp 2112 6839 7960
intro 7961
+ 163 1
= 7963 17
imp 7964 89
all 7965
imp 7966 89
= 128 163
imp 7968 89
all 7969
imp 7970 89
= 143 161
imp 7972 89
all 7973
imp 7974 89
= 162 5
imp 7976 89
all 7977
imp 7978 89
imp 7979 936
imp 7975 7980
= 5264 17
imp 7982 89
all 7983
imp 7984 89
= 5264 5
imp 7986 89
all 7987
imp 7988 89
imp 123 7989
imp 7985 7990
all 7991
spec 140 17 2588
spec 7992 70 7993
spec 7981 5 7994
= 143 1342
imp 7996 89
all 7997
imp 7998 89
imp 692 7999
spec 722 17 2588
spec 8000 1 8001
imp 6121 692
imp 112 8003
spec 225 0 2588
spec 8004 1 8005
spec 112 1 2588
mp 112 8006 8007
refl 0
law 8009
subst 206 0 1 2588 8010
mp 206 2588 8011
intro 8012
mp 6121 8008 8013
mp 692 8002 8014
mp 7971 7995 8015
= 163 1
imp 8017 7979
spec 125 70 2588
spec 8018 5 8019
mp 1164 8020 2588
mp 7967 8016 8021
intro 8022
mul0 17
law 8024
= 163 701
refl 70
law 8027
subst 8026 1 0 2588 8028
subst 8017 6062 0 8025 8029
= 1 163
subst 8031 70 5 2588 8028
subst 1454 70 0 8030 8032
mp 1241 2588 8033
intro 8034
mp 207 8023 8035
mp 132 2588 8036
intro 8037
gen 8038
mp 1166 2588 8039
intro 8040
dne 8041
intro 8042
intro 8043
gen 8044
gen 8045
mp 2010 7962 8046
intro 8047
imp 2488 3552
all 8049
all 8050
imp 8051 2531
imp 8052 89
imp 8053 89
imp 386 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 983 6629
all 8065
all 8066
imp 8067 1059
imp 8068 89
imp 8069 89
imp 386 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
* 255 142
spec 1113 8082 2588
spec 8081 127 8083
+ 255 142
s 8085
+ 8086 1
= 8087 5116
imp 8088 89
all 8089
imp 8090 89
+ 5121 8085
= 17 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8091 8097
imp 8098 89
imp 8099 89
imp 6216 8100
imp 8101 89
imp 8102 89
imp 386 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 2488 2558
all 8112
all 8113
= 3727 2493
imp 8115 89
all 8116
imp 8117 89
+ 2498 3725
= 17 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8118 8124
imp 8125 89
imp 8126 89
imp 8114 8127
imp 8128 89
imp 8129 89
imp 386 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 395 5142
all 8139
imp 8140 89
s 1671
= 184 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 5091
all 8147
all 8148
s 1934
* 8150 5
s 8151
= 444 8152
imp 8153 89
all 8154
imp 8155 89
* 1 8152
+ 8157 127
= 17 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8156 8163
imp 8164 89
imp 8165 89
imp 8149 8166
imp 8167 89
imp 8168 89
imp 386 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
= 3793 42
= 59 2293
imp 8179 89
all 8180
imp 8181 89
imp 8182 5142
all 8183
imp 8184 89
= 17 208
imp 8184 8186
imp 8185 1454
imp 8188 89
imp 8187 8189
imp 5110 3552
all 8191
all 8192
= 2434 5116
imp 8194 89
all 8195
imp 8196 89
+ 5121 255
= 17 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8197 8203
imp 8204 89
imp 8205 89
imp 8193 8206
imp 8207 89
imp 8208 89
imp 386 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 3503 6629
all 8218
all 8219
imp 8220 3522
imp 8221 89
imp 8222 89
imp 386 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8146 6629
all 8232
all 8233
imp 8234 8166
imp 8235 89
imp 8236 89
imp 386 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 395 400
imp 2302 8246
all 8247
imp 8248 1151
imp 8248 89
imp 8250 1153
imp 8251 89
imp 8249 8252
imp 8253 89
imp 8245 8254
imp 8231 8255
= 184 1831
imp 8257 89
all 8258
imp 8259 89
* 6727 3613
= 59 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 401
all 8266
imp 8267 421
imp 8267 89
imp 8269 435
imp 8270 89
imp 8268 8271
imp 8272 89
imp 322 8273
imp 8260 8274
all 8275
all 8276
* 5106 5
s 8278
= 254 8279
imp 8280 89
all 8281
imp 8282 89
* 1 8279
+ 8284 142
= 17 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 8283 8290
imp 8291 89
imp 8292 89
imp 8277 8293
imp 8294 89
imp 8295 89
imp 386 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
s 1831
= 184 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 8274
all 8310
all 8311
s 5106
* 8313 5
s 8314
= 444 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 127
= 17 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
imp 8328 89
imp 8312 8329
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
imp 510 400
imp 1676 8341
all 8342
imp 8343 1151
imp 8343 89
imp 8345 1153
imp 8346 89
imp 8344 8347
imp 8348 89
imp 8340 8349
imp 8304 8350
all 8351
v n15
* 8353 6727
= 59 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 401
all 8359
imp 8360 421
imp 8360 89
imp 8362 435
imp 8363 89
imp 8361 8364
imp 8365 89
imp 322 8366
imp 554 8367
all 8368
all 8369
imp 8370 638
imp 8371 89
imp 8372 89
imp 386 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 1119 8367
all 8382
all 8383
imp 8384 1139
imp 8385 89
imp 8386 89
imp 386 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 1836 607
all 8396
imp 8397 1151
imp 8397 89
imp 8399 1153
imp 8400 89
imp 8398 8401
imp 8402 89
imp 8395 8403
imp 8381 8404
all 8405
all 8406
spec 1162 2315 2588
spec 8407 142 8408
spec 8352 1 8409
spec 8256 17 8410
mp 8062 8411 2588
mp 8217 8412 2588
mp 8188 2588 2588
intro 8414
intro 8415
mp 8190 8413 8416
intro 8417
dne 8418
= 2870 3246
imp 8420 89
all 8421
imp 8422 89
= 3494 2293
imp 8424 89
all 8425
imp 8426 89
imp 2302 1177
all 8428
imp 510 1177
all 8430
imp 8429 8431
imp 8427 8432
= 3602 17
imp 8434 89
all 8435
imp 8436 89
imp 559 1177
all 8438
imp 1179 8439
imp 8437 8440
all 8441
spec 1185 255 2588
spec 8442 2315 8443
spec 8433 142 8444
* 255 500
= 8446 2315
spec 8421 500 2588
= 1 3246
* 1 391
= 3494 8450
spec 66 500 2588
spec 8451 255 8452
refl 2315
law 8454
subst 8449 2315 8446 8453 8455
mp 8447 8448 8456
intro 8457
mp 8423 8445 8458
mp 8184 8459 2588
mp 8140 2588 8460
intro 8461
mp 8185 8419 8462
subst 1222 17 1 8463 6127
refl 13
law 8465
subst 8178 1 17 8464 8466
imp 3503 5091
all 8468
all 8469
= 444 3508
imp 8471 89
all 8472
imp 8473 89
+ 3513 127
= 17 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8474 8480
imp 8481 89
imp 8482 89
imp 8470 8483
imp 8484 89
imp 8485 89
imp 386 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 510 8246
all 8495
imp 8496 89
imp 8497 8177
imp 8494 8498
imp 983 5166
all 8500
all 8501
imp 8502 1059
imp 8503 89
imp 8504 89
imp 386 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 505 5166
all 8514
all 8515
imp 8516 539
imp 8517 89
imp 8518 89
imp 386 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 563 8527
imp 8513 8528
all 8529
spec 1077 255 2588
spec 8530 142 8531
spec 8499 13 8532
mp 8138 8533 2588
mp 8141 8534 2588
subst 8177 13 18 8467 8535
mp 8111 2588 8536
intro 8537
s 13
s 3793
= 8540 42
mp 8187 2588 2588
intro 8542
intro 8543
mp 8190 8413 8544
intro 8545
dne 8546
imp 5144 8141
imp 8548 89
imp 8184 8549
imp 8549 8184
imp 8551 89
imp 8550 8552
imp 8431 89
imp 8439 8554
imp 8555 89
imp 8429 8556
imp 8556 8429
imp 8558 89
imp 8557 8559
imp 8560 89
* 1671 127
= 59 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 1177
all 8567
imp 1879 1177
all 8569
imp 8570 1641
imp 8571 89
imp 8568 8572
imp 8572 8568
imp 8574 89
imp 8573 8575
imp 8576 89
all 8577
spec 1650 500 2588
spec 8578 255 8579
spec 8561 142 8580
mp 8551 2588 2588
intro 8582
intro 8583
mp 8553 8581 8584
intro 8585
dne 8586
mp 5144 2588 2588
mp 8140 8588 2588
intro 8589
mp 8549 8587 8590
mp 8184 8547 8591
subst 1222 17 208 8592 6127
= 8540 1
+ 208 5
+ 6 17
= 1 8596
= 8596 1
+ 371 5
spec 6294 5 7396
= 8596 42
refl 8595
law 8602
subst 8601 208 371 3106 8603
subst 8598 8599 6382 8600 8604
subst 8597 8595 6382 8605 8603
+ 13 51
+ 3793 51
= 8608 1
+ 1 3381
spec 5610 5 5612
+ 1 3087
+ 5 3418
= 8613 8
refl 8612
law 8615
subst 8614 3087 3381 3417 8616
+ 3793 1
= 8618 31
spec 22 5 5623
spec 8619 51 8620
subst 8609 8612 8610 8617 8621
subst 8609 8610 6382 8611 8622
= 1 8608
+ 13 0
s 8625
+ 3793 0
s 8627
= 8628 208
add0 13
law 8630
refl 8626
law 8632
subst 8629 8625 13 8631 8633
addS 13 0
law 8635
subst 8609 8626 8539 8634 8636
refl 8607
law 8638
subst 8624 8607 8539 8637 8639
subst 8594 8607 6382 8623 8640
subst 8594 6382 8595 8606 8641
subst 8541 208 17 8593 8642
= 1080 8152
imp 8644 89
all 8645
imp 8646 89
+ 8157 276
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 89
imp 8149 8656
imp 8657 89
imp 8658 89
imp 386 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8496 8667
imp 8494 8668
imp 8516 1093
imp 8670 89
imp 8671 89
imp 386 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 561 8680
imp 8513 8681
all 8682
spec 1108 255 2588
spec 8683 142 8684
spec 8669 13 8685
mp 8138 8686 2588
mp 8140 8687 2588
subst 8177 8539 18 8643 8688
mp 8111 2588 8689
intro 8690
mp 8141 8538 8691
intro 8692
dne 8693
intro 8694
imp 5094 2531
imp 8696 89
imp 8697 89
imp 386 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
= 1723 3508
imp 8707 89
all 8708
imp 8709 89
+ 3513 1721
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8710 8716
imp 8717 89
imp 8718 89
imp 8470 8719
imp 8720 89
imp 8721 89
imp 386 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8706 8730
imp 8231 8731
imp 3503 5166
all 8733
all 8734
imp 8735 8483
imp 8736 89
imp 8737 89
imp 386 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8260 5166
all 8747
all 8748
= 1723 8279
imp 8750 89
all 8751
imp 8752 89
+ 8284 1721
= 17 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
imp 8761 89
imp 8749 8762
imp 8763 89
imp 8764 89
imp 386 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8746 8773
imp 8304 8774
all 8775
spec 8776 1 2588
spec 8732 5 8777
mp 8062 8778 2588
mp 5053 8779 2588
mp 8138 8695 8780
mp 8111 2588 8781
intro 8782
gen 8783
mp 8064 8084 8784
intro 8785
dne 8786
intro 8787
intro 8788
gen 8789
gen 8790
intro 8791
intro 8792
gen 8793
gen 8794
gen 8795
gen 8796
mp 2006 8048 8797
intro 8798
= 444 6538
imp 8800 89
all 8801
imp 8802 89
+ 6543 127
= 17 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
imp 8811 89
imp 6535 8812
imp 8813 89
imp 8814 89
imp 386 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 983 3552
all 8826
all 8827
imp 8828 1059
imp 8829 89
imp 8830 89
imp 386 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
spec 1113 1438 2588
spec 8842 161 8843
s 2011
= 184 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 1888
all 8850
all 8851
s 6536
* 8853 5
s 8854
= 8087 8855
imp 8856 89
all 8857
imp 8858 89
* 1 8855
+ 8860 8085
= 17 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8859 8866
imp 8867 89
imp 8868 89
imp 8852 8869
imp 8870 89
imp 8871 89
imp 386 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8114 2531
imp 8881 89
imp 8882 89
imp 386 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 5474 89
all 8894
imp 8895 89
spec 1113 142 2588
spec 8896 127 8897
s 6459
= 184 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 2558
all 8904
all 8905
+ 500 255
s 8907
+ 8908 1
s 1752
* 8910 5
s 8911
= 8909 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 8907
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
imp 8925 89
imp 8906 8926
imp 8927 89
imp 8928 89
imp 386 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
= 184 6459
imp 8938 89
all 8939
imp 8940 89
imp 8941 2558
all 8942
all 8943
* 1752 5
s 8945
= 1723 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 1721
= 17 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
imp 8959 89
imp 8944 8960
imp 8961 89
imp 8962 89
imp 386 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
* 3538 1671
s 8972
= 184 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 5091
all 8978
all 8979
s 8845
* 8981 5
s 8982
= 444 8983
imp 8984 89
all 8985
imp 8986 89
* 1 8983
+ 8988 127
= 17 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8987 8994
imp 8995 89
imp 8996 89
imp 8980 8997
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
= 18 3387
= 59 2020
imp 9010 89
all 9011
imp 9012 89
imp 9013 400
imp 8182 9014
all 9015
imp 9016 89
= 127 6
imp 9016 9018
imp 9017 1453
imp 9020 89
imp 9019 9021
imp 8903 3552
all 9023
all 9024
= 3452 8912
imp 9026 89
all 9027
imp 9028 89
+ 8917 500
= 17 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9029 9035
imp 9036 89
imp 9037 89
imp 9025 9038
imp 9039 89
imp 9040 89
imp 386 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 8941 3552
all 9050
all 9051
= 254 8946
imp 9053 89
all 9054
imp 9055 89
+ 8951 142
= 17 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
imp 9064 89
imp 9052 9065
imp 9066 89
imp 9067 89
imp 386 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 184 8972
imp 9077 89
all 9078
imp 9079 89
imp 9080 6629
all 9081
all 9082
* 8845 5
s 9084
= 2434 9085
imp 9086 89
all 9087
imp 9088 89
* 1 9085
+ 9090 255
= 17 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9089 9096
imp 9097 89
imp 9098 89
imp 9083 9099
imp 9100 89
imp 9101 89
imp 386 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 8977 6629
all 9111
all 9112
imp 9113 8997
imp 9114 89
imp 9115 89
imp 386 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
= 59 1666
imp 9125 89
all 9126
imp 9127 89
imp 9128 400
imp 2302 9129
all 9130
imp 9131 3373
imp 9131 89
imp 9133 1242
imp 9134 89
imp 9132 9135
imp 9136 89
imp 9124 9137
imp 9110 9138
* 3613 1831
= 184 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 8274
all 9145
all 9146
* 8899 5
s 9148
= 254 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 142
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
imp 9162 89
imp 9147 9163
imp 9164 89
imp 9165 89
imp 386 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
s 9140
= 184 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 8274
all 9180
all 9181
s 8899
* 9183 5
s 9184
= 444 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 127
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
imp 9198 89
imp 9182 9199
imp 9200 89
imp 9201 89
imp 386 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
= 59 2011
imp 9211 89
all 9212
imp 9213 89
imp 9214 400
imp 1676 9215
all 9216
imp 9217 1151
imp 9217 89
imp 9219 1153
imp 9220 89
imp 9218 9221
imp 9222 89
imp 9210 9223
imp 9174 9224
all 9225
spec 8407 3698 8408
spec 9226 5 9227
spec 9139 127 9228
mp 9076 9229 2588
mp 9049 9230 2588
mp 9020 2588 2588
intro 9232
intro 9233
mp 9022 9231 9234
intro 9235
dne 9236
= 3494 1689
imp 9238 89
all 9239
imp 9240 89
= 500 51
= 51 500
spec 3134 500 3135
mp 3486 2588 2588
intro 9245
intro 9246
mp 3492 2588 9247
intro 9248
dne 9249
mp 3486 9244 9250
refl 500
law 9252
subst 3487 500 51 2588 9253
mp 9243 9251 9254
intro 9255
= 3494 391
imp 9257 89
all 9258
imp 9259 89
imp 510 9014
= 3494 3246
imp 9262 89
all 9263
imp 9264 89
= 3602 2293
imp 9266 89
all 9267
imp 9268 89
imp 8429 8439
imp 9269 9270
* 555 1
= 9272 17
imp 9273 89
all 9274
imp 9275 89
imp 1179 8570
imp 9276 9277
all 9278
spec 1185 500 2588
spec 9279 2315 9280
spec 9271 3698 9281
= 2315 2315
spec 9263 255 2588
mp 9283 9284 8455
intro 9285
mp 9265 9282 9286
mp 9016 9287 2588
spec 9261 500 9288
spec 92 500 2588
mp 9260 9289 9290
mp 9241 9291 2588
mp 9242 9256 9292
intro 9293
= 3698 3698
spec 9239 142 2588
refl 3698
law 9297
mp 9295 9296 9298
intro 9299
mp 9241 9294 9300
intro 9301
mp 9017 9237 9302
subst 2271 127 5 9303 6249
= 18 25
imp 8140 8186
imp 8141 1454
imp 9307 89
imp 9306 9308
imp 6216 8206
imp 9310 89
imp 9311 89
imp 386 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 8470 3522
imp 9321 89
imp 9322 89
imp 386 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 8496 1151
imp 8497 1153
imp 9333 89
imp 9332 9334
imp 9335 89
imp 8177 9336
imp 9331 9337
imp 8749 8293
imp 9339 89
imp 9340 89
imp 386 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 8309 5166
all 9350
all 9351
imp 9352 8329
imp 9353 89
imp 9354 89
imp 386 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 559 8341
all 9364
imp 9365 1151
imp 9365 89
imp 9367 1153
imp 9368 89
imp 9366 9369
imp 9370 89
imp 9363 9371
imp 9349 9372
all 9373
= 59 6727
imp 9375 89
all 9376
imp 9377 89
imp 9378 401
all 9379
imp 9380 421
imp 9380 89
imp 9382 435
imp 9383 89
imp 9381 9384
imp 9385 89
imp 322 9386
imp 554 9387
all 9388
all 9389
imp 9390 638
imp 9391 89
imp 9392 89
imp 386 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 1119 9387
all 9402
all 9403
imp 9404 1139
imp 9405 89
imp 9406 89
imp 386 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 1879 607
all 9416
imp 9417 1151
imp 9417 89
imp 9419 1153
imp 9420 89
imp 9418 9421
imp 9422 89
imp 9415 9423
imp 9401 9424
all 9425
all 9426
spec 1162 255 2588
spec 9427 142 9428
spec 9374 1 9429
spec 9338 17 9430
mp 8891 9431 2588
mp 9320 9432 2588
mp 9307 2588 2588
intro 9434
intro 9435
mp 9309 9433 9436
intro 9437
dne 9438
mp 8141 9439 2588
subst 1222 17 1 9440 6127
subst 9305 1 17 9441 6107
subst 9009 5 127 9304 9442
imp 395 9014
all 9444
imp 9445 89
imp 9080 5091
all 9447
all 9448
= 444 9085
imp 9450 89
all 9451
imp 9452 89
+ 9090 127
= 17 9454
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 9453 9459
imp 9460 89
imp 9461 89
imp 9449 9462
imp 9463 89
imp 9464 89
imp 386 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 510 9129
all 9474
imp 9475 89
imp 9476 9008
imp 9473 9477
spec 8530 3698 8531
spec 9478 8 9479
mp 8971 9480 2588
imp 659 8246
all 9482
imp 731 8246
all 9484
imp 5509 9485
spec 1190 142 2588
spec 9486 255 9487
imp 9013 8246
all 9489
= 1311 1689
imp 9491 89
all 9492
imp 9493 89
= 2870 2020
imp 9495 89
all 9496
imp 9497 89
imp 9128 1177
all 9499
imp 9500 5509
imp 9498 9501
imp 1179 8431
imp 7867 9503
all 9504
spec 1185 142 2588
spec 9505 3698 9506
spec 9502 255 9507
= 4382 3698
spec 9492 500 2588
= 1 1689
spec 8451 142 8452
subst 9511 3698 4382 9512 9298
mp 9509 9510 9513
intro 9514
mp 9494 9508 9515
imp 731 8341
all 9517
imp 8431 9518
spec 1190 255 2588
spec 9519 3698 9520
mp 9445 9521 2588
mp 9490 9516 9522
mp 9483 9488 9523
mp 8140 2588 9524
intro 9525
mp 9446 9481 9526
subst 9008 8 2134 9443 9527
mp 8937 2588 9528
intro 9529
s 18
= 9531 3387
= 9531 25
mp 9306 2588 2588
intro 9534
intro 9535
mp 9309 9433 9536
intro 9537
dne 9538
mp 8140 9539 2588
subst 1222 17 208 9540 6127
= 9531 1
+ 5 208
+ 17 6
= 1 9544
= 9544 1
= 9544 25
refl 9543
law 9548
subst 9547 208 371 3106 9549
subst 9546 5608 6382 6427 9550
subst 9545 9543 6382 9551 9549
= 9531 208
refl 9
law 9554
subst 9553 8 13 6419 9555
subst 9542 8539 8607 8640 9556
subst 9542 8607 6382 8623 9557
subst 9542 6382 9543 9552 9558
subst 9533 208 17 9541 9559
subst 9532 5 127 9304 9560
= 1080 8983
imp 9562 89
all 9563
imp 9564 89
+ 8988 276
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 8980 9574
imp 9575 89
imp 9576 89
imp 386 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9475 9585
imp 9473 9586
spec 8683 3698 8684
spec 9587 8 9588
mp 8971 9589 2588
imp 731 9129
all 9591
imp 9500 9592
spec 1190 3698 2588
spec 9593 255 9594
imp 9483 89
imp 8496 9596
imp 9597 89
imp 9490 9598
imp 9598 9490
imp 9600 89
imp 9599 9601
imp 5509 89
imp 8439 9603
imp 9604 89
imp 9500 9605
imp 9605 9500
imp 9607 89
imp 9606 9608
imp 9609 89
spec 8578 142 8579
spec 9610 255 9611
mp 9600 2588 2588
intro 9613
intro 9614
mp 9602 9612 9615
intro 9616
dne 9617
= 3602 391
imp 9619 89
all 9620
imp 9621 89
mp 3598 2588 2588
intro 9623
intro 9624
mp 3600 2588 9625
intro 9626
dne 9627
spec 3597 1 9628
mp 510 9629 2588
mp 1658 9630 2588
subst 510 1 391 9631 2588
mp 9622 2588 9632
intro 9633
dne 9634
intro 9635
intro 9636
gen 9637
mp 8496 2588 9638
spec 9519 142 9520
mp 8140 9640 2588
mp 9483 9639 9641
intro 9642
mp 9598 9618 9643
mp 9490 9595 9644
mp 9445 9590 9645
subst 9008 9 2134 9561 9646
mp 8937 2588 9647
intro 9648
mp 8141 9530 9649
intro 9650
dne 9651
intro 9652
= 2187 9085
imp 9654 89
all 9655
imp 9656 89
+ 9090 2185
= 17 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9657 9663
imp 9664 89
imp 9665 89
imp 9449 9666
imp 9667 89
imp 9668 89
imp 386 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 8494 9677
imp 9110 9678
= 444 8279
imp 9680 89
all 9681
imp 9682 89
+ 8284 127
= 17 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9683 9689
imp 9690 89
imp 9691 89
imp 8749 9692
imp 9693 89
imp 9694 89
imp 386 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9144 5166
all 9704
all 9705
= 1723 9149
imp 9707 89
all 9708
imp 9709 89
+ 9154 1721
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 9706 9719
imp 9720 89
imp 9721 89
imp 386 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9703 9730
imp 9174 9731
all 9732
spec 9733 5 2588
spec 9679 1 9734
mp 9076 9735 2588
mp 8891 9736 2588
mp 8971 9653 9737
mp 8937 2588 9738
intro 9739
gen 9740
mp 8893 8898 9741
intro 9742
dne 9743
mp 8880 2588 9744
intro 9745
gen 9746
mp 8825 8844 9747
intro 9748
dne 9749
intro 9750
intro 9751
gen 9752
gen 9753
intro 9754
intro 9755
intro 9756
gen 9757
gen 9758
gen 9759
mp 1824 8799 9760
intro 9761
= 701 757
imp 9763 89
all 9764
imp 9765 89
= 1344 1438
imp 9767 89
all 9768
imp 9769 89
= 59 8082
imp 9771 89
all 9772
imp 9773 89
imp 9774 1177
all 9775
imp 602 1177
all 9777
imp 9776 9778
imp 9770 9779
imp 659 1177
all 9781
imp 1179 9782
imp 7204 9783
all 9784
spec 1185 17 2588
spec 9785 69 9786
spec 9780 1 9787
= 69 69
spec 9764 5 2588
refl 69
law 9791
mp 9789 9790 9792
intro 9793
mp 9766 9788 9794
mp 1640 9795 2588
mp 1181 2588 9796
= 70 757
imp 9798 89
all 9799
imp 9800 89
= 701 1438
imp 9802 89
all 9803
imp 9804 89
imp 9776 1181
imp 9805 9806
imp 5824 89
imp 1179 9778
imp 9808 9809
all 9810
spec 1185 5 2588
spec 9811 69 9812
spec 9807 1 9813
= 3358 69
spec 9799 17 2588
= 1 757
spec 7027 5 7028
subst 9817 69 3358 9818 9792
mp 9815 9816 9819
intro 9820
mp 9801 9814 9821
mp 1640 9822 2588
mp 1179 9797 9823
intro 9824
intro 9825
mp 1644 2588 9826
imp 1638 399
imp 399 1638
imp 9829 89
imp 9828 9830
imp 731 5068
all 9832
imp 731 5142
all 9834
imp 9774 606
imp 606 9774
imp 9837 89
imp 9836 9838
imp 9839 89
imp 9835 9840
* 500 17
= 59 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 731
imp 731 9846
imp 9848 89
imp 9847 9849
imp 9850 89
imp 9485 9851
all 9852
spec 1633 127 2588
spec 9853 17 9854
spec 9841 1 9855
imp 399 5068
all 9857
= 70 127
imp 9859 89
all 9860
imp 9861 89
imp 1181 1179
imp 9862 9863
spec 1185 1 2588
spec 1184 5 9865
spec 9864 127 9866
mp 731 9867 2588
imp 9782 9835
spec 1190 127 2588
spec 9869 5 9870
mp 1826 9871 2588
mp 9858 9868 9872
mp 9833 9856 9873
mp 9828 2588 2588
intro 9875
intro 9876
mp 9831 9874 9877
intro 9878
dne 9879
mp 1638 9880 2588
mp 399 5798 9881
mp 731 9882 2588
intro 9883
intro 9884
gen 9885
intro 9886
mp 1179 2588 2588
intro 9888
intro 9889
mp 1642 2588 9890
intro 9891
dne 9892
mp 1179 9887 9893
intro 9894
mp 1181 2588 2588
intro 9896
intro 9897
mp 1642 2588 9898
intro 9899
dne 9900
mp 1181 9895 9901
intro 9902
mp 1643 9903 2588
intro 9904
mp 1645 9827 9905
intro 9906
gen 9907
gen 9908
gen 9909
mp 1651 9762 9910
intro 9911
imp 1579 731
imp 731 1579
imp 9914 89
imp 9913 9915
= 59 2231
imp 9917 89
all 9918
imp 9919 89
imp 9920 399
imp 399 9920
imp 9922 89
imp 9921 9923
imp 9924 89
imp 9833 9925
= 59 161
imp 9927 89
all 9928
imp 9929 89
imp 9930 606
imp 606 9930
imp 9932 89
imp 9931 9933
imp 9934 89
imp 1188 9935
all 9936
spec 1622 5 2588
spec 9937 17 9938
spec 9926 1 9939
mp 1625 9940 2588
mp 9913 2588 2588
intro 9942
intro 9943
mp 9916 9941 9944
intro 9945
dne 9946
subst 1167 69 3358 9818 2588
mp 1579 9947 9948
intro 9949
mp 1626 2588 9950
= 70 163
imp 9952 89
all 9953
imp 9954 89
imp 9862 9955
spec 712 1 2588
spec 711 5 9957
spec 9956 17 9958
mp 731 9959 2588
subst 1167 3358 69 9819 9960
intro 9961
mp 1627 9951 9962
intro 9963
intro 9964
gen 9965
gen 9966
gen 9967
mp 1634 9912 9968
intro 9969
= 59 163
imp 9971 89
all 9972
imp 9973 89
imp 399 1598
imp 731 9975
all 9976
imp 9977 89
imp 1594 9978
imp 9979 89
imp 9980 89
imp 97 9981
imp 9982 89
= 55 127
imp 9984 89
all 9985
imp 9986 89
imp 606 1598
imp 399 9988
all 9989
imp 9990 89
imp 9987 9991
imp 9992 89
imp 9993 89
imp 1594 9994
imp 9995 89
* 142 51
= 59 9997
imp 9998 89
all 9999
imp 10000 89
imp 1638 10001
imp 9930 10002
imp 9996 10003
= 55 142
imp 10005 89
all 10006
imp 10007 89
imp 602 1598
imp 606 10009
all 10010
imp 10011 89
imp 10008 10012
imp 10013 89
imp 10014 89
imp 9987 10015
imp 10016 89
= 59 2624
imp 10018 89
all 10019
imp 10020 89
imp 1574 10021
imp 1579 10022
imp 10017 10023
all 10024
imp 659 606
imp 602 10026
all 10027
imp 10028 89
imp 1551 10029
imp 10030 89
imp 10031 89
imp 1555 10032
imp 10033 89
imp 1569 1579
imp 1574 10035
imp 10034 10036
all 10037
all 10038
spec 1586 1 2588
spec 1585 5 10040
spec 10039 51 10041
spec 10025 17 10042
spec 10004 1 10043
spec 1609 1 2588
spec 1608 5 10045
mp 1188 10046 2588
mp 9983 10044 10047
= 4341 70
spec 9972 17 2588
subst 8031 70 4341 7029 8028
mp 10049 10050 10051
intro 10052
mp 9974 10048 10053
mp 1614 10054 2588
subst 1167 2624 17 2625 10055
intro 10056
mp 1615 2588 10057
= 70 1342
imp 10059 89
all 10060
imp 10061 89
imp 5780 10062
spec 711 17 9957
spec 10063 5 10064
mp 399 10065 2588
intro 10066
mp 1616 10058 10067
intro 10068
intro 10069
gen 10070
gen 10071
gen 10072
mp 1623 9970 10073
intro 10074
spec 97 5 2588
mp 1594 2588 10076
mp 97 2588 3158
spec 1589 1 2588
spec 1588 51 10079
mp 731 5799 2588
mp 400 10080 10081
intro 10082
intro 10083
gen 10084
mp 1601 10078 10085
intro 10086
mp 1604 10077 10087
intro 10088
intro 10089
gen 10090
gen 10091
mp 1610 10075 10092
intro 10093
spec 92 5 2588
subst 1171 5 1 2588 10095
intro 10096
gen 10097
gen 10098
mp 1590 10094 10099
intro 10100
= 59 4096
imp 10102 89
all 10103
imp 10104 89
= 59 2234
imp 10106 89
all 10107
imp 10108 89
* 142 391
= 59 10110
imp 10111 89
all 10112
imp 10113 89
= 59 4382
imp 10115 89
all 10116
imp 10117 89
imp 10118 731
imp 10114 10119
all 10120
imp 10121 89
imp 10109 10122
imp 10123 89
imp 10124 89
imp 10105 10125
imp 10126 89
imp 10127 89
all 10128
= 59 4087
imp 10130 89
all 10131
imp 10132 89
imp 10133 1261
all 10134
imp 10135 89
imp 731 10136
imp 10137 89
imp 10138 89
imp 10114 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
* 5 142
spec 1531 10145 2588
spec 10144 4344 10146
= 70 2231
imp 10148 89
all 10149
imp 10150 89
= 701 2234
imp 10152 89
all 10153
imp 10154 89
= 701 4096
imp 10156 89
all 10157
imp 10158 89
mp 10124 2588 2588
intro 10160
intro 10161
mp 10126 2588 10162
intro 10163
dne 10164
mp 10121 2588 2588
intro 10166
intro 10167
mp 10123 10165 10168
intro 10169
dne 10170
spec 10120 17 10171
= 1565 1565
spec 10157 255 2588
refl 1565
law 10175
mp 10173 10174 10176
intro 10177
mp 10159 10172 10178
= 1570 1570
spec 10153 142 2588
refl 1570
law 10182
mp 10180 10181 10183
intro 10184
mp 10155 10179 10185
= 701 3296
imp 10187 89
all 10188
imp 10189 89
= 70 3296
imp 10191 89
all 10192
imp 10193 89
= 1344 5
imp 10195 89
all 10196
imp 10197 89
imp 1171 10198
imp 1369 10199
imp 1167 4000
imp 7204 10201
all 10202
spec 1175 17 2588
spec 10203 5 10204
spec 10200 2231 10205
= 701 4382
imp 10207 89
all 10208
imp 10209 89
= 701 10110
imp 10211 89
all 10212
imp 10213 89
= 59 2223
imp 10215 89
all 10216
imp 10217 89
imp 10218 399
imp 10133 10219
= 70 4382
imp 10221 89
all 10222
imp 10223 89
all 10220
imp 10225 89
imp 10224 10226
= 70 10110
imp 10228 89
all 10229
imp 10230 89
imp 10227 89
imp 10232 89
imp 10231 10233
mp 10232 2588 2588
intro 10235
intro 10236
mp 10234 2588 10237
intro 10238
dne 10239
mp 10225 2588 2588
intro 10241
intro 10242
mp 10227 10240 10243
intro 10244
dne 10245
spec 10220 17 10246
mp 10214 10247 2588
mp 10210 10248 2588
mp 705 10206 10249
= 59 8446
imp 10251 89
all 10252
imp 10253 89
* 5835 1
= 10255 1309
imp 10256 89
all 10257
imp 10258 89
imp 1167 10259
* 9842 1
= 10261 3584
imp 10262 89
all 10263
imp 10264 89
imp 1167 10265
all 10266
spec 1540 127 2588
spec 10267 1 10268
spec 10260 142 10269
imp 395 659
imp 510 10271
= 1311 500
imp 10273 89
all 10274
imp 10275 89
all 10272
imp 10277 89
imp 10276 10278
= 1311 391
imp 10280 89
all 10281
imp 10282 89
imp 10279 89
imp 10284 89
imp 10283 10285
mp 10284 2588 2588
intro 10287
intro 10288
mp 10286 2588 10289
intro 10290
dne 10291
mp 10277 2588 2588
intro 10293
intro 10294
mp 10279 10292 10295
intro 10296
dne 10297
spec 10272 1 10298
* 1342 1
= 10300 10110
imp 10301 89
all 10302
imp 10303 89
imp 1491 89
= 142 0
imp 10306 89
imp 10259 1167
imp 10307 10308
= 255 0
imp 10310 89
imp 10265 1167
imp 10311 10312
all 10313
spec 1546 127 2588
spec 10314 1 10315
spec 10309 500 10316
mp 10305 10317 2588
= 1 1342
refl 701
law 10320
subst 10319 701 5 2588 10321
mp 10231 2588 2588
intro 10323
intro 10324
mp 10234 2588 10325
intro 10326
dne 10327
subst 10133 5 701 10322 10328
mp 10304 10318 10329
mp 395 10299 10330
= 10300 4382
imp 10332 89
all 10333
imp 10334 89
spec 10309 255 10316
mp 10305 10336 2588
mp 10224 2588 2588
intro 10338
intro 10339
mp 10227 10240 10340
intro 10341
dne 10342
subst 10218 5 701 10322 10343
mp 10335 10337 10344
mp 659 10331 10345
mp 602 10270 10346
subst 10254 701 5 2588 10347
mp 10194 10250 10348
mp 10190 2588 10349
intro 10350
gen 10351
mp 1170 10186 10352
intro 10353
dne 10354
mp 10151 2588 10355
intro 10356
gen 10357
mp 10129 10147 10358
intro 10359
dne 10360
mp 1579 2588 10361
intro 10362
= 1 1575
= 3370 0
spec 49 17 2588
subst 10365 0 5 3185 10366
refl 3358
law 10368
subst 10364 3358 0 10367 10369
spec 102 1 2588
subst 1167 0 3358 10370 10371
mp 1579 2588 10372
intro 10373
mp 3164 10363 10374
intro 10375
dne 10376
intro 10377
intro 10378
intro 10379
gen 10380
gen 10381
gen 10382
gen 10383
gen 10384
mp 1587 10101 10385
intro 10386
spec 703 1 2588
= 142 208
imp 10389 89
all 10390
spec 213 127 2588
mp 10305 10392 2588
= 163 17
* 163 208
= 10395 235
* 161 208
* 127 208
= 10397 10398
= 161 127
imp 10399 10400
* 3477 208
= 10402 236
= 3477 5
imp 10403 10404
all 10405
spec 244 163 2588
spec 10406 17 10407
spec 10401 1 10408
* 161 1
= 10410 701
* 161 255
= 10412 1
* 1438 5
* 8082 17
= 10415 1
* 1 255
= 1311 10417
spec 66 142 2588
spec 10418 17 10419
subst 10416 161 1570 10420 2588
* 5 2231
= 1 10415
* 2231 5
* 3296 17
= 10425 1
* 127 10145
* 142 1565
= 10428 1
* 4344 142
* 1570 1
* 17 1344
= 10431 10432
* 163 1
* 127 59
= 10434 10435
all 10436
spec 86 5 2588
spec 10437 127 10438
spec 10433 142 10439
* 163 142
= 10412 10417
refl 10441
law 10443
subst 10442 163 4344 7431 10444
= 1 10412
* 142 70
= 10410 10447
* 1309 1
* 255 59
= 10449 10450
all 10451
spec 86 127 2588
spec 10452 5 10453
spec 10448 142 10454
subst 10446 10441 10427 10455 10444
subst 10429 10441 10430 10445 10456
subst 10429 10430 10422 10440 10457
* 127 1342
* 142 5835
= 10460 1344
spec 10418 5 10419
refl 10459
law 10463
subst 10461 1342 10145 10462 10464
* 3296 1
* 142 1311
= 10466 10467
spec 10452 142 10453
spec 10468 5 10469
subst 10426 10459 10427 10465 10470
subst 10426 10427 10422 10458 10471
= 10415 4341
spec 10418 127 10419
refl 10414
law 10475
subst 10473 1438 2231 10474 10476
subst 10416 10424 10422 10472 10477
subst 10423 10414 10422 10478 10476
subst 10413 10430 10422 10440 10445
subst 10413 10422 10414 10479 10480
subst 10413 10414 1570 10421 10481
subst 10411 142 208 2588 10482
mp 10396 10409 10483
mp 10394 2588 10484
intro 10485
gen 10486
mp 10391 10393 10487
intro 10488
dne 10489
mp 1164 10388 10490
intro 10491
mp 705 2588 10492
intro 10493
gen 10494
mp 1536 2588 10495
intro 10496
dne 10497
intro 10498
intro 10499
gen 10500
gen 10501
gen 10502
mp 1547 10387 10503
intro 10504
* 1438 1
= 10506 161
imp 10507 89
all 10508
imp 10509 89
spec 10508 1 2588
= 10414 1
* 127 70
* 142 163
= 10514 1344
refl 10513
law 10516
subst 10515 70 5 2588 10517
* 1 1575
= 1 10514
= 10514 1
* 127 4341
* 142 4344
= 10523 1
* 1 757
* 5 1438
= 10526 59
spec 7429 17 7430
refl 10525
law 10529
subst 10527 757 1575 10528 10530
* 3370 17
* 10145 1
* 5 1344
= 10533 10534
spec 86 1 2588
spec 85 127 10536
spec 10535 17 10537
* 701 17
* 1342 127
= 10540 3370
spec 7429 1 7430
refl 10539
law 10543
subst 10541 701 3370 10542 10544
= 1 10540
* 142 59
= 10300 10547
spec 10452 1 10453
spec 10548 17 10549
subst 10546 10539 10522 10550 10544
subst 10524 10539 10532 10545 10551
subst 10524 10532 10525 10538 10552
subst 10524 10525 10519 10531 10553
subst 10515 70 4341 7029 10517
subst 10521 10522 10519 10554 10555
subst 10520 10513 10519 10556 10517
* 1575 1
= 10424 1
* 17 3370
= 10427 1
* 4341 127
* 4344 1
* 5 701
= 10563 10564
spec 85 17 10536
spec 10565 127 10566
* 70 127
= 10441 7428
refl 10568
law 10570
subst 10569 70 4341 7029 10571
= 1 10441
all 10548
spec 86 17 2588
spec 10574 1 10575
spec 10436 127 10576
subst 10573 10568 10560 10577 10571
subst 10561 10568 10562 10572 10578
subst 10561 10562 10519 10567 10579
* 17 701
= 10459 701
refl 10581
law 10583
subst 10582 701 3370 10542 10584
* 2231 1
* 127 1344
= 10586 10587
spec 10574 127 10575
spec 10588 1 10589
subst 10559 10581 10560 10585 10590
subst 10559 10560 10519 10580 10591
= 10414 64
refl 1533
law 10594
subst 10593 757 1575 10528 10595
subst 10512 10558 10519 10592 10596
subst 10512 10519 10513 10557 10597
subst 10512 10513 163 10518 10598
mp 1534 10511 10599
intro 10600
mp 10510 2588 10601
intro 10602
gen 10603
mp 1166 2588 10604
intro 10605
dne 10606
intro 10607
gen 10608
gen 10609
gen 10610
mp 1541 10505 10611
intro 10612
= 25 17
imp 10614 89
all 10615
imp 10616 89
= 128 127
imp 10618 89
all 10619
imp 10620 89
imp 602 1261
all 10622
imp 10623 89
imp 731 10624
imp 10625 89
imp 10626 89
imp 606 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10621 10632
= 25 142
imp 10634 89
all 10635
imp 10636 89
imp 10637 1526
all 10638
spec 1529 5 2588
spec 10639 5 10640
spec 10633 1 10641
spec 107 5 2588
mp 10617 10642 10643
gen 10644
gen 10645
mp 1532 10613 10646
intro 10647
= 25 276
imp 10649 89
all 10650
imp 10651 89
imp 10652 1526
all 10653
all 10654
imp 1529 10655
all 10656
= 25 0
imp 10658 89
all 10659
imp 10660 89
imp 10661 1526
all 10662
all 10663
ind 1529
imp 399 1197
all 10666
imp 10667 89
imp 92 10668
imp 10669 89
imp 10670 89
imp 731 10671
imp 10672 89
spec 1524 1 2588
= 70 17
imp 10675 89
all 10676
imp 10677 89
imp 399 399
imp 731 10679
all 10680
imp 10681 89
imp 10678 10682
imp 10683 89
imp 10684 89
imp 1167 10685
imp 10686 89
spec 1195 5 2588
mp 10661 10688 2588
subst 1242 5 0 10689 3184
spec 1205 1 2588
subst 10687 0 5 10690 10691
mp 10673 10674 10692
intro 10693
intro 10694
gen 10695
gen 10696
mp 10664 10665 10697
imp 1221 1153
= 1224 17
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 819 10704
imp 10705 89
imp 874 10706
imp 10707 89
imp 10699 10708
imp 10709 89
imp 10710 89
all 10711
spec 1259 1 2588
spec 1258 5 10713
imp 1517 89
all 10715
imp 10716 89
imp 1395 89
all 10718
= 25 255
imp 10720 89
all 10721
imp 10722 89
imp 10723 1526
= 25 500
imp 10725 89
all 10726
imp 10727 89
imp 10728 1526
all 10729
spec 10730 1 2588
spec 10724 17 10731
= 7 253
imp 10733 89
all 10734
imp 10735 89
spec 715 1 2588
spec 714 127 10737
= 128 253
imp 10739 89
all 10740
imp 10741 89
imp 936 201
imp 1497 10743
spec 7938 17 7939
spec 10744 276 10745
mp 10707 2588 2588
intro 10747
intro 10748
mp 10709 2588 10749
intro 10750
dne 10751
imp 6120 89
= 2 127
imp 10754 89
all 10755
imp 10756 89
spec 8004 17 8005
spec 112 17 2588
mp 10757 10758 10759
subst 206 0 17 2588 8010
mp 1221 2588 10761
intro 10762
mp 10753 10760 10763
mp 874 10752 10764
mp 819 2588 2588
intro 10766
intro 10767
mp 10705 10765 10768
intro 10769
dne 10770
mp 819 10746 10771
mp 10742 10772 2588
mp 10736 10738 10773
mp 772 10732 10774
imp 659 1379
all 10776
imp 10777 89
imp 606 10778
imp 10779 89
imp 10780 89
imp 602 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
spec 10784 1 2588
= 17 127
imp 10306 10788
= 371 255
imp 10790 89
all 10791
imp 10792 89
+ 1311 127
= 10794 142
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 1437 10799
imp 10800 89
imp 10793 10801
imp 10802 89
imp 10789 10803
imp 10804 89
imp 659 731
imp 606 10806
all 10807
imp 10808 89
imp 602 10809
imp 10810 89
imp 10811 89
imp 399 10812
imp 10813 89
imp 10814 10783
imp 10805 10815
= 5 142
imp 10310 10817
= 371 500
imp 10819 89
all 10820
imp 10821 89
+ 2870 17
= 10823 255
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 983 10828
imp 10829 89
imp 10822 10830
imp 10831 89
imp 10818 10832
imp 10833 89
imp 395 731
imp 399 10835
all 10836
imp 10837 89
imp 659 10838
imp 10839 89
imp 10840 89
imp 731 10841
imp 10842 89
imp 395 10806
all 10844
imp 10845 89
imp 602 10846
imp 10847 89
imp 10848 89
imp 659 10849
imp 10850 89
imp 10843 10851
imp 10834 10852
all 10853
= 500 0
imp 10855 1492
= 371 391
imp 10857 89
all 10858
imp 10859 89
+ 3494 17
= 10861 127
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 554 10866
imp 10867 89
imp 10860 10868
imp 10869 89
imp 10856 10870
imp 10871 89
imp 510 731
imp 399 10873
all 10874
imp 10875 89
imp 395 10876
imp 10877 89
imp 10878 89
imp 731 10879
imp 10880 89
imp 510 1270
all 10882
imp 10883 89
imp 399 10884
imp 10885 89
imp 10886 89
imp 395 10887
imp 10888 89
imp 10881 10889
imp 10872 10890
all 10891
all 10892
spec 1522 127 2588
spec 10893 17 10894
spec 10854 5 10895
spec 10816 1 10896
mp 1509 10897 2588
mp 1395 10898 2588
mp 1517 10787 10899
intro 10900
mp 10786 2588 10901
intro 10902
gen 10903
mp 10719 10775 10904
intro 10905
dne 10906
mp 10717 2588 10907
intro 10908
gen 10909
mp 10712 10714 10910
intro 10911
dne 10912
mp 1526 2588 10913
intro 10914
subst 10687 0 5 3185 10691
mp 10673 10674 10916
intro 10917
mp 1526 2588 10918
intro 10919
mp 3164 10915 10920
intro 10921
dne 10922
intro 10923
gen 10924
gen 10925
intro 10926
gen 10927
mp 10657 10698 10928
mp 1530 10648 10929
intro 10930
imp 602 10806
all 10932
imp 10933 89
imp 602 10934
imp 10935 89
imp 10936 89
imp 606 10937
imp 10938 89
imp 10939 10783
imp 659 1261
all 10941
imp 10942 89
imp 731 10943
imp 10944 89
imp 10945 89
imp 602 10946
imp 10947 89
imp 399 10806
all 10949
imp 10950 89
imp 602 10951
imp 10952 89
imp 10953 89
imp 731 10954
imp 10955 89
imp 10948 10956
all 10957
spec 1281 17 2588
spec 10958 127 10959
spec 10940 1 10960
+ 142 1311
= 1320 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
+ 142 3584
+ 255 2870
= 10970 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10814 10939
imp 10978 10979
+ 255 3660
+ 127 3494
= 10981 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 602 10835
all 10990
imp 10991 89
imp 659 10992
imp 10993 89
imp 10994 89
imp 606 10995
imp 10996 89
imp 10997 10843
imp 10989 10998
all 10999
* 506 5
+ 142 11001
+ 127 3602
= 11002 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 606 10873
all 11011
imp 11012 89
imp 395 11013
imp 11014 89
imp 11015 89
imp 399 11016
imp 11017 89
imp 11018 10881
imp 11010 11019
all 11020
all 11021
spec 1400 127 2588
spec 11022 5 11023
spec 11000 17 11024
spec 10980 1 11025
imp 10306 1222
+ 1311 5
= 11028 142
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 1447 11033
imp 11034 89
imp 10793 11035
imp 11036 89
imp 11027 11037
imp 11038 89
+ 17 3584
= 11040 10971
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11039 11047
imp 1241 2271
= 1244 255
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 249 11054
imp 11055 89
imp 688 11056
imp 11057 89
imp 11049 11058
imp 11059 89
+ 500 701
= 1297 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11060 11068
all 11069
spec 1489 17 2588
spec 11070 127 11071
spec 11048 5 11072
mp 1509 11073 2588
mp 10969 11026 11074
mp 1395 11075 2588
mp 1387 10961 11076
intro 11077
intro 11078
gen 11079
gen 11080
gen 11081
gen 11082
mp 1523 10931 11083
intro 11084
imp 1221 206
= 7963 142
imp 11087 89
imp 1406 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 874 11093
imp 11094 89
imp 11086 11095
imp 11096 89
imp 11097 89
all 11098
= 1207 255
imp 11100 89
imp 819 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 688 11106
imp 11107 89
imp 1424 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
spec 1432 17 2588
spec 11113 5 11114
+ 255 1344
= 1343 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
spec 11121 1 2588
+ 5 70
+ 127 6062
= 11125 11126
spec 1481 0 2588
= 1297 1
+ 163 17
= 11130 1
* 127 0
+ 142 11132
= 1 11133
= 11133 1
add0 127
law 11136
= 11133 143
refl 11126
law 11139
subst 11138 6062 0 8025 11140
subst 11135 4868 127 11137 11141
subst 11134 11126 127 11142 11140
= 5 127
imp 1221 11144
+ 701 17
= 11146 142
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 1038 11151
imp 11152 89
imp 874 11153
imp 11154 89
imp 11145 11155
imp 11156 89
imp 1491 1241
= 162 255
imp 11159 89
imp 1447 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 768 11165
imp 11166 89
imp 11158 11167
imp 11168 89
imp 1491 2271
+ 1344 5
= 11171 255
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 1406 11176
imp 11177 89
imp 768 11178
imp 11179 89
imp 11170 11180
imp 11181 89
imp 11182 11087
imp 11169 11183
imp 10306 1241
+ 5835 1
= 11186 500
imp 11187 89
imp 6609 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 10793 11193
imp 11194 89
imp 11185 11195
imp 11196 89
imp 10306 2767
= 11028 500
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 1447 11203
imp 11204 89
imp 10793 11205
imp 11206 89
imp 11198 11207
imp 11208 89
imp 11209 1449
imp 11197 11210
all 11211
= 1407 391
imp 11213 89
imp 1406 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 874 11219
imp 11220 89
imp 1402 11221
imp 11222 89
imp 1221 2863
= 1224 391
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 819 11229
imp 11230 89
imp 874 11231
imp 11232 89
imp 11224 11233
imp 11234 89
= 1207 500
imp 11235 11236
imp 11223 11237
all 11238
all 11239
spec 1477 127 2588
spec 11240 17 11241
spec 11212 1 11242
spec 11184 5 11243
mp 11097 11244 2588
mp 11157 11245 2588
subst 11131 127 11126 11143 11246
+ 4341 5
= 1 11130
= 11130 42
refl 1244
law 11251
subst 11250 70 4341 7029 11252
subst 11249 1244 11248 11253 11252
+ 5 4341
spec 3415 4341 3416
= 1297 25
refl 11125
law 11258
subst 11257 70 4341 7029 11259
subst 11129 11255 11248 11256 11260
subst 11129 11248 1244 11254 11261
subst 11129 1244 11126 11247 11262
mp 11127 11128 11263
intro 11264
mp 1483 11124 11265
intro 11266
mp 11123 2588 11267
intro 11268
gen 11269
mp 11099 11115 11270
intro 11271
dne 11272
intro 11273
gen 11274
gen 11275
gen 11276
mp 1490 11085 11277
intro 11278
imp 1491 1221
+ 1438 1
= 11281 255
imp 11282 89
imp 1447 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 768 11288
imp 11289 89
imp 11280 11290
imp 11291 89
imp 11182 1411
imp 11292 11293
imp 768 11294
imp 11209 1452
imp 11197 11296
imp 10793 11297
all 11298
imp 11236 89
imp 819 11300
imp 11301 89
imp 11235 11302
imp 11223 11303
imp 874 11304
all 11305
all 11306
spec 1471 127 2588
spec 11307 17 11308
spec 11299 5 11309
spec 11295 1 11310
mp 874 11311 10764
mp 1418 11312 2588
mp 1235 11313 2588
mp 1208 2588 2588
intro 11315
intro 11316
mp 1210 11314 11317
intro 11318
dne 11319
mp 1208 2588 11320
intro 11321
= 839 1
mp 1223 2588 2588
intro 11324
intro 11325
mp 1234 2588 11326
intro 11327
dne 11328
mp 1221 11329 2588
= 839 13
= 757 1
= 757 4341
subst 11333 17 0 2588 9792
subst 11332 3223 0 4288 11334
refl 1207
law 11336
subst 11331 69 0 11335 11337
subst 11323 2 1 6104 11338
subst 11323 1 127 11330 11339
mp 1208 2588 11340
intro 11341
mp 1542 11322 11342
intro 11343
dne 11344
intro 11345
intro 11346
gen 11347
gen 11348
gen 11349
gen 11350
mp 1478 11279 11351
intro 11352
mp 1415 2588 2588
intro 11354
intro 11355
mp 1417 2588 11356
intro 11357
dne 11358
mp 874 11359 2588
= 839 142
imp 11361 89
imp 1497 11362
imp 11363 89
= 1498 255
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 1497 11369
imp 11370 89
imp 1437 11366
imp 11372 89
+ 8082 1
= 11374 500
imp 11375 89
imp 6609 11376
imp 11377 89
= 127 1
imp 1492 89
imp 11379 11380
+ 1438 5
= 11382 255
imp 11383 89
imp 888 11384
imp 11385 89
= 444 500
imp 11387 89
all 11388
imp 11389 89
+ 8082 17
= 11391 500
imp 11392 89
imp 11390 11393
imp 11394 89
+ 1309 1
= 11396 500
imp 11397 89
imp 6609 11398
imp 11399 89
= 142 5
imp 11401 1455
imp 11402 89
imp 11400 11403
imp 11395 11404
= 254 391
imp 11406 89
all 11407
imp 11408 89
+ 2315 127
= 11410 391
imp 11411 89
imp 11409 11412
imp 11413 89
+ 3584 1
= 11415 391
imp 11416 89
imp 6721 11417
imp 11418 89
= 255 5
imp 11379 89
imp 11420 11421
imp 11422 89
imp 11419 11423
imp 11414 11424
all 11425
= 444 506
imp 11427 89
all 11428
imp 11429 89
+ 3246 17
= 11431 506
imp 11432 89
imp 11430 11433
imp 11434 89
= 7 506
imp 11436 89
all 11437
imp 11438 89
+ 3660 1
= 11440 506
imp 11441 89
imp 11439 11442
imp 11443 89
= 500 5
imp 11445 1455
imp 11446 89
imp 11444 11447
imp 11435 11448
all 11449
all 11450
= 444 555
imp 11452 89
all 11453
imp 11454 89
* 506 127
+ 11456 17
= 11457 555
imp 11458 89
imp 11455 11459
imp 11460 89
= 7 555
imp 11462 89
all 11463
imp 11464 89
+ 11001 1
= 11466 555
imp 11467 89
imp 11465 11468
imp 11469 89
imp 11470 1457
imp 11461 11471
all 11472
all 11473
all 11474
= 1439 1671
imp 11476 89
imp 1437 11477
imp 11478 89
= 1448 1671
imp 11480 89
imp 1447 11481
imp 11482 89
imp 11483 1457
imp 11479 11484
all 11485
all 11486
all 11487
all 11488
spec 1464 255 2588
spec 11489 142 11490
spec 11475 127 11491
spec 11451 5 11492
spec 11426 1 11493
spec 11405 17 11494
mp 11386 11495 2588
mp 11373 11496 2588
mp 1492 2588 2588
intro 11498
intro 11499
mp 11381 11497 11500
intro 11501
dne 11502
subst 11378 5 17 11503 2588
intro 11504
mp 1437 2588 2588
mp 11365 11506 2588
intro 11507
mp 11373 11505 11508
mp 1443 2588 11509
intro 11510
gen 11511
mp 11367 2588 11512
intro 11513
dne 11514
intro 11515
mp 11368 2588 2588
intro 11517
intro 11518
mp 11370 2588 11519
intro 11520
dne 11521
mp 11368 11516 11522
intro 11523
mp 1497 2588 2588
intro 11525
intro 11526
mp 11370 2588 11527
intro 11528
dne 11529
mp 1497 11524 11530
intro 11531
imp 1491 10817
imp 768 11371
imp 11534 89
imp 11533 11535
mp 11534 2588 2588
intro 11537
intro 11538
mp 11536 2588 11539
intro 11540
dne 11541
mp 768 11542 2588
mp 11371 11532 11543
intro 11544
mp 1408 2588 2588
intro 11546
intro 11547
mp 1410 2588 11548
intro 11549
dne 11550
mp 1408 11545 11551
intro 11552
mp 1406 2588 2588
intro 11554
intro 11555
mp 1410 2588 11556
intro 11557
dne 11558
mp 1406 11553 11559
intro 11560
mp 1411 11561 2588
mp 11364 2588 11562
intro 11563
gen 11564
mp 1413 11360 11565
intro 11566
dne 11567
intro 11568
intro 11569
intro 11570
gen 11571
gen 11572
gen 11573
gen 11574
mp 1472 11353 11575
intro 11576
= 255 208
imp 11578 89
all 11579
spec 746 142 2588
= 371 276
imp 11582 89
all 11583
imp 11584 89
= 371 253
imp 11586 89
all 11587
imp 11588 89
= 254 5
imp 11590 89
all 11591
imp 11592 89
imp 11593 692
imp 11589 11594
spec 3070 183 3071
spec 11595 142 11596
imp 112 475
spec 190 0 2588
spec 11598 17 11599
mp 10757 11600 10759
mp 11585 11597 11601
intro 11506
intro 11603
mp 1442 2588 11604
intro 11605
dne 11606
mp 1437 11602 11607
mp 10793 11581 11608
= 142 17
imp 1453 89
imp 11610 11611
imp 11612 89
= 254 6
imp 11614 89
all 11615
imp 11616 89
* 208 142
+ 11618 127
= 11619 500
imp 11620 89
imp 11617 11621
imp 11622 89
+ 4343 5
= 11624 500
imp 11625 89
imp 188 11626
imp 11627 89
= 128 255
imp 11629 89
all 11630
imp 11631 89
= 5264 127
imp 11633 89
all 11634
imp 11635 89
= 8 500
imp 11637 89
all 11638
imp 11639 89
= 255 1
imp 11640 11641
imp 7812 11642
spec 229 142 2588
spec 11643 17 11644
= 444 183
imp 11646 89
all 11647
imp 11648 89
+ 4348 17
= 11650 391
+ 58 142
= 11652 391
imp 11653 772
imp 11651 11654
imp 11649 11655
= 254 276
imp 11657 89
all 11658
imp 11659 89
* 183 5
+ 11661 127
= 11662 506
* 183 1
+ 11664 255
= 11665 506
imp 11666 219
imp 11663 11667
imp 11660 11668
all 11669
= 2434 253
imp 11671 89
all 11672
imp 11673 89
+ 2597 142
= 11675 555
= 282 555
imp 11677 219
imp 11676 11678
imp 11674 11679
all 11680
all 11681
= 262 1671
= 265 1671
imp 11684 219
imp 11683 11685
imp 260 11686
all 11687
all 11688
all 11689
= 262 1831
= 265 1831
imp 11692 219
imp 11691 11693
imp 260 11694
all 11695
all 11696
all 11697
all 11698
spec 274 500 2588
spec 11699 1 11700
spec 11690 5 11701
spec 11682 127 11702
spec 11670 17 11703
spec 11656 142 11704
mp 188 11705 2588
mp 11625 11706 2588
mp 11620 11707 2588
mp 11636 11645 11708
= 2434 183
imp 11710 89
all 11711
imp 11712 89
* 6 255
+ 11714 142
= 11715 391
+ 58 17
= 11717 391
imp 11718 11640
imp 11716 11719
imp 11713 11720
= 3452 276
imp 11722 89
all 11723
imp 11724 89
+ 11661 255
= 11726 506
+ 11664 127
= 11728 506
imp 11729 219
imp 11727 11730
imp 11725 11731
all 11732
+ 1115 1
= 11734 253
imp 11735 89
all 11736
imp 11737 89
+ 2597 500
= 11739 555
imp 11740 11678
imp 11738 11741
all 11742
all 11743
spec 11690 127 11701
spec 11744 5 11745
spec 11733 142 11746
spec 11721 17 11747
mp 11617 11748 2588
mp 11620 11749 2588
mp 11625 11750 2588
mp 11632 11709 11751
mp 11610 2588 11752
+ 11618 5
= 11619 11754
= 5579 42
imp 11756 11610
= 5265 13
imp 11758 11420
all 11759
spec 46 127 2588
spec 11760 5 11761
spec 11757 11618 11762
= 11715 1
= 391 1
= 11650 11717
subst 2767 142 17 11752 3378
refl 11624
law 11768
subst 11766 17 142 11767 11769
= 1 11650
subst 11771 11624 500 2588 11769
subst 11765 11624 11754 11770 11772
subst 11764 500 11754 11773 2588
mp 11755 11763 11774
mp 1453 11753 11775
intro 11776
intro 11777
mp 11625 2588 2588
intro 11779
intro 11780
mp 11627 2588 11781
intro 11782
dne 11783
mp 11625 11778 11784
intro 11785
mp 188 2588 2588
intro 11787
intro 11788
mp 11627 2588 11789
intro 11790
dne 11791
mp 188 11786 11792
intro 11793
+ 3370 17
= 11795 391
imp 11796 89
imp 7935 11797
imp 11798 89
subst 11799 255 208 2588 2588
mp 11628 11794 11800
intro 11801
mp 11620 2588 2588
intro 11803
intro 11804
mp 11622 2588 11805
intro 11806
dne 11807
mp 11620 11802 11808
intro 11809
mp 11617 2588 2588
intro 11811
intro 11812
mp 11622 2588 11813
intro 11814
dne 11815
mp 11617 11810 11816
intro 11817
= 2434 5
imp 11819 89
all 11820
imp 11821 89
+ 10417 142
= 11823 391
imp 11824 89
imp 11822 11825
imp 11826 89
subst 11827 255 208 2588 2588
mp 11623 11818 11828
mp 11613 2588 11829
intro 11830
gen 11831
mp 11580 11609 11832
intro 11833
dne 11834
intro 11835
intro 11836
gen 11837
gen 11838
gen 11839
gen 11840
gen 11841
gen 11842
mp 1465 11577 11843
intro 11844
= 1207 142
imp 11846 89
imp 819 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 692 11855
spec 1219 5 2588
spec 11856 1 11857
mp 692 11858 8014
imp 11099 89
imp 1491 206
imp 1452 89
all 11862
imp 11863 89
imp 768 11864
imp 11865 89
imp 11861 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
spec 11869 5 2588
imp 1411 11292
imp 1452 11197
all 11874
imp 11302 11223
all 11876
all 11877
spec 1422 127 2588
spec 11878 17 11879
spec 11875 5 11880
spec 11873 1 11881
mp 1211 11882 2588
mp 1418 11872 11883
intro 11884
mp 11871 2588 11885
intro 11886
gen 11887
mp 1213 2588 11888
intro 11889
dne 11890
mp 11860 2588 11891
intro 11892
gen 11893
mp 1216 11859 11894
intro 11895
dne 11896
mp 1431 2588 11897
intro 11898
= 0 0
imp 206 11900
+ 6061 1
= 11902 17
imp 11903 89
imp 249 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 692 11909
imp 11910 89
imp 11901 11911
imp 11912 89
spec 1429 0 2588
intro 8010
mp 11901 2588 11915
spec 6122 1 6123
mp 692 11917 2588
mp 4793 11918 3204
intro 11919
dne 11920
intro 11921
mp 11910 11916 11922
intro 11923
mp 11913 11914 11924
intro 11925
mp 1431 2588 11926
intro 11927
mp 207 11899 11928
intro 11929
dne 11930
gen 11931
gen 11932
mp 1433 11845 11933
intro 11934
= 371 183
imp 11936 89
all 11937
imp 11938 89
imp 201 692
imp 11939 11940
spec 3070 208 3071
spec 11941 17 11942
spec 11598 1 11599
mp 112 11944 8007
mp 475 11943 11945
mp 1210 2588 10768
intro 11947
dne 11948
mp 819 11946 11949
mp 874 6124 11950
mp 6120 11951 6128
intro 11952
dne 11953
intro 11954
mp 1402 2588 11955
spec 1412 1 2588
mp 1211 11957 2588
intro 11958
intro 11959
mp 1415 11956 11960
intro 11961
intro 11962
gen 11963
gen 11964
gen 11965
gen 11966
mp 1423 11935 11967
intro 11968
+ 127 69
+ 0 70
= 11970 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
spec 1307 1 2588
spec 1306 5 11979
+ 142 69
= 11981 11971
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
+ 142 70
= 11970 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
+ 142 163
+ 255 701
= 11997 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
+ 255 163
+ 17 701
= 12006 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
= 11997 12007
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12014 12021
imp 12005 12022
+ 255 1342
= 12024 1354
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
= 12024 1345
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 1352 12038
imp 12031 12039
all 12040
spec 1340 1 2588
spec 1339 5 12042
spec 12041 17 12043
spec 12023 0 12044
+ 127 70
= 11981 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
= 1297 11998
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12014 12060
spec 1364 1 2588
spec 1363 17 12062
spec 12061 5 12063
= 70 255
imp 12065 89
all 12066
imp 12067 89
+ 255 3584
+ 17 2870
= 12069 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 12014
imp 12068 12078
= 701 500
imp 12080 89
all 12081
imp 12082 89
+ 127 3660
+ 17 3494
= 12084 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 1352
imp 12083 12093
all 12094
spec 1374 1 2588
spec 1373 127 12096
spec 12095 17 12097
spec 12079 5 12098
mp 1384 2588 2588
intro 12100
intro 12101
mp 1386 2588 12102
intro 12103
dne 12104
mp 606 2588 2588
intro 12106
intro 12107
mp 1383 12105 12108
intro 12109
dne 12110
mp 606 12099 12111
mp 1319 12112 2588
mp 12053 12064 12113
mp 11996 12045 12114
spec 1377 1 2588
spec 1376 17 12116
mp 399 2588 2588
intro 12118
intro 12119
mp 1386 2588 12120
intro 12121
dne 12122
mp 399 12117 12123
mp 11988 12115 12124
mp 11978 11980 12125
mp 731 2588 12126
mp 606 2588 12111
imp 659 399
imp 602 12129
all 12130
imp 12131 89
imp 12068 12132
imp 12133 89
imp 12134 89
imp 5780 12135
mp 12134 2588 2588
intro 12137
intro 12138
mp 12136 2588 12139
intro 12140
dne 12141
mp 12131 2588 2588
intro 12143
intro 12144
mp 12133 12142 12145
intro 12146
dne 12147
spec 12130 1 12148
+ 255 69
= 12150 11971
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
spec 1306 127 11979
= 12150 11989
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
+ 500 163
= 12166 11998
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
= 12166 12007
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12014 12180
imp 12173 12181
+ 391 1342
= 12183 1354
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
= 12183 1345
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 1352 12197
imp 12190 12198
all 12199
spec 1339 127 12042
spec 12200 17 12201
spec 12182 0 12202
+ 255 70
= 11981 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
spec 12061 127 12063
= 70 500
imp 12213 89
all 12214
imp 12215 89
= 10981 12085
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 12014
imp 12216 12224
= 701 391
imp 12226 89
all 12227
imp 12228 89
+ 127 11001
+ 17 3602
= 12230 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 1352
imp 12229 12239
all 12240
spec 1373 142 12096
spec 12241 17 12242
spec 12225 127 12243
mp 602 12244 2588
+ 142 2870
= 12069 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
+ 500 3660
= 12254 12085
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
+ 17 3660
+ 500 3494
= 12262 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12261 12270
+ 17 11001
= 12272 11003
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12238 12279
all 12280
spec 1364 142 2588
spec 12281 127 12282
spec 12271 17 12283
mp 12253 12284 2588
mp 10978 12245 12285
mp 12211 12212 12286
mp 12165 12203 12287
mp 399 12117 2588
mp 11988 12288 12289
mp 12157 12158 12290
mp 606 12149 12291
mp 602 12292 2588
intro 12293
intro 12294
gen 12295
mp 1389 12128 12296
intro 12297
mp 1392 12127 12298
intro 12299
intro 12300
intro 12301
gen 12302
gen 12303
gen 12304
gen 12305
mp 1401 11969 12306
intro 12307
+ 0 1344
= 1343 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
+ 17 11132
= 12317 1298
imp 12318 89
all 12319
imp 12320 89
spec 12314 0 2588
+ 5 6062
= 12323 11971
spec 12319 1 2588
= 12317 1
+ 0 163
= 1 12327
= 12327 1
+ 0 4341
spec 3 4341 2588
= 12327 2
refl 11971
law 12333
subst 12332 70 4341 7029 12334
subst 12329 12330 4341 12331 12335
subst 12328 11971 4341 12336 12334
subst 8017 4341 11971 12337 7029
subst 1454 70 11971 12338 8032
= 12317 25
refl 12323
law 12341
subst 12340 6062 0 8025 12342
subst 12326 3092 5 3425 12343
subst 12326 5 11971 12339 12344
mp 12324 12325 12345
intro 12346
mp 12321 12322 12347
intro 12348
mp 12316 2588 12349
intro 12350
gen 12351
mp 1166 2588 12352
intro 12353
dne 12354
intro 12355
gen 12356
gen 12357
mp 1378 12308 12358
intro 12359
+ 127 2870
= 10970 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
+ 142 3494
= 10981 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
+ 500 11001
+ 255 3602
= 12377 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
* 391 757
+ 255 12386
= 12387 12369
imp 12388 89
all 12389
imp 12390 89
spec 12383 69 2588
* 500 69
+ 142 12393
* 500 70
+ 127 12395
= 12394 12396
spec 12389 70 2588
= 12387 1
* 9842 5
+ 142 12400
* 391 127
* 12402 17
+ 255 12403
= 12404 1
+ 255 9842
= 12406 1
= 10970 1
+ 127 10261
* 12402 5
+ 142 12410
= 12411 1
* 17 500
* 1 12413
+ 12414 127
* 391 163
+ 142 12416
= 1 12417
= 12417 1
+ 127 12414
spec 5580 12414 5581
= 12417 143
= 12416 1
* 500 4341
* 391 4344
= 12425 1
* 1 9842
* 5 12402
= 12428 59
spec 8451 17 8452
refl 12427
law 12431
subst 12429 9842 12413 12430 12432
* 1 500
* 12434 17
* 5 391
* 12436 1
* 5 3494
= 12437 12438
spec 85 500 10536
spec 12439 17 12440
* 2870 17
* 3660 127
= 12443 3370
spec 8451 1 8452
refl 12442
law 12446
subst 12444 2870 12434 12445 12447
= 1 12443
* 3660 1
* 391 59
= 12450 12451
* 11001 1
* 506 59
= 12453 12454
all 12455
spec 86 500 2588
spec 12456 1 12457
spec 12452 17 12458
subst 12449 12442 12424 12459 12447
subst 12426 12442 12435 12448 12460
subst 12426 12435 12427 12441 12461
subst 12426 12427 12414 12433 12462
= 12416 3494
refl 12395
law 12465
subst 12464 70 4341 7029 12466
subst 12423 12424 12414 12463 12467
refl 12396
law 12469
subst 12422 12395 12414 12468 12470
subst 12419 12420 12415 12421 12471
subst 12418 12396 12415 12472 12470
= 12411 143
= 12410 1
* 12413 1
* 4133 5
= 12477 1
* 17 12434
* 127 12436
= 12480 1
* 4341 500
spec 10565 500 10566
* 70 500
* 163 391
= 12485 8450
refl 12484
law 12487
subst 12486 70 4341 7029 12488
= 1 12485
spec 10436 500 10576
subst 12490 12484 12479 12491 12488
subst 12481 12484 12482 12489 12492
subst 12481 12482 12414 12483 12493
* 17 2870
* 127 3660
= 12496 701
refl 12495
law 12498
subst 12497 2870 12434 12445 12499
* 4133 1
* 127 3494
= 12501 12502
spec 10574 500 10575
spec 12503 1 12504
subst 12478 12495 12479 12500 12505
subst 12478 12479 12414 12494 12506
= 12410 64
refl 10261
law 12509
subst 12508 9842 12413 12430 12510
subst 12475 12476 12414 12507 12511
refl 12409
law 12513
subst 12474 10261 12414 12512 12514
subst 12412 12420 12415 12421 12515
subst 12412 12415 12396 12473 12516
+ 142 64
= 10970 12518
= 1 12402
refl 9842
law 12521
subst 12520 9842 255 2588 12522
refl 1312
law 12524
subst 12519 255 9842 12523 12525
subst 12408 12409 12396 12517 12526
subst 12407 1312 12396 12527 2588
+ 255 4341
= 12404 12529
refl 12401
law 12531
subst 12530 9842 255 2588 12532
subst 12405 1310 12396 12528 12533
* 5 12413
+ 12535 142
= 1 12404
+ 142 12535
spec 5266 12535 5267
= 12404 5264
= 12403 1
* 12413 5
* 4133 17
= 12543 1
* 5 500
* 17 12545
* 17 391
* 127 12547
= 12548 1
* 3358 500
= 10558 10581
spec 10437 17 10438
spec 12551 500 12552
* 69 500
* 757 391
= 12555 8450
refl 12554
law 12557
subst 12556 69 3358 9818 12558
= 1 12555
= 1533 10513
spec 10574 5 10575
spec 12561 500 12562
subst 12560 12554 12546 12563 12558
subst 12549 12554 12550 12559 12564
subst 12549 12550 12535 12553 12565
* 17 3584
* 391 17
* 127 12568
= 12569 701
spec 8451 5 8452
refl 12567
law 12572
subst 12570 3584 12545 12571 12573
spec 12503 5 12504
subst 12544 12567 12546 12574 12575
subst 12544 12546 12535 12566 12576
= 12403 4341
refl 12400
law 12579
subst 12578 9842 12413 12430 12580
subst 12541 12542 12535 12577 12581
subst 12540 12400 12535 12582 12532
subst 12405 12538 12536 12539 12583
subst 12537 12401 12536 12584 12532
= 12387 5264
= 12386 1
* 500 3358
* 391 1575
= 12589 1
* 5 9842
* 17 12402
= 12592 70
refl 12591
law 12594
subst 12593 9842 12413 12430 12595
* 12545 17
* 12547 1
* 17 3494
= 12598 12599
spec 10437 500 10438
spec 12600 17 12601
* 3584 17
* 12568 127
= 12604 3370
refl 12603
law 12606
subst 12605 3584 12545 12571 12607
= 1 12604
* 12568 1
* 391 70
= 12610 12611
spec 12456 5 12457
spec 12612 17 12613
subst 12609 12603 12588 12614 12607
subst 12590 12603 12597 12608 12615
subst 12590 12597 12591 12602 12616
subst 12590 12591 12535 12596 12617
= 12386 3494
refl 12393
law 12620
subst 12619 69 3358 9818 12621
subst 12587 12588 12535 12618 12622
refl 12394
law 12624
subst 12586 12393 12535 12623 12625
subst 12399 12538 12536 12539 12626
subst 12399 12536 12401 12585 12627
subst 12399 12401 12396 12534 12628
mp 12397 12398 12629
intro 12630
mp 12391 12392 12631
intro 12632
mp 12385 2588 12633
intro 12634
gen 12635
mp 1315 2588 12636
intro 12637
dne 12638
mp 12376 2588 12639
intro 12640
gen 12641
mp 1318 2588 12642
intro 12643
dne 12644
mp 12368 2588 12645
intro 12646
gen 12647
mp 1368 2588 12648
intro 12649
dne 12650
intro 12651
intro 12652
gen 12653
gen 12654
gen 12655
gen 12656
mp 1375 12360 12657
intro 12658
spec 10976 1 2588
= 1345 1343
spec 10964 5 2588
+ 142 5835
= 1 12663
refl 1343
law 12665
subst 12664 1343 1345 2588 12666
mp 12661 12662 12667
intro 12668
mp 10966 12660 12669
intro 12670
mp 10978 2588 12671
intro 12672
gen 12673
mp 1348 2588 12674
intro 12675
dne 12676
mp 10969 2588 12677
intro 12678
gen 12679
mp 1351 2588 12680
intro 12681
dne 12682
intro 12683
gen 12684
gen 12685
gen 12686
mp 1365 12659 12687
intro 12688
= 12069 12361
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
= 12254 12369
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
+ 391 11001
= 12704 12378
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
* 555 5
+ 506 12712
+ 500 9272
= 12713 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
* 506 148
+ 391 12722
= 12723 12378
imp 12724 89
all 12725
imp 12726 89
spec 12719 150 2588
* 391 150
+ 500 12729
* 391 25
+ 142 12731
= 12730 12732
spec 12725 25 2588
= 12723 1
+ 500 12402
+ 12736 3660
* 506 142
+ 391 12738
* 506 17
+ 12739 12740
= 12741 1
+ 255 12568
+ 12743 3660
+ 500 11456
+ 12745 12740
= 12746 1
+ 10981 12568
+ 500 12740
+ 12749 11456
= 12750 1
+ 12369 12568
+ 255 11001
+ 12753 11456
= 12754 1
+ 12547 142
+ 8450 12756
* 506 150
+ 255 12758
= 1 12759
= 12759 1
+ 8450 12547
+ 142 12762
* 5 506
* 127 506
+ 12764 12765
+ 255 12766
= 12767 1
+ 142 12547
+ 8450 12769
+ 255 12765
+ 12764 12771
+ 12764 1
= 12772 12773
spec 5266 12547 5267
refl 12770
law 12776
subst 12774 12769 12756 12775 12777
+ 255 12773
+ 12764 5264
= 12779 12780
spec 5279 8450 5280
spec 12781 12547 12782
subst 12768 12770 12757 12778 12783
= 12759 5264
= 12758 1
* 391 42
* 506 3368
= 12788 1
+ 3494 12568
+ 11001 11456
= 12791 1
+ 8450 12568
+ 12764 11456
= 12794 12773
* 1 506
= 3602 12796
spec 66 391 2588
spec 12797 17 12798
refl 12793
law 12800
subst 12795 12568 12547 12799 12801
+ 1 11456
= 12791 12803
spec 12797 1 12798
refl 12790
law 12806
subst 12804 3494 8450 12805 12807
subst 12792 12793 12762 12802 12808
* 506 8
+ 11001 3602
= 12810 12811
* 555 8
+ 12712 9272
= 12813 12814
all 12815
spec 74 391 2588
spec 12816 1 12817
spec 12812 17 12818
subst 12789 12790 12762 12809 12819
= 12758 3602
spec 3388 1 3389
refl 12731
law 12823
subst 12821 25 42 12822 12824
subst 12786 12787 12762 12820 12825
refl 12732
law 12827
subst 12785 12731 12762 12826 12828
subst 12761 12763 12757 12784 12829
subst 12760 12732 12757 12830 12828
+ 8450 142
+ 12832 12547
+ 12764 255
+ 12834 12765
= 12835 1
+ 12834 1
= 12837 12780
* 17 555
+ 12839 5
+ 12840 1
+ 12839 8
= 12841 12842
all 12843
spec 23 8450 2588
spec 12844 142 12845
spec 12838 12547 12846
subst 12836 12770 12757 12778 12847
+ 12832 12568
+ 12834 11456
= 12850 12837
refl 12849
law 12852
subst 12851 12568 12547 12799 12853
= 12754 12803
= 12753 1
+ 142 8450
spec 5266 8450 5267
= 12753 5264
refl 12369
law 12860
subst 12859 3494 8450 12805 12861
subst 12856 12857 12832 12858 12862
refl 12752
law 12864
subst 12855 12369 12832 12863 12865
subst 12755 12849 12833 12854 12866
subst 12755 12833 12757 12848 12867
subst 12755 12757 12732 12831 12868
= 12750 12803
refl 12748
law 12871
subst 12870 10981 12369 2588 12872
subst 12751 12752 12732 12869 12873
+ 12547 255
+ 12436 12875
= 1 12750
+ 12436 255
+ 12878 12547
* 17 506
+ 12880 500
+ 12881 12765
= 12882 1
+ 255 12547
+ 12436 12884
+ 500 12765
+ 12880 12886
+ 12880 1
= 12887 12888
+ 1 500
= 5276 12890
spec 15 255 2588
spec 12891 12547 12892
refl 12885
law 12894
subst 12889 12884 12875 12893 12895
+ 12881 1
+ 12880 5276
= 12897 12898
* 127 555
+ 12900 5
+ 12901 1
+ 12900 8
= 12902 12903
all 12904
spec 23 12436 2588
spec 12905 255 12906
spec 12899 12547 12907
subst 12883 12885 12876 12896 12908
+ 12878 12568
+ 12881 11456
= 12911 12897
refl 12910
law 12913
subst 12912 12568 12547 12799 12914
= 12749 1
+ 255 12436
spec 12891 12436 12892
= 12749 5276
spec 12797 5 12798
refl 10981
law 12921
subst 12919 3660 12436 12920 12922
subst 12916 12917 12878 12918 12923
subst 12870 10981 12878 12924 12872
subst 12751 12910 12879 12915 12925
subst 12751 12879 12876 12909 12926
subst 12877 12748 12876 12927 12872
+ 12875 12436
+ 12765 500
+ 12930 12880
= 12931 1
+ 12547 12878
+ 12765 12888
+ 12765 1
+ 12880 12935
= 12934 12936
* 142 555
+ 12938 8
+ 12938 1
+ 5 12940
= 12939 12941
all 12942
spec 34 12547 2588
spec 12943 12436 12944
spec 12937 255 12945
+ 12547 12917
+ 500 12880
+ 12765 12948
= 12949 12935
refl 12947
law 12951
subst 12950 12917 12878 12918 12952
+ 12930 1
+ 12765 5276
= 12954 12955
+ 12938 5
+ 12957 1
= 12958 12939
all 12959
spec 23 12547 2588
spec 12960 255 12961
spec 12956 12436 12962
subst 12932 12947 12933 12953 12963
subst 12932 12933 12876 12946 12964
+ 12875 3660
+ 12930 12740
= 12967 12954
refl 12966
law 12969
subst 12968 3660 12436 12920 12970
+ 1 12740
= 12746 12972
= 12745 1
= 12745 5276
refl 12743
law 12976
subst 12975 12568 12547 12799 12977
subst 12974 12884 12875 12893 12978
refl 12744
law 12980
subst 12973 12743 12875 12979 12981
subst 12747 12966 12929 12971 12982
subst 12747 12929 12876 12965 12983
subst 12747 12876 12748 12928 12984
subst 12747 12748 12732 12874 12985
= 12741 12972
refl 12737
law 12988
subst 12987 12736 12743 2588 12989
subst 12742 12744 12732 12986 12990
+ 4133 500
+ 12436 12992
= 1 12741
+ 12992 12436
* 142 506
+ 12996 391
+ 12997 12880
= 12998 1
+ 12436 500
+ 4133 13000
+ 12996 12888
+ 12996 1
+ 12880 13003
= 13002 13004
+ 4125 8
+ 4125 1
+ 5 13007
= 13006 13008
all 13009
spec 34 4133 2588
spec 13010 12436 13011
spec 13005 500 13012
+ 500 12436
+ 4133 13014
+ 391 12880
+ 12996 13016
= 13017 13003
+ 391 1
+ 1 391
= 13019 13020
spec 15 500 2588
spec 13021 12436 13022
refl 13015
law 13024
subst 13018 13014 13000 13023 13025
+ 12997 1
+ 12996 13019
= 13027 13028
+ 4125 5
+ 13030 1
= 13031 13006
all 13032
spec 23 4133 2588
spec 13033 500 13034
spec 13029 12436 13035
subst 12999 13015 13001 13026 13036
subst 12999 13001 12993 13013 13037
+ 12992 3660
+ 12997 12740
= 13040 13027
refl 13039
law 13042
subst 13041 3660 12436 12920 13043
= 12739 1
+ 500 4133
spec 13021 4133 13022
= 12739 13019
spec 12797 127 12798
refl 12736
law 13050
subst 13048 12402 4133 13049 13051
subst 13045 13046 12992 13047 13052
subst 12987 12736 12992 13053 12989
subst 12742 13039 12995 13044 13054
subst 12742 12995 12993 13038 13055
subst 12994 12737 12993 13056 12989
+ 12436 4133
+ 500 13058
+ 12880 12996
+ 391 13060
= 13061 1
+ 12436 13046
+ 391 12996
+ 12880 13064
= 13065 12888
refl 13063
law 13067
subst 13066 13046 12992 13047 13068
+ 391 12888
+ 12880 13019
= 13070 13071
+ 506 8
+ 506 1
+ 5 13074
= 13073 13075
all 13076
spec 34 500 2588
spec 13077 12436 13078
spec 13072 4133 13079
subst 13062 13063 12993 13069 13080
= 12723 13019
= 12722 1
* 391 3368
* 506 5252
= 13085 1
+ 3660 12402
+ 12740 12738
= 13088 1
+ 12436 12402
+ 12880 12738
= 13091 12888
refl 13090
law 13093
subst 13092 12402 4133 13049 13094
+ 1 12738
= 13088 13096
refl 13087
law 13098
subst 13097 3660 12436 12920 13099
subst 13089 13090 13058 13095 13100
* 506 25
+ 12740 3602
= 13102 13103
spec 12816 5 12817
spec 13104 127 13105
subst 13086 13087 13058 13101 13106
= 12722 3602
spec 5580 5 5581
refl 12729
law 13110
subst 13108 150 3368 13109 13111
subst 13083 13084 13058 13107 13112
refl 12730
law 13114
subst 13082 12729 13058 13113 13115
subst 12735 13059 12993 13081 13116
subst 12735 12993 12737 13057 13117
subst 12735 12737 12732 12991 13118
mp 12733 12734 13119
intro 13120
mp 12727 12728 13121
intro 13122
mp 12721 2588 13123
intro 13124
gen 13125
mp 12372 2588 13126
intro 13127
dne 13128
mp 12711 2588 13129
intro 13130
gen 13131
mp 12375 2588 13132
intro 13133
dne 13134
mp 12703 2588 13135
intro 13136
gen 13137
mp 1315 2588 13138
intro 13139
dne 13140
mp 12696 2588 13141
intro 13142
gen 13143
mp 1318 2588 13144
intro 13145
dne 13146
intro 13147
intro 13148
gen 13149
gen 13150
gen 13151
gen 13152
mp 1341 12689 13153
intro 13154
+ 127 161
= 1344 13156
imp 13157 89
all 13158
imp 13159 89
= 1344 161
imp 13161 89
all 13162
imp 13163 89
= 1311 5335
imp 13165 89
all 13166
imp 13167 89
imp 13168 3445
imp 4000 13169
= 2870 18
imp 13171 89
all 13172
imp 13173 89
imp 13174 6716
imp 7844 13175
all 13176
spec 1295 127 2588
spec 13177 17 13178
spec 13170 163 13179
= 163 163
spec 13162 5 2588
refl 163
law 13183
mp 13181 13182 13184
intro 13185
mp 13164 13180 13186
= 701 1297
spec 13158 1 2588
= 1342 1
= 1 13156
refl 1297
law 13192
subst 13191 1297 1298 2588 13193
+ 0 1342
= 1 13195
= 13195 1
+ 0 3370
spec 3 3370 2588
= 13195 2
refl 1298
law 13201
subst 13200 701 3370 10542 13202
subst 13197 13198 3370 13199 13203
subst 13196 1298 3370 13204 13202
subst 13190 3370 1298 13205 10542
subst 13190 1298 1297 13194 13206
mp 13188 13189 13207
intro 13208
mp 13160 13187 13209
mp 1369 2588 13210
intro 13211
gen 13212
mp 1301 2588 13213
intro 13214
dne 13215
mp 705 2588 13216
intro 13217
gen 13218
mp 1304 2588 13219
intro 13220
dne 13221
intro 13222
gen 13223
gen 13224
mp 1308 13155 13225
intro 13226
= 701 3793
imp 13228 89
all 13229
imp 13230 89
= 1344 18
imp 13232 89
all 13233
imp 13234 89
imp 13235 10198
imp 9808 13236
= 1311 18
imp 13238 89
all 13239
imp 13240 89
imp 13241 4000
imp 7204 13242
all 13243
spec 1290 17 2588
spec 13244 1 13245
spec 13237 5 13246
mp 1171 13247 2588
subst 10198 8 13 6419 2588
mp 13231 13248 13249
intro 13250
intro 13251
gen 13252
gen 13253
gen 13254
mp 1296 13227 13255
intro 13256
= 1311 127
imp 13258 89
all 13259
imp 13260 89
+ 1721 1
= 13262 142
imp 13263 89
all 13264
imp 13265 89
spec 102 142 2588
subst 7844 0 17 6128 13267
intro 13268
= 128 0
imp 13270 89
all 13271
imp 13272 89
spec 1195 17 2588
+ 3725 1
+ 0 142
= 13275 13276
imp 13277 89
all 13278
imp 13279 89
+ 0 5
= 5336 13281
imp 13282 89
all 13283
imp 13284 89
= 143 0
imp 13286 89
all 13287
imp 13288 89
imp 13285 13289
+ 856 1
= 13291 18
imp 13292 89
all 13293
imp 13294 89
imp 13295 7985
all 13296
spec 181 17 2588
spec 13297 0 13298
spec 13290 127 13299
= 13262 13276
imp 13301 89
all 13302
imp 13303 89
= 13275 1721
imp 13305 89
all 13306
imp 13307 89
+ 3755 1
= 13309 8085
imp 13310 89
all 13311
imp 13312 89
+ 8085 1
= 13314 5
imp 13315 89
all 13316
imp 13317 89
= 13309 5
imp 13319 89
all 13320
imp 13321 89
imp 13318 13322
imp 13313 13323
+ 0 127
+ 255 500
+ 13326 1
= 13327 17
imp 13328 89
all 13329
imp 13330 89
= 13327 5
imp 13332 89
all 13333
imp 13334 89
imp 123 13335
imp 13331 13336
all 13337
+ 17 127
spec 140 13339 2588
spec 13338 2134 13340
spec 13324 13325 13341
= 13339 2134
= 3725 1
imp 13344 13322
spec 125 13339 2588
spec 13345 2134 13346
= 1 1721
spec 5580 17 5581
refl 2134
law 13350
subst 13348 2134 13339 13349 13351
mp 13343 13347 13352
mp 13308 13342 13353
= 143 13276
imp 13355 89
all 13356
imp 13357 89
= 13314 255
imp 13359 89
all 13360
imp 13361 89
imp 7989 13318
imp 13362 13363
+ 8907 1
= 13365 17
imp 13366 89
all 13367
imp 13368 89
= 13365 5
imp 13370 89
all 13371
imp 13372 89
imp 123 13373
imp 13369 13374
all 13375
spec 140 2134 2588
spec 13376 127 13377
spec 13364 13325 13378
mp 13266 13379 2588
= 127 13325
= 142 1
imp 13382 7989
spec 125 127 2588
spec 13383 13325 13384
= 1 13276
spec 3 127 2588
refl 13325
law 13388
subst 13386 13325 127 13387 13389
mp 13381 13385 13390
mp 13358 13380 13391
mp 13304 13354 13392
mp 13280 13300 13393
mp 13273 13274 13394
mp 1221 13269 13395
intro 13396
= 11396 142
imp 13398 89
all 13399
imp 13400 89
= 13262 1309
imp 13402 89
all 13403
imp 13404 89
= 13314 9842
imp 13406 89
all 13407
imp 13408 89
+ 9842 1
= 13410 5
imp 13411 89
all 13412
imp 13413 89
imp 13414 13318
imp 13409 13415
spec 13376 1344 13377
spec 13416 127 13417
= 2134 1344
= 1721 1
imp 13420 13318
spec 125 2134 2588
spec 13421 1344 13422
= 1 1309
refl 1344
law 13425
subst 13424 1344 2134 2588 13426
mp 13419 13423 13427
mp 13405 13418 13428
= 11186 142
imp 13430 89
all 13431
imp 13432 89
= 11396 5835
imp 13434 89
all 13435
imp 13436 89
* 500 127
= 13410 13438
imp 13439 89
all 13440
imp 13441 89
+ 13438 1
= 13443 5
imp 13444 89
all 13445
imp 13446 89
imp 13447 13414
imp 13442 13448
+ 12402 1
= 13450 17
imp 13451 89
all 13452
imp 13453 89
= 13450 5
imp 13455 89
all 13456
imp 13457 89
imp 123 13458
imp 13454 13459
all 13460
spec 140 1344 2588
spec 13461 1342 13462
spec 13449 127 13463
= 5264 255
imp 13465 89
all 13466
imp 13467 89
= 5276 500
imp 13469 89
all 13470
imp 13471 89
= 13410 3584
imp 13473 89
all 13474
imp 13475 89
imp 123 13476
imp 13472 13477
= 13019 391
imp 13479 89
all 13480
imp 13481 89
+ 12568 1
= 13483 3660
imp 13484 89
all 13485
imp 13486 89
imp 123 13487
imp 13482 13488
all 13489
= 13074 127
imp 13491 89
all 13492
imp 13493 89
+ 12740 1
= 13495 163
imp 13496 89
all 13497
imp 13498 89
imp 123 13499
imp 13494 13500
all 13501
all 13502
spec 172 142 2588
spec 13503 142 13504
spec 13490 1 13505
spec 13478 5 13506
spec 107 142 2588
mp 13468 13507 13508
imp 735 727
spec 221 5 2588
spec 13510 1 13511
mp 215 13512 2588
mp 219 13509 13513
mp 13437 13464 13514
= 1342 127
= 5835 1
imp 13517 13447
spec 125 1342 2588
spec 13518 127 13519
mp 13516 13520 2588
mp 13433 13515 13521
mp 13401 13429 13522
mp 13266 13397 13523
mp 13261 2588 13524
intro 13525
= 2870 142
imp 13527 89
all 13528
imp 13529 89
spec 13528 1 2588
= 10962 1721
+ 1 3584
= 13533 5579
= 3584 142
imp 13534 13535
+ 1 12568
= 13537 13
= 12568 5
imp 13538 13539
all 13540
spec 46 1311 2588
spec 13541 127 13542
spec 13536 142 13543
= 12069 1
+ 13438 3584
= 13546 1
* 500 150
= 13548 1
= 13548 2870
refl 5848
law 13551
subst 13550 25 5 2588 13552
subst 13549 1309 1721 2588 13553
= 1 13548
* 500 128
+ 13438 2870
= 13556 13557
* 391 8
+ 3660 3494
= 13559 13560
all 13561
spec 74 255 2588
spec 13562 17 13563
spec 13558 1 13564
subst 13555 5848 5849 13565 13552
subst 13547 5848 1721 13554 13566
= 12069 13533
= 1 13438
refl 5835
law 13570
subst 13569 5835 142 2588 13571
refl 10962
law 13573
subst 13568 142 5835 13572 13574
subst 13545 5849 1721 13567 13575
mp 13532 13544 13576
mp 13258 13531 13577
intro 13578
mp 13530 2588 13579
intro 13580
gen 13581
mp 122 2588 13582
intro 13583
dne 13584
mp 13261 2588 13585
intro 13586
mp 215 13526 13587
intro 13588
dne 13589
mp 13261 2588 13590
intro 13591
gen 13592
mp 5820 2588 13593
intro 13594
dne 13595
mp 9808 2588 13596
intro 13597
gen 13598
mp 704 2588 13599
intro 13600
dne 13601
intro 13602
intro 13603
gen 13604
gen 13605
gen 13606
mp 1291 13257 13607
intro 13608
mp 1266 2588 2588
intro 13610
intro 13611
mp 1268 2588 13612
intro 13613
dne 13614
mp 731 2588 2588
intro 13616
intro 13617
mp 1265 13615 13618
intro 13619
dne 13620
mp 731 2588 13621
mp 1268 2588 12120
intro 13623
dne 13624
mp 399 2588 13625
imp 606 399
imp 602 13627
all 13628
imp 13629 89
imp 9862 13630
imp 13631 89
imp 13632 89
imp 5780 13633
mp 13632 2588 2588
intro 13635
intro 13636
mp 13634 2588 13637
intro 13638
dne 13639
mp 13629 2588 2588
intro 13641
intro 13642
mp 13631 13640 13643
intro 13644
dne 13645
spec 13628 1 13646
mp 606 13647 2588
mp 399 13648 2588
intro 13649
intro 13650
gen 13651
mp 1272 13626 13652
intro 13653
mp 1275 13622 13654
intro 13655
intro 13656
gen 13657
gen 13658
gen 13659
mp 1282 13609 13660
intro 13661
imp 1235 89
all 13663
imp 13664 89
imp 11182 89
all 13666
imp 13667 89
spec 13666 1 2588
imp 1411 11182
imp 1452 11209
all 13671
imp 11302 11235
all 13673
all 13674
spec 1239 127 2588
spec 13675 17 13676
spec 13672 5 13677
spec 13670 1 13678
mp 1211 13679 2588
mp 1235 13669 13680
intro 13681
mp 13668 2588 13682
intro 13683
gen 13684
mp 1213 2588 13685
intro 13686
dne 13687
mp 13665 2588 13688
intro 13689
gen 13690
mp 1216 11859 13691
intro 13692
dne 13693
mp 1258 2588 13694
intro 13695
= 5 5
imp 206 13697
+ 59 17
= 13699 17
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 201 13704
imp 13705 89
imp 692 13706
imp 13707 89
imp 13698 13708
imp 13709 89
spec 1256 5 2588
intro 3184
mp 13698 2588 13712
mp 13707 13713 11922
intro 13714
mp 13710 13711 13715
intro 13716
mp 1258 2588 13717
intro 13718
mp 207 13696 13719
intro 13720
dne 13721
gen 13722
gen 13723
mp 1260 13662 13724
intro 13725
mp 1223 2588 11955
mp 819 2588 11949
spec 1226 5 2588
mp 1210 2588 11317
intro 13730
dne 13731
mp 1208 13729 13732
intro 13733
mp 1228 13728 13734
intro 13735
intro 13736
mp 1232 13727 13737
intro 13738
intro 13739
gen 13740
gen 13741
gen 13742
gen 13743
mp 1240 13726 13744
intro 13745
spec 746 1 2588
mp 692 13747 2588
imp 11093 89
all 13749
imp 13750 89
imp 11106 89
all 13752
imp 13753 89
subst 1242 5 208 2588 3184
= 7 183
imp 13756 89
all 13757
imp 13758 89
+ 11664 5
= 13760 142
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
imp 13767 89
all 13768
spec 487 1 2588
spec 486 17 13770
+ 2597 1
= 13772 255
imp 13773 89
imp 10736 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
= 7 256
imp 13783 89
all 13784
imp 13785 89
+ 261 1
= 13787 500
imp 13788 89
imp 13786 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
spec 13795 1 2588
imp 280 13762
imp 13799 89
spec 13777 5 2588
mp 280 2588 2588
mp 13761 13802 2588
intro 13803
mp 13800 13801 13804
intro 13805
mp 13779 13798 13806
intro 13807
mp 13797 2588 13808
intro 13809
gen 13810
mp 13763 2588 13811
intro 13812
dne 13813
intro 13814
mp 13764 2588 2588
intro 13816
intro 13817
mp 13766 2588 13818
intro 13819
dne 13820
mp 13764 13815 13821
intro 13822
mp 13759 2588 2588
intro 13824
intro 13825
mp 13766 2588 13826
intro 13827
dne 13828
mp 13759 13823 13829
intro 13830
mp 13767 13831 2588
mp 13782 2588 13832
intro 13833
gen 13834
mp 13769 13771 13835
intro 13836
dne 13837
subst 13754 208 5 13755 13838
mp 13751 2588 13839
intro 13840
gen 13841
mp 211 13748 13842
intro 13843
dne 13844
intro 13845
gen 13846
gen 13847
mp 1220 13746 13848
intro 13849
mp 102 2588 10371
spec 92 1 2588
mp 92 2588 13852
gen 3119
mp 1199 13853 13854
intro 13855
mp 1202 13851 13856
intro 13857
gen 13858
mp 1206 13850 13859
intro 13860
spec 229 1 2588
spec 228 0 13862
mp 1194 13863 2588
mp 112 13864 8007
intro 13865
gen 13866
mp 1196 13861 13867
intro 13868
intro 10081
intro 13870
gen 13871
intro 13872
gen 13873
gen 13874
mp 1191 13869 13875
intro 13876
imp 4000 1167
imp 12068 13878
spec 1175 1 2588
spec 1174 127 13880
spec 13879 17 13881
mp 606 13882 2588
mp 1369 13883 2588
mp 399 5798 13884
mp 731 13885 2588
intro 13886
intro 13887
gen 13888
intro 13889
intro 13890
gen 13891
gen 13892
gen 13893
mp 1186 13877 13894
intro 13895
= 10547 17
spec 13259 59 2588
* 255 69
= 13899 1
* 5835 5
= 13901 1
= 13901 64
refl 10300
law 13904
subst 13903 1342 127 2588 13905
subst 13902 701 17 2588 13906
= 1 13901
* 255 70
= 10255 13909
* 3584 1
* 500 59
= 13911 13912
all 13913
spec 86 142 2588
spec 13914 5 13915
spec 13910 1 13916
subst 13908 10300 10547 13917 13905
subst 13900 10300 17 13907 13918
mp 13897 13898 13919
intro 13920
mp 13261 2588 13921
intro 13922
gen 13923
mp 704 2588 13924
intro 13925
dne 13926
mp 9808 2588 13927
intro 13928
gen 13929
mp 704 2588 13930
intro 13931
dne 13932
intro 13933
intro 13934
gen 13935
gen 13936
gen 13937
mp 1176 13896 13938
intro 13939
= 7819 1125
imp 13941 89
all 13942
imp 13943 89
+ 1130 253
= 17 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13944 13950
imp 13951 89
imp 13952 89
imp 1122 13953
imp 13954 89
imp 13955 89
imp 386 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 1972 1958
imp 13965 89
imp 13966 89
imp 386 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 2073 119
imp 13975 13976
= 254 5116
imp 13978 89
all 13979
imp 13980 89
+ 5121 142
= 17 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13981 13987
imp 13988 89
imp 13989 89
imp 6216 13990
imp 13991 89
imp 13992 89
imp 386 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 6227 119
imp 14001 14002
all 14003
imp 7683 638
imp 14005 89
imp 14006 89
imp 386 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 7694 119
imp 14015 14016
all 14017
all 14018
spec 654 127 2588
spec 14019 183 14020
spec 14004 1 14021
spec 13977 6 14022
mp 1150 14023 2588
imp 659 5068
all 14025
= 1080 1944
imp 14027 89
all 14028
imp 14029 89
+ 1949 276
= 17 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
imp 14038 89
imp 1972 14039
imp 14040 89
imp 14041 89
imp 386 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14026 14050
imp 6574 14051
imp 505 2558
all 14053
all 14054
imp 14055 1093
imp 14056 89
imp 14057 89
imp 386 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 403 14066
imp 4567 14067
all 14068
spec 1108 127 2588
spec 14069 17 14070
spec 14052 5 14071
mp 649 14072 2588
mp 609 14073 2588
mp 13964 14024 14074
intro 14075
mp 1152 2588 14076
imp 1122 5028
imp 14078 89
imp 14079 89
imp 386 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
spec 13977 5 14022
mp 1150 14089 2588
imp 14026 89
imp 14091 2073
imp 6574 14092
imp 14055 539
imp 14094 89
imp 14095 89
imp 386 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 423 14104
imp 4567 14105
all 14106
spec 1077 127 2588
spec 14107 17 14108
spec 14093 5 14109
mp 649 14110 2588
mp 611 14111 2588
mp 14088 14090 14112
intro 14113
mp 1154 14077 14114
intro 14115
intro 14116
intro 14117
gen 14118
gen 14119
gen 14120
gen 14121
mp 1163 13940 14122
intro 14123
imp 550 89
all 14125
imp 14126 89
imp 1112 14127
all 14128
imp 468 89
all 14130
imp 14131 89
ind 1112
spec 14130 0 2588
spec 683 1 2588
mp 683 14134 14135
intro 14136
mp 14132 14133 14137
imp 1150 89
all 14139
imp 14140 89
spec 14139 1 2588
imp 611 1150
imp 598 14143
imp 505 1888
all 14145
all 14146
imp 14147 539
imp 14148 89
imp 14149 89
imp 386 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 663 14158
imp 4511 14159
all 14160
spec 1077 17 2588
spec 14161 5 14162
spec 14144 1 14163
mp 1070 14164 2588
mp 1073 14165 2588
mp 550 14142 14166
intro 14167
mp 14141 2588 14168
intro 14169
spec 14139 208 2588
= 1080 1125
imp 14172 89
all 14173
imp 14174 89
+ 1130 276
= 17 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
imp 14183 89
imp 1122 14184
imp 14185 89
imp 14186 89
imp 386 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 609 14195
imp 598 14196
imp 14147 1093
imp 14198 89
imp 14199 89
imp 386 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 661 14208
imp 4511 14209
all 14210
spec 1108 17 2588
spec 14211 5 14212
spec 14197 1 14213
mp 1070 14214 2588
mp 1072 14215 2588
mp 1104 14171 14216
intro 14217
mp 14141 2588 14218
intro 14219
mp 1073 14170 14220
intro 14221
dne 14222
mp 14141 2588 14223
intro 14224
gen 14225
mp 1111 2588 14226
intro 14227
dne 14228
intro 14229
gen 14230
mp 14129 14138 14231
gen 14232
mp 1114 14124 14233
intro 14234
+ 1123 1
= 14236 1944
imp 14237 89
all 14238
imp 14239 89
+ 1949 256
= 17 14241
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14240 14246
imp 14247 89
imp 14248 89
imp 1972 14249
imp 14250 89
imp 14251 89
imp 386 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
= 7 781
imp 14261 89
all 14262
imp 14263 89
* 1 781
+ 14265 5
= 500 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14264 14271
imp 14272 89
imp 14273 322
imp 1938 14274
all 14275
all 14276
imp 14277 89
imp 14248 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 903 322
imp 5110 14286
all 14287
all 14288
imp 14289 89
imp 5129 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
= 555 991
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 989 14303
imp 14304 89
imp 14305 322
imp 983 14306
all 14307
all 14308
imp 14309 89
imp 979 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
all 14318
all 14319
spec 1014 5 2588
spec 14320 1 14321
spec 1012 276 14322
spec 14298 183 14323
+ 1942 1
= 14325 5116
imp 14326 89
all 14327
imp 14328 89
+ 5121 501
= 17 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14329 14335
imp 14336 89
imp 14337 89
imp 6216 14338
imp 14339 89
imp 14340 89
imp 386 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
+ 5114 1
= 14350 8152
imp 14351 89
all 14352
imp 14353 89
+ 8157 1115
= 17 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14354 14360
imp 14361 89
imp 14362 89
imp 8149 14363
imp 14364 89
imp 14365 89
imp 386 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 8496 14248
= 2434 1944
imp 14376 89
all 14377
imp 14378 89
+ 1949 255
= 17 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14379 14385
imp 14386 89
imp 8497 14387
imp 14388 89
imp 14375 14389
imp 14390 89
= 127 379
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 377 14396
imp 14397 89
= 255 315
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 313 14403
imp 14404 89
= 255 414
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 412 14410
imp 14411 89
imp 2551 14412
= 255 428
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 427 14418
imp 14419 89
imp 2553 14420
imp 14421 89
imp 14413 14422
imp 14423 89
imp 14405 14424
imp 5110 14425
all 14426
all 14427
= 127 14330
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14329 14433
imp 14434 89
imp 14435 89
imp 14428 14436
imp 14437 89
imp 14438 89
imp 14398 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
spec 14372 5 2588
spec 14442 1 2588
s 3393
= 371 14447
imp 14448 89
all 14449
imp 14450 89
* 1 14447
+ 14452 0
= 142 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14451 14458
imp 14459 89
= 371 501
imp 14461 89
all 14462
imp 14463 89
= 371 1115
imp 14465 89
all 14466
imp 14467 89
* 51 142
s 14469
= 7 14470
imp 14471 89
all 14472
imp 14473 89
* 1 14470
+ 14475 5
= 255 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14474 14481
imp 14482 89
s 3391
= 7 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 5
= 127 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
imp 14483 14497
imp 14468 14498
spec 14276 0 2588
spec 14499 0 14500
spec 475 255 2588
mp 14464 14501 14502
mp 14460 14503 2588
mp 386 2588 14504
= 5 391
imp 14506 89
* 406 255
s 14508
= 405 14509
imp 14510 89
all 14511
imp 14512 89
* 1 14509
+ 14514 6
= 500 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
= 7791 1934
imp 14523 89
all 14524
imp 14525 89
= 1080 5106
imp 14527 89
all 14528
imp 14529 89
* 1079 500
s 14531
= 7 14532
imp 14533 89
all 14534
imp 14535 89
* 1 14532
+ 14537 5
= 391 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14536 14543
imp 14544 89
* 1079 142
s 14546
= 7 14547
imp 14548 89
all 14549
imp 14550 89
* 1 14547
+ 14552 5
= 255 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14551 14558
imp 14559 89
imp 14545 14560
imp 14530 14561
imp 998 14273
imp 8146 14563
all 14564
spec 14565 6 2588
spec 14562 208 14566
= 1080 6
imp 14568 89
all 14569
imp 14570 89
imp 7935 14571
spec 190 6 2588
spec 14572 391 14573
mp 1830 14574 2588
mp 14526 14567 14575
imp 1881 14522
= 7 14509
imp 14578 89
all 14579
imp 14580 89
+ 14514 5
= 500 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14581 14587
imp 14588 89
imp 1883 14589
imp 14590 89
imp 14577 14591
* 276 500
s 14593
= 7 14594
imp 14595 89
all 14596
imp 14597 89
* 1 14594
+ 14599 5
= 391 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14598 14605
imp 14606 89
imp 2549 607
all 14608
= 405 14532
imp 14610 89
all 14611
imp 14612 89
+ 14537 6
= 391 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14613 14619
imp 14620 89
imp 14609 14621
imp 14609 89
imp 14623 14545
imp 14624 89
imp 14622 14625
imp 14626 89
imp 14607 14627
imp 11455 14628
* 406 391
s 14630
= 405 14631
imp 14632 89
all 14633
imp 14634 89
* 1 14631
+ 14636 6
= 506 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14635 14642
imp 14643 89
imp 5084 14644
= 7 14631
imp 14646 89
all 14647
imp 14648 89
+ 14636 5
= 506 14650
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 14649 14655
imp 14656 89
imp 5086 14657
imp 14658 89
imp 14645 14659
imp 14660 89
imp 998 14661
imp 3503 14662
all 14663
spec 14664 5 2588
spec 14629 1 14665
mp 1830 14666 2588
all 14565
imp 8309 1031
all 14669
all 14670
= 444 5106
imp 14672 89
all 14673
imp 14674 89
imp 363 14607
imp 14675 14676
imp 14671 14677
s 3538
= 184 14679
imp 14680 89
all 14681
imp 14682 89
* 183 555
s 14684
= 7 14685
imp 14686 89
all 14687
imp 14688 89
* 1 14685
+ 14690 5
= 1671 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 14689 14696
imp 14697 89
imp 14698 998
imp 14683 14699
all 14700
all 14701
imp 14273 998
imp 8146 14703
imp 14702 14704
all 14705
* 183 1671
s 14707
= 7 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 5
= 1831 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
imp 14721 1030
imp 888 14722
all 14723
all 14724
imp 903 1030
imp 1038 14726
imp 14725 14727
all 14728
all 14729
* 183 1831
s 14731
= 7 14732
imp 14733 89
all 14734
imp 14735 89
* 1 14732
+ 14737 5
= 3538 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14736 14743
imp 14744 89
= 1671 896
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 894 14750
imp 14751 89
imp 14745 14752
imp 888 14753
all 14754
all 14755
= 506 944
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 942 14761
imp 14762 89
imp 14763 14698
imp 1038 14764
imp 14756 14765
all 14766
all 14767
all 14768
* 183 3538
s 14770
= 7 14771
imp 14772 89
all 14773
imp 14774 89
* 1 14771
+ 14776 5
= 3613 14777
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 14775 14782
imp 14783 89
imp 14784 903
imp 888 14785
all 14786
all 14787
imp 1045 14721
imp 1038 14789
imp 14788 14790
all 14791
all 14792
all 14793
all 14794
= 6727 1023
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 1021 14800
imp 14801 89
imp 14802 903
imp 888 14803
all 14804
all 14805
= 3538 896
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 894 14811
imp 14812 89
imp 1045 14813
imp 1038 14814
imp 14806 14815
all 14816
all 14817
all 14818
all 14819
all 14820
spec 1054 255 2588
spec 14821 142 14822
spec 14795 127 14823
spec 14769 17 14824
spec 14730 1115 14825
spec 14706 5 14826
spec 14678 1 14827
mp 14668 14828 2588
mp 1938 14829 2588
mp 322 14830 2588
mp 14273 14667 14831
mp 14577 2588 2588
intro 14833
intro 14834
mp 14592 14832 14835
intro 14836
dne 14837
mp 1881 14838 2588
mp 14522 14576 14839
intro 14840
mp 1882 2588 14841
spec 14562 1 14566
mp 14526 14843 14575
mp 14590 2588 2588
intro 14845
intro 14846
mp 14592 14832 14847
intro 14848
dne 14849
mp 1883 14850 2588
mp 14589 14844 14851
intro 14852
mp 1884 14842 14853
intro 14854
intro 14855
= 25 506
imp 14857 89
all 14858
imp 14859 89
imp 1455 7935
imp 136 14861
spec 225 5 2588
spec 14862 391 14863
= 444 6
imp 14865 89
all 14866
imp 14867 89
imp 14868 136
spec 715 5 2588
spec 14869 391 14870
mp 1938 14871 2588
mp 14860 14864 14872
mp 14507 14873 2588
mp 1830 14856 14874
mp 1887 2588 14875
intro 14876
imp 2549 1177
all 14878
* 404 142
s 14880
= 7791 14881
imp 14882 89
all 14883
imp 14884 89
* 1 14881
+ 14886 183
= 255 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14885 14892
imp 14893 89
imp 14879 14894
imp 14879 89
= 184 14881
imp 14897 89
all 14898
imp 14899 89
+ 14886 17
= 255 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14896 14908
imp 14909 89
imp 14895 14910
imp 14911 89
subst 1242 5 391 2588 3184
imp 1879 400
imp 2549 14914
all 14915
* 8313 142
s 14917
= 405 14918
imp 14919 89
all 14920
imp 14921 89
* 1 14918
+ 14923 6
= 255 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14922 14929
imp 14930 89
imp 14916 14931
imp 14916 89
= 7 14918
imp 14934 89
all 14935
imp 14936 89
+ 14923 5
= 255 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14937 14943
imp 14944 89
imp 14933 14945
imp 14946 89
imp 14932 14947
imp 14948 89
* 1934 127
s 14950
= 7 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 5
= 142 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
= 11734 14951
imp 14965 89
all 14966
imp 14967 89
+ 14956 391
= 142 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14968 14974
imp 14975 89
+ 1934 1
* 5106 142
s 14978
= 14977 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 506
= 255 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
= 7 14979
imp 14993 89
all 14994
imp 14995 89
+ 14984 5
= 255 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14996 15002
imp 15003 89
imp 15004 11765
imp 14992 15005
* 8142 255
s 15007
= 184 15008
imp 15009 89
all 15010
imp 15011 89
* 1 15008
+ 15013 17
= 500 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
= 7 15008
imp 15022 89
all 15023
imp 15024 89
+ 15013 5
= 500 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
imp 15033 119
imp 15021 15034
all 15035
= 184 14594
imp 15037 89
all 15038
imp 15039 89
+ 14599 17
= 391 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 15040 15046
imp 15047 89
imp 14607 119
imp 15048 15049
all 15050
all 15051
= 506 344
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 342 15057
imp 15058 89
= 506 356
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 355 15064
imp 15065 89
imp 15066 119
imp 15059 15067
all 15068
all 15069
all 15070
spec 369 127 2588
spec 15071 17 15072
spec 15052 391 15073
spec 15036 500 15074
spec 15006 1 15075
* 1934 255
s 15077
= 11734 15078
imp 15079 89
all 15080
imp 15081 89
* 1 15078
+ 15083 391
= 500 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15082 15089
imp 15090 89
= 14977 1934
imp 15092 89
all 15093
imp 15094 89
+ 5106 1
= 15096 5106
imp 15097 89
all 15098
imp 15099 89
* 5106 500
s 15101
= 7 15102
imp 15103 89
all 15104
imp 15105 89
* 1 15102
+ 15107 5
= 391 15108
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 15106 15113
imp 15114 89
imp 15115 15004
imp 15100 15116
spec 14565 391 2588
spec 15117 500 15118
spec 107 1115 2588
mp 15095 15119 15120
mp 15091 15121 2588
mp 14976 15076 15122
= 184 821
imp 15124 89
all 15125
imp 15126 89
* 1 821
+ 15128 17
= 255 15129
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 15127 15134
imp 15135 89
subst 15136 5 391 2588 2588
mp 14964 15123 15137
subst 14949 500 1 15138 2588
subst 14912 391 5 14913 15139
mp 1887 2588 15140
intro 15141
mp 14507 14877 15142
intro 15143
dne 15144
intro 15145
intro 15146
gen 15147
gen 15148
mp 1972 2588 15149
mp 14248 15150 2588
intro 15151
mp 14251 14505 15152
intro 15153
mp 14254 14446 15154
intro 15155
mp 14444 14445 15156
intro 15157
intro 15158
mp 14375 2588 3043
mp 8496 2588 2588
intro 15161
dne 15162
intro 15163
mp 14388 15160 15164
intro 15165
mp 14391 15159 15166
intro 15167
mp 14277 2588 2588
intro 15169
intro 15170
mp 14279 2588 15171
intro 15172
dne 15173
mp 14277 15168 15174
intro 15175
mp 14248 2588 2588
intro 15177
intro 15178
mp 14279 2588 15179
intro 15180
dne 15181
mp 14248 15176 15182
intro 15183
mp 14280 15184 2588
mp 14374 2588 15185
intro 15186
gen 15187
mp 14282 2588 15188
intro 15189
dne 15190
mp 14349 2588 15191
intro 15192
gen 15193
mp 14285 14324 15194
intro 15195
dne 15196
intro 15197
mp 979 2588 2588
intro 15199
intro 15200
mp 1060 2588 15201
intro 15202
dne 15203
mp 979 15198 15204
intro 15205
mp 1058 2588 2588
intro 15207
intro 15208
mp 1060 2588 15209
intro 15210
dne 15211
mp 1058 15206 15212
intro 15213
mp 1061 2588 2588
intro 15215
intro 15216
mp 1063 2588 15217
intro 15218
dne 15219
mp 1061 15214 15220
intro 15221
mp 386 2588 2588
intro 15223
intro 15224
mp 1063 2588 15225
intro 15226
dne 15227
mp 386 15222 15228
intro 15229
mp 1064 15230 2588
mp 14260 2588 15231
intro 15232
gen 15233
mp 1066 2588 15234
intro 15235
dne 15236
mp 13964 2588 15237
intro 15238
gen 15239
mp 1069 2588 15240
intro 15241
dne 15242
intro 15243
intro 15244
gen 15245
gen 15246
gen 15247
mp 1109 14235 15248
intro 15249
imp 14387 89
imp 1972 15251
imp 15252 89
imp 15253 89
imp 386 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 14387 14278
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
spec 14298 17 14323
= 3452 5116
imp 15271 89
all 15272
imp 15273 89
+ 5121 500
= 17 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15274 15280
imp 15281 89
imp 15282 89
imp 6216 15283
imp 15284 89
imp 15285 89
imp 386 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
= 11734 8152
imp 15295 89
all 15296
imp 15297 89
+ 8157 391
= 17 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15298 15304
imp 15305 89
imp 15306 89
imp 8149 15307
imp 15308 89
imp 15309 89
imp 386 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
= 127 15275
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15274 15323
imp 15324 89
imp 15325 89
imp 14428 15326
imp 15327 89
imp 15328 89
imp 14398 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
spec 15316 5 2588
spec 15332 1 2588
mp 14387 15150 2588
intro 15337
mp 15253 14505 15338
intro 15339
mp 15256 15336 15340
intro 15341
mp 15334 15335 15342
intro 15343
intro 15344
mp 14375 2588 15164
mp 14388 15346 3043
intro 15347
mp 14391 15345 15348
intro 15349
mp 15263 2588 15171
intro 15351
dne 15352
mp 14277 15350 15353
intro 15354
mp 14387 2588 2588
intro 15356
intro 15357
mp 15263 2588 15358
intro 15359
dne 15360
mp 14387 15355 15361
intro 15362
mp 15264 15363 2588
mp 15318 2588 15364
intro 15365
gen 15366
mp 15266 2588 15367
intro 15368
dne 15369
mp 15294 2588 15370
intro 15371
gen 15372
mp 15269 15270 15373
intro 15374
dne 15375
intro 15376
mp 979 15377 15204
intro 15378
mp 1058 15379 15212
intro 15380
mp 1061 15381 15220
intro 15382
mp 386 15383 15228
intro 15384
mp 1064 15385 2588
mp 15262 2588 15386
intro 15387
gen 15388
mp 1066 2588 15389
intro 15390
dne 15391
mp 14088 2588 15392
intro 15393
gen 15394
mp 1069 2588 15395
intro 15396
dne 15397
intro 15398
intro 15399
gen 15400
gen 15401
gen 15402
mp 1078 15250 15403
intro 15404
* 276 391
s 15406
= 7 15407
imp 15408 89
all 15409
imp 15410 89
* 1 15407
+ 15412 5
= 506 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15411 15418
imp 15419 89
imp 15420 89
all 15421
imp 1030 89
all 15423
imp 15424 89
= 1671 315
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 313 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
all 15435
spec 498 500 2588
spec 15436 255 15437
spec 15425 5 15438
= 184 15407
imp 15440 89
all 15441
imp 15442 89
+ 15412 17
= 506 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15443 15449
imp 15450 89
* 253 506
s 15452
= 7 15453
imp 15454 89
all 15455
imp 15456 89
* 1 15453
+ 15458 5
= 555 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15457 15464
imp 15465 89
= 184 784
imp 15467 89
all 15468
imp 15469 89
* 1 784
+ 15471 17
= 500 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15470 15477
imp 15478 89
= 7 784
imp 15480 89
all 15481
imp 15482 89
+ 15471 5
= 500 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
* 253 500
s 15492
= 184 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 17
= 391 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
= 7 15493
imp 15507 89
all 15508
imp 15509 89
+ 15498 5
= 391 15511
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
imp 15510 15516
imp 15517 89
imp 15518 119
imp 15506 15519
s 4179
= 184 15521
imp 15522 89
all 15523
imp 15524 89
* 1 15521
+ 15526 17
= 506 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15525 15532
imp 15533 89
= 7 15521
imp 15535 89
all 15536
imp 15537 89
+ 15526 5
= 506 15539
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 15538 15544
imp 15545 89
imp 15546 119
imp 15534 15547
all 15548
* 276 506
s 15550
= 184 15551
imp 15552 89
all 15553
imp 15554 89
* 1 15551
+ 15556 17
= 555 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
= 7 15551
imp 15565 89
all 15566
imp 15567 89
+ 15556 5
= 555 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15568 15574
imp 15575 89
imp 15576 119
imp 15564 15577
all 15578
all 15579
= 1671 344
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 342 15585
imp 15586 89
= 1671 356
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 355 15592
imp 15593 89
imp 15594 119
imp 15587 15595
all 15596
all 15597
all 15598
spec 369 255 2588
spec 15599 142 15600
spec 15580 17 15601
spec 15549 1 15602
spec 15520 5 15603
= 444 142
imp 15605 89
all 15606
imp 15607 89
= 254 255
imp 15609 89
all 15610
imp 15611 89
imp 15466 15518
imp 15612 15613
imp 983 14699
all 15615
spec 15616 17 2588
spec 15614 1 15617
mp 15608 15618 2588
mp 15420 15619 2588
mp 15491 15604 15620
mp 15479 15621 2588
subst 15466 1 5 15622 2588
mp 15451 2588 15623
intro 15624
gen 15625
mp 15422 15439 15626
intro 15627
dne 15628
intro 15629
intro 15630
intro 15631
gen 15632
gen 15633
gen 15634
gen 15635
gen 15636
gen 15637
gen 15638
mp 1055 15405 15639
intro 15640
imp 772 731
imp 692 15642
all 15643
+ 255 17
+ 15645 1
= 15646 5
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15644 15651
imp 15652 89
imp 15653 89
imp 692 15654
imp 15655 89
imp 15656 89
all 15657
+ 4520 1
= 15659 5
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 734 15664
imp 15665 89
imp 15666 89
imp 692 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
spec 744 128 2588
spec 15672 5 15673
imp 1030 322
imp 554 15675
all 15676
all 15677
imp 15678 89
imp 637 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 998 951
imp 983 15688
all 15689
all 15690
imp 15691 89
all 15692
= 8 255
imp 15694 89
all 15695
imp 15696 89
imp 15697 731
imp 692 15698
all 15699
imp 1030 951
imp 554 15701
all 15702
all 15703
imp 15704 89
all 15705
imp 15706 89
imp 7812 15707
imp 15700 15708
imp 692 15709
= 13019 5
imp 15711 89
all 15712
imp 15713 89
imp 14698 951
imp 888 15715
all 15716
all 15717
imp 15718 89
all 15719
imp 15720 89
imp 15714 15721
imp 734 15722
imp 692 15723
all 15724
= 13074 5
imp 15726 89
all 15727
imp 15728 89
= 1831 896
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 894 15734
imp 15735 89
imp 15736 951
imp 888 15737
all 15738
all 15739
imp 15740 89
all 15741
imp 15742 89
imp 15729 15743
imp 734 15744
imp 692 15745
all 15746
all 15747
spec 964 142 2588
spec 15748 127 15749
spec 15725 17 15750
spec 15710 1 15751
mp 692 15752 2588
mp 15644 15753 2588
= 5264 15645
imp 15755 89
all 15756
imp 15757 89
= 5276 4520
imp 15759 89
all 15760
imp 15761 89
imp 15663 7812
imp 15762 15763
= 13019 17
imp 15765 89
all 15766
imp 15767 89
imp 123 15714
imp 15768 15769
all 15770
spec 140 142 2588
spec 15771 5335 15772
spec 15764 1 15773
= 5335 5335
spec 15756 5 2588
refl 5335
law 15777
mp 15775 15776 15778
intro 15779
mp 15758 15774 15780
mp 15650 15781 2588
mp 7989 15754 15782
imp 14698 322
imp 1830 15784
all 15785
all 15786
imp 15787 89
imp 2446 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
* 256 127
s 15797
= 254 15798
imp 15799 89
all 15800
imp 15801 89
* 1 15798
+ 15803 142
= 5 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15802 15809
imp 15810 89
= 142 14266
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 14264 15816
imp 15817 89
= 127 14266
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 14264 15823
imp 15824 89
imp 15818 15825
imp 554 15826
all 15827
all 15828
imp 15829 89
imp 15811 15830
imp 15831 89
imp 15832 89
all 15833
imp 15697 399
imp 692 15835
all 15836
imp 11640 606
imp 692 15838
all 15839
* 501 142
s 15841
= 184 15842
imp 15843 89
all 15844
imp 15845 89
* 1 15842
+ 15847 17
= 5 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15846 15853
imp 15854 89
= 255 896
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 894 15860
imp 15861 89
imp 15862 910
imp 1830 15863
all 15864
all 15865
imp 15866 89
imp 15855 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 727 15872
imp 15840 15873
imp 874 15874
imp 727 602
imp 692 15876
all 15877
= 5 15472
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15470 15883
imp 15884 89
= 500 991
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 989 15890
imp 15891 89
= 127 991
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 989 15897
imp 15898 89
imp 15892 15899
imp 888 15900
all 15901
all 15902
imp 15903 89
imp 15885 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 772 15909
imp 15878 15910
imp 768 15911
all 15912
spec 926 1 2588
spec 925 5 15914
spec 15913 127 15915
spec 15875 17 15916
mp 688 15917 2588
mp 15837 15918 2588
= 15659 17
imp 15920 89
all 15921
imp 15922 89
= 128 4520
imp 15924 89
all 15925
imp 15926 89
= 143 4523
imp 15928 89
all 15929
imp 15930 89
+ 4523 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
imp 15936 936
imp 15931 15937
spec 7992 15645 7993
spec 15938 5 15939
+ 17 255
= 15941 15645
spec 15925 255 2588
spec 3388 255 3389
mp 15942 15943 15944
intro 15945
mp 15927 15940 15946
mp 15923 15947 2588
mp 132 15919 15948
imp 14721 322
imp 2488 15950
all 15951
all 15952
imp 15953 89
imp 3464 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
spec 15960 1 2588
imp 1030 15825
imp 554 15964
all 15965
all 15966
imp 15967 89
imp 15811 15968
imp 15969 89
spec 15791 17 2588
mp 15811 2588 2588
= 255 14600
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 14598 15977
imp 15978 89
= 142 14600
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 14598 15984
imp 15985 89
imp 15979 15986
imp 11430 15987
= 255 991
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 989 15993
imp 15994 89
imp 15892 15995
imp 2488 15996
all 15997
spec 15998 5 2588
spec 15988 1 15999
mp 554 16000 2588
* 276 555
s 16002
= 7 16003
imp 16004 89
all 16005
imp 16006 89
* 1 16003
+ 16008 5
= 1671 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16007 16014
imp 16015 89
imp 16016 15979
imp 11430 16017
imp 14721 15892
imp 2488 16019
all 16020
spec 16021 5 2588
spec 16018 1 16022
mp 554 16023 2588
mp 1030 16024 2588
mp 15818 16001 16025
intro 16026
intro 16027
gen 16028
gen 16029
mp 15967 15972 16030
intro 16031
mp 15970 15971 16032
intro 16033
mp 15793 15963 16034
intro 16035
intro 16036
mp 15829 2588 2588
intro 16038
intro 16039
mp 15831 2588 16040
intro 16041
dne 16042
mp 15829 16037 16043
intro 16044
intro 15972
intro 16046
mp 15831 2588 16047
intro 16048
dne 16049
mp 15811 16045 16050
intro 16051
mp 15832 16052 2588
mp 15962 2588 16053
intro 16054
gen 16055
mp 15834 15949 16056
intro 16057
dne 16058
mp 15796 2588 16059
intro 16060
gen 16061
mp 15693 15783 16062
intro 16063
dne 16064
intro 16065
mp 15650 2588 2588
intro 16067
intro 16068
mp 15652 2588 16069
intro 16070
dne 16071
mp 15650 16066 16072
intro 16073
mp 15644 2588 2588
intro 16075
intro 16076
mp 15652 2588 16077
intro 16078
dne 16079
mp 15644 16074 16080
intro 16081
mp 15653 2588 2588
intro 16083
intro 16084
mp 15655 2588 16085
intro 16086
dne 16087
mp 15653 16082 16088
intro 16089
mp 692 2588 2588
intro 16091
intro 16092
mp 15655 2588 16093
intro 16094
dne 16095
mp 692 16090 16096
intro 16097
mp 15656 16098 2588
mp 15687 2588 16099
intro 16100
gen 16101
mp 15658 15674 16102
intro 16103
dne 16104
gen 16105
gen 16106
gen 16107
gen 16108
mp 1015 15641 16109
intro 16110
imp 998 15825
imp 1497 16112
all 16113
all 16114
imp 16115 89
all 16116
imp 16117 89
imp 727 16118
all 16119
spec 16119 5 2588
mp 10617 16121 10643
intro 16122
= 184 253
imp 16124 89
all 16125
imp 16126 89
imp 16127 16112
all 16128
all 16129
imp 16130 89
all 16131
imp 16132 89
imp 819 16133
imp 16119 16134
all 16135
= 2 17
imp 16137 89
all 16138
imp 16139 89
imp 390 952
all 16141
all 16142
imp 16143 89
all 16144
imp 16145 89
imp 16140 16146
ind 16119
= 0 315
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 313 16153
imp 16154 89
imp 14273 16155
imp 390 16156
all 16157
all 16158
spec 16144 0 2588
= 184 17
imp 16161 89
all 16162
imp 16163 89
spec 196 5 2588
= 444 0
imp 16166 89
all 16167
imp 16168 89
imp 112 7935
imp 16169 16170
= 254 17
imp 16172 89
all 16173
imp 16174 89
imp 123 11593
imp 16175 16176
all 16177
spec 140 6 2588
spec 16178 0 16179
spec 16171 5 16180
mp 390 16181 2588
spec 112 5 2588
mp 16140 16182 16183
mp 16164 16165 16184
intro 16185
dne 16186
intro 16187
intro 16188
gen 16189
gen 16190
mp 16159 16160 16191
intro 16192
intro 16193
mp 16147 16148 16194
mp 727 2588 2588
= 184 256
imp 16197 89
all 16198
imp 16199 89
imp 1030 910
imp 16200 16201
all 16202
all 16203
imp 16204 89
all 16205
imp 16206 89
imp 14607 89
all 16208
imp 998 89
all 16210
imp 16211 89
= 555 315
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 313 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
all 16222
spec 498 255 2588
spec 16223 142 16224
spec 16212 5 16225
imp 14698 15899
imp 505 16227
all 16228
all 16229
imp 16230 89
all 16231
imp 16232 89
= 184 4315
imp 16234 89
all 16235
imp 16236 89
* 1 4315
+ 16238 17
= 5 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16237 16244
imp 16245 89
imp 15995 15899
imp 983 16247
all 16248
all 16249
imp 16250 89
imp 16246 16251
imp 16252 89
imp 16253 89
all 16254
imp 15697 659
imp 692 16256
all 16257
* 256 500
s 16259
= 184 16260
imp 16261 89
all 16262
imp 16263 89
* 1 16260
+ 16265 17
= 5 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16264 16271
imp 16272 89
= 500 1023
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 1021 16278
imp 16279 89
= 127 1023
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
imp 1021 16285
imp 16286 89
imp 16280 16287
imp 554 16288
all 16289
all 16290
imp 16291 89
imp 16273 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 15697 16297
imp 16258 16298
imp 10793 16299
imp 727 395
imp 692 16301
all 16302
= 5 15444
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 15443 16308
imp 16309 89
= 391 14691
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 14689 16315
imp 16316 89
= 127 14691
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 14689 16322
imp 16323 89
imp 16317 16324
imp 888 16325
all 16326
all 16327
imp 16328 89
imp 16310 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 11640 16334
imp 16303 16335
imp 10822 16336
all 16337
= 506 896
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 894 16343
imp 16344 89
imp 16345 910
imp 888 16346
all 16347
all 16348
imp 16349 89
imp 884 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 727 16355
imp 877 16356
imp 874 16357
all 16358
all 16359
spec 926 5 2588
spec 16360 127 16361
spec 16338 17 16362
spec 16300 1 16363
mp 768 16364 2588
= 8 391
imp 16366 89
all 16367
imp 16368 89
imp 16369 659
imp 692 16370
spec 16371 1 2588
mp 692 16372 2588
= 143 500
imp 16374 89
all 16375
imp 16376 89
imp 7989 123
imp 10723 16378
spec 140 1 2588
spec 139 127 16380
spec 16379 255 16381
mp 772 16382 2588
mp 16377 16383 2588
mp 11640 16373 16384
intro 16385
intro 16386
gen 16387
mp 775 16365 16388
= 13019 142
imp 16390 89
all 16391
imp 16392 89
imp 15729 123
imp 14860 16394
spec 139 500 16380
spec 16395 127 16396
* 253 391
s 16398
= 7 16399
imp 16400 89
all 16401
imp 16402 89
* 1 16399
+ 16404 5
= 506 16405
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 16403 16410
imp 16411 89
= 8 506
imp 16413 89
all 16414
imp 16415 89
imp 16412 16416
= 8 555
imp 16418 89
all 16419
imp 16420 89
imp 1030 16421
all 16422
= 8 1671
imp 16424 89
all 16425
imp 16426 89
imp 15432 16427
all 16428
all 16429
spec 931 500 2588
spec 16430 255 16431
spec 16423 17 16432
spec 16417 1 16433
mp 14607 16434 2588
mp 16369 16397 16435
mp 16393 16436 2588
mp 772 16389 16437
imp 14721 16287
imp 1119 16439
all 16440
all 16441
imp 16442 89
all 16443
imp 16444 89
spec 16443 1 2588
= 5 255
imp 16447 89
= 444 391
imp 16449 89
all 16450
imp 16451 89
= 500 15569
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 15568 16457
imp 16458 89
= 142 15569
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 15568 16464
imp 16465 89
imp 16459 16466
imp 16452 16467
= 255 14691
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
imp 14689 16473
imp 16474 89
imp 16317 16475
imp 1830 16476
all 16477
spec 16478 5 2588
spec 16468 1 16479
mp 983 16480 2588
* 276 1671
s 16482
= 7 16483
imp 16484 89
all 16485
imp 16486 89
* 1 16483
+ 16488 5
= 1831 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16487 16494
imp 16495 89
imp 16496 16459
imp 16452 16497
imp 14745 16317
imp 1830 16499
all 16500
spec 16501 5 2588
spec 16498 1 16502
mp 983 16503 2588
mp 14698 16504 2588
mp 15995 16481 16505
intro 16506
spec 14862 255 14863
spec 14869 255 14870
mp 505 16509 2588
mp 10728 16508 16510
mp 16448 16511 2588
mp 983 16507 16512
mp 15899 2588 16513
intro 16514
* 6 506
s 16516
= 184 16517
imp 16518 89
all 16519
imp 16520 89
* 1 16517
+ 16522 17
= 142 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 16521 16528
imp 16529 89
subst 1242 5 255 2588 3184
* 501 555
s 16532
= 7 16533
imp 16534 89
all 16535
imp 16536 89
* 1 16533
+ 16538 5
= 1671 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
* 1115 506
s 16547
= 7 16548
imp 16549 89
all 16550
imp 16551 89
* 1 16548
+ 16553 5
= 142 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16552 16559
imp 16560 89
= 254 16533
imp 16562 89
all 16563
imp 16564 89
+ 16538 142
= 1671 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 16565 16571
imp 16572 89
* 1115 1671
s 16574
= 2434 16575
imp 16576 89
all 16577
imp 16578 89
* 1 16575
+ 16580 255
= 1831 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
imp 16579 16586
imp 16587 89
= 7 16575
imp 16589 89
all 16590
imp 16591 89
+ 16580 5
= 1831 16593
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 16592 16598
imp 16599 89
imp 16600 13382
imp 16588 16601
* 1934 1831
s 16603
= 184 16604
imp 16605 89
all 16606
imp 16607 89
* 1 16604
+ 16609 17
= 3538 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16608 16615
imp 16616 89
= 7 16604
imp 16618 89
all 16619
imp 16620 89
+ 16609 5
= 3538 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16621 16627
imp 16628 89
imp 16629 119
imp 16617 16630
all 16631
* 276 3538
s 16633
= 184 16634
imp 16635 89
all 16636
imp 16637 89
* 1 16634
+ 16639 17
= 3613 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16638 16645
imp 16646 89
= 7 16634
imp 16648 89
all 16649
imp 16650 89
+ 16639 5
= 3613 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 16651 16657
imp 16658 89
imp 16659 119
imp 16647 16660
all 16661
all 16662
= 6727 344
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 342 16668
imp 16669 89
= 6727 356
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 355 16675
imp 16676 89
imp 16677 119
imp 16670 16678
all 16679
all 16680
all 16681
spec 369 555 2588
spec 16682 506 16683
spec 16663 255 16684
spec 16632 127 16685
spec 16602 1 16686
mp 16573 16687 2588
mp 16546 16688 2588
subst 16561 127 1 16689 2588
intro 16690
* 6 1671
s 16692
= 184 16693
imp 16694 89
all 16695
imp 16696 89
* 1 16693
+ 16698 17
= 1831 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16697 16704
imp 16705 89
refl 255
law 16707
subst 2863 255 5 16531 16708
subst 16706 5 255 16709 2588
mp 16546 16691 16710
subst 16530 255 5 16531 16711
mp 15899 2588 16712
intro 16713
mp 16448 16515 16714
intro 16715
dne 16716
intro 16717
intro 16718
gen 16719
gen 16720
mp 16230 16446 16721
intro 16722
intro 16723
mp 16250 2588 2588
intro 16725
intro 16726
mp 16252 2588 16727
intro 16728
dne 16729
mp 16250 16724 16730
intro 16731
mp 16246 2588 2588
intro 16733
intro 16734
mp 16252 2588 16735
intro 16736
dne 16737
mp 16246 16732 16738
intro 16739
mp 16253 16740 2588
mp 16445 2588 16741
intro 16742
gen 16743
mp 16255 16438 16744
intro 16745
dne 16746
mp 16233 2588 16747
intro 16748
gen 16749
mp 16209 16226 16750
intro 16751
dne 16752
mp 16207 2588 16753
intro 16754
gen 16755
mp 16117 16196 16756
intro 16757
dne 16758
intro 16759
= 25 183
imp 16761 89
all 16762
imp 16763 89
imp 201 123
imp 16764 16765
spec 139 208 16380
spec 16766 17 16767
mp 117 16768 7944
mp 819 16769 2588
mp 727 16760 16770
intro 16771
intro 16772
gen 16773
mp 16136 16195 16774
mp 16120 16123 16775
intro 16776
intro 16777
intro 16778
gen 16779
gen 16780
gen 16781
gen 16782
mp 965 16111 16783
intro 16784
mp 319 2588 2588
intro 16786
intro 16787
mp 321 2588 16788
intro 16789
dne 16790
+ 5 314
= 16792 142
spec 10721 314 2588
* 5 338
+ 17 16795
= 16796 1
subst 2767 142 315 2588 3378
spec 3415 314 3416
subst 16797 315 142 16798 16799
mp 16793 16794 16800
intro 16801
mp 10723 2588 16802
intro 16803
gen 16804
mp 318 16791 16805
intro 16806
dne 16807
intro 16808
gen 16809
gen 16810
gen 16811
gen 16812
mp 932 16785 16813
intro 16814
s 11714
* 16816 1
* 4315 17
s 16818
= 16817 16819
imp 16820 89
all 16821
imp 16822 89
imp 1406 16823
all 16824
imp 16825 89
all 16826
imp 219 602
imp 692 16828
all 16829
* 6 500
s 16831
* 16832 1
* 14594 17
s 16834
= 16833 16835
imp 16836 89
all 16837
imp 16838 89
imp 819 16839
all 16840
imp 16841 89
all 16842
imp 16843 89
imp 16830 16844
imp 768 16845
spec 836 17 2588
spec 16846 5 16847
mp 874 16848 2588
mp 877 16849 2588
= 444 4315
imp 16851 89
all 16852
imp 16853 89
+ 16238 127
= 5 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16854 16860
imp 16861 89
imp 998 15899
imp 983 16863
all 16864
all 16865
imp 16866 89
imp 16862 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
* 338 5
s 16873
* 337 255
+ 16875 17
* 16874 16876
+ 255 16877
= 16878 344
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 342 16883
imp 16884 89
* 16260 127
s 16886
* 16259 391
+ 16888 142
* 16887 16889
+ 391 16890
= 16891 896
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 894 16896
imp 16897 89
imp 903 16898
imp 888 16899
all 16900
all 16901
imp 16902 89
imp 16885 16903
imp 16904 89
s 323
* 308 142
+ 16907 5
* 16906 16908
+ 142 16909
spec 16870 16910 2588
= 25 337
imp 16912 89
all 16913
imp 16914 89
imp 136 14868
spec 190 5 2588
spec 16916 308 16917
= 143 337
imp 16919 89
all 16920
imp 16921 89
imp 7989 136
imp 11632 16923
= 143 17
imp 16925 89
all 16926
imp 16927 89
imp 123 936
imp 16928 16929
all 16930
spec 140 5 2588
spec 16931 127 16932
spec 16924 308 16933
mp 10637 16934 2588
+ 14469 1
= 16936 337
imp 16937 89
all 16938
imp 16939 89
= 143 14469
imp 16941 89
all 16942
imp 16943 89
* 51 255
= 5264 16945
imp 16946 89
all 16947
imp 16948 89
+ 16945 1
= 16950 5
imp 16951 89
all 16952
imp 16953 89
imp 16954 7989
imp 16949 16955
= 5276 17
imp 16957 89
all 16958
imp 16959 89
imp 123 7812
imp 16960 16961
all 16962
spec 140 127 2588
spec 16963 3393 16964
spec 16956 308 16965
= 127 3393
spec 13383 3393 13384
= 1 14469
spec 56 127 2588
refl 3393
law 16971
subst 16969 3393 127 16970 16972
mp 16967 16968 16973
mp 16944 16966 16974
= 143 142
imp 16976 89
all 16977
imp 16978 89
= 16950 261
imp 16980 89
all 16981
imp 16982 89
imp 7989 16983
imp 11589 16984
= 371 256
imp 16986 89
all 16987
imp 16988 89
+ 3391 1
= 16990 572
imp 16991 89
all 16992
imp 16993 89
imp 123 16994
imp 16989 16995
all 16996
= 16990 163
imp 16998 89
all 16999
imp 17000 89
imp 123 17001
imp 874 17002
all 17003
all 17004
spec 172 51 2588
spec 17005 183 17006
spec 16997 127 17007
spec 16985 127 17008
spec 475 17 2588
mp 11585 17009 17010
spec 107 127 2588
mp 16979 17011 17012
mp 16940 16975 17013
mp 16922 16935 17014
mp 16915 16918 17015
mp 342 2588 17016
* 1 16908
+ 17018 142
* 17019 309
+ 17020 5
= 16910 17021
spec 16880 17019 2588
s 851
* 17024 16876
+ 255 17025
* 1 16876
+ 17027 255
* 17028 338
+ 17029 17
= 17026 17030
* 4315 1
s 17032
* 4314 500
+ 17034 5
* 17033 17035
+ 500 17036
* 1 17035
+ 17038 500
* 17039 4315
+ 17040 5
= 17037 17041
all 17042
* 16260 1
s 17044
* 16259 17
+ 17046 5
* 17045 17047
+ 17 17048
* 1 17047
+ 17050 17
* 17051 16260
+ 17052 5
= 17049 17053
all 17054
all 17055
spec 849 308 2588
spec 17056 142 17057
spec 17043 5 17058
spec 17031 1 17059
mp 17022 17023 17060
intro 17061
mp 16882 17017 17062
intro 17063
mp 16885 2588 17064
* 890 1
= 17066 16890
imp 17067 89
all 17068
imp 17069 89
* 15407 1
= 17071 5
imp 17072 89
all 17073
imp 17074 89
+ 506 5
= 17076 15444
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 15443 17081
imp 17082 89
imp 17075 17083
imp 15451 17084
+ 17034 127
* 16819 17086
= 184 15453
imp 17088 89
all 17089
imp 17090 89
+ 15458 17
= 555 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
imp 17091 17097
imp 17098 89
* 15453 1
= 17100 5
imp 17101 89
all 17102
imp 17103 89
+ 555 5
= 17105 17092
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 17091 17110
imp 17111 89
imp 17104 17112
imp 17099 17113
all 17114
= 184 16003
imp 17116 89
all 17117
imp 17118 89
+ 16008 17
= 1671 17120
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17119 17125
imp 17126 89
* 16003 1
= 17128 5
imp 17129 89
all 17130
imp 17131 89
+ 1671 5
= 17133 17120
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 17119 17138
imp 17139 89
imp 17132 17140
imp 17127 17141
all 17142
all 17143
= 1831 344
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 342 17149
imp 17150 89
+ 1831 5
= 17152 344
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 342 17157
imp 17158 89
imp 855 17159
imp 17151 17160
all 17161
all 17162
all 17163
spec 869 500 2588
spec 17164 255 17165
spec 17144 5 17166
spec 17115 1 17167
spec 17085 17087 17168
mp 903 17169 2588
= 17066 16887
imp 17171 89
all 17172
imp 17173 89
* 501 391
s 17175
* 17176 142
s 17177
= 17071 17178
imp 17179 89
all 17180
imp 17181 89
* 17178 5
= 17071 17183
imp 17184 89
all 17185
imp 17186 89
imp 17182 17187
= 17100 17
imp 17189 89
all 17190
imp 17191 89
= 17100 69
imp 17193 89
all 17194
imp 17195 89
imp 17192 17196
all 17197
spec 712 16816 2588
spec 17198 16819 17199
spec 17188 17086 17200
* 6 391
s 17202
* 17203 1
= 17204 17178
imp 17205 89
all 17206
imp 17207 89
imp 6609 17208
spec 17209 5 2588
mp 888 17210 2588
mp 17174 17201 17211
mp 17070 17170 17212
intro 17213
intro 17214
gen 17215
gen 17216
mp 16902 17065 17217
intro 17218
mp 16905 16911 17219
intro 17220
mp 16872 2588 17221
intro 17222
gen 17223
mp 16827 16850 17224
intro 17225
dne 17226
intro 17227
intro 17228
intro 17229
gen 17230
gen 17231
gen 17232
gen 17233
mp 927 16815 17234
intro 17235
mp 342 2588 2588
intro 17237
intro 17238
mp 350 2588 17239
intro 17240
dne 17241
mp 342 2588 17242
mp 348 2588 2588
intro 17244
intro 17245
mp 350 2588 17246
intro 17247
dne 17248
+ 500 17
= 17250 16855
imp 17251 89
all 17252
imp 17253 89
= 17032 17
imp 17255 89
all 17256
+ 16265 142
= 4978 17258
imp 17259 89
all 17260
imp 17261 89
* 8 4315
+ 17263 127
= 17250 17264
spec 17260 8 2588
* 18 16260
+ 17267 142
= 3387 17268
* 5 4315
+ 17270 127
subst 3487 500 17271 2588 9253
* 17 16260
+ 17273 142
+ 17274 1
= 17275 17268
* 16260 5
= 1 17277
refl 17032
law 17279
subst 17278 17032 17 2588 17280
subst 1222 17 17032 17281 6127
+ 17274 17277
= 17283 1
* 1 3296
* 5 3296
* 5 255
+ 17287 127
+ 17286 17288
+ 5 17289
+ 10417 17290
+ 17285 17291
+ 1 17292
= 1 17268
= 17268 1
+ 17286 17287
+ 5 17296
+ 10417 17297
+ 17285 17298
+ 1 17299
+ 17300 127
* 5 8446
* 17 8446
+ 17303 12413
+ 17 17304
+ 12545 17305
+ 17302 17306
+ 5 17307
+ 17308 142
= 17309 1
+ 17299 127
+ 1 17311
+ 17307 142
+ 5 17313
= 17314 8
= 17313 1
+ 17298 127
+ 17285 17317
+ 17306 142
+ 17302 17319
+ 17302 1
= 17320 17321
= 17319 1
+ 17297 127
+ 10417 17324
+ 17305 142
+ 12545 17326
+ 12545 1
= 17327 17328
= 17326 1
+ 17296 127
+ 5 17331
+ 17304 142
+ 17 17333
= 17334 25
+ 17304 1
+ 12413 1
+ 17303 17337
= 17336 17338
* 500 391
* 127 17340
+ 17341 5
+ 17342 1
+ 17341 8
= 17343 17344
all 17345
spec 23 17286 2588
spec 17346 17287 17347
spec 17339 127 17348
refl 17332
law 17350
subst 17335 17331 17289 17349 17351
+ 17305 1
+ 17 17336
= 17353 17354
= 174 6279
all 17356
spec 23 5 2588
spec 17357 17296 17358
spec 17355 127 17359
subst 17330 17332 17290 17352 17360
refl 17325
law 17362
subst 17329 17324 17290 17361 17363
+ 17306 1
+ 12545 17353
= 17365 17366
+ 12547 5
+ 17368 1
+ 12547 8
= 17369 17370
all 17371
spec 23 10417 2588
spec 17372 17297 17373
spec 17367 127 17374
subst 17323 17325 17291 17364 17375
refl 17318
law 17377
subst 17322 17317 17291 17376 17378
+ 17307 1
+ 17302 17365
= 17380 17381
* 17 17340
+ 17383 5
+ 17384 1
+ 17383 8
= 17385 17386
all 17387
spec 23 17285 2588
spec 17388 17298 17389
spec 17382 127 17390
subst 17316 17318 17292 17379 17391
refl 17312
law 17393
subst 17315 17311 17292 17392 17394
+ 17308 1
+ 5 17380
= 17396 17397
spec 22 17299 5623
spec 17398 127 17399
subst 17310 17312 17293 17395 17400
= 17268 5579
= 17267 1
+ 3296 255
+ 51 17404
* 13 17405
+ 8446 500
+ 51 17407
* 3793 17408
= 17409 1
+ 17285 10417
+ 1 17411
+ 17412 17297
+ 17302 12545
+ 5 17414
+ 17415 17305
= 17416 1
+ 17411 17297
+ 1 17418
+ 17414 17305
+ 5 17420
= 17421 8
+ 17414 1
+ 17302 17328
= 17423 17424
spec 17388 10417 17389
spec 17425 17297 17426
refl 17419
law 17428
subst 17422 17418 17299 17427 17429
+ 17415 1
+ 5 17423
= 17431 17432
spec 22 17411 5623
spec 17433 17297 17434
subst 17417 17419 17300 17430 17435
* 1 17405
* 5 17405
+ 17437 17438
* 5 17408
* 17 17408
+ 17440 17441
= 17442 1
+ 17412 17438
+ 17415 17441
= 17445 17431
= 17441 1
* 5 17404
+ 6312 17448
* 17 17407
+ 2624 17450
= 17451 1
+ 5 17448
+ 17 17450
= 17454 25
+ 8446 1
* 17 17456
+ 17303 70
= 17457 17458
* 127 8
+ 163 701
= 17460 17461
all 17462
spec 74 5 2588
spec 17463 3296 17464
spec 17459 255 17465
refl 17453
law 17467
subst 17455 17448 17296 17466 17468
+ 1 17450
= 17451 17470
spec 53 5 2588
refl 17449
law 17473
subst 17471 6312 5 17472 17474
subst 17452 17453 17297 17469 17475
* 17 371
+ 2624 70
= 17477 17478
spec 17463 51 17464
spec 17479 17404 17480
subst 17447 17449 17297 17476 17481
refl 17444
law 17483
subst 17446 17438 17297 17482 17484
+ 1 17441
= 17442 17486
= 17440 1
* 1 17404
+ 52 17489
* 5 17407
+ 6312 17491
= 17492 1
+ 1 17489
+ 5 17491
= 17495 8
* 5 17456
+ 17302 59
= 17497 17498
spec 73 3296 6321
spec 17499 255 17500
refl 17494
law 17502
subst 17496 17489 17411 17501 17503
+ 1 17491
= 17492 17505
refl 17490
law 17507
subst 17506 52 1 2677 17508
subst 17493 17494 17412 17504 17509
spec 6320 17404 6322
subst 17488 17490 17412 17510 17511
refl 17439
law 17513
subst 17487 17437 17412 17512 17514
subst 17443 17444 17413 17485 17515
* 3793 1
+ 59 70
= 17517 17518
spec 80 1 2588
spec 79 5 17520
spec 17519 17405 17521
subst 17410 17439 17413 17516 17522
subst 17410 17413 17300 17436 17523
* 13 4315
* 3793 16260
= 17526 17517
= 16260 1
+ 17404 51
+ 17407 51
= 17530 1
+ 51 255
+ 3296 17532
+ 8446 371
+ 51 17456
= 17534 17535
+ 17340 8
+ 17340 1
+ 5 17538
= 17537 17539
all 17540
spec 34 3296 2588
spec 17541 51 17542
spec 17536 255 17543
+ 3296 5325
+ 500 51
+ 8446 17546
= 17547 17456
spec 12891 51 12892
refl 17545
law 17550
subst 17548 5325 17532 17549 17551
+ 17407 1
+ 8446 5276
= 17553 17554
+ 17340 5
+ 17556 1
= 17557 17537
all 17558
spec 23 3296 2588
spec 17559 255 17560
spec 17555 51 17561
subst 17531 17545 17533 17552 17562
subst 17531 17533 17405 17544 17563
s 17404
= 1 17530
+ 17404 0
s 17567
+ 17407 0
s 17569
= 17570 208
add0 17404
law 17572
refl 17568
law 17574
subst 17571 17567 17404 17573 17575
addS 17404 0
law 17577
subst 17531 17568 17565 17576 17578
refl 17529
law 17580
subst 17566 17529 17565 17579 17581
= 16260 208
= 16259 1
* 5311 255
* 17532 500
= 17586 1
+ 255 3296
spec 12891 3296 12892
+ 16945 3296
* 51 500
+ 17591 8446
+ 1 8446
= 17592 17593
spec 56 255 2588
refl 17590
law 17596
subst 17594 16945 255 17595 17597
* 17532 1
+ 55 1311
= 17599 17600
spec 3407 142 3408
spec 17601 255 17602
subst 17587 17590 17588 17598 17603
subst 17587 17588 17404 17589 17604
= 16259 12434
= 256 1
= 1 5325
= 5325 1
+ 142 0
s 17610
= 4689 208
add0 142
law 17613
refl 17611
law 17615
subst 17612 17610 142 17614 17616
addS 142 0
law 17618
subst 17609 17611 253 17617 17619
refl 5323
law 17621
subst 17608 5323 253 17620 17622
subst 17607 5323 5311 5328 17623
refl 4314
law 17625
subst 17606 253 5311 17624 17626
subst 17584 17585 17404 17605 17627
refl 4315
law 17629
subst 17583 4314 17404 17628 17630
subst 17528 17565 17529 17582 17631
subst 17528 17529 17405 17564 17632
refl 17525
law 17634
subst 17527 4315 17405 17633 17635
= 17267 16265
refl 17263
law 17638
subst 17637 8 13 6419 17639
subst 17403 17525 17406 17636 17640
subst 17403 17406 17300 17524 17641
refl 17264
law 17643
subst 17402 17263 17300 17642 17644
subst 17295 17301 17293 17401 17645
subst 17294 17264 17293 17646 17644
+ 17290 17412
+ 12413 142
+ 17303 17649
+ 17 17650
+ 17651 17415
= 17652 1
+ 10417 17289
+ 17285 17654
+ 1 17655
+ 5 17656
+ 12545 17650
+ 17302 17658
+ 5 17659
+ 17 17660
= 17661 1
+ 5 17655
+ 1 17663
+ 17 17659
+ 5 17665
= 17666 8
= 17665 1
+ 5 17654
+ 17285 17669
+ 17 17658
+ 17302 17671
= 17672 17321
+ 17 17328
+ 12545 25
= 17674 17675
spec 6282 10417 6283
spec 17676 17289 17677
refl 17670
law 17679
subst 17673 17669 17291 17678 17680
+ 17 17321
+ 17302 25
= 17682 17683
spec 6282 17285 6283
spec 17684 17654 17685
subst 17668 17670 17292 17681 17686
refl 17664
law 17688
subst 17667 17663 17292 17687 17689
spec 32 17655 6284
subst 17662 17664 17293 17690 17691
+ 17289 17412
+ 5 17693
+ 17650 17415
+ 17 17695
= 17696 25
= 17695 1
+ 10417 17288
+ 17285 17699
+ 1 17700
+ 17286 17701
+ 12545 17649
+ 17302 17703
+ 5 17704
+ 17303 17705
= 17706 1
+ 17286 17700
+ 1 17708
+ 17303 17704
+ 5 17710
= 17711 8
= 17710 1
+ 17286 17699
+ 17285 17714
+ 17303 17703
+ 17302 17716
= 17717 17321
+ 17303 17328
+ 17303 1
+ 12545 17720
= 17719 17721
+ 17341 1
+ 5 17723
= 17344 17724
all 17725
spec 34 17286 2588
spec 17726 10417 17727
spec 17722 17288 17728
refl 17715
law 17730
subst 17718 17714 17654 17729 17731
+ 17303 17321
+ 17302 17720
= 17733 17734
spec 17726 17285 17727
spec 17735 17699 17736
subst 17713 17715 17655 17732 17737
refl 17709
law 17739
subst 17712 17708 17655 17738 17740
+ 17303 8
+ 5 17720
= 17742 17743
spec 17726 1 17727
spec 17744 17700 17745
subst 17707 17709 17656 17741 17746
+ 17288 17412
+ 17286 17748
+ 17649 17415
+ 17303 17750
= 17751 17720
= 17750 1
+ 10417 127
+ 17285 17754
+ 1 17755
+ 17287 17756
+ 12545 142
+ 17302 17758
+ 5 17759
+ 12413 17760
= 17761 1
+ 17287 17755
+ 1 17763
+ 12413 17759
+ 5 17765
= 17766 8
= 17765 1
+ 17287 17754
+ 17285 17769
+ 12413 17758
+ 17302 17771
= 17772 17321
+ 12413 17328
+ 12545 17337
= 17774 17775
+ 4133 8
+ 4133 1
+ 5 17778
= 17777 17779
all 17780
spec 34 17287 2588
spec 17781 10417 17782
spec 17776 127 17783
refl 17770
law 17785
subst 17773 17769 17699 17784 17786
+ 12413 17321
+ 17302 17337
= 17788 17789
spec 17781 17285 17782
spec 17790 17754 17791
subst 17768 17770 17700 17787 17792
refl 17764
law 17794
subst 17767 17763 17700 17793 17795
+ 12413 8
+ 5 17337
= 17797 17798
spec 17781 1 17782
spec 17799 17755 17800
subst 17762 17764 17701 17796 17801
+ 127 17412
+ 17287 17803
+ 142 17415
+ 12413 17805
= 17806 17337
= 17805 1
+ 127 17411
+ 1 17809
+ 142 17414
+ 5 17811
= 17812 8
= 17811 1
+ 127 10417
+ 17285 17815
+ 142 12545
+ 17302 17817
= 17818 17321
spec 5580 10417 5581
refl 17816
law 17821
subst 17819 17815 17754 17820 17822
+ 142 17321
+ 17302 143
= 17824 17825
spec 5592 17285 5593
spec 17826 10417 17827
subst 17814 17816 17755 17823 17828
refl 17810
law 17830
subst 17813 17809 17755 17829 17831
spec 5592 1 5593
spec 5318 17411 17833
subst 17808 17810 17756 17832 17834
refl 17804
law 17836
subst 17807 17803 17756 17835 17837
+ 17649 1
+ 12413 143
= 17839 17840
+ 4133 5
+ 17842 1
= 17843 17777
all 17844
spec 23 17287 2588
spec 17845 127 17846
spec 17841 17412 17847
subst 17753 17804 17757 17838 17848
subst 17753 17757 17701 17802 17849
refl 17749
law 17851
subst 17752 17748 17701 17850 17852
+ 17650 1
+ 17303 17839
= 17854 17855
spec 17346 17288 17347
spec 17856 17412 17857
subst 17698 17749 17702 17853 17858
subst 17698 17702 17656 17747 17859
refl 17694
law 17861
subst 17697 17693 17656 17860 17862
+ 17651 1
+ 17 17854
= 17864 17865
spec 17357 17289 17358
spec 17866 17412 17867
subst 17653 17694 17657 17863 17868
subst 17653 17657 17293 17692 17869
+ 17290 17032
+ 17651 17277
= 17872 17864
= 17277 1
* 17405 1
* 17408 5
= 17876 1
* 17404 1
+ 55 17878
* 17407 5
+ 372 17880
= 17881 1
+ 1 17878
+ 5 17880
= 17884 8
= 17880 1
+ 10466 1311
* 8446 5
+ 17888 3584
= 17889 1
+ 17285 1311
+ 17302 3584
= 17892 17321
= 2870 12434
spec 66 255 2588
spec 17894 1 17895
refl 17891
law 17897
subst 17893 1311 10417 17896 17898
= 17889 13533
= 17888 1
* 142 10417
* 255 12545
= 17903 1
* 7428 255
* 17287 1
* 5 1311
= 17906 17907
spec 85 142 10536
spec 17908 255 17909
* 1344 255
* 1309 500
= 17912 12434
spec 10418 1 10419
refl 17911
law 17915
subst 17913 1344 7428 17914 17916
= 1 17912
spec 13914 1 13915
spec 10451 255 17919
subst 17918 17911 17902 17920 17916
subst 17904 17911 17905 17917 17921
subst 17904 17905 17285 17910 17922
* 255 3584
= 17924 1311
refl 10467
law 17926
subst 17925 1311 10417 17896 17927
* 8446 1
* 255 2870
= 17929 17930
spec 13914 255 13915
spec 17931 1 17932
subst 17901 10467 17902 17928 17933
subst 17901 17902 17285 17923 17934
refl 17887
law 17936
subst 17900 10466 17285 17935 17937
subst 17890 17891 17411 17899 17938
* 17407 1
+ 17929 2870
= 17940 17941
* 17556 1
* 17340 1
+ 17944 59
= 17943 17945
all 17946
spec 80 3296 2588
spec 17947 255 17948
spec 17942 1 17949
subst 17886 17887 17411 17939 17950
refl 17883
law 17952
subst 17885 17878 17411 17951 17953
+ 1 17880
= 17881 17955
spec 56 1 2588
refl 17879
law 17958
subst 17956 55 1 17957 17959
subst 17882 17883 17412 17954 17960
* 17408 1
+ 55 17940
= 17962 17963
spec 3407 17404 3408
spec 17964 1 17965
subst 17877 17879 17412 17961 17966
= 17277 64
subst 17968 4315 17405 17633 17280
subst 17874 17875 17412 17967 17969
refl 17871
law 17971
subst 17873 17032 17412 17970 17972
+ 1 17277
= 17283 17974
= 17274 1
= 17274 5579
= 17273 1
= 17273 70
refl 17270
law 17980
subst 17979 4315 17405 17633 17981
subst 17978 17438 17297 17482 17982
refl 17271
law 17984
subst 17977 17270 17297 17983 17985
subst 17976 17324 17290 17361 17986
+ 17271 17032
refl 17988
law 17989
subst 17975 17271 17290 17987 17990
subst 17284 17871 17648 17973 17991
subst 17284 17648 17293 17870 17992
subst 17284 17293 17264 17647 17993
subst 17276 17032 17 17282 17994
subst 17269 17271 500 17272 17995
mp 17265 17266 17996
intro 17997
mp 17262 2588 17998
intro 17999
gen 18000
mp 17257 2588 18001
intro 18002
dne 18003
mp 17254 2588 18004
intro 18005
gen 18006
mp 347 17249 18007
intro 18008
dne 18009
mp 860 17243 18010
intro 18011
intro 18012
intro 18013
gen 18014
gen 18015
gen 18016
gen 18017
gen 18018
mp 870 17236 18019
intro 18020
* 966 1439
+ 127 18022
= 18023 1
* 1 4344
* 127 127
* 17 18026
* 1 18027
+ 17 1575
+ 5 18029
+ 18028 18030
+ 10519 18031
+ 18025 18032
+ 64 18033
* 5 1439
+ 18035 127
* 18036 253
+ 18037 17
= 1 18038
= 18038 1
+ 18028 18029
+ 10519 18041
+ 18025 18042
+ 64 18043
+ 18044 5
* 5 1570
* 142 142
* 127 18047
* 5 18048
+ 127 2231
+ 18049 18050
+ 10422 18051
+ 18046 18052
+ 3358 18053
+ 18054 17
= 18055 1
+ 18043 5
+ 64 18057
+ 18053 17
+ 3358 18059
= 18060 6393
= 18059 1
+ 18042 5
+ 18025 18063
+ 18052 17
+ 18046 18065
+ 18046 1
= 18066 18067
= 18065 1
+ 18041 5
+ 10519 18070
+ 18051 17
+ 10422 18072
+ 10422 1
= 18073 18074
= 18072 1
+ 18029 5
+ 18028 18077
+ 18050 17
+ 18049 18079
+ 18049 1
= 18080 18081
= 18079 1
+ 5 1575
+ 17 18084
+ 127 25
+ 17 128
= 18086 18087
spec 5319 5 5320
spec 18088 1575 18089
+ 17 6434
+ 2231 17
+ 127 18092
= 18093 128
+ 2231 1
+ 1 2231
= 18095 18096
spec 15 1575 2588
spec 18097 5 18098
refl 18091
law 18100
subst 18094 6434 18084 18099 18101
+ 18050 1
+ 127 18095
= 18103 18104
spec 5338 1575 5339
spec 18105 5 18106
subst 18083 18091 18085 18102 18107
subst 18083 18085 18030 18090 18108
refl 18078
law 18110
subst 18082 18077 18030 18109 18111
+ 18051 1
+ 18049 18103
= 18113 18114
* 255 255
* 142 18116
* 17 18117
+ 18118 5
+ 18119 1
+ 18118 8
= 18120 18121
all 18122
spec 23 18028 2588
spec 18123 18029 18124
spec 18115 5 18125
subst 18076 18078 18031 18112 18126
refl 18071
law 18128
subst 18075 18070 18031 18127 18129
+ 18052 1
+ 10422 18113
= 18131 18132
* 17 3296
+ 18134 5
+ 18135 1
+ 18134 8
= 18136 18137
all 18138
spec 23 10519 2588
spec 18139 18041 18140
spec 18133 5 18141
subst 18069 18071 18032 18130 18142
refl 18064
law 18144
subst 18068 18063 18032 18143 18145
+ 18053 1
+ 18046 18131
= 18147 18148
* 17 2234
+ 18150 5
+ 18151 1
+ 18150 8
= 18152 18153
all 18154
spec 23 18025 2588
spec 18155 18042 18156
spec 18149 5 18157
subst 18062 18064 18033 18146 18158
refl 18058
law 18160
subst 18061 18057 18033 18159 18161
+ 18054 1
+ 3358 18147
= 18163 18164
spec 6437 18043 6438
spec 18165 5 18166
subst 18056 18058 18034 18162 18167
= 18038 42
= 18037 1
+ 10519 17
+ 64 18171
* 18172 5258
+ 10422 127
+ 3358 18174
* 18175 5311
= 18176 1
+ 64 18025
+ 18178 18042
+ 3358 18046
+ 18180 1
+ 3358 18067
= 18181 18182
spec 6437 18025 6438
spec 18183 18042 18184
* 64 5258
* 18171 5258
+ 18186 18187
* 3358 5311
* 18174 5311
+ 18189 18190
= 18191 1
+ 18178 18187
+ 18180 18190
= 18194 18181
= 18190 1
+ 10519 18028
+ 18197 18029
+ 10422 18049
+ 18199 1
+ 10422 18081
= 18200 18201
spec 18139 18028 18140
spec 18202 18029 18203
* 10519 5258
* 17 5258
+ 18205 18206
* 10422 5311
* 127 5311
+ 18208 18209
= 18210 1
+ 18197 18206
+ 18199 18209
= 18213 18200
= 18209 1
+ 2624 1575
+ 2732 2231
= 18217 18096
refl 18216
law 18219
subst 18218 2624 17 2625 18220
* 127 371
+ 2732 701
= 18222 18223
= 5829 5834
all 18225
spec 74 17 2588
spec 18226 51 18227
spec 18224 127 18228
subst 18215 18216 18029 18221 18229
refl 18212
law 18231
subst 18214 18206 18029 18230 18232
+ 1 18209
= 18210 18234
= 18208 1
* 10519 51
* 10519 127
+ 18237 18238
* 10422 51
* 10422 142
+ 18240 18241
= 18242 1
+ 10519 18238
+ 10422 18241
= 18245 18074
= 18241 1
* 1575 127
* 1 18248
* 2231 142
* 5 18250
= 18251 59
spec 10588 127 10589
refl 18249
law 18254
subst 18252 18248 18027 18253 18255
* 10422 1
* 5 10586
= 18257 18258
spec 85 1575 10536
spec 18259 127 18260
subst 18247 18249 18028 18256 18261
refl 18244
law 18263
subst 18246 18238 18028 18262 18264
+ 1 18241
= 18242 18266
spec 53 10519 2588
refl 18239
law 18269
subst 18267 18237 10519 18268 18270
subst 18243 18244 18197 18265 18271
* 10422 371
+ 18240 18257
= 18273 18274
* 18134 8
* 18134 5
* 18134 1
+ 18277 18278
= 18276 18279
all 18280
spec 74 10519 2588
spec 18281 51 18282
spec 18275 127 18283
subst 18236 18239 18197 18272 18284
refl 18207
law 18286
subst 18235 18205 18197 18285 18287
subst 18211 18212 18198 18233 18288
* 18174 1
+ 18257 701
= 18290 18291
* 18135 1
+ 18278 59
= 18293 18294
all 18295
spec 80 10519 2588
spec 18296 17 18297
spec 18292 5258 18298
subst 18196 18207 18198 18289 18299
subst 18196 18198 18042 18204 18300
refl 18193
law 18302
subst 18195 18187 18042 18301 18303
+ 1 18190
= 18191 18305
= 18189 1
* 64 51
* 64 127
+ 18308 18309
* 3358 51
* 3358 142
+ 18311 18312
= 18313 1
+ 64 18309
+ 3358 18312
= 18316 6393
* 3358 1
* 5 70
= 18318 18319
spec 85 5 10536
spec 18320 127 18321
refl 18315
law 18323
subst 18317 18309 18025 18322 18324
+ 1 18312
= 18313 18326
spec 53 64 2588
refl 18310
law 18329
subst 18327 18308 64 18328 18330
subst 18314 18315 18178 18325 18331
* 3358 371
+ 18311 18318
= 18333 18334
* 1575 8
* 1575 5
+ 18337 10558
= 18336 18338
all 18339
spec 74 64 2588
spec 18340 51 18341
spec 18335 127 18342
subst 18307 18310 18178 18332 18343
refl 18188
law 18345
subst 18306 18186 18178 18344 18346
subst 18192 18193 18179 18304 18347
* 18175 1
+ 18318 18290
= 18349 18350
* 6434 1
+ 10558 59
= 18352 18353
all 18354
spec 80 64 2588
spec 18355 18171 18356
spec 18351 5258 18357
subst 18177 18188 18179 18348 18358
subst 18177 18179 18044 18185 18359
* 18172 276
* 18175 253
= 18362 18349
= 253 1
= 1 5323
= 5323 1
= 17611 208
refl 5290
law 18368
subst 18367 4868 127 11137 18369
addS 127 0
law 18371
subst 18366 5290 276 18370 18372
refl 5287
law 18374
subst 18365 5287 276 18373 18375
subst 18364 5287 5258 5617 18376
refl 18361
law 18378
subst 18363 276 5258 18377 18379
* 1 253
= 18037 18381
= 18036 1
+ 64 10519
+ 18384 17
+ 3358 10422
+ 18386 1
+ 3358 18074
= 18387 18388
spec 6437 10519 6438
spec 18389 17 18390
= 18036 3387
= 18035 1
* 1 18084
* 5 25
+ 3358 59
= 18395 18396
spec 73 5 6321
spec 18397 1575 18398
= 18035 59
= 1439 1
= 1439 42
refl 839
law 18403
subst 18402 757 1575 10528 18404
subst 18401 6434 18084 18099 18405
refl 842
law 18407
subst 18400 839 18084 18406 18408
subst 18393 18394 18384 18399 18409
refl 843
law 18411
subst 18392 842 18384 18410 18412
subst 18383 18385 18172 18391 18413
refl 844
law 18415
subst 18382 843 18172 18414 18416
subst 18170 18361 18173 18380 18417
subst 18170 18173 18044 18360 18418
refl 845
law 18420
subst 18169 844 18044 18419 18421
subst 18040 18045 18034 18168 18422
subst 18039 845 18034 18423 18421
+ 18028 18084
+ 10519 18425
+ 18025 18426
+ 64 18427
+ 17 18428
+ 17 2231
+ 18049 18430
+ 10422 18431
+ 18046 18432
+ 3358 18433
+ 127 18434
= 18435 1
+ 17 18427
+ 64 18437
+ 127 18433
+ 3358 18439
= 18440 6393
= 18439 1
+ 17 18426
+ 18025 18443
+ 127 18432
+ 18046 18445
= 18446 18067
= 18445 1
+ 17 18425
+ 10519 18449
+ 127 18431
+ 10422 18451
= 18452 18074
= 18451 1
+ 18028 18085
+ 127 18430
+ 18049 18456
= 18457 18081
refl 18455
law 18459
subst 18458 18085 18030 18090 18460
+ 127 18081
+ 18049 128
= 18462 18463
spec 5319 18028 5320
spec 18464 18084 18465
subst 18454 18455 18031 18461 18466
refl 18450
law 18468
subst 18453 18449 18031 18467 18469
+ 127 18074
+ 10422 128
= 18471 18472
spec 5319 10519 5320
spec 18473 18425 18474
subst 18448 18450 18032 18470 18475
refl 18444
law 18477
subst 18447 18443 18032 18476 18478
+ 127 18067
+ 18046 128
= 18480 18481
spec 5319 18025 5320
spec 18482 18426 18483
subst 18442 18444 18033 18479 18484
refl 18438
law 18486
subst 18441 18437 18033 18485 18487
+ 127 6393
+ 3358 128
= 18489 18490
spec 5319 64 5320
spec 18491 18427 18492
subst 18436 18438 18034 18488 18493
= 18023 128
= 18022 1
+ 1 3370
+ 51 18497
* 18498 18084
+ 5 10145
+ 51 18500
* 18501 18430
= 18502 1
+ 18025 18197
+ 64 18504
+ 18084 18505
+ 18046 18199
+ 3358 18507
+ 18430 18508
= 18509 1
+ 18028 1575
+ 10519 18511
+ 18025 18512
+ 64 18513
+ 5 18514
+ 18049 2231
+ 10422 18516
+ 18046 18517
+ 3358 18518
+ 17 18519
= 18520 1
+ 5 18513
+ 64 18522
+ 17 18518
+ 3358 18524
= 18525 6393
= 18524 1
+ 5 18512
+ 18025 18528
+ 17 18517
+ 18046 18530
= 18531 18067
= 18530 1
+ 5 18511
+ 10519 18534
+ 17 18516
+ 10422 18536
= 18537 18074
+ 17 18081
+ 18049 25
= 18539 18540
spec 6282 18028 6283
spec 18541 1575 18542
refl 18535
law 18544
subst 18538 18534 18425 18543 18545
+ 17 18074
+ 10422 25
= 18547 18548
spec 6282 10519 6283
spec 18549 18511 18550
subst 18533 18535 18426 18546 18551
refl 18529
law 18553
subst 18532 18528 18426 18552 18554
+ 17 18067
+ 18046 25
= 18556 18557
spec 6282 18025 6283
spec 18558 18512 18559
subst 18527 18529 18427 18555 18560
refl 18523
law 18562
subst 18526 18522 18427 18561 18563
+ 17 6393
= 18565 6432
spec 6282 64 6283
spec 18566 18513 18567
subst 18521 18523 18428 18564 18568
+ 1575 18505
+ 5 18570
+ 2231 18508
+ 17 18572
= 18573 25
= 18572 1
+ 1575 18504
+ 64 18576
+ 2231 18507
+ 3358 18578
= 18579 6393
= 18578 1
+ 1575 18197
+ 18025 18582
+ 2231 18199
+ 18046 18584
= 18585 18067
= 18584 1
+ 1575 18028
+ 10519 18588
+ 2231 18049
+ 10422 18590
= 18591 18074
spec 18097 18028 18098
refl 18589
law 18594
subst 18592 18588 18511 18593 18595
+ 2231 18074
+ 10422 18095
= 18597 18598
+ 3296 8
+ 3296 1
+ 5 18601
= 18600 18602
all 18603
spec 34 1575 2588
spec 18604 10519 18605
spec 18599 18028 18606
subst 18587 18589 18512 18596 18607
refl 18583
law 18609
subst 18586 18582 18512 18608 18610
+ 2231 18067
+ 18046 18095
= 18612 18613
spec 18604 18025 18605
spec 18614 18197 18615
subst 18581 18583 18513 18611 18616
refl 18577
law 18618
subst 18580 18576 18513 18617 18619
+ 2231 6393
+ 3358 18095
= 18621 18622
spec 18604 64 18605
spec 18623 18504 18624
subst 18575 18577 18514 18620 18625
refl 18571
law 18627
subst 18574 18570 18514 18626 18628
+ 18430 1
+ 17 18095
= 18630 18631
spec 17357 1575 17358
spec 18632 18505 18633
subst 18510 18571 18515 18629 18634
subst 18510 18515 18428 18569 18635
* 51 18084
* 18497 18084
+ 18637 18638
* 51 18430
* 18500 18430
+ 18640 18641
= 18642 1
+ 18084 18638
+ 18430 18641
= 18645 18630
= 18641 1
+ 18025 18028
+ 18384 18648
+ 18046 18049
+ 18386 18650
= 18651 1
+ 10519 18648
+ 64 18653
+ 10422 18650
+ 3358 18655
= 18656 6393
+ 10422 18067
+ 18046 18074
= 18658 18659
+ 18134 1
+ 5 18661
= 18137 18662
all 18663
spec 34 10519 2588
spec 18664 18025 18665
spec 18660 18028 18666
refl 18654
law 18668
subst 18657 18653 18504 18667 18669
spec 18389 18648 18390
subst 18652 18654 18505 18670 18671
* 3370 18084
+ 18394 18673
* 5 18430
* 10145 18430
+ 18675 18676
= 18677 1
+ 18384 18673
+ 18386 18676
= 18680 18387
= 18676 1
* 3370 5
* 3370 1575
+ 18683 18684
* 10145 17
* 10145 2231
+ 18686 18687
= 18688 1
+ 18025 18684
+ 18046 18687
= 18691 18067
= 18687 1
* 127 1575
* 1 18694
* 142 2231
* 5 18696
= 18697 59
= 18696 1
* 757 127
* 1438 142
= 18701 7428
refl 18700
law 18703
subst 18702 757 1575 10528 18704
= 1 18701
* 142 701
= 10506 18707
spec 10452 17 10453
spec 18708 127 18709
subst 18706 18700 18694 18710 18704
subst 18699 18700 18248 18705 18711
subst 18699 18248 18027 18253 18712
refl 18695
law 18714
subst 18698 18694 18027 18713 18715
spec 10535 1575 10537
subst 18693 18695 18028 18716 18717
refl 18690
law 18719
subst 18692 18684 18028 18718 18720
+ 1 18687
= 18688 18722
= 18686 1
* 1 163
* 5 161
= 18726 59
refl 18725
law 18728
subst 18727 163 4344 7431 18729
spec 10535 5 10537
subst 18724 18725 18025 18730 18731
refl 18685
law 18733
subst 18723 18683 18025 18732 18734
subst 18689 18690 18648 18721 18735
* 10145 25
+ 18686 10533
= 18737 18738
* 1565 8
* 1565 5
* 1565 1
+ 18741 18742
= 18740 18743
all 18744
spec 74 3370 2588
spec 18745 5 18746
spec 18739 1575 18747
subst 18682 18685 18648 18736 18748
refl 18679
law 18750
subst 18681 18673 18648 18749 18751
+ 1 18676
= 18677 18753
refl 18674
law 18755
subst 18754 18394 18384 18399 18756
subst 18678 18679 18649 18752 18757
* 18500 1
+ 59 10533
= 18759 18760
spec 79 3370 17520
spec 18761 18084 18762
subst 18647 18674 18649 18758 18763
subst 18647 18649 18505 18672 18764
refl 18644
law 18766
subst 18646 18638 18505 18765 18767
+ 1 18641
= 18642 18769
= 18640 1
* 51 1575
+ 372 18772
* 51 2231
+ 3391 18774
= 18775 1
+ 5 18772
+ 17 18774
= 18778 25
spec 56 1575 2588
refl 18777
law 18781
subst 18779 18772 1575 18780 18782
+ 1 18774
= 18775 18784
refl 18773
law 18786
subst 18785 372 5 4424 18787
subst 18776 18777 18084 18783 18788
* 51 25
+ 3391 55
= 18790 18791
spec 6354 5 6355
spec 18792 1575 18793
subst 18771 18773 18084 18789 18794
refl 18639
law 18796
subst 18770 18637 18084 18795 18797
subst 18643 18644 18506 18768 18798
* 18501 1
+ 55 18759
= 18800 18801
spec 3407 18497 3408
spec 18802 18084 18803
subst 18503 18639 18506 18799 18804
subst 18503 18506 18428 18636 18805
* 18498 839
* 18501 1439
= 18808 18800
refl 18807
law 18810
subst 18809 839 18084 18406 18811
* 1 1439
= 18022 18813
= 966 1
+ 18497 51
+ 18500 51
= 18817 1
+ 51 3370
+ 1 18819
spec 5610 3370 5612
+ 3370 51
+ 1 18822
+ 10145 51
+ 5 18824
= 18825 8
+ 10145 1
+ 1 10145
= 18827 18828
spec 15 3370 2588
spec 18829 51 18830
refl 18823
law 18832
subst 18826 18822 18819 18831 18833
+ 18500 1
+ 5 18827
= 18835 18836
spec 22 3370 5623
spec 18837 51 18838
subst 18818 18823 18820 18834 18839
subst 18818 18820 18498 18821 18840
s 18497
= 1 18817
+ 18497 0
s 18844
+ 18500 0
s 18846
= 18847 208
add0 18497
law 18849
refl 18845
law 18851
subst 18848 18844 18497 18850 18852
addS 18497 0
law 18854
subst 18818 18845 18842 18853 18855
refl 18816
law 18857
subst 18843 18816 18842 18856 18858
= 966 208
= 261 1
* 5258 1
* 5311 5
= 18863 1
+ 55 701
+ 372 1342
= 18866 1
+ 1 701
+ 5 1342
= 18869 8
refl 18868
law 18871
subst 18870 701 3370 10542 18872
+ 1 1342
= 18866 18874
refl 18865
law 18876
subst 18875 55 1 17957 18877
subst 18867 18868 18497 18873 18878
* 5311 1
+ 55 1344
= 18880 18881
spec 3407 127 3408
spec 18882 1 18883
subst 18864 18865 18497 18879 18884
= 261 64
refl 281
law 18887
subst 18886 276 5258 18377 18888
subst 18861 18862 18497 18885 18889
refl 838
law 18891
subst 18860 281 18497 18890 18892
subst 18815 18842 18816 18859 18893
subst 18815 18816 18498 18841 18894
refl 840
law 18896
subst 18814 838 18498 18895 18897
subst 18496 18807 18499 18812 18898
subst 18496 18499 18428 18806 18899
refl 841
law 18901
subst 18495 840 18428 18900 18902
subst 18024 18429 18034 18494 18903
subst 18024 18034 845 18424 18904
gen 18905
gen 18906
gen 18907
gen 18908
mp 850 18021 18909
intro 18910
imp 819 16823
all 18912
imp 18913 89
all 18914
imp 18915 89
imp 219 18916
all 18917
spec 18917 1 2588
spec 107 1 2588
mp 107 18919 18920
intro 18921
imp 293 16823
all 18923
imp 18924 89
all 18925
imp 18926 89
imp 249 18927
imp 18917 18928
all 18929
= 7 0
imp 18931 89
all 18932
imp 18933 89
imp 18934 828
all 18935
imp 18936 89
all 18937
imp 18938 89
imp 112 18939
ind 18917
s 4348
* 18942 1
* 309 0
s 18944
= 18943 18945
imp 18946 89
all 18947
imp 18948 89
imp 18934 18949
all 18950
spec 18937 0 2588
spec 196 1 2588
imp 112 201
imp 390 18954
spec 7938 0 7939
spec 18955 1 18956
mp 18934 18957 2588
mp 112 18958 8007
mp 195 18953 18959
intro 18960
dne 18961
intro 18962
gen 18963
mp 18951 18952 18964
intro 18965
intro 18966
mp 18940 18941 18967
spec 16766 5 16767
mp 117 18969 7944
mp 249 18970 2588
mp 219 2588 18971
* 16260 17
s 18973
= 16833 18974
imp 18975 89
all 18976
imp 18977 89
imp 10736 18978
all 18979
imp 18980 89
all 18981
imp 18982 89
= 4188 17033
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
* 890 5
= 18990 17045
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 1406 18997
imp 16979 18998
imp 16258 18999
imp 10793 19000
imp 11640 395
imp 692 19002
all 19003
* 985 5
s 17071
= 19005 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 249 19013
imp 10723 19014
imp 19004 19015
imp 10822 19016
all 19017
imp 772 510
imp 692 19019
all 19020
* 1017 5
* 15551 1
s 19023
= 19022 19024
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 249 19031
imp 779 19032
imp 19021 19033
imp 10860 19034
all 19035
all 19036
spec 800 127 2588
spec 19037 17 19038
spec 19018 17 19039
spec 19001 5 19040
mp 768 19041 2588
mp 775 19042 2588
spec 107 17 2588
mp 10621 19043 19044
mp 1038 19045 2588
* 17176 17
s 19047
= 17204 19048
imp 19049 89
all 19050
imp 19051 89
imp 13786 19052
all 19053
imp 19054 89
all 19055
imp 19056 89
= 7 501
imp 19058 89
all 19059
imp 19060 89
* 16517 1
* 16548 17
s 19063
= 19062 19064
imp 19065 89
all 19066
imp 19067 89
imp 19061 19068
all 19069
imp 19070 89
all 19071
imp 19072 89
* 142 19048
+ 19074 17
* 17176 19075
s 19076
= 17204 19077
imp 19078 89
all 19079
imp 19080 89
imp 13786 19081
all 19082
* 17 17033
+ 19084 1
spec 19071 19085 2588
* 1017 1
= 19087 5
imp 19088 89
all 19089
imp 19090 89
s 17277
* 16887 19092
* 127 19092
+ 19094 5
* 16260 19095
s 19096
= 1 19077
* 17176 1
s 19099
* 142 19100
+ 19101 1
* 17176 19102
s 19103
* 17178 19100
= 19104 19105
* 16548 1
s 19107
* 5 19108
+ 19109 1
* 16548 19110
s 19111
* 16548 5
s 19113
* 19114 19108
= 19112 19115
all 19116
spec 811 16260 2588
spec 19117 127 19118
spec 19106 5 19119
refl 19097
law 19121
subst 19098 19097 19093 19120 19122
imp 2271 89
* 17178 19048
= 17204 19125
imp 19126 89
all 19127
imp 19128 89
* 16548 255
s 19130
= 19087 19131
imp 19132 89
all 19133
imp 19134 89
* 19131 5
= 19087 19136
imp 19137 89
all 19138
imp 19139 89
imp 19135 19140
= 17128 17
imp 19142 89
all 19143
imp 19144 89
= 17128 69
imp 19146 89
all 19147
imp 19148 89
imp 19145 19149
all 19150
* 208 500
s 19152
spec 712 19153 2588
spec 19151 16887 19154
spec 19141 19092 19155
= 19062 19131
imp 19157 89
all 19158
imp 19159 89
imp 6609 19160
spec 19161 1 2588
spec 225 1 2588
spec 224 142 19163
spec 714 142 10737
mp 13786 19165 2588
mp 15697 19164 19166
mp 19124 19167 2588
mp 1447 19162 19168
mp 17208 19156 19169
mp 19129 2588 19170
intro 19171
* 16548 127
s 19173
* 19131 19174
= 19062 19175
imp 19176 89
all 19177
imp 19178 89
subst 1153 1 142 2588 3145
* 501 506
s 19181
* 19182 1
= 19183 5
imp 19184 89
all 19185
imp 19186 89
* 19092 16887
= 1 19125
* 17178 1
* 1 17178
= 19190 19191
spec 66 16887 2588
spec 19192 19092 19193
refl 19093
law 19195
subst 19189 19093 19188 19194 19196
* 15521 1
= 19198 19048
imp 19199 89
all 19200
imp 19201 89
= 19183 19174
imp 19203 89
all 19204
imp 19205 89
* 19174 5
= 19183 19207
imp 19208 89
all 19209
imp 19210 89
imp 19206 19211
* 1115 555
s 19213
* 19214 1
= 19215 17
imp 19216 89
all 19217
imp 19218 89
= 19215 69
imp 19220 89
all 19221
imp 19222 89
imp 19219 19223
all 19224
spec 712 15493 2588
spec 19225 19092 19226
spec 19212 16887 19227
* 15493 17
= 19229 19092
spec 19200 17 2588
mp 19230 19231 2588
intro 19232
mp 19202 19228 19233
subst 19187 19188 19093 19197 19234
subst 19179 142 1 19180 19235
mp 19129 2588 19236
intro 19237
mp 19124 19172 19238
intro 19239
dne 19240
subst 19091 19093 19097 19123 19241
intro 19242
gen 19243
mp 19083 19086 19244
intro 19245
mp 19073 2588 19246
intro 19247
gen 19248
mp 18986 2588 19249
intro 19250
dne 19251
mp 19057 2588 19252
intro 19253
gen 19254
mp 18989 19046 19255
intro 19256
dne 19257
mp 18983 2588 19258
intro 19259
gen 19260
mp 18915 18972 19261
intro 19262
dne 19263
intro 19264
intro 19265
gen 19266
mp 18930 18968 19267
mp 18918 18922 19268
intro 19269
intro 19270
gen 19271
gen 19272
mp 837 18911 19273
intro 19274
* 17 7015
+ 19276 5
* 127 19277
s 19278
= 19279 1
* 17 17
* 5 19281
* 1 19282
+ 4341 3358
+ 19283 19284
+ 51 19285
s 757
* 19287 7015
= 1 19288
= 19288 1
+ 51 3358
* 19291 7017
+ 51 1575
* 19293 7449
= 19294 1
+ 19283 3358
+ 7017 19296
* 5 18027
+ 19298 1575
+ 7449 19299
= 19300 1
+ 4341 19296
+ 51 19302
+ 4344 19299
+ 51 19304
= 19305 371
+ 19298 1
+ 4344 19307
+ 19298 7022
= 19308 19309
+ 1570 8
= 19311 7461
all 19312
spec 34 4341 2588
spec 19313 19283 19314
spec 19310 3358 19315
refl 19303
law 19317
subst 19306 19302 19285 19316 19318
+ 7449 1
= 19320 7354
spec 6295 4341 6296
spec 19321 19296 19322
subst 19301 19303 19286 19319 19323
* 51 7017
* 3358 7017
+ 19325 19326
* 51 7449
* 1575 7449
+ 19328 19329
= 19330 1
+ 7017 19326
+ 7449 19329
= 19333 19320
= 19329 1
+ 3358 19283
= 3361 3395
spec 15 3358 2588
spec 19337 19283 19338
* 3358 4341
+ 18311 19340
* 1575 51
* 1575 4344
+ 19342 19343
= 19344 1
+ 3358 19340
+ 1575 19343
= 19347 3361
= 19343 1
* 1 19281
* 5 19350
* 5 18026
* 17 19352
= 19353 1
* 64 19281
spec 18320 19281 18321
* 59 19281
* 69 18026
* 1 18026
= 19358 19359
= 70 4341
spec 66 5 2588
spec 19361 1 19362
refl 19357
law 19364
subst 19360 59 64 19363 19365
= 1 19358
spec 10437 1 10438
spec 84 19281 19368
subst 19367 19357 19351 19369 19365
subst 19354 19357 19355 19366 19370
subst 19354 19355 19283 19356 19371
* 17 4341
* 5 19373
* 127 4344
* 17 19375
= 19376 70
= 19375 1
* 4341 17
spec 10565 17 10566
* 70 17
* 163 127
= 19382 3370
refl 19381
law 19384
subst 19383 70 4341 7029 19385
= 1 19382
spec 10436 17 10576
subst 19387 19381 19373 19388 19385
subst 19378 19381 19379 19386 19389
subst 19378 19379 19350 19380 19390
refl 19374
law 19392
subst 19377 19373 19350 19391 19393
spec 12551 4341 12552
subst 19349 19374 19351 19394 19395
subst 19349 19351 19283 19372 19396
refl 19346
law 19398
subst 19348 19340 19283 19397 19399
+ 1 19343
= 19344 19401
spec 53 3358 2588
refl 19341
law 19404
subst 19402 18311 3358 19403 19405
subst 19345 19346 19336 19400 19406
* 1575 371
+ 19342 10558
= 19408 19409
* 2231 8
+ 10424 10586
= 19411 19412
all 19413
spec 74 3358 2588
spec 19414 51 19415
spec 19410 4341 19416
subst 19335 19341 19336 19407 19417
subst 19335 19336 19296 19339 19418
refl 19332
law 19420
subst 19334 19326 19296 19419 19421
+ 1 19329
= 19330 19423
= 19328 1
* 51 4341
+ 6331 19426
* 51 4344
+ 6331 19428
= 19429 1
+ 51 19426
+ 51 19428
= 19432 371
spec 56 4341 2588
refl 19431
law 19435
subst 19433 19426 4341 19434 19436
+ 1 19428
= 19429 19438
refl 19427
law 19440
subst 19439 6331 51 6343 19441
subst 19430 19431 7017 19437 19442
spec 6350 4341 6356
subst 19425 19427 7017 19443 19444
refl 19327
law 19446
subst 19424 19325 7017 19445 19447
subst 19331 19332 19297 19422 19448
* 19293 1
+ 55 10558
= 19450 19451
spec 3407 3358 3408
spec 19452 7017 19453
subst 19295 19327 19297 19449 19454
subst 19295 19297 19286 19324 19455
* 19291 802
* 19293 7015
= 19458 19450
refl 19457
law 19460
subst 19459 802 7017 7060 19461
* 1 7015
= 19288 19463
= 19287 1
+ 3358 51
spec 19337 51 19338
s 3358
+ 1575 51
= 1 19469
= 19469 1
+ 3358 0
s 19472
+ 1575 0
s 19474
= 19475 208
add0 3358
law 19477
refl 19473
law 19479
subst 19476 19472 3358 19478 19480
addS 3358 0
law 19482
subst 19471 19473 19468 19481 19483
refl 19466
law 19485
subst 19470 19466 19468 19484 19486
= 19287 208
refl 807
law 19489
subst 19488 69 3358 9818 19490
subst 19465 19468 19466 19487 19491
subst 19465 19466 19291 19467 19492
refl 808
law 19494
subst 19464 807 19291 19493 19495
subst 19290 19457 19292 19462 19496
subst 19290 19292 19286 19456 19497
subst 19289 808 19286 19498 19495
+ 19285 51
+ 4344 1575
+ 19298 19501
+ 19502 51
= 19503 1
+ 51 19284
+ 19283 19505
+ 19298 371
+ 51 19307
= 19507 19508
* 17 18048
+ 19510 8
+ 19510 1
+ 5 19512
= 19511 19513
all 19514
spec 34 19283 2588
spec 19515 51 19516
spec 19509 19284 19517
+ 19284 51
+ 19283 19519
+ 19501 51
+ 19298 19521
= 19522 19307
= 19521 1
+ 4341 19291
= 7348 7354
spec 19313 51 19314
spec 19526 3358 19527
+ 4341 19466
+ 4344 19469
= 19530 7022
refl 19529
law 19532
subst 19531 19466 19291 19467 19533
+ 19501 1
+ 4344 3361
= 19535 19536
+ 7355 1
= 19538 19311
all 19539
spec 23 4341 2588
spec 19540 3358 19541
spec 19537 51 19542
subst 19524 19529 19525 19534 19543
subst 19524 19525 19505 19528 19544
refl 19520
law 19546
subst 19523 19519 19505 19545 19547
+ 19502 1
+ 19298 19535
= 19549 19550
+ 19510 5
+ 19552 1
= 19553 19511
all 19554
spec 23 19283 2588
spec 19555 19284 19556
spec 19551 51 19557
subst 19504 19520 19506 19548 19558
subst 19504 19506 19286 19518 19559
s 19285
= 1 19503
+ 19285 0
s 19563
+ 19502 0
s 19565
= 19566 208
add0 19285
law 19568
refl 19564
law 19570
subst 19567 19563 19285 19569 19571
addS 19285 0
law 19573
subst 19504 19564 19561 19572 19574
refl 19500
law 19576
subst 19562 19500 19561 19575 19577
= 19279 208
= 19278 1
* 1 3358
+ 19581 5
+ 1 19582
* 17 19583
* 5 1575
+ 19585 17
+ 5 19586
* 127 19587
= 19588 1
* 17 19582
+ 70 19590
* 127 19586
+ 163 19592
= 19593 1
+ 4341 19590
+ 4344 19592
= 19596 7022
= 19592 1
* 17 19581
+ 19599 69
* 127 19585
+ 19601 757
= 19602 1
+ 19283 69
+ 19298 757
= 19605 19307
refl 19604
law 19607
subst 19606 69 3358 9818 19608
+ 1 757
= 19602 19610
= 19601 1
* 17 3358
* 1 19613
* 5 18694
= 19615 59
= 18694 1
* 3358 17
spec 12551 17 12552
* 69 17
= 18700 3370
refl 19620
law 19622
subst 19621 69 3358 9818 19623
= 1 18700
spec 12561 17 12562
subst 19625 19620 19613 19626 19623
subst 19617 19620 19618 19624 19627
subst 19617 19618 19282 19619 19628
refl 19614
law 19630
subst 19616 19613 19282 19629 19631
* 4341 3358
spec 10565 3358 10566
* 70 3358
* 163 1575
= 19636 10519
refl 19635
law 19638
subst 19637 70 4341 7029 19639
= 1 19636
spec 10436 3358 10576
subst 19641 19635 19599 19642 19639
subst 19612 19635 19633 19640 19643
subst 19612 19633 19614 19634 19644
subst 19612 19614 19283 19632 19645
refl 19600
law 19647
subst 19611 19599 19283 19646 19648
subst 19603 19604 19296 19609 19649
+ 19585 1
* 127 19651
+ 19601 701
= 19652 19653
spec 18226 19581 18227
spec 19654 5 19655
subst 19598 19600 19296 19650 19656
refl 19595
law 19658
subst 19597 19590 19296 19657 19659
+ 1 19592
= 19593 19661
refl 19591
law 19663
subst 19662 70 4341 7029 19664
subst 19594 19595 19302 19660 19665
spec 18226 1 18227
spec 17462 19582 19667
subst 19589 19591 19302 19666 19668
subst 19589 19302 19285 19316 19669
= 19278 701
= 19277 1
+ 19582 1
+ 19586 5
= 19674 1
+ 19581 13
+ 19585 8
+ 5 19651
= 19677 19678
* 17 2231
+ 19680 8
+ 19680 1
+ 5 19682
= 19681 19683
all 19684
spec 34 19581 2588
spec 19685 1 19686
spec 19679 5 19687
+ 19581 8
+ 19585 18
= 19690 19651
refl 19689
law 19692
subst 19691 8 13 6419 19693
+ 19586 1
+ 19585 25
= 19695 19696
+ 19680 5
+ 19698 1
= 19699 19681
all 19700
spec 23 19581 2588
spec 19701 5 19702
spec 19697 1 19703
subst 19675 19689 19676 19694 19704
subst 19675 19676 19583 19688 19705
= 19277 13
= 19276 1
* 5 7017
* 17 7449
= 19710 1
+ 5 19581
spec 3415 19581 3416
* 5 4341
+ 6312 19714
* 17 4344
+ 2624 19716
= 19717 1
+ 5 19714
+ 17 19716
= 19720 25
= 19716 1
* 64 17
spec 18320 17 18321
* 59 17
* 69 127
= 19726 3370
refl 19725
law 19728
subst 19727 59 64 19363 19729
= 1 19726
spec 84 17 19368
subst 19731 19725 19714 19732 19729
subst 19722 19725 19723 19730 19733
subst 19722 19723 19581 19724 19734
refl 19719
law 19736
subst 19721 19714 19581 19735 19737
+ 1 19716
= 19717 19739
refl 19715
law 19741
subst 19740 6312 5 17472 19742
subst 19718 19719 19712 19738 19743
spec 17479 4341 17480
subst 19711 19715 19712 19744 19745
subst 19711 19712 19582 19713 19746
= 19276 70
refl 803
law 19749
subst 19748 802 7017 7060 19750
subst 19708 19709 19582 19747 19751
refl 804
law 19753
subst 19707 803 19582 19752 19754
subst 19672 19673 19583 19706 19755
refl 805
law 19757
subst 19671 804 19583 19756 19758
subst 19580 19584 19285 19670 19759
refl 806
law 19761
subst 19579 805 19285 19760 19762
subst 19280 19561 19500 19578 19763
subst 19280 19500 19286 19560 19764
subst 19280 19286 808 19499 19765
gen 19766
gen 19767
gen 19768
mp 812 19275 19769
intro 19770
* 14594 5
* 15493 1
s 19773
= 19772 19774
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
= 58 255
imp 19782 89
all 19783
spec 16257 208 2588
spec 475 1 2588
mp 475 19785 19786
= 128 142
imp 19788 89
all 19789
imp 19790 89
spec 10744 127 10745
= 8595 17
spec 817 5 2588
+ 183 5
= 1 19795
= 19795 1
+ 3383 5
= 19798 1
spec 6292 1 6297
subst 19799 5609 6382 6422 19800
= 19795 13
refl 7
law 19803
subst 19802 6 3381 3435 19804
subst 19797 6293 6382 19801 19805
subst 19796 7 6382 19806 19804
subst 8598 6382 7 19807 8605
subst 8598 7 17 2588 19808
mp 19793 19794 19809
intro 19810
mp 819 19792 19811
mp 19791 19812 2588
mp 1406 19787 19813
* 16399 5
s 19198
= 19815 19816
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
* 14594 1
* 14593 14593
* 14593 19825
s 19826
= 19824 19827
imp 19828 89
all 19829
= 371 14593
imp 19831 89
all 19832
imp 19833 89
spec 755 780 2588
= 371 261
imp 19836 89
all 19837
imp 19838 89
imp 692 19839
imp 11589 19840
spec 699 183 2588
spec 19841 255 19842
mp 11585 19843 17010
mp 10822 19844 2588
mp 19834 19835 19845
* 256 506
s 19847
* 19848 5
s 19183
= 19849 19850
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
* 253 17
* 253 16398
* 19858 19859
+ 19860 5
* 16399 19861
= 19862 19816
imp 19863 89
all 19864
imp 19865 89
* 276 14593
* 2597 19867
+ 19868 1
spec 19855 19869 2588
* 14594 19869
* 15493 19868
s 19872
= 19871 19873
spec 19864 19868 2588
= 19862 1
* 14594 19868
+ 19877 19824
* 16399 19860
+ 19879 19815
= 19880 1
+ 19877 19827
* 16398 16398
* 16398 19883
s 19884
+ 19879 19885
= 19886 1
* 889 19868
s 19888
+ 19877 19889
* 15406 19860
s 19891
+ 19879 19892
= 19893 1
+ 14594 889
* 19895 19868
s 19896
+ 16399 15406
* 19898 19860
s 19899
* 1 19860
s 19901
= 19900 19902
= 1 15521
= 15521 1
+ 276 183
* 19906 500
s 19907
+ 253 276
* 19909 391
s 19910
= 19911 1
+ 14593 889
s 19913
= 1 19898
+ 16399 1
+ 16398 1
s 19917
= 19916 19918
spec 11 14593 2588
spec 19919 889 19920
refl 19895
law 19922
subst 19915 19895 19914 19921 19923
= 19911 208
* 19909 1
+ 264 281
= 19926 19927
+ 256 5
* 19929 1
* 256 1
+ 19931 59
= 19930 19932
all 19933
spec 80 276 2588
spec 19934 183 19935
spec 19928 500 19936
refl 19908
law 19938
subst 19925 19907 19913 19937 19939
subst 19912 19914 19895 19924 19940
s 8450
= 15521 19942
+ 276 17
s 19944
= 1 19909
addS 276 17
law 19947
refl 19906
law 19949
subst 19946 19906 19945 19948 19950
= 256 208
+ 253 127
= 1 19953
refl 19944
law 19955
subst 19954 19944 142 2588 19956
refl 253
law 19958
subst 19952 142 19944 19957 19959
subst 17607 19945 19906 19951 19960
refl 15493
law 19962
subst 19943 253 19906 19961 19963
subst 19905 19908 19895 19941 19964
subst 19904 15493 19895 19965 19963
refl 19897
law 19967
subst 19903 19895 15493 19966 19968
+ 19877 19888
s 19970
+ 19879 19891
s 19972
= 19973 208
= 1 19899
* 19898 1
* 16399 1
* 15406 1
+ 19977 19978
= 19976 19979
+ 19848 5
* 19981 1
* 19848 1
+ 19983 59
= 19982 19984
all 19985
spec 80 14594 2588
spec 19986 889 19987
spec 19980 19868 19988
refl 19896
law 19990
subst 19975 19896 19970 19989 19991
refl 19971
law 19993
subst 19974 19970 19896 19992 19994
addS 19877 19888
law 19996
subst 19894 19971 19897 19995 19997
subst 19894 19897 19873 19969 19998
+ 19879 208
= 19886 20000
= 1 19891
= 19891 1
* 183 2597
* 500 19867
* 20004 20005
* 391 19859
* 1 20007
= 20008 19884
* 276 19858
= 1 20010
= 20010 1
* 276 11661
* 276 17
* 253 20014
= 20015 264
refl 20013
law 20017
subst 20016 11661 500 2588 20018
+ 19585 4344
+ 3358 20020
+ 5 20021
= 1 20015
= 20015 1
* 5258 6264
* 5311 18029
= 20026 1
+ 6264 20020
+ 18029 1
+ 17 3361
= 20029 20030
spec 17357 3358 17358
spec 20031 20020 20032
* 51 6264
* 127 6264
+ 20034 20035
* 51 18029
* 142 18029
+ 20037 20038
= 20039 1
+ 6264 20035
+ 18029 20038
= 20042 20029
= 20038 1
+ 4344 19585
spec 7360 19585 7361
* 127 3358
+ 163 20047
* 142 1575
+ 161 20049
= 20050 1
+ 4344 20047
+ 1570 20049
= 20053 7358
= 20049 1
* 5 757
* 17 1438
= 20057 70
refl 20056
law 20059
subst 20058 757 1575 10528 20060
* 4344 17
spec 10433 17 10439
* 163 17
* 161 127
= 20065 3370
refl 20064
law 20067
subst 20066 163 4344 7431 20068
= 1 20065
spec 10448 17 10454
subst 20070 20064 20047 20071 20068
subst 20055 20064 20062 20069 20072
subst 20055 20062 20056 20063 20073
subst 20055 20056 19585 20061 20074
refl 20052
law 20076
subst 20054 20047 19585 20075 20077
+ 1 20049
= 20050 20079
refl 20048
law 20081
subst 20080 163 4344 7431 20082
subst 20051 20052 20045 20078 20083
* 142 25
+ 161 1344
= 20085 20086
* 255 8
+ 1309 1311
= 20088 20089
all 20090
spec 74 127 2588
spec 20091 5 20092
spec 20087 3358 20093
subst 20044 20048 20045 20084 20094
subst 20044 20045 20020 20046 20095
refl 20041
law 20097
subst 20043 20035 20020 20096 20098
+ 1 20038
= 20039 20100
= 20037 1
* 51 3358
+ 372 20103
+ 3391 18772
= 20105 1
+ 5 20103
+ 17 18772
= 20108 25
spec 56 3358 2588
refl 20107
law 20111
subst 20109 20103 3358 20110 20112
+ 1 18772
= 20105 20114
refl 20104
law 20116
subst 20115 372 5 4424 20117
subst 20106 20107 6264 20113 20118
spec 18792 3358 18793
subst 20102 20104 6264 20119 20120
refl 20036
law 20122
subst 20101 20034 6264 20121 20123
subst 20040 20041 20028 20099 20124
spec 18882 6264 18883
subst 20027 20036 20028 20125 20126
subst 20027 20028 20022 20033 20127
* 5258 11661
* 5311 20014
= 20130 18880
= 20014 1
* 3383 5
* 5258 17
= 20134 1
+ 372 69
+ 3391 757
= 20137 1
+ 5 69
+ 17 757
= 20140 25
refl 20139
law 20142
subst 20141 69 3358 9818 20143
= 20137 19610
refl 20136
law 20146
subst 20145 372 5 4424 20147
subst 20138 20139 6264 20144 20148
= 18862 18865
spec 3407 17 3408
spec 20150 5 20151
subst 20135 20136 6264 20149 20152
= 20014 4341
refl 11661
law 20155
subst 20154 183 3383 5301 20156
subst 20132 20133 6264 20153 20157
refl 20129
law 20159
subst 20131 11661 6264 20158 20160
* 1 20014
= 20015 20162
subst 20163 276 5258 18377 20018
subst 20024 20129 20025 20161 20164
subst 20024 20025 20022 20128 20165
subst 20023 20013 20022 20166 20018
+ 5 4344
* 3383 20168
+ 17 1570
* 5258 20170
= 20171 1
+ 3358 19585
+ 20168 20173
+ 1575 19680
+ 20170 20175
= 20176 1
+ 4344 20173
+ 5 20178
+ 1570 20175
+ 17 20180
= 20181 25
= 20180 1
+ 3358 20045
+ 1570 19680
+ 1575 20185
= 20186 3361
refl 20184
law 20188
subst 20187 20045 20020 20046 20189
+ 1570 3361
+ 1575 7358
= 20191 20192
spec 7373 3358 7374
spec 20193 19585 20194
subst 20183 20184 20021 20190 20195
refl 20179
law 20197
subst 20182 20178 20021 20196 20198
+ 20170 1
+ 17 7358
= 20200 20201
spec 17357 4344 17358
spec 20202 20173 20203
subst 20177 20179 20022 20199 20204
* 51 20168
* 17 20168
+ 20206 20207
* 51 20170
* 127 20170
+ 20209 20210
= 20211 1
+ 20168 20207
+ 20170 20210
= 20214 20200
= 20210 1
+ 69 19716
* 127 1570
+ 757 20218
= 20219 1
+ 3358 19716
+ 1575 20218
= 20222 3361
= 20218 1
* 3358 127
spec 12551 127 12552
* 757 142
= 20227 7428
refl 19726
law 20229
subst 20228 69 3358 9818 20230
= 1 20227
spec 12561 127 12562
subst 20232 19726 19716 20233 20230
subst 20224 19726 20225 20231 20234
subst 20224 20225 19585 20226 20235
refl 20221
law 20237
subst 20223 19716 19585 20236 20238
+ 1 20218
= 20219 20240
refl 20217
law 20242
subst 20241 69 3358 9818 20243
subst 20220 20221 20173 20239 20244
* 127 25
+ 757 701
= 20246 20247
spec 18226 5 18227
spec 20248 4344 20249
subst 20216 20217 20173 20245 20250
refl 20213
law 20252
subst 20215 20207 20173 20251 20253
+ 1 20210
= 20211 20255
= 20209 1
+ 372 19428
* 51 1570
+ 3391 20259
= 20260 1
+ 5 19428
+ 17 20259
= 20263 25
spec 56 4344 2588
refl 20262
law 20266
subst 20264 19428 4344 20265 20267
+ 1 20259
= 20260 20269
refl 20258
law 20271
subst 20270 372 5 4424 20272
subst 20261 20262 20168 20268 20273
spec 18792 4344 18793
subst 20257 20258 20168 20274 20275
refl 20208
law 20277
subst 20256 20206 20168 20276 20278
subst 20212 20213 20174 20254 20279
spec 20150 20168 20151
subst 20172 20208 20174 20280 20281
subst 20172 20174 20022 20205 20282
* 3383 2597
* 5258 19858
= 20285 18862
= 19858 1
* 5258 5
* 5311 17
= 20289 1
+ 372 163
+ 3391 161
= 20292 1
+ 5 163
+ 17 161
= 20295 25
refl 20294
law 20297
subst 20296 163 4344 7431 20298
+ 1 161
= 20292 20300
refl 20291
law 20302
subst 20301 372 5 4424 20303
subst 20293 20294 20168 20299 20304
spec 18882 5 18883
subst 20290 20291 20168 20305 20306
= 19858 4341
refl 2597
law 20309
subst 20308 276 5258 18377 20310
subst 20287 20288 20168 20307 20311
refl 20284
law 20313
subst 20286 2597 20168 20312 20314
* 1 19858
= 20010 20316
refl 20004
law 20318
subst 20317 183 3383 5301 20319
subst 20012 20284 20169 20315 20320
subst 20012 20169 20022 20283 20321
subst 20012 20022 20013 20167 20322
subst 20012 20013 14593 20019 20323
subst 20011 20004 14593 20324 20319
* 16398 1
= 20326 19884
= 1 20007
= 20007 1
* 500 276
* 20330 14593
* 391 253
* 20332 16398
* 1 16398
= 20333 20334
spec 8451 276 8452
refl 20331
law 20337
subst 20335 20330 14593 20336 20338
= 1 20333
* 20332 1
* 391 264
= 20341 20342
spec 12456 276 12457
spec 20343 14593 20344
subst 20340 20331 20005 20345 20338
subst 20329 20331 19825 20339 20346
refl 20005
law 20348
subst 20328 20005 19825 20347 20349
refl 19826
law 20351
subst 20327 19825 20005 20350 20352
subst 20009 14593 20004 20325 20353
* 19858 1
* 15406 20355
* 20010 3494
= 20356 20357
* 15452 59
* 261 3602
= 20359 20360
all 20361
* 256 17
* 20363 59
* 572 70
= 20364 20365
all 20366
all 20367
spec 763 183 2588
spec 20368 500 20369
spec 20362 2597 20370
spec 20358 19867 20371
subst 20003 20006 19826 20354 20372
refl 19888
law 20374
subst 20002 19888 19826 20373 20375
refl 19882
law 20377
subst 20001 19826 19888 20376 20378
subst 19887 19890 19873 19999 20379
+ 19879 1
= 19880 20381
refl 19878
law 20383
subst 20382 19824 19827 2588 20384
subst 19881 19882 19873 20380 20385
+ 19860 1
* 16399 20387
+ 19879 19977
= 20388 20389
* 19848 8
+ 19849 19983
= 20391 20392
all 20393
spec 74 14594 2588
spec 20394 19868 20395
spec 20390 1 20396
subst 19876 19878 19873 20386 20397
mp 19874 19875 20398
intro 20399
mp 19866 19870 20400
intro 20401
mp 19857 2588 20402
intro 20403
gen 20404
mp 19830 19846 20405
intro 20406
dne 20407
mp 19823 2588 20408
intro 20409
gen 20410
mp 19784 19814 20411
intro 20412
dne 20413
mp 19781 2588 20414
intro 20415
gen 20416
mp 248 2588 20417
intro 20418
dne 20419
intro 20420
intro 20421
intro 20422
intro 20423
gen 20424
gen 20425
gen 20426
gen 20427
mp 801 19771 20428
intro 20429
* 1438 69
= 20431 1
* 127 83
* 127 69
* 142 20434
= 20435 1
* 127 18319
* 161 163
= 1 20438
spec 10448 70 10454
refl 759
law 20441
subst 20439 759 20437 20440 20442
= 20435 1344
= 20434 1
* 17 163
= 1 20446
= 20446 1
= 20446 70
refl 18319
law 20450
subst 20449 70 4341 7029 20451
subst 20448 19714 19581 19735 20452
subst 20447 18319 19581 20453 20451
* 17 64
= 20047 1
* 1 69
= 20056 59
refl 20457
law 20459
subst 20458 69 3358 9818 20460
* 4341 5
spec 10565 5 10566
* 70 5
= 20064 4341
refl 20464
law 20466
subst 20465 70 4341 7029 20467
= 1 20064
spec 10436 5 10576
subst 20469 20464 20455 20470 20467
subst 20456 20464 20462 20468 20471
subst 20456 20462 20457 20463 20472
subst 20456 20457 19581 20461 20473
= 20434 701
refl 83
law 20476
subst 20475 59 64 19363 20477
subst 20445 20455 19581 20474 20478
subst 20445 19581 18319 20454 20479
refl 20433
law 20481
subst 20444 83 18319 20480 20482
subst 20436 20437 759 20443 20483
spec 18708 59 18709
subst 20432 20433 759 20484 20485
gen 20486
gen 20487
gen 20488
gen 20489
mp 764 20430 20490
intro 20491
* 17 19281
s 20493
= 11664 20494
imp 20495 89
all 20496
imp 20497 89
s 59
* 6 20499
= 20500 750
spec 20496 20499 2588
s 64
* 208 20503
* 1 1
* 1 20505
s 20506
= 20504 20507
* 6 5
s 20509
* 404 20510
= 20511 1
+ 20505 20506
+ 20505 20513
+ 20505 20514
+ 1 20515
+ 1 20516
+ 1 20517
+ 51 20518
+ 51 20519
* 208 208
* 208 20521
s 20522
* 6 6
* 6 20524
s 20525
= 1 20526
= 20526 1
+ 20519 51
+ 748 749
+ 748 20530
+ 748 20531
+ 5 20532
+ 5 20533
+ 5 20534
+ 51 20535
+ 20536 51
= 20537 1
+ 20518 51
+ 51 20539
+ 20535 51
+ 51 20541
= 20542 371
= 20541 1
+ 51 20517
+ 1 20545
spec 5610 20517 5612
+ 20517 51
+ 1 20548
+ 20534 51
+ 5 20550
= 20551 8
= 20550 1
+ 51 20516
+ 1 20554
spec 5610 20516 5612
+ 20516 51
+ 1 20557
+ 20533 51
+ 5 20559
= 20560 8
= 20559 1
+ 51 20515
+ 1 20563
spec 5610 20515 5612
+ 20515 51
+ 1 20566
+ 20532 51
+ 5 20568
= 20569 8
= 20568 1
+ 51 20514
+ 20505 20572
+ 748 371
+ 748 1
+ 51 20575
= 20574 20576
+ 19281 8
+ 19281 1
+ 5 20579
= 20578 20580
all 20581
spec 34 20505 2588
spec 20582 51 20583
spec 20577 20514 20584
+ 20514 51
+ 20505 20586
+ 20531 51
+ 748 20588
= 20589 20575
= 20588 1
+ 51 20513
+ 20505 20592
spec 20577 20513 20584
+ 20513 51
+ 20505 20595
+ 20530 51
+ 748 20597
= 20598 20575
= 20597 1
+ 51 20506
+ 20505 20601
spec 20577 20506 20584
+ 20506 51
+ 20505 20604
+ 749 51
+ 748 20606
= 20607 20575
+ 749 1
+ 1 749
= 20609 20610
spec 15 20506 2588
spec 20611 51 20612
refl 20605
law 20614
subst 20608 20604 20601 20613 20615
+ 20530 1
+ 748 20609
= 20617 20618
+ 19281 5
+ 20620 1
= 20621 20578
all 20622
spec 23 20505 2588
spec 20623 20506 20624
spec 20619 51 20625
subst 20600 20605 20602 20616 20626
subst 20600 20602 20592 20603 20627
refl 20596
law 20629
subst 20599 20595 20592 20628 20630
+ 20531 1
+ 748 20617
= 20632 20633
spec 20623 20513 20624
spec 20634 51 20635
subst 20591 20596 20593 20631 20636
subst 20591 20593 20572 20594 20637
refl 20587
law 20639
subst 20590 20586 20572 20638 20640
+ 20532 1
+ 748 20632
= 20642 20643
spec 20623 20514 20624
spec 20644 51 20645
subst 20571 20587 20573 20641 20646
subst 20571 20573 20563 20585 20647
refl 20567
law 20649
subst 20570 20566 20563 20648 20650
+ 20533 1
+ 5 20642
= 20652 20653
spec 22 20515 5623
spec 20654 51 20655
subst 20562 20567 20564 20651 20656
subst 20562 20564 20554 20565 20657
refl 20558
law 20659
subst 20561 20557 20554 20658 20660
+ 20534 1
+ 5 20652
= 20662 20663
spec 22 20516 5623
spec 20664 51 20665
subst 20553 20558 20555 20661 20666
subst 20553 20555 20545 20556 20667
refl 20549
law 20669
subst 20552 20548 20545 20668 20670
+ 20535 1
+ 5 20662
= 20672 20673
spec 22 20517 5623
spec 20674 51 20675
subst 20544 20549 20546 20671 20676
subst 20544 20546 20519 20547 20677
refl 20540
law 20679
subst 20543 20539 20519 20678 20680
+ 20536 1
+ 51 20672
= 20682 20683
spec 6295 20518 6296
spec 20684 51 20685
subst 20538 20540 20520 20681 20686
s 20519
= 1 20537
+ 20519 0
s 20690
+ 20536 0
s 20692
= 20693 208
add0 20519
law 20695
refl 20691
law 20697
subst 20694 20690 20519 20696 20698
addS 20519 0
law 20700
subst 20538 20691 20688 20699 20701
refl 20529
law 20703
subst 20689 20529 20688 20702 20704
= 20526 208
= 20525 1
+ 1 20505
+ 1 20708
+ 51 20709
* 371 20710
+ 5 748
+ 5 20712
+ 51 20713
* 3381 20714
= 20715 1
+ 1 20514
+ 20710 20717
+ 5 20531
+ 20714 20719
= 20720 1
+ 20709 20717
+ 51 20722
+ 20713 20719
+ 51 20724
= 20725 371
= 20724 1
+ 20708 20717
+ 1 20728
+ 20712 20719
+ 5 20730
= 20731 8
= 20730 1
+ 20505 20717
+ 1 20734
+ 748 20719
+ 5 20736
= 20737 8
+ 748 8
+ 5 20575
= 20739 20740
spec 20582 1 20583
spec 20741 20514 20742
refl 20735
law 20744
subst 20738 20734 20516 20743 20745
+ 20712 1
= 20747 20740
spec 22 20505 5623
spec 20748 20717 20749
subst 20733 20735 20517 20746 20750
refl 20729
law 20752
subst 20732 20728 20517 20751 20753
+ 20713 1
+ 5 20747
= 20755 20756
spec 22 20708 5623
spec 20757 20717 20758
subst 20727 20729 20518 20754 20759
refl 20723
law 20761
subst 20726 20722 20518 20760 20762
+ 20714 1
+ 51 20755
= 20764 20765
spec 6295 20709 6296
spec 20766 20717 20767
subst 20721 20723 20519 20763 20768
* 51 20710
* 1 20710
+ 20770 20771
* 51 20714
* 5 20714
+ 20773 20774
= 20775 1
+ 20710 20771
+ 20714 20774
= 20778 20764
= 20774 1
* 1 20709
+ 52 20781
* 5 20713
+ 6312 20783
= 20784 1
+ 1 20781
+ 5 20783
= 20787 8
= 20783 1
* 1 20708
+ 20505 20790
* 5 20712
+ 748 20792
= 20793 20575
* 5 8
+ 748 59
= 20795 20796
spec 73 1 6321
spec 20797 20505 20798
refl 20791
law 20800
subst 20794 20790 20513 20799 20801
spec 20797 20708 20798
subst 20789 20791 20514 20802 20803
refl 20786
law 20805
subst 20788 20781 20514 20804 20806
+ 1 20783
= 20784 20808
refl 20782
law 20810
subst 20809 52 1 2677 20811
subst 20785 20786 20717 20807 20812
spec 6320 20709 6322
subst 20780 20782 20717 20813 20814
refl 20777
law 20816
subst 20779 20771 20717 20815 20817
+ 1 20774
= 20775 20819
= 20773 1
* 51 20709
+ 6331 20822
* 51 20713
+ 6331 20824
= 20825 1
+ 51 20822
+ 51 20824
= 20828 371
= 20824 1
* 51 20708
+ 55 20831
* 51 20712
+ 372 20833
= 20834 1
+ 1 20831
+ 5 20833
= 20837 8
= 20833 1
* 51 20505
+ 55 20840
* 51 748
+ 372 20842
= 20843 1
+ 1 20840
+ 5 20842
= 20846 8
spec 56 20505 2588
refl 20845
law 20849
subst 20847 20840 20505 20848 20850
+ 1 20842
= 20843 20852
refl 20841
law 20854
subst 20853 55 1 17957 20855
subst 20844 20845 20708 20851 20856
spec 6354 1 6355
spec 6353 20505 20858
subst 20839 20841 20708 20857 20859
refl 20836
law 20861
subst 20838 20831 20708 20860 20862
+ 1 20833
= 20834 20864
refl 20832
law 20866
subst 20865 55 1 17957 20867
subst 20835 20836 20709 20863 20868
spec 6353 20708 20858
subst 20830 20832 20709 20869 20870
refl 20827
law 20872
subst 20829 20822 20709 20871 20873
+ 1 20824
= 20825 20875
refl 20823
law 20877
subst 20876 6331 51 6343 20878
subst 20826 20827 20710 20874 20879
spec 6350 20709 6356
subst 20821 20823 20710 20880 20881
refl 20772
law 20883
subst 20820 20770 20710 20882 20884
subst 20776 20777 20718 20818 20885
spec 3406 20710 4362
subst 20716 20772 20718 20886 20887
subst 20716 20718 20519 20769 20888
* 371 20521
* 3381 20524
= 20891 3404
= 20524 1
* 371 371
* 3381 3381
= 20895 1
+ 371 20708
spec 6294 20708 7396
* 1 371
+ 6348 20899
* 5 3381
+ 6300 20901
= 20902 1
+ 371 20899
+ 3381 20901
= 20905 6293
= 20901 1
+ 52 20505
+ 6312 748
+ 1 748
= 20909 20910
refl 20908
law 20912
subst 20911 52 1 2677 20913
spec 6320 1 6322
subst 20907 20908 20708 20914 20915
refl 20904
law 20917
subst 20906 20899 20708 20916 20918
+ 1 20901
= 20902 20920
= 6300 1
= 6332 1
+ 51 55
= 6335 371
refl 20924
law 20926
subst 20925 55 1 17957 20927
+ 1 372
= 6332 20929
refl 6349
law 20931
subst 20930 6331 51 6343 20932
subst 20923 20924 371 20928 20933
spec 6350 1 6356
subst 20922 6349 371 20934 20935
refl 20900
law 20937
subst 20921 6348 371 20936 20938
subst 20903 20904 20897 20919 20939
spec 3406 371 4362
subst 20896 20900 20897 20940 20941
subst 20896 20897 20710 20898 20942
* 371 208
* 3381 6
= 20945 3404
refl 20944
law 20947
subst 20946 208 371 3106 20948
* 1 6
= 20524 20950
refl 20521
law 20952
subst 20951 208 371 3106 20953
subst 20893 20944 20894 20949 20954
subst 20893 20894 20710 20943 20955
refl 20890
law 20957
subst 20892 20521 20710 20956 20958
* 1 20524
= 20525 20960
refl 20522
law 20962
subst 20961 208 371 3106 20963
subst 20707 20890 20711 20959 20964
subst 20707 20711 20519 20889 20965
refl 20523
law 20967
subst 20706 20522 20519 20966 20968
subst 20528 20688 20529 20705 20969
subst 20528 20529 20520 20687 20970
subst 20527 20523 20520 20971 20968
+ 51 20708
* 7343 20973
+ 51 20712
* 7345 20975
= 20976 1
+ 1 20717
+ 51 20978
+ 20973 20979
+ 5 20719
+ 51 20981
+ 20975 20982
= 20983 1
+ 20708 20979
+ 51 20985
+ 20712 20982
+ 51 20987
= 20988 371
= 20987 1
+ 20505 20979
+ 1 20991
+ 748 20982
+ 5 20993
= 20994 8
= 20993 1
+ 20505 20978
+ 51 20997
+ 748 20981
+ 51 20999
= 21000 371
= 20999 1
spec 20741 20717 20742
subst 21002 20735 20517 20746 21003
refl 20998
law 21005
subst 21001 20997 20517 21004 21006
spec 20577 20978 20584
subst 20996 20998 20545 21007 21008
refl 20992
law 21010
subst 20995 20991 20545 21009 21011
spec 20748 20979 20749
subst 20990 20992 20546 21012 21013
subst 20990 20546 20519 20547 21014
refl 20986
law 21016
subst 20989 20985 20519 21015 21017
+ 20975 1
+ 51 20747
= 21019 21020
spec 6295 20708 6296
spec 21021 20979 21022
subst 20984 20986 20520 21018 21023
* 51 20973
* 371 20973
+ 21025 21026
* 51 20975
* 3381 20975
+ 21028 21029
= 21030 1
+ 20973 21026
+ 20975 21029
= 21033 21019
= 21029 1
+ 1 20513
+ 20973 21036
+ 5 20530
+ 20975 21038
= 21039 1
+ 20708 21036
+ 51 21041
+ 20712 21038
+ 51 21043
= 21044 371
= 21043 1
+ 20505 21036
+ 1 21047
+ 748 21038
+ 5 21049
= 21050 8
spec 20741 20513 20742
refl 21048
law 21053
subst 21051 21047 20717 21052 21054
spec 20748 21036 20749
subst 21046 21048 20978 21055 21056
refl 21042
law 21058
subst 21045 21041 20978 21057 21059
spec 21021 21036 21022
subst 21040 21042 20979 21060 21061
* 1 20973
+ 21025 21063
* 5 20975
+ 21028 21065
= 21066 1
+ 20973 21063
+ 20975 21065
= 21069 21019
= 21065 1
+ 52 20790
+ 6312 20792
= 21073 1
+ 1 20790
+ 5 20792
= 21076 8
refl 21075
law 21078
subst 21077 20790 20513 20799 21079
+ 1 20792
= 21073 21081
refl 21072
law 21083
subst 21082 52 1 2677 21084
subst 21074 21075 21036 21080 21085
spec 6320 20708 6322
subst 21071 21072 21036 21086 21087
refl 21068
law 21089
subst 21070 21063 21036 21088 21090
+ 1 21065
= 21066 21092
= 21028 1
+ 6331 20831
+ 6331 20833
= 21096 1
+ 51 20831
+ 51 20833
= 21099 371
refl 21098
law 21101
subst 21100 20831 20708 20860 21102
= 21096 20864
refl 21095
law 21105
subst 21104 6331 51 6343 21106
subst 21097 21098 20973 21103 21107
spec 6350 20708 6356
subst 21094 21095 20973 21108 21109
refl 21064
law 21111
subst 21093 21025 20973 21110 21112
subst 21067 21068 21037 21091 21113
spec 3406 20973 4362
subst 21035 21064 21037 21114 21115
subst 21035 21037 20979 21062 21116
refl 21032
law 21118
subst 21034 21026 20979 21117 21119
+ 1 21029
= 21030 21121
refl 21027
law 21123
subst 21122 21025 20973 21110 21124
subst 21031 21032 20980 21120 21125
* 7345 1
+ 55 3404
= 21127 21128
spec 3407 371 3408
spec 21129 20973 21130
subst 20977 21027 20980 21126 21131
subst 20977 20980 20520 21024 21132
* 208 1
s 21134
* 7343 21135
* 7345 20510
= 21137 21127
= 20510 1
+ 20708 51
+ 20712 51
= 21141 1
+ 51 20505
+ 1 21143
spec 5610 20505 5612
+ 20505 51
+ 1 21146
+ 748 51
+ 5 21148
= 21149 8
= 20575 20910
spec 15 20505 2588
spec 21151 51 21152
refl 21147
law 21154
subst 21150 21146 21143 21153 21155
spec 20748 51 20749
subst 21142 21147 21144 21156 21157
subst 21142 21144 20973 21145 21158
s 20708
= 1 21141
+ 20708 0
s 21162
+ 20712 0
s 21164
= 21165 208
add0 20708
law 21167
refl 21163
law 21169
subst 21166 21162 20708 21168 21170
addS 20708 0
law 21172
subst 21142 21163 21160 21171 21173
refl 21140
law 21175
subst 21161 21140 21160 21174 21176
= 20510 208
= 20509 1
* 371 1
* 3381 5
= 21181 1
+ 55 20505
+ 372 748
= 21184 20910
refl 21183
law 21186
subst 21185 55 1 17957 21187
spec 3406 1 4362
subst 21182 21183 20708 21188 21189
= 20509 64
refl 21134
law 21192
subst 21191 208 371 3106 21193
subst 21179 21180 20708 21190 21194
refl 21135
law 21196
subst 21178 21134 20708 21195 21197
subst 21139 21160 21140 21177 21198
subst 21139 21140 20973 21159 21199
refl 21136
law 21201
subst 21138 21135 20973 21200 21202
* 1 20510
= 20511 21204
* 7333 21135
refl 21206
law 21207
subst 21205 7333 7343 7422 21208
subst 20512 21136 20974 21203 21209
subst 20512 20974 20520 21133 21210
subst 20512 20520 20523 20972 21211
subst 20508 208 5 13755 21212
mp 20501 20502 21213
intro 21214
mp 20498 2588 21215
intro 21216
gen 21217
mp 211 13748 21218
intro 21219
dne 21220
intro 21221
gen 21222
mp 756 20492 21223
intro 21224
spec 213 1 2588
mp 207 21226 11920
intro 21227
gen 21228
mp 747 21225 21229
intro 21230
= 8 276
imp 21232 89
all 21233
imp 21234 89
imp 21235 731
imp 692 21236
all 21237
imp 21238 735
imp 21239 89
imp 21240 89
imp 692 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 743 21246
all 21247
imp 1194 731
imp 692 21249
all 21250
imp 21251 215
imp 21252 89
imp 21253 89
imp 692 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
ind 743
= 59 183
imp 21261 89
all 21262
imp 21263 89
imp 1194 21264
imp 692 21265
all 21266
imp 117 89
imp 21267 21268
imp 21269 89
imp 21270 89
imp 475 21271
imp 21272 89
spec 21257 208 2588
mp 475 2588 19786
= 371 0
imp 21276 89
all 21277
imp 21278 89
spec 196 0 2588
spec 3070 1 3071
spec 3069 0 21281
mp 692 21282 2588
mp 1194 21283 2588
mp 21279 21280 21284
intro 21285
dne 21286
intro 21287
intro 21288
gen 21289
mp 21267 2588 21290
mp 117 21291 7944
intro 21292
mp 21270 21275 21293
intro 21294
mp 21273 21274 21295
intro 21296
mp 21259 21260 21297
= 8 253
imp 21299 89
all 21300
imp 21301 89
imp 21302 731
imp 692 21303
all 21304
imp 936 89
imp 21305 21306
imp 21307 89
imp 21308 89
imp 692 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
* 5 183
= 371 21315
imp 21316 89
all 21317
imp 21318 89
* 17 276
= 59 21320
imp 21321 89
all 21322
imp 21323 89
imp 21235 21324
imp 692 21325
all 21326
= 128 21315
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
imp 21327 21332
imp 21333 89
imp 21334 89
imp 21319 21335
imp 21336 89
spec 21312 20950 2588
spec 699 1 2588
spec 698 6 21339
mp 692 21340 2588
spec 475 5 2588
mp 11939 21341 21342
mp 21319 2588 21343
imp 3373 89
spec 9956 183 9958
imp 772 399
imp 692 21347
spec 21348 1 2588
mp 692 21349 2588
spec 714 17 10737
spec 224 183 19163
mp 21235 21352 2588
mp 21345 21353 2588
mp 293 21351 21354
mp 727 21350 21355
mp 731 21346 21356
mp 21324 2588 21357
intro 21358
= 64 21315
spec 21322 5 2588
= 4341 21320
subst 1153 1 183 2588 3145
* 1 276
= 281 21364
spec 66 183 2588
spec 21365 5 21366
subst 21362 183 1 21363 21367
mp 21360 21361 21368
intro 21369
mp 21324 2588 21370
intro 21371
mp 21345 21359 21372
intro 21373
dne 21374
intro 21375
intro 21376
gen 21377
mp 21327 2588 21378
= 8 21315
imp 21380 89
all 21381
imp 21382 89
spec 7992 1 7993
spec 16930 20950 21384
mp 136 21385 2588
spec 722 1 2588
spec 721 6 21387
mp 11939 21388 21342
mp 21383 21386 21389
mp 21331 21379 21390
intro 21391
mp 21334 21344 21392
intro 21393
mp 21337 21338 21394
intro 21395
intro 21396
mp 136 2588 2588
intro 21398
intro 21399
mp 736 2588 21400
intro 21401
dne 21402
mp 136 21397 21403
intro 21404
mp 734 2588 2588
intro 21406
intro 21407
mp 736 2588 21408
intro 21409
dne 21410
mp 734 21405 21411
intro 21412
mp 737 2588 2588
intro 21414
intro 21415
mp 739 2588 21416
intro 21417
dne 21418
mp 737 21413 21419
intro 21420
mp 739 2588 16093
intro 21422
dne 21423
mp 692 21421 21424
intro 21425
mp 740 21426 2588
mp 21314 2588 21427
intro 21428
gen 21429
mp 742 2588 21430
intro 21431
dne 21432
intro 21433
gen 21434
mp 21248 21298 21435
gen 21436
mp 745 21231 21437
intro 21438
+ 2624 1
= 21440 69
imp 21441 89
all 21442
imp 21443 89
= 25 2624
imp 21445 89
all 21446
imp 21447 89
= 128 2732
imp 21449 89
all 21450
imp 21451 89
+ 2732 1
= 21453 5
imp 21454 89
all 21455
imp 21456 89
imp 21457 136
imp 21452 21458
spec 16931 6312 16932
spec 21459 59 21460
= 5 6312
imp 1454 136
spec 125 5 2588
spec 21463 6312 21464
= 1 2624
refl 6312
law 21467
subst 21466 6312 5 17472 21468
mp 21462 21465 21469
mp 21448 21461 21470
= 21453 163
imp 21472 89
all 21473
imp 21474 89
imp 692 21475
imp 10621 21476
= 162 1342
imp 21478 89
all 21479
imp 21480 89
imp 123 21481
imp 16979 21482
all 21483
= 11186 163
imp 21485 89
all 21486
imp 21487 89
imp 123 21488
imp 11636 21489
all 21490
all 21491
spec 172 5 2588
spec 21492 5 21493
spec 21484 51 21494
spec 21477 1 21495
mp 10617 21496 10643
mp 692 21497 2588
mp 21444 21471 21498
intro 21499
gen 21500
gen 21501
mp 723 21439 21502
intro 21503
+ 3418 1
= 21505 3087
imp 21506 89
all 21507
imp 21508 89
= 5336 18
imp 21510 89
all 21511
imp 21512 89
imp 21513 16928
all 21514
spec 181 5 2588
spec 21515 1 21516
spec 179 51 21517
= 184 3087
imp 21519 89
all 21520
imp 21521 89
= 21505 183
imp 21523 89
all 21524
imp 21525 89
+ 5287 1
= 21527 276
imp 21528 89
all 21529
imp 21530 89
= 21527 5
imp 21532 89
all 21533
imp 21534 89
imp 7935 21535
imp 21531 21536
+ 5323 1
= 21538 17
imp 21539 89
all 21540
imp 21541 89
= 21538 5
imp 21543 89
all 21544
imp 21545 89
imp 123 21546
imp 21542 21547
all 21548
spec 140 3087 2588
spec 21549 6 21550
spec 21537 3084 21551
= 3087 6
imp 3420 21535
spec 125 3087 2588
spec 21554 6 21555
subst 3373 6 3381 3435 3375
subst 3420 3381 6 21557 3417
mp 21553 21556 21558
mp 21526 21552 21559
= 7 3087
imp 21561 89
all 21562
imp 21563 89
imp 201 7935
imp 11649 21565
spec 16178 208 16179
spec 21566 3084 21567
mp 188 21568 2588
= 208 3084
spec 6819 3084 6820
subst 3088 3084 371 3086 3104
subst 3047 371 3084 21572 3106
mp 21570 21571 21573
mp 21564 21569 21574
mp 21522 21560 21575
mp 21509 21518 21576
intro 21577
gen 21578
gen 21579
mp 716 21504 21580
intro 21581
= 1344 757
imp 21583 89
all 21584
imp 21585 89
* 127 64
= 21587 69
spec 21584 64 2588
* 142 3358
= 21590 1
* 701 5
* 1342 17
= 21593 4341
refl 21592
law 21595
subst 21594 701 17 2588 21596
= 1 21593
spec 10548 5 10549
subst 21598 21592 21587 21599 21596
subst 21591 21592 69 21597 21600
mp 21588 21589 21601
intro 21602
mp 21586 2588 21603
intro 21604
gen 21605
mp 704 2588 21606
intro 21607
dne 21608
intro 21609
gen 21610
gen 21611
gen 21612
mp 713 21582 21613
intro 21614
+ 6331 1
= 21616 69
imp 21617 89
all 21618
imp 21619 89
= 371 6331
imp 21621 89
all 21622
imp 21623 89
= 21616 5
imp 21625 89
all 21626
imp 21627 89
imp 21628 692
imp 21624 21629
spec 3070 6331 3071
spec 21630 59 21631
= 51 6331
imp 3132 692
spec 125 51 2588
spec 21634 6331 21635
= 1 6331
refl 6331
law 21638
subst 21637 6331 51 6343 21639
mp 21633 21636 21640
mp 21624 21632 21641
= 21616 163
imp 21643 89
all 21644
imp 21645 89
imp 692 21646
imp 874 21647
= 16990 1342
imp 21649 89
all 21650
imp 21651 89
imp 123 21652
imp 768 21653
all 21654
spec 17005 5 17006
spec 21655 51 21656
spec 21648 1 21657
mp 688 21658 2588
mp 692 21659 2588
mp 21620 21642 21660
intro 21661
intro 21662
gen 21663
gen 21664
mp 700 21615 21665
intro 21666
= 0 379
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 377 21672
imp 21673 89
= 0 414
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
imp 412 21679
imp 21680 89
imp 1826 21681
imp 1826 89
= 0 428
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
imp 427 21688
imp 21689 89
imp 21683 21690
imp 21691 89
imp 21682 21692
imp 21693 89
imp 16155 21694
imp 390 21695
all 21696
all 21697
imp 21674 89
imp 21698 21699
imp 21700 89
imp 21701 89
imp 21674 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
spec 681 0 2588
* 51 0
s 21709
= 371 21710
imp 21711 89
all 21712
imp 21713 89
* 1 21710
+ 21715 0
= 0 21716
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
imp 21714 21721
imp 21722 89
* 183 0
s 21724
= 7 21725
imp 21726 89
all 21727
imp 21728 89
* 1 21725
+ 21730 5
= 0 21731
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 21729 21736
imp 21737 89
* 406 0
s 21739
= 405 21740
imp 21741 89
all 21742
imp 21743 89
* 1 21740
+ 21745 6
= 0 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 21744 21751
imp 21752 89
imp 1072 21753
= 7 21740
imp 21755 89
all 21756
imp 21757 89
+ 21745 5
= 0 21759
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
imp 21758 21764
imp 21765 89
imp 1073 21766
imp 21767 89
imp 21754 21768
imp 21769 89
imp 21738 21770
imp 390 21771
all 21772
all 21773
imp 21723 89
imp 21774 21775
imp 21776 89
imp 21777 89
imp 21723 21778
imp 21779 89
spec 21705 0 2588
+ 51 0
= 21782 21710
spec 21712 0 2588
= 21782 1
= 1 21710
= 21710 208
mul0 51
law 21788
refl 21710
law 21790
subst 21787 21709 0 21789 21791
subst 21786 21710 51 21792 21791
add0 51
law 21794
subst 21785 51 21710 21793 21795
mp 21783 21784 21796
intro 21797
mp 21714 2588 21798
* 0 21710
+ 21800 0
= 0 21801
spec 21718 0 2588
= 1 21801
= 21801 1
+ 0 0
add0 0
law 21807
= 21801 3090
= 21800 1
* 0 51
spec 49 51 2588
= 21800 48
refl 21800
law 21814
subst 21813 21710 51 21792 21815
subst 21810 21811 0 21812 21816
refl 21801
law 21818
subst 21809 21800 0 21817 21819
subst 21805 21806 0 21808 21820
subst 21804 21801 0 21821 21819
mp 21802 21803 21822
intro 21823
mp 21720 21799 21824
intro 21825
mp 21723 2588 21826
mp 21774 2588 16191
mp 21723 21828 21826
intro 21829
mp 21777 21827 21830
intro 21831
mp 21780 21781 21832
intro 21833
mp 21707 21708 21834
intro 21835
gen 21836
mp 684 21667 21837
intro 21838
imp 1150 119
imp 14088 21840
all 21841
all 21842
imp 653 21843
all 21844
imp 4294 4811
imp 21846 89
imp 21847 89
imp 386 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 4305 119
imp 21856 21857
all 21858
all 21859
ind 653
imp 4792 206
spec 470 17 2588
spec 21862 1 21863
mp 4305 21864 2588
subst 1153 1 0 21865 3145
spec 21862 5 21863
mp 21856 21867 2588
subst 1454 0 1 21866 21868
intro 21869
intro 21870
gen 21871
gen 21872
mp 21860 21861 21873
imp 14026 8186
imp 14091 1454
imp 21876 89
imp 21875 21877
imp 21878 89
imp 21879 89
imp 6574 21880
imp 21881 89
imp 21882 89
all 21883
imp 8140 209
imp 8141 119
imp 21886 89
imp 21885 21887
imp 21888 89
imp 21889 89
imp 8891 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 2073 21895
imp 510 607
all 21897
imp 21898 209
imp 21898 89
imp 21900 119
imp 21901 89
imp 21899 21902
imp 21903 89
imp 21904 89
imp 7694 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 14104 21910
all 21911
spec 624 127 2588
spec 21912 17 21913
spec 21896 5 21914
mp 14088 21915 2588
imp 9309 89
imp 21917 89
imp 8891 21918
imp 21919 89
imp 21920 89
all 21921
imp 8496 209
imp 8497 119
imp 21924 89
imp 21923 21925
imp 21926 89
imp 21927 89
imp 8494 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
imp 6227 21933
imp 5169 587
imp 21935 89
imp 21936 89
imp 386 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 5196 209
imp 5198 119
imp 21947 89
imp 21946 21948
imp 21949 89
imp 21950 89
imp 21945 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 5488 21956
all 21957
spec 624 142 2588
spec 21958 127 21959
spec 21934 5 21960
mp 13975 21961 2588
= 127 17
mp 9309 2588 9436
intro 21964
dne 21965
mp 8141 21966 2588
subst 1222 17 1 21967 6127
imp 8114 2507
imp 21969 89
imp 21970 89
imp 386 21971
imp 21972 89
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
all 21977
imp 21978 89
= 2434 3508
imp 21980 89
all 21981
imp 21982 89
+ 3513 255
= 17 21984
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
imp 21983 21989
imp 21990 89
imp 21991 89
imp 8470 21992
imp 21993 89
imp 21994 89
imp 386 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
imp 8494 1454
imp 22003 22004
imp 9703 119
imp 9349 22006
all 22007
spec 22008 5 2588
spec 22005 1 22009
mp 21979 22010 2588
mp 8891 22011 2588
subst 1454 1 17 21968 22012
imp 8140 9018
imp 8141 1453
imp 22015 89
imp 22014 22016
mp 22015 2588 2588
intro 22018
intro 22019
mp 22017 2588 22020
intro 22021
dne 22022
mp 8141 22023 2588
subst 13382 5 17 22013 22024
mp 21963 2588 22025
intro 22026
mp 9309 2588 9536
intro 22028
dne 22029
mp 8140 22030 2588
subst 1222 17 208 22031 6127
= 183 208
subst 22033 5 1 22012 3375
subst 3414 208 17 22032 22034
mp 22014 2588 2588
intro 22036
intro 22037
mp 22017 2588 22038
intro 22039
dne 22040
mp 8140 22041 2588
subst 13382 6 17 22035 22042
mp 21963 2588 22043
intro 22044
mp 8141 22027 22045
intro 22046
dne 22047
intro 22048
mp 21917 2588 2588
intro 22050
intro 22051
mp 21919 2588 22052
intro 22053
dne 22054
mp 21917 22049 22055
intro 22056
mp 8891 2588 2588
intro 22058
intro 22059
mp 21919 2588 22060
intro 22061
dne 22062
mp 8891 22057 22063
intro 22064
mp 21920 22065 2588
mp 21963 2588 22066
intro 22067
gen 22068
mp 21922 21962 22069
intro 22070
dne 22071
intro 22072
mp 21879 2588 2588
intro 22074
intro 22075
mp 21881 2588 22076
intro 22077
dne 22078
mp 21879 22073 22079
intro 22080
mp 6574 2588 2588
intro 22082
intro 22083
mp 21881 2588 22084
intro 22085
dne 22086
mp 6574 22081 22087
intro 22088
mp 21882 22089 2588
mp 37 2588 22090
intro 22091
gen 22092
mp 21884 21916 22093
intro 22094
dne 22095
intro 22096
intro 22097
gen 22098
gen 22099
intro 22100
gen 22101
mp 21845 21874 22102
gen 22103
mp 655 21839 22104
intro 22105
imp 21884 89
imp 8140 6116
imp 8141 11379
imp 22109 89
imp 22108 22110
imp 22111 89
imp 22112 89
imp 8891 22113
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
s 20363
= 7 22119
imp 22120 89
all 22121
imp 22122 89
* 1 22119
+ 22124 5
= 127 22125
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 22123 22130
imp 22131 89
imp 22132 89
all 22133
imp 14405 89
all 22135
imp 22136 89
all 22137
spec 498 5 2588
spec 22138 1 22139
spec 496 127 22140
imp 8496 10389
imp 8497 13382
imp 22143 89
imp 22142 22144
imp 22145 89
imp 22146 89
imp 8494 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
spec 22150 1 2588
= 142 379
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
imp 377 22158
imp 22159 89
= 500 315
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
imp 313 22165
imp 22166 89
= 500 414
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
imp 412 22172
imp 22173 89
imp 1881 22174
= 500 428
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 427 22180
imp 22181 89
imp 1883 22182
imp 22183 89
imp 22175 22184
imp 22185 89
imp 22167 22186
imp 1830 22187
all 22188
all 22189
= 184 1850
imp 22191 89
all 22192
imp 22193 89
+ 1855 17
= 142 22195
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 22194 22200
imp 22201 89
imp 22202 89
imp 22190 22203
imp 22204 89
imp 22205 89
imp 22160 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
spec 8889 17 2588
= 371 14484
imp 22213 89
all 22214
imp 22215 89
+ 14489 0
= 127 22217
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 22216 22222
imp 22223 89
* 406 142
s 22225
= 405 22226
imp 22227 89
all 22228
imp 22229 89
* 1 22226
+ 22231 6
= 255 22232
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 22230 22237
imp 22238 89
imp 561 22239
= 7 22226
imp 22241 89
all 22242
imp 22243 89
+ 22231 5
= 255 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22244 22250
imp 22251 89
imp 563 22252
imp 22253 89
imp 22240 22254
imp 22255 89
imp 1045 22256
imp 554 22257
all 22258
all 22259
imp 22260 22133
imp 22261 89
imp 22262 89
imp 22224 22263
imp 22264 89
spec 22209 5 2588
mp 22224 2588 2588
= 444 1934
imp 22268 89
all 22269
imp 22270 89
* 1079 255
s 22272
= 405 22273
imp 22274 89
all 22275
imp 22276 89
* 1 22273
+ 22278 6
= 500 22279
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 22277 22284
imp 22285 89
imp 9417 22286
= 7 22273
imp 22288 89
all 22289
imp 22290 89
+ 22278 5
= 500 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 22291 22297
imp 22298 89
imp 9419 22299
imp 22300 89
imp 22287 22301
imp 22302 89
imp 15491 22303
imp 22271 22304
* 406 500
s 22306
= 405 22307
imp 22308 89
all 22309
imp 22310 89
* 1 22307
+ 22312 6
= 391 22313
imp 22314 89
all 22315
imp 22316 89
imp 22317 89
imp 22311 22318
imp 22319 89
imp 2551 22320
= 7 22307
imp 22322 89
all 22323
imp 22324 89
+ 22312 5
= 391 22326
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 22325 22331
imp 22332 89
imp 2553 22333
imp 22334 89
imp 22321 22335
imp 22336 89
imp 903 22337
imp 5110 22338
all 22339
spec 22340 5 2588
spec 22305 1 22341
= 13019 1115
imp 22343 89
all 22344
imp 22345 89
imp 15729 7935
imp 11430 22347
spec 16178 500 16179
spec 22348 501 22349
mp 554 22350 2588
spec 117 500 2588
mp 22346 22351 22352
mp 1119 22342 22353
mp 1045 22354 2588
intro 22355
intro 22356
gen 22357
gen 22358
mp 22260 2588 22359
mp 22132 22360 2588
intro 22361
mp 22262 22267 22362
intro 22363
mp 22265 22266 22364
intro 22365
mp 22211 22212 22366
intro 22367
mp 8891 2588 22368
* 1123 17
s 22370
= 405 22371
imp 22372 89
all 22373
imp 22374 89
* 1 22371
+ 22376 6
= 127 22377
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
imp 22375 22382
imp 22383 89
= 254 22371
imp 22385 89
all 22386
imp 22387 89
+ 22376 142
= 127 22389
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
imp 22388 22394
imp 22395 89
* 1942 127
s 22397
= 2434 22398
imp 22399 89
all 22400
imp 22401 89
* 1 22398
+ 22403 255
= 142 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 22402 22409
imp 22410 89
= 7 22398
imp 22412 89
all 22413
imp 22414 89
+ 22403 5
= 142 22416
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
imp 22415 22421
imp 22422 89
imp 22423 13382
imp 22411 22424
* 5114 142
s 22426
= 184 22427
imp 22428 89
all 22429
imp 22430 89
* 1 22427
+ 22432 17
= 255 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22431 22438
imp 22439 89
= 7 22427
imp 22441 89
all 22442
imp 22443 89
+ 22432 5
= 255 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22444 22450
imp 22451 89
imp 22452 119
imp 22440 22453
all 22454
imp 15491 119
imp 15479 22456
all 22457
all 22458
= 391 344
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 342 22464
imp 22465 89
= 391 356
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 355 22471
imp 22472 89
imp 22473 119
imp 22466 22474
all 22475
all 22476
all 22477
spec 369 17 2588
spec 22478 5 22479
spec 22459 253 22480
spec 22455 127 22481
spec 22425 208 22482
mp 22396 22483 2588
imp 8140 22384
= 7 22371
imp 22486 89
all 22487
imp 22488 89
+ 22376 5
= 127 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22489 22495
imp 22496 89
imp 8141 22497
imp 22498 89
imp 22485 22499
= 2434 256
imp 22501 89
all 22502
imp 22503 89
= 3452 501
imp 22505 89
all 22506
imp 22507 89
* 501 127
s 22509
= 7 22510
imp 22511 89
all 22512
imp 22513 89
* 1 22510
+ 22515 5
= 142 22516
imp 22517 89
all 22518
imp 22519 89
imp 22520 89
imp 22514 22521
imp 22522 89
= 405 22398
imp 22524 89
all 22525
imp 22526 89
+ 22403 6
= 142 22528
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
imp 22527 22533
imp 22534 89
imp 8496 22535
imp 8497 22423
imp 22537 89
imp 22536 22538
imp 22539 89
imp 22523 22540
imp 22508 22541
imp 1119 22257
all 22543
spec 22544 142 2588
spec 22542 1 22545
spec 107 253 2588
mp 22504 22546 22547
mp 22132 22548 2588
mp 22485 2588 2588
intro 22550
intro 22551
mp 22500 22549 22552
intro 22553
dne 22554
mp 8140 22555 2588
mp 22384 22484 22556
intro 22557
mp 22108 2588 22558
spec 22425 1 22482
mp 22396 22560 2588
mp 22498 2588 2588
intro 22562
intro 22563
mp 22500 22549 22564
intro 22565
dne 22566
mp 8141 22567 2588
mp 22497 22561 22568
intro 22569
mp 22109 22559 22570
intro 22571
mp 22112 22369 22572
intro 22573
mp 22115 22153 22574
intro 22575
mp 22152 2588 22576
intro 22577
gen 22578
mp 22134 22141 22579
intro 22580
dne 22581
intro 22582
mp 538 2588 2588
intro 22584
intro 22585
mp 540 2588 22586
intro 22587
dne 22588
mp 538 22583 22589
intro 22590
mp 522 2588 2588
intro 22592
intro 22593
mp 540 2588 22594
intro 22595
dne 22596
mp 522 22591 22597
intro 22598
mp 541 2588 2588
intro 22600
intro 22601
mp 543 2588 22602
intro 22603
dne 22604
mp 541 22599 22605
intro 22606
mp 543 2588 15225
intro 22608
dne 22609
mp 386 22607 22610
intro 22611
mp 544 22612 2588
mp 22118 2588 22613
intro 22614
gen 22615
mp 546 2588 22616
intro 22617
dne 22618
mp 22107 2588 22619
intro 22620
gen 22621
mp 549 2588 22622
intro 22623
dne 22624
intro 22625
gen 22626
gen 22627
gen 22628
mp 625 22106 22629
intro 22630
imp 331 89
all 22632
+ 851 5
= 22634 17
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 355 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
spec 487 4413 2588
spec 22644 17 22645
imp 363 89
all 22647
imp 22648 89
spec 22647 1 2588
= 22634 255
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
imp 355 22655
imp 22656 89
imp 22657 363
* 781 1
+ 22659 5
= 22660 500
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
imp 14264 22665
imp 22666 89
imp 22667 14273
all 22668
= 324 391
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
imp 313 22674
imp 22675 89
= 391 315
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
imp 313 22681
imp 22682 89
imp 22676 22683
all 22684
all 22685
spec 492 127 2588
spec 22686 17 22687
spec 22669 5 22688
spec 22658 1 22689
mp 331 22690 2588
mp 322 22650 22691
intro 22692
mp 22649 2588 22693
intro 22694
gen 22695
mp 22633 22646 22696
intro 22697
dne 22698
gen 22699
gen 22700
gen 22701
mp 499 22631 22702
intro 22703
mp 313 2588 2588
intro 22705
intro 22706
mp 330 2588 22707
intro 22708
dne 22709
mp 313 2588 22710
mp 328 2588 2588
intro 22712
intro 22713
mp 330 2588 22714
intro 22715
dne 22716
spec 346 1 2588
+ 16873 17
= 22719 42
= 851 343
spec 66 309 2588
spec 22721 1 22722
refl 324
law 22724
subst 22720 323 314 22723 22725
= 1 22719
subst 22727 324 142 2588 22725
subst 11641 324 315 22726 22728
mp 316 22718 22729
intro 22730
mp 348 2588 22731
intro 22732
gen 22733
mp 327 22717 22734
intro 22735
dne 22736
mp 319 22711 22737
intro 22738
intro 22739
gen 22740
gen 22741
gen 22742
gen 22743
mp 493 22704 22744
intro 22745
= 294 183
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
imp 293 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 486 22756
all 22757
= 13760 0
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 13759 22763
imp 22764 89
imp 22765 89
all 22766
imp 22767 89
ind 486
+ 58 0
= 22770 0
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
imp 475 22775
imp 22776 89
spec 22766 0 2588
* 208 0
+ 22779 0
= 22780 0
spec 22772 0 2588
* 6 0
+ 22783 0
= 22784 1
mul0 208
law 22786
add0 22779
law 22788
subst 22785 22779 0 22787 22789
mp 22781 22782 22790
intro 22791
mp 22774 21275 22792
intro 22793
mp 22777 22778 22794
intro 22795
mp 22768 22769 22796
+ 264 5
= 22798 276
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
imp 10736 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
mp 480 2588 2588
intro 22809
intro 22810
mp 482 2588 22811
intro 22812
dne 22813
+ 19931 5
= 22815 253
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 13786 22820
imp 22821 89
imp 22822 89
all 22823
imp 22824 89
= 6 276
imp 22826 89
= 7791 253
imp 22828 89
all 22829
imp 22830 89
+ 264 183
= 22832 276
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
imp 22831 22837
imp 22838 89
spec 22823 6 2588
imp 3414 89
imp 22841 7816
imp 7935 22842
spec 225 6 2588
spec 22843 276 22844
mp 16127 22845 2588
mp 22827 22846 2588
mp 22831 2588 22847
+ 281 6
= 22849 183
spec 22834 1 2588
+ 261 183
= 22852 1
s 294
+ 261 17
s 22855
= 22856 208
refl 22854
law 22858
subst 22857 294 17 2588 22859
addS 281 5
law 22861
subst 22853 22854 183 22860 22862
mp 22850 22851 22863
intro 22864
mp 22836 22848 22865
intro 22866
mp 22839 22840 22867
intro 22868
mp 22825 2588 22869
intro 22870
+ 264 0
= 22872 276
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 11589 22877
imp 22878 89
spec 22823 0 2588
spec 475 127 2588
mp 11589 2588 22881
* 276 208
+ 22883 0
= 22884 183
spec 22874 208 2588
* 253 6
+ 22887 0
= 22888 1
+ 281 276
+ 261 253
= 22891 1
+ 64 1
+ 64 183
= 22893 22894
= 1 253
subst 3373 6 276 2588 3375
refl 276
law 22898
subst 22896 276 6 22897 22899
+ 58 6
refl 22901
law 22902
subst 22895 6 276 22900 22903
subst 22892 22849 183 22863 22904
mulS 276 1
law 22906
add0 22883
law 22908
subst 22889 22883 22890 22907 22909
subst 22889 22890 183 22905 22910
mp 22885 22886 22911
intro 22912
mp 22876 22882 22913
intro 22914
mp 22879 22880 22915
intro 22916
mp 22825 2588 22917
intro 22918
mp 22827 22871 22919
intro 22920
dne 22921
mp 22825 2588 22922
intro 22923
gen 22924
mp 479 22814 22925
intro 22926
dne 22927
intro 22928
mp 293 2588 2588
intro 22930
intro 22931
mp 482 2588 22932
intro 22933
dne 22934
mp 293 22929 22935
mp 22808 2588 22936
intro 22937
gen 22938
mp 485 2588 22939
intro 22940
dne 22941
intro 22942
gen 22943
mp 22758 22797 22944
gen 22945
mp 488 22746 22946
intro 22947
gen 11945
mp 476 22948 22949
intro 22950
= 254 14484
imp 22952 89
all 22953
imp 22954 89
+ 14489 142
= 127 22956
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 22955 22961
imp 22962 89
imp 14497 11379
imp 22963 22964
= 184 14447
imp 22966 89
all 22967
imp 22968 89
+ 14452 17
= 142 22970
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
imp 22969 22975
imp 22976 89
= 7 14447
imp 22978 89
all 22979
imp 22980 89
+ 14452 5
= 142 22982
imp 22983 89
all 22984
imp 22985 89
imp 22986 89
imp 22981 22987
imp 22988 89
imp 22989 119
imp 22977 22990
all 22991
= 500 344
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
imp 342 22997
imp 22998 89
= 500 356
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
imp 355 23004
imp 23005 89
imp 23006 119
imp 22999 23007
all 23008
all 23009
all 23010
spec 369 5 2588
spec 23011 1 23012
spec 367 0 23013
spec 22992 17 23014
spec 22965 0 23015
mp 456 23016 2588
mp 386 23017 2588
intro 23018
mp 456 2588 2588
intro 23020
intro 23021
mp 458 2588 23022
intro 23023
dne 23024
mp 456 23019 23025
intro 23026
mp 443 2588 2588
intro 23028
intro 23029
mp 458 2588 23030
intro 23031
dne 23032
mp 443 23027 23033
intro 23034
mp 459 2588 2588
intro 23036
intro 23037
mp 461 2588 23038
intro 23039
dne 23040
mp 459 23035 23041
intro 23042
mp 461 2588 15225
intro 23044
dne 23045
mp 386 23043 23046
intro 23047
mp 462 23048 2588
mp 1221 2588 23049
intro 23050
gen 23051
mp 464 2588 23052
intro 23053
dne 23054
mp 1241 2588 23055
intro 23056
gen 23057
mp 467 2588 23058
intro 23059
dne 23060
intro 23061
gen 23062
gen 23063
mp 471 22951 23064
intro 23065
+ 851 17
= 23067 255
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 342 23072
imp 23073 89
+ 17032 127
= 23075 500
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 16854 23080
imp 23081 89
= 7 4315
imp 23083 89
all 23084
imp 23085 89
+ 17032 5
= 23087 500
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
imp 23086 23092
imp 23093 89
imp 23094 1454
imp 23082 23095
+ 17044 17
= 23097 391
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 16264 23102
imp 23103 89
= 7 16260
imp 23105 89
all 23106
imp 23107 89
+ 17044 5
= 23109 391
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 23108 23114
imp 23115 89
imp 23116 119
imp 23104 23117
all 23118
= 282 506
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
imp 280 23124
imp 23125 89
= 294 506
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
imp 293 23131
imp 23132 89
imp 23133 119
imp 23126 23134
all 23135
all 23136
spec 306 142 2588
spec 23137 308 23138
spec 23119 5 23139
spec 23096 1 23140
+ 16238 5
= 500 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
imp 23086 23147
imp 23148 89
imp 23149 23094
+ 17066 5
= 23151 391
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
imp 894 23156
imp 23157 89
imp 903 23158
all 23159
= 506 315
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
imp 313 23165
imp 23166 89
= 324 506
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
imp 313 23172
imp 23173 89
imp 23167 23174
all 23175
all 23176
spec 335 142 2588
spec 23177 127 23178
spec 23160 17 23179
spec 23150 5 23180
mp 351 23181 2588
mp 23074 23141 23182
spec 23150 1 23180
mp 363 23184 2588
mp 22657 23183 23185
intro 23186
intro 23187
gen 23188
gen 23189
gen 23190
gen 23191
gen 23192
mp 370 23066 23193
intro 23194
mp 321 2588 22707
intro 23196
dne 23197
mp 313 2588 23198
spec 23069 1 2588
= 22719 1
subst 23201 315 142 16798 22726
mp 325 23200 23202
intro 23203
mp 23071 2588 23204
intro 23205
gen 23206
mp 318 16791 23207
intro 23208
dne 23209
mp 328 23199 23210
intro 23211
intro 23212
gen 23213
gen 23214
gen 23215
gen 23216
mp 336 23195 23217
intro 23218
imp 266 89
all 23220
= 262 22855
= 5579 3387
= 142 127
imp 23223 23224
spec 11760 17 11761
spec 23225 261 23226
+ 20363 142
= 23228 1
= 500 1
+ 19931 127
+ 20363 127
= 23231 23232
= 444 256
imp 23234 89
all 23235
imp 23236 89
= 254 501
imp 23238 89
all 23239
imp 23240 89
+ 572 127
= 23242 500
+ 19931 142
= 23244 500
imp 23245 219
imp 23243 23246
imp 23241 23247
= 2434 1115
imp 23249 89
all 23250
imp 23251 89
+ 1849 142
= 23253 391
* 501 1
+ 23255 255
= 23256 391
imp 23257 219
imp 23254 23258
imp 23252 23259
all 23260
= 3452 1934
imp 23262 89
all 23263
imp 23264 89
+ 2492 255
= 23266 506
* 1115 1
+ 23268 17
= 23269 506
imp 23270 219
imp 23267 23271
imp 23265 23272
all 23273
all 23274
= 254 5106
imp 23276 89
all 23277
imp 23278 89
+ 3507 127
= 23280 555
* 1934 1
+ 23282 17
= 23283 555
imp 23284 219
imp 23281 23285
imp 23279 23286
all 23287
all 23288
all 23289
all 11690
spec 274 255 2588
spec 23291 142 23292
spec 23290 17 23293
spec 23275 127 23294
spec 23261 1 23295
spec 23248 5 23296
mp 23237 23297 2588
mp 266 23298 2588
mp 263 23299 2588
mp 123 3168 23300
= 2434 501
imp 23302 89
all 23303
imp 23304 89
= 23228 500
= 23231 500
imp 23307 727
imp 23306 23308
imp 23305 23309
= 3452 1115
imp 23311 89
all 23312
imp 23313 89
+ 1849 255
= 23315 391
+ 23255 142
= 23317 391
imp 23318 219
imp 23316 23319
imp 23314 23320
all 23321
= 11734 1934
imp 23323 89
all 23324
imp 23325 89
+ 2492 500
= 23327 506
imp 23328 23271
imp 23326 23329
all 23330
all 23331
spec 23290 127 23293
spec 23332 17 23333
spec 23322 5 23334
spec 23310 1 23335
mp 260 23336 2588
mp 263 23337 2588
mp 266 23338 2588
mp 219 23301 23339
subst 1242 5 1 23340 3184
subst 1153 1 5 23341 3145
refl 22855
law 23343
subst 23233 5 1 23342 23344
= 1 23242
refl 265
law 23347
subst 23346 265 255 2588 23348
subst 23230 265 22855 23345 23349
subst 23229 255 22855 23350 2588
mp 23222 23227 23351
mp 21963 2588 23352
intro 23353
gen 23354
mp 23221 2588 23355
intro 23356
dne 23357
mp 37 2588 23358
intro 23359
gen 23360
mp 285 2588 23361
intro 23362
dne 23363
intro 23364
mp 298 2588 2588
intro 23366
intro 23367
mp 300 2588 23368
intro 23369
dne 23370
mp 298 23365 23371
intro 23372
mp 300 2588 22932
intro 23374
dne 23375
mp 293 23373 23376
intro 23377
mp 301 23378 2588
intro 23379
mp 286 2588 2588
intro 23381
intro 23382
mp 288 2588 23383
intro 23384
dne 23385
mp 286 23380 23386
intro 23387
intro 13802
intro 23389
mp 288 2588 23390
intro 23391
dne 23392
mp 280 23388 23393
intro 23394
mp 289 23395 2588
intro 23396
intro 23397
gen 23398
gen 23399
gen 23400
gen 23401
mp 307 23219 23402
intro 23403
s 23228
+ 23405 1
= 23406 23228
imp 23407 89
all 23408
imp 23409 89
spec 196 262 2588
+ 23242 1
= 23412 23228
imp 23413 89
all 23414
imp 23415 89
= 23406 23242
imp 23417 89
all 23418
imp 23419 89
+ 22509 255
s 23421
+ 23422 1
* 501 17
+ 23424 142
= 23423 23425
imp 23426 89
all 23427
imp 23428 89
+ 23425 1
= 23430 5
imp 23431 89
all 23432
imp 23433 89
= 23423 5
imp 23435 89
all 23436
imp 23437 89
imp 23434 23438
imp 23429 23439
* 1115 142
+ 23441 500
s 23442
+ 23443 1
= 23444 17
imp 23445 89
all 23446
imp 23447 89
= 23444 5
imp 23449 89
all 23450
imp 23451 89
imp 123 23452
imp 23448 23453
all 23454
s 262
spec 140 23456 2588
spec 23455 265 23457
spec 23440 262 23458
+ 20363 256
+ 23460 1
= 23461 23242
imp 23462 89
all 23463
imp 23464 89
= 23406 23460
imp 23466 89
all 23467
imp 23468 89
+ 22509 501
= 23423 23470
imp 23471 89
all 23472
imp 23473 89
+ 23470 1
= 23475 5
imp 23476 89
all 23477
imp 23478 89
imp 23479 23438
imp 23474 23480
spec 23455 22891 23457
spec 23481 265 23482
+ 20363 253
+ 23484 1
= 23485 23460
imp 23486 89
all 23487
imp 23488 89
= 23406 23484
imp 23490 89
all 23491
imp 23492 89
+ 22509 256
= 23423 23494
imp 23495 89
all 23496
imp 23497 89
+ 23494 1
= 23499 5
imp 23500 89
all 23501
imp 23502 89
imp 23503 23438
imp 23498 23504
+ 261 276
spec 23455 23506 23457
spec 23505 22891 23507
= 23456 23506
= 23405 1
imp 23510 23438
spec 125 23456 2588
spec 23511 23506 23512
= 1 23484
addS 261 127
law 23515
refl 23506
law 23517
subst 23514 23506 23456 23516 23518
mp 23509 23513 23519
mp 23493 23508 23520
+ 20363 1
= 23522 20363
imp 23523 89
all 23524
imp 23525 89
+ 22509 1
= 23527 22509
imp 23528 89
all 23529
imp 23530 89
+ 22509 5
= 23499 23532
imp 23533 89
all 23534
imp 23535 89
imp 11822 23536
imp 23531 23537
+ 23441 1
= 23539 23441
imp 23540 89
all 23541
imp 23542 89
+ 23441 17
+ 23544 1
+ 23441 5
= 23545 23546
imp 23547 89
all 23548
imp 23549 89
imp 123 23550
imp 23543 23551
all 23552
+ 15077 1
= 23554 127
imp 23555 89
all 23556
imp 23557 89
+ 15077 17
+ 23559 1
= 23560 150
imp 23561 89
all 23562
imp 23563 89
imp 123 23564
imp 23558 23565
all 23566
all 23567
spec 159 261 2588
spec 23568 261 23569
spec 23553 276 23570
spec 23538 253 23571
spec 107 261 2588
mp 23526 23572 23573
mp 260 23574 2588
mp 23489 23521 23575
mp 23469 23483 23576
+ 572 1
= 23578 23242
imp 23579 89
all 23580
imp 23581 89
= 23461 572
imp 23583 89
all 23584
imp 23585 89
= 23475 23424
imp 23587 89
all 23588
imp 23589 89
+ 23424 1
= 23591 5
imp 23592 89
all 23593
imp 23594 89
imp 23595 23479
imp 23590 23596
+ 23441 1115
+ 23598 1
= 23599 17
imp 23600 89
all 23601
imp 23602 89
= 23599 5
imp 23604 89
all 23605
imp 23606 89
imp 123 23607
imp 23603 23608
all 23609
spec 140 22891 2588
spec 23610 264 23611
spec 23597 265 23612
* 256 183
+ 23614 1
= 23615 572
imp 23616 89
all 23617
imp 23618 89
= 23461 23614
imp 23620 89
all 23621
imp 23622 89
* 501 276
= 23475 23624
imp 23625 89
all 23626
imp 23627 89
+ 23624 1
= 23629 5
imp 23630 89
all 23631
imp 23632 89
imp 23633 23479
imp 23628 23634
spec 23610 22887 23611
spec 23635 264 23636
= 22891 22887
= 23460 1
imp 23639 23479
spec 125 22891 2588
spec 23640 22887 23641
= 1 23614
mulS 253 5
law 23644
refl 22887
law 23646
subst 23643 22887 22891 23645 23647
mp 23638 23642 23648
mp 23623 23637 23649
= 23629 1849
imp 23651 89
all 23652
imp 23653 89
imp 7935 23654
imp 22508 23655
= 11734 1115
imp 23657 89
all 23658
imp 23659 89
* 1115 17
+ 23661 1
= 23662 2492
imp 23663 89
all 23664
imp 23665 89
imp 123 23666
imp 23660 23667
all 23668
= 14977 127
imp 23670 89
all 23671
imp 23672 89
* 1934 17
+ 23674 1
= 23675 163
imp 23676 89
all 23677
imp 23678 89
imp 123 23679
imp 23673 23680
all 23681
all 23682
spec 172 253 2588
spec 23683 253 23684
spec 23669 6 23685
spec 23656 1 23686
mp 22504 23687 22547
mp 201 23688 2588
mp 23619 23650 23689
mp 23586 23613 23690
= 265 265
spec 23580 17 2588
mp 23692 23693 23348
intro 23694
mp 23582 23691 23695
mp 23465 23577 23696
mp 23420 23459 23697
= 265 262
= 23242 1
imp 23700 23434
spec 125 265 2588
spec 23701 262 23702
= 1 23228
refl 262
law 23705
subst 23704 262 255 2588 23706
subst 23700 255 262 23707 2588
mp 23699 23703 23708
mp 23416 23698 23709
mp 23410 23411 23710
intro 23711
imp 219 89
spec 251 1 2588
spec 250 5 23714
mp 23713 23715 2588
mp 201 23712 23716
intro 23717
dne 23718
intro 23719
intro 23720
intro 23721
gen 23722
gen 23723
gen 23724
gen 23725
gen 23726
gen 23727
mp 275 23404 23728
intro 23729
imp 1153 89
spec 224 5 19163
mp 219 23732 13513
spec 21463 1 21464
subst 1153 1 5 2588 3145
mp 119 23734 23735
mp 123 2588 23736
intro 23737
mp 23731 23733 23738
intro 23739
gen 23740
gen 23741
mp 252 23730 23742
intro 23743
imp 132 89
= 236 235
= 235 10398
imp 23747 10788
imp 19791 23748
= 10398 236
imp 23750 1453
imp 16928 23751
all 23752
spec 241 5 2588
spec 23753 17 23754
spec 23749 1 23755
imp 21306 772
spec 221 17 2588
spec 23757 5 23758
mp 23745 23759 2588
mp 779 23756 23760
= 1 6244
refl 235
law 23763
subst 23762 235 236 2588 23764
mp 23746 23761 23765
subst 1242 5 17 23766 3184
mp 37 2588 23767
intro 23768
= 10398 235
imp 23770 21963
imp 147 23771
* 142 208
= 23773 236
imp 23774 11401
imp 7985 23775
all 23776
spec 241 17 2588
spec 23777 5 23778
spec 23772 1 23779
mp 132 23780 2588
mp 237 23781 2588
mp 37 2588 23782
intro 23783
mp 23745 23769 23784
intro 23785
dne 23786
intro 23787
gen 23788
gen 23789
gen 23790
mp 245 23744 23791
intro 23792
= 20950 0
= 142 143
= 1 17610
refl 4868
law 23797
subst 23796 4868 127 11137 23798
subst 23795 0 1 3204 23799
subst 13382 128 17 2588 23800
intro 23801
= 22893 0
= 6393 0
imp 23804 206
spec 233 64 2588
spec 23805 1 23806
+ 3358 5
= 23808 1
= 1 21315
mulS 1 5
law 23811
refl 20950
law 23813
subst 23810 20950 22893 23812 23814
subst 23809 20950 0 2588 23815
mp 23803 23807 23816
mp 206 23802 23817
intro 23818
+ 6244 20950
+ 6244 0
= 23820 23821
+ 1 21315
= 23823 3090
= 21315 0
imp 23824 23825
+ 1 21320
= 23827 13
= 21320 5
imp 23828 23829
all 23830
spec 46 20950 2588
spec 23831 0 23832
spec 23826 6244 23833
* 142 183
+ 23835 21315
= 23836 1
* 128 6
* 5335 183
= 23839 1
* 17 6
* 127 183
= 23842 1
+ 23835 0
= 1 23844
add0 6244
law 23846
refl 23821
law 23848
subst 23845 23821 6244 23847 23849
= 1 23835
refl 6244
law 23852
subst 23851 6244 23841 2588 23853
subst 23843 6244 23821 23850 23854
= 23839 6246
refl 23838
law 23857
subst 23856 128 17 2588 23858
subst 23840 23841 23821 23855 23859
+ 4344 127
+ 64 23861
+ 1 23862
= 1 23839
* 3387 3381
* 5604 3383
= 23866 1
+ 6262 23861
+ 6264 1
= 23869 6394
spec 22 64 5623
spec 23870 23861 23871
* 127 3381
+ 6301 23873
* 142 3383
+ 6304 23875
= 23876 1
+ 6262 23873
+ 6264 23875
= 23879 23869
= 23875 1
spec 5580 4344 5581
+ 2732 163
+ 9997 161
= 23884 1
+ 127 163
+ 142 161
= 23887 143
refl 23886
law 23889
subst 23888 163 4344 7431 23890
= 23884 20300
spec 53 127 2588
refl 23883
law 23894
subst 23892 2732 127 23893 23895
subst 23885 23886 4345 23891 23896
* 142 371
+ 9997 1344
= 23898 23899
spec 20091 51 20092
spec 23900 5 23901
subst 23881 23883 4345 23897 23902
subst 23881 4345 23861 23882 23903
refl 23878
law 23905
subst 23880 23873 23861 23904 23906
+ 1 23875
= 23876 23908
refl 23874
law 23910
subst 23909 6301 6262 6324 23911
subst 23877 23878 23868 23907 23912
* 5604 1
+ 59 1344
= 23914 23915
spec 79 127 17520
spec 23916 3381 23917
subst 23867 23874 23868 23913 23918
subst 23867 23868 23863 23872 23919
* 3387 6
* 5604 183
= 23922 23914
refl 23921
law 23924
subst 23923 6 3381 3435 23925
subst 23856 128 3387 5582 23858
subst 23840 23921 23865 23926 23927
subst 23840 23865 23863 23920 23928
subst 23864 23838 23863 23929 23858
+ 23861 6262
+ 1570 142
+ 23932 6264
= 23933 1
+ 64 127
+ 1 23935
+ 4344 23936
+ 3358 142
+ 5 23938
+ 1570 23939
= 23940 1
+ 4344 23935
+ 1 23942
+ 1570 23938
+ 5 23944
= 23945 8
+ 1570 6393
+ 3358 7358
= 23947 23948
spec 7373 64 7374
spec 23949 127 23950
refl 23943
law 23952
subst 23946 23942 23862 23951 23953
spec 7373 1 7374
spec 19312 23935 23955
subst 23941 23943 23863 23954 23956
+ 127 6262
+ 4344 23958
+ 142 6264
+ 1570 23960
= 23961 7358
= 23960 1
+ 127 64
+ 1 23964
+ 142 3358
+ 5 23966
= 23967 8
spec 5580 64 5581
refl 23965
law 23970
subst 23968 23964 23935 23969 23971
spec 5318 64 17833
subst 23963 23965 23936 23972 23973
refl 23959
law 23975
subst 23962 23958 23936 23974 23976
+ 23932 1
+ 1570 143
= 23978 23979
+ 2234 5
+ 23981 1
= 23982 7369
all 23983
spec 23 4344 2588
spec 23984 127 23985
spec 23980 6262 23986
subst 23934 23959 23937 23977 23987
subst 23934 23937 23863 23957 23988
+ 23861 20950
+ 23932 21315
= 23991 23978
= 21315 1
= 21315 59
subst 23994 6 3381 3435 23814
subst 23993 6301 6262 6324 23995
refl 23990
law 23997
subst 23992 20950 6262 23996 23998
= 23836 23823
= 23835 1
= 23835 1344
subst 24002 6 3381 3435 23853
subst 24001 23873 23861 23904 24003
refl 23820
law 24005
subst 24000 6244 23861 24004 24006
subst 23837 23990 23931 23999 24007
subst 23837 23931 23863 23989 24008
subst 23837 23863 23838 23930 24009
subst 23837 23838 23821 23860 24010
mp 23822 23834 24011
mp 23794 23819 24012
mp 21963 2588 24013
intro 24014
gen 24015
mp 131 2588 24016
intro 24017
dne 24018
intro 24019
intro 24020
gen 24021
gen 24022
gen 24023
mp 242 23793 24024
intro 24025
= 9543 0
= 208 0
imp 24027 24028
imp 232 24029
all 24030
= 3090 0
imp 24032 11900
ind 232
mp 24033 24034 11915
= 9 0
nz 8
law 24037
addS 5 1
law 24039
subst 9545 9543 9 24040 9549
subst 9542 9543 0 2588 24041
mp 24036 24038 24042
intro 24043
dne 24044
intro 24045
intro 24046
gen 24047
mp 24031 24035 24048
gen 24049
mp 234 24026 24050
intro 24051
spec 16178 1 16179
spec 7937 5 24053
spec 14862 1 14863
mp 123 24055 2588
mp 202 24056 2588
mp 201 24054 24057
mp 219 24058 2588
mp 16164 16165 24059
intro 24060
dne 24061
intro 24062
intro 24063
gen 24064
gen 24065
mp 230 24052 24066
intro 24067
mp 207 21226 2588
= 254 127
imp 24070 89
all 24071
imp 24072 89
spec 24071 1 2588
+ 253 5
= 24075 1
= 1 148
refl 150
law 24078
subst 24077 150 17 2588 24079
subst 1222 17 150 24080 6127
= 24075 143
+ 5258 1
+ 5311 5
= 24084 1
+ 5311 1
= 24086 5587
spec 6295 127 6296
spec 24087 1 24088
subst 24085 5314 5571 5585 24089
= 24075 13
refl 444
law 24092
subst 24091 276 5258 18377 24093
subst 24076 24083 5571 24090 24094
subst 24076 5571 5568 5602 24095
subst 24082 208 5 13755 24096
subst 24076 150 17 24081 24097
mp 7928 24074 24098
intro 24099
mp 24073 2588 24100
intro 24101
gen 24102
mp 211 24069 24103
intro 24104
dne 24105
mp 7931 2588 24106
intro 24107
= 127 128
subst 24109 0 1 3204 4874
subst 11379 25 5 2588 24110
mp 37 2588 24111
intro 24112
dne 24113
mp 7931 2588 24114
intro 24115
mp 207 24108 24116
intro 24117
dne 24118
mp 7931 2588 24119
intro 24120
gen 24121
mp 122 2588 24122
intro 24123
dne 24124
intro 24125
intro 24126
gen 24127
gen 24128
mp 226 24068 24129
intro 24130
imp 201 89
= 8 183
imp 24133 89
all 24134
imp 24135 89
imp 24132 24136
all 24137
imp 221 24138
all 24139
imp 112 89
imp 24141 1194
all 24142
ind 221
mp 112 2588 8007
intro 24145
dne 24146
intro 24147
gen 24148
mp 24143 24144 24149
spec 189 17 7942
spec 23757 1 2588
imp 936 11617
spec 190 17 2588
spec 24153 1 24154
mp 136 24155 2588
subst 11593 208 5 13755 24156
mp 7931 2588 24157
intro 24158
mp 735 24152 24159
mp 727 24151 24160
subst 21302 208 5 13755 24161
mp 10652 2588 24162
intro 24163
gen 24164
mp 211 24069 24165
intro 24166
dne 24167
mp 24136 2588 24168
intro 24169
spec 112 6 2588
subst 21235 0 1 3204 24171
mp 24136 2588 24172
intro 24173
mp 207 24170 24174
intro 24175
dne 24176
intro 24177
gen 24178
intro 24179
gen 24180
mp 24140 24150 24181
mp 222 24131 24182
intro 24183
imp 24028 89
= 6 208
imp 24186 89
all 24187
imp 24188 89
imp 24185 24189
imp 213 24190
all 24191
imp 11900 89
= 0 208
imp 24194 89
all 24195
imp 24196 89
imp 24193 24197
ind 213
mp 11900 2588 8010
intro 24200
dne 24201
intro 24202
mp 24198 24199 24203
= 208 208
spec 24187 1 2588
refl 208
law 24207
mp 24205 24206 24208
intro 24209
intro 24210
intro 24211
gen 24212
mp 24192 24204 24213
mp 214 24184 24214
intro 24215
mp 201 24054 2588
spec 125 1 2588
spec 124 5 24218
subst 1242 5 1 2588 3184
mp 1153 24219 24220
mp 219 24217 24221
mp 16164 16165 24222
intro 24223
intro 24224
gen 24225
gen 24226
mp 205 24216 24227
intro 24228
nz 1
law 24230
= 9543 3092
= 6449 3090
imp 24233 7835
+ 1 183
= 24235 13
= 183 5
imp 24236 24237
all 24238
spec 46 208 2588
spec 24239 0 24240
spec 24234 5 24241
subst 19797 5 3092 4878 2588
subst 9546 6382 7 19807 9551
subst 9546 7 3092 24243 24244
mp 24232 24242 24245
mp 24028 24231 24246
mp 89 2588 24247
intro 24248
gen 24249
mp 194 2588 24250
intro 24251
dne 24252
intro 24253
gen 24254
mp 197 24229 24255
intro 24256
spec 11647 1 2588
+ 276 5
= 24259 208
= 1 150
refl 25
law 24262
subst 24261 25 5 2588 24263
subst 1242 5 25 24264 3184
= 24259 1
+ 51 42
s 25
s 150
= 1 24269
= 24269 1
+ 42 51
+ 3368 51
= 24273 1
+ 1 3383
spec 5610 17 5612
+ 1 3418
+ 5 5287
= 24278 8
refl 24277
law 24280
subst 24279 3418 3383 5286 24281
+ 3368 1
= 24283 6280
spec 22 17 5623
spec 24284 51 24285
subst 24274 24277 24275 24282 24286
subst 24274 24275 24267 24276 24287
s 42
= 1 24273
+ 42 0
s 24291
+ 3368 0
s 24293
= 24294 208
add0 42
law 24296
refl 24292
law 24298
subst 24295 24291 42 24297 24299
addS 42 0
law 24301
subst 24274 24292 24289 24300 24302
refl 24272
law 24304
subst 24290 24272 24289 24303 24305
= 24269 208
refl 24268
law 24308
subst 24307 25 42 12822 24309
subst 24271 24289 24272 24306 24310
subst 24271 24272 24267 24288 24311
subst 24270 24268 24267 24312 24309
+ 5258 5
= 24314 1
+ 51 150
= 24316 371
refl 6291
law 24318
subst 24317 25 42 12822 24319
= 24083 5314
spec 6295 17 6296
spec 24321 1 24322
subst 24315 6291 24267 24320 24323
= 24259 13
refl 184
law 24326
subst 24325 183 3383 5301 24327
subst 24266 6290 24267 24324 24328
subst 24266 24267 24268 24313 24329
subst 24260 25 5 24265 24330
mp 185 24258 24331
intro 24332
mp 11649 2588 24333
intro 24334
gen 24335
mp 122 2588 24336
intro 24337
dne 24338
intro 24339
gen 24340
gen 24341
mp 191 24257 24342
intro 24343
spec 145 1 2588
+ 128 5
= 24346 18
= 5336 128
= 5335 127
imp 24348 24349
= 15646 8
= 15645 5
imp 24351 24352
all 24353
spec 40 128 2588
spec 24354 17 24355
spec 24350 5 24356
+ 5335 17
= 24358 1
+ 1 3368
+ 148 5
= 1 24361
= 24361 1
+ 5252 5
= 24364 1
+ 5 3387
spec 32 127 6284
+ 17 5335
= 24368 25
refl 6280
law 24370
subst 24369 128 3387 5582 24371
+ 5252 1
+ 17 143
= 24373 24374
spec 17357 127 17358
spec 24375 1 24376
subst 24365 6280 24366 24372 24377
subst 24365 24366 24360 24367 24378
= 24361 13
refl 174
law 24381
subst 24380 150 3368 13109 24382
subst 24363 24283 24360 24379 24383
subst 24362 174 24360 24384 24382
+ 3387 5
+ 5604 17
= 24387 1
+ 1 150
+ 5 148
= 24390 8
refl 24389
law 24392
subst 24391 150 3368 13109 24393
spec 5622 5 5624
subst 24388 24389 24360 24394 24395
= 24358 42
refl 24346
law 24398
subst 24397 128 3387 5582 24399
subst 24359 24386 24360 24396 24400
subst 24359 24360 174 24385 24401
subst 24359 174 18 2588 24402
mp 24347 24357 24403
mp 129 24345 24404
intro 24405
mp 147 2588 24406
intro 24407
gen 24408
mp 177 2588 24409
intro 24410
dne 24411
intro 24412
gen 24413
gen 24414
gen 24415
mp 182 24344 24416
intro 24417
+ 3477 1
= 24419 161
imp 24420 89
all 24421
imp 24422 89
+ 3698 1
= 24424 3477
imp 24425 89
all 24426
imp 24427 89
+ 4344 1344
+ 3477 24429
= 24430 161
spec 24426 24429 2588
+ 1570 64
+ 3698 24433
= 24434 3370
= 1 17250
refl 856
law 24437
subst 24436 856 142 2588 24438
subst 2767 142 856 24439 3378
* 17250 5
+ 1570 24441
+ 3698 24442
* 17250 1
= 24443 24444
= 1 5335
subst 24446 128 17 2588 5408
subst 1222 17 128 24447 6127
= 24443 1
+ 4344 2234
+ 10417 24450
+ 64 24451
* 856 128
* 17250 5335
= 1 24454
= 24454 1
+ 5 255
* 24457 3387
+ 17 500
* 24459 5604
= 24460 1
+ 64 4344
+ 10417 2234
+ 24462 24463
+ 3358 1570
+ 12545 4382
+ 24465 24466
= 24467 1
+ 4344 24463
+ 64 24469
+ 1570 24466
+ 3358 24471
= 24472 6393
+ 1570 17328
+ 12545 7358
= 24474 24475
spec 7373 10417 7374
spec 24476 2234 24477
refl 24470
law 24479
subst 24473 24469 24451 24478 24480
+ 24465 1
= 24482 23948
spec 6437 4344 6438
spec 24483 24463 24484
subst 24468 24470 24452 24481 24485
* 5 3387
* 255 3387
+ 24487 24488
* 17 5604
* 500 5604
+ 24490 24491
= 24492 1
+ 24462 24488
+ 24465 24491
= 24495 24482
= 24491 1
+ 1311 3477
+ 3584 3698
= 24499 1
+ 10417 3477
+ 12545 3698
= 24502 17328
spec 17894 127 17895
refl 24501
law 24505
subst 24503 3477 2234 24504 24506
+ 1 3698
= 24499 24508
refl 24498
law 24510
subst 24509 1311 10417 17896 24511
subst 24500 24501 24463 24507 24512
spec 13562 1 13563
spec 5853 127 24514
subst 24497 24498 24463 24513 24515
refl 24494
law 24517
subst 24496 24488 24463 24516 24518
+ 1 24491
= 24492 24520
= 24490 1
+ 59 4344
+ 69 1570
= 24524 7359
refl 24523
law 24526
subst 24525 59 64 19363 24527
spec 17463 1 17464
spec 72 127 24529
subst 24522 24523 24462 24528 24530
refl 24489
law 24532
subst 24521 24487 24462 24531 24533
subst 24493 24494 24464 24519 24534
* 24459 1
+ 70 2870
= 24536 24537
* 150 1
+ 701 59
= 24539 24540
all 24541
spec 80 5 2588
spec 24542 255 24543
spec 24538 3387 24544
subst 24461 24489 24464 24535 24545
subst 24461 24464 24452 24486 24546
* 24457 128
* 24459 5335
= 24549 24536
refl 24548
law 24551
subst 24550 128 3387 5582 24552
* 1 5335
= 24454 24554
spec 12891 5 12892
refl 24453
law 24557
subst 24555 856 24457 24556 24558
subst 24456 24548 24458 24553 24559
subst 24456 24458 24452 24547 24560
subst 24455 24453 24452 24561 24558
+ 10417 4344
+ 64 24563
+ 2234 24564
+ 12545 1570
+ 3358 24566
+ 4382 24567
= 24568 1
+ 2234 24563
+ 64 24570
+ 4382 24566
+ 3358 24572
= 24573 6393
= 24572 1
+ 2234 4344
+ 10417 24576
+ 4382 1570
+ 12545 24578
= 24579 17328
+ 4382 1
+ 1 4382
= 24581 24582
spec 15 2234 2588
spec 24583 4344 24584
refl 24577
law 24586
subst 24580 24576 24450 24585 24587
+ 4382 17328
+ 12545 24581
= 24589 24590
+ 2223 8
+ 2223 1
+ 5 24593
= 24592 24594
all 24595
spec 34 2234 2588
spec 24596 10417 24597
spec 24591 4344 24598
subst 24575 24577 24451 24588 24599
refl 24571
law 24601
subst 24574 24570 24451 24600 24602
+ 4382 6393
+ 3358 24581
= 24604 24605
spec 24596 64 24597
spec 24606 24563 24607
subst 24569 24571 24452 24603 24608
* 856 1
+ 4344 24610
+ 2234 24611
+ 4382 24442
= 24613 24581
= 24442 1
+ 64 10417
+ 4344 24616
+ 3358 12545
+ 1570 24618
= 24619 1
+ 4344 10417
+ 64 24621
+ 1570 12545
+ 3358 24623
= 24624 6393
spec 7360 10417 7361
refl 24622
law 24627
subst 24625 24621 24563 24626 24628
spec 23949 10417 23950
subst 24620 24622 24564 24629 24630
= 24442 7358
= 24441 1
* 24457 1
* 24459 5
= 24635 1
+ 59 1311
+ 69 3584
= 24638 1
+ 64 1311
+ 3358 3584
= 24641 6393
refl 24640
law 24643
subst 24642 1311 10417 17896 24644
= 24638 13533
refl 24637
law 24647
subst 24646 59 64 19363 24648
subst 24639 24640 24616 24645 24649
spec 24538 1 24544
subst 24636 24637 24616 24650 24651
= 24441 64
refl 24610
law 24654
subst 24653 856 24457 24556 24655
subst 24633 24634 24616 24652 24656
refl 24611
law 24658
subst 24632 24610 24616 24657 24659
subst 24615 24617 24564 24631 24660
refl 24612
law 24662
subst 24614 24611 24564 24661 24663
+ 1 24442
= 24443 24665
+ 3477 24611
refl 24667
law 24668
subst 24666 3477 2234 24504 24669
subst 24449 24612 24565 24664 24670
subst 24449 24565 24452 24609 24671
subst 24449 24452 24453 24562 24672
subst 24445 128 17 24448 24673
subst 24435 856 142 24440 24674
mp 24431 24432 24675
intro 24676
mp 24428 2588 24677
intro 24678
gen 24679
mp 131 2588 24680
intro 24681
dne 24682
mp 24423 2588 24683
intro 24684
gen 24685
mp 146 2588 24686
intro 24687
dne 24688
intro 24689
intro 24690
gen 24691
gen 24692
gen 24693
gen 24694
mp 173 24418 24695
intro 24696
+ 2185 1
= 24698 148
imp 24699 89
all 24700
imp 24701 89
+ 2188 1
= 24703 2185
imp 24704 89
all 24705
imp 24706 89
+ 2185 8
= 24708 148
spec 24705 8 2588
+ 2188 18
= 24711 3387
+ 17250 1
= 24711 24713
= 24711 1
+ 5 5308
+ 1 24716
+ 856 128
+ 17250 5335
= 1 24719
= 24719 1
+ 24457 3387
+ 24459 5604
= 24723 1
+ 1 5308
+ 5 24725
spec 32 5308 6284
+ 255 3387
+ 5 24728
+ 500 5604
+ 17 24730
= 24731 25
= 24730 1
+ 1 2185
+ 5 2188
= 24735 8
spec 12891 127 12892
refl 24734
law 24738
subst 24736 2185 5308 24737 24739
+ 391 8
+ 5 13019
= 24741 24742
all 24743
spec 34 255 2588
spec 24744 1 24745
spec 5278 127 24746
subst 24733 24734 24725 24740 24747
refl 24729
law 24749
subst 24732 24728 24725 24748 24750
+ 24459 1
+ 17 5276
= 24752 24753
spec 17357 255 17358
spec 24754 3387 24755
subst 24724 24729 24726 24751 24756
subst 24724 24726 24717 24727 24757
+ 24457 128
+ 24459 5335
= 24760 24752
refl 24759
law 24762
subst 24761 128 3387 5582 24763
+ 1 5335
= 24719 24765
refl 24718
law 24767
subst 24766 856 24457 24556 24768
subst 24721 24759 24722 24764 24769
subst 24721 24722 24717 24758 24770
subst 24720 24718 24717 24771 24768
+ 5308 13
+ 142 500
+ 24774 3793
= 24775 1
+ 1 24457
+ 127 24777
+ 5 24459
+ 142 24779
= 24780 1
+ 127 24457
+ 1 24782
+ 142 24459
+ 5 24784
= 24785 8
+ 142 25
= 24787 24374
spec 5592 5 5593
spec 24788 255 24789
refl 24783
law 24791
subst 24786 24782 24716 24790 24792
spec 5318 24457 17833
subst 24781 24783 24717 24793 24794
+ 255 13
+ 127 24796
+ 500 3793
+ 142 24798
= 24799 143
= 24798 1
+ 1 856
+ 5 17250
= 24803 8
refl 24802
law 24805
subst 24804 856 24457 24556 24806
spec 5278 5 24746
subst 24801 24802 24777 24807 24808
refl 24797
law 24810
subst 24800 24796 24777 24809 24811
+ 24774 1
+ 142 5276
= 24813 24814
= 13291 5589
all 24816
spec 23 127 2588
spec 24817 255 24818
spec 24815 13 24819
subst 24776 24797 24778 24812 24820
subst 24776 24778 24717 24795 24821
+ 5308 8
+ 24774 18
= 24824 24813
refl 24823
law 24826
subst 24825 8 13 6419 24827
+ 1 18
= 24711 24829
refl 24708
law 24831
subst 24830 2185 5308 24737 24832
subst 24715 24823 24773 24828 24833
subst 24715 24773 24717 24822 24834
subst 24715 24717 24718 24772 24835
subst 24714 128 17 24448 24836
subst 24712 856 142 24440 24837
mp 24709 24710 24838
intro 24839
mp 24707 2588 24840
intro 24841
gen 24842
mp 131 2588 24843
intro 24844
dne 24845
mp 24702 2588 24846
intro 24847
gen 24848
mp 146 2588 24849
intro 24850
dne 24851
intro 24852
intro 24853
gen 24854
gen 24855
gen 24856
gen 24857
mp 160 24697 24858
intro 24859
= 5316 17
spec 11634 8 2588
+ 255 18
= 24863 1
= 24863 13
= 1 15645
subst 24866 5335 127 2588 15778
subst 2271 127 5335 24867 6249
+ 1 5604
+ 15645 5
= 1 24870
= 24870 1
+ 15941 5
= 24873 1
+ 5 5579
spec 32 142 6284
+ 17 856
= 24877 25
spec 5266 1 5267
refl 5317
law 24880
subst 24878 143 5579 24879 24881
+ 15941 1
+ 17 5264
= 24883 24884
spec 17357 142 17358
spec 24885 1 24886
subst 24874 5317 24875 24882 24887
subst 24874 24875 24869 24876 24888
= 24870 13
spec 5266 5 5267
refl 5336
law 24892
subst 24890 5335 5604 24891 24893
subst 24872 5621 24869 24889 24894
subst 24871 5336 24869 24895 24893
+ 142 13
+ 255 3793
= 24898 1
+ 5 15645
= 24900 8
refl 24765
law 24902
subst 24901 5335 5604 24891 24903
spec 5279 1 5280
spec 5591 5 24905
subst 24899 24765 24869 24904 24906
= 24863 5264
refl 5316
law 24909
subst 24908 8 13 6419 24910
subst 24864 24897 24869 24907 24911
subst 24864 24869 5336 24896 24912
subst 24865 5335 127 24868 24913
subst 24864 128 17 24448 24914
mp 24861 24862 24915
intro 24916
mp 11636 2588 24917
intro 24918
gen 24919
mp 131 2588 24920
intro 24921
dne 24922
mp 16928 2588 24923
intro 24924
gen 24925
mp 131 2588 24926
intro 24927
dne 24928
intro 24929
intro 24930
gen 24931
gen 24932
gen 24933
mp 141 24860 24934
intro 24935
= 3092 1
spec 121 0 2588
= 3421 1
subst 24939 5 1 2588 3425
mp 24937 24938 24940
intro 24941
intro 24942
gen 24943
gen 24944
mp 126 24936 24945
intro 24946
= 3084 208
spec 115 51 2588
subst 1151 208 371 3106 24208
subst 3089 371 208 24950 3086
mp 24948 24949 24951
intro 24952
gen 24953
mp 118 24947 24954
intro 24955
spec 110 1 2588
mp 3 24957 6104
intro 24958
gen 24959
mp 113 24956 24960
intro 24961
= 3090 1
spec 105 0 2588
mp 24963 24964 3096
intro 24965
gen 24966
mp 108 24962 24967
intro 24968
* 1 0
= 24970 0
spec 100 0 2588
mul0 1
law 24973
mp 24971 24972 24974
intro 24975
gen 24976
mp 103 24969 24977
intro 24978
spec 95 1 2588
mp 56 24980 17957
intro 24981
gen 24982
mp 98 24979 24983
intro 24984
spec 90 51 2588
mp 53 24986 2677
intro 24987
gen 24988
mp 93 24985 24989
intro 24990
* 69 208
* 17 236
= 24992 24993
imp 84 24994
all 24995
* 59 0
* 5 24970
= 24997 24998
ind 84
* 69 0
= 25001 1
= 6062 70
= 1 6061
refl 24970
law 25005
subst 25004 24970 0 24974 25006
subst 25003 0 24970 25007 6067
subst 4793 6061 24998 25008 6068
mul0 59
law 25010
subst 25002 0 24998 25009 25011
mp 24999 25000 25012
* 757 6
= 25014 1
+ 82 69
* 757 5
+ 25017 757
= 25018 1
+ 83 69
+ 20434 757
= 25021 1
+ 59 5
* 17 25023
+ 69 17
* 127 25025
= 25026 701
= 1 23841
mulS 5 1
law 25029
refl 236
law 25031
subst 25028 236 25023 25030 25032
refl 25024
law 25034
subst 25027 25023 236 25033 25035
= 1 25026
* 127 1207
+ 20434 701
= 25038 25039
spec 18226 59 18227
spec 25040 5 25041
subst 25037 25024 25020 25042 25035
subst 25022 25024 24993 25036 25043
= 25018 19610
refl 25016
law 25046
subst 25045 82 83 2588 25047
subst 25019 25020 24993 25044 25048
mulS 69 1
law 25050
subst 25015 25016 24993 25049 25051
intro 25052
gen 25053
mp 24996 25013 25054
gen 25055
gen 25056
mp 87 24991 25057
intro 25058
* 2134 5
= 25060 1
* 1 18
* 5 2134
= 25063 1
+ 4341 64
+ 4344 3358
= 25066 1
+ 70 64
+ 163 3358
= 25069 7963
spec 66 1 2588
spec 65 5 25071
refl 25068
law 25073
subst 25070 64 59 25072 25074
= 25066 4422
spec 65 17 25071
refl 25065
law 25078
subst 25076 4341 70 25077 25079
subst 25067 25068 77 25075 25080
* 5 128
+ 4344 59
= 25082 25083
spec 73 17 6321
spec 25084 5 25085
subst 25064 25065 77 25081 25086
* 2134 1
* 1 2134
= 25088 25089
spec 66 18 2588
spec 25090 1 25091
subst 25061 25062 77 25087 25092
gen 25093
gen 25094
gen 25095
mp 81 25059 25096
intro 25097
* 17 9543
+ 69 235
= 25099 25100
imp 72 25101
all 25102
* 5 3090
+ 59 6061
= 25104 25105
ind 72
* 17 3092
= 25108 1
= 69 1
+ 59 0
+ 69 0
= 25112 1207
refl 25111
law 25114
subst 25113 0 6061 6068 25115
= 1 25112
add0 59
law 25118
subst 25117 25111 59 25119 25115
subst 25110 25111 25105 25116 25120
= 25108 70
refl 25104
law 25123
subst 25122 3090 1 3096 25124
subst 25109 59 25105 25121 25125
mp 25106 25107 25126
* 127 9544
= 25128 1
* 17 9
* 127 9531
= 25131 1
+ 68 17
* 127 18
+ 25134 127
= 25135 1
+ 71 17
+ 757 163
+ 25138 127
= 25139 1
+ 70 17
+ 69 25141
+ 163 127
+ 757 25143
= 25144 1407
mulS 17 1
law 25146
subst 23762 235 25141 25147 23764
refl 25142
law 25149
subst 25145 25141 235 25148 25150
+ 25138 1
+ 757 7963
= 25152 25153
+ 11382 1
+ 1438 8
= 25155 25156
all 25157
spec 23 69 2588
spec 25158 70 25159
spec 25154 17 25160
subst 25140 25142 25100 25151 25161
= 25135 3387
refl 25133
law 25164
subst 25163 68 71 2588 25165
subst 25136 25137 25100 25162 25166
mulS 17 8
law 25168
subst 25132 25133 25100 25167 25169
= 25128 701
refl 25099
law 25172
subst 25171 9543 9 24040 25173
subst 25129 25130 25100 25170 25174
intro 25175
gen 25176
mp 25103 25127 25177
gen 25178
gen 25179
mp 75 25098 25180
intro 25181
= 236 4413
imp 65 25183
all 25184
= 24970 48
ind 65
= 6061 1
subst 25188 0 48 4306 24974
mp 25186 25187 25189
= 23841 1
= 25025 1
spec 62 1 2588
spec 61 5 25193
subst 4416 4413 4415 25194 4433
= 25025 42
refl 25023
law 25197
subst 25196 59 64 2588 25198
subst 25192 4415 4413 25195 25199
subst 25191 25023 4413 25200 25030
intro 25201
gen 25202
mp 25185 25190 25203
gen 25204
mp 67 25182 25205
intro 25206
* 6 208
+ 236 208
= 25208 25209
imp 61 25210
all 25211
+ 24970 0
= 22779 25213
ind 61
= 22783 1
+ 6061 0
= 1 25217
add0 24970
law 25219
refl 25213
law 25221
subst 25218 25213 24970 25220 25222
subst 4793 24970 25213 25223 25007
subst 25216 0 25213 25224 22787
mp 25214 25215 25225
* 183 6
= 25227 1
+ 11661 183
= 25229 1
+ 60 6
+ 69 5
+ 25232 183
= 25233 1
+ 60 5
s 25235
+ 25232 17
s 25237
= 25238 1
+ 25023 1
s 25240
+ 25025 5
s 25242
= 25243 1
+ 25023 208
+ 25025 6
= 25246 6449
refl 25245
law 25248
subst 25247 25023 236 25033 25249
= 1 25246
addS 25023 1
law 25252
subst 25251 25245 25241 25253 25249
subst 25244 25245 25209 25250 25254
= 25238 208
+ 25232 1
+ 1207 5
= 25257 25258
+ 839 1
+ 1407 5
= 25260 25261
all 25262
spec 29 59 2588
spec 25263 1 25264
spec 25259 5 25265
refl 25236
law 25267
subst 25256 25235 25240 25266 25268
subst 25239 25241 25209 25255 25269
addS 60 5
law 25271
subst 25234 25236 25209 25270 25272
= 25229 24235
subst 25274 58 60 2588 22903
subst 25230 25231 25209 25273 25275
mulS 6 1
law 25277
subst 25228 22901 25209 25276 25278
intro 25279
gen 25280
mp 25212 25226 25281
gen 25282
mp 63 25207 25283
intro 25284
* 51 208
= 25286 208
imp 56 25287
all 25288
= 21709 0
ind 56
mp 25290 25291 21789
* 51 6
= 25293 1
+ 55 51
+ 372 51
= 25296 1
+ 55 0
s 25298
+ 372 0
s 25300
= 25301 1
s 55
= 373 208
refl 25303
law 25305
subst 25304 55 1 2588 25306
= 25301 208
add0 55
law 25309
refl 25299
law 25311
subst 25308 25298 55 25310 25312
subst 25302 25303 208 25307 25313
addS 55 0
law 25315
subst 25297 25299 208 25314 25316
mulS 51 1
law 25318
subst 25294 25295 208 25317 25319
intro 25320
gen 25321
mp 25289 25292 25322
mp 57 25285 25323
intro 25324
= 6312 1
+ 24970 1
+ 6061 5
= 25328 1
= 25328 13
refl 25327
law 25331
subst 25330 24970 0 24974 25332
subst 25329 2 1 6104 25333
mulS 1 0
law 25335
subst 25326 25327 1 25334 25336
gen 25337
mp 54 25325 25338
intro 25339
* 0 208
= 25341 0
imp 49 25342
all 25343
* 0 0
= 25345 0
ind 49
mul0 0
law 25348
mp 25346 25347 25349
* 0 6
= 25351 1
+ 48 0
+ 3223 0
= 25354 1
add0 48
law 25356
subst 25355 48 0 2588 25357
mulS 0 1
law 25359
subst 25352 25353 0 25358 25360
intro 25361
gen 25362
mp 25344 25350 25363
mp 50 25340 25364
intro 25365
= 128 25
imp 25367 21963
= 143 8
imp 25369 11401
all 25370
spec 40 17 2588
spec 25371 5 25372
spec 25368 1 25373
= 150 1
spec 14 5 3085
subst 3369 13 8 25376 2588
subst 25375 42 8 25377 12822
mp 36 25374 25378
intro 25379
gen 25380
gen 25381
gen 25382
mp 47 25366 25383
intro 25384
+ 17 208
= 25386 9543
imp 25387 37
imp 38 25388
all 25389
= 3092 3090
imp 25391 119
ind 38
subst 24939 3090 1 3096 2588
subst 1454 3092 1 25394 4878
intro 25395
mp 25392 25393 25396
= 24268 9
inj 25 8
law 25399
+ 127 6
= 25401 1
subst 25402 9543 9 24040 2588
= 1 25401
addS 17 1
law 25405
refl 25386
law 25407
subst 25404 25386 24268 25406 25408
subst 24271 25386 9 25403 25409
mp 25398 25400 25410
mp 36 2588 25411
intro 25412
intro 25413
gen 25414
mp 25390 25397 25415
gen 25416
gen 25417
mp 41 25385 25418
intro 25419
+ 127 18
= 25421 1
+ 2134 5
= 25423 1
+ 13339 1
= 25425 18087
spec 17357 17 17358
spec 25426 1 25427
= 25423 13
spec 3388 5 3389
refl 19
law 25431
subst 25429 18 3793 25430 25432
subst 25424 8618 31 25428 25433
= 1 25423
+ 2134 1
= 25436 18086
spec 5338 5 5339
spec 25437 1 25438
subst 25435 19 20 25439 25432
subst 25422 19 31 25434 25440
gen 25441
gen 25442
gen 25443
mp 35 25420 25444
intro 25445
+ 17 13
+ 150 17
= 1 25448
spec 5338 1 5339
spec 17356 5 25450
refl 26
law 25452
subst 25449 26 25447 25451 25453
= 25421 128
refl 20
law 25456
subst 25455 8 13 6419 25457
subst 25422 25447 26 25454 25458
subst 25424 20 26 25459 25439
gen 25460
gen 25461
gen 25462
mp 30 25446 25463
intro 25464
+ 18 208
+ 17 9543
= 25466 25467
imp 21 25468
all 25469
+ 8 0
+ 5 3090
= 25471 25472
ind 21
+ 18 0
= 25475 1
= 1 3092
refl 3090
law 25478
subst 25477 3090 1 3096 25479
subst 9305 1 3090 25480 6107
add0 8
law 25482
subst 25476 8 25472 25481 25483
mp 25473 25474 25484
+ 2134 6
= 25486 1
s 19
s 25423
= 25489 1
s 20
s 25421
= 25492 1
+ 17 9
+ 127 9531
= 25495 128
refl 25494
law 25497
subst 25496 9 9543 24041 25498
= 1 25495
addS 17 8
law 25501
subst 25500 25494 25491 25502 25498
subst 25493 25494 25467 25499 25503
= 25489 208
refl 25488
law 25506
subst 25505 19 20 2588 25507
subst 25490 25491 25467 25504 25508
addS 18 1
law 25510
subst 25487 25488 25467 25509 25511
intro 25512
gen 25513
mp 25470 25485 25514
gen 25515
gen 25516
mp 24 25465 25517
intro 25518
= 9543 8595
imp 14 25520
all 25521
= 3090 2
ind 14
= 1 13281
refl 2
law 25526
subst 25525 2 1 6104 25527
subst 24937 1 2 25528 3096
mp 25523 25524 25529
spec 11 1 2588
spec 10 5 25531
subst 8597 8595 8539 25532 8603
subst 9553 8 13 2588 9555
subst 9542 8539 8595 25533 25534
subst 9546 9 8595 25535 24040
intro 25536
gen 25537
mp 25522 25530 25538
gen 25539
mp 16 25519 25540
intro 25541
+ 6 208
s 9543
= 25543 25544
imp 10 25545
all 25546
+ 208 0
= 25548 3091
ind 10
+ 6 0
= 25551 1
subst 24186 1 3090 25480 24208
add0 208
law 25554
subst 25552 208 3091 25553 25555
mp 25549 25550 25556
+ 183 6
= 25558 1
s 7
s 19795
= 25561 1
s 9
s 9531
= 25564 208
refl 25563
law 25566
subst 25565 9 9543 24041 25567
= 25561 208
refl 25560
law 25570
subst 25569 7 9 2588 25571
subst 25562 25563 25544 25568 25572
addS 6 1
law 25574
subst 25559 25560 25544 25573 25575
intro 25576
gen 25577
mp 25547 25557 25578
gen 25579
mp 12 25542 25580
intro 25581
+ 0 208
= 25583 208
imp 3 25584
all 25585
= 21806 0
ind 3
mp 25587 25588 21808
+ 0 6
= 25590 1
s 2
s 13281
= 25593 208
refl 25592
law 25595
subst 25594 2 1 2588 25596
addS 0 1
law 25598
subst 25591 25592 208 25597 25599
intro 25600
gen 25601
mp 25586 25589 25602
mp 4 25582 25603"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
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
    (link Peanis.Theory.pa target part14.rest 9 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0))) → (n1 = n2))))))) :=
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
