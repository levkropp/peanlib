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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
+ 9 1
* 9 0
s 11
= 10 12
imp 13 4
all 14
imp 15 4
v n2
* 1 12
+ 18 8
= 17 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 16 24
imp 25 4
s 17
+ 27 1
s 9
v n7
* 29 30
= 28 31
imp 32 4
all 33
imp 34 4
s 0
+ 36 1
v n3
* 27 38
s 39
= 37 40
imp 41 4
all 42
imp 43 4
v n4
* 1 40
+ 46 0
= 45 47
imp 48 4
all 49
imp 50 4
imp 51 4
imp 44 52
imp 53 4
* 0 1
v n8
* 29 56
= 55 57
imp 58 4
all 59
imp 60 4
= 55 38
imp 62 4
all 63
imp 64 4
= 1 9
imp 65 66
imp 61 67
all 68
s 36
+ 70 1
s 27
* 72 38
s 73
= 71 74
imp 75 4
all 76
imp 77 4
* 1 74
+ 79 36
= 45 80
imp 81 4
all 82
imp 83 4
imp 84 4
imp 78 85
imp 86 4
imp 69 87
imp 69 4
= 37 74
imp 90 4
all 91
imp 92 4
+ 79 0
= 45 94
imp 95 4
all 96
imp 97 4
imp 98 4
imp 93 99
imp 100 4
imp 89 101
imp 102 4
imp 88 103
imp 104 4
imp 54 105
imp 35 106
all 107
all 108
s 45
+ 110 1
v n5
* 29 112
s 113
* 114 0
s 115
= 111 116
imp 117 4
all 118
imp 119 4
* 1 116
+ 121 45
= 17 122
imp 123 4
all 124
imp 125 4
imp 126 4
imp 120 127
imp 128 4
imp 129 4
imp 109 130
imp 131 4
imp 132 4
imp 26 133
imp 134 4
imp 135 4
all 136
imp 137 4
imp 138 4
all 139
imp 140 4
= 28 30
imp 142 4
all 143
imp 144 4
= 55 56
imp 146 4
all 147
imp 148 4
imp 149 67
all 150
imp 151 87
imp 151 4
imp 153 101
imp 154 4
imp 152 155
imp 156 4
imp 54 157
imp 145 158
all 159
all 160
s 38
+ 162 1
s 112
* 164 0
s 165
= 163 166
imp 167 4
all 168
imp 169 4
* 1 166
+ 171 38
= 17 172
imp 173 4
all 174
imp 175 4
imp 176 4
imp 170 177
imp 178 4
imp 179 4
imp 161 180
imp 181 4
imp 182 4
imp 26 183
imp 184 4
imp 185 4
all 186
imp 187 4
imp 188 4
all 189
imp 190 4
* 29 1
= 0 192
imp 191 193
imp 141 194
all 195
all 196
imp 7 197
all 198"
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
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 731 731
imp 102 1192
all 1193
imp 1194 89
imp 92 1195
imp 1196 89
imp 1197 89
imp 102 1198
imp 1199 89
all 1200
+ 69 1
= 1202 127
imp 1203 89
imp 819 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 692 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 701 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 819 1224
imp 1225 89
imp 874 1226
imp 1227 89
imp 1218 1228
imp 1229 89
imp 1206 1230
all 1231
all 1232
all 1233
all 1234
= 5 0
= 1 17
imp 1236 1237
+ 70 5
= 1239 127
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 249 1244
imp 1245 89
imp 688 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 399 731
imp 606 1256
all 1257
imp 1258 89
imp 731 1259
imp 1260 89
imp 1261 89
imp 399 1262
imp 1263 89
imp 606 731
imp 399 1265
all 1266
imp 1267 89
imp 399 1268
imp 1269 89
imp 1270 89
imp 731 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 701 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 705 1282
all 1283
all 1284
all 1285
imp 1281 705
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 701
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1167
all 1301
all 1302
* 255 5
+ 142 1304
* 255 1
+ 127 1306
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 127 1304
+ 17 1306
= 1315 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1305 1316
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1323 1330
imp 1314 1331
all 1332
all 1333
all 1334
all 1335
* 142 5
+ 127 1337
* 142 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 127 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
= 1339 127
imp 1361 89
all 1362
imp 1363 89
imp 1347 1323
imp 1364 1365
all 1366
all 1367
all 1368
all 1369
imp 1167 1300
all 1371
all 1372
imp 602 731
imp 606 1374
all 1375
imp 1376 89
imp 606 1377
imp 1378 89
imp 1379 89
imp 399 1380
imp 1381 89
imp 399 1374
all 1383
imp 1384 89
imp 606 1385
imp 1386 89
imp 1387 89
imp 731 1388
imp 1389 89
imp 1382 1390
imp 1314 1391
all 1392
all 1393
all 1394
all 1395
imp 1216 1236
= 7 142
imp 1398 89
all 1399
imp 1400 89
+ 757 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 874 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 688 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 444 255
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 255
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 255
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 255
imp 1444 89
imp 1442 1445
imp 1446 89
= 127 5
= 17 1
imp 1449 89
imp 1448 1450
imp 1451 89
imp 1447 1452
imp 1438 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1230 1206
imp 1413 1461
imp 874 1462
all 1463
all 1464
all 1465
all 1466
imp 1230 1203
imp 1413 1468
all 1469
all 1470
all 1471
all 1472
+ 142 701
= 1292 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1250 1481
all 1482
all 1483
all 1484
= 127 0
= 5 17
imp 1486 1487
= 184 142
imp 1489 89
all 1490
imp 1491 89
+ 1339 17
= 1493 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 768 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 602 1265
all 1505
imp 1506 89
imp 399 1507
imp 1508 89
imp 1509 89
imp 606 1510
imp 1511 89
imp 1390 1512
imp 1504 1513
all 1514
all 1515
all 1516
all 1517
imp 1264 89
all 1519
imp 1520 89
imp 779 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 757 1
= 1528 163
imp 1529 89
all 1530
imp 1531 89
imp 1167 1532
all 1533
all 1534
all 1535
imp 1216 89
imp 1532 1167
imp 1537 1538
all 1539
all 1540
all 1541
= 701 255
imp 1543 89
all 1544
imp 1545 89
= 701 142
imp 1547 89
all 1548
imp 1549 89
imp 602 606
imp 659 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 255
= 59 1560
imp 1561 89
all 1562
imp 1563 89
* 17 142
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 127
= 59 1570
imp 1571 89
all 1572
imp 1573 89
imp 1569 1574
imp 1564 1575
imp 1559 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 119 1167
all 1583
all 1584
= 55 17
imp 1586 89
all 1587
imp 1588 89
= 59 51
imp 1590 89
all 1591
imp 1592 89
imp 731 1593
imp 399 1594
all 1595
imp 1596 89
imp 97 1597
imp 1598 89
imp 1599 89
imp 1589 1600
imp 1601 89
imp 1179 1602
all 1603
all 1604
imp 731 401
all 1606
= 59 757
imp 1608 89
all 1609
imp 1610 89
imp 1611 399
imp 399 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 731 607
all 1621
imp 1611 731
imp 731 1611
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1622 1627
all 1628
all 1629
all 1630
imp 1179 1607
all 1632
all 1633
= 59 1433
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
* 555 506
= 59 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 401
all 1657
imp 1658 421
imp 1658 89
imp 1660 435
imp 1661 89
imp 1659 1662
imp 1663 89
imp 322 1664
imp 983 1665
all 1666
all 1667
imp 1668 1059
imp 1669 89
imp 1670 89
imp 386 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1070 1679
all 1680
all 1681
imp 1167 1682
all 1683
all 1684
imp 1171 1281
imp 705 1686
all 1687
all 1688
all 1689
+ 127 17
= 59 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 400
imp 399 1696
all 1697
imp 1698 1179
imp 1179 1698
imp 1700 89
imp 1699 1701
imp 1702 89
all 1703
all 1704
imp 983 440
all 1706
all 1707
imp 1708 1059
imp 1709 89
imp 1710 89
imp 386 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 983 568
all 1720
all 1721
imp 1722 1059
imp 1723 89
imp 1724 89
imp 386 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
+ 506 500
= 184 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 568
all 1739
all 1740
+ 255 127
s 1742
+ 1743 1
+ 500 142
s 1745
* 1746 5
s 1747
= 1744 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 1742
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 89
imp 1741 1762
imp 1763 89
imp 1764 89
imp 386 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1733 1773
all 1774
all 1775
imp 1719 1776
all 1777
all 1778
* 255 391
= 184 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 519
all 1785
all 1786
* 127 142
s 1788
+ 1789 1
* 127 255
s 1791
* 1792 5
s 1793
= 1790 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 1788
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1787 1808
imp 1809 89
imp 1810 89
imp 386 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
all 1819
imp 1719 1820
all 1821
all 1822
s 51
+ 1824 1
= 1825 17
imp 1826 89
all 1827
imp 1828 89
imp 400 89
imp 1830 1237
imp 399 1831
all 1832
imp 1833 89
imp 1829 1834
imp 1835 89
* 506 391
= 184 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 1665
all 1842
all 1843
* 500 255
s 1845
* 1846 5
s 1847
= 254 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 142
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
imp 1844 1862
imp 1863 89
imp 1864 89
imp 386 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 554 519
all 1874
all 1875
imp 1876 587
imp 1877 89
imp 1878 89
imp 386 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 5 701
imp 1887 1888
imp 1873 1889
all 1890
all 1891
imp 1167 1892
imp 1836 1893
all 1894
all 1895
* 0 0
+ 1897 1
= 1898 0
imp 1899 89
all 1900
imp 1901 89
* 51 51
= 371 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 201 89
imp 1911 219
all 1912
all 1913
s 748
+ 1915 1
* 6 6
= 1916 1917
imp 1918 89
all 1919
imp 1920 89
all 1921
+ 748 1
= 1923 748
imp 1924 89
all 1925
imp 1926 89
imp 1921 89
imp 1927 1928
imp 1929 89
all 1930
= 1923 17
imp 1932 89
all 1933
imp 1934 89
= 184 1917
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1935 1940
imp 1941 89
= 1923 276
imp 1943 89
all 1944
imp 1945 89
= 1080 1917
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1946 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1942 1956
all 1957
all 1958
imp 1942 89
all 1960
imp 1961 89
all 1962
= 5 51
imp 1964 89
= 1825 5
imp 1966 89
all 1967
imp 1968 89
imp 1830 1153
imp 731 1970
all 1971
imp 1972 89
imp 1969 1973
imp 1974 89
imp 1975 89
imp 202 1976
imp 1965 1977
imp 1167 1978
all 1979
all 1980
imp 201 1976
imp 1829 1982
imp 1167 1983
all 1984
all 1985
= 254 127
imp 1987 89
all 1988
imp 1989 89
s 161
+ 1991 1
= 1992 163
imp 1993 89
all 1994
imp 1995 89
imp 123 1996
imp 688 1997
imp 1990 1998
all 1999
all 2000
all 2001
all 2002
= 7 748
imp 2004 89
all 2005
imp 2006 89
imp 1969 2007
all 2008
imp 1942 249
imp 1829 2010
all 2011
all 2012
all 2010
imp 1969 2014
all 2015
imp 1153 89
imp 2017 89
imp 1830 2018
imp 2019 89
imp 2020 89
imp 731 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1976 2026
imp 1969 2027
all 2028
= 48 5
imp 2030 89
all 2031
imp 2032 89
imp 2033 206
all 2034
imp 1236 89
imp 207 2036
imp 1167 2037
all 2038
all 2039
imp 207 123
imp 1167 2041
all 2042
all 2043
imp 249 89
imp 1969 2045
imp 2046 89
imp 2047 89
imp 731 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1976 2053
imp 1969 2054
all 2055
* 17 17
+ 2057 1
= 2058 127
imp 2059 89
all 2060
imp 2061 89
= 1923 127
imp 2063 89
all 2064
imp 2065 89
= 444 1917
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2066 2071
imp 2072 89
imp 2073 123
imp 2062 2074
all 2075
all 2076
all 2077
all 2074
imp 731 89
imp 2079 2080
imp 1969 2081
all 2082
imp 2083 89
imp 1969 2084
imp 2085 89
imp 1975 2086
imp 2086 1975
imp 2088 89
imp 2087 2089
imp 2090 89
all 2091
imp 399 89
imp 219 2093
imp 1969 2094
all 2095
imp 2096 1836
imp 1939 2097
imp 1829 2098
all 2099
all 2100
= 1825 1824
imp 2102 89
all 2103
imp 2104 89
= 59 1824
imp 2106 89
all 2107
imp 2108 89
= 1 1824
imp 1830 2110
imp 2109 2111
all 2112
imp 2113 89
imp 2105 2114
imp 2115 89
+ 1 1
= 5 2117
imp 2118 89
all 2119
imp 2120 89
* 1824 1
= 2122 5
imp 2123 89
all 2124
imp 2125 89
imp 2121 2126
imp 2126 2121
imp 2128 89
imp 2127 2129
imp 2130 89
all 2131
* 1824 391
= 184 2133
imp 2134 89
all 2135
imp 2136 89
* 1824 506
= 59 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 401
all 2143
imp 2144 421
imp 2144 89
imp 2146 435
imp 2147 89
imp 2145 2148
imp 2149 89
imp 322 2150
imp 2137 2151
all 2152
all 2153
* 1824 255
s 2155
* 2156 5
s 2157
= 254 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 142
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 89
imp 2154 2172
imp 2173 89
imp 2174 89
imp 386 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
= 5 2122
imp 1887 2184
imp 2183 2185
all 2186
all 2187
imp 2126 2188
imp 2116 2189
hyp
spec 1895 1824 2191
spec 2190 1 2192
mp 2116 2193 2191
spec 2131 1 2191
mp 2127 2191 2191
intro 2196
intro 2197
mp 2130 2195 2198
intro 2199
dne 2200
mp 2121 2201 2191
mp 2126 2194 2202
intro 2203
gen 2204
intro 2205
= 2122 17
imp 2207 89
all 2208
imp 2209 89
spec 2208 1 2191
* 1824 5
= 2212 1
refl 5
law 2214
subst 1237 5 2117 2191 2215
+ 51 51
* 2217 1
* 2217 5
= 2219 1
+ 55 55
+ 372 372
= 2222 1
+ 1 55
+ 5 372
= 2225 8
spec 56 1 2191
refl 2224
law 2228
subst 2226 55 1 2227 2229
+ 1 372
= 2222 2231
refl 2221
law 2233
subst 2232 55 1 2227 2234
subst 2223 2224 2117 2230 2235
= 2218 2221
+ 51 5
* 2238 1
+ 55 59
= 2239 2240
all 2241
spec 80 51 2191
spec 2242 51 2243
spec 2237 1 2244
subst 2220 2221 2117 2236 2245
= 2212 64
= 1 2217
= 2217 1
+ 51 0
s 2250
= 2251 208
add0 51
law 2253
refl 2251
law 2255
subst 2252 2250 51 2254 2256
addS 51 0
law 2258
subst 2249 2251 1824 2257 2259
refl 2217
law 2261
subst 2248 2217 1824 2260 2262
refl 2122
law 2264
subst 2247 1824 2217 2263 2265
subst 2213 2218 2117 2246 2266
subst 2213 2117 5 2216 2267
mp 2123 2211 2268
intro 2269
mp 2210 2191 2270
intro 2271
gen 2272
mp 2120 2191 2273
intro 2274
dne 2275
intro 2276
mp 2127 2191 2277
= 17 2117
imp 2279 89
all 2280
imp 2281 89
spec 2280 1 2191
= 1 2212
subst 2284 2122 5 2191 2265
subst 1449 2122 2117 2267 2285
mp 2118 2283 2286
intro 2287
mp 2282 2191 2288
intro 2289
gen 2290
mp 2125 2191 2291
intro 2292
dne 2293
intro 2294
mp 2128 2278 2295
intro 2296
gen 2297
mp 2132 2206 2298
intro 2299
= 8 51
imp 2301 89
all 2302
imp 2303 89
imp 2109 89
imp 2304 2305
imp 1969 2306
all 2307
s 1824
+ 2309 1
* 1824 1824
= 2310 2311
imp 2312 89
all 2313
imp 2314 89
= 2310 1917
imp 2316 89
all 2317
imp 2318 89
imp 219 2305
imp 1969 2320
all 2321
imp 2322 2116
imp 2319 2323
imp 2105 2324
spec 2100 1824 2191
spec 2325 51 2326
+ 1824 0
= 2328 1824
spec 2103 0 2191
= 2328 1
refl 1824
law 2332
subst 2110 1824 2217 2263 2333
+ 2217 0
add0 2217
law 2336
+ 1 0
= 2328 2338
refl 2328
law 2340
subst 2339 1824 2217 2263 2341
subst 2331 2335 2217 2337 2342
subst 2331 2217 1824 2334 2343
mp 2329 2330 2344
intro 2345
mp 2105 2327 2346
+ 2309 51
= 2348 2311
spec 2313 51 2191
= 2348 1
+ 51 2217
+ 51 2352
= 1 2311
= 2311 1
* 2217 2217
= 2356 1
+ 2217 2217
+ 2217 1
+ 51 371
= 2359 2360
+ 2238 1
+ 51 8
= 2362 2363
all 2364
spec 23 51 2191
spec 2365 51 2366
spec 2361 2217 2367
* 51 2217
+ 2369 2369
= 2370 1
+ 2217 2369
= 2372 2359
= 2369 1
+ 1903 1903
= 2375 1
+ 51 1903
= 2377 371
spec 56 51 2191
refl 2377
law 2380
subst 2378 1903 51 2379 2381
+ 1 1903
= 2375 2383
refl 2375
law 2385
subst 2384 1903 51 2379 2386
subst 2376 2377 2217 2382 2387
* 51 371
+ 1903 55
= 2389 2390
* 51 8
+ 372 55
= 2392 2393
all 2394
spec 74 51 2191
spec 2395 51 2396
spec 2391 51 2397
subst 2374 2375 2217 2388 2398
refl 2372
law 2400
subst 2373 2369 2217 2399 2401
+ 1 2369
= 2370 2403
refl 2370
law 2405
subst 2404 2369 2217 2399 2406
subst 2371 2372 2358 2402 2407
spec 2237 2217 2244
subst 2357 2370 2358 2408 2409
subst 2357 2358 2353 2368 2410
* 2217 1824
= 2412 2218
refl 2412
law 2414
subst 2413 1824 2217 2263 2415
* 1 1824
= 2311 2417
refl 2311
law 2419
subst 2418 1824 2217 2263 2420
subst 2355 2412 2356 2416 2421
subst 2355 2356 2353 2411 2422
subst 2354 2311 2353 2423 2420
+ 2352 51
= 2425 1
+ 2217 51
+ 51 2427
= 2428 371
spec 2361 51 2367
refl 2428
law 2431
subst 2429 2427 2352 2430 2432
+ 2352 1
+ 51 2359
= 2434 2435
spec 2365 2217 2366
spec 2436 51 2437
subst 2426 2428 2353 2433 2438
+ 1 51
= 2348 2440
= 2309 1
s 2217
= 1 2427
= 2427 1
s 2335
= 2446 208
refl 2446
law 2448
subst 2447 2335 2217 2337 2449
addS 2217 0
law 2451
subst 2445 2446 2443 2450 2452
refl 2427
law 2454
subst 2444 2427 2443 2453 2455
= 2309 208
refl 2309
law 2458
subst 2457 1824 2217 2263 2459
subst 2442 2443 2427 2456 2460
subst 2442 2427 2352 2430 2461
refl 2348
law 2463
subst 2441 2309 2352 2462 2464
subst 2351 2425 2353 2439 2465
subst 2351 2353 2311 2424 2466
mp 2349 2350 2467
intro 2468
mp 2315 2347 2469
= 1825 51
imp 2471 89
all 2472
imp 2473 89
spec 196 51 2191
imp 123 1969
imp 1829 2476
all 2477
spec 140 1824 2191
spec 2478 1 2479
spec 2477 51 2480
mp 1969 2481 2191
mp 2304 2482 2191
mp 2474 2475 2483
intro 2484
intro 2485
intro 2486
gen 2487
mp 2308 2470 2488
mp 2116 2300 2489
intro 2490
= 1923 142
imp 2492 89
all 2493
imp 2494 89
= 254 1917
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2495 2500
imp 2501 89
imp 2502 123
all 2503
imp 2504 2093
imp 1969 2505
all 2506
imp 2507 89
imp 1829 2508
imp 2509 89
imp 1836 2510
imp 2510 1836
imp 2512 89
imp 2511 2513
spec 2091 5 2191
mp 2512 2191 2191
intro 2516
intro 2517
mp 2514 2515 2518
intro 2519
dne 2520
mp 1829 2191 2191
imp 606 89
imp 727 2523
imp 1969 2524
spec 2525 1 2191
mp 1969 2526 2191
= 444 5
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2532 727
spec 1913 5 2191
spec 2533 1 2534
imp 2502 89
all 2536
spec 1962 17 2191
= 254 142
imp 2539 89
all 2540
imp 2541 89
spec 196 127 2191
* 276 276
+ 2544 1
= 2545 142
imp 2546 89
all 2547
imp 2548 89
= 254 2544
imp 2550 89
all 2551
imp 2552 89
+ 256 1
* 253 253
= 2554 2555
imp 2556 89
all 2557
imp 2558 89
+ 2555 1
= 2560 5
imp 2561 89
all 2562
imp 2563 89
= 2554 5
imp 2565 89
all 2566
imp 2567 89
imp 2564 2568
imp 2559 2569
+ 501 1
= 2571 17
imp 2572 89
all 2573
imp 2574 89
= 2571 5
imp 2576 89
all 2577
imp 2578 89
imp 123 2579
imp 2575 2580
all 2581
* 183 183
spec 140 276 2191
spec 2582 2583 2584
spec 2570 127 2585
mp 2553 2586 2191
= 2545 748
imp 2588 89
all 2589
imp 2590 89
= 2560 2057
imp 2592 89
all 2593
imp 2594 89
= 2058 5
imp 2596 89
all 2597
imp 2598 89
imp 2599 2564
imp 2595 2600
* 256 256
+ 2602 1
= 2603 17
imp 2604 89
all 2605
imp 2606 89
= 2603 5
imp 2608 89
all 2609
imp 2610 89
imp 123 2611
imp 2607 2612
all 2613
* 1 1
spec 140 2583 2191
spec 2614 2615 2616
spec 2601 127 2617
= 254 17
imp 2619 89
all 2620
imp 2621 89
= 254 5
imp 2623 89
all 2624
imp 2625 89
= 2560 69
imp 2627 89
all 2628
imp 2629 89
imp 2626 2630
imp 2622 2631
= 2554 127
imp 2633 89
all 2634
imp 2635 89
* 256 17
+ 2637 1
= 2638 163
imp 2639 89
all 2640
imp 2641 89
imp 123 2642
imp 2636 2643
all 2644
= 2571 127
imp 2646 89
all 2647
imp 2648 89
* 501 17
+ 2650 1
= 2651 163
imp 2652 89
all 2653
imp 2654 89
imp 123 2655
imp 2649 2656
all 2657
all 2658
spec 172 183 2191
spec 2659 1 2660
spec 2645 183 2661
spec 2632 1 2662
= 444 17
imp 2664 89
all 2665
imp 2666 89
imp 136 2626
imp 1990 2668
= 2554 17
imp 2670 89
all 2671
imp 2672 89
imp 123 2568
imp 2673 2674
all 2675
spec 140 183 2191
spec 2676 5 2677
spec 2669 1 2678
mp 2667 2679 2191
= 1923 255
imp 2681 89
all 2682
imp 2683 89
= 2554 1917
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2684 2689
imp 2690 89
imp 2691 136
spec 2692 1 2191
mp 2502 2693 2191
mp 123 2680 2694
mp 2531 2663 2695
mp 2531 2696 2695
mp 2591 2618 2697
mp 2495 2191 2191
intro 2699
intro 2700
mp 2501 2191 2701
intro 2702
dne 2703
mp 2495 2698 2704
mp 2549 2587 2705
mp 2542 2543 2706
mp 89 2191 2707
intro 2708
gen 2709
mp 2537 2538 2710
intro 2711
dne 2712
intro 2713
mp 1911 2535 2714
mp 219 2527 2715
mp 399 2716 2191
intro 2717
intro 2718
intro 2719
gen 2720
mp 2507 2522 2721
intro 2722
mp 2510 2521 2723
intro 2724
intro 2725
intro 2726
gen 2727
gen 2728
mp 2101 2491 2729
intro 2730
mp 1969 2191 2191
intro 2732
intro 2733
mp 1974 2191 2734
intro 2735
dne 2736
mp 1969 2191 2737
imp 2073 89
all 2739
spec 1962 5 2191
= 1825 127
imp 2742 89
all 2743
imp 2744 89
imp 1830 1217
imp 606 2746
all 2747
imp 2748 89
imp 2745 2749
imp 2750 89
= 70 127
imp 2752 89
all 2753
imp 2754 89
imp 2531 1976
imp 2745 2756
imp 1171 2757
spec 1985 5 2191
spec 2758 17 2759
mp 2755 2760 2191
mp 1829 2761 2191
= 444 183
imp 2763 89
all 2764
imp 2765 89
imp 201 2531
imp 2766 2767
imp 123 2626
imp 2622 2769
all 2770
spec 140 6 2191
spec 2771 208 2772
spec 2768 17 2773
= 444 6
imp 2775 89
all 2776
imp 2777 89
imp 136 2778
spec 190 5 2191
spec 2779 1 2780
imp 2502 136
spec 2782 1 2191
mp 2073 2783 2191
mp 123 2781 2784
mp 188 2774 2785
imp 2502 1401
spec 2015 17 2191
mp 2745 2191 2191
intro 2789
intro 2790
mp 2750 2191 2791
intro 2792
dne 2793
mp 2745 2788 2794
spec 2787 1 2795
mp 2073 2796 2191
mp 819 2786 2797
mp 1038 2762 2798
mp 2751 2799 2191
mp 89 2191 2800
intro 2801
gen 2802
mp 2740 2741 2803
intro 2804
dne 2805
intro 2806
intro 2807
intro 2808
gen 2809
mp 2083 2738 2810
intro 2811
intro 2812
mp 2087 2191 2813
spec 2055 1 2191
mp 1969 2815 2191
mp 1976 2816 2191
imp 2691 123
all 2818
imp 2819 2523
imp 1969 2820
spec 2821 1 2191
= 51 1
imp 2823 89
imp 2824 1969
imp 692 2825
spec 225 51 2191
spec 2826 1 2827
= 0 1
imp 2829 89
imp 2830 692
imp 112 2831
spec 225 0 2191
spec 2832 1 2833
spec 112 1 2191
mp 112 2834 2835
spec 2039 1 2191
spec 2038 17 2837
= 64 17
spec 397 5 2191
* 5 17
= 2841 1
= 1 69
* 1 17
= 70 2844
spec 66 5 2191
spec 2845 1 2846
refl 59
law 2848
subst 2843 59 64 2847 2849
subst 2842 59 17 2191 2850
mp 2839 2840 2851
intro 2852
mp 399 2838 2853
= 0 17
imp 692 2830
spec 204 0 2191
spec 2856 17 2857
= 371 1824
imp 2859 89
all 2860
imp 2861 89
imp 1969 692
imp 2862 2863
imp 123 692
imp 688 2865
all 2866
spec 140 51 2191
spec 2867 1824 2868
spec 2864 17 2869
spec 117 51 2191
mp 2862 2870 2871
mp 2745 2872 2191
mp 874 2858 2873
refl 17
law 2875
subst 1217 17 0 2191 2876
mp 2855 2874 2877
intro 2878
mp 1537 2854 2879
refl 0
law 2881
subst 206 0 1 2191 2882
mp 206 2880 2883
intro 2884
mp 2830 2836 2885
mp 692 2828 2886
imp 2531 1450
spec 204 5 2191
spec 2888 17 2889
mp 1038 2890 2191
= 70 17
refl 1
law 2893
subst 1153 1 51 2191 2894
spec 53 5 2191
subst 2892 51 1 2895 2896
subst 2843 59 5 2897 2849
subst 1449 59 17 2191 2898
mp 1487 2891 2899
intro 2900
refl 51
law 2902
subst 400 51 1 2191 2903
mp 400 2901 2904
intro 2905
mp 2824 2887 2906
mp 1969 2822 2907
= 2058 142
imp 2909 89
all 2910
imp 2911 89
* 127 127
+ 2913 1
= 2914 255
imp 2915 89
all 2916
imp 2917 89
imp 2918 2692
= 2058 500
imp 2920 89
all 2921
imp 2922 89
= 1923 500
imp 2924 89
all 2925
imp 2926 89
= 2571 1917
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2927 2932
imp 2933 89
imp 2934 123
imp 2923 2935
all 2936
spec 2077 127 2191
spec 2937 5 2938
spec 2919 1 2939
all 1404
imp 2941 89
= 2058 757
imp 2943 89
all 2944
imp 2945 89
= 2914 1433
imp 2947 89
all 2948
imp 2949 89
+ 1433 1
= 2951 5
imp 2952 89
all 2953
imp 2954 89
= 2914 5
imp 2956 89
all 2957
imp 2958 89
imp 2955 2959
imp 2950 2960
* 142 142
+ 2962 1
= 2963 17
imp 2964 89
all 2965
imp 2966 89
= 2963 5
imp 2968 89
all 2969
imp 2970 89
imp 123 2971
imp 2967 2972
all 2973
spec 140 748 2191
spec 2974 69 2975
spec 2961 127 2976
= 25 17
imp 2978 89
all 2979
imp 2980 89
= 128 142
imp 2982 89
all 2983
imp 2984 89
= 2914 1337
imp 2986 89
all 2987
imp 2988 89
imp 136 2989
imp 2985 2990
= 143 255
imp 2992 89
all 2993
imp 2994 89
= 162 1304
imp 2996 89
all 2997
imp 2998 89
imp 123 2999
imp 2995 3000
all 3001
+ 255 1
= 3003 127
imp 3004 89
all 3005
imp 3006 89
* 255 17
+ 3008 1
= 3009 163
imp 3010 89
all 3011
imp 3012 89
imp 123 3013
imp 3007 3014
all 3015
all 3016
spec 172 5 2191
spec 3017 17 3018
spec 3002 5 3019
spec 2991 5 3020
imp 132 89
imp 936 89
imp 3023 772
spec 221 17 2191
spec 3024 5 3025
mp 3022 3026 2191
mp 779 3021 3027
spec 107 5 2191
mp 2981 3028 3029
mp 2946 2977 3030
= 69 127
= 757 1
imp 3033 2955
spec 125 69 2191
spec 3034 127 3035
mp 3032 3036 2191
mp 2942 3031 3037
mp 2912 2940 3038
mp 2502 3039 2191
intro 3040
gen 3041
mp 2504 2908 3042
mp 399 3043 2853
mp 89 2191 3044
intro 3045
all 2782
spec 2821 5 2191
mp 1829 3048 2191
= 2914 142
imp 3050 89
all 3051
imp 3052 89
= 2963 255
imp 3054 89
all 3055
imp 3056 89
imp 2691 936
imp 3057 3058
spec 2937 17 2938
spec 3059 1 3060
= 2914 757
imp 3062 89
all 3063
imp 3064 89
= 2963 1433
imp 3066 89
all 3067
imp 3068 89
imp 2955 2971
imp 3069 3070
* 255 255
+ 3072 1
= 3073 17
imp 3074 89
all 3075
imp 3076 89
= 3073 5
imp 3078 89
all 3079
imp 3080 89
imp 123 3081
imp 3077 3082
all 3083
spec 140 2057 2191
spec 3084 69 3085
spec 3071 127 3086
= 128 127
imp 3088 89
all 3089
imp 3090 89
= 143 142
imp 3092 89
all 3093
imp 3094 89
= 2963 1337
imp 3096 89
all 3097
imp 3098 89
imp 936 3099
imp 3095 3100
= 3003 255
imp 3102 89
all 3103
imp 3104 89
= 3009 1304
imp 3106 89
all 3107
imp 3108 89
imp 123 3109
imp 3105 3110
all 3111
+ 500 1
= 3113 127
imp 3114 89
all 3115
imp 3116 89
* 500 17
+ 3118 1
= 3119 163
imp 3120 89
all 3121
imp 3122 89
imp 123 3123
imp 3117 3124
all 3125
all 3126
spec 172 17 2191
spec 3127 17 3128
spec 3112 17 3129
spec 3101 5 3130
spec 107 17 2191
mp 3091 3131 3132
mp 132 3133 2191
mp 3065 3087 3134
mp 2942 3135 3037
mp 3053 3061 3136
mp 2502 3137 2191
intro 3138
gen 3139
mp 3047 3049 3140
mp 2755 3141 2191
mp 89 2191 3142
intro 3143
mp 215 3046 3144
intro 3145
dne 3146
mp 89 2191 3147
intro 3148
gen 3149
mp 730 2191 3150
intro 3151
dne 3152
intro 3153
mp 249 2191 2191
intro 3155
intro 3156
mp 2046 2191 3157
intro 3158
dne 3159
mp 249 3154 3160
intro 3161
mp 2046 2191 2734
intro 3163
dne 3164
mp 1969 3162 3165
intro 3166
mp 2047 2191 2191
intro 3168
intro 3169
mp 2049 2191 3170
intro 3171
dne 3172
mp 2047 3167 3173
intro 3174
mp 731 2191 2191
intro 3176
intro 3177
mp 2049 2191 3178
intro 3179
dne 3180
mp 731 3175 3181
intro 3182
mp 2050 3183 2191
mp 89 2191 3184
intro 3185
gen 3186
mp 2052 2817 3187
intro 3188
dne 3189
intro 3190
dne 3191
intro 3192
mp 2083 2191 2191
intro 3194
intro 3195
mp 2085 2191 3196
intro 3197
dne 3198
mp 2083 3193 3199
intro 3200
mp 2085 2191 2734
intro 3202
dne 3203
mp 1969 3201 3204
intro 3205
mp 2086 3206 2191
intro 3207
mp 2088 2814 3208
intro 3209
gen 3210
mp 2092 2731 3211
intro 3212
spec 1913 1 2191
spec 1912 5 3214
= 444 127
imp 3216 89
all 3217
imp 3218 89
spec 196 17 2191
+ 1917 1
= 3221 127
imp 3222 89
all 3223
imp 3224 89
= 254 2583
imp 3226 89
all 3227
imp 3228 89
+ 2583 1
= 3230 5
imp 3231 89
all 3232
imp 3233 89
imp 3234 2626
imp 3229 3235
* 208 208
spec 2676 3237 2677
spec 3236 17 3238
mp 2070 2191 2191
intro 3240
intro 3241
mp 2072 2191 3242
intro 3243
dne 3244
mp 2070 3239 3245
= 3221 2057
imp 3247 89
all 3248
imp 3249 89
= 3230 2913
imp 3251 89
all 3252
imp 3253 89
imp 2959 3234
imp 3254 3255
= 2545 17
imp 3257 89
all 3258
imp 3259 89
= 2545 5
imp 3261 89
all 3262
imp 3263 89
imp 123 3264
imp 3260 3265
all 3266
spec 140 3237 2191
spec 3267 748 3268
spec 3256 17 3269
= 3230 163
imp 3271 89
all 3272
imp 3273 89
imp 201 3274
imp 1038 3275
= 444 142
imp 3277 89
all 3278
imp 3279 89
* 276 17
+ 3281 1
= 3282 1337
imp 3283 89
all 3284
imp 3285 89
imp 123 3286
imp 3280 3287
all 3288
* 253 17
+ 3290 1
= 3291 163
imp 3292 89
all 3293
imp 3294 89
imp 123 3295
imp 1990 3296
all 3297
all 3298
spec 172 208 2191
spec 3299 5 3300
spec 3289 208 3301
spec 3276 5 3302
mp 249 3303 2191
mp 249 3304 2191
mp 3250 3270 3305
mp 2062 3306 2191
mp 3225 3246 3307
mp 3219 3220 3308
intro 3309
mp 2045 3215 3310
intro 3311
intro 3312
gen 3313
gen 3314
gen 3315
mp 2078 3213 3316
intro 3317
spec 2028 1 2191
mp 1969 3319 2191
mp 1976 3320 2191
imp 819 89
imp 1969 3322
imp 3323 89
imp 3324 89
imp 399 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
spec 3328 1 2191
spec 2038 5 2837
mp 731 3332 2191
= 0 5
spec 2856 5 2857
spec 2864 5 2869
mp 2862 3336 2871
mp 1829 3337 2191
mp 688 3335 3338
subst 1237 5 0 2191 2215
mp 3334 3339 3340
intro 3341
mp 2036 3333 3342
mp 206 3343 2883
intro 3344
mp 2830 2836 3345
mp 692 2828 3346
mp 400 2191 2904
intro 3348
mp 2824 3347 3349
mp 1969 2191 3350
spec 225 1 2191
spec 224 5 3352
spec 2043 1 2191
spec 2042 5 3354
mp 731 3355 2191
mp 2036 3356 3342
mp 219 3353 3357
mp 2017 3358 2191
mp 249 3351 3359
intro 3360
mp 2047 3176 3361
intro 3362
mp 2050 3331 3363
intro 3364
intro 3365
mp 2017 2191 2191
intro 3367
intro 3368
mp 2019 2191 3369
intro 3370
dne 3371
mp 2017 3366 3372
intro 3373
mp 1830 2191 2191
intro 3375
intro 3376
mp 2019 2191 3377
intro 3378
dne 3379
mp 1830 3374 3380
intro 3381
mp 2020 2191 2191
intro 3383
intro 3384
mp 2022 2191 3385
intro 3386
dne 3387
mp 2020 3382 3388
intro 3389
mp 2022 2191 3178
intro 3391
dne 3392
mp 731 3390 3393
intro 3394
mp 2023 3395 2191
mp 3330 2191 3396
intro 3397
gen 3398
mp 2025 3321 3399
intro 3400
dne 3401
intro 3402
intro 3403
gen 3404
mp 2056 3318 3405
intro 3406
+ 163 1
= 3408 17
imp 3409 89
all 3410
imp 3411 89
= 128 163
imp 3413 89
all 3414
imp 3415 89
= 143 161
imp 3417 89
all 3418
imp 3419 89
= 162 5
imp 3421 89
all 3422
imp 3423 89
imp 3424 936
imp 3420 3425
= 3003 17
imp 3427 89
all 3428
imp 3429 89
= 3003 5
imp 3431 89
all 3432
imp 3433 89
imp 123 3434
imp 3430 3435
all 3436
spec 140 17 2191
spec 3437 70 3438
spec 3426 5 3439
= 143 1337
imp 3441 89
all 3442
imp 3443 89
imp 692 3444
spec 722 17 2191
spec 3445 1 3446
mp 206 2191 2883
intro 3448
mp 2830 2836 3449
mp 692 3447 3450
mp 3416 3440 3451
= 163 1
imp 3453 3424
spec 125 70 2191
spec 3454 5 3455
mp 1164 3456 2191
mp 3412 3452 3457
intro 3458
* 17 0
mul0 17
law 3461
= 163 701
refl 70
law 3464
subst 3463 1 0 2191 3465
subst 3453 3460 0 3462 3466
= 1 163
subst 3468 70 5 2191 3465
subst 1449 70 0 3467 3469
mp 1236 2191 3470
intro 3471
mp 207 3459 3472
mp 132 2191 3473
intro 3474
gen 3475
mp 1166 2191 3476
intro 3477
dne 3478
intro 3479
intro 3480
gen 3481
gen 3482
mp 2044 3407 3483
intro 3484
spec 2034 1 2191
subst 731 5 0 2191 2191
mp 2033 3486 3487
mp 206 2191 3488
intro 3489
intro 3490
intro 3491
gen 3492
gen 3493
mp 2040 3485 3494
intro 3495
spec 49 1 2191
* 0 5
= 1 3498
refl 48
law 3500
subst 3499 48 5 2191 3501
subst 1449 48 0 3497 3502
mp 1236 2191 3503
intro 3504
gen 3505
mp 2032 2191 3506
intro 3507
dne 3508
intro 3509
gen 3510
mp 2035 3496 3511
intro 3512
imp 1237 89
imp 3514 89
imp 1830 3515
imp 3516 89
imp 3517 89
imp 399 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
spec 3521 1 2191
mp 2017 3375 2191
intro 3525
mp 2020 3176 3526
intro 3527
mp 2023 3524 3528
intro 3529
mp 3523 2191 3530
intro 3531
dne 3532
intro 3533
intro 3534
gen 3535
mp 1972 2732 3536
intro 3537
mp 1975 2191 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
mp 2029 3513 3544
intro 3545
imp 2073 819
imp 2745 3547
spec 2012 5 2191
spec 3548 1 3549
mp 1829 3550 2191
mp 1942 3551 2191
intro 3552
gen 3553
intro 3554
gen 3555
mp 2016 3546 3556
intro 3557
imp 735 819
spec 251 5 2191
spec 3559 1 3560
= 184 17
imp 3562 89
all 3563
imp 3564 89
spec 196 5 2191
= 2058 17
imp 3567 89
all 3568
imp 3569 89
= 184 2057
imp 3571 89
all 3572
imp 3573 89
= 444 2913
imp 3575 89
all 3576
imp 3577 89
imp 2959 2531
imp 3578 3579
spec 2771 748 2772
spec 3580 5 3581
spec 2008 5 2191
mp 1829 3583 2191
mp 3574 3582 3584
= 2058 748
imp 3586 89
all 3587
imp 3588 89
= 2914 2057
imp 3590 89
all 3591
imp 3592 89
imp 2599 2959
imp 3593 3594
spec 2974 2615 2975
spec 3595 5 3596
= 2914 69
imp 3598 89
all 3599
imp 3600 89
imp 136 3601
imp 132 3602
spec 3017 1 3018
spec 170 5 3604
spec 3603 1 3605
mp 123 3606 2191
mp 123 3607 2191
mp 3589 3597 3608
mp 1935 2191 2191
intro 3610
intro 3611
mp 1941 2191 3612
intro 3613
dne 3614
mp 1935 3609 3615
mp 3570 3585 3616
mp 3565 3566 3617
intro 3618
mp 215 3561 3619
intro 3620
intro 3621
gen 3622
gen 3623
mp 2013 3558 3624
intro 3625
+ 373 1
= 3627 748
imp 3628 89
all 3629
imp 3630 89
= 7 373
imp 3632 89
all 3633
imp 3634 89
* 51 17
s 3636
= 184 3637
imp 3638 89
all 3639
imp 3640 89
+ 3637 1
= 3642 5
imp 3643 89
all 3644
imp 3645 89
imp 3646 201
imp 3641 3647
imp 123 2531
imp 2667 3649
all 3650
s 55
spec 140 208 2191
spec 3651 3652 3653
spec 3648 2615 3654
= 208 3652
= 6 1
imp 3657 201
spec 125 208 2191
spec 3658 3652 3659
= 1 373
= 373 1
spec 15 1 2191
spec 14 51 3663
+ 5 51
= 1 3665
= 3665 1
s 2338
+ 5 0
s 3669
= 3670 208
add0 1
law 3672
refl 3668
law 3674
subst 3671 2338 1 3673 3675
addS 1 0
law 3677
subst 3667 3668 208 3676 3678
refl 2440
law 3680
subst 3666 2440 208 3679 3681
= 373 208
refl 3652
law 3684
subst 3683 55 1 2227 3685
subst 3662 208 2440 3682 3686
subst 3662 2440 371 3664 3687
subst 3661 3652 371 3688 3685
subst 3657 2440 371 3664 3682
subst 3657 371 3652 3689 3690
mp 3656 3660 3691
mp 3635 3655 3692
= 3642 2057
imp 3694 89
all 3695
imp 3696 89
imp 2599 3646
imp 3697 3698
* 51 127
s 3700
+ 3701 1
= 3702 17
imp 3703 89
all 3704
imp 3705 89
= 3702 5
imp 3707 89
all 3708
imp 3709 89
imp 123 3710
imp 3706 3711
all 3712
spec 140 3652 2191
spec 3713 2615 3714
spec 3699 2615 3715
= 3642 69
imp 3717 89
all 3718
imp 3719 89
imp 123 3720
imp 688 3721
imp 1829 3722
= 3642 163
imp 3724 89
all 3725
imp 3726 89
imp 123 3727
imp 688 3728
imp 2745 3729
all 3730
all 3731
spec 2002 51 2191
spec 3732 1 3733
spec 3731 1 3734
spec 3723 1 3735
mp 1969 3736 2191
spec 2864 1 2869
mp 2862 3738 2871
mp 1969 3739 2191
mp 692 3737 3740
spec 107 1 2191
mp 107 3741 3742
mp 3631 3716 3743
= 2615 2615
= 748 1
imp 3746 2599
spec 125 2615 2191
spec 3747 2615 3748
refl 2615
law 3750
mp 3745 3749 3751
mp 1927 3744 3752
mp 3631 3693 3753
intro 3754
gen 3755
mp 2009 3626 3756
intro 3757
= 1992 3290
imp 3759 89
all 3760
imp 3761 89
* 255 127
s 3763
+ 3764 1
* 256 127
= 3765 3766
imp 3767 89
all 3768
imp 3769 89
+ 3766 1
= 3771 5
imp 3772 89
all 3773
imp 3774 89
= 3765 5
imp 3776 89
all 3777
imp 3778 89
imp 3775 3779
imp 3770 3780
* 500 142
s 3782
+ 3783 1
= 3784 17
imp 3785 89
all 3786
imp 3787 89
= 3784 5
imp 3789 89
all 3790
imp 3791 89
imp 123 3792
imp 3788 3793
all 3794
* 276 5
s 163
spec 140 3797 2191
spec 3795 3796 3798
spec 3781 70 3799
+ 161 51
+ 3801 1
= 3802 3290
imp 3803 89
all 3804
imp 3805 89
= 1992 3801
imp 3807 89
all 3808
imp 3809 89
+ 3763 51
= 3765 3811
imp 3812 89
all 3813
imp 3814 89
+ 3811 1
= 3816 5
imp 3817 89
all 3818
imp 3819 89
imp 3820 3779
imp 3815 3821
+ 163 51
spec 3795 3823 3798
spec 3822 3796 3824
= 3797 3823
= 1991 1
imp 3827 3779
spec 125 3797 2191
spec 3828 3823 3829
* 5 127
+ 51 3831
= 1 3801
= 3801 1
+ 3831 51
+ 1565 1
+ 1 1565
= 3836 3837
spec 15 3831 2191
spec 3838 51 3839
= 3801 2440
* 1 142
= 1339 3842
spec 66 127 2191
spec 3843 5 3844
refl 3823
law 3846
subst 3841 163 3831 3845 3847
subst 3834 3835 3832 3840 3848
subst 3833 3823 3832 3849 3847
s 3831
+ 1565 51
= 1 3852
= 3852 1
+ 3831 0
s 3855
+ 1565 0
s 3857
= 3858 208
add0 3831
law 3860
refl 3856
law 3862
subst 3859 3855 3831 3861 3863
addS 3831 0
law 3865
subst 3854 3856 3851 3864 3866
refl 3835
law 3868
subst 3853 3835 3851 3867 3869
= 1991 208
refl 3797
law 3872
subst 3871 163 3831 3845 3873
subst 3827 3851 3835 3870 3874
subst 3827 3835 3832 3840 3875
subst 3827 3832 3823 3850 3876
mp 3826 3830 3877
mp 3810 3825 3878
+ 161 17
+ 3880 1
= 3881 3290
imp 3882 89
all 3883
imp 3884 89
= 3802 3880
imp 3886 89
all 3887
imp 3888 89
+ 3763 127
= 3816 3890
imp 3891 89
all 3892
imp 3893 89
+ 3890 1
= 3895 5
imp 3896 89
all 3897
imp 3898 89
imp 3899 3820
imp 3894 3900
+ 3782 51
+ 3902 1
= 3903 17
imp 3904 89
all 3905
imp 3906 89
= 3903 5
imp 3908 89
all 3909
imp 3910 89
imp 123 3911
imp 3907 3912
all 3913
+ 163 5
spec 140 3823 2191
spec 3914 3915 3916
spec 3901 3796 3917
= 162 161
imp 3919 89
all 3920
imp 3921 89
+ 3763 1
= 3923 3763
imp 3924 89
all 3925
imp 3926 89
+ 3763 5
= 3816 3928
imp 3929 89
all 3930
imp 3931 89
imp 692 3932
imp 3927 3933
+ 3782 1
= 3935 3782
imp 3936 89
all 3937
imp 3938 89
+ 3782 17
+ 3940 1
+ 3782 5
= 3941 3942
imp 3943 89
all 3944
imp 3945 89
imp 123 3946
imp 3939 3947
all 3948
* 391 255
+ 3950 1
= 3951 127
imp 3952 89
all 3953
imp 3954 89
+ 3950 17
+ 3956 1
= 3957 150
imp 3958 89
all 3959
imp 3960 89
imp 123 3961
imp 3955 3962
all 3963
all 3964
spec 159 163 2191
spec 3965 163 3966
spec 3949 51 3967
spec 3934 5 3968
spec 107 163 2191
mp 3922 3969 3970
mp 688 3971 2191
mp 3889 3918 3972
= 3915 3796
= 3880 1
imp 3975 3899
spec 125 3915 2191
spec 3976 3796 3977
+ 5 3831
= 1 3290
= 3290 1
+ 51 127
* 3982 5
+ 51 142
* 3984 17
= 3985 1
+ 372 163
+ 3636 161
= 3988 1
+ 5 163
+ 17 161
= 3991 25
refl 3990
law 3993
subst 3992 163 3831 3845 3994
+ 1 161
= 3988 3996
spec 56 5 2191
refl 3987
law 3999
subst 3997 372 5 3998 4000
subst 3989 3990 3979 3995 4001
* 3984 1
+ 55 1339
= 4003 4004
spec 2242 127 2243
spec 4005 5 4006
subst 3986 3987 3979 4002 4007
= 3290 2844
= 253 1
+ 127 51
+ 1 142
= 143 4012
spec 15 127 2191
spec 4013 51 4014
+ 142 51
= 1 4016
= 4016 1
+ 127 0
s 4019
+ 142 0
s 4021
= 4022 208
add0 127
law 4024
refl 4020
law 4026
subst 4023 4019 127 4025 4027
addS 127 0
law 4029
subst 4018 4020 276 4028 4030
refl 4011
law 4032
subst 4017 4011 276 4031 4033
subst 4010 4011 3982 4015 4034
refl 3796
law 4036
subst 4009 276 3982 4035 4037
subst 3981 3983 3979 4008 4038
subst 3980 3796 3979 4039 4037
+ 3831 5
spec 3838 5 3839
= 3880 42
refl 3915
law 4044
subst 4043 163 3831 3845 4045
subst 3975 4041 3979 4042 4046
subst 3975 3979 3796 4040 4047
mp 3974 3978 4048
mp 3885 3973 4049
mp 3806 3879 4050
mp 3762 3800 4051
= 2554 142
imp 4053 89
all 4054
imp 4055 89
= 3771 1337
imp 4057 89
all 4058
imp 4059 89
imp 136 4060
imp 4056 4061
= 2571 255
imp 4063 89
all 4064
imp 4065 89
= 2651 1304
imp 4067 89
all 4068
imp 4069 89
imp 123 4070
imp 4066 4071
all 4072
+ 1115 1
= 4074 127
imp 4075 89
all 4076
imp 4077 89
* 1115 17
+ 4079 1
= 4080 163
imp 4081 89
all 4082
imp 4083 89
imp 123 4084
imp 4078 4085
all 4086
all 4087
spec 172 276 2191
spec 4088 17 4089
spec 4073 5 4090
spec 4062 1 4091
mp 1990 4092 2191
mp 123 4093 2191
mp 3295 4052 4094
intro 4095
intro 4096
intro 4097
gen 4098
gen 4099
gen 4100
gen 4101
mp 2003 3758 4102
intro 4103
= 17 51
imp 4105 89
imp 1450 1976
imp 4106 4107
imp 1171 4108
spec 1980 5 2191
spec 4109 1 4110
mp 1167 4111 2191
= 51 5
imp 1969 2824
spec 204 51 2191
spec 4114 5 4115
mp 1829 4116 2191
subst 1237 5 51 2191 2215
mp 4113 4117 4118
intro 4119
mp 1965 4112 4120
spec 2888 1 2889
mp 201 4122 2191
mp 202 4121 4123
intro 4124
intro 4125
intro 4126
gen 4127
gen 4128
mp 1986 4104 4129
intro 4130
mp 1972 2191 2191
intro 4132
intro 4133
mp 1974 2191 4134
intro 4135
dne 4136
spec 1971 5 4137
mp 1167 4138 2191
mp 1965 4139 2191
mp 119 2191 4140
intro 4141
intro 4142
intro 4143
intro 4144
gen 4145
gen 4146
mp 1981 4131 4147
intro 4148
= 1923 183
imp 4150 89
all 4151
imp 4152 89
+ 406 1
= 4154 1917
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 1962 4164
all 4165
= 1923 0
imp 4167 89
all 4168
imp 4169 89
= 371 1917
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4170 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
ind 1962
spec 4178 0 2191
mp 1910 4182 2191
intro 4183
mp 4180 4181 4184
= 1923 253
imp 4186 89
all 4187
imp 4188 89
+ 523 1
= 4190 1917
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 2073 4200
spec 1958 5 2191
spec 4201 1 4202
mp 1942 4203 2191
mp 1956 2191 4204
intro 4205
gen 4206
mp 1961 2191 4207
intro 4208
dne 4209
intro 4210
gen 4211
mp 4166 4185 4212
mp 1963 4149 4213
intro 4214
= 3221 183
imp 4216 89
all 4217
imp 4218 89
* 404 404
= 4154 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
spec 1954 208 2191
* 406 406
= 7 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 3234 4234
imp 4235 89
= 8 2583
imp 4237 89
all 4238
imp 4239 89
= 1917 1
imp 4240 4241
imp 3234 4242
spec 229 3237 2191
spec 4243 6 4244
= 1080 5
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
= 8 276
imp 4251 89
all 4252
imp 4253 89
imp 4250 4254
spec 1913 6 2191
spec 4255 3237 4256
mp 4159 4257 2191
mp 4219 4245 4258
mp 1939 2191 2191
intro 4260
intro 4261
mp 1941 2191 4262
intro 4263
dne 4264
mp 1939 4259 4265
spec 1930 208 2191
subst 4236 3237 6 4266 4267
mp 4227 4228 4268
intro 4269
mp 1956 2191 4270
intro 4271
spec 1954 1 2191
= 25 183
imp 4274 89
all 4275
imp 4276 89
imp 136 2599
imp 2062 4278
= 2914 17
imp 4280 89
all 4281
imp 4282 89
imp 123 2959
imp 4283 4284
all 4285
spec 140 2615 2191
spec 4286 5 4287
spec 4279 6 4288
mp 1935 4289 3615
spec 117 5 2191
mp 4277 4290 4291
mp 4153 2191 4292
mp 4158 4293 2191
intro 4294
mp 4161 4273 4295
intro 4296
mp 1956 2191 4297
intro 4298
mp 4159 4272 4299
intro 4300
dne 4301
intro 4302
gen 4303
gen 4304
mp 1959 4215 4305
intro 4306
spec 107 2615 2191
mp 1927 2191 4308
spec 1921 1 2191
mp 1921 4309 4310
intro 4311
gen 4312
mp 1931 4307 4313
intro 4314
s 2615
+ 4316 2117
= 4317 3237
spec 1919 2117 2191
+ 5 5
+ 1915 4320
= 4321 1
+ 1 2615
+ 1 4323
+ 51 4324
= 1 1917
* 371 371
* 2238 2238
= 4328 1
+ 371 4323
spec 2365 1 2366
spec 2364 4323 4331
* 1 371
+ 2389 4333
* 51 2238
* 5 2238
+ 4335 4336
= 4337 1
+ 371 4333
+ 2238 4336
= 4340 2362
= 4336 1
+ 52 2615
* 5 51
+ 4344 748
+ 1 748
= 4345 4346
spec 53 1 2191
refl 4343
law 4349
subst 4347 52 1 4348 4350
* 5 371
+ 4344 59
= 4352 4353
spec 74 1 2191
spec 73 51 4355
spec 4354 1 4356
subst 4342 4343 4323 4351 4357
refl 4339
law 4359
subst 4341 4333 4323 4358 4360
+ 1 4336
= 4337 4362
= 4335 1
+ 1903 372
= 4365 1
+ 51 55
+ 51 372
= 4368 371
refl 4367
law 4370
subst 4369 55 1 2227 4371
= 4365 2231
refl 2390
law 4374
subst 4373 1903 51 2379 4375
subst 4366 4367 371 4372 4376
spec 2391 1 2397
subst 4364 2390 371 4377 4378
refl 4334
law 4380
subst 4363 2389 371 4379 4381
subst 4338 4339 4330 4361 4382
spec 2242 1 2243
spec 2241 371 4384
subst 4329 4334 4330 4383 4385
subst 4329 4330 4325 4332 4386
* 371 208
* 2238 6
= 4389 2239
refl 4388
law 4391
subst 4390 208 371 3690 4392
* 1 6
= 1917 4394
refl 3237
law 4396
subst 4395 208 371 3690 4397
subst 4241 4388 4327 4393 4398
subst 4241 4327 4325 4387 4399
subst 4326 3237 4325 4400 4397
+ 51 2615
+ 4402 2117
+ 51 748
+ 4404 4320
= 4405 1
+ 2615 2117
+ 51 4407
+ 748 4320
+ 51 4409
= 4410 371
= 4409 1
+ 2615 1
+ 1 4413
+ 748 5
+ 5 4415
= 4416 8
= 1923 4346
spec 15 2615 2191
spec 4418 1 4419
refl 4414
law 4421
subst 4417 4413 4323 4420 4422
+ 748 8
+ 5 1923
= 4424 4425
+ 2057 8
+ 5 2058
= 4427 4428
all 4429
spec 34 2615 2191
spec 4430 1 4431
spec 4426 1 4432
subst 4412 4414 4324 4423 4433
refl 4408
law 4435
subst 4411 4407 4324 4434 4436
+ 4404 1
+ 51 1923
= 4438 4439
spec 2365 2615 2366
spec 4440 2117 4441
subst 4406 4408 4325 4437 4442
+ 1 4320
= 4321 4444
= 1915 1
+ 2615 51
spec 4418 51 4419
+ 748 51
= 1 4449
= 4449 1
+ 2615 0
s 4452
+ 748 0
s 4454
= 4455 208
add0 2615
law 4457
refl 4453
law 4459
subst 4456 4452 2615 4458 4460
addS 2615 0
law 4462
subst 4451 4453 4316 4461 4463
refl 4447
law 4465
subst 4450 4447 4316 4464 4466
subst 4446 4447 4402 4448 4467
refl 4317
law 4469
subst 4445 4316 4402 4468 4470
subst 4322 4403 4325 4443 4471
subst 4322 4325 3237 4401 4472
mp 4318 4319 4473
intro 4474
gen 4475
mp 1922 4315 4476
intro 4477
imp 219 89
spec 251 1 2191
spec 250 5 4480
mp 4479 4481 2191
mp 201 2191 4482
intro 4483
dne 4484
intro 4485
gen 4486
gen 4487
mp 1914 4478 4488
intro 4489
+ 1897 0
= 4491 0
spec 1900 0 2191
= 4491 1
+ 0 0
add0 0
law 4496
= 4491 2338
mul0 0
law 4499
refl 4491
law 4501
subst 4498 1897 0 4500 4502
subst 4494 4495 0 4497 4503
mp 4492 4493 4504
intro 4505
mp 1902 2191 4506
= 2250 1903
spec 1905 0 2191
= 2250 1
= 1 1903
refl 1903
law 4512
subst 4511 1903 51 2379 4513
subst 4510 51 1903 4514 2254
mp 4508 4509 4515
intro 4516
mp 1907 4507 4517
intro 4518
mp 1910 4490 4519
intro 4520
* 500 127
s 4522
+ 4523 1
= 4524 1848
imp 4525 89
all 4526
imp 4527 89
+ 1853 4522
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 89
imp 1844 4537
imp 4538 89
imp 4539 89
imp 386 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
= 184 1652
imp 4549 89
all 4550
imp 4551 89
v n10
* 4553 555
= 59 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 401
all 4559
imp 4560 421
imp 4560 89
imp 4562 435
imp 4563 89
imp 4561 4564
imp 4565 89
imp 322 4566
imp 4552 4567
all 4568
all 4569
* 391 500
s 4571
* 4572 5
s 4573
= 2554 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 255
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 89
imp 4570 4588
imp 4589 89
imp 4590 89
imp 386 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 444 4574
imp 4600 89
all 4601
imp 4602 89
+ 4579 127
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 4570 4612
imp 4613 89
imp 4614 89
imp 386 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 1449
imp 4599 4624
= 184 4554
imp 4626 89
all 4627
imp 4628 89
v n11
* 4630 4553
= 59 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 401
all 4636
imp 4637 421
imp 4637 89
imp 4639 435
imp 4640 89
imp 4638 4641
imp 4642 89
imp 322 4643
imp 4629 4644
all 4645
all 4646
s 1837
* 4648 5
s 4649
= 254 4650
imp 4651 89
all 4652
imp 4653 89
* 1 4650
+ 4655 142
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4654 4661
imp 4662 89
imp 4663 89
imp 4647 4664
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
= 444 4650
imp 4676 89
all 4677
imp 4678 89
+ 4655 127
= 17 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
imp 4687 89
imp 4647 4688
imp 4689 89
imp 4690 89
imp 386 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 119
imp 4675 4700
all 4701
v n12
* 4703 4630
= 59 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 401
all 4709
imp 4710 421
imp 4710 89
imp 4712 435
imp 4713 89
imp 4711 4714
imp 4715 89
imp 322 4716
imp 554 4717
all 4718
all 4719
imp 4720 638
imp 4721 89
imp 4722 89
imp 386 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4720 587
imp 4732 89
imp 4733 89
imp 386 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 119
imp 4731 4743
all 4744
all 4745
spec 654 757 2191
spec 4746 757 4747
spec 4702 5 4748
spec 4625 701 4749
mp 1873 4750 2191
imp 1841 519
all 4752
all 4753
imp 4754 4537
imp 4755 89
imp 4756 89
imp 386 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4552 568
all 4766
all 4767
imp 4768 4612
imp 4769 89
imp 4770 89
imp 386 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 4623
= 59 4553
imp 4781 89
all 4782
imp 4783 89
imp 4784 401
all 4785
imp 4786 421
imp 4786 89
imp 4788 435
imp 4789 89
imp 4787 4790
imp 4791 89
imp 322 4792
imp 983 4793
all 4794
all 4795
imp 4796 1059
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
imp 983 4644
all 4808
all 4809
imp 4810 1059
imp 4811 89
imp 4812 89
imp 386 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4807 4821
all 4822
= 1306 5
imp 4824 89
all 4825
imp 4826 89
* 4703 506
= 59 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 401
all 4833
imp 4834 421
imp 4834 89
imp 4836 435
imp 4837 89
imp 4835 4838
imp 4839 89
imp 322 4840
imp 983 4841
all 4842
all 4843
imp 4844 1059
imp 4845 89
imp 4846 89
imp 386 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 1070 4855
all 4856
all 4857
imp 4827 4858
spec 1684 127 2191
spec 4859 17 4860
mp 1364 4861 2191
spec 4823 757 4862
spec 4780 701 4863
* 255 506
= 184 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 568
all 4870
all 4871
* 127 500
s 4873
* 4874 5
s 4875
= 1790 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 1788
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 89
imp 4872 4890
imp 4891 89
imp 4892 89
imp 386 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
= 184 506
imp 4902 89
all 4903
imp 4904 89
imp 4905 568
all 4906
all 4907
* 501 5
s 4909
= 444 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 127
= 17 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
imp 4923 89
imp 4908 4924
imp 4925 89
imp 4926 89
imp 386 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
* 255 555
= 184 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 4793
all 4941
all 4942
* 127 391
s 4944
* 4945 5
s 4946
= 1790 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 1788
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 4960 89
imp 4943 4961
imp 4962 89
imp 4963 89
imp 386 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
all 4972
imp 4935 4973
spec 1822 17 2191
spec 4974 1 4975
mp 1887 4976 2191
spec 4901 127 4977
mp 4765 4864 4978
mp 4548 4751 4979
intro 4980
intro 4981
gen 4982
gen 4983
intro 4984
intro 4985
gen 4986
gen 4987
mp 1896 4521 4988
intro 4989
* 256 391
= 184 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 519
all 4996
all 4997
+ 338 1
* 784 5
s 5000
= 4999 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 337
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 89
imp 4998 5015
imp 5016 89
imp 5017 89
imp 386 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 1819 5026
all 5027
* 0 500
= 184 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 440
all 5034
all 5035
* 0 127
s 5037
+ 5038 1
* 0 142
s 5040
* 5041 5
s 5042
= 5039 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 5037
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 89
imp 5036 5057
imp 5058 89
imp 5059 89
imp 386 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
ind 1819
imp 888 519
all 5070
all 5071
+ 5041 1
s 3796
= 5073 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 5040
= 17 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
imp 5087 89
imp 5072 5088
imp 5089 89
imp 5090 89
imp 386 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
* 0 17
= 1 5100
spec 49 5 2191
refl 3498
law 5103
subst 5101 3498 0 5102 5104
imp 390 519
all 5106
all 5107
imp 5108 457
imp 5109 89
imp 5110 89
imp 386 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
subst 3499 48 0 3497 3501
spec 683 5 2191
subst 5119 0 48 5120 5121
subst 5099 0 3498 5105 5122
mp 5068 5069 5123
imp 888 568
all 5125
all 5126
* 253 255
s 5128
+ 5129 1
= 5130 5074
imp 5131 89
all 5132
imp 5133 89
+ 5079 5128
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 5127 5143
imp 5144 89
imp 5145 89
imp 386 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
+ 17 2844
* 208 17
+ 127 3831
= 5157 1
+ 2844 17
* 6 127
= 1 5160
= 5160 1
* 371 17
* 2238 127
= 5164 1
+ 1 127
= 128 5166
spec 15 17 2191
spec 5167 2844 5168
+ 3636 2844
+ 3700 3831
+ 1 3831
= 5171 5172
spec 56 17 2191
refl 5170
law 5175
subst 5173 3636 17 5174 5176
spec 2241 17 4384
subst 5165 5170 5155 5177 5178
subst 5165 5155 5159 5169 5179
* 1 127
= 5160 5181
refl 5156
law 5183
subst 5182 208 371 3690 5184
subst 5162 5163 5159 5180 5185
subst 5161 5156 5159 5186 5184
subst 5158 5159 5156 5187 5169
* 500 506
+ 506 5189
= 184 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 568
all 5195
all 5196
* 142 500
+ 500 5198
s 5199
* 5200 5
s 5201
= 444 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 127
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
imp 5215 89
imp 5197 5216
imp 5217 89
imp 5218 89
imp 386 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
+ 5 64
* 208 5
+ 17 2841
= 5230 1
+ 64 5
* 6 17
= 1 5233
= 5233 1
* 371 5
* 2238 17
= 5237 1
= 25 42
spec 15 5 2191
spec 5239 64 5240
+ 372 64
+ 3636 2841
+ 1 2841
= 5243 5244
refl 5242
law 5246
subst 5245 372 5 3998 5247
spec 2241 5 4384
subst 5238 5242 5228 5248 5249
subst 5238 5228 5232 5241 5250
= 5233 2844
refl 5229
law 5253
subst 5252 208 371 3690 5254
subst 5235 5236 5232 5251 5255
subst 5234 5229 5232 5256 5254
subst 5231 5232 5229 5257 5241
= 184 5189
imp 5259 89
all 5260
imp 5261 89
imp 5262 568
all 5263
all 5264
s 5198
* 5266 5
s 5267
= 444 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 127
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 5265 5282
imp 5283 89
imp 5284 89
imp 386 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
= 1744 5202
imp 5294 89
all 5295
imp 5296 89
+ 5207 1742
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 5197 5306
imp 5307 89
imp 5308 89
imp 386 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5293 5317
+ 555 500
= 184 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 4793
all 5324
all 5325
+ 500 127
s 5327
+ 5328 1
+ 391 142
s 5330
* 5331 5
s 5332
= 5329 5333
imp 5334 89
all 5335
imp 5336 89
* 1 5333
+ 5338 5327
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5337 5344
imp 5345 89
imp 5346 89
imp 5326 5347
imp 5348 89
imp 5349 89
imp 386 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 4807 5358
all 5359
imp 1876 638
imp 5361 89
imp 5362 89
imp 386 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
= 59 4630
imp 5372 89
all 5373
imp 5374 89
imp 5375 401
all 5376
imp 5377 421
imp 5377 89
imp 5379 435
imp 5380 89
imp 5378 5381
imp 5382 89
imp 322 5383
imp 983 5384
all 5385
all 5386
imp 5387 1059
imp 5388 89
imp 5389 89
imp 386 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
+ 4553 500
= 184 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 5384
all 5404
all 5405
+ 506 142
s 5407
* 5408 5
s 5409
= 1744 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 1742
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5423 89
imp 5406 5424
imp 5425 89
imp 5426 89
imp 386 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5398 5435
all 5436
all 5437
imp 4935 5438
spec 1778 17 2191
spec 5439 5 5440
mp 5371 5441 2191
spec 5360 2844 5442
spec 5318 64 5443
mp 1819 5444 2191
subst 5227 5228 5229 5258 5445
subst 5154 5155 5156 5188 5446
intro 5447
gen 5448
mp 5028 5124 5449
intro 5450
gen 5451
gen 5452
mp 1823 4990 5453
intro 5454
imp 505 568
all 5456
all 5457
imp 5458 539
imp 5459 89
imp 5460 89
imp 386 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
+ 506 501
= 184 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 568
all 5475
all 5476
+ 500 253
s 5478
* 5479 5
s 5480
= 1744 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 1742
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
imp 5494 89
imp 5477 5495
imp 5496 89
imp 5497 89
imp 386 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5469 5506
all 5507
imp 1775 5508
all 5509
+ 391 0
= 184 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 519
all 5516
all 5517
+ 142 127
s 5519
+ 5520 1
+ 255 0
s 5522
* 5523 5
s 5524
= 5521 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5519
= 17 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 89
imp 5518 5539
imp 5540 89
imp 5541 89
imp 386 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5119 5550
all 5551
ind 1775
+ 506 0
= 184 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 568
all 5559
all 5560
+ 500 0
s 5562
* 5563 5
s 5564
= 1744 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 1742
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 89
imp 5561 5579
imp 5580 89
imp 5581 89
imp 386 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5108 672
imp 5591 89
imp 5592 89
imp 386 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 390 568
all 5602
all 5603
imp 5604 672
imp 5605 89
imp 5606 89
imp 386 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5604 457
imp 5616 89
imp 5617 89
imp 386 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 2829
imp 5615 5627
imp 390 4793
all 5629
all 5630
= 254 373
imp 5632 89
all 5633
imp 5634 89
+ 378 142
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 89
imp 5631 5644
imp 5645 89
imp 5646 89
imp 386 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5631 457
imp 5656 89
imp 5657 89
imp 386 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 119
imp 5655 5667
all 5668
imp 554 5384
all 5670
all 5671
imp 5672 638
imp 5673 89
imp 5674 89
imp 386 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5672 587
imp 5684 89
imp 5685 89
imp 386 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 119
imp 5683 5695
all 5696
all 5697
spec 654 17 2191
spec 5698 0 5699
spec 5669 0 5700
spec 5628 1 5701
spec 683 17 2191
mp 5601 5702 5703
mp 5119 5704 2191
+ 5523 1
= 5706 5074
imp 5707 89
all 5708
imp 5709 89
+ 5079 5522
= 17 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
imp 5718 89
imp 5127 5719
imp 5720 89
imp 5721 89
imp 386 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
+ 17 0
= 1 4019
add0 17
law 5733
refl 5731
law 5735
subst 5732 5731 17 5734 5736
= 1 5731
add0 5
law 5739
refl 3669
law 5741
subst 5738 3669 5 5740 5742
subst 4935 5 3669 5743 2191
subst 5730 17 5731 5737 5744
subst 5590 0 1 5705 5745
intro 5746
gen 5747
mp 5552 5553 5748
imp 554 4793
all 5750
all 5751
imp 5752 587
imp 5753 89
imp 5754 89
imp 386 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5398 89
all 5766
imp 5767 89
spec 1113 127 2191
spec 5768 5 5769
+ 555 1115
= 184 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 4793
all 5776
all 5777
+ 1746 1
+ 391 256
s 5780
* 5781 5
s 5782
= 5779 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 1745
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
imp 5796 89
imp 5778 5797
imp 5798 89
imp 5799 89
imp 386 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 555 391
= 184 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 4793
all 5814
all 5815
+ 391 255
s 5817
* 5818 5
s 5819
= 5329 5820
imp 5821 89
all 5822
imp 5823 89
* 1 5820
+ 5825 5327
= 17 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5824 5831
imp 5832 89
imp 5833 89
imp 5816 5834
imp 5835 89
imp 5836 89
imp 386 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 659 607
all 5846
imp 5847 89
s 506
+ 4553 5849
= 184 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 5384
all 5855
all 5856
+ 391 127
s 5858
+ 5859 1
s 5470
* 5861 5
s 5862
= 5860 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 5858
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
imp 5876 89
imp 5857 5877
imp 5878 89
imp 5879 89
imp 386 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5847 209
imp 5848 119
imp 5890 89
imp 5889 5891
imp 1119 4793
all 5893
all 5894
= 254 1125
imp 5896 89
all 5897
imp 5898 89
+ 1130 142
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 5895 5908
imp 5909 89
imp 5910 89
imp 386 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 4905 5384
all 5920
all 5921
= 254 4910
imp 5923 89
all 5924
imp 5925 89
+ 4915 142
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 89
imp 5922 5935
imp 5936 89
imp 5937 89
imp 386 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
= 184 5849
imp 5947 89
all 5948
imp 5949 89
imp 5950 5384
all 5951
all 5952
s 501
* 5954 5
s 5955
= 444 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 127
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
imp 5969 89
imp 5953 5970
imp 5971 89
imp 5972 89
imp 386 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 602 400
imp 395 5982
all 5983
imp 5984 1151
imp 5984 89
imp 5986 1153
imp 5987 89
imp 5985 5988
imp 5989 89
imp 5981 5990
imp 5946 5991
= 184 555
imp 5993 89
all 5994
imp 5995 89
= 59 4703
imp 5997 89
all 5998
imp 5999 89
imp 6000 401
all 6001
imp 6002 421
imp 6002 89
imp 6004 435
imp 6005 89
imp 6003 6006
imp 6007 89
imp 322 6008
imp 5996 6009
all 6010
all 6011
* 1115 5
s 6013
= 254 6014
imp 6015 89
all 6016
imp 6017 89
* 1 6014
+ 6019 142
= 17 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6018 6025
imp 6026 89
imp 6027 89
imp 6012 6028
imp 6029 89
imp 6030 89
imp 386 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
s 555
= 184 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 6009
all 6045
all 6046
s 1115
* 6048 5
s 6049
= 444 6050
imp 6051 89
all 6052
imp 6053 89
* 1 6050
+ 6055 127
= 17 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
imp 6063 89
imp 6047 6064
imp 6065 89
imp 6066 89
imp 386 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 659 400
imp 510 6076
all 6077
imp 6078 1151
imp 6078 89
imp 6080 1153
imp 6081 89
imp 6079 6082
imp 6083 89
imp 6075 6084
imp 6039 6085
all 6086
v n13
= 59 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 401
all 6093
imp 6094 421
imp 6094 89
imp 6096 435
imp 6097 89
imp 6095 6098
imp 6099 89
imp 322 6100
imp 554 6101
all 6102
all 6103
imp 6104 638
imp 6105 89
imp 6106 89
imp 386 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 1119 6101
all 6116
all 6117
imp 6118 1139
imp 6119 89
imp 6120 89
imp 386 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 559 607
all 6130
imp 6131 1151
imp 6131 89
imp 6133 1153
imp 6134 89
imp 6132 6135
imp 6136 89
imp 6129 6137
imp 6115 6138
all 6139
all 6140
spec 1162 142 2191
spec 6141 17 6142
spec 6087 1 6143
spec 5992 5 6144
mp 5763 6145 2191
mp 5919 6146 2191
mp 5890 2191 2191
intro 6148
intro 6149
mp 5892 6147 6150
intro 6151
dne 6152
mp 5848 6153 2191
subst 1237 5 1 6154 2215
imp 888 5384
all 6156
all 6157
+ 5331 1
= 6159 5074
imp 6160 89
all 6161
imp 6162 89
+ 5079 5330
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 6158 6172
imp 6173 89
imp 6174 89
imp 386 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
s 148
+ 142 183
= 1743 1
+ 17 142
+ 51 6187
+ 255 276
= 1 6189
= 6189 1
+ 51 17
+ 142 6192
+ 255 3982
= 6194 1
+ 51 148
+ 51 1742
= 6197 371
+ 1 255
= 3003 6199
spec 15 142 2191
spec 6200 17 6201
refl 6196
law 6203
subst 6198 148 6187 6202 6204
+ 255 371
+ 51 3003
= 6206 6207
+ 500 8
+ 5 3113
= 6209 6210
all 6211
spec 34 142 2191
spec 6212 51 6213
spec 6208 17 6214
subst 6195 6196 6188 6205 6215
= 6189 3003
= 276 1
+ 17 51
spec 5167 51 5168
= 1 4011
= 4011 1
s 5731
= 4020 208
refl 6223
law 6225
subst 6224 5731 17 5734 6226
addS 17 0
law 6228
subst 6222 6223 183 6227 6229
refl 6219
law 6231
subst 6221 6219 183 6230 6232
subst 6218 6219 6192 6220 6233
refl 6185
law 6235
subst 6217 183 6192 6234 6236
subst 6191 6193 6188 6216 6237
subst 6190 6185 6188 6238 6236
+ 6187 51
+ 127 255
+ 6241 51
= 6242 1
+ 17 3984
+ 127 371
+ 51 128
= 6245 6246
+ 142 8
+ 5 143
= 6248 6249
all 6250
spec 34 17 2191
spec 6251 51 6252
spec 6247 142 6253
+ 17 4016
+ 255 51
+ 127 6256
= 6257 128
spec 6200 51 6201
refl 6255
law 6260
subst 6258 4016 3984 6259 6261
+ 6241 1
+ 127 3003
= 6263 6264
+ 142 5
+ 6266 1
= 6267 6248
all 6268
spec 23 17 2191
spec 6269 142 6270
spec 6265 51 6271
subst 6243 6255 6244 6262 6272
subst 6243 6244 6188 6254 6273
s 6187
= 1 6242
+ 6187 0
s 6277
+ 6241 0
s 6279
= 6280 208
add0 6187
law 6282
refl 6278
law 6284
subst 6281 6277 6187 6283 6285
addS 6187 0
law 6287
subst 6243 6278 6275 6286 6288
refl 6240
law 6290
subst 6276 6240 6275 6289 6291
= 1743 208
refl 6184
law 6294
subst 6293 148 6187 6202 6295
subst 6186 6275 6240 6292 6296
subst 6186 6240 6188 6274 6297
subst 6186 6188 6185 6239 6298
+ 4553 506
s 6300
= 184 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 5384
all 6306
all 6307
s 1734
s 6309
* 6310 5
s 6311
= 444 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 127
= 17 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
imp 6325 89
imp 6308 6326
imp 6327 89
imp 6328 89
imp 386 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
refl 128
law 6338
= 59 1745
imp 6340 89
all 6341
imp 6342 89
imp 6343 400
imp 659 6344
all 6345
imp 6346 89
= 184 6300
imp 6348 89
all 6349
imp 6350 89
imp 6351 5384
all 6352
all 6353
* 6309 5
s 6355
= 444 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 127
= 17 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
imp 6369 89
imp 6354 6370
imp 6371 89
imp 6372 89
imp 386 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
= 59 5817
imp 6382 89
all 6383
imp 6384 89
imp 6385 400
imp 395 6386
all 6387
imp 6388 89
imp 6389 6337
imp 6381 6390
imp 983 6009
all 6392
all 6393
imp 6394 1059
imp 6395 89
imp 6396 89
imp 386 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 505 6009
all 6406
all 6407
imp 6408 539
imp 6409 89
imp 6410 89
imp 386 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 514 6419
imp 6405 6420
all 6421
spec 1077 142 2191
spec 6422 148 6423
spec 6391 128 6424
mp 5845 6425 2191
imp 6346 5847
imp 5847 6346
imp 6428 89
imp 6427 6429
+ 391 17
= 59 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 400
imp 395 6436
all 6437
imp 395 1177
all 6439
imp 6438 6440
imp 6440 6438
imp 6442 89
imp 6441 6443
imp 6444 89
spec 1704 142 2191
spec 6445 17 6446
mp 6427 2191 2191
intro 6448
intro 6449
mp 6430 6447 6450
intro 6451
dne 6452
mp 6346 6453 2191
mp 5847 2191 6454
intro 6455
mp 6347 6426 6456
subst 6337 128 128 6339 6457
subst 6183 6184 6185 6299 6458
subst 5888 1 5 6155 6459
mp 5808 2191 6460
intro 6461
mp 5889 2191 2191
intro 6463
intro 6464
mp 5892 6147 6465
intro 6466
dne 6467
mp 5847 6468 2191
subst 1237 5 208 6469 2215
+ 391 253
s 6471
+ 6472 1
= 6473 5074
imp 6474 89
all 6475
imp 6476 89
+ 5079 6471
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 89
imp 6158 6486
imp 6487 89
imp 6488 89
imp 386 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
s 128
+ 127 208
s 6266
= 6500 1
+ 51 5166
+ 142 6
= 1 6503
= 6503 1
+ 142 2238
= 6506 1
+ 51 6266
= 6508 371
spec 4013 1 4014
refl 6246
law 6511
subst 6509 128 5166 6510 6512
+ 142 371
+ 51 143
= 6514 6515
+ 255 8
+ 5 3003
= 6517 6518
all 6519
spec 34 127 2191
spec 6520 51 6521
spec 6516 1 6522
subst 6507 6246 6502 6513 6523
= 6503 143
refl 6499
law 6526
subst 6525 208 371 3690 6527
subst 6505 6245 6502 6524 6528
subst 6504 6499 6502 6529 6527
+ 5166 51
+ 5 142
+ 6532 51
= 6533 1
+ 1 3982
+ 5 371
= 6536 2363
spec 34 1 2191
spec 33 51 6538
spec 6537 127 6539
+ 1 4011
+ 5 4016
= 6542 8
refl 6541
law 6544
subst 6543 4011 3982 4015 6545
+ 6532 1
= 6547 6249
spec 23 1 2191
spec 22 127 6549
spec 6548 51 6550
subst 6534 6541 6535 6546 6551
subst 6534 6535 6502 6540 6552
s 5166
= 1 6533
+ 5166 0
s 6556
+ 6532 0
s 6558
= 6559 208
add0 5166
law 6561
refl 6557
law 6563
subst 6560 6556 5166 6562 6564
addS 5166 0
law 6566
subst 6534 6557 6554 6565 6567
refl 6531
law 6569
subst 6555 6531 6554 6568 6570
= 6500 208
refl 6498
law 6573
subst 6572 128 5166 6510 6574
subst 6501 6554 6531 6571 6575
subst 6501 6531 6502 6553 6576
subst 6501 6502 6499 6530 6577
= 1080 6312
imp 6579 89
all 6580
imp 6581 89
+ 6317 276
= 17 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6590 89
imp 6308 6591
imp 6592 89
imp 6593 89
imp 386 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6388 6602
imp 6381 6603
imp 6408 1093
imp 6605 89
imp 6606 89
imp 386 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 512 6615
imp 6405 6616
all 6617
spec 1108 142 2191
spec 6618 148 6619
spec 6604 128 6620
mp 5845 6621 2191
mp 6428 2191 2191
intro 6623
intro 6624
mp 6430 6447 6625
intro 6626
dne 6627
mp 5847 6628 2191
mp 6346 6622 6629
subst 6337 6498 6499 6578 6630
subst 6497 6184 6185 6299 6631
subst 5888 208 5 6470 6632
mp 5808 2191 6633
intro 6634
mp 5848 6462 6635
intro 6636
dne 6637
intro 6638
imp 5922 4924
imp 6640 89
imp 6641 89
imp 386 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
= 5860 6356
imp 6651 89
all 6652
imp 6653 89
+ 6361 5858
= 17 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 89
imp 6354 6663
imp 6664 89
imp 6665 89
imp 386 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6650 6674
spec 6675 1 2191
mp 5763 6676 2191
mp 5845 6639 6677
mp 5808 2191 6678
intro 6679
gen 6680
mp 5765 5770 6681
intro 6682
dne 6683
intro 6684
gen 6685
intro 6686
gen 6687
mp 5510 5749 6688
intro 6689
gen 6690
gen 6691
mp 1779 5455 6692
intro 6693
= 59 5519
imp 6695 89
all 6696
imp 6697 89
imp 6698 400
imp 606 6699
spec 6700 1 2191
mp 399 6701 2191
= 70 142
imp 6703 89
all 6704
imp 6705 89
= 70 6266
imp 6707 89
all 6708
imp 6709 89
imp 1167 6710
imp 6706 6711
spec 1689 1 2191
spec 1688 17 6713
spec 6712 5 6714
mp 399 6715 2191
mp 731 6716 2191
mp 1695 6702 6717
intro 6718
intro 6719
gen 6720
intro 6721
mp 1699 2191 6722
spec 1071 1 2191
mp 399 6724 2191
imp 6710 1167
imp 6706 6726
spec 1285 1 2191
spec 1284 17 6728
spec 6727 5 6729
mp 399 6730 2191
mp 1695 6731 2191
mp 731 6725 6732
intro 6733
intro 6734
gen 6735
intro 6736
mp 1700 6723 6737
intro 6738
gen 6739
gen 6740
mp 1705 6694 6741
intro 6742
= 1339 1691
imp 6744 89
all 6745
imp 6746 89
= 1339 17
imp 6748 89
all 6749
= 1306 5519
imp 6751 89
all 6752
imp 6753 89
* 142 8
= 6755 1691
spec 6752 8 2191
* 255 18
= 6758 1
+ 1337 1339
+ 3008 1304
= 6761 1
= 1305 143
refl 1349
law 6764
subst 6763 1339 17 2191 6765
+ 1 1304
= 6761 6767
refl 6760
law 6769
subst 6768 1337 127 2191 6770
subst 6762 1349 1691 6766 6771
* 255 25
+ 3008 1306
= 6773 6774
* 500 8
* 500 5
* 500 1
+ 6777 6778
= 6776 6779
all 6780
spec 74 142 2191
spec 6781 5 6782
spec 6775 1 6783
subst 6759 6760 1691 6772 6784
mp 6756 6757 6785
intro 6786
mp 6754 2191 6787
intro 6788
gen 6789
mp 6750 2191 6790
intro 6791
dne 6792
mp 6747 2191 6793
intro 6794
gen 6795
mp 704 2191 6796
intro 6797
dne 6798
intro 6799
intro 6800
gen 6801
gen 6802
gen 6803
mp 1690 6743 6804
intro 6805
imp 505 1665
all 6807
all 6808
imp 6809 539
imp 6810 89
imp 6811 89
imp 386 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 550 6820
all 6821
imp 1681 6822
all 6823
= 59 1837
imp 6825 89
all 6826
imp 6827 89
imp 6828 401
all 6829
imp 6830 421
imp 6830 89
imp 6832 435
imp 6833 89
imp 6831 6834
imp 6835 89
imp 322 6836
imp 390 6837
all 6838
all 6839
imp 6840 457
imp 6841 89
imp 6842 89
imp 386 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 468 6851
all 6852
ind 1681
imp 390 1665
all 6855
all 6856
imp 6857 457
imp 6858 89
imp 6859 89
imp 386 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 443 672
imp 6869 89
imp 6870 89
imp 386 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 5119 2829
imp 5601 6880
imp 5604 5644
imp 6882 89
imp 6883 89
imp 386 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 5626 119
imp 6892 6893
all 6894
imp 5752 638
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
imp 5763 119
imp 6906 6907
all 6908
all 6909
spec 654 5 2191
spec 6910 0 6911
spec 6895 0 6912
spec 6881 1 6913
mp 6879 6914 5121
mp 468 6915 2191
spec 683 69 2191
subst 6868 0 1 6916 6917
intro 6918
gen 6919
mp 6853 6854 6920
imp 598 89
all 6922
imp 4807 89
all 6924
imp 6925 89
spec 1113 17 2191
spec 6926 5 6927
imp 1119 4567
all 6929
all 6930
imp 6931 5908
imp 6932 89
imp 6933 89
imp 386 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 554 4567
all 6943
all 6944
imp 6945 587
imp 6946 89
imp 6947 89
imp 386 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 5950 4644
all 6957
all 6958
imp 6959 5970
imp 6960 89
imp 6961 89
imp 386 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 1122 5908
imp 6971 89
imp 6972 89
imp 386 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 4905 4793
all 6982
all 6983
imp 6984 5935
imp 6985 89
imp 6986 89
imp 386 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 5950 4793
all 6996
all 6997
imp 6998 5970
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
imp 659 5982
all 7010
imp 7011 1151
imp 7011 89
imp 7013 1153
imp 7014 89
imp 7012 7015
imp 7016 89
imp 7009 7017
imp 6995 7018
imp 5996 5384
all 7020
all 7021
imp 7022 6028
imp 7023 89
imp 7024 89
imp 386 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 6044 5384
all 7034
all 7035
imp 7036 6064
imp 7037 89
imp 7038 89
imp 386 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 395 6076
all 7048
imp 7049 1151
imp 7049 89
imp 7051 1153
imp 7052 89
imp 7050 7053
imp 7054 89
imp 7047 7055
imp 7033 7056
all 7057
imp 554 6009
all 7059
all 7060
imp 7061 638
imp 7062 89
imp 7063 89
imp 386 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 1119 6009
all 7073
all 7074
imp 7075 1139
imp 7076 89
imp 7077 89
imp 386 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 510 607
all 7087
imp 7088 1151
imp 7088 89
imp 7090 1153
imp 7091 89
imp 7089 7092
imp 7093 89
imp 7086 7094
imp 7072 7095
all 7096
all 7097
spec 1162 127 2191
spec 7098 17 7099
spec 7058 1 7100
spec 7019 5 7101
mp 598 7102 2191
mp 6981 7103 2191
mp 612 2191 2191
intro 7105
intro 7106
mp 614 7104 7107
intro 7108
dne 7109
mp 611 7110 2191
subst 1237 5 1 7111 2215
= 59 1845
imp 7113 89
all 7114
imp 7115 89
imp 7116 607
all 7117
imp 7118 89
imp 4905 4644
all 7120
all 7121
imp 7122 4924
imp 7123 89
imp 7124 89
imp 386 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
= 59 4571
imp 7134 89
all 7135
imp 7136 89
imp 7137 5982
all 7138
imp 7139 89
imp 7140 6970
imp 7133 7141
imp 983 4717
all 7143
all 7144
imp 7145 1059
imp 7146 89
imp 7147 89
imp 386 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 505 4717
all 7157
all 7158
imp 7159 539
imp 7160 89
imp 7161 89
imp 386 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 6832 7170
imp 7156 7171
all 7172
spec 1077 1433 2191
spec 7173 17 7174
spec 7142 1 7175
mp 6956 7176 2191
* 255 142
= 1339 7178
imp 7179 89
all 7180
imp 7181 89
= 1306 1845
imp 7183 89
all 7184
imp 7185 89
imp 7137 1177
all 7187
imp 659 1177
all 7189
imp 7188 7190
imp 7186 7191
= 6778 17
imp 7193 89
all 7194
imp 7195 89
imp 1179 6440
imp 7196 7197
all 7198
spec 1185 127 2191
spec 7199 1433 7200
spec 7192 17 7201
= 1788 1433
spec 7180 142 2191
= 1 7178
* 1 255
= 1306 7206
spec 66 142 2191
spec 7207 127 7208
refl 1433
law 7210
subst 7205 1433 1788 7209 7211
mp 7203 7204 7212
intro 7213
mp 7182 7202 7214
mp 7118 7215 2191
mp 609 2191 7216
intro 7217
mp 7119 7177 7218
subst 6970 1 5 7112 7219
mp 6942 2191 7220
intro 7221
mp 610 2191 2191
intro 7223
intro 7224
mp 614 7104 7225
intro 7226
dne 7227
mp 609 7228 2191
subst 1237 5 208 7229 2215
= 1080 5956
imp 7231 89
all 7232
imp 7233 89
+ 5961 276
= 17 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7242 89
imp 6959 7243
imp 7244 89
imp 7245 89
imp 386 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7139 7254
imp 7133 7255
imp 7159 1093
imp 7257 89
imp 7258 89
imp 386 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 6830 7267
imp 7156 7268
all 7269
spec 1108 1433 2191
spec 7270 17 7271
spec 7256 1 7272
mp 6956 7273 2191
imp 5847 611
imp 7275 89
imp 7118 7276
imp 7276 7118
imp 7278 89
imp 7277 7279
imp 7190 89
imp 6440 7281
imp 7282 89
imp 7188 7283
imp 7283 7188
imp 7285 89
imp 7284 7286
imp 7287 89
* 506 127
= 59 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 1177
all 7294
imp 510 1177
all 7296
imp 7297 1641
imp 7298 89
imp 7295 7299
imp 7299 7295
imp 7301 89
imp 7300 7302
imp 7303 89
all 7304
spec 1650 142 2191
spec 7305 127 7306
spec 7288 17 7307
mp 7278 2191 2191
intro 7309
intro 7310
mp 7280 7308 7311
intro 7312
dne 7313
= 1306 142
imp 7315 89
all 7316
imp 7317 89
= 6778 255
imp 7319 89
all 7320
imp 7321 89
imp 7190 6440
imp 7322 7323
* 391 1
= 7325 17
imp 7326 89
all 7327
imp 7328 89
imp 1179 7297
imp 7329 7330
all 7331
spec 1185 142 2191
spec 7332 127 7333
spec 7324 17 7334
mp 7318 7335 2191
mp 609 7336 2191
mp 5847 2191 7337
mp 609 7338 2191
intro 7339
mp 7276 7314 7340
mp 7118 7274 7341
subst 6970 208 5 7230 7342
mp 6942 2191 7343
intro 7344
mp 611 7222 7345
intro 7346
dne 7347
intro 7348
imp 6984 4924
imp 7350 89
imp 7351 89
imp 386 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 7133
spec 7361 1 2191
mp 598 7362 2191
mp 6956 7349 7363
mp 6942 2191 7364
intro 7365
gen 7366
mp 6923 6928 7367
intro 7368
dne 7369
intro 7370
gen 7371
intro 7372
gen 7373
mp 6824 6921 7374
intro 7375
gen 7376
gen 7377
mp 1685 6806 7378
intro 7379
= 701 757
imp 7381 89
all 7382
imp 7383 89
= 1339 1433
imp 7385 89
all 7386
imp 7387 89
= 59 7178
imp 7389 89
all 7390
imp 7391 89
imp 7392 1177
all 7393
imp 602 1177
all 7395
imp 7394 7396
imp 7388 7397
= 1306 17
imp 7399 89
all 7400
imp 7401 89
imp 1179 7190
imp 7402 7403
all 7404
spec 1185 17 2191
spec 7405 69 7406
spec 7398 1 7407
= 69 69
spec 7382 5 2191
refl 69
law 7411
mp 7409 7410 7412
intro 7413
mp 7384 7408 7414
mp 1640 7415 2191
mp 1181 2191 7416
= 70 757
imp 7418 89
all 7419
imp 7420 89
= 701 1433
imp 7422 89
all 7423
imp 7424 89
imp 7394 1181
imp 7425 7426
imp 6750 89
imp 1179 7396
imp 7428 7429
all 7430
spec 1185 5 2191
spec 7431 69 7432
spec 7427 1 7433
= 2841 69
spec 7419 17 2191
= 1 757
= 701 5181
spec 66 17 2191
spec 7438 5 7439
subst 7437 69 2841 7440 7412
mp 7435 7436 7441
intro 7442
mp 7421 7434 7443
mp 1640 7444 2191
mp 1179 7417 7445
intro 7446
intro 7447
mp 1644 2191 7448
imp 1638 399
imp 399 1638
imp 7451 89
imp 7450 7452
imp 731 5982
all 7454
imp 731 6076
all 7456
imp 7392 606
imp 606 7392
imp 7459 89
imp 7458 7460
imp 7461 89
imp 7457 7462
imp 395 400
imp 731 7464
all 7465
= 59 3118
imp 7467 89
all 7468
imp 7469 89
imp 7470 731
imp 731 7470
imp 7472 89
imp 7471 7473
imp 7474 89
imp 7466 7475
all 7476
spec 1630 127 2191
spec 7477 17 7478
spec 7463 1 7479
imp 399 5982
all 7481
imp 1181 1179
imp 2755 7483
spec 1185 1 2191
spec 1184 5 7485
spec 7484 127 7486
mp 731 7487 2191
imp 602 401
all 7489
imp 7190 7457
spec 1633 127 2191
spec 7491 5 7492
mp 7490 7493 2191
mp 7482 7488 7494
mp 7455 7480 7495
mp 7450 2191 2191
intro 7497
intro 7498
mp 7453 7496 7499
intro 7500
dne 7501
mp 1638 7502 2191
mp 399 6724 7503
mp 731 7504 2191
intro 7505
intro 7506
gen 7507
intro 7508
mp 1179 2191 2191
intro 7510
intro 7511
mp 1642 2191 7512
intro 7513
dne 7514
mp 1179 7509 7515
intro 7516
mp 1181 2191 2191
intro 7518
intro 7519
mp 1642 2191 7520
intro 7521
dne 7522
mp 1181 7517 7523
intro 7524
mp 1643 7525 2191
intro 7526
mp 1645 7449 7527
intro 7528
gen 7529
gen 7530
gen 7531
mp 1651 7380 7532
intro 7533
mp 731 6725 2191
intro 7535
intro 7536
gen 7537
intro 7538
gen 7539
gen 7540
mp 1634 7534 7541
intro 7542
imp 1574 731
imp 731 1574
imp 7545 89
imp 7544 7546
= 59 1788
imp 7548 89
all 7549
imp 7550 89
imp 7551 399
imp 399 7551
imp 7553 89
imp 7552 7554
imp 7555 89
imp 7455 7556
= 59 161
imp 7558 89
all 7559
imp 7560 89
imp 7561 606
imp 606 7561
imp 7563 89
imp 7562 7564
imp 7565 89
imp 1607 7566
all 7567
spec 1619 5 2191
spec 7568 17 7569
spec 7557 1 7570
mp 1622 7571 2191
mp 7544 2191 2191
intro 7573
intro 7574
mp 7547 7572 7575
intro 7576
dne 7577
subst 1167 69 2841 7440 2191
mp 1574 7578 7579
intro 7580
mp 1623 2191 7581
= 70 163
imp 7583 89
all 7584
imp 7585 89
imp 2755 7586
spec 712 1 2191
spec 711 5 7588
spec 7587 17 7589
mp 731 7590 2191
subst 1167 2841 69 7441 7591
intro 7592
mp 1624 7582 7593
intro 7594
intro 7595
gen 7596
gen 7597
gen 7598
mp 1631 7543 7599
intro 7600
* 17 51
spec 53 17 2191
= 59 163
imp 7604 89
all 7605
imp 7606 89
imp 399 1593
imp 731 7608
all 7609
imp 7610 89
imp 1589 7611
imp 7612 89
imp 7613 89
imp 97 7614
imp 7615 89
= 55 127
imp 7617 89
all 7618
imp 7619 89
imp 606 1593
imp 399 7621
all 7622
imp 7623 89
imp 7620 7624
imp 7625 89
imp 7626 89
imp 1589 7627
imp 7628 89
* 142 51
= 59 7630
imp 7631 89
all 7632
imp 7633 89
imp 1638 7634
imp 7561 7635
imp 7629 7636
= 55 142
imp 7638 89
all 7639
imp 7640 89
imp 602 1593
imp 606 7642
all 7643
imp 7644 89
imp 7641 7645
imp 7646 89
imp 7647 89
imp 7620 7648
imp 7649 89
= 59 7602
imp 7651 89
all 7652
imp 7653 89
imp 1569 7654
imp 1574 7655
imp 7650 7656
all 7657
imp 659 606
imp 602 7659
all 7660
imp 7661 89
imp 1546 7662
imp 7663 89
imp 7664 89
imp 1550 7665
imp 7666 89
imp 1564 1574
imp 1569 7668
imp 7667 7669
all 7670
all 7671
spec 1581 1 2191
spec 1580 5 7673
spec 7672 51 7674
spec 7658 17 7675
spec 7637 1 7676
spec 1604 1 2191
spec 1603 5 7678
mp 1607 7679 2191
mp 7616 7677 7680
= 2844 70
spec 7605 17 2191
spec 7438 1 7439
subst 3468 70 2844 7684 3465
mp 7682 7683 7685
intro 7686
mp 7607 7681 7687
mp 1611 7688 2191
subst 1167 7602 17 7603 7689
intro 7690
mp 1612 2191 7691
= 70 1337
imp 7693 89
all 7694
imp 7695 89
imp 6706 7696
spec 711 17 7588
spec 7697 5 7698
mp 399 7699 2191
intro 7700
mp 1613 7692 7701
intro 7702
intro 7703
gen 7704
gen 7705
gen 7706
mp 1620 7601 7707
intro 7708
spec 97 5 2191
mp 1589 2191 7710
spec 97 1 2191
mp 97 2191 7712
spec 1584 1 2191
spec 1583 51 7714
mp 400 7715 7535
intro 7716
intro 7717
gen 7718
mp 1596 7713 7719
intro 7720
mp 1599 7711 7721
intro 7722
intro 7723
gen 7724
gen 7725
mp 1605 7709 7726
intro 7727
spec 92 5 2191
subst 1171 5 1 2191 7729
intro 7730
gen 7731
gen 7732
mp 1585 7728 7733
intro 7734
= 59 4873
imp 7736 89
all 7737
imp 7738 89
= 59 1791
imp 7740 89
all 7741
imp 7742 89
* 142 391
= 59 7744
imp 7745 89
all 7746
imp 7747 89
= 59 5198
imp 7749 89
all 7750
imp 7751 89
imp 7752 731
imp 7748 7753
all 7754
imp 7755 89
imp 7743 7756
imp 7757 89
imp 7758 89
imp 7739 7759
imp 7760 89
imp 7761 89
all 7762
= 59 4865
imp 7764 89
all 7765
imp 7766 89
imp 7767 1256
all 7768
imp 7769 89
imp 731 7770
imp 7771 89
imp 7772 89
imp 7748 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
* 5 142
spec 1526 7779 2191
spec 7778 3831 7780
= 70 1788
imp 7782 89
all 7783
imp 7784 89
= 701 1791
imp 7786 89
all 7787
imp 7788 89
= 701 4873
imp 7790 89
all 7791
imp 7792 89
mp 7758 2191 2191
intro 7794
intro 7795
mp 7760 2191 7796
intro 7797
dne 7798
mp 7755 2191 2191
intro 7800
intro 7801
mp 7757 7799 7802
intro 7803
dne 7804
spec 7754 17 7805
= 1560 1560
spec 7791 255 2191
refl 1560
law 7809
mp 7807 7808 7810
intro 7811
mp 7793 7806 7812
= 1565 1565
spec 7787 142 2191
refl 1565
law 7816
mp 7814 7815 7817
intro 7818
mp 7789 7813 7819
* 142 255
= 701 7821
imp 7822 89
all 7823
imp 7824 89
= 70 7821
imp 7826 89
all 7827
imp 7828 89
= 1339 5
imp 7830 89
all 7831
imp 7832 89
imp 1171 7833
imp 1364 7834
imp 1167 4827
imp 7402 7836
all 7837
spec 1175 17 2191
spec 7838 5 7839
spec 7835 1788 7840
= 701 5198
imp 7842 89
all 7843
imp 7844 89
= 701 7744
imp 7846 89
all 7847
imp 7848 89
= 59 1780
imp 7850 89
all 7851
imp 7852 89
imp 7853 399
imp 7767 7854
= 70 5198
imp 7856 89
all 7857
imp 7858 89
all 7855
imp 7860 89
imp 7859 7861
= 70 7744
imp 7863 89
all 7864
imp 7865 89
imp 7862 89
imp 7867 89
imp 7866 7868
mp 7867 2191 2191
intro 7870
intro 7871
mp 7869 2191 7872
intro 7873
dne 7874
mp 7860 2191 2191
intro 7876
intro 7877
mp 7862 7875 7878
intro 7879
dne 7880
spec 7855 17 7881
mp 7849 7882 2191
mp 7845 7883 2191
mp 705 7841 7884
* 255 500
= 59 7886
imp 7887 89
all 7888
imp 7889 89
* 3008 1
= 7891 1304
imp 7892 89
all 7893
imp 7894 89
imp 1167 7895
* 3118 1
= 7897 6777
imp 7898 89
all 7899
imp 7900 89
imp 1167 7901
all 7902
spec 1535 127 2191
spec 7903 1 7904
spec 7896 142 7905
imp 395 659
imp 510 7907
= 1306 500
imp 7909 89
all 7910
imp 7911 89
all 7908
imp 7913 89
imp 7912 7914
= 1306 391
imp 7916 89
all 7917
imp 7918 89
imp 7915 89
imp 7920 89
imp 7919 7921
mp 7920 2191 2191
intro 7923
intro 7924
mp 7922 2191 7925
intro 7926
dne 7927
mp 7913 2191 2191
intro 7929
intro 7930
mp 7915 7928 7931
intro 7932
dne 7933
spec 7908 1 7934
* 1337 1
= 7936 7744
imp 7937 89
all 7938
imp 7939 89
imp 1486 89
= 142 0
imp 7942 89
imp 7895 1167
imp 7943 7944
= 255 0
imp 7946 89
imp 7901 1167
imp 7947 7948
all 7949
spec 1541 127 2191
spec 7950 1 7951
spec 7945 500 7952
mp 7941 7953 2191
= 1 1337
refl 701
law 7956
subst 7955 701 5 2191 7957
mp 7866 2191 2191
intro 7959
intro 7960
mp 7869 2191 7961
intro 7962
dne 7963
subst 7767 5 701 7958 7964
mp 7940 7954 7965
mp 395 7935 7966
= 7936 5198
imp 7968 89
all 7969
imp 7970 89
spec 7945 255 7952
mp 7941 7972 2191
mp 7859 2191 2191
intro 7974
intro 7975
mp 7862 7875 7976
intro 7977
dne 7978
subst 7853 5 701 7958 7979
mp 7971 7973 7980
mp 659 7967 7981
mp 602 7906 7982
subst 7890 701 5 2191 7983
mp 7829 7885 7984
mp 7825 2191 7985
intro 7986
gen 7987
mp 1170 7820 7988
intro 7989
dne 7990
mp 7785 2191 7991
intro 7992
gen 7993
mp 7763 7781 7994
intro 7995
dne 7996
mp 1574 2191 7997
intro 7998
= 1 1570
= 5181 0
spec 49 17 2191
subst 8001 0 5 3340 8002
refl 2841
law 8004
subst 8000 2841 0 8003 8005
spec 102 1 2191
subst 1167 0 2841 8006 8007
mp 1574 2191 8008
intro 8009
mp 2036 7999 8010
intro 8011
dne 8012
intro 8013
intro 8014
intro 8015
gen 8016
gen 8017
gen 8018
gen 8019
gen 8020
mp 1582 7735 8021
intro 8022
spec 703 1 2191
= 142 208
imp 8025 89
all 8026
spec 213 127 2191
mp 7941 8028 2191
= 163 17
* 163 208
= 8031 235
* 161 208
* 127 208
= 8033 8034
= 161 127
imp 8035 8036
* 3763 208
= 8038 236
= 3763 5
imp 8039 8040
all 8041
spec 244 163 2191
spec 8042 17 8043
spec 8037 1 8044
* 161 1
= 8046 701
* 161 255
= 8048 1
* 1433 5
* 7178 17
= 8051 1
spec 7207 17 7208
subst 8052 161 1565 8053 2191
* 5 1788
= 1 8051
* 1788 5
* 7821 17
= 8058 1
* 127 7779
* 142 1560
= 8061 1
* 3831 142
* 1565 1
* 17 1339
= 8064 8065
* 163 1
* 127 59
= 8067 8068
all 8069
spec 86 5 2191
spec 8070 127 8071
spec 8066 142 8072
* 163 142
= 8048 7206
refl 8074
law 8076
subst 8075 163 3831 3845 8077
= 1 8048
* 142 70
= 8046 8080
* 1304 1
* 255 59
= 8082 8083
all 8084
spec 86 127 2191
spec 8085 5 8086
spec 8081 142 8087
subst 8079 8074 8060 8088 8077
subst 8062 8074 8063 8078 8089
subst 8062 8063 8055 8073 8090
* 127 1337
* 142 3008
= 8093 1339
spec 7207 5 7208
refl 8092
law 8096
subst 8094 1337 7779 8095 8097
* 7821 1
* 142 1306
= 8099 8100
spec 8085 142 8086
spec 8101 5 8102
subst 8059 8092 8060 8098 8103
subst 8059 8060 8055 8091 8104
= 8051 2844
refl 8050
law 8107
subst 8106 1433 1788 7209 8108
subst 8052 8057 8055 8105 8109
subst 8056 8050 8055 8110 8108
subst 8049 8063 8055 8073 8078
subst 8049 8055 8050 8111 8112
subst 8049 8050 1565 8054 8113
subst 8047 142 208 2191 8114
mp 8032 8045 8115
mp 8030 2191 8116
intro 8117
gen 8118
mp 8027 8029 8119
intro 8120
dne 8121
mp 1164 8024 8122
intro 8123
mp 705 2191 8124
intro 8125
gen 8126
mp 1531 2191 8127
intro 8128
dne 8129
intro 8130
intro 8131
gen 8132
gen 8133
gen 8134
mp 1542 8023 8135
intro 8136
* 1433 1
= 8138 161
imp 8139 89
all 8140
imp 8141 89
spec 8140 1 2191
= 8050 1
* 127 70
* 142 163
= 8146 1339
refl 8145
law 8148
subst 8147 70 5 2191 8149
* 1 1570
= 1 8146
= 8146 1
* 127 2844
* 142 3831
= 8155 1
* 1 757
* 5 1433
= 8158 59
spec 3843 17 3844
refl 8157
law 8161
subst 8159 757 1570 8160 8162
* 5181 17
* 7779 1
* 5 1339
= 8165 8166
spec 86 1 2191
spec 85 127 8168
spec 8167 17 8169
* 701 17
* 1337 127
= 8172 5181
spec 3843 1 3844
refl 8171
law 8175
subst 8173 701 5181 8174 8176
= 1 8172
* 142 59
= 7936 8179
spec 8085 1 8086
spec 8180 17 8181
subst 8178 8171 8154 8182 8176
subst 8156 8171 8164 8177 8183
subst 8156 8164 8157 8170 8184
subst 8156 8157 8151 8163 8185
subst 8147 70 2844 7684 8149
subst 8153 8154 8151 8186 8187
subst 8152 8145 8151 8188 8149
* 1570 1
= 8057 1
* 17 5181
= 8060 1
* 2844 127
* 3831 1
* 5 701
= 8195 8196
spec 85 17 8168
spec 8197 127 8198
* 70 127
= 8074 3842
refl 8200
law 8202
subst 8201 70 2844 7684 8203
= 1 8074
all 8180
spec 86 17 2191
spec 8206 1 8207
spec 8069 127 8208
subst 8205 8200 8192 8209 8203
subst 8193 8200 8194 8204 8210
subst 8193 8194 8151 8199 8211
* 17 701
= 8092 701
refl 8213
law 8215
subst 8214 701 5181 8174 8216
* 1788 1
* 127 1339
= 8218 8219
spec 8206 127 8207
spec 8220 1 8221
subst 8191 8213 8192 8217 8222
subst 8191 8192 8151 8212 8223
= 8050 64
refl 1528
law 8226
subst 8225 757 1570 8160 8227
subst 8144 8190 8151 8224 8228
subst 8144 8151 8145 8189 8229
subst 8144 8145 163 8150 8230
mp 1529 8143 8231
intro 8232
mp 8142 2191 8233
intro 8234
gen 8235
mp 1166 2191 8236
intro 8237
dne 8238
intro 8239
gen 8240
gen 8241
gen 8242
mp 1536 8137 8243
intro 8244
imp 602 1256
all 8246
imp 8247 89
imp 731 8248
imp 8249 89
imp 8250 89
imp 606 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 3091 8256
= 25 142
imp 8258 89
all 8259
imp 8260 89
imp 8261 1521
all 8262
spec 1524 5 2191
spec 8263 5 8264
spec 8257 1 8265
mp 2981 8266 3029
gen 8267
gen 8268
mp 1527 8245 8269
intro 8270
= 25 276
imp 8272 89
all 8273
imp 8274 89
imp 8275 1521
all 8276
all 8277
imp 1524 8278
all 8279
= 25 0
imp 8281 89
all 8282
imp 8283 89
imp 8284 1521
all 8285
all 8286
ind 1524
imp 399 1192
all 8289
imp 8290 89
imp 92 8291
imp 8292 89
imp 8293 89
imp 731 8294
imp 8295 89
spec 1519 1 2191
imp 2892 89
all 8298
imp 8299 89
imp 399 399
imp 731 8301
all 8302
imp 8303 89
imp 8300 8304
imp 8305 89
imp 8306 89
imp 1167 8307
imp 8308 89
spec 1190 5 2191
mp 8284 8310 2191
subst 1237 5 0 8311 2215
spec 1200 1 2191
subst 8309 0 5 8312 8313
mp 8296 8297 8314
intro 8315
intro 8316
gen 8317
gen 8318
mp 8287 8288 8319
imp 1216 1153
= 1219 17
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 819 8326
imp 8327 89
imp 874 8328
imp 8329 89
imp 8321 8330
imp 8331 89
imp 8332 89
all 8333
spec 1254 1 2191
spec 1253 5 8335
imp 1512 89
all 8337
imp 8338 89
imp 1390 89
all 8340
= 25 255
imp 8342 89
all 8343
imp 8344 89
imp 8345 1521
= 25 500
imp 8347 89
all 8348
imp 8349 89
imp 8350 1521
all 8351
spec 8352 1 2191
spec 8346 17 8353
= 7 253
imp 8355 89
all 8356
imp 8357 89
spec 715 1 2191
spec 714 127 8359
= 128 253
imp 8361 89
all 8362
imp 8363 89
imp 936 201
imp 1492 8365
spec 3651 17 3653
spec 8366 276 8367
mp 8329 2191 2191
intro 8369
intro 8370
mp 8331 2191 8371
intro 8372
dne 8373
imp 2855 89
= 2 127
imp 8376 89
all 8377
imp 8378 89
spec 2832 17 2833
spec 112 17 2191
mp 8379 8380 8381
subst 206 0 17 2191 2882
mp 1216 2191 8383
intro 8384
mp 8375 8382 8385
mp 874 8374 8386
mp 819 2191 2191
intro 8388
intro 8389
mp 8327 8387 8390
intro 8391
dne 8392
mp 819 8368 8393
mp 8364 8394 2191
mp 8358 8360 8395
mp 772 8354 8396
imp 659 1374
all 8398
imp 8399 89
imp 606 8400
imp 8401 89
imp 8402 89
imp 602 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
spec 8406 1 2191
= 17 127
imp 7942 8410
= 371 255
imp 8412 89
all 8413
imp 8414 89
+ 1306 127
= 8416 142
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 1432 8421
imp 8422 89
imp 8415 8423
imp 8424 89
imp 8411 8425
imp 8426 89
imp 659 731
imp 606 8428
all 8429
imp 8430 89
imp 602 8431
imp 8432 89
imp 8433 89
imp 399 8434
imp 8435 89
imp 8436 8405
imp 8427 8437
= 5 142
imp 7946 8439
= 371 500
imp 8441 89
all 8442
imp 8443 89
+ 6778 17
= 8445 255
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 983 8450
imp 8451 89
imp 8444 8452
imp 8453 89
imp 8440 8454
imp 8455 89
imp 395 731
imp 399 8457
all 8458
imp 8459 89
imp 659 8460
imp 8461 89
imp 8462 89
imp 731 8463
imp 8464 89
imp 395 8428
all 8466
imp 8467 89
imp 602 8468
imp 8469 89
imp 8470 89
imp 659 8471
imp 8472 89
imp 8465 8473
imp 8456 8474
all 8475
= 500 0
imp 8477 1487
= 371 391
imp 8479 89
all 8480
imp 8481 89
+ 7325 17
= 8483 127
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 554 8488
imp 8489 89
imp 8482 8490
imp 8491 89
imp 8478 8492
imp 8493 89
imp 510 731
imp 399 8495
all 8496
imp 8497 89
imp 395 8498
imp 8499 89
imp 8500 89
imp 731 8501
imp 8502 89
imp 510 1265
all 8504
imp 8505 89
imp 399 8506
imp 8507 89
imp 8508 89
imp 395 8509
imp 8510 89
imp 8503 8511
imp 8494 8512
all 8513
all 8514
spec 1517 127 2191
spec 8515 17 8516
spec 8476 5 8517
spec 8438 1 8518
mp 1504 8519 2191
mp 1390 8520 2191
mp 1512 8409 8521
intro 8522
mp 8408 2191 8523
intro 8524
gen 8525
mp 8341 8397 8526
intro 8527
dne 8528
mp 8339 2191 8529
intro 8530
gen 8531
mp 8334 8336 8532
intro 8533
dne 8534
mp 1521 2191 8535
intro 8536
subst 8309 0 5 3340 8313
mp 8296 8297 8538
intro 8539
mp 1521 2191 8540
intro 8541
mp 2036 8537 8542
intro 8543
dne 8544
intro 8545
gen 8546
gen 8547
intro 8548
gen 8549
mp 8280 8320 8550
mp 1525 8271 8551
intro 8552
imp 602 8428
all 8554
imp 8555 89
imp 602 8556
imp 8557 89
imp 8558 89
imp 606 8559
imp 8560 89
imp 8561 8405
imp 659 1256
all 8563
imp 8564 89
imp 731 8565
imp 8566 89
imp 8567 89
imp 602 8568
imp 8569 89
imp 399 8428
all 8571
imp 8572 89
imp 602 8573
imp 8574 89
imp 8575 89
imp 731 8576
imp 8577 89
imp 8570 8578
all 8579
spec 1276 17 2191
spec 8580 127 8581
spec 8562 1 8582
+ 142 1306
= 1315 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
+ 142 6777
+ 255 6778
= 8592 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8436 8561
imp 8600 8601
* 391 5
+ 255 8603
+ 127 7325
= 8604 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 602 8457
all 8613
imp 8614 89
imp 659 8615
imp 8616 89
imp 8617 89
imp 606 8618
imp 8619 89
imp 8620 8465
imp 8612 8621
all 8622
* 506 5
+ 142 8624
* 506 1
+ 127 8626
= 8625 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 606 8495
all 8635
imp 8636 89
imp 395 8637
imp 8638 89
imp 8639 89
imp 399 8640
imp 8641 89
imp 8642 8503
imp 8634 8643
all 8644
all 8645
spec 1395 127 2191
spec 8646 5 8647
spec 8623 17 8648
spec 8602 1 8649
imp 7942 1217
+ 1306 5
= 8652 142
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 1442 8657
imp 8658 89
imp 8415 8659
imp 8660 89
imp 8651 8661
imp 8662 89
+ 17 6777
= 8664 8593
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8663 8671
= 1 142
imp 1236 8673
= 1239 255
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 249 8679
imp 8680 89
imp 688 8681
imp 8682 89
imp 8674 8683
imp 8684 89
+ 500 701
= 1292 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8685 8693
all 8694
spec 1484 17 2191
spec 8695 127 8696
spec 8672 5 8697
mp 1504 8698 2191
mp 8591 8650 8699
mp 1390 8700 2191
mp 1382 8583 8701
intro 8702
intro 8703
gen 8704
gen 8705
gen 8706
gen 8707
mp 1518 8553 8708
intro 8709
imp 1216 206
= 3408 142
imp 8712 89
imp 1401 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 874 8718
imp 8719 89
imp 8711 8720
imp 8721 89
imp 8722 89
all 8723
= 1202 255
imp 8725 89
imp 819 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 688 8731
imp 8732 89
imp 1419 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
spec 1427 17 2191
spec 8738 5 8739
+ 255 1339
= 1338 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
spec 8746 1 2191
+ 5 70
+ 127 3460
= 8750 8751
spec 1476 0 2191
= 1292 1
+ 163 17
= 8755 1
* 127 0
+ 142 8757
= 1 8758
= 8758 1
= 8758 143
refl 8751
law 8762
subst 8761 3460 0 3462 8763
subst 8760 4019 127 4025 8764
subst 8759 8751 127 8765 8763
= 5 127
imp 1216 8767
+ 701 17
= 8769 142
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 1038 8774
imp 8775 89
imp 874 8776
imp 8777 89
imp 8768 8778
imp 8779 89
imp 1486 1236
= 162 255
imp 8782 89
imp 1442 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 768 8788
imp 8789 89
imp 8781 8790
imp 8791 89
imp 1486 8673
+ 1339 5
= 8794 255
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 1401 8799
imp 8800 89
imp 768 8801
imp 8802 89
imp 8793 8803
imp 8804 89
imp 8805 8712
imp 8792 8806
imp 7942 1236
= 7 500
imp 8809 89
all 8810
imp 8811 89
= 3009 500
imp 8813 89
imp 8812 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8415 8819
imp 8820 89
imp 8808 8821
imp 8822 89
= 1 255
imp 7942 8824
= 8652 500
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 1442 8830
imp 8831 89
imp 8415 8832
imp 8833 89
imp 8825 8834
imp 8835 89
imp 8836 1444
imp 8823 8837
all 8838
= 1402 391
imp 8840 89
imp 1401 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 874 8846
imp 8847 89
imp 1397 8848
imp 8849 89
= 1 500
imp 1216 8851
= 1219 391
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 819 8857
imp 8858 89
imp 874 8859
imp 8860 89
imp 8852 8861
imp 8862 89
= 1202 500
imp 8863 8864
imp 8850 8865
all 8866
all 8867
spec 1472 127 2191
spec 8868 17 8869
spec 8839 1 8870
spec 8807 5 8871
mp 8722 8872 2191
mp 8780 8873 2191
subst 8756 127 8751 8766 8874
+ 2844 5
= 1 8755
= 8755 42
refl 1239
law 8879
subst 8878 70 2844 7684 8880
subst 8877 1239 8876 8881 8880
+ 5 2844
spec 5239 2844 5240
= 1292 25
refl 8750
law 8886
subst 8885 70 2844 7684 8887
subst 8754 8883 8876 8884 8888
subst 8754 8876 1239 8882 8889
subst 8754 1239 8751 8875 8890
mp 8752 8753 8891
intro 8892
mp 1478 8749 8893
intro 8894
mp 8748 2191 8895
intro 8896
gen 8897
mp 8724 8740 8898
intro 8899
dne 8900
intro 8901
gen 8902
gen 8903
gen 8904
mp 1485 8710 8905
intro 8906
imp 1486 1216
= 2951 255
imp 8909 89
imp 1442 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 768 8915
imp 8916 89
imp 8908 8917
imp 8918 89
imp 8805 1406
imp 8919 8920
imp 768 8921
imp 8836 1447
imp 8823 8923
imp 8415 8924
all 8925
imp 8864 89
imp 819 8927
imp 8928 89
imp 8863 8929
imp 8850 8930
imp 874 8931
all 8932
all 8933
spec 1466 127 2191
spec 8934 17 8935
spec 8926 5 8936
spec 8922 1 8937
mp 874 8938 8386
mp 1413 8939 2191
mp 1230 8940 2191
mp 1203 2191 2191
intro 8942
intro 8943
mp 1205 8941 8944
intro 8945
dne 8946
mp 1203 2191 8947
intro 8948
= 839 1
mp 1218 2191 2191
intro 8951
intro 8952
mp 1229 2191 8953
intro 8954
dne 8955
mp 1216 8956 2191
spec 3 1 2191
= 839 13
= 757 2844
subst 8960 17 0 2191 7412
subst 3033 3498 0 5102 8961
refl 1202
law 8963
subst 8959 69 0 8962 8964
subst 8950 2 1 8958 8965
subst 8950 1 127 8957 8966
mp 1203 2191 8967
intro 8968
mp 1537 8949 8969
intro 8970
dne 8971
intro 8972
intro 8973
gen 8974
gen 8975
gen 8976
gen 8977
mp 1473 8907 8978
intro 8979
mp 1410 2191 2191
intro 8981
intro 8982
mp 1412 2191 8983
intro 8984
dne 8985
mp 874 8986 2191
= 839 142
imp 8988 89
imp 1492 8989
imp 8990 89
= 1493 255
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 1492 8996
imp 8997 89
imp 1432 8993
imp 8999 89
+ 7178 1
= 9001 500
imp 9002 89
imp 8812 9003
imp 9004 89
= 127 1
imp 1487 89
imp 9006 9007
+ 1433 5
= 9009 255
imp 9010 89
imp 888 9011
imp 9012 89
= 444 500
imp 9014 89
all 9015
imp 9016 89
+ 7178 17
= 9018 500
imp 9019 89
imp 9017 9020
imp 9021 89
+ 1304 1
= 9023 500
imp 9024 89
imp 8812 9025
imp 9026 89
= 142 5
imp 9028 1450
imp 9029 89
imp 9027 9030
imp 9022 9031
= 254 391
imp 9033 89
all 9034
imp 9035 89
+ 1845 127
= 9037 391
imp 9038 89
imp 9036 9039
imp 9040 89
= 7 391
imp 9042 89
all 9043
imp 9044 89
+ 6777 1
= 9046 391
imp 9047 89
imp 9045 9048
imp 9049 89
= 255 5
imp 9006 89
imp 9051 9052
imp 9053 89
imp 9050 9054
imp 9041 9055
all 9056
= 444 506
imp 9058 89
all 9059
imp 9060 89
+ 4571 17
= 9062 506
imp 9063 89
imp 9061 9064
imp 9065 89
= 7 506
imp 9067 89
all 9068
imp 9069 89
+ 8603 1
= 9071 506
imp 9072 89
imp 9070 9073
imp 9074 89
= 500 5
imp 9076 1450
imp 9077 89
imp 9075 9078
imp 9066 9079
all 9080
all 9081
= 444 555
imp 9083 89
all 9084
imp 9085 89
+ 7289 17
= 9087 555
imp 9088 89
imp 9086 9089
imp 9090 89
= 7 555
imp 9092 89
all 9093
imp 9094 89
+ 8624 1
= 9096 555
imp 9097 89
imp 9095 9098
imp 9099 89
imp 9100 1452
imp 9091 9101
all 9102
all 9103
all 9104
= 1434 4553
imp 9106 89
imp 1432 9107
imp 9108 89
= 1443 4553
imp 9110 89
imp 1442 9111
imp 9112 89
imp 9113 1452
imp 9109 9114
all 9115
all 9116
all 9117
all 9118
spec 1459 255 2191
spec 9119 142 9120
spec 9105 127 9121
spec 9082 5 9122
spec 9057 1 9123
spec 9032 17 9124
mp 9013 9125 2191
mp 9000 9126 2191
mp 1487 2191 2191
intro 9128
intro 9129
mp 9008 9127 9130
intro 9131
dne 9132
subst 9005 5 17 9133 2191
intro 9134
mp 1432 2191 2191
mp 8992 9136 2191
intro 9137
mp 9000 9135 9138
mp 1438 2191 9139
intro 9140
gen 9141
mp 8994 2191 9142
intro 9143
dne 9144
intro 9145
mp 8995 2191 2191
intro 9147
intro 9148
mp 8997 2191 9149
intro 9150
dne 9151
mp 8995 9146 9152
intro 9153
mp 1492 2191 2191
intro 9155
intro 9156
mp 8997 2191 9157
intro 9158
dne 9159
mp 1492 9154 9160
intro 9161
imp 1486 8439
imp 768 8998
imp 9164 89
imp 9163 9165
mp 9164 2191 2191
intro 9167
intro 9168
mp 9166 2191 9169
intro 9170
dne 9171
mp 768 9172 2191
mp 8998 9162 9173
intro 9174
mp 1403 2191 2191
intro 9176
intro 9177
mp 1405 2191 9178
intro 9179
dne 9180
mp 1403 9175 9181
intro 9182
mp 1401 2191 2191
intro 9184
intro 9185
mp 1405 2191 9186
intro 9187
dne 9188
mp 1401 9183 9189
intro 9190
mp 1406 9191 2191
mp 8991 2191 9192
intro 9193
gen 9194
mp 1408 8987 9195
intro 9196
dne 9197
intro 9198
intro 9199
intro 9200
gen 9201
gen 9202
gen 9203
gen 9204
mp 1467 8980 9205
intro 9206
= 255 208
imp 9208 89
all 9209
spec 746 142 2191
= 371 276
imp 9212 89
all 9213
imp 9214 89
= 371 253
imp 9216 89
all 9217
imp 9218 89
imp 2626 692
imp 9219 9220
spec 2867 183 2868
spec 9221 142 9222
imp 112 475
spec 190 0 2191
spec 9224 17 9225
mp 8379 9226 8381
mp 9215 9223 9227
intro 9136
intro 9229
mp 1437 2191 9230
intro 9231
dne 9232
mp 1432 9228 9233
mp 8415 9211 9234
= 142 17
imp 1448 89
imp 9236 9237
imp 9238 89
= 254 6
imp 9240 89
all 9241
imp 9242 89
* 208 142
+ 9244 127
= 9245 500
imp 9246 89
imp 9243 9247
imp 9248 89
+ 5156 5
= 9250 500
imp 9251 89
imp 188 9252
imp 9253 89
= 128 255
imp 9255 89
all 9256
imp 9257 89
= 3113 5
imp 9259 89
all 9260
imp 9261 89
= 8 500
imp 9263 89
all 9264
imp 9265 89
= 255 1
imp 9266 9267
imp 9262 9268
spec 229 142 2191
spec 9269 17 9270
+ 5160 17
= 9272 391
+ 58 142
= 9274 391
imp 9275 772
imp 9273 9276
imp 2766 9277
= 254 276
imp 9279 89
all 9280
imp 9281 89
* 183 5
+ 9283 127
= 9284 506
* 183 1
+ 9286 255
= 9287 506
imp 9288 219
imp 9285 9289
imp 9282 9290
all 9291
= 2554 253
imp 9293 89
all 9294
imp 9295 89
+ 3796 142
= 9297 555
= 282 555
imp 9299 219
imp 9298 9300
imp 9296 9301
all 9302
all 9303
= 262 4553
= 265 4553
imp 9306 219
imp 9305 9307
imp 260 9308
all 9309
all 9310
all 9311
= 262 4630
= 265 4630
imp 9314 219
imp 9313 9315
imp 260 9316
all 9317
all 9318
all 9319
all 9320
spec 274 500 2191
spec 9321 1 9322
spec 9312 5 9323
spec 9304 127 9324
spec 9292 17 9325
spec 9278 142 9326
mp 188 9327 2191
mp 9251 9328 2191
mp 9246 9329 2191
mp 3007 9271 9330
= 2554 183
imp 9332 89
all 9333
imp 9334 89
* 6 255
+ 9336 142
= 9337 391
+ 58 17
= 9339 391
imp 9340 9266
imp 9338 9341
imp 9335 9342
= 2571 276
imp 9344 89
all 9345
imp 9346 89
+ 9283 255
= 9348 506
+ 9286 127
= 9350 506
imp 9351 219
imp 9349 9352
imp 9347 9353
all 9354
= 4074 253
imp 9356 89
all 9357
imp 9358 89
+ 3796 500
= 9360 555
imp 9361 9300
imp 9359 9362
all 9363
all 9364
spec 9312 127 9323
spec 9365 5 9366
spec 9355 142 9367
spec 9343 17 9368
mp 9243 9369 2191
mp 9246 9370 2191
mp 9251 9371 2191
mp 9258 9331 9372
mp 9236 2191 9373
+ 9244 5
= 9245 9375
= 4012 42
imp 9377 9236
= 6199 13
imp 9379 9051
all 9380
spec 46 127 2191
spec 9381 5 9382
spec 9378 9244 9383
= 9337 1
= 391 1
= 9272 9339
refl 142
law 9388
subst 8824 142 17 9373 9389
refl 9250
law 9391
subst 9387 17 142 9390 9392
= 1 9272
subst 9394 9250 500 2191 9392
subst 9386 9250 9375 9393 9395
subst 9385 500 9375 9396 2191
mp 9376 9384 9397
mp 1448 9374 9398
intro 9399
intro 9400
mp 9251 2191 2191
intro 9402
intro 9403
mp 9253 2191 9404
intro 9405
dne 9406
mp 9251 9401 9407
intro 9408
mp 188 2191 2191
intro 9410
intro 9411
mp 9253 2191 9412
intro 9413
dne 9414
mp 188 9409 9415
intro 9416
+ 5181 17
= 9418 391
imp 9419 89
imp 2531 9420
imp 9421 89
subst 9422 255 208 2191 2191
mp 9254 9417 9423
intro 9424
mp 9246 2191 2191
intro 9426
intro 9427
mp 9248 2191 9428
intro 9429
dne 9430
mp 9246 9425 9431
intro 9432
mp 9243 2191 2191
intro 9434
intro 9435
mp 9248 2191 9436
intro 9437
dne 9438
mp 9243 9433 9439
intro 9440
+ 7206 142
= 9442 391
imp 9443 89
imp 2568 9444
imp 9445 89
subst 9446 255 208 2191 2191
mp 9249 9441 9447
mp 9239 2191 9448
intro 9449
gen 9450
mp 9210 9235 9451
intro 9452
dne 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
gen 9459
gen 9460
gen 9461
mp 1460 9207 9462
intro 9463
= 1202 142
imp 9465 89
imp 819 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 692 9474
spec 1214 5 2191
spec 9475 1 9476
mp 692 9477 3450
imp 8724 89
imp 1486 206
imp 1447 89
all 9481
imp 9482 89
imp 768 9483
imp 9484 89
imp 9480 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
spec 9488 5 2191
imp 1406 8919
imp 1447 8823
all 9493
imp 8929 8850
all 9495
all 9496
spec 1417 127 2191
spec 9497 17 9498
spec 9494 5 9499
spec 9492 1 9500
mp 1206 9501 2191
mp 1413 9491 9502
intro 9503
mp 9490 2191 9504
intro 9505
gen 9506
mp 1208 2191 9507
intro 9508
dne 9509
mp 9479 2191 9510
intro 9511
gen 9512
mp 1211 9478 9513
intro 9514
dne 9515
mp 1426 2191 9516
intro 9517
= 0 0
imp 206 9519
* 5 0
+ 9521 1
= 9522 17
imp 9523 89
imp 249 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 692 9529
imp 9530 89
imp 9520 9531
imp 9532 89
spec 1424 0 2191
intro 2882
mp 9520 2191 9535
spec 2856 1 2857
mp 692 9537 2191
subst 1153 1 0 2191 2894
mp 2829 9538 9539
intro 9540
dne 9541
intro 9542
mp 9530 9536 9543
intro 9544
mp 9533 9534 9545
intro 9546
mp 1426 2191 9547
intro 9548
mp 207 9518 9549
intro 9550
dne 9551
gen 9552
gen 9553
mp 1428 9464 9554
intro 9555
= 371 183
imp 9557 89
all 9558
imp 9559 89
imp 201 692
imp 9560 9561
spec 2867 208 2868
spec 9562 17 9563
spec 9224 1 9225
mp 112 9565 2835
mp 475 9564 9566
mp 1205 2191 8390
intro 9568
dne 9569
mp 819 9567 9570
mp 874 2858 9571
mp 2855 9572 2877
intro 9573
dne 9574
intro 9575
mp 1397 2191 9576
spec 1407 1 2191
mp 1206 9578 2191
intro 9579
intro 9580
mp 1410 9577 9581
intro 9582
intro 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 1418 9556 9588
intro 9589
+ 127 69
+ 0 70
= 9591 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
spec 1302 1 2191
spec 1301 5 9600
+ 142 69
= 9602 9592
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
+ 142 70
= 9591 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
+ 142 163
+ 255 701
= 9618 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
+ 255 163
+ 17 701
= 9627 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
= 9618 9628
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9635 9642
imp 9626 9643
+ 255 1337
= 9645 1349
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
= 9645 1340
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 1347 9659
imp 9652 9660
all 9661
spec 1335 1 2191
spec 1334 5 9663
spec 9662 17 9664
spec 9644 0 9665
+ 127 70
= 9602 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
= 1292 9619
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9635 9681
spec 1359 1 2191
spec 1358 17 9683
spec 9682 5 9684
= 70 255
imp 9686 89
all 9687
imp 9688 89
+ 255 6777
+ 17 6778
= 9690 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 9635
imp 9689 9699
= 701 500
imp 9701 89
all 9702
imp 9703 89
+ 127 8603
+ 17 7325
= 9705 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 1347
imp 9704 9714
all 9715
spec 1369 1 2191
spec 1368 127 9717
spec 9716 17 9718
spec 9700 5 9719
mp 1379 2191 2191
intro 9721
intro 9722
mp 1381 2191 9723
intro 9724
dne 9725
mp 606 2191 2191
intro 9727
intro 9728
mp 1378 9726 9729
intro 9730
dne 9731
mp 606 9720 9732
mp 1314 9733 2191
mp 9674 9685 9734
mp 9617 9666 9735
spec 1372 1 2191
spec 1371 17 9737
mp 399 2191 2191
intro 9739
intro 9740
mp 1381 2191 9741
intro 9742
dne 9743
mp 399 9738 9744
mp 9609 9736 9745
mp 9599 9601 9746
mp 731 2191 9747
mp 606 2191 9732
imp 659 399
imp 602 9750
all 9751
imp 9752 89
imp 9689 9753
imp 9754 89
imp 9755 89
imp 6706 9756
mp 9755 2191 2191
intro 9758
intro 9759
mp 9757 2191 9760
intro 9761
dne 9762
mp 9752 2191 2191
intro 9764
intro 9765
mp 9754 9763 9766
intro 9767
dne 9768
spec 9751 1 9769
+ 255 69
= 9771 9592
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
spec 1301 127 9600
= 9771 9610
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
+ 500 163
= 9787 9619
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
= 9787 9628
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9635 9801
imp 9794 9802
+ 391 1337
= 9804 1349
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
= 9804 1340
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 1347 9818
imp 9811 9819
all 9820
spec 1334 127 9663
spec 9821 17 9822
spec 9803 0 9823
+ 255 70
= 9602 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
spec 9682 127 9684
= 70 500
imp 9834 89
all 9835
imp 9836 89
= 8604 9706
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 9635
imp 9837 9845
= 701 391
imp 9847 89
all 9848
imp 9849 89
+ 127 8624
+ 17 8626
= 9851 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 1347
imp 9850 9860
all 9861
spec 1368 142 9717
spec 9862 17 9863
spec 9846 127 9864
mp 602 9865 2191
+ 142 6778
= 9690 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
+ 500 8603
= 9875 9706
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
+ 17 8603
+ 500 7325
= 9883 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9882 9891
+ 17 8624
= 9893 8627
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9859 9900
all 9901
spec 1359 142 2191
spec 9902 127 9903
spec 9892 17 9904
mp 9874 9905 2191
mp 8600 9866 9906
mp 9832 9833 9907
mp 9786 9824 9908
mp 399 9738 2191
mp 9609 9909 9910
mp 9778 9779 9911
mp 606 9770 9912
mp 602 9913 2191
intro 9914
intro 9915
gen 9916
mp 1384 9749 9917
intro 9918
mp 1387 9748 9919
intro 9920
intro 9921
intro 9922
gen 9923
gen 9924
gen 9925
gen 9926
mp 1396 9590 9927
intro 9928
+ 0 1339
= 1338 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
+ 17 8757
= 9938 1293
imp 9939 89
all 9940
imp 9941 89
spec 9935 0 2191
+ 5 3460
= 9944 9592
spec 9940 1 2191
= 9938 1
+ 0 163
= 1 9948
= 9948 1
+ 0 2844
spec 3 2844 2191
= 9948 2
refl 9592
law 9954
subst 9953 70 2844 7684 9955
subst 9950 9951 2844 9952 9956
subst 9949 9592 2844 9957 9955
subst 3453 2844 9592 9958 7684
subst 1449 70 9592 9959 3469
= 9938 25
refl 9944
law 9962
subst 9961 3460 0 3462 9963
subst 9947 3669 5 5740 9964
subst 9947 5 9592 9960 9965
mp 9945 9946 9966
intro 9967
mp 9942 9943 9968
intro 9969
mp 9937 2191 9970
intro 9971
gen 9972
mp 1166 2191 9973
intro 9974
dne 9975
intro 9976
gen 9977
gen 9978
mp 1373 9929 9979
intro 9980
+ 127 6778
= 8592 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
+ 142 7325
= 8604 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
+ 500 8624
+ 255 8626
= 9998 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
* 391 757
+ 255 10007
= 10008 9990
imp 10009 89
all 10010
imp 10011 89
spec 10004 69 2191
* 500 69
+ 142 10014
* 500 70
+ 127 10016
= 10015 10017
spec 10010 70 2191
= 10008 1
* 3118 5
+ 142 10021
* 391 127
* 10023 17
+ 255 10024
= 10025 1
+ 255 3118
= 10027 1
= 8592 1
+ 127 7897
* 10023 5
+ 142 10031
= 10032 1
* 17 500
* 1 10034
+ 10035 127
* 391 163
+ 142 10037
= 1 10038
= 10038 1
+ 127 10035
spec 4013 10035 4014
= 10038 143
= 10037 1
* 500 2844
* 391 3831
= 10046 1
* 1 3118
* 5 10023
= 10049 59
* 1 391
= 7325 10051
spec 66 500 2191
spec 10052 17 10053
refl 10048
law 10055
subst 10050 3118 10034 10054 10056
* 1 500
* 10058 17
* 5 391
* 10060 1
* 5 7325
= 10061 10062
spec 85 500 8168
spec 10063 17 10064
* 6778 17
* 8603 127
= 10067 5181
spec 10052 1 10053
refl 10066
law 10070
subst 10068 6778 10058 10069 10071
= 1 10067
* 8603 1
* 391 59
= 10074 10075
* 8624 1
* 506 59
= 10077 10078
all 10079
spec 86 500 2191
spec 10080 1 10081
spec 10076 17 10082
subst 10073 10066 10045 10083 10071
subst 10047 10066 10059 10072 10084
subst 10047 10059 10048 10065 10085
subst 10047 10048 10035 10057 10086
= 10037 7325
refl 10016
law 10089
subst 10088 70 2844 7684 10090
subst 10044 10045 10035 10087 10091
refl 10017
law 10093
subst 10043 10016 10035 10092 10094
subst 10040 10041 10036 10042 10095
subst 10039 10017 10036 10096 10094
= 10032 143
= 10031 1
* 10034 1
* 4944 5
= 10101 1
* 17 10058
* 127 10060
= 10104 1
* 2844 500
spec 8197 500 8198
* 70 500
* 163 391
= 10109 10051
refl 10108
law 10111
subst 10110 70 2844 7684 10112
= 1 10109
spec 8069 500 8208
subst 10114 10108 10103 10115 10112
subst 10105 10108 10106 10113 10116
subst 10105 10106 10035 10107 10117
* 17 6778
* 127 8603
= 10120 701
refl 10119
law 10122
subst 10121 6778 10058 10069 10123
* 4944 1
* 127 7325
= 10125 10126
spec 8206 500 8207
spec 10127 1 10128
subst 10102 10119 10103 10124 10129
subst 10102 10103 10035 10118 10130
= 10031 64
refl 7897
law 10133
subst 10132 3118 10034 10054 10134
subst 10099 10100 10035 10131 10135
refl 10030
law 10137
subst 10098 7897 10035 10136 10138
subst 10033 10041 10036 10042 10139
subst 10033 10036 10017 10097 10140
+ 142 64
= 8592 10142
= 1 10023
refl 3118
law 10145
subst 10144 3118 255 2191 10146
refl 1307
law 10148
subst 10143 255 3118 10147 10149
subst 10029 10030 10017 10141 10150
subst 10028 1307 10017 10151 2191
+ 255 2844
= 10025 10153
refl 10022
law 10155
subst 10154 3118 255 2191 10156
subst 10026 1305 10017 10152 10157
* 5 10034
+ 10159 142
= 1 10025
+ 142 10159
spec 6200 10159 6201
= 10025 3003
= 10024 1
* 10034 5
* 4944 17
= 10167 1
* 5 500
* 17 10169
* 17 391
* 127 10171
= 10172 1
* 2841 500
= 8190 8213
spec 8070 17 8071
spec 10175 500 10176
* 69 500
* 757 391
= 10179 10051
refl 10178
law 10181
subst 10180 69 2841 7440 10182
= 1 10179
= 1528 8145
spec 8206 5 8207
spec 10185 500 10186
subst 10184 10178 10170 10187 10182
subst 10173 10178 10174 10183 10188
subst 10173 10174 10159 10177 10189
* 17 6777
* 391 17
* 127 10192
= 10193 701
spec 10052 5 10053
refl 10191
law 10196
subst 10194 6777 10169 10195 10197
spec 10127 5 10128
subst 10168 10191 10170 10198 10199
subst 10168 10170 10159 10190 10200
= 10024 2844
refl 10021
law 10203
subst 10202 3118 10034 10054 10204
subst 10165 10166 10159 10201 10205
subst 10164 10021 10159 10206 10156
subst 10026 10162 10160 10163 10207
subst 10161 10022 10160 10208 10156
= 10008 3003
= 10007 1
* 500 2841
* 391 1570
= 10213 1
* 5 3118
* 17 10023
= 10216 70
refl 10215
law 10218
subst 10217 3118 10034 10054 10219
* 10169 17
* 10171 1
* 17 7325
= 10222 10223
spec 8070 500 8071
spec 10224 17 10225
* 6777 17
* 10192 127
= 10228 5181
refl 10227
law 10230
subst 10229 6777 10169 10195 10231
= 1 10228
* 10192 1
* 391 70
= 10234 10235
spec 10080 5 10081
spec 10236 17 10237
subst 10233 10227 10212 10238 10231
subst 10214 10227 10221 10232 10239
subst 10214 10221 10215 10226 10240
subst 10214 10215 10159 10220 10241
= 10007 7325
refl 10014
law 10244
subst 10243 69 2841 7440 10245
subst 10211 10212 10159 10242 10246
refl 10015
law 10248
subst 10210 10014 10159 10247 10249
subst 10020 10162 10160 10163 10250
subst 10020 10160 10022 10209 10251
subst 10020 10022 10017 10158 10252
mp 10018 10019 10253
intro 10254
mp 10012 10013 10255
intro 10256
mp 10006 2191 10257
intro 10258
gen 10259
mp 1310 2191 10260
intro 10261
dne 10262
mp 9997 2191 10263
intro 10264
gen 10265
mp 1313 2191 10266
intro 10267
dne 10268
mp 9989 2191 10269
intro 10270
gen 10271
mp 1363 2191 10272
intro 10273
dne 10274
intro 10275
intro 10276
gen 10277
gen 10278
gen 10279
gen 10280
mp 1370 9981 10281
intro 10282
spec 8598 1 2191
= 1340 1338
spec 8586 5 2191
+ 142 3008
= 1 10287
refl 1338
law 10289
subst 10288 1338 1340 2191 10290
mp 10285 10286 10291
intro 10292
mp 8588 10284 10293
intro 10294
mp 8600 2191 10295
intro 10296
gen 10297
mp 1343 2191 10298
intro 10299
dne 10300
mp 8591 2191 10301
intro 10302
gen 10303
mp 1346 2191 10304
intro 10305
dne 10306
intro 10307
gen 10308
gen 10309
gen 10310
mp 1360 10283 10311
intro 10312
= 9690 9982
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
= 9875 9990
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
+ 391 8624
= 10328 9999
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
* 555 5
+ 506 10336
* 555 1
+ 500 10338
= 10337 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
* 506 148
+ 391 10347
= 10348 9999
imp 10349 89
all 10350
imp 10351 89
spec 10344 150 2191
* 391 150
+ 500 10354
* 391 25
+ 142 10356
= 10355 10357
spec 10350 25 2191
= 10348 1
+ 500 10023
+ 10361 8603
* 506 142
+ 391 10363
* 506 17
+ 10364 10365
= 10366 1
+ 255 10192
+ 10368 8603
+ 500 7289
+ 10370 10365
= 10371 1
+ 8604 10192
+ 500 10365
+ 10374 7289
= 10375 1
+ 9990 10192
+ 255 8624
+ 10378 7289
= 10379 1
+ 10171 142
+ 10051 10381
* 506 150
+ 255 10383
= 1 10384
= 10384 1
+ 10051 10171
+ 142 10387
* 5 506
* 127 506
+ 10389 10390
+ 255 10391
= 10392 1
+ 142 10171
+ 10051 10394
+ 255 10390
+ 10389 10396
+ 10389 1
= 10397 10398
spec 6200 10171 6201
refl 10395
law 10401
subst 10399 10394 10381 10400 10402
+ 255 10398
+ 10389 3003
= 10404 10405
spec 6212 10051 6213
spec 10406 10171 10407
subst 10393 10395 10382 10403 10408
= 10384 3003
= 10383 1
* 391 42
+ 5 127
* 506 10413
= 10414 1
+ 7325 10192
+ 8624 7289
= 10417 1
+ 10051 10192
+ 10389 7289
= 10420 10398
* 1 506
= 8626 10422
spec 66 391 2191
spec 10423 17 10424
refl 10419
law 10426
subst 10421 10192 10171 10425 10427
+ 1 7289
= 10417 10429
spec 10423 1 10424
refl 10416
law 10432
subst 10430 7325 10051 10431 10433
subst 10418 10419 10387 10428 10434
* 506 8
+ 8624 8626
= 10436 10437
* 555 8
+ 10336 10338
= 10439 10440
all 10441
spec 74 391 2191
spec 10442 1 10443
spec 10438 17 10444
subst 10415 10416 10387 10435 10445
= 10383 8626
spec 5167 1 5168
refl 10356
law 10449
subst 10447 25 42 10448 10450
subst 10411 10412 10387 10446 10451
refl 10357
law 10453
subst 10410 10356 10387 10452 10454
subst 10386 10388 10382 10409 10455
subst 10385 10357 10382 10456 10454
+ 10051 142
+ 10458 10171
+ 10389 255
+ 10460 10390
= 10461 1
+ 10460 1
= 10463 10405
* 17 555
+ 10465 5
+ 10466 1
+ 10465 8
= 10467 10468
all 10469
spec 23 10051 2191
spec 10470 142 10471
spec 10464 10171 10472
subst 10462 10395 10382 10403 10473
+ 10458 10192
+ 10460 7289
= 10476 10463
refl 10475
law 10478
subst 10477 10192 10171 10425 10479
= 10379 10429
= 10378 1
+ 142 10051
spec 6200 10051 6201
= 10378 3003
refl 9990
law 10486
subst 10485 7325 10051 10431 10487
subst 10482 10483 10458 10484 10488
refl 10377
law 10490
subst 10481 9990 10458 10489 10491
subst 10380 10475 10459 10480 10492
subst 10380 10459 10382 10474 10493
subst 10380 10382 10357 10457 10494
= 10375 10429
refl 10373
law 10497
subst 10496 8604 9990 2191 10498
subst 10376 10377 10357 10495 10499
+ 10171 255
+ 10060 10501
= 1 10375
+ 10060 255
+ 10504 10171
* 17 506
+ 10506 500
+ 10507 10390
= 10508 1
+ 255 10171
+ 10060 10510
+ 500 10390
+ 10506 10512
+ 10506 1
= 10513 10514
+ 1 500
= 3113 10516
spec 15 255 2191
spec 10517 10171 10518
refl 10511
law 10520
subst 10515 10510 10501 10519 10521
+ 10507 1
+ 10506 3113
= 10523 10524
* 127 555
+ 10526 5
+ 10527 1
+ 10526 8
= 10528 10529
all 10530
spec 23 10060 2191
spec 10531 255 10532
spec 10525 10171 10533
subst 10509 10511 10502 10522 10534
+ 10504 10192
+ 10507 7289
= 10537 10523
refl 10536
law 10539
subst 10538 10192 10171 10425 10540
= 10374 1
+ 255 10060
spec 10517 10060 10518
= 10374 3113
spec 10423 5 10424
refl 8604
law 10547
subst 10545 8603 10060 10546 10548
subst 10542 10543 10504 10544 10549
subst 10496 8604 10504 10550 10498
subst 10376 10536 10505 10541 10551
subst 10376 10505 10502 10535 10552
subst 10503 10373 10502 10553 10498
+ 10501 10060
+ 10390 500
+ 10556 10506
= 10557 1
+ 10171 10504
+ 10390 10514
+ 10390 1
+ 10506 10561
= 10560 10562
* 142 555
+ 10564 8
+ 10564 1
+ 5 10566
= 10565 10567
all 10568
spec 34 10171 2191
spec 10569 10060 10570
spec 10563 255 10571
+ 10171 10543
+ 500 10506
+ 10390 10574
= 10575 10561
refl 10573
law 10577
subst 10576 10543 10504 10544 10578
+ 10556 1
+ 10390 3113
= 10580 10581
+ 10564 5
+ 10583 1
= 10584 10565
all 10585
spec 23 10171 2191
spec 10586 255 10587
spec 10582 10060 10588
subst 10558 10573 10559 10579 10589
subst 10558 10559 10502 10572 10590
+ 10501 8603
+ 10556 10365
= 10593 10580
refl 10592
law 10595
subst 10594 8603 10060 10546 10596
+ 1 10365
= 10371 10598
= 10370 1
= 10370 3113
refl 10368
law 10602
subst 10601 10192 10171 10425 10603
subst 10600 10510 10501 10519 10604
refl 10369
law 10606
subst 10599 10368 10501 10605 10607
subst 10372 10592 10555 10597 10608
subst 10372 10555 10502 10591 10609
subst 10372 10502 10373 10554 10610
subst 10372 10373 10357 10500 10611
= 10366 10598
refl 10362
law 10614
subst 10613 10361 10368 2191 10615
subst 10367 10369 10357 10612 10616
+ 4944 500
+ 10060 10618
= 1 10366
+ 10618 10060
* 142 506
+ 10622 391
+ 10623 10506
= 10624 1
+ 10060 500
+ 4944 10626
+ 10622 10514
+ 10622 1
+ 10506 10629
= 10628 10630
+ 4936 8
+ 4936 1
+ 5 10633
= 10632 10634
all 10635
spec 34 4944 2191
spec 10636 10060 10637
spec 10631 500 10638
+ 500 10060
+ 4944 10640
+ 391 10506
+ 10622 10642
= 10643 10629
+ 391 1
+ 1 391
= 10645 10646
spec 15 500 2191
spec 10647 10060 10648
refl 10641
law 10650
subst 10644 10640 10626 10649 10651
+ 10623 1
+ 10622 10645
= 10653 10654
+ 4936 5
+ 10656 1
= 10657 10632
all 10658
spec 23 4944 2191
spec 10659 500 10660
spec 10655 10060 10661
subst 10625 10641 10627 10652 10662
subst 10625 10627 10619 10639 10663
+ 10618 8603
+ 10623 10365
= 10666 10653
refl 10665
law 10668
subst 10667 8603 10060 10546 10669
= 10364 1
+ 500 4944
spec 10647 4944 10648
= 10364 10645
spec 10423 127 10424
refl 10361
law 10676
subst 10674 10023 4944 10675 10677
subst 10671 10672 10618 10673 10678
subst 10613 10361 10618 10679 10615
subst 10367 10665 10621 10670 10680
subst 10367 10621 10619 10664 10681
subst 10620 10362 10619 10682 10615
+ 10060 4944
+ 500 10684
+ 10506 10622
+ 391 10686
= 10687 1
+ 10060 10672
+ 391 10622
+ 10506 10690
= 10691 10514
refl 10689
law 10693
subst 10692 10672 10618 10673 10694
+ 391 10514
+ 10506 10645
= 10696 10697
+ 506 8
+ 506 1
+ 5 10700
= 10699 10701
all 10702
spec 34 500 2191
spec 10703 10060 10704
spec 10698 4944 10705
subst 10688 10689 10619 10695 10706
= 10348 10645
= 10347 1
* 391 10413
* 506 6187
= 10711 1
+ 8603 10023
+ 10365 10363
= 10714 1
+ 10060 10023
+ 10506 10363
= 10717 10514
refl 10716
law 10719
subst 10718 10023 4944 10675 10720
+ 1 10363
= 10714 10722
refl 10713
law 10724
subst 10723 8603 10060 10546 10725
subst 10715 10716 10684 10721 10726
* 506 25
+ 10365 8626
= 10728 10729
spec 10442 5 10443
spec 10730 127 10731
subst 10712 10713 10684 10727 10732
= 10347 8626
spec 4013 5 4014
refl 10354
law 10736
subst 10734 150 10413 10735 10737
subst 10709 10710 10684 10733 10738
refl 10355
law 10740
subst 10708 10354 10684 10739 10741
subst 10360 10685 10619 10707 10742
subst 10360 10619 10362 10683 10743
subst 10360 10362 10357 10617 10744
mp 10358 10359 10745
intro 10746
mp 10352 10353 10747
intro 10748
mp 10346 2191 10749
intro 10750
gen 10751
mp 9993 2191 10752
intro 10753
dne 10754
mp 10335 2191 10755
intro 10756
gen 10757
mp 9996 2191 10758
intro 10759
dne 10760
mp 10327 2191 10761
intro 10762
gen 10763
mp 1310 2191 10764
intro 10765
dne 10766
mp 10320 2191 10767
intro 10768
gen 10769
mp 1313 2191 10770
intro 10771
dne 10772
intro 10773
intro 10774
gen 10775
gen 10776
gen 10777
gen 10778
mp 1336 10313 10779
intro 10780
+ 127 161
= 1339 10782
imp 10783 89
all 10784
imp 10785 89
= 1339 161
imp 10787 89
all 10788
imp 10789 89
= 1306 6266
imp 10791 89
all 10792
imp 10793 89
imp 10794 7318
imp 4827 10795
= 6778 5
imp 10797 89
all 10798
imp 10799 89
= 6778 18
imp 10801 89
all 10802
imp 10803 89
imp 10804 7196
imp 10800 10805
all 10806
spec 1290 127 2191
spec 10807 17 10808
spec 10796 163 10809
= 163 163
spec 10788 5 2191
refl 163
law 10813
mp 10811 10812 10814
intro 10815
mp 10790 10810 10816
= 701 1292
spec 10784 1 2191
= 1337 1
= 1 10782
refl 1292
law 10822
subst 10821 1292 1293 2191 10823
+ 0 1337
= 1 10825
= 10825 1
+ 0 5181
spec 3 5181 2191
= 10825 2
refl 1293
law 10831
subst 10830 701 5181 8174 10832
subst 10827 10828 5181 10829 10833
subst 10826 1293 5181 10834 10832
subst 10820 5181 1293 10835 8174
subst 10820 1293 1292 10824 10836
mp 10818 10819 10837
intro 10838
mp 10786 10817 10839
mp 1364 2191 10840
intro 10841
gen 10842
mp 1296 2191 10843
intro 10844
dne 10845
mp 705 2191 10846
intro 10847
gen 10848
mp 1299 2191 10849
intro 10850
dne 10851
intro 10852
gen 10853
gen 10854
mp 1303 10781 10855
intro 10856
+ 5 17
= 701 10858
imp 10859 89
all 10860
imp 10861 89
= 1339 18
imp 10863 89
all 10864
imp 10865 89
imp 10866 7833
imp 7428 10867
= 1306 18
imp 10869 89
all 10870
imp 10871 89
imp 10872 4827
imp 7402 10873
all 10874
spec 1285 17 2191
spec 10875 1 10876
spec 10868 5 10877
mp 1171 10878 2191
spec 5239 1 5240
subst 7833 8 13 10880 2191
mp 10862 10879 10881
intro 10882
intro 10883
gen 10884
gen 10885
gen 10886
mp 1291 10857 10887
intro 10888
= 1306 127
imp 10890 89
all 10891
imp 10892 89
+ 5519 1
= 10894 142
imp 10895 89
all 10896
imp 10897 89
spec 102 142 2191
subst 10800 0 17 2877 10899
intro 10900
= 128 0
imp 10902 89
all 10903
imp 10904 89
spec 1190 17 2191
+ 127 142
+ 10907 1
+ 0 142
= 10908 10909
imp 10910 89
all 10911
imp 10912 89
+ 0 5
= 6267 10914
imp 10915 89
all 10916
imp 10917 89
= 143 0
imp 10919 89
all 10920
imp 10921 89
imp 10918 10922
+ 856 1
= 10924 18
imp 10925 89
all 10926
imp 10927 89
imp 10928 3430
all 10929
spec 181 17 2191
spec 10930 0 10931
spec 10923 127 10932
= 10894 10909
imp 10934 89
all 10935
imp 10936 89
= 10908 5519
imp 10938 89
all 10939
imp 10940 89
+ 142 255
+ 10942 1
+ 255 142
= 10943 10944
imp 10945 89
all 10946
imp 10947 89
+ 10944 1
= 10949 5
imp 10950 89
all 10951
imp 10952 89
= 10943 5
imp 10954 89
all 10955
imp 10956 89
imp 10953 10957
imp 10948 10958
+ 0 127
+ 255 500
+ 10961 1
= 10962 17
imp 10963 89
all 10964
imp 10965 89
= 10962 5
imp 10967 89
all 10968
imp 10969 89
imp 123 10970
imp 10966 10971
all 10972
+ 17 127
spec 140 10974 2191
spec 10973 1691 10975
spec 10959 10960 10976
= 10974 1691
= 10907 1
imp 10979 10957
spec 125 10974 2191
spec 10980 1691 10981
= 1 5519
spec 4013 17 4014
refl 1691
law 10985
subst 10983 1691 10974 10984 10986
mp 10978 10982 10987
mp 10941 10977 10988
= 143 10909
imp 10990 89
all 10991
imp 10992 89
= 10949 255
imp 10994 89
all 10995
imp 10996 89
imp 3434 10953
imp 10997 10998
+ 500 255
+ 11000 1
= 11001 17
imp 11002 89
all 11003
imp 11004 89
= 11001 5
imp 11006 89
all 11007
imp 11008 89
imp 123 11009
imp 11005 11010
all 11011
spec 140 1691 2191
spec 11012 127 11013
spec 10999 10960 11014
mp 10898 11015 2191
= 127 10960
= 142 1
imp 11018 3434
spec 125 127 2191
spec 11019 10960 11020
= 1 10909
spec 3 127 2191
refl 10960
law 11024
subst 11022 10960 127 11023 11025
mp 11017 11021 11026
mp 10993 11016 11027
mp 10937 10989 11028
mp 10913 10933 11029
mp 10905 10906 11030
mp 1216 10901 11031
intro 11032
= 9023 142
imp 11034 89
all 11035
imp 11036 89
= 10894 1304
imp 11038 89
all 11039
imp 11040 89
= 10949 3118
imp 11042 89
all 11043
imp 11044 89
= 3119 5
imp 11046 89
all 11047
imp 11048 89
imp 11049 10953
imp 11045 11050
spec 11012 1339 11013
spec 11051 127 11052
= 1691 1339
= 5519 1
imp 11055 10953
spec 125 1691 2191
spec 11056 1339 11057
= 1 1304
refl 1339
law 11060
subst 11059 1339 1691 2191 11061
mp 11054 11058 11062
mp 11041 11053 11063
= 3009 142
imp 11065 89
all 11066
imp 11067 89
= 9023 3008
imp 11069 89
all 11070
imp 11071 89
= 3119 4522
imp 11073 89
all 11074
imp 11075 89
+ 4522 1
= 11077 5
imp 11078 89
all 11079
imp 11080 89
imp 11081 11049
imp 11076 11082
+ 10023 1
= 11084 17
imp 11085 89
all 11086
imp 11087 89
= 11084 5
imp 11089 89
all 11090
imp 11091 89
imp 123 11092
imp 11088 11093
all 11094
spec 140 1339 2191
spec 11095 1337 11096
spec 11083 127 11097
= 3113 500
imp 11099 89
all 11100
imp 11101 89
= 3119 6777
imp 11103 89
all 11104
imp 11105 89
imp 123 11106
imp 11102 11107
= 10645 391
imp 11109 89
all 11110
imp 11111 89
+ 10192 1
= 11113 8603
imp 11114 89
all 11115
imp 11116 89
imp 123 11117
imp 11112 11118
all 11119
= 10700 127
imp 11121 89
all 11122
imp 11123 89
+ 10365 1
= 11125 163
imp 11126 89
all 11127
imp 11128 89
imp 123 11129
imp 11124 11130
all 11131
all 11132
spec 172 142 2191
spec 11133 142 11134
spec 11120 1 11135
spec 11108 5 11136
spec 107 142 2191
mp 3105 11137 11138
imp 735 727
spec 221 5 2191
spec 11140 1 11141
mp 215 11142 2191
mp 219 11139 11143
mp 11072 11098 11144
= 1337 127
= 3008 1
imp 11147 11081
spec 125 1337 2191
spec 11148 127 11149
mp 11146 11150 2191
mp 11068 11145 11151
mp 11037 11064 11152
mp 10898 11033 11153
mp 10893 2191 11154
intro 11155
= 6778 142
imp 11157 89
all 11158
imp 11159 89
spec 11158 1 2191
= 8584 5519
+ 1 6777
= 11163 4012
= 6777 142
imp 11164 11165
+ 1 10192
= 11167 13
= 10192 5
imp 11168 11169
all 11170
spec 46 1306 2191
spec 11171 127 11172
spec 11166 142 11173
= 9690 1
+ 4522 6777
= 11176 1
* 500 150
= 11178 1
= 11178 6778
refl 6773
law 11181
subst 11180 25 5 2191 11182
subst 11179 1304 5519 2191 11183
= 1 11178
* 500 128
+ 4522 6778
= 11186 11187
* 391 8
+ 8603 7325
= 11189 11190
all 11191
spec 74 255 2191
spec 11192 17 11193
spec 11188 1 11194
subst 11185 6773 6774 11195 11182
subst 11177 6773 5519 11184 11196
= 9690 11163
= 1 4522
refl 3008
law 11200
subst 11199 3008 142 2191 11201
refl 8584
law 11203
subst 11198 142 3008 11202 11204
subst 11175 6774 5519 11197 11205
mp 11162 11174 11206
mp 10890 11161 11207
intro 11208
mp 11160 2191 11209
intro 11210
gen 11211
mp 122 2191 11212
intro 11213
dne 11214
mp 10893 2191 11215
intro 11216
mp 215 11156 11217
intro 11218
dne 11219
mp 10893 2191 11220
intro 11221
gen 11222
mp 6746 2191 11223
intro 11224
dne 11225
mp 7428 2191 11226
intro 11227
gen 11228
mp 704 2191 11229
intro 11230
dne 11231
intro 11232
intro 11233
gen 11234
gen 11235
gen 11236
mp 1286 10889 11237
intro 11238
mp 1261 2191 2191
intro 11240
intro 11241
mp 1263 2191 11242
intro 11243
dne 11244
mp 1260 11245 3178
intro 11246
dne 11247
mp 731 2191 11248
mp 1263 2191 9741
intro 11250
dne 11251
mp 399 2191 11252
imp 606 399
imp 602 11254
all 11255
imp 11256 89
imp 2755 11257
imp 11258 89
imp 11259 89
imp 6706 11260
mp 11259 2191 2191
intro 11262
intro 11263
mp 11261 2191 11264
intro 11265
dne 11266
mp 11256 2191 2191
intro 11268
intro 11269
mp 11258 11267 11270
intro 11271
dne 11272
spec 11255 1 11273
mp 606 11274 2191
mp 399 11275 2191
intro 11276
intro 11277
gen 11278
mp 1267 11253 11279
intro 11280
mp 1270 11249 11281
intro 11282
intro 11283
gen 11284
gen 11285
gen 11286
mp 1277 11239 11287
intro 11288
imp 1230 89
all 11290
imp 11291 89
imp 8805 89
all 11293
imp 11294 89
spec 11293 1 2191
imp 1406 8805
imp 1447 8836
all 11298
imp 8929 8863
all 11300
all 11301
spec 1234 127 2191
spec 11302 17 11303
spec 11299 5 11304
spec 11297 1 11305
mp 1206 11306 2191
mp 1230 11296 11307
intro 11308
mp 11295 2191 11309
intro 11310
gen 11311
mp 1208 2191 11312
intro 11313
dne 11314
mp 11292 2191 11315
intro 11316
gen 11317
mp 1211 9478 11318
intro 11319
dne 11320
mp 1253 2191 11321
intro 11322
= 5 5
imp 206 11324
+ 59 17
= 11326 17
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 201 11331
imp 11332 89
imp 692 11333
imp 11334 89
imp 11325 11335
imp 11336 89
spec 1251 5 2191
intro 2215
mp 11325 2191 11339
mp 11334 11340 9543
intro 11341
mp 11337 11338 11342
intro 11343
mp 1253 2191 11344
intro 11345
mp 207 11323 11346
intro 11347
dne 11348
gen 11349
gen 11350
mp 1255 11289 11351
intro 11352
mp 1218 2191 9576
mp 819 2191 9570
spec 1221 5 2191
mp 1205 2191 8944
intro 11357
dne 11358
mp 1203 11356 11359
intro 11360
mp 1223 11355 11361
intro 11362
intro 11363
mp 1227 11354 11364
intro 11365
intro 11366
gen 11367
gen 11368
gen 11369
gen 11370
mp 1235 11353 11371
intro 11372
spec 746 1 2191
mp 692 11374 2191
imp 8718 89
all 11376
imp 11377 89
imp 8731 89
all 11379
imp 11380 89
subst 1237 5 208 2191 2215
= 7 183
imp 11383 89
all 11384
imp 11385 89
+ 9286 5
= 11387 142
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11386 11392
imp 11393 89
imp 11394 89
all 11395
spec 487 1 2191
spec 486 17 11397
+ 3796 1
= 11399 255
imp 11400 89
imp 8358 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
= 7 256
imp 11410 89
all 11411
imp 11412 89
+ 261 1
= 11414 500
imp 11415 89
imp 11413 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
spec 11422 1 2191
imp 280 11389
imp 11426 89
spec 11404 5 2191
mp 280 2191 2191
mp 11388 11429 2191
intro 11430
mp 11427 11428 11431
intro 11432
mp 11406 11425 11433
intro 11434
mp 11424 2191 11435
intro 11436
gen 11437
mp 11390 2191 11438
intro 11439
dne 11440
intro 11441
mp 11391 2191 2191
intro 11443
intro 11444
mp 11393 2191 11445
intro 11446
dne 11447
mp 11391 11442 11448
intro 11449
mp 11386 2191 2191
intro 11451
intro 11452
mp 11393 2191 11453
intro 11454
dne 11455
mp 11386 11450 11456
intro 11457
mp 11394 11458 2191
mp 11409 2191 11459
intro 11460
gen 11461
mp 11396 11398 11462
intro 11463
dne 11464
subst 11381 208 5 11382 11465
mp 11378 2191 11466
intro 11467
gen 11468
mp 211 11375 11469
intro 11470
dne 11471
intro 11472
gen 11473
gen 11474
mp 1215 11373 11475
intro 11476
mp 102 2191 8007
spec 92 1 2191
mp 92 2191 11479
intro 2191
intro 11481
gen 11482
mp 1194 11480 11483
intro 11484
mp 1197 11478 11485
intro 11486
gen 11487
mp 1201 11477 11488
intro 11489
spec 229 1 2191
spec 228 0 11491
mp 1189 11492 2191
mp 112 11493 2835
intro 11494
gen 11495
mp 1191 11490 11496
intro 11497
imp 4827 1167
imp 9689 11499
spec 1175 1 2191
spec 1174 127 11501
spec 11500 17 11502
mp 606 11503 2191
mp 1364 11504 2191
mp 399 6724 11505
mp 731 11506 2191
intro 11507
intro 11508
gen 11509
intro 11510
intro 11511
gen 11512
gen 11513
gen 11514
mp 1186 11498 11515
intro 11516
= 8179 17
spec 10891 59 2191
* 255 69
= 11520 1
* 3008 5
= 11522 1
= 11522 64
refl 7936
law 11525
subst 11524 1337 127 2191 11526
subst 11523 701 17 2191 11527
= 1 11522
* 255 70
= 7891 11530
* 6777 1
* 500 59
= 11532 11533
all 11534
spec 86 142 2191
spec 11535 5 11536
spec 11531 1 11537
subst 11529 7936 8179 11538 11526
subst 11521 7936 17 11528 11539
mp 11518 11519 11540
intro 11541
mp 10893 2191 11542
intro 11543
gen 11544
mp 704 2191 11545
intro 11546
dne 11547
mp 7428 2191 11548
intro 11549
gen 11550
mp 704 2191 11551
intro 11552
dne 11553
intro 11554
intro 11555
gen 11556
gen 11557
gen 11558
mp 1176 11517 11559
intro 11560
= 4190 1125
imp 11562 89
all 11563
imp 11564 89
+ 1130 253
= 17 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11565 11571
imp 11572 89
imp 11573 89
imp 1122 11574
imp 11575 89
imp 11576 89
imp 386 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
= 254 5956
imp 11586 89
all 11587
imp 11588 89
+ 5961 142
= 17 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
imp 11597 89
imp 6998 11598
imp 11599 89
imp 11600 89
imp 386 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 7009 119
imp 11609 11610
= 254 6050
imp 11612 89
all 11613
imp 11614 89
+ 6055 142
= 17 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 11623 89
imp 7036 11624
imp 11625 89
imp 11626 89
imp 386 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 7047 119
imp 11635 11636
all 11637
imp 7061 587
imp 11639 89
imp 11640 89
imp 386 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 119
imp 7072 11650
all 11651
all 11652
spec 654 127 2191
spec 11653 183 11654
spec 11638 1 11655
spec 11611 6 11656
mp 1150 11657 2191
imp 6998 7243
imp 11659 89
imp 11660 89
imp 386 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 7011 11669
imp 7360 11670
imp 505 5384
all 11672
all 11673
imp 11674 1093
imp 11675 89
imp 11676 89
imp 386 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 403 11685
imp 5398 11686
all 11687
spec 1108 127 2191
spec 11688 17 11689
spec 11671 5 11690
mp 649 11691 2191
mp 609 11692 2191
mp 11585 11658 11693
intro 11694
mp 1152 2191 11695
spec 11611 5 11656
mp 1150 11697 2191
imp 7013 7009
imp 7360 11699
imp 11674 539
imp 11701 89
imp 11702 89
imp 386 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 423 11711
imp 5398 11712
all 11713
spec 1077 127 2191
spec 11714 17 11715
spec 11700 5 11716
mp 649 11717 2191
mp 611 11718 2191
mp 6981 11698 11719
intro 11720
mp 1154 11696 11721
intro 11722
intro 11723
intro 11724
gen 11725
gen 11726
gen 11727
gen 11728
mp 1163 11561 11729
intro 11730
imp 550 89
all 11732
imp 11733 89
imp 1112 11734
all 11735
imp 468 89
all 11737
imp 11738 89
ind 1112
spec 11737 0 2191
spec 683 1 2191
mp 683 11741 11742
intro 11743
mp 11739 11740 11744
imp 1150 89
all 11746
imp 11747 89
spec 11746 1 2191
imp 611 1150
imp 598 11750
imp 505 4793
all 11752
all 11753
imp 11754 539
imp 11755 89
imp 11756 89
imp 386 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 663 11765
imp 4807 11766
all 11767
spec 1077 17 2191
spec 11768 5 11769
spec 11751 1 11770
mp 1070 11771 2191
mp 1073 11772 2191
mp 550 11749 11773
intro 11774
mp 11748 2191 11775
intro 11776
spec 11746 208 2191
= 1080 1125
imp 11779 89
all 11780
imp 11781 89
+ 1130 276
= 17 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 11782 11788
imp 11789 89
imp 11790 89
imp 1122 11791
imp 11792 89
imp 11793 89
imp 386 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 609 11802
imp 598 11803
imp 11754 1093
imp 11805 89
imp 11806 89
imp 386 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 661 11815
imp 4807 11816
all 11817
spec 1108 17 2191
spec 11818 5 11819
spec 11804 1 11820
mp 1070 11821 2191
mp 1072 11822 2191
mp 1104 11778 11823
intro 11824
mp 11748 2191 11825
intro 11826
mp 1073 11777 11827
intro 11828
dne 11829
mp 11748 2191 11830
intro 11831
gen 11832
mp 1111 2191 11833
intro 11834
dne 11835
intro 11836
gen 11837
mp 11736 11745 11838
gen 11839
mp 1114 11731 11840
intro 11841
+ 1123 1
= 11843 5956
imp 11844 89
all 11845
imp 11846 89
+ 5961 256
= 17 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11847 11853
imp 11854 89
imp 11855 89
imp 6998 11856
imp 11857 89
imp 11858 89
imp 386 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
= 7 781
imp 11868 89
all 11869
imp 11870 89
* 1 781
+ 11872 5
= 500 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
imp 11880 322
imp 5950 11881
all 11882
all 11883
imp 11884 89
imp 11855 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 903 322
imp 6044 11893
all 11894
all 11895
imp 11896 89
imp 6063 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
= 555 991
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 989 11910
imp 11911 89
imp 11912 322
imp 983 11913
all 11914
all 11915
imp 11916 89
imp 979 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
all 11925
all 11926
spec 1014 5 2191
spec 11927 1 11928
spec 1012 276 11929
spec 11905 183 11930
+ 5954 1
= 11932 6050
imp 11933 89
all 11934
imp 11935 89
+ 6055 501
= 17 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 89
imp 7036 11945
imp 11946 89
imp 11947 89
imp 386 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
s 4553
= 184 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 6009
all 11962
all 11963
+ 6048 1
s 5849
* 11966 5
s 11967
= 11965 11968
imp 11969 89
all 11970
imp 11971 89
* 1 11968
+ 11973 1115
= 17 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11972 11979
imp 11980 89
imp 11981 89
imp 11964 11982
imp 11983 89
imp 11984 89
imp 386 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 510 7464
all 11994
imp 11995 11855
imp 11995 89
= 2554 5956
imp 11998 89
all 11999
imp 12000 89
+ 5961 255
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 11997 12009
imp 12010 89
imp 11996 12011
imp 12012 89
= 127 379
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 377 12018
imp 12019 89
= 255 315
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 313 12025
imp 12026 89
= 255 414
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 412 12032
imp 12033 89
imp 5377 12034
= 255 428
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 427 12040
imp 12041 89
imp 5379 12042
imp 12043 89
imp 12035 12044
imp 12045 89
imp 12027 12046
imp 6044 12047
all 12048
all 12049
= 127 11937
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 11936 12055
imp 12056 89
imp 12057 89
imp 12050 12058
imp 12059 89
imp 12060 89
imp 12020 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
spec 11991 5 2191
spec 12064 1 2191
= 371 3701
imp 12069 89
all 12070
imp 12071 89
* 1 3701
+ 12073 0
= 142 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12072 12079
imp 12080 89
= 371 501
imp 12082 89
all 12083
imp 12084 89
= 371 1115
imp 12086 89
all 12087
imp 12088 89
* 51 142
s 12090
= 7 12091
imp 12092 89
all 12093
imp 12094 89
* 1 12091
+ 12096 5
= 255 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12095 12102
imp 12103 89
= 7 3637
imp 12105 89
all 12106
imp 12107 89
* 1 3637
+ 12109 5
= 127 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 12108 12115
imp 12116 89
imp 12104 12117
imp 12089 12118
spec 11883 0 2191
spec 12119 0 12120
spec 475 255 2191
mp 12085 12121 12122
mp 12081 12123 2191
mp 386 2191 12124
= 5 391
imp 12126 89
* 406 255
s 12128
= 405 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 6
= 500 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
= 4154 5849
imp 12143 89
all 12144
imp 12145 89
= 1080 6040
imp 12147 89
all 12148
imp 12149 89
* 1079 500
s 12151
= 7 12152
imp 12153 89
all 12154
imp 12155 89
* 1 12152
+ 12157 5
= 391 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12156 12163
imp 12164 89
* 1079 142
s 12166
= 7 12167
imp 12168 89
all 12169
imp 12170 89
* 1 12167
+ 12172 5
= 255 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12171 12178
imp 12179 89
imp 12165 12180
imp 12150 12181
imp 998 11880
imp 11961 12183
all 12184
spec 12185 6 2191
spec 12182 208 12186
= 1080 6
imp 12188 89
all 12189
imp 12190 89
imp 2531 12191
spec 190 6 2191
spec 12192 391 12193
mp 4905 12194 2191
mp 12146 12187 12195
imp 4786 12142
= 7 12129
imp 12198 89
all 12199
imp 12200 89
+ 12134 5
= 500 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12201 12207
imp 12208 89
imp 4788 12209
imp 12210 89
imp 12197 12211
* 276 500
s 12213
= 7 12214
imp 12215 89
all 12216
imp 12217 89
* 1 12214
+ 12219 5
= 391 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12218 12225
imp 12226 89
imp 5375 607
all 12228
= 405 12152
imp 12230 89
all 12231
imp 12232 89
+ 12157 6
= 391 12234
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 12233 12239
imp 12240 89
imp 12229 12241
imp 12229 89
imp 12243 12165
imp 12244 89
imp 12242 12245
imp 12246 89
imp 12227 12247
imp 9086 12248
= 184 4553
imp 12250 89
all 12251
imp 12252 89
* 406 391
s 12254
= 405 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 6
= 506 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
imp 6002 12268
= 7 12255
imp 12270 89
all 12271
imp 12272 89
+ 12260 5
= 506 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12273 12279
imp 12280 89
imp 6004 12281
imp 12282 89
imp 12269 12283
imp 12284 89
imp 998 12285
imp 12253 12286
all 12287
spec 12288 5 2191
spec 12249 1 12289
mp 4905 12290 2191
all 12185
s 4630
= 184 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 1031
all 12298
all 12299
= 444 6040
imp 12301 89
all 12302
imp 12303 89
imp 363 12227
imp 12304 12305
imp 12300 12306
s 4703
= 184 12308
imp 12309 89
all 12310
imp 12311 89
* 183 555
s 12313
= 7 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 5
= 4553 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
imp 12327 998
imp 12312 12328
all 12329
all 12330
imp 11880 998
imp 11961 12332
imp 12331 12333
all 12334
* 183 4553
s 12336
= 7 12337
imp 12338 89
all 12339
imp 12340 89
* 1 12337
+ 12342 5
= 4630 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12341 12348
imp 12349 89
imp 12350 1030
imp 888 12351
all 12352
all 12353
imp 903 1030
imp 1038 12355
imp 12354 12356
all 12357
all 12358
* 183 4630
s 12360
= 7 12361
imp 12362 89
all 12363
imp 12364 89
* 1 12361
+ 12366 5
= 4703 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12365 12372
imp 12373 89
= 4553 896
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 894 12379
imp 12380 89
imp 12374 12381
imp 888 12382
all 12383
all 12384
= 506 944
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 942 12390
imp 12391 89
imp 12392 12327
imp 1038 12393
imp 12385 12394
all 12395
all 12396
all 12397
* 183 4703
s 12399
= 7 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 5
= 6088 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
imp 12413 903
imp 888 12414
all 12415
all 12416
imp 1045 12350
imp 1038 12418
imp 12417 12419
all 12420
all 12421
all 12422
all 12423
v n14
= 12425 1023
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 1021 12430
imp 12431 89
imp 12432 903
imp 888 12433
all 12434
all 12435
= 4703 896
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 894 12441
imp 12442 89
imp 1045 12443
imp 1038 12444
imp 12436 12445
all 12446
all 12447
all 12448
all 12449
all 12450
spec 1054 255 2191
spec 12451 142 12452
spec 12424 127 12453
spec 12398 17 12454
spec 12359 1115 12455
spec 12335 5 12456
spec 12307 1 12457
mp 12292 12458 2191
mp 5950 12459 2191
mp 322 12460 2191
mp 11880 12291 12461
mp 12197 2191 2191
intro 12463
intro 12464
mp 12212 12462 12465
intro 12466
dne 12467
mp 4786 12468 2191
mp 12142 12196 12469
intro 12470
mp 4787 2191 12471
spec 12182 1 12186
mp 12146 12473 12195
mp 12210 2191 2191
intro 12475
intro 12476
mp 12212 12462 12477
intro 12478
dne 12479
mp 4788 12480 2191
mp 12209 12474 12481
intro 12482
mp 4789 12472 12483
intro 12484
intro 12485
= 25 506
imp 12487 89
all 12488
imp 12489 89
imp 1450 2531
imp 136 12491
spec 225 5 2191
spec 12492 391 12493
imp 2778 136
spec 715 5 2191
spec 12495 391 12496
mp 5950 12497 2191
mp 12490 12494 12498
mp 12127 12499 2191
mp 4905 12486 12500
mp 4792 2191 12501
intro 12502
imp 5375 1177
all 12504
* 404 142
s 12506
= 4154 12507
imp 12508 89
all 12509
imp 12510 89
* 1 12507
+ 12512 183
= 255 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12511 12518
imp 12519 89
imp 12505 12520
imp 12505 89
= 184 12507
imp 12523 89
all 12524
imp 12525 89
+ 12512 17
= 255 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
imp 12522 12534
imp 12535 89
imp 12521 12536
imp 12537 89
subst 1237 5 391 2191 2215
imp 4784 400
imp 5375 12540
all 12541
s 6040
* 12543 142
s 12544
= 405 12545
imp 12546 89
all 12547
imp 12548 89
* 1 12545
+ 12550 6
= 255 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
imp 12542 12558
imp 12542 89
= 7 12545
imp 12561 89
all 12562
imp 12563 89
+ 12550 5
= 255 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12564 12570
imp 12571 89
imp 12560 12572
imp 12573 89
imp 12559 12574
imp 12575 89
* 5849 127
s 12577
= 7 12578
imp 12579 89
all 12580
imp 12581 89
* 1 12578
+ 12583 5
= 142 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12582 12589
imp 12590 89
= 4074 12578
imp 12592 89
all 12593
imp 12594 89
+ 12583 391
= 142 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12595 12601
imp 12602 89
+ 5849 1
* 6040 142
s 12605
= 12604 12606
imp 12607 89
all 12608
imp 12609 89
* 1 12606
+ 12611 506
= 255 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12610 12617
imp 12618 89
= 7 12606
imp 12620 89
all 12621
imp 12622 89
+ 12611 5
= 255 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
imp 12631 9386
imp 12619 12632
* 11957 255
s 12634
= 184 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 17
= 500 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
= 7 12635
imp 12649 89
all 12650
imp 12651 89
+ 12640 5
= 500 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 119
imp 12648 12661
all 12662
= 184 12214
imp 12664 89
all 12665
imp 12666 89
+ 12219 17
= 391 12668
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 12667 12673
imp 12674 89
imp 12227 119
imp 12675 12676
all 12677
all 12678
= 506 344
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 342 12684
imp 12685 89
= 506 356
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 355 12691
imp 12692 89
imp 12693 119
imp 12686 12694
all 12695
all 12696
all 12697
spec 369 127 2191
spec 12698 17 12699
spec 12679 391 12700
spec 12663 500 12701
spec 12633 1 12702
* 5849 255
s 12704
= 4074 12705
imp 12706 89
all 12707
imp 12708 89
* 1 12705
+ 12710 391
= 500 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 12709 12716
imp 12717 89
= 12604 5849
imp 12719 89
all 12720
imp 12721 89
+ 6040 1
= 12723 6040
imp 12724 89
all 12725
imp 12726 89
* 6040 500
s 12728
= 7 12729
imp 12730 89
all 12731
imp 12732 89
* 1 12729
+ 12734 5
= 391 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12733 12740
imp 12741 89
imp 12742 12631
imp 12727 12743
spec 12185 391 2191
spec 12744 500 12745
spec 107 1115 2191
mp 12722 12746 12747
mp 12718 12748 2191
mp 12603 12703 12749
= 184 821
imp 12751 89
all 12752
imp 12753 89
* 1 821
+ 12755 17
= 255 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12754 12761
imp 12762 89
subst 12763 5 391 2191 2191
mp 12591 12750 12764
subst 12576 500 1 12765 2191
subst 12538 391 5 12539 12766
mp 4792 2191 12767
intro 12768
mp 12127 12503 12769
intro 12770
dne 12771
intro 12772
intro 12773
gen 12774
gen 12775
mp 6998 2191 12776
mp 11855 12777 2191
intro 12778
mp 11858 12125 12779
intro 12780
mp 11861 12068 12781
intro 12782
mp 12066 12067 12783
intro 12784
intro 12785
mp 11996 2191 11481
mp 11995 2191 2191
intro 12788
dne 12789
intro 12790
mp 12010 12787 12791
intro 12792
mp 12013 12786 12793
intro 12794
mp 11884 2191 2191
intro 12796
intro 12797
mp 11886 2191 12798
intro 12799
dne 12800
mp 11884 12795 12801
intro 12802
mp 11855 2191 2191
intro 12804
intro 12805
mp 11886 2191 12806
intro 12807
dne 12808
mp 11855 12803 12809
intro 12810
mp 11887 12811 2191
mp 11993 2191 12812
intro 12813
gen 12814
mp 11889 2191 12815
intro 12816
dne 12817
mp 11956 2191 12818
intro 12819
gen 12820
mp 11892 11931 12821
intro 12822
dne 12823
intro 12824
mp 979 2191 2191
intro 12826
intro 12827
mp 1060 2191 12828
intro 12829
dne 12830
mp 979 12825 12831
intro 12832
mp 1058 2191 2191
intro 12834
intro 12835
mp 1060 2191 12836
intro 12837
dne 12838
mp 1058 12833 12839
intro 12840
mp 1061 2191 2191
intro 12842
intro 12843
mp 1063 2191 12844
intro 12845
dne 12846
mp 1061 12841 12847
intro 12848
mp 386 2191 2191
intro 12850
intro 12851
mp 1063 2191 12852
intro 12853
dne 12854
mp 386 12849 12855
intro 12856
mp 1064 12857 2191
mp 11867 2191 12858
intro 12859
gen 12860
mp 1066 2191 12861
intro 12862
dne 12863
mp 11585 2191 12864
intro 12865
gen 12866
mp 1069 2191 12867
intro 12868
dne 12869
intro 12870
intro 12871
gen 12872
gen 12873
gen 12874
mp 1109 11842 12875
intro 12876
imp 12009 89
imp 6998 12878
imp 12879 89
imp 12880 89
imp 386 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12009 11885
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
spec 11905 17 11930
= 2571 6050
imp 12898 89
all 12899
imp 12900 89
+ 6055 500
= 17 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12901 12907
imp 12908 89
imp 12909 89
imp 7036 12910
imp 12911 89
imp 12912 89
imp 386 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
= 4074 11968
imp 12922 89
all 12923
imp 12924 89
+ 11973 391
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 11964 12934
imp 12935 89
imp 12936 89
imp 386 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
= 127 12902
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12901 12950
imp 12951 89
imp 12952 89
imp 12050 12953
imp 12954 89
imp 12955 89
imp 12020 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
spec 12943 5 2191
spec 12959 1 2191
mp 12009 12777 2191
intro 12964
mp 12880 12125 12965
intro 12966
mp 12883 12963 12967
intro 12968
mp 12961 12962 12969
intro 12970
intro 12971
mp 11996 2191 12791
mp 12010 12973 11481
intro 12974
mp 12013 12972 12975
intro 12976
mp 12890 2191 12798
intro 12978
dne 12979
mp 11884 12977 12980
intro 12981
mp 12009 2191 2191
intro 12983
intro 12984
mp 12890 2191 12985
intro 12986
dne 12987
mp 12009 12982 12988
intro 12989
mp 12891 12990 2191
mp 12945 2191 12991
intro 12992
gen 12993
mp 12893 2191 12994
intro 12995
dne 12996
mp 12921 2191 12997
intro 12998
gen 12999
mp 12896 12897 13000
intro 13001
dne 13002
intro 13003
mp 979 13004 12831
intro 13005
mp 1058 13006 12839
intro 13007
mp 1061 13008 12847
intro 13009
mp 386 13010 12855
intro 13011
mp 1064 13012 2191
mp 12889 2191 13013
intro 13014
gen 13015
mp 1066 2191 13016
intro 13017
dne 13018
mp 6981 2191 13019
intro 13020
gen 13021
mp 1069 2191 13022
intro 13023
dne 13024
intro 13025
intro 13026
gen 13027
gen 13028
gen 13029
mp 1078 12877 13030
intro 13031
* 276 391
s 13033
= 7 13034
imp 13035 89
all 13036
imp 13037 89
* 1 13034
+ 13039 5
= 506 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13038 13045
imp 13046 89
imp 13047 89
all 13048
imp 1030 89
all 13050
imp 13051 89
= 4553 315
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 313 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
all 13062
spec 498 500 2191
spec 13063 255 13064
spec 13052 5 13065
= 184 13034
imp 13067 89
all 13068
imp 13069 89
+ 13039 17
= 506 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13070 13076
imp 13077 89
* 253 506
s 13079
= 7 13080
imp 13081 89
all 13082
imp 13083 89
* 1 13080
+ 13085 5
= 555 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13084 13091
imp 13092 89
= 184 784
imp 13094 89
all 13095
imp 13096 89
* 1 784
+ 13098 17
= 500 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
= 7 784
imp 13107 89
all 13108
imp 13109 89
+ 13098 5
= 500 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13110 13116
imp 13117 89
* 253 500
s 13119
= 184 13120
imp 13121 89
all 13122
imp 13123 89
* 1 13120
+ 13125 17
= 391 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13124 13131
imp 13132 89
= 7 13120
imp 13134 89
all 13135
imp 13136 89
+ 13125 5
= 391 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13137 13143
imp 13144 89
imp 13145 119
imp 13133 13146
s 4991
= 184 13148
imp 13149 89
all 13150
imp 13151 89
* 1 13148
+ 13153 17
= 506 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13152 13159
imp 13160 89
= 7 13148
imp 13162 89
all 13163
imp 13164 89
+ 13153 5
= 506 13166
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 13165 13171
imp 13172 89
imp 13173 119
imp 13161 13174
all 13175
* 276 506
s 13177
= 184 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 17
= 555 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
= 7 13178
imp 13192 89
all 13193
imp 13194 89
+ 13183 5
= 555 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 13195 13201
imp 13202 89
imp 13203 119
imp 13191 13204
all 13205
all 13206
= 4553 344
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 342 13212
imp 13213 89
= 4553 356
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 355 13219
imp 13220 89
imp 13221 119
imp 13214 13222
all 13223
all 13224
all 13225
spec 369 255 2191
spec 13226 142 13227
spec 13207 17 13228
spec 13176 1 13229
spec 13147 5 13230
= 254 255
imp 13232 89
all 13233
imp 13234 89
imp 13093 13145
imp 13235 13236
imp 983 12328
all 13238
spec 13239 17 2191
spec 13237 1 13240
mp 3280 13241 2191
mp 13047 13242 2191
mp 13118 13231 13243
mp 13106 13244 2191
subst 13093 1 5 13245 2191
mp 13078 2191 13246
intro 13247
gen 13248
mp 13049 13066 13249
intro 13250
dne 13251
intro 13252
intro 13253
intro 13254
gen 13255
gen 13256
gen 13257
gen 13258
gen 13259
gen 13260
gen 13261
mp 1055 13032 13262
intro 13263
imp 772 731
imp 692 13265
all 13266
+ 255 17
+ 13268 1
= 13269 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
imp 13276 89
imp 692 13277
imp 13278 89
imp 13279 89
all 13280
+ 5327 1
= 13282 5
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 734 13287
imp 13288 89
imp 13289 89
imp 692 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
spec 744 128 2191
spec 13295 5 13296
imp 1030 322
imp 554 13298
all 13299
all 13300
imp 13301 89
imp 637 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 998 951
imp 983 13311
all 13312
all 13313
imp 13314 89
all 13315
= 8 255
imp 13317 89
all 13318
imp 13319 89
imp 13320 731
imp 692 13321
all 13322
imp 1030 951
imp 554 13324
all 13325
all 13326
imp 13327 89
all 13328
imp 13329 89
imp 9262 13330
imp 13323 13331
imp 692 13332
= 10645 5
imp 13334 89
all 13335
imp 13336 89
imp 12327 951
imp 888 13338
all 13339
all 13340
imp 13341 89
all 13342
imp 13343 89
imp 13337 13344
imp 734 13345
imp 692 13346
all 13347
= 10700 5
imp 13349 89
all 13350
imp 13351 89
= 4630 896
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 894 13357
imp 13358 89
imp 13359 951
imp 888 13360
all 13361
all 13362
imp 13363 89
all 13364
imp 13365 89
imp 13352 13366
imp 734 13367
imp 692 13368
all 13369
all 13370
spec 964 142 2191
spec 13371 127 13372
spec 13348 17 13373
spec 13333 1 13374
mp 692 13375 2191
mp 13267 13376 2191
= 3003 13268
imp 13378 89
all 13379
imp 13380 89
= 3113 5327
imp 13382 89
all 13383
imp 13384 89
imp 13286 9262
imp 13385 13386
= 10645 17
imp 13388 89
all 13389
imp 13390 89
imp 123 13337
imp 13391 13392
all 13393
spec 140 142 2191
spec 13394 6266 13395
spec 13387 1 13396
= 6266 6266
spec 13379 5 2191
refl 6266
law 13400
mp 13398 13399 13401
intro 13402
mp 13381 13397 13403
mp 13273 13404 2191
mp 3434 13377 13405
= 2554 4910
imp 13407 89
all 13408
imp 13409 89
+ 4915 255
= 17 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 12327 322
imp 4905 13419
all 13420
all 13421
imp 13422 89
imp 13418 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
s 3766
= 254 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 142
= 5 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
= 142 11873
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 11871 13450
imp 13451 89
= 127 11873
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 11871 13457
imp 13458 89
imp 13452 13459
imp 554 13460
all 13461
all 13462
imp 13463 89
imp 13445 13464
imp 13465 89
imp 13466 89
all 13467
imp 13320 399
imp 692 13469
all 13470
imp 9266 606
imp 692 13472
all 13473
* 501 142
s 13475
= 184 13476
imp 13477 89
all 13478
imp 13479 89
* 1 13476
+ 13481 17
= 5 13482
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 13480 13487
imp 13488 89
= 255 896
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 894 13494
imp 13495 89
imp 13496 910
imp 4905 13497
all 13498
all 13499
imp 13500 89
imp 13489 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 727 13506
imp 13474 13507
imp 874 13508
imp 727 602
imp 692 13510
all 13511
= 5 13099
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13097 13517
imp 13518 89
= 500 991
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 989 13524
imp 13525 89
= 127 991
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 989 13531
imp 13532 89
imp 13526 13533
imp 888 13534
all 13535
all 13536
imp 13537 89
imp 13519 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 772 13543
imp 13512 13544
imp 768 13545
all 13546
spec 926 1 2191
spec 925 5 13548
spec 13547 127 13549
spec 13509 17 13550
mp 688 13551 2191
mp 13471 13552 2191
= 13282 17
imp 13554 89
all 13555
imp 13556 89
= 128 5327
imp 13558 89
all 13559
imp 13560 89
= 143 5330
imp 13562 89
all 13563
imp 13564 89
+ 5330 1
= 13566 5
imp 13567 89
all 13568
imp 13569 89
imp 13570 936
imp 13565 13571
spec 3437 13268 3438
spec 13572 5 13573
+ 17 255
= 13575 13268
spec 13559 255 2191
spec 5167 255 5168
mp 13576 13577 13578
intro 13579
mp 13561 13574 13580
mp 13557 13581 2191
mp 132 13553 13582
= 2571 6014
imp 13584 89
all 13585
imp 13586 89
+ 6019 500
= 17 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 12350 322
imp 5996 13596
all 13597
all 13598
imp 13599 89
imp 13595 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
spec 13606 1 2191
imp 1030 13459
imp 554 13610
all 13611
all 13612
imp 13613 89
imp 13445 13614
imp 13615 89
spec 13426 17 2191
mp 13445 2191 2191
= 255 12220
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 12218 13623
imp 13624 89
= 142 12220
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 12218 13630
imp 13631 89
imp 13625 13632
imp 9061 13633
= 255 991
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 989 13639
imp 13640 89
imp 13526 13641
imp 5996 13642
all 13643
spec 13644 5 2191
spec 13634 1 13645
mp 554 13646 2191
* 276 555
s 13648
= 7 13649
imp 13650 89
all 13651
imp 13652 89
* 1 13649
+ 13654 5
= 4553 13655
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 13653 13660
imp 13661 89
imp 13662 13625
imp 9061 13663
imp 12350 13526
imp 5996 13665
all 13666
spec 13667 5 2191
spec 13664 1 13668
mp 554 13669 2191
mp 1030 13670 2191
mp 13452 13647 13671
intro 13672
intro 13673
gen 13674
gen 13675
mp 13613 13618 13676
intro 13677
mp 13616 13617 13678
intro 13679
mp 13428 13609 13680
intro 13681
intro 13682
mp 13463 2191 2191
intro 13684
intro 13685
mp 13465 2191 13686
intro 13687
dne 13688
mp 13463 13683 13689
intro 13690
intro 13618
intro 13692
mp 13465 2191 13693
intro 13694
dne 13695
mp 13445 13691 13696
intro 13697
mp 13466 13698 2191
mp 13608 2191 13699
intro 13700
gen 13701
mp 13468 13583 13702
intro 13703
dne 13704
mp 13431 2191 13705
intro 13706
gen 13707
mp 13316 13406 13708
intro 13709
dne 13710
intro 13711
mp 13273 2191 2191
intro 13713
intro 13714
mp 13275 2191 13715
intro 13716
dne 13717
mp 13273 13712 13718
intro 13719
mp 13267 2191 2191
intro 13721
intro 13722
mp 13275 2191 13723
intro 13724
dne 13725
mp 13267 13720 13726
intro 13727
mp 13276 2191 2191
intro 13729
intro 13730
mp 13278 2191 13731
intro 13732
dne 13733
mp 13276 13728 13734
intro 13735
mp 692 2191 2191
intro 13737
intro 13738
mp 13278 2191 13739
intro 13740
dne 13741
mp 692 13736 13742
intro 13743
mp 13279 13744 2191
mp 13310 2191 13745
intro 13746
gen 13747
mp 13281 13297 13748
intro 13749
dne 13750
gen 13751
gen 13752
gen 13753
gen 13754
mp 1015 13264 13755
intro 13756
imp 998 13459
imp 1492 13758
all 13759
all 13760
imp 13761 89
all 13762
imp 13763 89
imp 727 13764
all 13765
spec 13765 5 2191
mp 2981 13767 3029
intro 13768
= 184 253
imp 13770 89
all 13771
imp 13772 89
imp 13773 13758
all 13774
all 13775
imp 13776 89
all 13777
imp 13778 89
imp 819 13779
imp 13765 13780
all 13781
= 2 17
imp 13783 89
all 13784
imp 13785 89
imp 390 952
all 13787
all 13788
imp 13789 89
all 13790
imp 13791 89
imp 13786 13792
ind 13765
= 0 315
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 313 13799
imp 13800 89
imp 11880 13801
imp 390 13802
all 13803
all 13804
spec 13790 0 2191
= 444 0
imp 13807 89
all 13808
imp 13809 89
imp 112 2531
imp 13810 13811
spec 2771 0 2772
spec 13812 5 13813
mp 390 13814 2191
spec 112 5 2191
mp 13786 13815 13816
mp 3565 3566 13817
intro 13818
dne 13819
intro 13820
intro 13821
gen 13822
gen 13823
mp 13805 13806 13824
intro 13825
intro 13826
mp 13793 13794 13827
mp 727 2191 2191
= 184 256
imp 13830 89
all 13831
imp 13832 89
imp 1030 910
imp 13833 13834
all 13835
all 13836
imp 13837 89
all 13838
imp 13839 89
imp 12227 89
all 13841
imp 998 89
all 13843
imp 13844 89
= 555 315
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 313 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
all 13855
spec 498 255 2191
spec 13856 142 13857
spec 13845 5 13858
imp 12327 13533
imp 505 13860
all 13861
all 13862
imp 13863 89
all 13864
imp 13865 89
= 184 5129
imp 13867 89
all 13868
imp 13869 89
* 1 5129
+ 13871 17
= 5 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
imp 13641 13533
imp 983 13880
all 13881
all 13882
imp 13883 89
imp 13879 13884
imp 13885 89
imp 13886 89
all 13887
imp 13320 659
imp 692 13889
all 13890
* 256 500
s 13892
= 184 13893
imp 13894 89
all 13895
imp 13896 89
* 1 13893
+ 13898 17
= 5 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13897 13904
imp 13905 89
= 500 1023
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 1021 13911
imp 13912 89
= 127 1023
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 1021 13918
imp 13919 89
imp 13913 13920
imp 554 13921
all 13922
all 13923
imp 13924 89
imp 13906 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13320 13930
imp 13891 13931
imp 8415 13932
imp 727 395
imp 692 13934
all 13935
= 5 13071
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13070 13941
imp 13942 89
= 391 12320
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 12318 13948
imp 13949 89
= 127 12320
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 12318 13955
imp 13956 89
imp 13950 13957
imp 888 13958
all 13959
all 13960
imp 13961 89
imp 13943 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 9266 13967
imp 13936 13968
imp 8444 13969
all 13970
= 506 896
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 894 13976
imp 13977 89
imp 13978 910
imp 888 13979
all 13980
all 13981
imp 13982 89
imp 884 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 727 13988
imp 877 13989
imp 874 13990
all 13991
all 13992
spec 926 5 2191
spec 13993 127 13994
spec 13971 17 13995
spec 13933 1 13996
mp 768 13997 2191
= 8 391
imp 13999 89
all 14000
imp 14001 89
imp 14002 659
imp 692 14003
spec 14004 1 2191
mp 692 14005 2191
= 143 500
imp 14007 89
all 14008
imp 14009 89
imp 3434 123
imp 8345 14011
spec 140 1 2191
spec 139 127 14013
spec 14012 255 14014
mp 772 14015 2191
mp 14010 14016 2191
mp 9266 14006 14017
intro 14018
intro 14019
gen 14020
mp 775 13998 14021
= 10645 142
imp 14023 89
all 14024
imp 14025 89
imp 13352 123
imp 12490 14027
spec 139 500 14013
spec 14028 127 14029
* 253 391
s 14031
= 7 14032
imp 14033 89
all 14034
imp 14035 89
* 1 14032
+ 14037 5
= 506 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14036 14043
imp 14044 89
= 8 506
imp 14046 89
all 14047
imp 14048 89
imp 14045 14049
= 8 555
imp 14051 89
all 14052
imp 14053 89
imp 1030 14054
all 14055
= 8 4553
imp 14057 89
all 14058
imp 14059 89
imp 13059 14060
all 14061
all 14062
spec 931 500 2191
spec 14063 255 14064
spec 14056 17 14065
spec 14050 1 14066
mp 12227 14067 2191
mp 14002 14030 14068
mp 14026 14069 2191
mp 772 14022 14070
imp 12350 13920
imp 1119 14072
all 14073
all 14074
imp 14075 89
all 14076
imp 14077 89
spec 14076 1 2191
= 5 255
imp 14080 89
= 444 391
imp 14082 89
all 14083
imp 14084 89
= 500 13196
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 13195 14090
imp 14091 89
= 142 13196
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 13195 14097
imp 14098 89
imp 14092 14099
imp 14085 14100
= 255 12320
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 12318 14106
imp 14107 89
imp 13950 14108
imp 4905 14109
all 14110
spec 14111 5 2191
spec 14101 1 14112
mp 983 14113 2191
* 276 4553
s 14115
= 7 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 5
= 4630 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
imp 14129 14092
imp 14085 14130
imp 12374 13950
imp 4905 14132
all 14133
spec 14134 5 2191
spec 14131 1 14135
mp 983 14136 2191
mp 12327 14137 2191
mp 13641 14114 14138
intro 14139
spec 12492 255 12493
spec 12495 255 12496
mp 505 14142 2191
mp 8350 14141 14143
mp 14081 14144 2191
mp 983 14140 14145
mp 13533 2191 14146
intro 14147
* 6 506
s 14149
= 184 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 17
= 142 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
subst 1237 5 255 2191 2215
* 501 555
s 14165
= 7 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 5
= 4553 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
* 1115 506
s 14180
= 7 14181
imp 14182 89
all 14183
imp 14184 89
* 1 14181
+ 14186 5
= 142 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14185 14192
imp 14193 89
= 254 14166
imp 14195 89
all 14196
imp 14197 89
+ 14171 142
= 4553 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
* 1115 4553
s 14207
= 2554 14208
imp 14209 89
all 14210
imp 14211 89
* 1 14208
+ 14213 255
= 4630 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14212 14219
imp 14220 89
= 7 14208
imp 14222 89
all 14223
imp 14224 89
+ 14213 5
= 4630 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14225 14231
imp 14232 89
imp 14233 11018
imp 14221 14234
* 5849 4630
s 14236
= 184 14237
imp 14238 89
all 14239
imp 14240 89
* 1 14237
+ 14242 17
= 4703 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14241 14248
imp 14249 89
= 7 14237
imp 14251 89
all 14252
imp 14253 89
+ 14242 5
= 4703 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14254 14260
imp 14261 89
imp 14262 119
imp 14250 14263
all 14264
* 276 4703
s 14266
= 184 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 17
= 6088 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
= 7 14267
imp 14281 89
all 14282
imp 14283 89
+ 14272 5
= 6088 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14284 14290
imp 14291 89
imp 14292 119
imp 14280 14293
all 14294
all 14295
= 12425 344
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 342 14301
imp 14302 89
= 12425 356
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 355 14308
imp 14309 89
imp 14310 119
imp 14303 14311
all 14312
all 14313
all 14314
spec 369 555 2191
spec 14315 506 14316
spec 14296 255 14317
spec 14265 127 14318
spec 14235 1 14319
mp 14206 14320 2191
mp 14179 14321 2191
subst 14194 127 1 14322 2191
intro 14323
* 6 4553
s 14325
= 184 14326
imp 14327 89
all 14328
imp 14329 89
* 1 14326
+ 14331 17
= 4630 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14330 14337
imp 14338 89
refl 255
law 14340
subst 8851 255 5 14164 14341
subst 14339 5 255 14342 2191
mp 14179 14324 14343
subst 14163 255 5 14164 14344
mp 13533 2191 14345
intro 14346
mp 14081 14148 14347
intro 14348
dne 14349
intro 14350
intro 14351
gen 14352
gen 14353
mp 13863 14079 14354
intro 14355
intro 14356
mp 13883 2191 2191
intro 14358
intro 14359
mp 13885 2191 14360
intro 14361
dne 14362
mp 13883 14357 14363
intro 14364
mp 13879 2191 2191
intro 14366
intro 14367
mp 13885 2191 14368
intro 14369
dne 14370
mp 13879 14365 14371
intro 14372
mp 13886 14373 2191
mp 14078 2191 14374
intro 14375
gen 14376
mp 13888 14071 14377
intro 14378
dne 14379
mp 13866 2191 14380
intro 14381
gen 14382
mp 13842 13859 14383
intro 14384
dne 14385
mp 13840 2191 14386
intro 14387
gen 14388
mp 13763 13829 14389
intro 14390
dne 14391
intro 14392
imp 201 123
imp 4277 14394
spec 139 208 14013
spec 14395 17 14396
spec 117 1 2191
mp 117 14397 14398
mp 819 14399 2191
mp 727 14393 14400
intro 14401
intro 14402
gen 14403
mp 13782 13828 14404
mp 13766 13769 14405
intro 14406
intro 14407
intro 14408
gen 14409
gen 14410
gen 14411
gen 14412
mp 965 13757 14413
intro 14414
mp 319 2191 2191
intro 14416
intro 14417
mp 321 2191 14418
intro 14419
dne 14420
+ 5 314
= 14422 142
spec 8343 314 2191
* 5 338
+ 17 14425
= 14426 1
subst 8824 142 315 2191 9389
spec 5239 314 5240
subst 14427 315 142 14428 14429
mp 14423 14424 14430
intro 14431
mp 8345 2191 14432
intro 14433
gen 14434
mp 318 14421 14435
intro 14436
dne 14437
intro 14438
gen 14439
gen 14440
gen 14441
gen 14442
mp 932 14415 14443
intro 14444
s 9336
* 14446 1
* 5129 17
s 14448
= 14447 14449
imp 14450 89
all 14451
imp 14452 89
imp 1401 14453
all 14454
imp 14455 89
all 14456
imp 219 602
imp 692 14458
all 14459
* 6 500
s 14461
* 14462 1
* 12214 17
s 14464
= 14463 14465
imp 14466 89
all 14467
imp 14468 89
imp 819 14469
all 14470
imp 14471 89
all 14472
imp 14473 89
imp 14460 14474
imp 768 14475
spec 836 17 2191
spec 14476 5 14477
mp 874 14478 2191
mp 877 14479 2191
= 444 5129
imp 14481 89
all 14482
imp 14483 89
+ 13871 127
= 5 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
imp 998 13533
imp 983 14493
all 14494
all 14495
imp 14496 89
imp 14492 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
* 338 5
s 14503
* 337 255
+ 14505 17
* 14504 14506
+ 255 14507
= 14508 344
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 342 14513
imp 14514 89
* 13893 127
s 14516
* 13892 391
+ 14518 142
* 14517 14519
+ 391 14520
= 14521 896
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 894 14526
imp 14527 89
imp 903 14528
imp 888 14529
all 14530
all 14531
imp 14532 89
imp 14515 14533
imp 14534 89
s 323
* 308 142
+ 14537 5
* 14536 14538
+ 142 14539
spec 14500 14540 2191
= 25 337
imp 14542 89
all 14543
imp 14544 89
spec 2779 308 2780
= 143 337
imp 14547 89
all 14548
imp 14549 89
imp 3434 136
imp 9258 14551
= 143 17
imp 14553 89
all 14554
imp 14555 89
imp 123 936
imp 14556 14557
all 14558
spec 140 5 2191
spec 14559 127 14560
spec 14552 308 14561
mp 8261 14562 2191
+ 12090 1
= 14564 337
imp 14565 89
all 14566
imp 14567 89
= 143 12090
imp 14569 89
all 14570
imp 14571 89
* 51 255
= 3003 14573
imp 14574 89
all 14575
imp 14576 89
+ 14573 1
= 14578 5
imp 14579 89
all 14580
imp 14581 89
imp 14582 3434
imp 14577 14583
= 3113 17
imp 14585 89
all 14586
imp 14587 89
imp 123 9262
imp 14588 14589
all 14590
spec 140 127 2191
spec 14591 3700 14592
spec 14584 308 14593
= 127 3700
spec 11019 3700 11020
= 1 12090
spec 56 127 2191
refl 3700
law 14599
subst 14597 3700 127 14598 14600
mp 14595 14596 14601
mp 14572 14594 14602
= 14578 261
imp 14604 89
all 14605
imp 14606 89
imp 3434 14607
imp 9219 14608
= 371 256
imp 14610 89
all 14611
imp 14612 89
+ 3636 1
= 14614 572
imp 14615 89
all 14616
imp 14617 89
imp 123 14618
imp 14613 14619
all 14620
= 14614 163
imp 14622 89
all 14623
imp 14624 89
imp 123 14625
imp 874 14626
all 14627
all 14628
spec 172 51 2191
spec 14629 183 14630
spec 14621 127 14631
spec 14609 127 14632
spec 475 17 2191
mp 9215 14633 14634
spec 107 127 2191
mp 3095 14635 14636
mp 14568 14603 14637
mp 14550 14563 14638
mp 14545 14546 14639
mp 342 2191 14640
* 1 14538
+ 14642 142
* 14643 309
+ 14644 5
= 14540 14645
spec 14510 14643 2191
s 851
* 14648 14506
+ 255 14649
* 1 14506
+ 14651 255
* 14652 338
+ 14653 17
= 14650 14654
* 5129 1
s 14656
* 5128 500
+ 14658 5
* 14657 14659
+ 500 14660
* 1 14659
+ 14662 500
* 14663 5129
+ 14664 5
= 14661 14665
all 14666
* 13893 1
s 14668
* 13892 17
+ 14670 5
* 14669 14671
+ 17 14672
* 1 14671
+ 14674 17
* 14675 13893
+ 14676 5
= 14673 14677
all 14678
all 14679
spec 849 308 2191
spec 14680 142 14681
spec 14667 5 14682
spec 14655 1 14683
mp 14646 14647 14684
intro 14685
mp 14512 14641 14686
intro 14687
mp 14515 2191 14688
* 890 1
= 14690 14520
imp 14691 89
all 14692
imp 14693 89
* 13034 1
= 14695 5
imp 14696 89
all 14697
imp 14698 89
+ 506 5
= 14700 13071
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 13070 14705
imp 14706 89
imp 14699 14707
imp 13078 14708
+ 14658 127
* 14449 14710
= 184 13080
imp 14712 89
all 14713
imp 14714 89
+ 13085 17
= 555 14716
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14715 14721
imp 14722 89
* 13080 1
= 14724 5
imp 14725 89
all 14726
imp 14727 89
+ 555 5
= 14729 14716
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14715 14734
imp 14735 89
imp 14728 14736
imp 14723 14737
all 14738
= 184 13649
imp 14740 89
all 14741
imp 14742 89
+ 13654 17
= 4553 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
* 13649 1
= 14752 5
imp 14753 89
all 14754
imp 14755 89
+ 4553 5
= 14757 14744
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14743 14762
imp 14763 89
imp 14756 14764
imp 14751 14765
all 14766
all 14767
= 4630 344
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 342 14773
imp 14774 89
+ 4630 5
= 14776 344
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 342 14781
imp 14782 89
imp 855 14783
imp 14775 14784
all 14785
all 14786
all 14787
spec 869 500 2191
spec 14788 255 14789
spec 14768 5 14790
spec 14739 1 14791
spec 14709 14711 14792
mp 903 14793 2191
= 14690 14517
imp 14795 89
all 14796
imp 14797 89
* 501 391
s 14799
* 14800 142
s 14801
= 14695 14802
imp 14803 89
all 14804
imp 14805 89
* 14802 5
= 14695 14807
imp 14808 89
all 14809
imp 14810 89
imp 14806 14811
= 14724 17
imp 14813 89
all 14814
imp 14815 89
= 14724 69
imp 14817 89
all 14818
imp 14819 89
imp 14816 14820
all 14821
spec 712 14446 2191
spec 14822 14449 14823
spec 14812 14710 14824
* 6 391
s 14826
* 14827 1
= 14828 14802
imp 14829 89
all 14830
imp 14831 89
imp 8812 14832
spec 14833 5 2191
mp 888 14834 2191
mp 14798 14825 14835
mp 14694 14794 14836
intro 14837
intro 14838
gen 14839
gen 14840
mp 14532 14689 14841
intro 14842
mp 14535 14541 14843
intro 14844
mp 14502 2191 14845
intro 14846
gen 14847
mp 14457 14480 14848
intro 14849
dne 14850
intro 14851
intro 14852
intro 14853
gen 14854
gen 14855
gen 14856
gen 14857
mp 927 14445 14858
intro 14859
mp 342 2191 2191
intro 14861
intro 14862
mp 350 2191 14863
intro 14864
dne 14865
mp 342 2191 14866
mp 348 2191 2191
intro 14868
intro 14869
mp 350 2191 14870
intro 14871
dne 14872
+ 500 17
= 14874 14485
imp 14875 89
all 14876
imp 14877 89
= 14656 17
imp 14879 89
all 14880
+ 13898 142
= 5858 14882
imp 14883 89
all 14884
imp 14885 89
* 8 5129
+ 14887 127
= 14874 14888
spec 14884 8 2191
* 18 13893
+ 14891 142
= 5166 14892
* 5 5129
+ 14894 127
= 1 391
refl 500
law 14897
subst 14896 500 14895 2191 14898
* 17 13893
+ 14900 142
+ 14901 1
= 14902 14892
* 13893 5
= 1 14904
refl 14656
law 14906
subst 14905 14656 17 2191 14907
subst 1217 17 14656 14908 2876
+ 14901 14904
= 14910 1
* 1 7821
* 5 7821
* 5 255
+ 14914 127
+ 14913 14915
+ 5 14916
+ 7206 14917
+ 14912 14918
+ 1 14919
= 1 14892
= 14892 1
+ 14913 14914
+ 5 14923
+ 7206 14924
+ 14912 14925
+ 1 14926
+ 14927 127
* 5 7886
* 17 7886
+ 14930 10034
+ 17 14931
+ 10169 14932
+ 14929 14933
+ 5 14934
+ 14935 142
= 14936 1
+ 14926 127
+ 1 14938
+ 14934 142
+ 5 14940
= 14941 8
= 14940 1
+ 14925 127
+ 14912 14944
+ 14933 142
+ 14929 14946
+ 14929 1
= 14947 14948
= 14946 1
+ 14924 127
+ 7206 14951
+ 14932 142
+ 10169 14953
+ 10169 1
= 14954 14955
= 14953 1
+ 14923 127
+ 5 14958
+ 14931 142
+ 17 14960
= 14961 25
+ 14931 1
+ 10034 1
+ 14930 14964
= 14963 14965
* 500 391
* 127 14967
+ 14968 5
+ 14969 1
+ 14968 8
= 14970 14971
all 14972
spec 23 14913 2191
spec 14973 14914 14974
spec 14966 127 14975
refl 14959
law 14977
subst 14962 14958 14916 14976 14978
+ 14932 1
+ 17 14963
= 14980 14981
+ 127 8
= 174 14983
all 14984
spec 23 5 2191
spec 14985 14923 14986
spec 14982 127 14987
subst 14957 14959 14917 14979 14988
refl 14952
law 14990
subst 14956 14951 14917 14989 14991
+ 14933 1
+ 10169 14980
= 14993 14994
+ 10171 5
+ 14996 1
+ 10171 8
= 14997 14998
all 14999
spec 23 7206 2191
spec 15000 14924 15001
spec 14995 127 15002
subst 14950 14952 14918 14992 15003
refl 14945
law 15005
subst 14949 14944 14918 15004 15006
+ 14934 1
+ 14929 14993
= 15008 15009
* 17 14967
+ 15011 5
+ 15012 1
+ 15011 8
= 15013 15014
all 15015
spec 23 14912 2191
spec 15016 14925 15017
spec 15010 127 15018
subst 14943 14945 14919 15007 15019
refl 14939
law 15021
subst 14942 14938 14919 15020 15022
+ 14935 1
+ 5 15008
= 15024 15025
spec 22 14926 6549
spec 15026 127 15027
subst 14937 14939 14920 15023 15028
= 14892 4012
= 14891 1
+ 7821 255
+ 51 15032
* 13 15033
+ 7886 500
+ 51 15035
* 10858 15036
= 15037 1
+ 14912 7206
+ 1 15039
+ 15040 14924
+ 14929 10169
+ 5 15042
+ 15043 14932
= 15044 1
+ 15039 14924
+ 1 15046
+ 15042 14932
+ 5 15048
= 15049 8
+ 15042 1
+ 14929 14955
= 15051 15052
spec 15016 7206 15017
spec 15053 14924 15054
refl 15047
law 15056
subst 15050 15046 14926 15055 15057
+ 15043 1
+ 5 15051
= 15059 15060
spec 22 15039 6549
spec 15061 14924 15062
subst 15045 15047 14927 15058 15063
* 1 15033
* 5 15033
+ 15065 15066
* 5 15036
* 17 15036
+ 15068 15069
= 15070 1
+ 15040 15066
+ 15043 15069
= 15073 15059
= 15069 1
* 5 15032
+ 4344 15076
* 17 15035
+ 7602 15078
= 15079 1
+ 5 15076
+ 17 15078
= 15082 25
+ 7886 1
* 17 15084
+ 14930 70
= 15085 15086
* 127 8
+ 163 701
= 15088 15089
all 15090
spec 74 5 2191
spec 15091 7821 15092
spec 15087 255 15093
refl 15081
law 15095
subst 15083 15076 14923 15094 15096
+ 1 15078
= 15079 15098
refl 15077
law 15100
subst 15099 4344 5 2896 15101
subst 15080 15081 14924 15097 15102
* 17 371
+ 7602 70
= 15104 15105
spec 15091 51 15092
spec 15106 15032 15107
subst 15075 15077 14924 15103 15108
refl 15072
law 15110
subst 15074 15066 14924 15109 15111
+ 1 15069
= 15070 15113
= 15068 1
* 1 15032
+ 52 15116
* 5 15035
+ 4344 15118
= 15119 1
+ 1 15116
+ 5 15118
= 15122 8
* 5 15084
+ 14929 59
= 15124 15125
spec 73 7821 4355
spec 15126 255 15127
refl 15121
law 15129
subst 15123 15116 15039 15128 15130
+ 1 15118
= 15119 15132
refl 15117
law 15134
subst 15133 52 1 4348 15135
subst 15120 15121 15040 15131 15136
spec 4354 15032 4356
subst 15115 15117 15040 15137 15138
refl 15067
law 15140
subst 15114 15065 15040 15139 15141
subst 15071 15072 15041 15112 15142
* 10858 1
+ 59 70
= 15144 15145
spec 80 1 2191
spec 79 5 15147
spec 15146 15033 15148
subst 15038 15067 15041 15143 15149
subst 15038 15041 14927 15064 15150
* 13 5129
* 10858 13893
= 15153 15144
= 13893 1
+ 15032 51
+ 15035 51
= 15157 1
+ 51 255
+ 7821 15159
+ 7886 371
+ 51 15084
= 15161 15162
+ 14967 8
+ 14967 1
+ 5 15165
= 15164 15166
all 15167
spec 34 7821 2191
spec 15168 51 15169
spec 15163 255 15170
+ 7821 6256
+ 500 51
+ 7886 15173
= 15174 15084
spec 10517 51 10518
refl 15172
law 15177
subst 15175 6256 15159 15176 15178
+ 15035 1
+ 7886 3113
= 15180 15181
+ 14967 5
+ 15183 1
= 15184 15164
all 15185
spec 23 7821 2191
spec 15186 255 15187
spec 15182 51 15188
subst 15158 15172 15160 15179 15189
subst 15158 15160 15033 15171 15190
s 15032
= 1 15157
+ 15032 0
s 15194
+ 15035 0
s 15196
= 15197 208
add0 15032
law 15199
refl 15195
law 15201
subst 15198 15194 15032 15200 15202
addS 15032 0
law 15204
subst 15158 15195 15192 15203 15205
refl 15156
law 15207
subst 15193 15156 15192 15206 15208
= 13893 208
= 13892 1
* 3984 255
* 15159 500
= 15213 1
+ 255 7821
spec 10517 7821 10518
+ 14573 7821
* 51 500
+ 15218 7886
+ 1 7886
= 15219 15220
spec 56 255 2191
refl 15217
law 15223
subst 15221 14573 255 15222 15224
* 15159 1
+ 55 1306
= 15226 15227
spec 2242 142 2243
spec 15228 255 15229
subst 15214 15217 15215 15225 15230
subst 15214 15215 15032 15216 15231
= 13892 10058
= 256 1
= 1 6256
= 6256 1
= 5523 208
add0 142
law 15238
refl 4022
law 15240
subst 15237 4021 142 15239 15241
addS 142 0
law 15243
subst 15236 4022 253 15242 15244
refl 4016
law 15246
subst 15235 4016 253 15245 15247
subst 15234 4016 3984 6259 15248
refl 5128
law 15250
subst 15233 253 3984 15249 15251
subst 15211 15212 15032 15232 15252
refl 5129
law 15254
subst 15210 5128 15032 15253 15255
subst 15155 15192 15156 15209 15256
subst 15155 15156 15033 15191 15257
refl 15152
law 15259
subst 15154 5129 15033 15258 15260
= 14891 13898
refl 14887
law 15263
subst 15262 8 13 10880 15264
subst 15031 15152 15034 15261 15265
subst 15031 15034 14927 15151 15266
refl 14888
law 15268
subst 15030 14887 14927 15267 15269
subst 14922 14928 14920 15029 15270
subst 14921 14888 14920 15271 15269
+ 14917 15040
+ 10034 142
+ 14930 15274
+ 17 15275
+ 15276 15043
= 15277 1
+ 7206 14916
+ 14912 15279
+ 1 15280
+ 5 15281
+ 10169 15275
+ 14929 15283
+ 5 15284
+ 17 15285
= 15286 1
+ 5 15280
+ 1 15288
+ 17 15284
+ 5 15290
= 15291 8
= 15290 1
+ 5 15279
+ 14912 15294
+ 17 15283
+ 14929 15296
= 15297 14948
+ 17 14955
+ 10169 25
= 15299 15300
+ 5 128
= 14983 15302
all 15303
spec 34 5 2191
spec 15304 7206 15305
spec 15301 14916 15306
refl 15295
law 15308
subst 15298 15294 14918 15307 15309
+ 17 14948
+ 14929 25
= 15311 15312
spec 15304 14912 15305
spec 15313 15279 15314
subst 15293 15295 14919 15310 15315
refl 15289
law 15317
subst 15292 15288 14919 15316 15318
spec 15304 1 15305
spec 32 15280 15320
subst 15287 15289 14920 15319 15321
+ 14916 15040
+ 5 15323
+ 15275 15043
+ 17 15325
= 15326 25
= 15325 1
+ 7206 14915
+ 14912 15329
+ 1 15330
+ 14913 15331
+ 10169 15274
+ 14929 15333
+ 5 15334
+ 14930 15335
= 15336 1
+ 14913 15330
+ 1 15338
+ 14930 15334
+ 5 15340
= 15341 8
= 15340 1
+ 14913 15329
+ 14912 15344
+ 14930 15333
+ 14929 15346
= 15347 14948
+ 14930 14955
+ 14930 1
+ 10169 15350
= 15349 15351
+ 14968 1
+ 5 15353
= 14971 15354
all 15355
spec 34 14913 2191
spec 15356 7206 15357
spec 15352 14915 15358
refl 15345
law 15360
subst 15348 15344 15279 15359 15361
+ 14930 14948
+ 14929 15350
= 15363 15364
spec 15356 14912 15357
spec 15365 15329 15366
subst 15343 15345 15280 15362 15367
refl 15339
law 15369
subst 15342 15338 15280 15368 15370
+ 14930 8
+ 5 15350
= 15372 15373
spec 15356 1 15357
spec 15374 15330 15375
subst 15337 15339 15281 15371 15376
+ 14915 15040
+ 14913 15378
+ 15274 15043
+ 14930 15380
= 15381 15350
= 15380 1
+ 7206 127
+ 14912 15384
+ 1 15385
+ 14914 15386
+ 10169 142
+ 14929 15388
+ 5 15389
+ 10034 15390
= 15391 1
+ 14914 15385
+ 1 15393
+ 10034 15389
+ 5 15395
= 15396 8
= 15395 1
+ 14914 15384
+ 14912 15399
+ 10034 15388
+ 14929 15401
= 15402 14948
+ 10034 14955
+ 10169 14964
= 15404 15405
+ 4944 8
+ 4944 1
+ 5 15408
= 15407 15409
all 15410
spec 34 14914 2191
spec 15411 7206 15412
spec 15406 127 15413
refl 15400
law 15415
subst 15403 15399 15329 15414 15416
+ 10034 14948
+ 14929 14964
= 15418 15419
spec 15411 14912 15412
spec 15420 15384 15421
subst 15398 15400 15330 15417 15422
refl 15394
law 15424
subst 15397 15393 15330 15423 15425
+ 10034 8
+ 5 14964
= 15427 15428
spec 15411 1 15412
spec 15429 15385 15430
subst 15392 15394 15331 15426 15431
+ 127 15040
+ 14914 15433
+ 142 15043
+ 10034 15435
= 15436 14964
= 15435 1
+ 127 15039
+ 1 15439
+ 142 15042
+ 5 15441
= 15442 8
= 15441 1
+ 127 7206
+ 14912 15445
+ 142 10169
+ 14929 15447
= 15448 14948
spec 4013 7206 4014
refl 15446
law 15451
subst 15449 15445 15384 15450 15452
+ 142 14948
+ 14929 143
= 15454 15455
spec 6520 14912 6521
spec 15456 7206 15457
subst 15444 15446 15385 15453 15458
refl 15440
law 15460
subst 15443 15439 15385 15459 15461
spec 6520 1 6521
spec 6250 15039 15463
subst 15438 15440 15386 15462 15464
refl 15434
law 15466
subst 15437 15433 15386 15465 15467
+ 15274 1
+ 10034 143
= 15469 15470
+ 4944 5
+ 15472 1
= 15473 15407
all 15474
spec 23 14914 2191
spec 15475 127 15476
spec 15471 15040 15477
subst 15383 15434 15387 15468 15478
subst 15383 15387 15331 15432 15479
refl 15379
law 15481
subst 15382 15378 15331 15480 15482
+ 15275 1
+ 14930 15469
= 15484 15485
spec 14973 14915 14974
spec 15486 15040 15487
subst 15328 15379 15332 15483 15488
subst 15328 15332 15281 15377 15489
refl 15324
law 15491
subst 15327 15323 15281 15490 15492
+ 15276 1
+ 17 15484
= 15494 15495
spec 14985 14916 14986
spec 15496 15040 15497
subst 15278 15324 15282 15493 15498
subst 15278 15282 14920 15322 15499
+ 14917 14656
+ 15276 14904
= 15502 15494
= 14904 1
* 15033 1
* 15036 5
= 15506 1
* 15032 1
+ 55 15508
* 15035 5
+ 372 15510
= 15511 1
+ 1 15508
+ 5 15510
= 15514 8
= 15510 1
+ 8099 1306
* 7886 5
+ 15518 6777
= 15519 1
+ 14912 1306
+ 14929 6777
= 15522 14948
= 6778 10058
spec 66 255 2191
spec 15524 1 15525
refl 15521
law 15527
subst 15523 1306 7206 15526 15528
= 15519 11163
= 15518 1
* 142 7206
* 255 10169
= 15533 1
* 3842 255
* 14914 1
* 5 1306
= 15536 15537
spec 85 142 8168
spec 15538 255 15539
* 1339 255
* 1304 500
= 15542 10058
spec 7207 1 7208
refl 15541
law 15545
subst 15543 1339 3842 15544 15546
= 1 15542
spec 11535 1 11536
spec 8084 255 15549
subst 15548 15541 15532 15550 15546
subst 15534 15541 15535 15547 15551
subst 15534 15535 14912 15540 15552
* 255 6777
= 15554 1306
refl 8100
law 15556
subst 15555 1306 7206 15526 15557
* 7886 1
* 255 6778
= 15559 15560
spec 11535 255 11536
spec 15561 1 15562
subst 15531 8100 15532 15558 15563
subst 15531 15532 14912 15553 15564
refl 15517
law 15566
subst 15530 8099 14912 15565 15567
subst 15520 15521 15039 15529 15568
* 15035 1
+ 15559 6778
= 15570 15571
* 15183 1
* 14967 1
+ 15574 59
= 15573 15575
all 15576
spec 80 7821 2191
spec 15577 255 15578
spec 15572 1 15579
subst 15516 15517 15039 15569 15580
refl 15513
law 15582
subst 15515 15508 15039 15581 15583
+ 1 15510
= 15511 15585
refl 15509
law 15587
subst 15586 55 1 2227 15588
subst 15512 15513 15040 15584 15589
* 15036 1
+ 55 15570
= 15591 15592
spec 2242 15032 2243
spec 15593 1 15594
subst 15507 15509 15040 15590 15595
= 14904 64
subst 15597 5129 15033 15258 14907
subst 15504 15505 15040 15596 15598
refl 15501
law 15600
subst 15503 14656 15040 15599 15601
+ 1 14904
= 14910 15603
= 14901 1
= 14901 4012
= 14900 1
= 14900 70
refl 14894
law 15609
subst 15608 5129 15033 15258 15610
subst 15607 15066 14924 15109 15611
refl 14895
law 15613
subst 15606 14894 14924 15612 15614
subst 15605 14951 14917 14989 15615
+ 14895 14656
refl 15617
law 15618
subst 15604 14895 14917 15616 15619
subst 14911 15501 15273 15602 15620
subst 14911 15273 14920 15500 15621
subst 14911 14920 14888 15272 15622
subst 14903 14656 17 14909 15623
subst 14893 14895 500 14899 15624
mp 14889 14890 15625
intro 15626
mp 14886 2191 15627
intro 15628
gen 15629
mp 14881 2191 15630
intro 15631
dne 15632
mp 14878 2191 15633
intro 15634
gen 15635
mp 347 14873 15636
intro 15637
dne 15638
mp 860 14867 15639
intro 15640
intro 15641
intro 15642
gen 15643
gen 15644
gen 15645
gen 15646
gen 15647
mp 870 14860 15648
intro 15649
* 966 1434
+ 127 15651
= 15652 1
* 1 3831
* 17 2913
* 1 15655
+ 17 1570
+ 5 15657
+ 15656 15658
+ 8151 15659
+ 15654 15660
+ 64 15661
* 5 1434
+ 15663 127
* 15664 253
+ 15665 17
= 1 15666
= 15666 1
+ 15656 15657
+ 8151 15669
+ 15654 15670
+ 64 15671
+ 15672 5
* 5 1565
* 127 2962
* 5 15675
+ 127 1788
+ 15676 15677
+ 8055 15678
+ 15674 15679
+ 2841 15680
+ 15681 17
= 15682 1
+ 15671 5
+ 64 15684
+ 15680 17
+ 2841 15686
+ 2841 1
= 15687 15688
= 15686 1
+ 15670 5
+ 15654 15691
+ 15679 17
+ 15674 15693
+ 15674 1
= 15694 15695
= 15693 1
+ 15669 5
+ 8151 15698
+ 15678 17
+ 8055 15700
+ 8055 1
= 15701 15702
= 15700 1
+ 15657 5
+ 15656 15705
+ 15677 17
+ 15676 15707
+ 15676 1
= 15708 15709
= 15707 1
+ 5 1570
+ 17 15712
+ 127 25
+ 17 128
= 15714 15715
spec 6251 5 6252
spec 15716 1570 15717
+ 1570 5
+ 17 15719
+ 1788 17
+ 127 15721
= 15722 128
+ 1788 1
+ 1 1788
= 15724 15725
spec 15 1570 2191
spec 15726 5 15727
refl 15720
law 15729
subst 15723 15719 15712 15728 15730
+ 15677 1
+ 127 15724
= 15732 15733
spec 6269 1570 6270
spec 15734 5 15735
subst 15711 15720 15713 15731 15736
subst 15711 15713 15658 15718 15737
refl 15706
law 15739
subst 15710 15705 15658 15738 15740
+ 15678 1
+ 15676 15732
= 15742 15743
* 142 3072
* 17 15745
+ 15746 5
+ 15747 1
+ 15746 8
= 15748 15749
all 15750
spec 23 15656 2191
spec 15751 15657 15752
spec 15744 5 15753
subst 15704 15706 15659 15741 15754
refl 15699
law 15756
subst 15703 15698 15659 15755 15757
+ 15679 1
+ 8055 15742
= 15759 15760
* 17 7821
+ 15762 5
+ 15763 1
+ 15762 8
= 15764 15765
all 15766
spec 23 8151 2191
spec 15767 15669 15768
spec 15761 5 15769
subst 15697 15699 15660 15758 15770
refl 15692
law 15772
subst 15696 15691 15660 15771 15773
+ 15680 1
+ 15674 15759
= 15775 15776
* 17 1791
+ 15778 5
+ 15779 1
+ 15778 8
= 15780 15781
all 15782
spec 23 15654 2191
spec 15783 15670 15784
spec 15777 5 15785
subst 15690 15692 15661 15774 15786
refl 15685
law 15788
subst 15689 15684 15661 15787 15789
+ 15681 1
+ 2841 15775
= 15791 15792
+ 15719 1
+ 1570 8
= 15794 15795
all 15796
spec 23 64 2191
spec 15797 15671 15798
spec 15793 5 15799
subst 15683 15685 15662 15790 15800
= 15666 42
= 15665 1
+ 8151 17
+ 64 15804
* 15805 3982
+ 8055 127
+ 2841 15807
* 15808 3984
= 15809 1
+ 64 15654
+ 15811 15670
+ 2841 15674
+ 15813 1
+ 2841 15695
= 15814 15815
spec 15797 15654 15798
spec 15816 15670 15817
* 64 3982
* 15804 3982
+ 15819 15820
* 2841 3984
* 15807 3984
+ 15822 15823
= 15824 1
+ 15811 15820
+ 15813 15823
= 15827 15814
= 15823 1
+ 8151 15656
+ 15830 15657
+ 8055 15676
+ 15832 1
+ 8055 15709
= 15833 15834
spec 15767 15656 15768
spec 15835 15657 15836
* 8151 3982
* 17 3982
+ 15838 15839
* 8055 3984
* 127 3984
+ 15841 15842
= 15843 1
+ 15830 15839
+ 15832 15842
= 15846 15833
= 15842 1
+ 7602 1570
* 127 51
+ 15850 1788
= 15851 15725
refl 15849
law 15853
subst 15852 7602 17 7603 15854
* 127 371
+ 15850 701
= 15856 15857
= 6755 6760
all 15859
spec 74 17 2191
spec 15860 51 15861
spec 15858 127 15862
subst 15848 15849 15657 15855 15863
refl 15845
law 15865
subst 15847 15839 15657 15864 15866
+ 1 15842
= 15843 15868
= 15841 1
* 8151 51
* 8151 127
+ 15871 15872
* 8055 51
* 8055 142
+ 15874 15875
= 15876 1
+ 8151 15872
+ 8055 15875
= 15879 15702
= 15875 1
* 1570 127
* 1 15882
* 1788 142
* 5 15884
= 15885 59
spec 8220 127 8221
refl 15883
law 15888
subst 15886 15882 15655 15887 15889
* 8055 1
* 5 8218
= 15891 15892
spec 85 1570 8168
spec 15893 127 15894
subst 15881 15883 15656 15890 15895
refl 15878
law 15897
subst 15880 15872 15656 15896 15898
+ 1 15875
= 15876 15900
spec 53 8151 2191
refl 15873
law 15903
subst 15901 15871 8151 15902 15904
subst 15877 15878 15830 15899 15905
* 8055 371
+ 15874 15891
= 15907 15908
* 15762 8
* 15762 5
* 15762 1
+ 15911 15912
= 15910 15913
all 15914
spec 74 8151 2191
spec 15915 51 15916
spec 15909 127 15917
subst 15870 15873 15830 15906 15918
refl 15840
law 15920
subst 15869 15838 15830 15919 15921
subst 15844 15845 15831 15867 15922
* 15807 1
+ 15891 701
= 15924 15925
* 15763 1
+ 15912 59
= 15927 15928
all 15929
spec 80 8151 2191
spec 15930 17 15931
spec 15926 3982 15932
subst 15829 15840 15831 15923 15933
subst 15829 15831 15670 15837 15934
refl 15826
law 15936
subst 15828 15820 15670 15935 15937
+ 1 15823
= 15824 15939
= 15822 1
* 64 51
* 64 127
+ 15942 15943
* 2841 51
* 2841 142
+ 15945 15946
= 15947 1
+ 64 15943
+ 2841 15946
= 15950 15688
* 2841 1
* 5 70
= 15952 15953
spec 85 5 8168
spec 15954 127 15955
refl 15949
law 15957
subst 15951 15943 15654 15956 15958
+ 1 15946
= 15947 15960
spec 53 64 2191
refl 15944
law 15963
subst 15961 15942 64 15962 15964
subst 15948 15949 15811 15959 15965
* 2841 371
+ 15945 15952
= 15967 15968
* 1570 8
* 1570 5
+ 15971 8190
= 15970 15972
all 15973
spec 74 64 2191
spec 15974 51 15975
spec 15969 127 15976
subst 15941 15944 15811 15966 15977
refl 15821
law 15979
subst 15940 15819 15811 15978 15980
subst 15825 15826 15812 15938 15981
* 15808 1
+ 15952 15924
= 15983 15984
* 15719 1
+ 8190 59
= 15986 15987
all 15988
spec 80 64 2191
spec 15989 15804 15990
spec 15985 3982 15991
subst 15810 15821 15812 15982 15992
subst 15810 15812 15672 15818 15993
* 15805 276
* 15808 253
= 15996 15983
refl 15995
law 15998
subst 15997 276 3982 4035 15999
* 1 253
= 15665 16001
= 15664 1
+ 64 8151
+ 16004 17
+ 2841 8055
+ 16006 1
+ 2841 15702
= 16007 16008
spec 15797 8151 15798
spec 16009 17 16010
= 15664 5166
= 15663 1
* 1 15712
* 5 25
+ 2841 59
= 16015 16016
spec 73 5 4355
spec 16017 1570 16018
= 15663 59
= 1434 1
= 1434 42
refl 839
law 16023
subst 16022 757 1570 8160 16024
subst 16021 15719 15712 15728 16025
refl 842
law 16027
subst 16020 839 15712 16026 16028
subst 16013 16014 16004 16019 16029
refl 843
law 16031
subst 16012 842 16004 16030 16032
subst 16003 16005 15805 16011 16033
refl 844
law 16035
subst 16002 843 15805 16034 16036
subst 15803 15995 15806 16000 16037
subst 15803 15806 15672 15994 16038
refl 845
law 16040
subst 15802 844 15672 16039 16041
subst 15668 15673 15662 15801 16042
subst 15667 845 15662 16043 16041
+ 15656 15712
+ 8151 16045
+ 15654 16046
+ 64 16047
+ 17 16048
+ 17 1788
+ 15676 16050
+ 8055 16051
+ 15674 16052
+ 2841 16053
+ 127 16054
= 16055 1
+ 17 16047
+ 64 16057
+ 127 16053
+ 2841 16059
= 16060 15688
= 16059 1
+ 17 16046
+ 15654 16063
+ 127 16052
+ 15674 16065
= 16066 15695
= 16065 1
+ 17 16045
+ 8151 16069
+ 127 16051
+ 8055 16071
= 16072 15702
= 16071 1
+ 15656 15713
+ 127 16050
+ 15676 16076
= 16077 15709
refl 16075
law 16079
subst 16078 15713 15658 15718 16080
+ 127 15709
+ 15676 128
= 16082 16083
spec 6251 15656 6252
spec 16084 15712 16085
subst 16074 16075 15659 16081 16086
refl 16070
law 16088
subst 16073 16069 15659 16087 16089
+ 127 15702
+ 8055 128
= 16091 16092
spec 6251 8151 6252
spec 16093 16045 16094
subst 16068 16070 15660 16090 16095
refl 16064
law 16097
subst 16067 16063 15660 16096 16098
+ 127 15695
+ 15674 128
= 16100 16101
spec 6251 15654 6252
spec 16102 16046 16103
subst 16062 16064 15661 16099 16104
refl 16058
law 16106
subst 16061 16057 15661 16105 16107
+ 127 15688
+ 2841 128
= 16109 16110
spec 6251 64 6252
spec 16111 16047 16112
subst 16056 16058 15662 16108 16113
= 15652 128
= 15651 1
+ 1 5181
+ 51 16117
* 16118 15712
+ 5 7779
+ 51 16120
* 16121 16050
= 16122 1
+ 15654 15830
+ 64 16124
+ 15712 16125
+ 15674 15832
+ 2841 16127
+ 16050 16128
= 16129 1
+ 15656 1570
+ 8151 16131
+ 15654 16132
+ 64 16133
+ 5 16134
+ 15676 1788
+ 8055 16136
+ 15674 16137
+ 2841 16138
+ 17 16139
= 16140 1
+ 5 16133
+ 64 16142
+ 17 16138
+ 2841 16144
= 16145 15688
= 16144 1
+ 5 16132
+ 15654 16148
+ 17 16137
+ 15674 16150
= 16151 15695
= 16150 1
+ 5 16131
+ 8151 16154
+ 17 16136
+ 8055 16156
= 16157 15702
+ 17 15709
+ 15676 25
= 16159 16160
spec 15304 15656 15305
spec 16161 1570 16162
refl 16155
law 16164
subst 16158 16154 16045 16163 16165
+ 17 15702
+ 8055 25
= 16167 16168
spec 15304 8151 15305
spec 16169 16131 16170
subst 16153 16155 16046 16166 16171
refl 16149
law 16173
subst 16152 16148 16046 16172 16174
+ 17 15695
+ 15674 25
= 16176 16177
spec 15304 15654 15305
spec 16178 16132 16179
subst 16147 16149 16047 16175 16180
refl 16143
law 16182
subst 16146 16142 16047 16181 16183
+ 17 15688
+ 2841 25
= 16185 16186
spec 15304 64 15305
spec 16187 16133 16188
subst 16141 16143 16048 16184 16189
+ 1570 16125
+ 5 16191
+ 1788 16128
+ 17 16193
= 16194 25
= 16193 1
+ 1570 16124
+ 64 16197
+ 1788 16127
+ 2841 16199
= 16200 15688
= 16199 1
+ 1570 15830
+ 15654 16203
+ 1788 15832
+ 15674 16205
= 16206 15695
= 16205 1
+ 1570 15656
+ 8151 16209
+ 1788 15676
+ 8055 16211
= 16212 15702
spec 15726 15656 15727
refl 16210
law 16215
subst 16213 16209 16131 16214 16216
+ 1788 15702
+ 8055 15724
= 16218 16219
+ 7821 8
+ 7821 1
+ 5 16222
= 16221 16223
all 16224
spec 34 1570 2191
spec 16225 8151 16226
spec 16220 15656 16227
subst 16208 16210 16132 16217 16228
refl 16204
law 16230
subst 16207 16203 16132 16229 16231
+ 1788 15695
+ 15674 15724
= 16233 16234
spec 16225 15654 16226
spec 16235 15830 16236
subst 16202 16204 16133 16232 16237
refl 16198
law 16239
subst 16201 16197 16133 16238 16240
+ 1788 15688
+ 2841 15724
= 16242 16243
spec 16225 64 16226
spec 16244 16124 16245
subst 16196 16198 16134 16241 16246
refl 16192
law 16248
subst 16195 16191 16134 16247 16249
+ 16050 1
+ 17 15724
= 16251 16252
spec 14985 1570 14986
spec 16253 16125 16254
subst 16130 16192 16135 16250 16255
subst 16130 16135 16048 16190 16256
* 51 15712
* 16117 15712
+ 16258 16259
* 51 16050
* 16120 16050
+ 16261 16262
= 16263 1
+ 15712 16259
+ 16050 16262
= 16266 16251
= 16262 1
+ 15654 15656
+ 16004 16269
+ 15674 15676
+ 16006 16271
= 16272 1
+ 8151 16269
+ 64 16274
+ 8055 16271
+ 2841 16276
= 16277 15688
+ 8055 15695
+ 15674 15702
= 16279 16280
+ 15762 1
+ 5 16282
= 15765 16283
all 16284
spec 34 8151 2191
spec 16285 15654 16286
spec 16281 15656 16287
refl 16275
law 16289
subst 16278 16274 16124 16288 16290
spec 16009 16269 16010
subst 16273 16275 16125 16291 16292
* 5181 15712
+ 16014 16294
* 5 16050
* 7779 16050
+ 16296 16297
= 16298 1
+ 16004 16294
+ 16006 16297
= 16301 16007
= 16297 1
* 5181 5
* 5181 1570
+ 16304 16305
* 7779 17
* 7779 1788
+ 16307 16308
= 16309 1
+ 15654 16305
+ 15674 16308
= 16312 15695
= 16308 1
* 127 1570
* 1 16315
* 142 1788
* 5 16317
= 16318 59
= 16317 1
* 757 127
* 1433 142
= 16322 3842
refl 16321
law 16324
subst 16323 757 1570 8160 16325
= 1 16322
* 142 701
= 8138 16328
spec 8085 17 8086
spec 16329 127 16330
subst 16327 16321 16315 16331 16325
subst 16320 16321 15882 16326 16332
subst 16320 15882 15655 15887 16333
refl 16316
law 16335
subst 16319 16315 15655 16334 16336
spec 8167 1570 8169
subst 16314 16316 15656 16337 16338
refl 16311
law 16340
subst 16313 16305 15656 16339 16341
+ 1 16308
= 16309 16343
= 16307 1
* 1 163
* 5 161
= 16347 59
refl 16346
law 16349
subst 16348 163 3831 3845 16350
spec 8167 5 8169
subst 16345 16346 15654 16351 16352
refl 16306
law 16354
subst 16344 16304 15654 16353 16355
subst 16310 16311 16269 16342 16356
* 7779 25
+ 16307 8165
= 16358 16359
* 1560 8
* 1560 5
* 1560 1
+ 16362 16363
= 16361 16364
all 16365
spec 74 5181 2191
spec 16366 5 16367
spec 16360 1570 16368
subst 16303 16306 16269 16357 16369
refl 16300
law 16371
subst 16302 16294 16269 16370 16372
+ 1 16297
= 16298 16374
refl 16295
law 16376
subst 16375 16014 16004 16019 16377
subst 16299 16300 16270 16373 16378
* 16120 1
+ 59 8165
= 16380 16381
spec 79 5181 15147
spec 16382 15712 16383
subst 16268 16295 16270 16379 16384
subst 16268 16270 16125 16293 16385
refl 16265
law 16387
subst 16267 16259 16125 16386 16388
+ 1 16262
= 16263 16390
= 16261 1
* 51 1570
+ 372 16393
* 51 1788
+ 3636 16395
= 16396 1
+ 5 16393
+ 17 16395
= 16399 25
spec 56 1570 2191
refl 16398
law 16402
subst 16400 16393 1570 16401 16403
+ 1 16395
= 16396 16405
refl 16394
law 16407
subst 16406 372 5 3998 16408
subst 16397 16398 15712 16404 16409
* 51 25
+ 3636 55
= 16411 16412
spec 2395 5 2396
spec 16413 1570 16414
subst 16392 16394 15712 16410 16415
refl 16260
law 16417
subst 16391 16258 15712 16416 16418
subst 16264 16265 16126 16389 16419
* 16121 1
+ 55 16380
= 16421 16422
spec 2242 16117 2243
spec 16423 15712 16424
subst 16123 16260 16126 16420 16425
subst 16123 16126 16048 16257 16426
* 16118 839
* 16121 1434
= 16429 16421
refl 16428
law 16431
subst 16430 839 15712 16026 16432
* 1 1434
= 15651 16434
= 966 1
+ 16117 51
+ 16120 51
= 16438 1
+ 51 5181
+ 1 16440
spec 6537 5181 6539
+ 5181 51
+ 1 16443
+ 7779 51
+ 5 16445
= 16446 8
+ 7779 1
+ 1 7779
= 16448 16449
spec 15 5181 2191
spec 16450 51 16451
refl 16444
law 16453
subst 16447 16443 16440 16452 16454
+ 16120 1
+ 5 16448
= 16456 16457
spec 22 5181 6549
spec 16458 51 16459
subst 16439 16444 16441 16455 16460
subst 16439 16441 16118 16442 16461
s 16117
= 1 16438
+ 16117 0
s 16465
+ 16120 0
s 16467
= 16468 208
add0 16117
law 16470
refl 16466
law 16472
subst 16469 16465 16117 16471 16473
addS 16117 0
law 16475
subst 16439 16466 16463 16474 16476
refl 16437
law 16478
subst 16464 16437 16463 16477 16479
= 966 208
= 261 1
* 3982 1
* 3984 5
= 16484 1
+ 55 701
+ 372 1337
= 16487 1
+ 1 701
+ 5 1337
= 16490 8
refl 16489
law 16492
subst 16491 701 5181 8174 16493
+ 1 1337
= 16487 16495
refl 16486
law 16497
subst 16496 55 1 2227 16498
subst 16488 16489 16117 16494 16499
spec 4005 1 4006
subst 16485 16486 16117 16500 16501
= 261 64
refl 281
law 16504
subst 16503 276 3982 4035 16505
subst 16482 16483 16117 16502 16506
refl 838
law 16508
subst 16481 281 16117 16507 16509
subst 16436 16463 16437 16480 16510
subst 16436 16437 16118 16462 16511
refl 840
law 16513
subst 16435 838 16118 16512 16514
subst 16116 16428 16119 16433 16515
subst 16116 16119 16048 16427 16516
refl 841
law 16518
subst 16115 840 16048 16517 16519
subst 15653 16049 15662 16114 16520
subst 15653 15662 845 16044 16521
gen 16522
gen 16523
gen 16524
gen 16525
mp 850 15650 16526
intro 16527
imp 819 14453
all 16529
imp 16530 89
all 16531
imp 16532 89
imp 219 16533
all 16534
spec 16534 1 2191
mp 107 16536 3742
intro 16537
imp 293 14453
all 16539
imp 16540 89
all 16541
imp 16542 89
imp 249 16543
imp 16534 16544
all 16545
= 7 0
imp 16547 89
all 16548
imp 16549 89
imp 16550 828
all 16551
imp 16552 89
all 16553
imp 16554 89
imp 112 16555
ind 16534
s 5160
* 16558 1
* 309 0
s 16560
= 16559 16561
imp 16562 89
all 16563
imp 16564 89
imp 16550 16565
all 16566
spec 16553 0 2191
spec 196 1 2191
imp 112 201
imp 390 16570
spec 3651 0 3653
spec 16571 1 16572
mp 16550 16573 2191
mp 112 16574 2835
mp 195 16569 16575
intro 16576
dne 16577
intro 16578
gen 16579
mp 16567 16568 16580
intro 16581
intro 16582
mp 16556 16557 16583
spec 14395 5 14396
mp 117 16585 14398
mp 249 16586 2191
mp 219 2191 16587
* 13893 17
s 16589
= 14463 16590
imp 16591 89
all 16592
imp 16593 89
imp 8358 16594
all 16595
imp 16596 89
all 16597
imp 16598 89
= 5000 14657
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
* 890 5
= 16606 14669
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 1401 16613
imp 3095 16614
imp 13891 16615
imp 8415 16616
imp 9266 395
imp 692 16618
all 16619
* 985 5
s 14695
= 16621 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 249 16629
imp 8345 16630
imp 16620 16631
imp 8444 16632
all 16633
imp 772 510
imp 692 16635
all 16636
* 1017 5
* 13178 1
s 16639
= 16638 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 249 16647
imp 779 16648
imp 16637 16649
imp 8482 16650
all 16651
all 16652
spec 800 127 2191
spec 16653 17 16654
spec 16634 17 16655
spec 16617 5 16656
mp 768 16657 2191
mp 775 16658 2191
mp 3091 16659 3132
mp 1038 16660 2191
* 14800 17
s 16662
= 14828 16663
imp 16664 89
all 16665
imp 16666 89
imp 11413 16667
all 16668
imp 16669 89
all 16670
imp 16671 89
= 7 501
imp 16673 89
all 16674
imp 16675 89
* 14150 1
* 14181 17
s 16678
= 16677 16679
imp 16680 89
all 16681
imp 16682 89
imp 16676 16683
all 16684
imp 16685 89
all 16686
imp 16687 89
* 142 16663
+ 16689 17
* 14800 16690
s 16691
= 14828 16692
imp 16693 89
all 16694
imp 16695 89
imp 11413 16696
all 16697
* 17 14657
+ 16699 1
spec 16686 16700 2191
* 1017 1
= 16702 5
imp 16703 89
all 16704
imp 16705 89
s 14904
* 14517 16707
* 127 16707
+ 16709 5
* 13893 16710
s 16711
= 1 16692
* 14800 1
s 16714
* 142 16715
+ 16716 1
* 14800 16717
s 16718
* 14802 16715
= 16719 16720
* 14181 1
s 16722
* 5 16723
+ 16724 1
* 14181 16725
s 16726
* 14181 5
s 16728
* 16729 16723
= 16727 16730
all 16731
spec 811 13893 2191
spec 16732 127 16733
spec 16721 5 16734
refl 16712
law 16736
subst 16713 16712 16708 16735 16737
imp 8673 89
* 14802 16663
= 14828 16740
imp 16741 89
all 16742
imp 16743 89
* 14181 255
s 16745
= 16702 16746
imp 16747 89
all 16748
imp 16749 89
* 16746 5
= 16702 16751
imp 16752 89
all 16753
imp 16754 89
imp 16750 16755
= 14752 17
imp 16757 89
all 16758
imp 16759 89
= 14752 69
imp 16761 89
all 16762
imp 16763 89
imp 16760 16764
all 16765
* 208 500
s 16767
spec 712 16768 2191
spec 16766 14517 16769
spec 16756 16707 16770
= 16677 16746
imp 16772 89
all 16773
imp 16774 89
imp 8812 16775
spec 16776 1 2191
spec 224 142 3352
spec 714 142 8359
mp 11413 16779 2191
mp 13320 16778 16780
mp 16739 16781 2191
mp 1442 16777 16782
mp 14832 16771 16783
mp 16744 2191 16784
intro 16785
* 14181 127
s 16787
* 16746 16788
= 16677 16789
imp 16790 89
all 16791
imp 16792 89
subst 1153 1 142 2191 2894
* 501 506
s 16795
* 16796 1
= 16797 5
imp 16798 89
all 16799
imp 16800 89
* 16707 14517
= 1 16740
* 14802 1
* 1 14802
= 16804 16805
spec 66 14517 2191
spec 16806 16707 16807
refl 16708
law 16809
subst 16803 16708 16802 16808 16810
* 13148 1
= 16812 16663
imp 16813 89
all 16814
imp 16815 89
= 16797 16788
imp 16817 89
all 16818
imp 16819 89
* 16788 5
= 16797 16821
imp 16822 89
all 16823
imp 16824 89
imp 16820 16825
* 1115 555
s 16827
* 16828 1
= 16829 17
imp 16830 89
all 16831
imp 16832 89
= 16829 69
imp 16834 89
all 16835
imp 16836 89
imp 16833 16837
all 16838
spec 712 13120 2191
spec 16839 16707 16840
spec 16826 14517 16841
* 13120 17
= 16843 16707
spec 16814 17 2191
mp 16844 16845 2191
intro 16846
mp 16816 16842 16847
subst 16801 16802 16708 16811 16848
subst 16793 142 1 16794 16849
mp 16744 2191 16850
intro 16851
mp 16739 16786 16852
intro 16853
dne 16854
subst 16706 16708 16712 16738 16855
intro 16856
gen 16857
mp 16698 16701 16858
intro 16859
mp 16688 2191 16860
intro 16861
gen 16862
mp 16602 2191 16863
intro 16864
dne 16865
mp 16672 2191 16866
intro 16867
gen 16868
mp 16605 16661 16869
intro 16870
dne 16871
mp 16599 2191 16872
intro 16873
gen 16874
mp 16532 16588 16875
intro 16876
dne 16877
intro 16878
intro 16879
gen 16880
mp 16546 16584 16881
mp 16535 16538 16882
intro 16883
intro 16884
gen 16885
gen 16886
mp 837 16528 16887
intro 16888
* 17 3797
+ 16890 5
* 127 16891
s 16892
= 16893 1
* 5 2057
* 1 16895
+ 2844 2841
+ 16896 16897
+ 51 16898
s 757
* 16900 3797
= 1 16901
= 16901 1
+ 51 2841
+ 51 2844
* 16904 16905
+ 51 1570
* 16907 3832
= 16908 1
+ 16896 2841
+ 16905 16910
* 5 15655
+ 16912 1570
+ 3832 16913
= 16914 1
+ 2844 16910
+ 51 16916
+ 3831 16913
+ 51 16918
= 16919 371
+ 16912 1
+ 3831 16921
+ 3831 1
+ 16912 16923
= 16922 16924
+ 1565 8
+ 5 3836
= 16926 16927
all 16928
spec 34 2844 2191
spec 16929 16896 16930
spec 16925 2841 16931
refl 16917
law 16933
subst 16920 16916 16898 16932 16934
+ 3832 1
+ 51 16923
= 16936 16937
spec 2365 2844 2366
spec 16938 16910 16939
subst 16915 16917 16899 16935 16940
* 51 16905
* 2841 16905
+ 16942 16943
* 51 3832
* 1570 3832
+ 16945 16946
= 16947 1
+ 16905 16943
+ 3832 16946
= 16950 16936
= 16946 1
+ 2841 16896
+ 1570 1
+ 1 1570
= 16954 16955
spec 15 2841 2191
spec 16956 16896 16957
* 2841 2844
+ 15945 16959
* 1570 51
* 1570 3831
+ 16961 16962
= 16963 1
+ 2841 16959
+ 1570 16962
= 16966 16954
= 16962 1
* 1 2057
* 5 16969
* 5 2913
* 17 16971
= 16972 1
* 64 2057
spec 15954 2057 15955
* 59 2057
* 69 2913
* 1 2913
= 16977 16978
refl 16976
law 16980
subst 16979 59 64 2847 16981
= 1 16977
spec 8070 1 8071
spec 84 2057 16984
subst 16983 16976 16970 16985 16981
subst 16973 16976 16974 16982 16986
subst 16973 16974 16896 16975 16987
* 17 2844
* 5 16989
* 127 3831
* 17 16991
= 16992 70
= 16991 1
* 2844 17
spec 8197 17 8198
* 70 17
* 163 127
= 16998 5181
refl 16997
law 17000
subst 16999 70 2844 7684 17001
= 1 16998
spec 8069 17 8208
subst 17003 16997 16989 17004 17001
subst 16994 16997 16995 17002 17005
subst 16994 16995 16969 16996 17006
refl 16990
law 17008
subst 16993 16989 16969 17007 17009
spec 10175 2844 10176
subst 16968 16990 16970 17010 17011
subst 16968 16970 16896 16988 17012
refl 16965
law 17014
subst 16967 16959 16896 17013 17015
+ 1 16962
= 16963 17017
spec 53 2841 2191
refl 16960
law 17020
subst 17018 15945 2841 17019 17021
subst 16964 16965 16953 17016 17022
* 1570 371
+ 16961 8190
= 17024 17025
* 1788 8
+ 8057 8218
= 17027 17028
all 17029
spec 74 2841 2191
spec 17030 51 17031
spec 17026 2844 17032
subst 16952 16960 16953 17023 17033
subst 16952 16953 16910 16958 17034
refl 16949
law 17036
subst 16951 16943 16910 17035 17037
+ 1 16946
= 16947 17039
= 16945 1
* 51 2844
+ 1903 17042
* 51 3831
+ 1903 17044
= 17045 1
+ 51 17042
+ 51 17044
= 17048 371
spec 56 2844 2191
refl 17047
law 17051
subst 17049 17042 2844 17050 17052
+ 1 17044
= 17045 17054
refl 17043
law 17056
subst 17055 1903 51 2379 17057
subst 17046 17047 16905 17053 17058
spec 2391 2844 2397
subst 17041 17043 16905 17059 17060
refl 16944
law 17062
subst 17040 16942 16905 17061 17063
subst 16948 16949 16911 17038 17064
* 16907 1
+ 55 8190
= 17066 17067
spec 2242 2841 2243
spec 17068 16905 17069
subst 16909 16944 16911 17065 17070
subst 16909 16911 16899 16941 17071
* 16904 802
* 16907 3797
= 17074 17066
= 3797 1
+ 2844 51
= 16923 5172
spec 15 2844 2191
spec 17078 51 17079
s 2844
= 1 3835
= 3835 1
+ 2844 0
s 17084
= 3856 208
add0 2844
law 17087
refl 17085
law 17089
subst 17086 17084 2844 17088 17090
addS 2844 0
law 17092
subst 17083 17085 17081 17091 17093
refl 17077
law 17095
subst 17082 17077 17081 17094 17096
= 3797 208
refl 802
law 17099
subst 17098 70 2844 7684 17100
subst 17076 17081 17077 17097 17101
subst 17076 17077 16905 17080 17102
refl 17073
law 17104
subst 17075 802 16905 17103 17105
* 1 3797
= 16901 17107
= 16900 1
+ 2841 51
spec 16956 51 16957
s 2841
+ 1570 51
= 1 17113
= 17113 1
+ 2841 0
s 17116
+ 1570 0
s 17118
= 17119 208
add0 2841
law 17121
refl 17117
law 17123
subst 17120 17116 2841 17122 17124
addS 2841 0
law 17126
subst 17115 17117 17112 17125 17127
refl 17110
law 17129
subst 17114 17110 17112 17128 17130
= 16900 208
refl 807
law 17133
subst 17132 69 2841 7440 17134
subst 17109 17112 17110 17131 17135
subst 17109 17110 16904 17111 17136
refl 808
law 17138
subst 17108 807 16904 17137 17139
subst 16903 17073 16906 17106 17140
subst 16903 16906 16899 17072 17141
subst 16902 808 16899 17142 17139
+ 16898 51
+ 3831 1570
+ 16912 17145
+ 17146 51
= 17147 1
+ 51 16897
+ 16896 17149
+ 16912 371
+ 51 16921
= 17151 17152
* 17 15675
+ 17154 8
+ 17154 1
+ 5 17156
= 17155 17157
all 17158
spec 34 16896 2191
spec 17159 51 17160
spec 17153 16897 17161
+ 16897 51
+ 16896 17163
+ 17145 51
+ 16912 17165
= 17166 16921
= 17165 1
+ 2844 16904
+ 3831 371
= 17170 16937
spec 16929 51 16930
spec 17171 2841 17172
+ 2844 17110
+ 3831 17113
= 17175 16923
refl 17174
law 17177
subst 17176 17110 16904 17111 17178
+ 17145 1
+ 3831 16954
= 17180 17181
+ 1565 5
+ 17183 1
= 17184 16926
all 17185
spec 23 2844 2191
spec 17186 2841 17187
spec 17182 51 17188
subst 17168 17174 17169 17179 17189
subst 17168 17169 17149 17173 17190
refl 17164
law 17192
subst 17167 17163 17149 17191 17193
+ 17146 1
+ 16912 17180
= 17195 17196
+ 17154 5
+ 17198 1
= 17199 17155
all 17200
spec 23 16896 2191
spec 17201 16897 17202
spec 17197 51 17203
subst 17148 17164 17150 17194 17204
subst 17148 17150 16899 17162 17205
s 16898
= 1 17147
+ 16898 0
s 17209
+ 17146 0
s 17211
= 17212 208
add0 16898
law 17214
refl 17210
law 17216
subst 17213 17209 16898 17215 17217
addS 16898 0
law 17219
subst 17148 17210 17207 17218 17220
refl 17144
law 17222
subst 17208 17144 17207 17221 17223
= 16893 208
= 16892 1
* 1 2841
+ 17227 5
+ 1 17228
* 17 17229
* 5 1570
+ 17231 17
+ 5 17232
* 127 17233
= 17234 1
* 17 17228
+ 70 17236
* 127 17232
+ 163 17238
= 17239 1
+ 2844 17236
+ 3831 17238
= 17242 16923
= 17238 1
* 17 17227
+ 17245 69
* 127 17231
+ 17247 757
= 17248 1
+ 16896 69
+ 16912 757
= 17251 16921
refl 17250
law 17253
subst 17252 69 2841 7440 17254
+ 1 757
= 17248 17256
= 17247 1
* 17 2841
* 1 17259
* 5 16315
= 17261 59
= 16315 1
* 2841 17
spec 10175 17 10176
* 69 17
= 16321 5181
refl 17266
law 17268
subst 17267 69 2841 7440 17269
= 1 16321
spec 10185 17 10186
subst 17271 17266 17259 17272 17269
subst 17263 17266 17264 17270 17273
subst 17263 17264 16895 17265 17274
refl 17260
law 17276
subst 17262 17259 16895 17275 17277
* 2844 2841
spec 8197 2841 8198
* 70 2841
* 163 1570
= 17282 8151
refl 17281
law 17284
subst 17283 70 2844 7684 17285
= 1 17282
spec 8069 2841 8208
subst 17287 17281 17245 17288 17285
subst 17258 17281 17279 17286 17289
subst 17258 17279 17260 17280 17290
subst 17258 17260 16896 17278 17291
refl 17246
law 17293
subst 17257 17245 16896 17292 17294
subst 17249 17250 16910 17255 17295
+ 17231 1
* 127 17297
+ 17247 701
= 17298 17299
spec 15860 17227 15861
spec 17300 5 17301
subst 17244 17246 16910 17296 17302
refl 17241
law 17304
subst 17243 17236 16910 17303 17305
+ 1 17238
= 17239 17307
refl 17237
law 17309
subst 17308 70 2844 7684 17310
subst 17240 17241 16916 17306 17311
spec 15860 1 15861
spec 15090 17228 17313
subst 17235 17237 16916 17312 17314
subst 17235 16916 16898 16932 17315
= 16892 701
= 16891 1
+ 17228 1
+ 17232 5
= 17320 1
+ 17227 13
+ 17231 8
+ 5 17297
= 17323 17324
* 17 1788
+ 17326 8
+ 17326 1
+ 5 17328
= 17327 17329
all 17330
spec 34 17227 2191
spec 17331 1 17332
spec 17325 5 17333
+ 17227 8
+ 17231 18
= 17336 17297
refl 17335
law 17338
subst 17337 8 13 10880 17339
+ 17232 1
+ 17231 25
= 17341 17342
+ 17326 5
+ 17344 1
= 17345 17327
all 17346
spec 23 17227 2191
spec 17347 5 17348
spec 17343 1 17349
subst 17321 17335 17322 17340 17350
subst 17321 17322 17229 17334 17351
= 16891 13
= 16890 1
* 5 16905
* 17 3832
= 17356 1
+ 5 17227
spec 5239 17227 5240
* 5 2844
+ 4344 17360
* 17 3831
+ 7602 17362
= 17363 1
+ 5 17360
+ 17 17362
= 17366 25
= 17362 1
* 64 17
spec 15954 17 15955
* 59 17
* 69 127
= 17372 5181
refl 17371
law 17374
subst 17373 59 64 2847 17375
= 1 17372
spec 84 17 16984
subst 17377 17371 17360 17378 17375
subst 17368 17371 17369 17376 17379
subst 17368 17369 17227 17370 17380
refl 17365
law 17382
subst 17367 17360 17227 17381 17383
+ 1 17362
= 17363 17385
refl 17361
law 17387
subst 17386 4344 5 2896 17388
subst 17364 17365 17358 17384 17389
spec 15106 2844 15107
subst 17357 17361 17358 17390 17391
subst 17357 17358 17228 17359 17392
= 16890 70
refl 803
law 17395
subst 17394 802 16905 17103 17396
subst 17354 17355 17228 17393 17397
refl 804
law 17399
subst 17353 803 17228 17398 17400
subst 17318 17319 17229 17352 17401
refl 805
law 17403
subst 17317 804 17229 17402 17404
subst 17226 17230 16898 17316 17405
refl 806
law 17407
subst 17225 805 16898 17406 17408
subst 16894 17207 17144 17224 17409
subst 16894 17144 16899 17206 17410
subst 16894 16899 808 17143 17411
gen 17412
gen 17413
gen 17414
mp 812 16889 17415
intro 17416
* 12214 5
* 13120 1
s 17419
= 17418 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
= 58 255
imp 17428 89
all 17429
spec 13890 208 2191
spec 475 1 2191
mp 475 17431 17432
spec 8366 127 8367
+ 208 5
= 17435 17
spec 817 5 2191
+ 6 17
= 17438 1
+ 51 13
+ 183 5
= 1 17441
= 17441 1
+ 6192 5
= 17444 1
+ 51 18
= 17446 371
refl 2363
law 17448
subst 17447 8 13 10880 17449
+ 6192 1
+ 51 25
= 17451 17452
spec 2365 5 2366
spec 17453 1 17454
subst 17445 2363 17440 17450 17455
= 17441 13
= 183 1
spec 5239 51 5240
= 1 6219
= 6219 1
= 6223 208
refl 3670
law 17463
subst 17462 3669 5 5740 17464
addS 5 0
law 17466
subst 17461 3670 6 17465 17467
refl 3665
law 17469
subst 17460 3665 6 17468 17470
subst 17458 3665 2238 17459 17471
refl 7
law 17473
subst 17457 6 2238 17472 17474
subst 17443 2362 17440 17456 17475
subst 17442 7 17440 17476 17474
+ 371 5
spec 2364 5 4331
= 17438 42
refl 17435
law 17481
subst 17480 208 371 3690 17482
subst 17439 17478 17440 17479 17483
subst 17439 17440 7 17477 17484
subst 17439 7 17 2191 17485
mp 17436 17437 17486
intro 17487
mp 819 17434 17488
mp 2985 17489 2191
mp 1401 17433 17490
* 14032 5
s 16812
= 17492 17493
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
* 12214 1
* 12213 12213
* 12213 17502
s 17503
= 17501 17504
imp 17505 89
all 17506
= 371 12213
imp 17508 89
all 17509
imp 17510 89
spec 755 780 2191
= 371 261
imp 17513 89
all 17514
imp 17515 89
imp 692 17516
imp 9219 17517
spec 699 183 2191
spec 17518 255 17519
mp 9215 17520 14634
mp 8444 17521 2191
mp 17511 17512 17522
* 256 506
s 17524
* 17525 5
s 16797
= 17526 17527
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
* 253 14031
* 3290 17535
+ 17536 5
* 14032 17537
= 17538 17493
imp 17539 89
all 17540
imp 17541 89
* 276 12213
* 3796 17543
+ 17544 1
spec 17532 17545 2191
* 12214 17545
* 13120 17544
s 17548
= 17547 17549
spec 17540 17544 2191
= 17538 1
* 12214 17544
+ 17553 17501
* 14032 17536
+ 17555 17492
= 17556 1
+ 17553 17504
* 14031 14031
* 14031 17559
s 17560
+ 17555 17561
= 17562 1
* 889 17544
s 17564
+ 17553 17565
* 13033 17536
s 17567
+ 17555 17568
= 17569 1
+ 12214 889
* 17571 17544
s 17572
+ 14032 13033
* 17574 17536
s 17575
* 1 17536
s 17577
= 17576 17578
= 1 13148
= 13148 1
+ 276 183
* 17582 500
s 17583
+ 253 276
* 17585 391
s 17586
= 17587 1
+ 12213 889
s 17589
= 1 17574
+ 14032 1
+ 14031 1
s 17593
= 17592 17594
spec 11 12213 2191
spec 17595 889 17596
refl 17571
law 17598
subst 17591 17571 17590 17597 17599
= 17587 208
* 17585 1
+ 264 281
= 17602 17603
+ 256 5
* 17605 1
* 256 1
+ 17607 59
= 17606 17608
all 17609
spec 80 276 2191
spec 17610 183 17611
spec 17604 500 17612
refl 17584
law 17614
subst 17601 17583 17589 17613 17615
subst 17588 17590 17571 17600 17616
s 10051
= 13148 17618
+ 276 17
s 17620
= 1 17585
addS 276 17
law 17623
refl 17582
law 17625
subst 17622 17582 17621 17624 17626
= 256 208
+ 253 127
= 1 17629
refl 17620
law 17631
subst 17630 17620 142 2191 17632
refl 253
law 17634
subst 17628 142 17620 17633 17635
subst 15234 17621 17582 17627 17636
refl 13120
law 17638
subst 17619 253 17582 17637 17639
subst 17581 17584 17571 17617 17640
subst 17580 13120 17571 17641 17639
refl 17573
law 17643
subst 17579 17571 13120 17642 17644
+ 17553 17564
s 17646
+ 17555 17567
s 17648
= 17649 208
= 1 17575
* 17574 1
* 14032 1
* 13033 1
+ 17653 17654
= 17652 17655
+ 17525 5
* 17657 1
* 17525 1
+ 17659 59
= 17658 17660
all 17661
spec 80 12214 2191
spec 17662 889 17663
spec 17656 17544 17664
refl 17572
law 17666
subst 17651 17572 17646 17665 17667
refl 17647
law 17669
subst 17650 17646 17572 17668 17670
addS 17553 17564
law 17672
subst 17570 17647 17573 17671 17673
subst 17570 17573 17549 17645 17674
+ 17555 208
= 17562 17676
= 1 17567
= 17567 1
* 183 3796
* 500 17543
* 17680 17681
* 391 17535
* 1 17683
= 17684 17560
* 276 3290
= 1 17686
= 17686 1
* 276 9283
* 253 3281
= 17690 264
refl 17689
law 17692
subst 17691 9283 500 2191 17693
+ 17231 3831
+ 2841 17695
+ 5 17696
= 1 17690
= 17690 1
+ 5 2841
* 3982 17700
* 3984 15657
= 17702 1
+ 17700 17695
+ 15657 1
+ 17 16954
= 17705 17706
spec 14985 2841 14986
spec 17707 17695 17708
* 51 17700
* 127 17700
+ 17710 17711
* 51 15657
* 142 15657
+ 17713 17714
= 17715 1
+ 17700 17711
+ 15657 17714
= 17718 17705
= 17714 1
+ 3831 17231
spec 3838 17231 3839
* 127 2841
+ 163 17723
* 142 1570
+ 161 17725
= 17726 1
+ 3831 17723
+ 1565 17725
= 17729 3836
= 17725 1
* 5 757
* 17 1433
= 17733 70
refl 17732
law 17735
subst 17734 757 1570 8160 17736
* 3831 17
spec 8066 17 8072
* 163 17
* 161 127
= 17741 5181
refl 17740
law 17743
subst 17742 163 3831 3845 17744
= 1 17741
spec 8081 17 8087
subst 17746 17740 17723 17747 17744
subst 17731 17740 17738 17745 17748
subst 17731 17738 17732 17739 17749
subst 17731 17732 17231 17737 17750
refl 17728
law 17752
subst 17730 17723 17231 17751 17753
+ 1 17725
= 17726 17755
refl 17724
law 17757
subst 17756 163 3831 3845 17758
subst 17727 17728 17721 17754 17759
* 142 25
+ 161 1339
= 17761 17762
* 255 8
+ 1304 1306
= 17764 17765
all 17766
spec 74 127 2191
spec 17767 5 17768
spec 17763 2841 17769
subst 17720 17724 17721 17760 17770
subst 17720 17721 17695 17722 17771
refl 17717
law 17773
subst 17719 17711 17695 17772 17774
+ 1 17714
= 17715 17776
= 17713 1
* 51 2841
+ 372 17779
+ 3636 16393
= 17781 1
+ 5 17779
+ 17 16393
= 17784 25
spec 56 2841 2191
refl 17783
law 17787
subst 17785 17779 2841 17786 17788
+ 1 16393
= 17781 17790
refl 17780
law 17792
subst 17791 372 5 3998 17793
subst 17782 17783 17700 17789 17794
spec 16413 2841 16414
subst 17778 17780 17700 17795 17796
refl 17712
law 17798
subst 17777 17710 17700 17797 17799
subst 17716 17717 17704 17775 17800
spec 4005 17700 4006
subst 17703 17712 17704 17801 17802
subst 17703 17704 17697 17709 17803
* 3982 9283
* 3984 3281
= 17806 4003
= 3281 1
* 6192 5
* 3982 17
= 17810 1
+ 372 69
+ 3636 757
= 17813 1
+ 5 69
+ 17 757
= 17816 25
refl 17815
law 17818
subst 17817 69 2841 7440 17819
= 17813 17256
refl 17812
law 17822
subst 17821 372 5 3998 17823
subst 17814 17815 17700 17820 17824
= 16483 16486
spec 2242 17 2243
spec 17826 5 17827
subst 17811 17812 17700 17825 17828
= 3281 2844
refl 9283
law 17831
subst 17830 183 6192 6234 17832
subst 17808 17809 17700 17829 17833
refl 17805
law 17835
subst 17807 9283 17700 17834 17836
* 1 3281
= 17690 17838
subst 17839 276 3982 4035 17693
subst 17699 17805 17701 17837 17840
subst 17699 17701 17697 17804 17841
subst 17698 17689 17697 17842 17693
* 6192 3979
+ 17 1565
* 3982 17845
= 17846 1
+ 2841 17231
+ 3979 17848
+ 1570 17326
+ 17845 17850
= 17851 1
+ 3831 17848
+ 5 17853
+ 1565 17850
+ 17 17855
= 17856 25
= 17855 1
+ 2841 17721
+ 1565 17326
+ 1570 17860
= 17861 16954
refl 17859
law 17863
subst 17862 17721 17695 17722 17864
+ 1565 16954
+ 1570 3836
= 17866 17867
+ 1791 8
+ 1791 1
+ 5 17870
= 17869 17871
all 17872
spec 34 3831 2191
spec 17873 2841 17874
spec 17868 17231 17875
subst 17858 17859 17696 17865 17876
refl 17854
law 17878
subst 17857 17853 17696 17877 17879
+ 17845 1
+ 17 3836
= 17881 17882
spec 14985 3831 14986
spec 17883 17848 17884
subst 17852 17854 17697 17880 17885
* 51 3979
* 17 3979
+ 17887 17888
* 51 17845
* 127 17845
+ 17890 17891
= 17892 1
+ 3979 17888
+ 17845 17891
= 17895 17881
= 17891 1
+ 69 17362
* 127 1565
+ 757 17899
= 17900 1
+ 2841 17362
+ 1570 17899
= 17903 16954
= 17899 1
* 2841 127
spec 10175 127 10176
* 757 142
= 17908 3842
refl 17372
law 17910
subst 17909 69 2841 7440 17911
= 1 17908
spec 10185 127 10186
subst 17913 17372 17362 17914 17911
subst 17905 17372 17906 17912 17915
subst 17905 17906 17231 17907 17916
refl 17902
law 17918
subst 17904 17362 17231 17917 17919
+ 1 17899
= 17900 17921
refl 17898
law 17923
subst 17922 69 2841 7440 17924
subst 17901 17902 17848 17920 17925
* 127 25
+ 757 701
= 17927 17928
spec 15860 5 15861
spec 17929 3831 17930
subst 17897 17898 17848 17926 17931
refl 17894
law 17933
subst 17896 17888 17848 17932 17934
+ 1 17891
= 17892 17936
= 17890 1
+ 372 17044
* 51 1565
+ 3636 17940
= 17941 1
+ 5 17044
+ 17 17940
= 17944 25
spec 56 3831 2191
refl 17943
law 17947
subst 17945 17044 3831 17946 17948
+ 1 17940
= 17941 17950
refl 17939
law 17952
subst 17951 372 5 3998 17953
subst 17942 17943 3979 17949 17954
spec 16413 3831 16414
subst 17938 17939 3979 17955 17956
refl 17889
law 17958
subst 17937 17887 3979 17957 17959
subst 17893 17894 17849 17935 17960
spec 17826 3979 17827
subst 17847 17889 17849 17961 17962
subst 17847 17849 17697 17886 17963
* 6192 3796
* 3982 3290
= 17966 16483
refl 17965
law 17968
subst 17967 3796 3979 4039 17969
* 1 3290
= 17686 17971
refl 17680
law 17973
subst 17972 183 6192 6234 17974
subst 17688 17965 17844 17970 17975
subst 17688 17844 17697 17964 17976
subst 17688 17697 17689 17843 17977
subst 17688 17689 12213 17694 17978
subst 17687 17680 12213 17979 17974
* 14031 1
= 17981 17560
= 1 17683
= 17683 1
* 500 276
* 17985 12213
* 391 253
* 17987 14031
* 1 14031
= 17988 17989
spec 10052 276 10053
refl 17986
law 17992
subst 17990 17985 12213 17991 17993
= 1 17988
* 17987 1
* 391 264
= 17996 17997
spec 10080 276 10081
spec 17998 12213 17999
subst 17995 17986 17681 18000 17993
subst 17984 17986 17502 17994 18001
refl 17681
law 18003
subst 17983 17681 17502 18002 18004
refl 17503
law 18006
subst 17982 17502 17681 18005 18007
subst 17685 12213 17680 17980 18008
* 3290 1
* 13033 18010
* 17686 7325
= 18011 18012
* 13079 59
* 261 8626
= 18014 18015
all 18016
* 2637 59
* 572 70
= 18018 18019
all 18020
all 18021
spec 763 183 2191
spec 18022 500 18023
spec 18017 3796 18024
spec 18013 17543 18025
subst 17679 17682 17503 18009 18026
refl 17564
law 18028
subst 17678 17564 17503 18027 18029
refl 17558
law 18031
subst 17677 17503 17564 18030 18032
subst 17563 17566 17549 17675 18033
+ 17555 1
= 17556 18035
refl 17554
law 18037
subst 18036 17501 17504 2191 18038
subst 17557 17558 17549 18034 18039
+ 17536 1
* 14032 18041
+ 17555 17653
= 18042 18043
* 17525 8
+ 17526 17659
= 18045 18046
all 18047
spec 74 12214 2191
spec 18048 17544 18049
spec 18044 1 18050
subst 17552 17554 17549 18040 18051
mp 17550 17551 18052
intro 18053
mp 17542 17546 18054
intro 18055
mp 17534 2191 18056
intro 18057
gen 18058
mp 17507 17523 18059
intro 18060
dne 18061
mp 17500 2191 18062
intro 18063
gen 18064
mp 17430 17491 18065
intro 18066
dne 18067
mp 17427 2191 18068
intro 18069
gen 18070
mp 248 2191 18071
intro 18072
dne 18073
intro 18074
intro 18075
intro 18076
intro 18077
gen 18078
gen 18079
gen 18080
gen 18081
mp 801 17417 18082
intro 18083
* 1433 69
= 18085 1
* 127 83
* 127 69
* 142 18088
= 18089 1
* 127 15953
* 161 163
= 1 18092
spec 8081 70 8087
refl 759
law 18095
subst 18093 759 18091 18094 18096
= 18089 1339
= 18088 1
* 17 163
= 1 18100
= 18100 1
= 18100 70
refl 15953
law 18104
subst 18103 70 2844 7684 18105
subst 18102 17360 17227 17381 18106
subst 18101 15953 17227 18107 18105
* 17 64
= 17723 1
* 1 69
= 17732 59
refl 18111
law 18113
subst 18112 69 2841 7440 18114
* 2844 5
spec 8197 5 8198
* 70 5
= 17740 2844
refl 18118
law 18120
subst 18119 70 2844 7684 18121
= 1 17740
spec 8069 5 8208
subst 18123 18118 18109 18124 18121
subst 18110 18118 18116 18122 18125
subst 18110 18116 18111 18117 18126
subst 18110 18111 17227 18115 18127
= 18088 701
refl 83
law 18130
subst 18129 59 64 2847 18131
subst 18099 18109 17227 18128 18132
subst 18099 17227 15953 18108 18133
refl 18087
law 18135
subst 18098 83 15953 18134 18136
subst 18090 18091 759 18097 18137
spec 16329 59 16330
subst 18086 18087 759 18138 18139
gen 18140
gen 18141
gen 18142
gen 18143
mp 764 18084 18144
intro 18145
* 17 2057
s 18147
= 9286 18148
imp 18149 89
all 18150
imp 18151 89
s 59
* 6 18153
= 18154 750
spec 18150 18153 2191
s 64
* 208 18157
* 1 2615
s 18159
= 18158 18160
* 6 5
s 18162
* 404 18163
= 18164 1
+ 2615 18159
+ 2615 18166
+ 2615 18167
+ 1 18168
+ 1 18169
+ 1 18170
+ 51 18171
+ 51 18172
* 208 3237
s 18174
* 6 1917
s 18176
= 1 18177
= 18177 1
+ 18172 51
+ 748 749
+ 748 18181
+ 748 18182
+ 5 18183
+ 5 18184
+ 5 18185
+ 51 18186
+ 18187 51
= 18188 1
+ 18171 51
+ 51 18190
+ 18186 51
+ 51 18192
= 18193 371
= 18192 1
+ 51 18170
+ 1 18196
spec 6537 18170 6539
+ 18170 51
+ 1 18199
+ 18185 51
+ 5 18201
= 18202 8
= 18201 1
+ 51 18169
+ 1 18205
spec 6537 18169 6539
+ 18169 51
+ 1 18208
+ 18184 51
+ 5 18210
= 18211 8
= 18210 1
+ 51 18168
+ 1 18214
spec 6537 18168 6539
+ 18168 51
+ 1 18217
+ 18183 51
+ 5 18219
= 18220 8
= 18219 1
+ 51 18167
+ 2615 18223
+ 748 371
= 18225 4439
spec 4430 51 4431
spec 18226 18167 18227
+ 18167 51
+ 2615 18229
+ 18182 51
+ 748 18231
= 18232 1923
= 18231 1
+ 51 18166
+ 2615 18235
spec 18226 18166 18227
+ 18166 51
+ 2615 18238
+ 18181 51
+ 748 18240
= 18241 1923
= 18240 1
+ 51 18159
+ 2615 18244
spec 18226 18159 18227
+ 18159 51
+ 2615 18247
+ 749 51
+ 748 18249
= 18250 1923
+ 749 1
+ 1 749
= 18252 18253
spec 15 18159 2191
spec 18254 51 18255
refl 18248
law 18257
subst 18251 18247 18244 18256 18258
+ 18181 1
+ 748 18252
= 18260 18261
+ 2057 5
+ 18263 1
= 18264 4427
all 18265
spec 23 2615 2191
spec 18266 18159 18267
spec 18262 51 18268
subst 18243 18248 18245 18259 18269
subst 18243 18245 18235 18246 18270
refl 18239
law 18272
subst 18242 18238 18235 18271 18273
+ 18182 1
+ 748 18260
= 18275 18276
spec 18266 18166 18267
spec 18277 51 18278
subst 18234 18239 18236 18274 18279
subst 18234 18236 18223 18237 18280
refl 18230
law 18282
subst 18233 18229 18223 18281 18283
+ 18183 1
+ 748 18275
= 18285 18286
spec 18266 18167 18267
spec 18287 51 18288
subst 18222 18230 18224 18284 18289
subst 18222 18224 18214 18228 18290
refl 18218
law 18292
subst 18221 18217 18214 18291 18293
+ 18184 1
+ 5 18285
= 18295 18296
spec 22 18168 6549
spec 18297 51 18298
subst 18213 18218 18215 18294 18299
subst 18213 18215 18205 18216 18300
refl 18209
law 18302
subst 18212 18208 18205 18301 18303
+ 18185 1
+ 5 18295
= 18305 18306
spec 22 18169 6549
spec 18307 51 18308
subst 18204 18209 18206 18304 18309
subst 18204 18206 18196 18207 18310
refl 18200
law 18312
subst 18203 18199 18196 18311 18313
+ 18186 1
+ 5 18305
= 18315 18316
spec 22 18170 6549
spec 18317 51 18318
subst 18195 18200 18197 18314 18319
subst 18195 18197 18172 18198 18320
refl 18191
law 18322
subst 18194 18190 18172 18321 18323
+ 18187 1
+ 51 18315
= 18325 18326
spec 2365 18171 2366
spec 18327 51 18328
subst 18189 18191 18173 18324 18329
s 18172
= 1 18188
+ 18172 0
s 18333
+ 18187 0
s 18335
= 18336 208
add0 18172
law 18338
refl 18334
law 18340
subst 18337 18333 18172 18339 18341
addS 18172 0
law 18343
subst 18189 18334 18331 18342 18344
refl 18180
law 18346
subst 18332 18180 18331 18345 18347
= 18177 208
= 18176 1
* 371 4325
+ 5 748
+ 5 18352
+ 51 18353
* 2238 18354
= 18355 1
+ 1 18167
+ 4325 18357
+ 5 18182
+ 18354 18359
= 18360 1
+ 4324 18357
+ 51 18362
+ 18353 18359
+ 51 18364
= 18365 371
= 18364 1
+ 4323 18357
+ 1 18368
+ 18352 18359
+ 5 18370
= 18371 8
= 18370 1
+ 2615 18357
+ 1 18374
+ 748 18359
+ 5 18376
= 18377 8
spec 4426 18167 4432
refl 18375
law 18380
subst 18378 18374 18169 18379 18381
+ 18352 1
= 18383 4425
spec 22 2615 6549
spec 18384 18357 18385
subst 18373 18375 18170 18382 18386
refl 18369
law 18388
subst 18372 18368 18170 18387 18389
+ 18353 1
+ 5 18383
= 18391 18392
spec 22 4323 6549
spec 18393 18357 18394
subst 18367 18369 18171 18390 18395
refl 18363
law 18397
subst 18366 18362 18171 18396 18398
+ 18354 1
+ 51 18391
= 18400 18401
spec 2365 4324 2366
spec 18402 18357 18403
subst 18361 18363 18172 18399 18404
* 51 4325
* 1 4325
+ 18406 18407
* 51 18354
* 5 18354
+ 18409 18410
= 18411 1
+ 4325 18407
+ 18354 18410
= 18414 18400
= 18410 1
* 1 4324
+ 52 18417
* 5 18353
+ 4344 18419
= 18420 1
+ 1 18417
+ 5 18419
= 18423 8
= 18419 1
* 1 4323
+ 2615 18426
* 5 18352
+ 748 18428
= 18429 1923
* 5 8
+ 748 59
= 18431 18432
spec 73 1 4355
spec 18433 2615 18434
refl 18427
law 18436
subst 18430 18426 18166 18435 18437
spec 18433 4323 18434
subst 18425 18427 18167 18438 18439
refl 18422
law 18441
subst 18424 18417 18167 18440 18442
+ 1 18419
= 18420 18444
refl 18418
law 18446
subst 18445 52 1 4348 18447
subst 18421 18422 18357 18443 18448
spec 4354 4324 4356
subst 18416 18418 18357 18449 18450
refl 18413
law 18452
subst 18415 18407 18357 18451 18453
+ 1 18410
= 18411 18455
= 18409 1
* 51 4324
+ 1903 18458
* 51 18353
+ 1903 18460
= 18461 1
+ 51 18458
+ 51 18460
= 18464 371
= 18460 1
* 51 4323
+ 55 18467
* 51 18352
+ 372 18469
= 18470 1
+ 1 18467
+ 5 18469
= 18473 8
= 18469 1
* 51 2615
+ 55 18476
* 51 748
+ 372 18478
= 18479 1
+ 1 18476
+ 5 18478
= 18482 8
spec 56 2615 2191
refl 18481
law 18485
subst 18483 18476 2615 18484 18486
+ 1 18478
= 18479 18488
refl 18477
law 18490
subst 18489 55 1 2227 18491
subst 18480 18481 4323 18487 18492
spec 2395 1 2396
spec 2394 2615 18494
subst 18475 18477 4323 18493 18495
refl 18472
law 18497
subst 18474 18467 4323 18496 18498
+ 1 18469
= 18470 18500
refl 18468
law 18502
subst 18501 55 1 2227 18503
subst 18471 18472 4324 18499 18504
spec 2394 4323 18494
subst 18466 18468 4324 18505 18506
refl 18463
law 18508
subst 18465 18458 4324 18507 18509
+ 1 18460
= 18461 18511
refl 18459
law 18513
subst 18512 1903 51 2379 18514
subst 18462 18463 4325 18510 18515
spec 2391 4324 2397
subst 18457 18459 4325 18516 18517
refl 18408
law 18519
subst 18456 18406 4325 18518 18520
subst 18412 18413 18358 18454 18521
spec 2241 4325 4384
subst 18356 18408 18358 18522 18523
subst 18356 18358 18172 18405 18524
* 371 3237
* 2238 1917
= 18527 2239
refl 18526
law 18529
subst 18528 3237 4325 4400 18530
* 1 1917
= 18176 18532
refl 18174
law 18534
subst 18533 208 371 3690 18535
subst 18350 18526 18351 18531 18536
subst 18350 18351 18172 18525 18537
refl 18175
law 18539
subst 18349 18174 18172 18538 18540
subst 18179 18331 18180 18348 18541
subst 18179 18180 18173 18330 18542
subst 18178 18175 18173 18543 18540
+ 51 4323
* 2360 18545
+ 51 2238
+ 51 18352
* 18547 18548
= 18549 1
+ 1 18357
+ 51 18551
+ 18545 18552
+ 5 18359
+ 51 18554
+ 18548 18555
= 18556 1
+ 4323 18552
+ 51 18558
+ 18352 18555
+ 51 18560
= 18561 371
= 18560 1
+ 2615 18552
+ 1 18564
+ 748 18555
+ 5 18566
= 18567 8
= 18566 1
+ 2615 18551
+ 51 18570
+ 748 18554
+ 51 18572
= 18573 371
= 18572 1
spec 4426 18357 4432
subst 18575 18375 18170 18382 18576
refl 18571
law 18578
subst 18574 18570 18170 18577 18579
spec 18226 18551 18227
subst 18569 18571 18196 18580 18581
refl 18565
law 18583
subst 18568 18564 18196 18582 18584
spec 18384 18552 18385
subst 18563 18565 18197 18585 18586
subst 18563 18197 18172 18198 18587
refl 18559
law 18589
subst 18562 18558 18172 18588 18590
+ 18548 1
+ 51 18383
= 18592 18593
spec 2365 4323 2366
spec 18594 18552 18595
subst 18557 18559 18173 18591 18596
* 51 18545
* 371 18545
+ 18598 18599
* 51 18548
* 2238 18548
+ 18601 18602
= 18603 1
+ 18545 18599
+ 18548 18602
= 18606 18592
= 18602 1
+ 1 18166
+ 18545 18609
+ 5 18181
+ 18548 18611
= 18612 1
+ 4323 18609
+ 51 18614
+ 18352 18611
+ 51 18616
= 18617 371
= 18616 1
+ 2615 18609
+ 1 18620
+ 748 18611
+ 5 18622
= 18623 8
spec 4426 18166 4432
refl 18621
law 18626
subst 18624 18620 18357 18625 18627
spec 18384 18609 18385
subst 18619 18621 18551 18628 18629
refl 18615
law 18631
subst 18618 18614 18551 18630 18632
spec 18594 18609 18595
subst 18613 18615 18552 18633 18634
* 1 18545
+ 18598 18636
* 5 18548
+ 18601 18638
= 18639 1
+ 18545 18636
+ 18548 18638
= 18642 18592
= 18638 1
+ 52 18426
+ 4344 18428
= 18646 1
+ 1 18426
+ 5 18428
= 18649 8
refl 18648
law 18651
subst 18650 18426 18166 18435 18652
+ 1 18428
= 18646 18654
refl 18645
law 18656
subst 18655 52 1 4348 18657
subst 18647 18648 18609 18653 18658
spec 4354 4323 4356
subst 18644 18645 18609 18659 18660
refl 18641
law 18662
subst 18643 18636 18609 18661 18663
+ 1 18638
= 18639 18665
= 18601 1
+ 1903 18467
+ 1903 18469
= 18669 1
+ 51 18467
+ 51 18469
= 18672 371
refl 18671
law 18674
subst 18673 18467 4323 18496 18675
= 18669 18500
refl 18668
law 18678
subst 18677 1903 51 2379 18679
subst 18670 18671 18545 18676 18680
spec 2391 4323 2397
subst 18667 18668 18545 18681 18682
refl 18637
law 18684
subst 18666 18598 18545 18683 18685
subst 18640 18641 18610 18664 18686
spec 2241 18545 4384
subst 18608 18637 18610 18687 18688
subst 18608 18610 18552 18635 18689
refl 18605
law 18691
subst 18607 18599 18552 18690 18692
+ 1 18602
= 18603 18694
refl 18600
law 18696
subst 18695 18598 18545 18683 18697
subst 18604 18605 18553 18693 18698
* 18547 1
+ 55 2239
= 18700 18701
spec 2242 371 2243
spec 18702 18545 18703
subst 18550 18600 18553 18699 18704
subst 18550 18553 18173 18597 18705
* 208 1
s 18707
* 2360 18708
* 18547 18163
= 18710 18700
= 18163 1
+ 4323 51
+ 18352 51
= 18714 1
+ 1 4402
spec 6537 2615 6539
+ 1 4447
+ 5 4449
= 18719 8
refl 18718
law 18721
subst 18720 4447 4402 4448 18722
spec 18384 51 18385
subst 18715 18718 18716 18723 18724
subst 18715 18716 18545 18717 18725
s 4323
= 1 18714
+ 4323 0
s 18729
+ 18352 0
s 18731
= 18732 208
add0 4323
law 18734
refl 18730
law 18736
subst 18733 18729 4323 18735 18737
addS 4323 0
law 18739
subst 18715 18730 18727 18738 18740
refl 18713
law 18742
subst 18728 18713 18727 18741 18743
= 18163 208
= 18162 1
* 371 1
* 2238 5
= 18748 1
+ 55 2615
+ 372 748
= 18751 4346
refl 18750
law 18753
subst 18752 55 1 2227 18754
spec 2241 1 4384
subst 18749 18750 4323 18755 18756
= 18162 64
refl 18707
law 18759
subst 18758 208 371 3690 18760
subst 18746 18747 4323 18757 18761
refl 18708
law 18763
subst 18745 18707 4323 18762 18764
subst 18712 18727 18713 18744 18765
subst 18712 18713 18545 18726 18766
refl 18709
law 18768
subst 18711 18708 18545 18767 18769
* 1 18163
= 18164 18771
s 208
= 404 1
+ 371 51
+ 2238 51
= 18776 1
+ 51 2440
+ 51 3665
= 18779 371
refl 18778
law 18781
subst 18780 2440 371 3664 18782
spec 2364 51 4331
subst 18777 18778 2360 18783 18784
s 371
= 1 18776
+ 371 0
s 18788
+ 2238 0
s 18790
= 18791 208
add0 371
law 18793
refl 18789
law 18795
subst 18792 18788 371 18794 18796
addS 371 0
law 18798
subst 18777 18789 18786 18797 18799
refl 18775
law 18801
subst 18787 18775 18786 18800 18802
= 404 208
refl 18773
law 18805
subst 18804 208 371 3690 18806
subst 18774 18786 18775 18803 18807
subst 18774 18775 2360 18785 18808
* 18773 18708
refl 18810
law 18811
subst 18772 18773 2360 18809 18812
subst 18165 18709 18546 18770 18813
subst 18165 18546 18173 18706 18814
subst 18165 18173 18175 18544 18815
subst 18161 208 5 11382 18816
mp 18155 18156 18817
intro 18818
mp 18152 2191 18819
intro 18820
gen 18821
mp 211 11375 18822
intro 18823
dne 18824
intro 18825
gen 18826
mp 756 18146 18827
intro 18828
spec 213 1 2191
mp 207 18830 9541
intro 18831
gen 18832
mp 747 18829 18833
intro 18834
imp 4254 731
imp 692 18836
all 18837
imp 18838 735
imp 18839 89
imp 18840 89
imp 692 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 743 18846
all 18847
imp 1189 731
imp 692 18849
all 18850
imp 18851 215
imp 18852 89
imp 18853 89
imp 692 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
ind 743
= 59 183
imp 18861 89
all 18862
imp 18863 89
imp 1189 18864
imp 692 18865
all 18866
imp 117 89
imp 18867 18868
imp 18869 89
imp 18870 89
imp 475 18871
imp 18872 89
spec 18857 208 2191
mp 475 2191 17432
= 371 0
imp 18876 89
all 18877
imp 18878 89
spec 196 0 2191
spec 2867 1 2868
spec 2866 0 18881
mp 692 18882 2191
mp 1189 18883 2191
mp 18879 18880 18884
intro 18885
dne 18886
intro 18887
intro 18888
gen 18889
mp 18867 2191 18890
mp 117 18891 14398
intro 18892
mp 18870 18875 18893
intro 18894
mp 18873 18874 18895
intro 18896
mp 18859 18860 18897
= 8 253
imp 18899 89
all 18900
imp 18901 89
imp 18902 731
imp 692 18903
all 18904
imp 18905 3023
imp 18906 89
imp 18907 89
imp 692 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
* 5 183
= 371 18914
imp 18915 89
all 18916
imp 18917 89
* 17 276
= 59 18919
imp 18920 89
all 18921
imp 18922 89
imp 4254 18923
imp 692 18924
all 18925
= 128 18914
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 18926 18931
imp 18932 89
imp 18933 89
imp 18918 18934
imp 18935 89
spec 18911 4394 2191
spec 699 1 2191
spec 698 6 18938
mp 692 18939 2191
spec 475 5 2191
mp 9560 18940 18941
mp 18918 2191 18942
= 1 183
imp 18944 89
spec 7587 183 7589
imp 772 399
imp 692 18947
spec 18948 1 2191
mp 692 18949 2191
spec 714 17 8359
spec 224 183 3352
mp 4254 18952 2191
mp 18945 18953 2191
mp 293 18951 18954
mp 727 18950 18955
mp 731 18946 18956
mp 18923 2191 18957
intro 18958
= 64 18914
spec 18921 5 2191
= 2844 18919
subst 1153 1 183 2191 2894
* 1 276
= 281 18964
spec 66 183 2191
spec 18965 5 18966
subst 18962 183 1 18963 18967
mp 18960 18961 18968
intro 18969
mp 18923 2191 18970
intro 18971
mp 18945 18959 18972
intro 18973
dne 18974
intro 18975
intro 18976
gen 18977
mp 18926 2191 18978
= 8 18914
imp 18980 89
all 18981
imp 18982 89
spec 3437 1 3438
spec 14558 4394 18984
mp 136 18985 2191
spec 722 1 2191
spec 721 6 18987
mp 9560 18988 18941
mp 18983 18986 18989
mp 18930 18979 18990
intro 18991
mp 18933 18943 18992
intro 18993
mp 18936 18937 18994
intro 18995
intro 18996
mp 136 2191 2191
intro 18998
intro 18999
mp 736 2191 19000
intro 19001
dne 19002
mp 136 18997 19003
intro 19004
mp 734 2191 2191
intro 19006
intro 19007
mp 736 2191 19008
intro 19009
dne 19010
mp 734 19005 19011
intro 19012
mp 737 2191 2191
intro 19014
intro 19015
mp 739 2191 19016
intro 19017
dne 19018
mp 737 19013 19019
intro 19020
mp 739 2191 13739
intro 19022
dne 19023
mp 692 19021 19024
intro 19025
mp 740 19026 2191
mp 18913 2191 19027
intro 19028
gen 19029
mp 742 2191 19030
intro 19031
dne 19032
intro 19033
gen 19034
mp 18848 18898 19035
gen 19036
mp 745 18835 19037
intro 19038
+ 7602 1
= 19040 69
imp 19041 89
all 19042
imp 19043 89
= 25 7602
imp 19045 89
all 19046
imp 19047 89
= 128 15850
imp 19049 89
all 19050
imp 19051 89
+ 15850 1
= 19053 5
imp 19054 89
all 19055
imp 19056 89
imp 19057 136
imp 19052 19058
spec 14559 4344 14560
spec 19059 59 19060
= 5 4344
imp 1449 136
spec 125 5 2191
spec 19063 4344 19064
= 1 7602
refl 4344
law 19067
subst 19066 4344 5 2896 19068
mp 19062 19065 19069
mp 19048 19061 19070
= 19053 163
imp 19072 89
all 19073
imp 19074 89
imp 692 19075
imp 3091 19076
= 162 1337
imp 19078 89
all 19079
imp 19080 89
imp 123 19081
imp 3095 19082
all 19083
spec 3017 5 3018
spec 19084 51 19085
spec 19077 1 19086
mp 2981 19087 3029
mp 692 19088 2191
mp 19044 19071 19089
intro 19090
gen 19091
gen 19092
mp 723 19039 19093
intro 19094
+ 6219 1
= 19096 3665
imp 19097 89
all 19098
imp 19099 89
= 6267 18
imp 19101 89
all 19102
imp 19103 89
imp 19104 14556
all 19105
spec 181 5 2191
spec 19106 1 19107
spec 179 51 19108
= 184 3665
imp 19110 89
all 19111
imp 19112 89
= 19096 183
imp 19114 89
all 19115
imp 19116 89
+ 4011 1
= 19118 276
imp 19119 89
all 19120
imp 19121 89
= 19118 5
imp 19123 89
all 19124
imp 19125 89
imp 2531 19126
imp 19122 19127
+ 4016 1
= 19129 17
imp 19130 89
all 19131
imp 19132 89
= 19129 5
imp 19134 89
all 19135
imp 19136 89
imp 123 19137
imp 19133 19138
all 19139
spec 140 3665 2191
spec 19140 6 19141
spec 19128 2440 19142
= 3665 6
imp 17461 19126
spec 125 3665 2191
spec 19145 6 19146
refl 6
law 19148
subst 18944 6 2238 17472 19149
subst 17461 2238 6 19150 17459
mp 19144 19147 19151
mp 19117 19143 19152
= 7 3665
imp 19154 89
all 19155
imp 19156 89
spec 2768 2440 2773
mp 188 19158 2191
= 208 2440
spec 3658 2440 3659
subst 3666 2440 371 3664 3681
subst 3657 371 2440 19162 3690
mp 19160 19161 19163
mp 19157 19159 19164
mp 19113 19153 19165
mp 19100 19109 19166
intro 19167
gen 19168
gen 19169
mp 716 19095 19170
intro 19171
= 1339 757
imp 19173 89
all 19174
imp 19175 89
* 127 64
= 19177 69
spec 19174 64 2191
* 142 2841
= 19180 1
* 701 5
* 1337 17
= 19183 2844
refl 19182
law 19185
subst 19184 701 17 2191 19186
= 1 19183
spec 8180 5 8181
subst 19188 19182 19177 19189 19186
subst 19181 19182 69 19187 19190
mp 19178 19179 19191
intro 19192
mp 19176 2191 19193
intro 19194
gen 19195
mp 704 2191 19196
intro 19197
dne 19198
intro 19199
gen 19200
gen 19201
gen 19202
mp 713 19172 19203
intro 19204
+ 1903 1
= 19206 69
imp 19207 89
all 19208
imp 19209 89
= 19206 5
imp 19211 89
all 19212
imp 19213 89
imp 19214 692
imp 1907 19215
spec 2867 1903 2868
spec 19216 59 19217
= 51 1903
imp 2823 692
spec 125 51 2191
spec 19220 1903 19221
mp 19219 19222 4514
mp 1907 19218 19223
= 19206 163
imp 19225 89
all 19226
imp 19227 89
imp 692 19228
imp 874 19229
= 14614 1337
imp 19231 89
all 19232
imp 19233 89
imp 123 19234
imp 768 19235
all 19236
spec 14629 5 14630
spec 19237 51 19238
spec 19230 1 19239
mp 688 19240 2191
mp 692 19241 2191
mp 19210 19224 19242
intro 19243
intro 19244
gen 19245
gen 19246
mp 700 19205 19247
intro 19248
= 0 379
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 377 19254
imp 19255 89
= 0 414
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 412 19261
imp 19262 89
imp 7490 19263
imp 7490 89
= 0 428
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 427 19270
imp 19271 89
imp 19265 19272
imp 19273 89
imp 19264 19274
imp 19275 89
imp 13801 19276
imp 390 19277
all 19278
all 19279
imp 19256 89
imp 19280 19281
imp 19282 89
imp 19283 89
imp 19256 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
spec 681 0 2191
* 51 0
s 19291
= 371 19292
imp 19293 89
all 19294
imp 19295 89
* 1 19292
+ 19297 0
= 0 19298
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 19296 19303
imp 19304 89
* 183 0
s 19306
= 7 19307
imp 19308 89
all 19309
imp 19310 89
* 1 19307
+ 19312 5
= 0 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19311 19318
imp 19319 89
* 406 0
s 19321
= 405 19322
imp 19323 89
all 19324
imp 19325 89
* 1 19322
+ 19327 6
= 0 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19326 19333
imp 19334 89
imp 1072 19335
= 7 19322
imp 19337 89
all 19338
imp 19339 89
+ 19327 5
= 0 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 19340 19346
imp 19347 89
imp 1073 19348
imp 19349 89
imp 19336 19350
imp 19351 89
imp 19320 19352
imp 390 19353
all 19354
all 19355
imp 19305 89
imp 19356 19357
imp 19358 89
imp 19359 89
imp 19305 19360
imp 19361 89
spec 19287 0 2191
= 2250 19292
spec 19294 0 2191
= 1 19292
= 19292 208
mul0 51
law 19368
refl 19292
law 19370
subst 19367 19291 0 19369 19371
subst 19366 19292 51 19372 19371
subst 4510 51 19292 19373 2254
mp 19364 19365 19374
intro 19375
mp 19296 2191 19376
* 0 19292
+ 19378 0
= 0 19379
spec 19300 0 2191
= 1 19379
= 19379 1
= 19379 2338
= 19378 1
* 0 51
spec 49 51 2191
= 19378 48
refl 19378
law 19389
subst 19388 19292 51 19372 19390
subst 19385 19386 0 19387 19391
refl 19379
law 19393
subst 19384 19378 0 19392 19394
subst 19383 4495 0 4497 19395
subst 19382 19379 0 19396 19394
mp 19380 19381 19397
intro 19398
mp 19302 19377 19399
intro 19400
mp 19305 2191 19401
mp 19356 2191 13824
mp 19305 19403 19401
intro 19404
mp 19359 19402 19405
intro 19406
mp 19362 19363 19407
intro 19408
mp 19289 19290 19409
intro 19410
gen 19411
mp 684 19249 19412
intro 19413
imp 1150 119
imp 6981 19415
all 19416
all 19417
imp 653 19418
all 19419
imp 5108 5644
imp 19421 89
imp 19422 89
imp 386 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 5119 119
imp 19431 19432
all 19433
all 19434
ind 653
imp 5626 206
spec 470 17 2191
spec 19437 1 19438
mp 5119 19439 2191
subst 1153 1 0 19440 2894
spec 19437 5 19438
mp 19431 19442 2191
subst 1449 0 1 19441 19443
intro 19444
intro 19445
gen 19446
gen 19447
mp 19435 19436 19448
= 17 208
imp 7011 19450
imp 7013 1449
imp 19452 89
imp 19451 19453
imp 19454 89
imp 19455 89
imp 7360 19456
imp 19457 89
imp 19458 89
all 19459
= 444 6014
imp 19461 89
all 19462
imp 19463 89
+ 6019 127
= 17 19465
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
imp 19464 19470
imp 19471 89
imp 19472 89
imp 7022 19473
imp 19474 89
imp 19475 89
imp 386 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 7049 209
imp 7051 119
imp 19486 89
imp 19485 19487
imp 19488 89
imp 19489 89
imp 19484 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 7009 19495
imp 7088 209
imp 7090 119
imp 19498 89
imp 19497 19499
imp 19500 89
imp 19501 89
imp 11649 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 11711 19507
all 19508
spec 624 127 2191
spec 19509 17 19510
spec 19496 5 19511
mp 6981 19512 2191
imp 7049 19450
imp 7051 1449
imp 19515 89
imp 19514 19516
imp 19517 89
imp 19518 89
imp 19484 19519
imp 19520 89
imp 19521 89
all 19522
imp 12253 6009
all 19524
all 19525
* 5849 5
s 19527
= 444 19528
imp 19529 89
all 19530
imp 19531 89
* 1 19528
+ 19533 127
= 17 19534
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 19532 19539
imp 19540 89
imp 19541 89
imp 19526 19542
imp 19543 89
imp 19544 89
imp 386 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 11995 209
imp 11997 119
imp 19555 89
imp 19554 19556
imp 19557 89
imp 19558 89
imp 19553 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 7047 19564
imp 6104 587
imp 19566 89
imp 19567 89
imp 386 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 6131 209
imp 6133 119
imp 19578 89
imp 19577 19579
imp 19580 89
imp 19581 89
imp 19576 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 6419 19587
all 19588
spec 624 142 2191
spec 19589 127 19590
spec 19565 5 19591
mp 11609 19592 2191
= 127 17
mp 19515 2191 2191
intro 19595
intro 19596
mp 19517 2191 19597
intro 19598
dne 19599
mp 7051 19600 2191
subst 1217 17 1 19601 2876
= 2554 19528
imp 19603 89
all 19604
imp 19605 89
+ 19533 255
= 17 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 19606 19612
imp 19613 89
imp 19614 89
imp 19526 19615
imp 19616 89
imp 19617 89
imp 386 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19553 1449
imp 19626 19627
= 184 4630
imp 19629 89
all 19630
imp 19631 89
imp 19632 6101
all 19633
all 19634
* 6040 5
s 19636
= 254 19637
imp 19638 89
all 19639
imp 19640 89
* 1 19637
+ 19642 142
= 17 19643
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19641 19648
imp 19649 89
imp 19650 89
imp 19635 19651
imp 19652 89
imp 19653 89
imp 386 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
= 444 19637
imp 19663 89
all 19664
imp 19665 89
+ 19642 127
= 17 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 19674 89
imp 19635 19675
imp 19676 89
imp 19677 89
imp 386 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19686 119
imp 19662 19687
all 19688
spec 19689 5 2191
spec 19628 1 19690
mp 7033 19691 2191
mp 19484 19692 2191
subst 1449 1 17 19602 19693
= 127 6
imp 7049 19695
imp 7051 1448
imp 19697 89
imp 19696 19698
mp 19697 2191 2191
intro 19700
intro 19701
mp 19699 2191 19702
intro 19703
dne 19704
mp 7051 19705 2191
subst 11018 5 17 19694 19706
mp 19594 2191 19707
intro 19708
mp 19514 2191 2191
intro 19710
intro 19711
mp 19517 2191 19712
intro 19713
dne 19714
mp 7049 19715 2191
subst 1217 17 208 19716 2876
= 183 208
subst 19718 5 1 19693 19149
subst 17458 208 17 19717 19719
mp 19696 2191 2191
intro 19721
intro 19722
mp 19699 2191 19723
intro 19724
dne 19725
mp 7049 19726 2191
subst 11018 6 17 19720 19727
mp 19594 2191 19728
intro 19729
mp 7051 19709 19730
intro 19731
dne 19732
intro 19733
mp 19518 2191 2191
intro 19735
intro 19736
mp 19520 2191 19737
intro 19738
dne 19739
mp 19518 19734 19740
intro 19741
mp 19484 2191 2191
intro 19743
intro 19744
mp 19520 2191 19745
intro 19746
dne 19747
mp 19484 19742 19748
intro 19749
mp 19521 19750 2191
mp 19594 2191 19751
intro 19752
gen 19753
mp 19523 19593 19754
intro 19755
dne 19756
intro 19757
mp 19455 2191 2191
intro 19759
intro 19760
mp 19457 2191 19761
intro 19762
dne 19763
mp 19455 19758 19764
intro 19765
mp 7360 2191 2191
intro 19767
intro 19768
mp 19457 2191 19769
intro 19770
dne 19771
mp 7360 19766 19772
intro 19773
mp 19458 19774 2191
mp 37 2191 19775
intro 19776
gen 19777
mp 19460 19513 19778
intro 19779
dne 19780
intro 19781
intro 19782
gen 19783
gen 19784
intro 19785
gen 19786
mp 19420 19449 19787
gen 19788
mp 655 19414 19789
intro 19790
imp 19460 89
= 127 208
imp 7049 19793
imp 7051 9006
imp 19795 89
imp 19794 19796
imp 19797 89
imp 19798 89
imp 19484 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
s 2637
= 7 19805
imp 19806 89
all 19807
imp 19808 89
* 1 19805
+ 19810 5
= 127 19811
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
imp 19809 19816
imp 19817 89
imp 19818 89
all 19819
imp 12027 89
all 19821
imp 19822 89
all 19823
spec 498 5 2191
spec 19824 1 19825
spec 496 127 19826
imp 11995 8025
imp 11997 11018
imp 19829 89
imp 19828 19830
imp 19831 89
imp 19832 89
imp 19553 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
spec 19836 1 2191
= 142 379
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 377 19844
imp 19845 89
= 500 315
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 313 19851
imp 19852 89
= 500 414
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 412 19858
imp 19859 89
imp 4786 19860
= 500 428
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 427 19866
imp 19867 89
imp 4788 19868
imp 19869 89
imp 19861 19870
imp 19871 89
imp 19853 19872
imp 4905 19873
all 19874
all 19875
= 184 4910
imp 19877 89
all 19878
imp 19879 89
+ 4915 17
= 142 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
imp 19880 19886
imp 19887 89
imp 19888 89
imp 19876 19889
imp 19890 89
imp 19891 89
imp 19846 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
spec 19482 17 2191
= 371 3637
imp 19899 89
all 19900
imp 19901 89
+ 12109 0
= 127 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19902 19908
imp 19909 89
* 406 142
s 19911
= 405 19912
imp 19913 89
all 19914
imp 19915 89
* 1 19912
+ 19917 6
= 255 19918
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
imp 19916 19923
imp 19924 89
imp 561 19925
= 7 19912
imp 19927 89
all 19928
imp 19929 89
+ 19917 5
= 255 19931
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 19930 19936
imp 19937 89
imp 563 19938
imp 19939 89
imp 19926 19940
imp 19941 89
imp 1045 19942
imp 554 19943
all 19944
all 19945
imp 19946 19819
imp 19947 89
imp 19948 89
imp 19910 19949
imp 19950 89
spec 19895 5 2191
mp 19910 2191 2191
= 444 5849
imp 19954 89
all 19955
imp 19956 89
imp 4784 607
all 19958
* 1079 255
s 19960
= 405 19961
imp 19962 89
all 19963
imp 19964 89
* 1 19961
+ 19966 6
= 500 19967
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
imp 19965 19972
imp 19973 89
imp 19959 19974
imp 19959 89
= 7 19961
imp 19977 89
all 19978
imp 19979 89
+ 19966 5
= 500 19981
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 19980 19986
imp 19987 89
imp 19976 19988
imp 19989 89
imp 19975 19990
imp 19991 89
imp 13118 19992
imp 19957 19993
* 406 500
s 19995
= 405 19996
imp 19997 89
all 19998
imp 19999 89
* 1 19996
+ 20001 6
= 391 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20000 20007
imp 20008 89
imp 5377 20009
= 7 19996
imp 20011 89
all 20012
imp 20013 89
+ 20001 5
= 391 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20014 20020
imp 20021 89
imp 5379 20022
imp 20023 89
imp 20010 20024
imp 20025 89
imp 903 20026
imp 6044 20027
all 20028
spec 20029 5 2191
spec 19994 1 20030
= 10645 1115
imp 20032 89
all 20033
imp 20034 89
imp 13352 2531
imp 9061 20036
spec 2771 500 2772
spec 20037 501 20038
mp 554 20039 2191
spec 117 500 2191
mp 20035 20040 20041
mp 1119 20031 20042
mp 1045 20043 2191
intro 20044
intro 20045
gen 20046
gen 20047
mp 19946 2191 20048
mp 19818 20049 2191
intro 20050
mp 19948 19953 20051
intro 20052
mp 19951 19952 20053
intro 20054
mp 19897 19898 20055
intro 20056
mp 19484 2191 20057
* 1123 17
s 20059
= 405 20060
imp 20061 89
all 20062
imp 20063 89
* 1 20060
+ 20065 6
= 127 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20064 20071
imp 20072 89
= 254 20060
imp 20074 89
all 20075
imp 20076 89
+ 20065 142
= 127 20078
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 20077 20083
imp 20084 89
* 5954 127
s 20086
= 2554 20087
imp 20088 89
all 20089
imp 20090 89
* 1 20087
+ 20092 255
= 142 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20091 20098
imp 20099 89
= 7 20087
imp 20101 89
all 20102
imp 20103 89
+ 20092 5
= 142 20105
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 20104 20110
imp 20111 89
imp 20112 11018
imp 20100 20113
* 6048 142
s 20115
= 184 20116
imp 20117 89
all 20118
imp 20119 89
* 1 20116
+ 20121 17
= 255 20122
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
imp 20120 20127
imp 20128 89
= 7 20116
imp 20130 89
all 20131
imp 20132 89
+ 20121 5
= 255 20134
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
imp 20133 20139
imp 20140 89
imp 20141 119
imp 20129 20142
all 20143
imp 13118 119
imp 13106 20145
all 20146
all 20147
= 391 344
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 342 20153
imp 20154 89
= 391 356
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
imp 355 20160
imp 20161 89
imp 20162 119
imp 20155 20163
all 20164
all 20165
all 20166
spec 369 17 2191
spec 20167 5 20168
spec 20148 253 20169
spec 20144 127 20170
spec 20114 208 20171
mp 20085 20172 2191
imp 7049 20073
= 7 20060
imp 20175 89
all 20176
imp 20177 89
+ 20065 5
= 127 20179
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 20178 20184
imp 20185 89
imp 7051 20186
imp 20187 89
imp 20174 20188
= 2554 256
imp 20190 89
all 20191
imp 20192 89
= 2571 501
imp 20194 89
all 20195
imp 20196 89
* 501 127
s 20198
= 7 20199
imp 20200 89
all 20201
imp 20202 89
* 1 20199
+ 20204 5
= 142 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20203 20210
imp 20211 89
= 405 20087
imp 20213 89
all 20214
imp 20215 89
+ 20092 6
= 142 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20216 20222
imp 20223 89
imp 11995 20224
imp 11997 20112
imp 20226 89
imp 20225 20227
imp 20228 89
imp 20212 20229
imp 20197 20230
imp 1119 19943
all 20232
spec 20233 142 2191
spec 20231 1 20234
spec 107 253 2191
mp 20193 20235 20236
mp 19818 20237 2191
mp 20174 2191 2191
intro 20239
intro 20240
mp 20189 20238 20241
intro 20242
dne 20243
mp 7049 20244 2191
mp 20073 20173 20245
intro 20246
mp 19794 2191 20247
spec 20114 1 20171
mp 20085 20249 2191
mp 20187 2191 2191
intro 20251
intro 20252
mp 20189 20238 20253
intro 20254
dne 20255
mp 7051 20256 2191
mp 20186 20250 20257
intro 20258
mp 19795 20248 20259
intro 20260
mp 19798 20058 20261
intro 20262
mp 19801 19839 20263
intro 20264
mp 19838 2191 20265
intro 20266
gen 20267
mp 19820 19827 20268
intro 20269
dne 20270
intro 20271
mp 538 2191 2191
intro 20273
intro 20274
mp 540 2191 20275
intro 20276
dne 20277
mp 538 20272 20278
intro 20279
mp 522 2191 2191
intro 20281
intro 20282
mp 540 2191 20283
intro 20284
dne 20285
mp 522 20280 20286
intro 20287
mp 541 2191 2191
intro 20289
intro 20290
mp 543 2191 20291
intro 20292
dne 20293
mp 541 20288 20294
intro 20295
mp 543 2191 12852
intro 20297
dne 20298
mp 386 20296 20299
intro 20300
mp 544 20301 2191
mp 19804 2191 20302
intro 20303
gen 20304
mp 546 2191 20305
intro 20306
dne 20307
mp 19792 2191 20308
intro 20309
gen 20310
mp 549 2191 20311
intro 20312
dne 20313
intro 20314
gen 20315
gen 20316
gen 20317
mp 625 19791 20318
intro 20319
imp 331 89
all 20321
+ 851 5
= 20323 17
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 355 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
spec 487 5229 2191
spec 20333 17 20334
imp 363 89
all 20336
imp 20337 89
spec 20336 1 2191
= 20323 255
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
imp 355 20344
imp 20345 89
imp 20346 363
* 781 1
+ 20348 5
= 20349 500
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
imp 11871 20354
imp 20355 89
imp 20356 11880
all 20357
= 324 391
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 313 20363
imp 20364 89
= 391 315
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 313 20370
imp 20371 89
imp 20365 20372
all 20373
all 20374
spec 492 127 2191
spec 20375 17 20376
spec 20358 5 20377
spec 20347 1 20378
mp 331 20379 2191
mp 322 20339 20380
intro 20381
mp 20338 2191 20382
intro 20383
gen 20384
mp 20322 20335 20385
intro 20386
dne 20387
gen 20388
gen 20389
gen 20390
mp 499 20320 20391
intro 20392
mp 313 2191 2191
intro 20394
intro 20395
mp 330 2191 20396
intro 20397
dne 20398
mp 313 2191 20399
mp 328 2191 2191
intro 20401
intro 20402
mp 330 2191 20403
intro 20404
dne 20405
spec 346 1 2191
+ 14503 17
= 20408 42
= 851 343
spec 66 309 2191
spec 20410 1 20411
refl 324
law 20413
subst 20409 323 314 20412 20414
= 1 20408
subst 20416 324 142 2191 20414
subst 9267 324 315 20415 20417
mp 316 20407 20418
intro 20419
mp 348 2191 20420
intro 20421
gen 20422
mp 327 20406 20423
intro 20424
dne 20425
mp 319 20400 20426
intro 20427
intro 20428
gen 20429
gen 20430
gen 20431
gen 20432
mp 493 20393 20433
intro 20434
= 294 183
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 293 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 486 20445
all 20446
= 11387 0
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 11386 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
ind 486
+ 58 0
= 20459 0
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
imp 475 20464
imp 20465 89
spec 20455 0 2191
* 208 0
+ 20468 0
= 20469 0
spec 20461 0 2191
* 6 0
+ 20472 0
= 20473 1
mul0 208
law 20475
add0 20468
law 20477
subst 20474 20468 0 20476 20478
mp 20470 20471 20479
intro 20480
mp 20463 18875 20481
intro 20482
mp 20466 20467 20483
intro 20484
mp 20457 20458 20485
+ 264 5
= 20487 276
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
imp 8358 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
mp 480 2191 2191
intro 20498
intro 20499
mp 482 2191 20500
intro 20501
dne 20502
+ 17607 5
= 20504 253
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
imp 11413 20509
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
= 6 276
imp 20515 89
= 4154 253
imp 20517 89
all 20518
imp 20519 89
+ 264 183
= 20521 276
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 20520 20526
imp 20527 89
spec 20512 6 2191
imp 17458 89
imp 20530 4249
imp 2531 20531
spec 225 6 2191
spec 20532 276 20533
mp 13773 20534 2191
mp 20516 20535 2191
mp 20520 2191 20536
+ 281 6
= 20538 183
spec 20523 1 2191
+ 261 183
= 20541 1
s 294
+ 261 17
s 20544
= 20545 208
refl 20543
law 20547
subst 20546 294 17 2191 20548
addS 281 5
law 20550
subst 20542 20543 183 20549 20551
mp 20539 20540 20552
intro 20553
mp 20525 20537 20554
intro 20555
mp 20528 20529 20556
intro 20557
mp 20514 2191 20558
intro 20559
+ 264 0
= 20561 276
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
imp 9219 20566
imp 20567 89
spec 20512 0 2191
spec 475 127 2191
mp 9219 2191 20570
* 276 208
+ 20572 0
= 20573 183
spec 20563 208 2191
* 253 6
+ 20576 0
= 20577 1
+ 281 276
+ 261 253
= 20580 1
+ 64 1
+ 64 183
= 20582 20583
= 1 253
subst 18944 6 276 2191 19149
refl 276
law 20587
subst 20585 276 6 20586 20588
+ 58 6
refl 20590
law 20591
subst 20584 6 276 20589 20592
subst 20581 20538 183 20552 20593
mulS 276 1
law 20595
add0 20572
law 20597
subst 20578 20572 20579 20596 20598
subst 20578 20579 183 20594 20599
mp 20574 20575 20600
intro 20601
mp 20565 20571 20602
intro 20603
mp 20568 20569 20604
intro 20605
mp 20514 2191 20606
intro 20607
mp 20516 20560 20608
intro 20609
dne 20610
mp 20514 2191 20611
intro 20612
gen 20613
mp 479 20503 20614
intro 20615
dne 20616
intro 20617
mp 293 2191 2191
intro 20619
intro 20620
mp 482 2191 20621
intro 20622
dne 20623
mp 293 20618 20624
mp 20497 2191 20625
intro 20626
gen 20627
mp 485 2191 20628
intro 20629
dne 20630
intro 20631
gen 20632
mp 20447 20486 20633
gen 20634
mp 488 20435 20635
intro 20636
gen 9566
mp 476 20637 20638
intro 20639
= 254 3637
imp 20641 89
all 20642
imp 20643 89
+ 12109 142
= 127 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 20644 20650
imp 20651 89
imp 12117 9006
imp 20652 20653
= 184 3701
imp 20655 89
all 20656
imp 20657 89
+ 12073 17
= 142 20659
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 20658 20664
imp 20665 89
= 7 3701
imp 20667 89
all 20668
imp 20669 89
+ 12073 5
= 142 20671
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 20670 20676
imp 20677 89
imp 20678 119
imp 20666 20679
all 20680
= 500 344
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
imp 342 20686
imp 20687 89
= 500 356
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 355 20693
imp 20694 89
imp 20695 119
imp 20688 20696
all 20697
all 20698
all 20699
spec 369 5 2191
spec 20700 1 20701
spec 367 0 20702
spec 20681 17 20703
spec 20654 0 20704
mp 456 20705 2191
mp 386 20706 2191
intro 20707
mp 456 2191 2191
intro 20709
intro 20710
mp 458 2191 20711
intro 20712
dne 20713
mp 456 20708 20714
intro 20715
mp 443 2191 2191
intro 20717
intro 20718
mp 458 2191 20719
intro 20720
dne 20721
mp 443 20716 20722
intro 20723
mp 459 2191 2191
intro 20725
intro 20726
mp 461 2191 20727
intro 20728
dne 20729
mp 459 20724 20730
intro 20731
mp 461 2191 12852
intro 20733
dne 20734
mp 386 20732 20735
intro 20736
mp 462 20737 2191
mp 1216 2191 20738
intro 20739
gen 20740
mp 464 2191 20741
intro 20742
dne 20743
mp 1236 2191 20744
intro 20745
gen 20746
mp 467 2191 20747
intro 20748
dne 20749
intro 20750
gen 20751
gen 20752
mp 471 20640 20753
intro 20754
+ 851 17
= 20756 255
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 342 20761
imp 20762 89
+ 14656 127
= 20764 500
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 14484 20769
imp 20770 89
= 7 5129
imp 20772 89
all 20773
imp 20774 89
+ 14656 5
= 20776 500
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20775 20781
imp 20782 89
imp 20783 1449
imp 20771 20784
+ 14668 17
= 20786 391
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 13897 20791
imp 20792 89
= 7 13893
imp 20794 89
all 20795
imp 20796 89
+ 14668 5
= 20798 391
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
imp 20797 20803
imp 20804 89
imp 20805 119
imp 20793 20806
all 20807
= 282 506
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
imp 280 20813
imp 20814 89
= 294 506
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 293 20820
imp 20821 89
imp 20822 119
imp 20815 20823
all 20824
all 20825
spec 306 142 2191
spec 20826 308 20827
spec 20808 5 20828
spec 20785 1 20829
+ 13871 5
= 500 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20775 20836
imp 20837 89
imp 20838 20783
+ 14690 5
= 20840 391
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 894 20845
imp 20846 89
imp 903 20847
all 20848
= 506 315
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 313 20854
imp 20855 89
= 324 506
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 313 20861
imp 20862 89
imp 20856 20863
all 20864
all 20865
spec 335 142 2191
spec 20866 127 20867
spec 20849 17 20868
spec 20839 5 20869
mp 351 20870 2191
mp 20763 20830 20871
spec 20839 1 20869
mp 363 20873 2191
mp 20346 20872 20874
intro 20875
intro 20876
gen 20877
gen 20878
gen 20879
gen 20880
gen 20881
mp 370 20755 20882
intro 20883
mp 321 2191 20396
intro 20885
dne 20886
mp 313 2191 20887
spec 20758 1 2191
= 20408 1
subst 20890 315 142 14428 20415
mp 325 20889 20891
intro 20892
mp 20760 2191 20893
intro 20894
gen 20895
mp 318 14421 20896
intro 20897
dne 20898
mp 328 20888 20899
intro 20900
intro 20901
gen 20902
gen 20903
gen 20904
gen 20905
mp 336 20884 20906
intro 20907
imp 266 89
all 20909
= 262 20544
= 4012 5166
= 142 127
imp 20912 20913
spec 9381 17 9382
spec 20914 261 20915
+ 2637 142
= 20917 1
= 500 1
+ 17607 127
+ 2637 127
= 20920 20921
imp 727 1449
imp 136 20923
spec 229 5 2191
spec 20924 1 20925
= 444 256
imp 20927 89
all 20928
imp 20929 89
= 254 501
imp 20931 89
all 20932
imp 20933 89
+ 572 127
= 20935 500
+ 17607 142
= 20937 500
imp 20938 219
imp 20936 20939
imp 20934 20940
= 2554 1115
imp 20942 89
all 20943
imp 20944 89
+ 4909 142
= 20946 391
* 501 1
+ 20948 255
= 20949 391
imp 20950 219
imp 20947 20951
imp 20945 20952
all 20953
= 2571 5849
imp 20955 89
all 20956
imp 20957 89
+ 6013 255
= 20959 506
* 1115 1
+ 20961 17
= 20962 506
imp 20963 219
imp 20960 20964
imp 20958 20965
all 20966
all 20967
= 254 6040
imp 20969 89
all 20970
imp 20971 89
+ 19527 127
= 20973 555
* 5849 1
+ 20975 17
= 20976 555
imp 20977 219
imp 20974 20978
imp 20972 20979
all 20980
all 20981
all 20982
all 9312
spec 274 255 2191
spec 20984 142 20985
spec 20983 17 20986
spec 20968 127 20987
spec 20954 1 20988
spec 20941 5 20989
mp 20930 20990 2191
mp 266 20991 2191
mp 263 20992 2191
mp 123 20926 20993
= 2554 501
imp 20995 89
all 20996
imp 20997 89
= 20917 500
= 20920 500
imp 21000 727
imp 20999 21001
imp 20998 21002
= 2571 1115
imp 21004 89
all 21005
imp 21006 89
+ 4909 255
= 21008 391
+ 20948 142
= 21010 391
imp 21011 219
imp 21009 21012
imp 21007 21013
all 21014
= 4074 5849
imp 21016 89
all 21017
imp 21018 89
+ 6013 500
= 21020 506
imp 21021 20964
imp 21019 21022
all 21023
all 21024
spec 20983 127 20986
spec 21025 17 21026
spec 21015 5 21027
spec 21003 1 21028
mp 260 21029 2191
mp 263 21030 2191
mp 266 21031 2191
mp 219 20994 21032
subst 1237 5 1 21033 2215
subst 1153 1 5 21034 2894
refl 20544
law 21036
subst 20922 5 1 21035 21037
= 1 20935
refl 265
law 21040
subst 21039 265 255 2191 21041
subst 20919 265 20544 21038 21042
subst 20918 255 20544 21043 2191
mp 20911 20916 21044
mp 19594 2191 21045
intro 21046
gen 21047
mp 20910 2191 21048
intro 21049
dne 21050
mp 37 2191 21051
intro 21052
gen 21053
mp 285 2191 21054
intro 21055
dne 21056
intro 21057
mp 298 2191 2191
intro 21059
intro 21060
mp 300 2191 21061
intro 21062
dne 21063
mp 298 21058 21064
intro 21065
mp 300 2191 20621
intro 21067
dne 21068
mp 293 21066 21069
intro 21070
mp 301 21071 2191
intro 21072
mp 286 2191 2191
intro 21074
intro 21075
mp 288 2191 21076
intro 21077
dne 21078
mp 286 21073 21079
intro 21080
intro 11429
intro 21082
mp 288 2191 21083
intro 21084
dne 21085
mp 280 21081 21086
intro 21087
mp 289 21088 2191
intro 21089
intro 21090
gen 21091
gen 21092
gen 21093
gen 21094
mp 307 20908 21095
intro 21096
s 20917
+ 21098 1
= 21099 20917
imp 21100 89
all 21101
imp 21102 89
spec 196 262 2191
+ 20935 1
= 21105 20917
imp 21106 89
all 21107
imp 21108 89
= 21099 20935
imp 21110 89
all 21111
imp 21112 89
+ 20198 255
s 21114
+ 21115 1
+ 2650 142
= 21116 21117
imp 21118 89
all 21119
imp 21120 89
+ 21117 1
= 21122 5
imp 21123 89
all 21124
imp 21125 89
= 21116 5
imp 21127 89
all 21128
imp 21129 89
imp 21126 21130
imp 21121 21131
* 1115 142
+ 21133 500
s 21134
+ 21135 1
= 21136 17
imp 21137 89
all 21138
imp 21139 89
= 21136 5
imp 21141 89
all 21142
imp 21143 89
imp 123 21144
imp 21140 21145
all 21146
s 262
spec 140 21148 2191
spec 21147 265 21149
spec 21132 262 21150
+ 2637 256
+ 21152 1
= 21153 20935
imp 21154 89
all 21155
imp 21156 89
= 21099 21152
imp 21158 89
all 21159
imp 21160 89
+ 20198 501
= 21116 21162
imp 21163 89
all 21164
imp 21165 89
+ 21162 1
= 21167 5
imp 21168 89
all 21169
imp 21170 89
imp 21171 21130
imp 21166 21172
spec 21147 20580 21149
spec 21173 265 21174
+ 2637 253
+ 21176 1
= 21177 21152
imp 21178 89
all 21179
imp 21180 89
= 21099 21176
imp 21182 89
all 21183
imp 21184 89
+ 20198 256
= 21116 21186
imp 21187 89
all 21188
imp 21189 89
+ 21186 1
= 21191 5
imp 21192 89
all 21193
imp 21194 89
imp 21195 21130
imp 21190 21196
+ 261 276
spec 21147 21198 21149
spec 21197 20580 21199
= 21148 21198
= 21098 1
imp 21202 21130
spec 125 21148 2191
spec 21203 21198 21204
= 1 21176
addS 261 127
law 21207
refl 21198
law 21209
subst 21206 21198 21148 21208 21210
mp 21201 21205 21211
mp 21185 21200 21212
= 2638 2637
imp 21214 89
all 21215
imp 21216 89
+ 20198 1
= 21218 20198
imp 21219 89
all 21220
imp 21221 89
+ 20198 5
= 21191 21223
imp 21224 89
all 21225
imp 21226 89
imp 2568 21227
imp 21222 21228
+ 21133 1
= 21230 21133
imp 21231 89
all 21232
imp 21233 89
+ 21133 17
+ 21235 1
+ 21133 5
= 21236 21237
imp 21238 89
all 21239
imp 21240 89
imp 123 21241
imp 21234 21242
all 21243
+ 12704 1
= 21245 127
imp 21246 89
all 21247
imp 21248 89
+ 12704 17
+ 21250 1
= 21251 150
imp 21252 89
all 21253
imp 21254 89
imp 123 21255
imp 21249 21256
all 21257
all 21258
spec 159 261 2191
spec 21259 261 21260
spec 21244 276 21261
spec 21229 253 21262
spec 107 261 2191
mp 21217 21263 21264
mp 260 21265 2191
mp 21181 21213 21266
mp 21161 21175 21267
+ 572 1
= 21269 20935
imp 21270 89
all 21271
imp 21272 89
= 21153 572
imp 21274 89
all 21275
imp 21276 89
= 21167 2650
imp 21278 89
all 21279
imp 21280 89
= 2651 5
imp 21282 89
all 21283
imp 21284 89
imp 21285 21171
imp 21281 21286
+ 21133 1115
+ 21288 1
= 21289 17
imp 21290 89
all 21291
imp 21292 89
= 21289 5
imp 21294 89
all 21295
imp 21296 89
imp 123 21297
imp 21293 21298
all 21299
spec 140 20580 2191
spec 21300 264 21301
spec 21287 265 21302
* 256 183
+ 21304 1
= 21305 572
imp 21306 89
all 21307
imp 21308 89
= 21153 21304
imp 21310 89
all 21311
imp 21312 89
* 501 276
= 21167 21314
imp 21315 89
all 21316
imp 21317 89
+ 21314 1
= 21319 5
imp 21320 89
all 21321
imp 21322 89
imp 21323 21171
imp 21318 21324
spec 21300 20576 21301
spec 21325 264 21326
= 20580 20576
= 21152 1
imp 21329 21171
spec 125 20580 2191
spec 21330 20576 21331
= 1 21304
mulS 253 5
law 21334
refl 20576
law 21336
subst 21333 20576 20580 21335 21337
mp 21328 21332 21338
mp 21313 21327 21339
= 21319 4909
imp 21341 89
all 21342
imp 21343 89
imp 2531 21344
imp 20197 21345
= 4074 1115
imp 21347 89
all 21348
imp 21349 89
= 4080 6013
imp 21351 89
all 21352
imp 21353 89
imp 123 21354
imp 21350 21355
all 21356
= 12604 127
imp 21358 89
all 21359
imp 21360 89
* 5849 17
+ 21362 1
= 21363 163
imp 21364 89
all 21365
imp 21366 89
imp 123 21367
imp 21361 21368
all 21369
all 21370
spec 172 253 2191
spec 21371 253 21372
spec 21357 6 21373
spec 21346 1 21374
mp 20193 21375 20236
mp 201 21376 2191
mp 21309 21340 21377
mp 21277 21303 21378
= 265 265
spec 21271 17 2191
mp 21380 21381 21041
intro 21382
mp 21273 21379 21383
mp 21157 21268 21384
mp 21113 21151 21385
= 265 262
= 20935 1
imp 21388 21126
spec 125 265 2191
spec 21389 262 21390
= 1 20917
refl 262
law 21393
subst 21392 262 255 2191 21394
subst 21388 255 262 21395 2191
mp 21387 21391 21396
mp 21109 21386 21397
mp 21103 21104 21398
intro 21399
mp 201 21400 4482
intro 21401
dne 21402
intro 21403
intro 21404
intro 21405
gen 21406
gen 21407
gen 21408
gen 21409
gen 21410
gen 21411
mp 275 21097 21412
intro 21413
mp 219 3353 11143
spec 19063 1 19064
subst 1153 1 5 2191 2894
mp 119 21416 21417
mp 123 2191 21418
intro 21419
mp 2017 21415 21420
intro 21421
gen 21422
gen 21423
mp 252 21414 21424
intro 21425
= 236 235
= 235 8034
imp 21428 8410
imp 2985 21429
= 8034 236
imp 21431 1448
imp 14556 21432
all 21433
spec 241 5 2191
spec 21434 17 21435
spec 21430 1 21436
mp 779 21437 3027
* 127 6
= 1 21439
refl 235
law 21441
subst 21440 235 236 2191 21442
mp 21427 21438 21443
subst 1237 5 17 21444 2215
mp 37 2191 21445
intro 21446
= 8034 235
imp 21448 19594
imp 147 21449
* 142 208
= 21451 236
imp 21452 9028
imp 3430 21453
all 21454
spec 241 17 2191
spec 21455 5 21456
spec 21450 1 21457
mp 132 21458 2191
mp 237 21459 2191
mp 37 2191 21460
intro 21461
mp 3022 21447 21462
intro 21463
dne 21464
intro 21465
gen 21466
gen 21467
gen 21468
mp 245 21426 21469
intro 21470
= 4394 0
= 142 143
= 1 4021
refl 4019
law 21475
subst 21474 4019 127 4025 21476
subst 21473 0 1 9539 21477
subst 11018 128 17 2191 21478
intro 21479
= 20582 0
= 15688 0
imp 21482 206
spec 233 64 2191
spec 21483 1 21484
+ 2841 5
= 21486 1
= 1 18914
mulS 1 5
law 21489
refl 4394
law 21491
subst 21488 4394 20582 21490 21492
subst 21487 4394 0 2191 21493
mp 21481 21485 21494
mp 206 21480 21495
intro 21496
+ 21439 4394
+ 21439 0
= 21498 21499
+ 1 18914
= 21501 2338
= 18914 0
imp 21502 21503
+ 1 18919
= 21505 13
= 18919 5
imp 21506 21507
all 21508
spec 46 4394 2191
spec 21509 0 21510
spec 21504 21439 21511
* 142 183
+ 21513 18914
= 21514 1
* 128 6
* 6266 183
= 21517 1
* 17 6
* 127 183
= 21520 1
+ 21513 0
= 1 21522
add0 21439
law 21524
refl 21499
law 21526
subst 21523 21499 21439 21525 21527
= 1 21513
refl 21439
law 21530
subst 21529 21439 21519 2191 21531
subst 21521 21439 21499 21528 21532
* 1 183
= 21517 21534
refl 21516
law 21536
subst 21535 128 17 2191 21537
subst 21518 21519 21499 21533 21538
+ 3831 127
+ 64 21540
+ 1 21541
= 1 21517
* 5166 2238
* 6532 6192
= 21545 1
+ 1 64
+ 21547 21540
+ 17700 1
+ 5 15688
= 21549 21550
spec 22 64 6549
spec 21551 21540 21552
* 1 2238
* 127 2238
+ 21554 21555
* 5 6192
* 142 6192
+ 21557 21558
= 21559 1
+ 21547 21555
+ 17700 21558
= 21562 21549
= 21558 1
spec 4013 3831 4014
+ 15850 163
+ 7630 161
= 21567 1
+ 127 163
+ 142 161
= 21570 143
refl 21569
law 21572
subst 21571 163 3831 3845 21573
= 21567 3996
spec 53 127 2191
refl 21566
law 21577
subst 21575 15850 127 21576 21578
subst 21568 21569 5157 21574 21579
* 142 371
+ 7630 1339
= 21581 21582
spec 17767 51 17768
spec 21583 5 21584
subst 21564 21566 5157 21580 21585
subst 21564 5157 21540 21565 21586
refl 21561
law 21588
subst 21563 21555 21540 21587 21589
+ 1 21558
= 21559 21591
= 21557 1
+ 52 64
+ 4344 2841
= 21595 5244
refl 21594
law 21597
subst 21596 52 1 4348 21598
spec 4354 5 4356
subst 21593 21594 21547 21599 21600
refl 21556
law 21602
subst 21592 21554 21547 21601 21603
subst 21560 21561 21548 21590 21604
* 6532 1
+ 59 1339
= 21606 21607
spec 79 127 15147
spec 21608 2238 21609
subst 21546 21556 21548 21605 21610
subst 21546 21548 21542 21553 21611
* 5166 6
* 6532 183
= 21614 21606
refl 21613
law 21616
subst 21615 6 2238 17472 21617
subst 21535 128 5166 6510 21537
subst 21518 21613 21544 21618 21619
subst 21518 21544 21542 21612 21620
subst 21543 21516 21542 21621 21537
+ 21540 21547
+ 1565 142
+ 21624 17700
= 21625 1
+ 64 127
+ 1 21627
+ 3831 21628
+ 2841 142
+ 5 21630
+ 1565 21631
= 21632 1
+ 3831 21627
+ 1 21634
+ 1565 21630
+ 5 21636
= 21637 8
+ 1565 15688
+ 2841 3836
= 21639 21640
spec 17873 64 17874
spec 21641 127 21642
refl 21635
law 21644
subst 21638 21634 21541 21643 21645
spec 17873 1 17874
spec 16928 21627 21647
subst 21633 21635 21542 21646 21648
+ 127 21547
+ 3831 21650
+ 142 17700
+ 1565 21652
= 21653 3836
= 21652 1
+ 127 64
+ 1 21656
+ 142 2841
+ 5 21658
= 21659 8
spec 4013 64 4014
refl 21657
law 21662
subst 21660 21656 21627 21661 21663
spec 6250 64 15463
subst 21655 21657 21628 21664 21665
refl 21651
law 21667
subst 21654 21650 21628 21666 21668
+ 21624 1
+ 1565 143
= 21670 21671
+ 1791 5
+ 21673 1
= 21674 17869
all 21675
spec 23 3831 2191
spec 21676 127 21677
spec 21672 21547 21678
subst 21626 21651 21629 21669 21679
subst 21626 21629 21542 21649 21680
+ 21540 4394
+ 21624 18914
= 21683 21670
= 18914 1
= 18914 59
subst 21686 6 2238 17472 21492
subst 21685 21554 21547 21601 21687
refl 21682
law 21689
subst 21684 4394 21547 21688 21690
= 21514 21501
= 21513 1
= 21513 1339
subst 21694 6 2238 17472 21531
subst 21693 21555 21540 21587 21695
refl 21498
law 21697
subst 21692 21439 21540 21696 21698
subst 21515 21682 21623 21691 21699
subst 21515 21623 21542 21681 21700
subst 21515 21542 21516 21622 21701
subst 21515 21516 21499 21539 21702
mp 21500 21512 21703
mp 21472 21497 21704
mp 19594 2191 21705
intro 21706
gen 21707
mp 131 2191 21708
intro 21709
dne 21710
intro 21711
intro 21712
gen 21713
gen 21714
gen 21715
mp 242 21471 21716
intro 21717
+ 5 208
= 21719 0
= 208 0
imp 21720 21721
imp 232 21722
all 21723
= 2338 0
imp 21725 9519
ind 232
mp 21726 21727 9535
= 9 0
nz 8
law 21730
s 18
= 21732 1
+ 17 6
= 1 21734
addS 5 1
law 21736
refl 21719
law 21738
subst 21735 21719 9 21737 21739
subst 21733 21719 0 2191 21740
mp 21729 21731 21741
intro 21742
dne 21743
intro 21744
intro 21745
gen 21746
mp 21724 21728 21747
gen 21748
mp 234 21718 21749
intro 21750
spec 2771 1 2772
spec 3650 5 21752
spec 12492 1 12493
mp 123 21754 2191
mp 202 21755 2191
mp 201 21753 21756
mp 219 21757 2191
mp 3565 3566 21758
intro 21759
dne 21760
intro 21761
intro 21762
gen 21763
gen 21764
mp 230 21751 21765
intro 21766
mp 207 18830 2191
spec 1988 1 2191
+ 253 5
= 21770 1
= 1 148
refl 150
law 21773
subst 21772 150 17 2191 21774
subst 1217 17 150 21775 2876
= 21770 143
+ 3982 1
+ 3984 5
= 21779 1
+ 3984 1
= 21781 6515
spec 2365 127 2366
spec 21782 1 21783
subst 21780 6246 6502 6513 21784
= 21770 13
refl 444
law 21787
subst 21786 276 3982 4035 21788
subst 21771 21778 6502 21785 21789
subst 21771 6502 6499 6530 21790
subst 21777 208 5 11382 21791
subst 21771 150 17 21776 21792
mp 2664 21769 21793
intro 21794
mp 1990 2191 21795
intro 21796
gen 21797
mp 211 21768 21798
intro 21799
dne 21800
mp 2667 2191 21801
intro 21802
= 127 128
subst 21804 0 1 9539 5737
subst 9006 25 5 2191 21805
mp 37 2191 21806
intro 21807
dne 21808
mp 2667 2191 21809
intro 21810
mp 207 21803 21811
intro 21812
dne 21813
mp 2667 2191 21814
intro 21815
gen 21816
mp 122 2191 21817
intro 21818
dne 21819
intro 21820
intro 21821
gen 21822
gen 21823
mp 226 21767 21824
intro 21825
= 8 183
imp 21827 89
all 21828
imp 21829 89
imp 1911 21830
all 21831
imp 221 21832
all 21833
imp 112 89
imp 21835 1189
all 21836
ind 221
mp 112 2191 2835
intro 21839
dne 21840
intro 21841
gen 21842
mp 21837 21838 21843
spec 190 1 2191
spec 189 17 21845
spec 3024 1 2191
imp 936 9243
spec 190 17 2191
spec 21848 1 21849
mp 136 21850 2191
subst 2626 208 5 11382 21851
mp 2667 2191 21852
intro 21853
mp 735 21847 21854
mp 727 21846 21855
subst 18902 208 5 11382 21856
mp 8275 2191 21857
intro 21858
gen 21859
mp 211 21768 21860
intro 21861
dne 21862
mp 21830 2191 21863
intro 21864
spec 112 6 2191
subst 4254 0 1 9539 21866
mp 21830 2191 21867
intro 21868
mp 207 21865 21869
intro 21870
dne 21871
intro 21872
gen 21873
intro 21874
gen 21875
mp 21834 21844 21876
mp 222 21826 21877
intro 21878
imp 21721 89
= 6 208
imp 21881 89
all 21882
imp 21883 89
imp 21880 21884
imp 213 21885
all 21886
imp 9519 89
= 0 208
imp 21889 89
all 21890
imp 21891 89
imp 21888 21892
ind 213
mp 9519 2191 2882
intro 21895
dne 21896
intro 21897
mp 21893 21894 21898
= 208 208
spec 21882 1 2191
refl 208
law 21902
mp 21900 21901 21903
intro 21904
intro 21905
intro 21906
gen 21907
mp 21887 21899 21908
mp 214 21879 21909
intro 21910
mp 201 21753 2191
spec 125 1 2191
spec 124 5 21913
subst 1237 5 1 2191 2215
mp 1153 21914 21915
mp 219 21912 21916
mp 3565 3566 21917
intro 21918
intro 21919
gen 21920
gen 21921
mp 205 21911 21922
intro 21923
nz 1
law 21925
= 21719 3669
+ 1 6
= 21928 2338
= 6 0
imp 21929 21930
+ 1 183
= 21932 13
= 183 5
imp 21933 21934
all 21935
spec 46 208 2191
spec 21936 0 21937
spec 21931 5 21938
= 21734 1
subst 17443 5 3669 5743 2191
+ 17 2238
= 21942 1
+ 17 371
= 21944 17452
spec 15304 51 15305
spec 21945 1 21946
subst 21943 2363 17440 17450 21947
= 21734 25
subst 21949 208 371 3690 21739
subst 21940 6536 17440 21948 21950
subst 21940 17440 7 17477 21951
subst 21940 7 3669 21941 21952
mp 21927 21939 21953
mp 21721 21926 21954
mp 89 2191 21955
intro 21956
gen 21957
mp 194 2191 21958
intro 21959
dne 21960
intro 21961
gen 21962
mp 197 21924 21963
intro 21964
spec 2764 1 2191
+ 276 5
= 21967 208
= 1 150
refl 25
law 21970
subst 21969 25 5 2191 21971
subst 1237 5 25 21972 2215
= 21967 1
+ 51 42
s 25
s 150
= 1 21977
= 21977 1
+ 42 51
+ 10413 51
= 21981 1
+ 1 6192
spec 6537 17 6539
+ 1 6219
+ 5 4011
= 21986 8
refl 21985
law 21988
subst 21987 6219 6192 6220 21989
+ 10413 1
= 21991 15302
spec 22 17 6549
spec 21992 51 21993
subst 21982 21985 21983 21990 21994
subst 21982 21983 21975 21984 21995
s 42
= 1 21981
+ 42 0
s 21999
+ 10413 0
s 22001
= 22002 208
add0 42
law 22004
refl 22000
law 22006
subst 22003 21999 42 22005 22007
addS 42 0
law 22009
subst 21982 22000 21997 22008 22010
refl 21980
law 22012
subst 21998 21980 21997 22011 22013
= 21977 208
refl 21976
law 22016
subst 22015 25 42 10448 22017
subst 21979 21997 21980 22014 22018
subst 21979 21980 21975 21996 22019
subst 21978 21976 21975 22020 22017
+ 3982 5
= 22022 1
+ 51 150
= 22024 371
refl 17452
law 22026
subst 22025 25 42 10448 22027
= 21778 6246
spec 2365 17 2366
spec 22029 1 22030
subst 22023 17452 21975 22028 22031
= 21967 13
refl 184
law 22034
subst 22033 183 6192 6234 22035
subst 21974 17451 21975 22032 22036
subst 21974 21975 21976 22021 22037
subst 21968 25 5 21973 22038
mp 185 21966 22039
intro 22040
mp 2766 2191 22041
intro 22042
gen 22043
mp 122 2191 22044
intro 22045
dne 22046
intro 22047
gen 22048
gen 22049
mp 191 21965 22050
intro 22051
spec 145 1 2191
+ 128 5
= 22054 18
= 6267 128
= 6266 127
imp 22056 22057
= 13269 8
= 13268 5
imp 22059 22060
all 22061
spec 40 128 2191
spec 22062 17 22063
spec 22058 5 22064
+ 6266 17
= 22066 1
+ 1 10413
+ 148 5
= 1 22069
= 22069 1
+ 6187 5
= 22072 1
+ 5 5166
spec 32 127 15320
+ 17 6266
= 22076 25
refl 15302
law 22078
subst 22077 128 5166 6510 22079
+ 6187 1
+ 17 143
= 22081 22082
spec 14985 127 14986
spec 22083 1 22084
subst 22073 15302 22074 22080 22085
subst 22073 22074 22068 22075 22086
= 22069 13
refl 174
law 22089
subst 22088 150 10413 10735 22090
subst 22071 21991 22068 22087 22091
subst 22070 174 22068 22092 22090
+ 5166 5
+ 6532 17
= 22095 1
+ 1 150
+ 5 148
= 22098 8
refl 22097
law 22100
subst 22099 150 10413 10735 22101
spec 6548 5 6550
subst 22096 22097 22068 22102 22103
= 22066 42
refl 22054
law 22106
subst 22105 128 5166 6510 22107
subst 22067 22094 22068 22104 22108
subst 22067 22068 174 22093 22109
subst 22067 174 18 2191 22110
mp 22055 22065 22111
mp 129 22053 22112
intro 22113
mp 147 2191 22114
intro 22115
gen 22116
mp 177 2191 22117
intro 22118
dne 22119
intro 22120
gen 22121
gen 22122
gen 22123
mp 182 22052 22124
intro 22125
= 3923 161
imp 22127 89
all 22128
imp 22129 89
= 3935 3763
imp 22131 89
all 22132
imp 22133 89
+ 3831 1339
+ 3763 22135
= 22136 161
spec 22132 22135 2191
+ 1565 64
+ 3782 22139
= 22140 5181
= 1 14874
refl 856
law 22143
subst 22142 856 142 2191 22144
subst 8824 142 856 22145 9389
* 14874 5
+ 1565 22147
+ 3782 22148
* 14874 1
= 22149 22150
= 1 6266
subst 22152 128 17 2191 6339
subst 1217 17 128 22153 2876
= 22149 1
+ 3831 1791
+ 7206 22156
+ 64 22157
* 856 128
* 14874 6266
= 1 22160
= 22160 1
+ 5 255
* 22163 5166
+ 17 500
* 22165 6532
= 22166 1
+ 64 3831
+ 7206 1791
+ 22168 22169
+ 2841 1565
+ 10169 5198
+ 22171 22172
= 22173 1
+ 3831 22169
+ 64 22175
+ 1565 22172
+ 2841 22177
= 22178 15688
+ 1565 14955
+ 10169 3836
= 22180 22181
spec 17873 7206 17874
spec 22182 1791 22183
refl 22176
law 22185
subst 22179 22175 22157 22184 22186
+ 22171 1
= 22188 21640
spec 15797 3831 15798
spec 22189 22169 22190
subst 22174 22176 22158 22187 22191
* 5 5166
* 255 5166
+ 22193 22194
* 17 6532
* 500 6532
+ 22196 22197
= 22198 1
+ 22168 22194
+ 22171 22197
= 22201 22188
= 22197 1
+ 1306 3763
+ 6777 3782
= 22205 1
+ 7206 3763
+ 10169 3782
= 22208 14955
spec 15524 127 15525
refl 22207
law 22211
subst 22209 3763 1791 22210 22212
+ 1 3782
= 22205 22214
refl 22204
law 22216
subst 22215 1306 7206 15526 22217
subst 22206 22207 22169 22213 22218
spec 11192 1 11193
spec 6780 127 22220
subst 22203 22204 22169 22219 22221
refl 22200
law 22223
subst 22202 22194 22169 22222 22224
+ 1 22197
= 22198 22226
= 22196 1
+ 59 3831
+ 69 1565
= 22230 3837
refl 22229
law 22232
subst 22231 59 64 2847 22233
spec 15091 1 15092
spec 72 127 22235
subst 22228 22229 22168 22234 22236
refl 22195
law 22238
subst 22227 22193 22168 22237 22239
subst 22199 22200 22170 22225 22240
* 22165 1
+ 70 6778
= 22242 22243
* 150 1
+ 701 59
= 22245 22246
all 22247
spec 80 5 2191
spec 22248 255 22249
spec 22244 5166 22250
subst 22167 22195 22170 22241 22251
subst 22167 22170 22158 22192 22252
* 22163 128
* 22165 6266
= 22255 22242
refl 22254
law 22257
subst 22256 128 5166 6510 22258
* 1 6266
= 22160 22260
spec 10517 5 10518
refl 22159
law 22263
subst 22261 856 22163 22262 22264
subst 22162 22254 22164 22259 22265
subst 22162 22164 22158 22253 22266
subst 22161 22159 22158 22267 22264
+ 7206 3831
+ 64 22269
+ 1791 22270
+ 10169 1565
+ 2841 22272
+ 5198 22273
= 22274 1
+ 1791 22269
+ 64 22276
+ 5198 22272
+ 2841 22278
= 22279 15688
= 22278 1
+ 1791 3831
+ 7206 22282
+ 5198 1565
+ 10169 22284
= 22285 14955
+ 5198 1
+ 1 5198
= 22287 22288
spec 15 1791 2191
spec 22289 3831 22290
refl 22283
law 22292
subst 22286 22282 22156 22291 22293
+ 5198 14955
+ 10169 22287
= 22295 22296
+ 1780 8
+ 1780 1
+ 5 22299
= 22298 22300
all 22301
spec 34 1791 2191
spec 22302 7206 22303
spec 22297 3831 22304
subst 22281 22283 22157 22294 22305
refl 22277
law 22307
subst 22280 22276 22157 22306 22308
+ 5198 15688
+ 2841 22287
= 22310 22311
spec 22302 64 22303
spec 22312 22269 22313
subst 22275 22277 22158 22309 22314
* 856 1
+ 3831 22316
+ 1791 22317
+ 5198 22148
= 22319 22287
= 22148 1
+ 64 7206
+ 3831 22322
+ 2841 10169
+ 1565 22324
= 22325 1
+ 3831 7206
+ 64 22327
+ 1565 10169
+ 2841 22329
= 22330 15688
spec 3838 7206 3839
refl 22328
law 22333
subst 22331 22327 22269 22332 22334
spec 21641 7206 21642
subst 22326 22328 22270 22335 22336
= 22148 3836
= 22147 1
* 22163 1
* 22165 5
= 22341 1
+ 59 1306
+ 69 6777
= 22344 1
+ 64 1306
+ 2841 6777
= 22347 15688
refl 22346
law 22349
subst 22348 1306 7206 15526 22350
= 22344 11163
refl 22343
law 22353
subst 22352 59 64 2847 22354
subst 22345 22346 22322 22351 22355
spec 22244 1 22250
subst 22342 22343 22322 22356 22357
= 22147 64
refl 22316
law 22360
subst 22359 856 22163 22262 22361
subst 22339 22340 22322 22358 22362
refl 22317
law 22364
subst 22338 22316 22322 22363 22365
subst 22321 22323 22270 22337 22366
refl 22318
law 22368
subst 22320 22317 22270 22367 22369
+ 1 22148
= 22149 22371
+ 3763 22317
refl 22373
law 22374
subst 22372 3763 1791 22210 22375
subst 22155 22318 22271 22370 22376
subst 22155 22271 22158 22315 22377
subst 22155 22158 22159 22268 22378
subst 22151 128 17 22154 22379
subst 22141 856 142 22146 22380
mp 22137 22138 22381
intro 22382
mp 22134 2191 22383
intro 22384
gen 22385
mp 131 2191 22386
intro 22387
dne 22388
mp 22130 2191 22389
intro 22390
gen 22391
mp 146 2191 22392
intro 22393
dne 22394
intro 22395
intro 22396
gen 22397
gen 22398
gen 22399
gen 22400
mp 173 22126 22401
intro 22402
+ 1742 1
= 22404 148
imp 22405 89
all 22406
imp 22407 89
+ 1745 1
= 22409 1742
imp 22410 89
all 22411
imp 22412 89
+ 1742 8
= 22414 148
spec 22411 8 2191
+ 1745 18
= 22417 5166
+ 14874 1
= 22417 22419
= 22417 1
+ 5 6241
+ 1 22422
+ 856 128
+ 14874 6266
= 1 22425
= 22425 1
+ 22163 5166
+ 22165 6532
= 22429 1
+ 1 6241
+ 5 22431
spec 32 6241 15320
+ 255 5166
+ 5 22434
+ 500 6532
+ 17 22436
= 22437 25
= 22436 1
+ 1 1742
+ 5 1745
= 22441 8
spec 10517 127 10518
refl 22440
law 22444
subst 22442 1742 6241 22443 22445
+ 391 8
+ 5 10645
= 22447 22448
all 22449
spec 34 255 2191
spec 22450 1 22451
spec 6211 127 22452
subst 22439 22440 22431 22446 22453
refl 22435
law 22455
subst 22438 22434 22431 22454 22456
+ 22165 1
+ 17 3113
= 22458 22459
spec 14985 255 14986
spec 22460 5166 22461
subst 22430 22435 22432 22457 22462
subst 22430 22432 22423 22433 22463
+ 22163 128
+ 22165 6266
= 22466 22458
refl 22465
law 22468
subst 22467 128 5166 6510 22469
+ 1 6266
= 22425 22471
refl 22424
law 22473
subst 22472 856 22163 22262 22474
subst 22427 22465 22428 22470 22475
subst 22427 22428 22423 22464 22476
subst 22426 22424 22423 22477 22474
+ 6241 13
+ 142 500
+ 22480 10858
= 22481 1
+ 1 22163
+ 127 22483
+ 5 22165
+ 142 22485
= 22486 1
+ 127 22163
+ 1 22488
+ 142 22165
+ 5 22490
= 22491 8
+ 142 25
= 22493 22082
spec 6520 5 6521
spec 22494 255 22495
refl 22489
law 22497
subst 22492 22488 22422 22496 22498
spec 6250 22163 15463
subst 22487 22489 22423 22499 22500
+ 255 13
+ 127 22502
+ 500 10858
+ 142 22504
= 22505 143
= 22504 1
+ 1 856
+ 5 14874
= 22509 8
refl 22508
law 22511
subst 22510 856 22163 22262 22512
spec 6211 5 22452
subst 22507 22508 22483 22513 22514
refl 22503
law 22516
subst 22506 22502 22483 22515 22517
+ 22480 1
+ 142 3113
= 22519 22520
= 10924 6517
all 22522
spec 23 127 2191
spec 22523 255 22524
spec 22521 13 22525
subst 22482 22503 22484 22518 22526
subst 22482 22484 22423 22501 22527
+ 6241 8
+ 22480 18
= 22530 22519
refl 22529
law 22532
subst 22531 8 13 10880 22533
+ 1 18
= 22417 22535
refl 22414
law 22537
subst 22536 1742 6241 22443 22538
subst 22421 22529 22479 22534 22539
subst 22421 22479 22423 22528 22540
subst 22421 22423 22424 22478 22541
subst 22420 128 17 22154 22542
subst 22418 856 142 22146 22543
mp 22415 22416 22544
intro 22545
mp 22413 2191 22546
intro 22547
gen 22548
mp 131 2191 22549
intro 22550
dne 22551
mp 22408 2191 22552
intro 22553
gen 22554
mp 146 2191 22555
intro 22556
dne 22557
intro 22558
intro 22559
gen 22560
gen 22561
gen 22562
gen 22563
mp 160 22403 22564
intro 22565
= 6248 17
spec 3005 8 2191
+ 255 18
= 22569 1
= 22569 13
= 1 13268
subst 22572 6266 127 2191 13401
refl 127
law 22574
subst 8673 127 6266 22573 22575
+ 1 6532
+ 13268 5
= 1 22578
= 22578 1
+ 13575 5
= 22581 1
+ 5 4012
spec 32 142 15320
+ 17 856
= 22585 25
spec 6200 1 6201
refl 6249
law 22588
subst 22586 143 4012 22587 22589
+ 13575 1
+ 17 3003
= 22591 22592
spec 14985 142 14986
spec 22593 1 22594
subst 22582 6249 22583 22590 22595
subst 22582 22583 22577 22584 22596
= 22578 13
spec 6200 5 6201
refl 6267
law 22600
subst 22598 6266 6532 22599 22601
subst 22580 6547 22577 22597 22602
subst 22579 6267 22577 22603 22601
+ 142 13
+ 255 10858
= 22606 1
+ 5 13268
= 22608 8
refl 22471
law 22610
subst 22609 6266 6532 22599 22611
spec 6212 1 6213
spec 6519 5 22613
subst 22607 22471 22577 22612 22614
= 22569 3003
refl 6248
law 22617
subst 22616 8 13 10880 22618
subst 22570 22605 22577 22615 22619
subst 22570 22577 6267 22604 22620
subst 22571 6266 127 22576 22621
subst 22570 128 17 22154 22622
mp 22567 22568 22623
intro 22624
mp 3007 2191 22625
intro 22626
gen 22627
mp 131 2191 22628
intro 22629
dne 22630
mp 14556 2191 22631
intro 22632
gen 22633
mp 131 2191 22634
intro 22635
dne 22636
intro 22637
intro 22638
gen 22639
gen 22640
gen 22641
mp 141 22566 22642
intro 22643
= 3669 1
spec 121 0 2191
= 5731 1
subst 22647 5 1 2191 5740
mp 22645 22646 22648
intro 22649
intro 22650
gen 22651
gen 22652
mp 126 22644 22653
intro 22654
= 2440 208
spec 115 51 2191
subst 1151 208 371 3690 21903
subst 3667 371 208 22658 3664
mp 22656 22657 22659
intro 22660
gen 22661
mp 118 22655 22662
intro 22663
spec 110 1 2191
mp 3 22665 8958
intro 22666
gen 22667
mp 113 22664 22668
intro 22669
= 2338 1
spec 105 0 2191
mp 22671 22672 3673
intro 22673
gen 22674
mp 108 22670 22675
intro 22676
* 1 0
= 22678 0
spec 100 0 2191
mul0 1
law 22681
mp 22679 22680 22682
intro 22683
gen 22684
mp 103 22677 22685
intro 22686
spec 95 1 2191
mp 56 22688 2227
intro 22689
gen 22690
mp 98 22687 22691
intro 22692
spec 90 51 2191
mp 53 22694 4348
intro 22695
gen 22696
mp 93 22693 22697
intro 22698
* 69 208
* 17 236
= 22700 22701
imp 84 22702
all 22703
* 59 0
* 5 22678
= 22705 22706
ind 84
* 69 0
= 22709 1
= 3460 70
= 1 9521
refl 22678
law 22713
subst 22712 22678 0 22682 22714
refl 9521
law 22716
subst 22711 0 22678 22715 22717
= 1 3460
mul0 5
law 22720
subst 22719 9521 0 22721 22717
subst 2829 9521 22706 22718 22722
mul0 59
law 22724
subst 22710 0 22706 22723 22725
mp 22707 22708 22726
* 757 6
= 22728 1
+ 82 69
* 757 5
+ 22731 757
= 22732 1
+ 83 69
+ 18088 757
= 22735 1
+ 59 5
* 17 22737
+ 69 17
* 127 22739
= 22740 701
= 1 21519
mulS 5 1
law 22743
refl 236
law 22745
subst 22742 236 22737 22744 22746
refl 22738
law 22748
subst 22741 22737 236 22747 22749
= 1 22740
* 127 1202
+ 18088 701
= 22752 22753
spec 15860 59 15861
spec 22754 5 22755
subst 22751 22738 22734 22756 22749
subst 22736 22738 22701 22750 22757
= 22732 17256
refl 22730
law 22760
subst 22759 82 83 2191 22761
subst 22733 22734 22701 22758 22762
mulS 69 1
law 22764
subst 22729 22730 22701 22763 22765
intro 22766
gen 22767
mp 22704 22727 22768
gen 22769
gen 22770
mp 87 22699 22771
intro 22772
* 1691 5
= 22774 1
* 1 18
* 5 1691
= 22777 1
+ 2844 64
+ 3831 2841
= 22780 1
+ 70 64
+ 163 2841
= 22783 3408
spec 66 1 2191
spec 65 5 22785
refl 22782
law 22787
subst 22784 64 59 22786 22788
= 22780 5244
spec 65 17 22785
refl 22779
law 22792
subst 22790 2844 70 22791 22793
subst 22781 22782 77 22789 22794
* 5 128
+ 3831 59
= 22796 22797
spec 73 17 4355
spec 22798 5 22799
subst 22778 22779 77 22795 22800
* 1691 1
* 1 1691
= 22802 22803
spec 66 18 2191
spec 22804 1 22805
subst 22775 22776 77 22801 22806
gen 22807
gen 22808
gen 22809
mp 81 22773 22810
intro 22811
* 17 21719
+ 69 235
= 22813 22814
imp 72 22815
all 22816
* 5 2338
+ 59 9521
= 22818 22819
ind 72
* 17 3669
= 22822 1
= 69 1
+ 59 0
+ 69 0
= 22826 1202
refl 22825
law 22828
subst 22827 0 9521 22722 22829
= 1 22826
add0 59
law 22832
subst 22831 22825 59 22833 22829
subst 22824 22825 22819 22830 22834
= 22822 70
refl 22818
law 22837
subst 22836 2338 1 3673 22838
subst 22823 59 22819 22835 22839
mp 22820 22821 22840
* 127 21734
= 22842 1
* 17 9
* 127 21732
= 22845 1
+ 68 17
* 127 18
+ 22848 127
= 22849 1
+ 71 17
+ 757 163
+ 22852 127
= 22853 1
+ 70 17
+ 69 22855
+ 163 127
+ 757 22857
= 22858 1402
mulS 17 1
law 22860
subst 21440 235 22855 22861 21442
refl 22856
law 22863
subst 22859 22855 235 22862 22864
+ 22852 1
+ 757 3408
= 22866 22867
+ 9009 1
+ 1433 8
= 22869 22870
all 22871
spec 23 69 2191
spec 22872 70 22873
spec 22868 17 22874
subst 22854 22856 22814 22865 22875
= 22849 5166
refl 22847
law 22878
subst 22877 68 71 2191 22879
subst 22850 22851 22814 22876 22880
mulS 17 8
law 22882
subst 22846 22847 22814 22881 22883
= 22842 701
refl 22813
law 22886
subst 22885 21719 9 21737 22887
subst 22843 22844 22814 22884 22888
intro 22889
gen 22890
mp 22817 22841 22891
gen 22892
gen 22893
mp 75 22812 22894
intro 22895
= 236 5229
imp 65 22897
all 22898
= 22678 48
ind 65
= 9521 1
subst 22902 0 48 5120 22682
mp 22900 22901 22903
= 21519 1
= 22739 1
spec 62 1 2191
spec 61 5 22907
subst 5234 5229 5232 22908 5254
= 22739 42
refl 22737
law 22911
subst 22910 59 64 2191 22912
subst 22906 5232 5229 22909 22913
subst 22905 22737 5229 22914 22744
intro 22915
gen 22916
mp 22899 22904 22917
gen 22918
mp 67 22896 22919
intro 22920
* 6 208
+ 236 208
= 22922 22923
imp 61 22924
all 22925
+ 22678 0
= 20468 22927
ind 61
= 20472 1
+ 9521 0
= 1 22931
add0 22678
law 22933
refl 22927
law 22935
subst 22932 22927 22678 22934 22936
subst 2829 22678 22927 22937 22715
subst 22930 0 22927 22938 20476
mp 22928 22929 22939
* 183 6
= 22941 1
+ 9283 183
= 22943 1
+ 60 6
+ 69 5
+ 22946 183
= 22947 1
+ 60 5
s 22949
+ 22946 17
s 22951
= 22952 1
+ 22737 1
s 22954
+ 22739 5
s 22956
= 22957 1
+ 22737 208
+ 22739 6
= 22960 21928
refl 22959
law 22962
subst 22961 22737 236 22747 22963
= 1 22960
addS 22737 1
law 22966
subst 22965 22959 22955 22967 22963
subst 22958 22959 22923 22964 22968
= 22952 208
+ 22946 1
+ 1202 5
= 22971 22972
+ 839 1
+ 1402 5
= 22974 22975
all 22976
spec 29 59 2191
spec 22977 1 22978
spec 22973 5 22979
refl 22950
law 22981
subst 22970 22949 22954 22980 22982
subst 22953 22955 22923 22969 22983
addS 60 5
law 22985
subst 22948 22950 22923 22984 22986
= 22943 21932
subst 22988 58 60 2191 20592
subst 22944 22945 22923 22987 22989
mulS 6 1
law 22991
subst 22942 20590 22923 22990 22992
intro 22993
gen 22994
mp 22926 22940 22995
gen 22996
mp 63 22921 22997
intro 22998
* 51 208
= 23000 208
imp 56 23001
all 23002
= 19291 0
ind 56
mp 23004 23005 19369
* 51 6
= 23007 1
+ 55 51
+ 372 51
= 23010 1
+ 55 0
s 23012
+ 372 0
s 23014
= 23015 1
subst 3683 55 1 2191 3685
= 23015 208
add0 55
law 23019
refl 23013
law 23021
subst 23018 23012 55 23020 23022
subst 23016 3652 208 23017 23023
addS 55 0
law 23025
subst 23011 23013 208 23024 23026
mulS 51 1
law 23028
subst 23008 23009 208 23027 23029
intro 23030
gen 23031
mp 23003 23006 23032
mp 57 22999 23033
intro 23034
= 4344 1
+ 22678 1
+ 9521 5
= 23038 1
= 23038 13
refl 23037
law 23041
subst 23040 22678 0 22682 23042
subst 23039 2 1 8958 23043
mulS 1 0
law 23045
subst 23036 23037 1 23044 23046
gen 23047
mp 54 23035 23048
intro 23049
* 0 208
= 23051 0
imp 49 23052
all 23053
= 1897 0
ind 49
mp 23055 23056 4500
* 0 6
= 23058 1
+ 48 0
+ 3498 0
= 23061 1
add0 48
law 23063
subst 23062 48 0 2191 23064
mulS 0 1
law 23066
subst 23059 23060 0 23065 23067
intro 23068
gen 23069
mp 23054 23057 23070
mp 50 23050 23071
intro 23072
= 128 25
imp 23074 19594
= 143 8
imp 23076 9028
all 23077
spec 40 17 2191
spec 23078 5 23079
spec 23075 1 23080
= 150 1
= 10413 1
spec 14 5 3663
subst 23083 13 8 23084 2191
subst 23082 42 8 23085 10448
mp 36 23081 23086
intro 23087
gen 23088
gen 23089
gen 23090
mp 47 23073 23091
intro 23092
+ 17 208
= 23094 21719
imp 23095 37
imp 38 23096
all 23097
= 3669 2338
imp 23099 119
ind 38
subst 22647 2338 1 3673 2191
subst 1449 3669 1 23102 5743
intro 23103
mp 23100 23101 23104
= 21976 9
inj 25 8
law 23107
+ 127 6
= 23109 1
subst 23110 21719 9 21737 2191
= 1 23109
addS 17 1
law 23113
refl 23094
law 23115
subst 23112 23094 21976 23114 23116
subst 21979 23094 9 23111 23117
mp 23106 23108 23118
mp 36 2191 23119
intro 23120
intro 23121
gen 23122
mp 23098 23105 23123
gen 23124
gen 23125
mp 41 23093 23126
intro 23127
+ 127 18
= 23129 1
+ 1691 5
= 23131 1
+ 10858 1
+ 10974 1
= 23134 15715
spec 14985 17 14986
spec 23135 1 23136
= 23131 13
spec 5167 5 5168
refl 19
law 23140
subst 23138 18 10858 23139 23141
subst 23132 23133 31 23137 23142
= 1 23131
+ 1691 1
= 23145 15714
spec 6269 5 6270
spec 23146 1 23147
subst 23144 19 20 23148 23141
subst 23130 19 31 23143 23149
gen 23150
gen 23151
gen 23152
mp 35 23128 23153
intro 23154
+ 17 13
+ 150 17
= 1 23157
spec 6269 1 6270
spec 14984 5 23159
refl 26
law 23161
subst 23158 26 23156 23160 23162
= 23129 128
refl 20
law 23165
subst 23164 8 13 10880 23166
subst 23130 23156 26 23163 23167
subst 23132 20 26 23168 23148
gen 23169
gen 23170
gen 23171
mp 30 23155 23172
intro 23173
+ 18 208
+ 17 21719
= 23175 23176
imp 21 23177
all 23178
+ 8 0
+ 5 2338
= 23180 23181
ind 21
+ 18 0
= 23184 1
= 18 25
= 1 3669
refl 2338
law 23188
subst 23187 2338 1 3673 23189
refl 8
law 23191
subst 23186 1 2338 23190 23192
add0 8
law 23194
subst 23185 8 23181 23193 23195
mp 23182 23183 23196
+ 1691 6
= 23198 1
s 19
s 23131
= 23201 1
s 20
s 23129
= 23204 1
+ 17 9
+ 127 21732
= 23207 128
refl 23206
law 23209
subst 23208 9 21719 21740 23210
= 1 23207
addS 17 8
law 23213
subst 23212 23206 23203 23214 23210
subst 23205 23206 23176 23211 23215
= 23201 208
refl 23200
law 23218
subst 23217 19 20 2191 23219
subst 23202 23203 23176 23216 23220
addS 18 1
law 23222
subst 23199 23200 23176 23221 23223
intro 23224
gen 23225
mp 23179 23197 23226
gen 23227
gen 23228
mp 24 23174 23229
intro 23230
= 21719 17435
imp 14 23232
all 23233
= 2338 2
ind 14
= 1 10914
refl 2
law 23238
subst 23237 2 1 8958 23239
subst 22645 1 2 23240 3673
mp 23235 23236 23241
s 13
= 1 17438
spec 11 1 2191
spec 10 5 23245
subst 23244 17435 23243 23246 17482
= 21732 208
refl 9
law 23249
subst 23248 8 13 2191 23250
subst 21733 23243 17435 23247 23251
subst 21940 9 17435 23252 21737
intro 23253
gen 23254
mp 23234 23242 23255
gen 23256
mp 16 23231 23257
intro 23258
+ 6 208
s 21719
= 23260 23261
imp 10 23262
all 23263
+ 208 0
= 23265 3668
ind 10
+ 6 0
= 23268 1
subst 21881 1 2338 23190 21903
add0 208
law 23271
subst 23269 208 3668 23270 23272
mp 23266 23267 23273
+ 183 6
= 23275 1
s 7
s 17441
= 23278 1
s 9
s 21732
= 23281 208
refl 23280
law 23283
subst 23282 9 21719 21740 23284
= 23278 208
refl 23277
law 23287
subst 23286 7 9 2191 23288
subst 23279 23280 23261 23285 23289
addS 6 1
law 23291
subst 23276 23277 23261 23290 23292
intro 23293
gen 23294
mp 23264 23274 23295
gen 23296
mp 12 23259 23297
intro 23298
+ 0 208
= 23300 208
imp 3 23301
all 23302
= 4495 0
ind 3
mp 23304 23305 4497
+ 0 6
= 23307 1
s 2
s 10914
= 23310 208
refl 23309
law 23312
subst 23311 2 1 2191 23313
addS 0 1
law 23315
subst 23308 23309 208 23314 23316
intro 23317
gen 23318
mp 23303 23306 23319
mp 4 23299 23320"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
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
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 5 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = ((Nat.succ (Nat.succ 0)) * n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = ((Nat.succ (Nat.succ 0)) * n2)))))))) :=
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
