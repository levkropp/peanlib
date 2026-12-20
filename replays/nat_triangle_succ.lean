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
v n5
+ 4 1
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 1 11
v n4
+ 13 1
= 12 14
imp 10 15
+ 5 2
= 17 1
imp 18 7
all 19
imp 20 7
= 11 0
imp 21 22
imp 23 7
imp 16 24
imp 25 7
s 1
= 27 0
v n2
= 29 0
imp 28 30
= 3 27
imp 32 7
all 33
imp 34 7
v n1
s 36
+ 37 2
= 38 27
imp 39 7
all 40
imp 41 7
* 27 11
+ 43 2
* 5 13
= 44 45
imp 46 7
imp 42 47
imp 48 7
imp 49 7
all 50
imp 51 7
imp 35 52
imp 53 7
imp 31 54
imp 55 7
= 3 4
imp 57 7
all 58
imp 59 7
+ 1 36
= 61 13
imp 60 62
+ 4 2
= 64 1
imp 65 7
all 66
imp 67 7
= 36 0
imp 68 69
imp 70 7
imp 63 71
imp 72 7
= 2 0
imp 28 74
* 27 36
+ 76 2
* 4 29
= 77 78
imp 79 7
imp 42 80
imp 81 7
imp 82 7
all 83
imp 84 7
imp 35 85
imp 86 7
imp 75 87
imp 88 7
+ 2 13
= 29 90
imp 89 91
imp 73 92
imp 56 93
imp 26 94
all 95
all 96
all 97
all 98
all 99"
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
= 374 234
imp 2043 89
all 2044
imp 2045 89
* 127 112
+ 2047 17
= 2048 234
imp 2049 89
imp 2046 2050
imp 2051 89
= 7 234
imp 2053 89
all 2054
imp 2055 89
* 127 5
+ 2057 1
= 2058 234
imp 2059 89
imp 2056 2060
imp 2061 89
= 112 5
= 17 1
imp 2064 89
imp 2063 2065
imp 2066 89
imp 2062 2067
imp 2052 2068
all 2069
all 2070
all 2071
all 2072
all 2073
all 2074
= 17 0
imp 2076 1461
= 7 127
imp 2078 89
all 2079
imp 2080 89
+ 572 1
= 2082 127
imp 2083 89
imp 2081 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 716 2089
imp 2090 89
imp 2077 2091
imp 2092 89
imp 2076 191
+ 148 1
= 2095 127
imp 2096 89
imp 2081 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 716 2102
imp 2103 89
imp 2094 2104
imp 2105 89
imp 2106 104
imp 2093 2107
all 2108
all 2109
all 2110
all 2111
+ 69 1
= 2113 112
imp 2114 89
imp 646 2115
imp 2116 89
imp 2117 2093
all 2118
all 2119
all 2120
all 2121
imp 1977 191
imp 2007 1951
imp 2124 89
imp 2125 89
imp 1983 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 1982 2140
imp 2141 89
imp 2123 2142
imp 2143 89
* 373 5
* 1 168
= 2145 2146
imp 2144 2147
imp 1844 2148
all 2149
all 2150
all 2151
all 2152
imp 1460 2076
* 59 375
= 2155 17
imp 2156 89
imp 403 2157
imp 2158 89
imp 2159 89
imp 1538 2160
imp 2161 89
imp 2162 89
imp 1503 2163
imp 2164 89
imp 2165 89
imp 1468 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 1466 2180
imp 2181 89
imp 2154 2182
imp 2183 89
imp 1572 1461
imp 1614 1544
imp 2186 89
imp 2187 89
imp 1503 2188
imp 2189 89
imp 2190 89
imp 1579 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 1577 2205
imp 2206 89
imp 2185 2207
imp 2208 89
imp 1466 1767
+ 234 1
= 2211 127
imp 2212 89
all 2213
imp 2214 89
imp 2215 191
imp 2216 89
imp 2210 2217
imp 2218 89
* 5 373
= 2220 70
imp 2219 2221
imp 2209 2222
imp 2184 2223
all 2224
all 2225
all 2226
all 2227
all 2228
= 7 51
imp 2230 89
all 2231
imp 2232 89
imp 2233 191
+ 51 112
= 2235 127
= 169 51
imp 2237 89
all 2238
imp 2239 89
imp 2240 292
all 2241
all 2242
* 236 5
s 2244
= 336 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 127
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 2243 2259
imp 2260 89
imp 2261 89
imp 252 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 1618
imp 2271 89
imp 2272 89
imp 1258 2273
imp 2274 89
imp 2275 89
imp 2236 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 469 2290
imp 2291 89
imp 2234 2292
imp 2293 89
all 2294
= 336 236
imp 2296 89
all 2297
imp 2298 89
imp 2299 2076
= 237 127
imp 2301 89
all 2302
imp 2303 89
+ 236 112
= 2305 337
= 169 236
imp 2307 89
all 2308
imp 2309 89
imp 2310 292
all 2311
all 2312
s 236
* 2314 5
s 2315
= 336 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 127
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
imp 2329 89
imp 2313 2330
imp 2331 89
imp 2332 89
imp 252 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 2160
imp 2342 89
imp 2343 89
imp 1796 2344
imp 2345 89
imp 2346 89
imp 2306 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2304 2361
imp 2362 89
imp 2300 2363
imp 2364 89
+ 51 5
= 2366 112
imp 583 2367
= 128 51
imp 2369 89
all 2370
imp 2371 89
imp 2372 1461
imp 2373 89
imp 2368 2374
imp 2375 89
= 236 0
imp 2377 191
= 456 236
imp 2379 89
all 2380
imp 2381 89
= 7 236
imp 2383 89
all 2384
imp 2385 89
+ 2244 1
= 2387 146
imp 2388 89
imp 2386 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2382 2394
imp 2395 89
imp 2378 2396
imp 2397 89
imp 2398 2064
imp 2376 2399
imp 2365 2400
all 2401
all 2402
all 2403
all 2404
+ 376 1
= 2406 236
imp 2407 89
all 2408
imp 2409 89
imp 2410 191
= 237 375
imp 2412 89
all 2413
imp 2414 89
= 2305 327
= 297 1159
imp 2417 89
all 2418
imp 2419 89
+ 1164 234
= 17 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2428 89
imp 1155 2429
imp 2430 89
imp 2431 89
imp 252 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2341 1618
imp 2441 89
imp 2442 89
imp 2440 2443
imp 2444 89
imp 2445 89
imp 2416 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2415 2460
imp 2461 89
imp 2411 2462
imp 2463 89
imp 2464 89
all 2465
= 1097 17
imp 2467 89
all 2468
imp 2469 89
imp 2470 191
= 25 337
imp 2472 89
all 2473
imp 2474 89
= 1033 253
imp 1147 1735
imp 2477 89
imp 2478 89
imp 2476 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2475 2493
imp 2494 89
imp 2471 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
hyp
spec 2041 127 2501
spec 2500 236 2502
+ 5 234
= 112 2504
= 127 1
+ 17 375
= 1104 2507
= 1 5
imp 2377 1461
* 236 17
+ 2511 1
* 375 112
= 2512 2513
imp 2514 89
imp 2386 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2382 2520
imp 2521 89
imp 2510 2522
imp 2523 89
= 456 375
imp 2525 89
all 2526
imp 2527 89
+ 51 17
= 2529 234
imp 2528 2530
= 1104 51
imp 2532 89
all 2533
imp 2534 89
imp 2535 2076
imp 2536 89
imp 2531 2537
imp 2538 89
= 1097 236
imp 2540 89
all 2541
imp 2542 89
imp 2543 1461
= 237 337
imp 2545 89
all 2546
imp 2547 89
= 2305 253
imp 2341 1544
imp 2550 89
imp 2551 89
imp 1147 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2548 2569
imp 2570 89
imp 2544 2571
imp 2572 89
= 456 337
imp 2574 89
all 2575
imp 2576 89
= 2235 375
imp 2577 2578
+ 337 1
= 2580 51
imp 2581 89
all 2582
imp 2583 89
= 112 0
imp 2584 2585
imp 2586 89
imp 2579 2587
imp 2588 89
* 337 127
= 2387 2590
imp 2591 89
imp 2386 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2382 2597
imp 2598 89
imp 2378 2599
imp 2600 89
imp 2601 104
imp 2589 2602
imp 2573 2603
+ 299 1
= 2605 236
imp 2606 89
all 2607
imp 2608 89
imp 2609 2076
= 237 298
imp 2611 89
all 2612
imp 2613 89
= 2305 1035
v n16
= 169 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 292
all 2621
all 2622
s 1148
* 2624 5
s 2625
= 297 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 234
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
imp 2639 89
imp 2623 2640
imp 2641 89
imp 2642 89
imp 252 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 2344
imp 2652 89
imp 2653 89
imp 2615 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2614 2668
imp 2669 89
imp 2610 2670
imp 2671 89
= 456 298
imp 2673 89
all 2674
imp 2675 89
= 2366 337
imp 2676 2677
+ 298 1
= 2679 51
imp 2680 89
all 2681
imp 2682 89
imp 2683 1461
imp 2684 89
imp 2678 2685
imp 2686 89
* 298 17
= 2387 2688
imp 2689 89
imp 2386 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2382 2695
imp 2696 89
imp 2378 2697
imp 2698 89
imp 2699 2064
imp 2687 2700
imp 2672 2701
all 2702
+ 1043 1
= 2704 236
imp 2705 89
all 2706
imp 2707 89
imp 2708 2076
= 237 327
imp 2710 89
all 2711
imp 2712 89
= 2305 1156
v n17
= 169 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 292
all 2720
all 2721
s 1111
* 2723 5
s 2724
= 297 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 234
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2722 2739
imp 2740 89
imp 2741 89
imp 252 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 2344
imp 2751 89
imp 2752 89
imp 2714 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2713 2767
imp 2768 89
imp 2709 2769
imp 2770 89
= 456 327
imp 2772 89
all 2773
imp 2774 89
= 2366 298
imp 2775 2776
+ 327 1
= 2778 51
imp 2779 89
all 2780
imp 2781 89
imp 2782 1461
imp 2783 89
imp 2777 2784
imp 2785 89
* 327 17
= 2387 2787
imp 2788 89
imp 2386 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2382 2794
imp 2795 89
imp 2378 2796
imp 2797 89
imp 2798 2064
imp 2786 2799
imp 2771 2800
all 2801
all 2802
spec 2404 234 2501
spec 2803 1 2804
spec 2703 17 2805
spec 2604 5 2806
mp 2464 2807 2501
mp 2539 2808 2501
mp 2524 2809 2501
refl 1
law 2811
subst 2509 1 5 2810 2812
+ 1 375
= 1104 2814
spec 15 234 2501
spec 2815 5 2816
subst 2508 5 1 2813 2817
+ 375 5
= 1 2819
imp 2377 2585
* 236 127
+ 2822 1
+ 375 51
* 2824 234
= 2823 2825
imp 2826 89
imp 2386 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2382 2832
imp 2833 89
imp 2821 2834
imp 2835 89
= 456 2824
imp 2837 89
all 2838
imp 2839 89
+ 51 127
+ 234 51
= 2841 2842
imp 2840 2843
+ 2824 1
= 2845 51
imp 2846 89
all 2847
imp 2848 89
imp 2849 1102
imp 2850 89
imp 2844 2851
imp 2852 89
s 2824
+ 2854 1
= 2855 236
imp 2856 89
all 2857
imp 2858 89
= 2211 0
imp 2859 2860
= 237 2824
imp 2862 89
all 2863
imp 2864 89
+ 327 51
= 2305 2866
+ 1148 51
= 169 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 292
all 2873
all 2874
+ 1156 51
s 2876
* 2877 5
s 2878
= 297 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 234
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
imp 2892 89
imp 2875 2893
imp 2894 89
imp 2895 89
imp 252 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
+ 327 127
* 59 2905
= 2906 17
imp 2907 89
imp 403 2908
imp 2909 89
imp 2910 89
imp 2341 2911
imp 2912 89
imp 2913 89
imp 2904 2914
imp 2915 89
imp 2916 89
imp 2867 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2865 2931
imp 2932 89
imp 2861 2933
imp 2934 89
+ 337 51
s 2936
+ 2937 1
= 2938 236
imp 2939 89
all 2940
imp 2941 89
= 2819 0
imp 2942 2943
= 237 2936
imp 2945 89
all 2946
imp 2947 89
+ 253 51
= 2305 2949
+ 1111 51
= 169 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 292
all 2956
all 2957
+ 1119 51
s 2959
* 2960 5
s 2961
= 297 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 234
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 89
imp 2958 2976
imp 2977 89
imp 2978 89
imp 252 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 253 234
* 59 2988
= 2989 17
imp 2990 89
imp 403 2991
imp 2992 89
imp 2993 89
imp 2341 2994
imp 2995 89
imp 2996 89
imp 2987 2997
imp 2998 89
imp 2999 89
imp 2950 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2948 3014
imp 3015 89
imp 2944 3016
imp 3017 89
= 456 2936
imp 3019 89
all 3020
imp 3021 89
+ 51 234
= 3023 2824
imp 3022 3024
+ 2936 1
= 3026 51
imp 3027 89
all 3028
imp 3029 89
= 234 0
imp 3030 3031
imp 3032 89
imp 3025 3033
imp 3034 89
* 2936 375
= 2387 3036
imp 3037 89
imp 2386 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 2382 3043
imp 3044 89
imp 2378 3045
imp 3046 89
= 2819 1
imp 3047 3048
imp 3035 3049
imp 3018 3050
+ 298 51
s 3052
+ 3053 1
= 3054 236
imp 3055 89
all 3056
imp 3057 89
+ 337 17
= 3059 0
imp 3058 3060
= 237 3052
imp 3062 89
all 3063
imp 3064 89
+ 1035 51
= 2305 3066
+ 2616 51
= 169 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 292
all 3073
all 3074
s 2868
* 3076 5
s 3077
= 297 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 234
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
imp 3091 89
imp 3075 3092
imp 3093 89
imp 3094 89
imp 252 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
+ 1035 375
* 59 3104
= 3105 17
imp 3106 89
imp 403 3107
imp 3108 89
imp 3109 89
imp 2341 3110
imp 3111 89
imp 3112 89
imp 3103 3113
imp 3114 89
imp 3115 89
imp 3067 3116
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
imp 3065 3130
imp 3131 89
imp 3061 3132
imp 3133 89
= 456 3052
imp 3135 89
all 3136
imp 3137 89
= 2366 2936
imp 3138 3139
+ 3052 1
= 3141 51
imp 3142 89
all 3143
imp 3144 89
imp 3145 1461
imp 3146 89
imp 3140 3147
imp 3148 89
* 3052 17
= 2387 3150
imp 3151 89
imp 2386 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 2382 3157
imp 3158 89
imp 2378 3159
imp 3160 89
= 3059 1
imp 3161 3162
imp 3149 3163
imp 3134 3164
all 3165
s 2866
+ 3167 1
= 3168 236
imp 3169 89
all 3170
imp 3171 89
imp 3172 2076
= 237 2866
imp 3174 89
all 3175
imp 3176 89
= 2305 2876
+ 2715 51
= 169 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 292
all 3184
all 3185
s 2951
* 3187 5
s 3188
= 297 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 234
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3186 3203
imp 3204 89
imp 3205 89
imp 252 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 2344
imp 3215 89
imp 3216 89
imp 3178 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3177 3231
imp 3232 89
imp 3173 3233
imp 3234 89
= 456 2866
imp 3236 89
all 3237
imp 3238 89
= 2366 3052
imp 3239 3240
+ 2866 1
= 3242 51
imp 3243 89
all 3244
imp 3245 89
imp 3246 1461
imp 3247 89
imp 3241 3248
imp 3249 89
* 2866 17
= 2387 3251
imp 3252 89
imp 2386 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 2382 3258
imp 3259 89
imp 2378 3260
imp 3261 89
imp 3262 2064
imp 3250 3263
imp 3235 3264
all 3265
all 3266
spec 2404 2842 2501
spec 3267 2211 3268
spec 3166 127 3269
spec 3051 112 3270
imp 2386 2943
= 237 5
imp 3273 89
all 3274
imp 3275 89
= 2305 127
imp 1258 2997
imp 3278 89
imp 3279 89
imp 3277 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3276 3294
imp 3295 89
imp 3272 3296
imp 3297 89
= 376 1
= 1 2824
spec 2815 51 2816
refl 2842
law 3302
subst 3300 2842 3023 3301 3303
= 2824 1
+ 234 0
s 3306
+ 375 0
s 3308
= 3309 193
add0 234
law 3311
refl 3307
law 3313
subst 3310 3306 234 3312 3314
addS 234 0
law 3316
subst 3305 3307 296 3315 3317
subst 3300 2842 296 3318 3303
subst 3299 2842 3023 3301 3319
subst 3299 3023 2842 3304 3320
= 2406 51
imp 3322 89
all 3323
imp 3324 89
imp 3325 3031
= 2235 327
* 59 327
= 3328 17
imp 3329 89
imp 403 3330
imp 3331 89
imp 3332 89
imp 2270 3333
imp 3334 89
imp 3335 89
imp 2440 3336
imp 3337 89
imp 3338 89
imp 3327 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 2528 3353
imp 3354 89
imp 3326 3355
imp 3356 89
= 1097 51
imp 3358 89
all 3359
imp 3360 89
= 375 0
imp 3361 3362
= 2235 253
* 59 253
= 3365 17
imp 3366 89
imp 403 3367
imp 3368 89
imp 3369 89
imp 2270 3370
imp 3371 89
imp 3372 89
imp 1147 3373
imp 3374 89
imp 3375 89
imp 3364 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 2577 3390
imp 3391 89
imp 3363 3392
imp 3393 89
imp 2543 191
imp 1147 2443
imp 3396 89
imp 3397 89
imp 2549 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 2548 3412
imp 3413 89
imp 3395 3414
imp 3415 89
s 338
+ 3417 1
= 3418 236
imp 3419 89
all 3420
imp 3421 89
= 1104 0
imp 3422 3423
= 237 338
imp 3425 89
all 3426
imp 3427 89
= 2305 1511
= 169 2723
imp 3430 89
all 3431
imp 3432 89
imp 3433 292
all 3434
all 3435
s 1120
* 3437 5
s 3438
= 297 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 234
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
imp 3452 89
imp 3436 3453
imp 3454 89
imp 3455 89
imp 252 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
+ 253 127
* 59 3465
= 3466 17
imp 3467 89
imp 403 3468
imp 3469 89
imp 3470 89
imp 2341 3471
imp 3472 89
imp 3473 89
imp 3464 3474
imp 3475 89
imp 3476 89
imp 3429 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3428 3491
imp 3492 89
imp 3424 3493
imp 3494 89
imp 3416 3495
imp 3394 3496
= 2605 51
imp 3498 89
all 3499
imp 3500 89
imp 3501 1461
= 2235 1035
imp 2270 1544
imp 3504 89
imp 3505 89
imp 2651 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 2676 3523
imp 3524 89
imp 3502 3525
imp 3526 89
imp 2609 191
imp 2651 2443
imp 3529 89
imp 3530 89
imp 2615 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 2614 3545
imp 3546 89
imp 3528 3547
imp 3548 89
s 299
+ 3550 1
= 3551 236
imp 3552 89
all 3553
imp 3554 89
imp 3555 216
= 237 299
imp 3557 89
all 3558
imp 3559 89
= 2305 1476
s 2616
= 169 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 292
all 3567
all 3568
s 2624
* 3570 5
s 3571
= 297 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 234
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
imp 3569 3586
imp 3587 89
imp 3588 89
imp 252 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 2341 1692
imp 3598 89
imp 3599 89
imp 3597 3600
imp 3601 89
imp 3602 89
imp 3561 3603
imp 3604 89
imp 3605 89
all 3606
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
imp 3560 3617
imp 3618 89
imp 3556 3619
imp 3620 89
imp 3549 3621
imp 3527 3622
all 3623
= 2704 112
imp 3625 89
all 3626
imp 3627 89
imp 3628 1461
= 113 327
imp 3630 89
all 3631
imp 3632 89
= 1771 1156
imp 2750 1823
imp 3635 89
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3633 3651
imp 3652 89
imp 3629 3653
imp 3654 89
= 2704 373
imp 3656 89
all 3657
imp 3658 89
imp 3659 191
= 374 327
imp 3661 89
all 3662
imp 3663 89
= 1912 1156
imp 2750 1951
imp 3666 89
imp 3667 89
imp 3665 3668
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
imp 3679 89
all 3680
imp 3681 89
imp 3664 3682
imp 3683 89
imp 3660 3684
imp 3685 89
+ 1921 1
= 3687 373
imp 3688 89
all 3689
imp 3690 89
imp 3691 216
= 374 1043
imp 3693 89
all 3694
imp 3695 89
= 1912 1157
s 2715
= 169 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 292
all 3703
all 3704
s 2723
* 3706 5
s 3707
= 297 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 234
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
imp 3721 89
imp 3705 3722
imp 3723 89
imp 3724 89
imp 252 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 2010
imp 3734 89
imp 3735 89
imp 3697 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3696 3750
imp 3751 89
imp 3692 3752
imp 3753 89
imp 3686 3754
imp 3655 3755
all 3756
all 3757
spec 2036 234 2501
spec 3758 51 3759
spec 3624 234 3760
spec 3497 1 3761
spec 2294 234 2501
mp 3357 3762 3763
mp 2464 3764 2501
subst 3298 296 2842 3321 3765
mp 2935 3271 3766
mp 2853 3767 2501
mp 2836 3768 2501
refl 2211
law 3770
subst 2820 2211 112 3769 3771
subst 2506 2211 2504 2818 3772
mp 2505 2501 3773
intro 3774
gen 3775
mp 2466 2503 3776
intro 3777
dne 3778
intro 3779
intro 3780
intro 3781
intro 3782
gen 3783
gen 3784
gen 3785
gen 3786
gen 3787
intro 3788
imp 2377 2076
* 236 112
+ 3791 1
= 3792 146
imp 3793 89
imp 2386 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 2382 3799
imp 3800 89
imp 3790 3801
imp 3802 89
* 234 112
= 2823 3804
imp 3805 89
imp 2386 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2382 3811
imp 3812 89
imp 2821 3813
imp 3814 89
= 2387 3804
imp 3816 89
imp 2386 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 2382 3822
imp 3823 89
imp 2378 3824
imp 3825 89
= 112 1
imp 3826 3827
imp 3815 3828
* 375 127
= 2512 3830
imp 3831 89
imp 2386 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 2382 3837
imp 3838 89
imp 2510 3839
imp 3840 89
= 2387 3830
imp 3842 89
imp 2386 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 2382 3848
imp 3849 89
imp 2378 3850
imp 3851 89
imp 3852 104
imp 3841 3853
all 3854
* 337 234
= 2082 3856
imp 3857 89
imp 2081 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 716 3863
imp 3864 89
imp 2077 3865
imp 3866 89
= 2095 3856
imp 3868 89
imp 2081 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 716 3874
imp 3875 89
imp 2094 3876
imp 3877 89
imp 3878 104
imp 3867 3879
all 3880
all 3881
spec 2111 148 2501
spec 3882 236 3883
spec 3855 17 3884
spec 3829 1 3885
+ 2511 0
= 3887 148
imp 3888 89
imp 2382 3889
imp 3890 89
imp 3796 3815
imp 3819 3841
all 3893
= 2113 3830
imp 3895 89
imp 646 3896
imp 3897 89
imp 3898 3867
all 3899
all 3900
spec 2121 148 2501
spec 3901 236 3902
spec 3894 17 3903
spec 3892 0 3904
spec 460 51 2501
mp 2382 2501 3906
+ 3791 0
= 3908 1
= 3791 1
* 17 236
= 336 51
imp 3912 89
all 3913
imp 3914 89
imp 3915 2585
= 2235 337
* 59 337
= 3918 17
imp 3919 89
imp 403 3920
imp 3921 89
imp 3922 89
imp 2270 3923
imp 3924 89
imp 3925 89
imp 1796 3926
imp 3927 89
imp 3928 89
imp 3917 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 583 3943
imp 3944 89
imp 3916 3945
imp 3946 89
= 297 51
imp 3948 89
all 3949
imp 3950 89
imp 3951 1102
= 456 234
imp 3953 89
all 3954
imp 3955 89
= 2235 298
imp 2270 1190
imp 3958 89
imp 3959 89
imp 1503 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3956 3977
imp 3978 89
imp 3952 3979
imp 3980 89
= 297 236
imp 3982 89
all 3983
imp 3984 89
imp 3985 2585
= 237 234
imp 3987 89
all 3988
imp 3989 89
= 2305 298
imp 2341 3923
imp 3992 89
imp 3993 89
imp 1503 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 3990 4011
imp 4012 89
imp 3986 4013
imp 4014 89
imp 3956 580
= 2211 51
imp 4017 89
all 4018
imp 4019 89
imp 4020 191
imp 4021 89
imp 4016 4022
imp 4023 89
* 112 236
* 127 1
= 4025 4026
imp 4024 4027
imp 4015 4028
imp 3981 4029
imp 2410 1461
imp 2440 2552
imp 4032 89
imp 4033 89
imp 2416 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 2415 4048
imp 4049 89
imp 4031 4050
imp 4051 89
imp 2528 3953
imp 2535 191
imp 4054 89
imp 4053 4055
imp 4056 89
* 5 236
* 234 1
= 4058 4059
imp 4057 4060
imp 4052 4061
imp 3357 4062
all 4063
imp 3361 2076
imp 2270 2160
imp 4066 89
imp 4067 89
imp 1147 4068
imp 4069 89
imp 4070 89
imp 3364 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 2577 4085
imp 4086 89
imp 4065 4087
imp 4088 89
imp 2577 2525
imp 2584 191
imp 4091 89
imp 4090 4092
imp 4093 89
= 4058 70
imp 4094 4095
imp 2573 4096
imp 4089 4097
all 4098
all 4099
= 2605 127
imp 4101 89
all 4102
imp 4103 89
imp 4104 2076
= 128 298
imp 4106 89
all 4107
imp 4108 89
= 1467 1035
imp 2651 2163
imp 4111 89
imp 4112 89
imp 4110 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4109 4127
imp 4128 89
imp 4105 4129
imp 4130 89
= 2605 335
imp 4132 89
all 4133
imp 4134 89
imp 4135 1461
= 336 298
imp 4137 89
all 4138
imp 4139 89
= 1578 1035
imp 2651 2188
imp 4142 89
imp 4143 89
imp 4141 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4140 4158
imp 4159 89
imp 4136 4160
imp 4161 89
= 113 337
imp 4109 4163
= 2679 127
imp 4165 89
all 4166
imp 4167 89
imp 4168 191
imp 4169 89
imp 4164 4170
imp 4171 89
imp 4172 2221
imp 4162 4173
imp 4131 4174
all 4175
all 4176
all 4177
spec 2228 112 2501
spec 4178 51 4179
spec 4100 112 4180
spec 4064 17 4181
spec 4030 5 4182
spec 2294 112 2501
mp 3947 4183 4184
mp 2365 4185 2501
mp 2376 4186 2501
+ 17 17
= 1 4025
= 4025 1
+ 51 51
* 17 4191
* 112 4191
= 4193 1
* 17 51
+ 4195 4195
* 112 51
+ 4197 4197
= 4198 1
+ 17 4195
+ 112 4197
= 4201 113
spec 53 17 2501
refl 4200
law 4204
subst 4202 4195 17 4203 4205
+ 1 4197
= 4198 4207
refl 4196
law 4209
subst 4208 4195 17 4203 4210
subst 4199 4200 4188 4206 4211
* 112 456
+ 4197 478
= 4213 4214
* 127 8
+ 2057 4026
= 4216 4217
all 4218
spec 74 17 2501
spec 4219 51 4220
spec 4215 51 4221
subst 4194 4196 4188 4212 4222
= 4025 478
= 1 4191
= 4191 1
+ 51 0
s 4227
= 4228 193
add0 51
law 4230
refl 4228
law 4232
subst 4229 4227 51 4231 4233
addS 51 0
law 4235
subst 4226 4228 236 4234 4236
refl 4191
law 4238
subst 4225 4191 236 4237 4239
refl 3911
law 4241
subst 4224 236 4191 4240 4242
subst 4190 4192 4188 4223 4243
subst 4189 3911 4188 4244 4242
* 4191 17
* 4191 112
= 4247 1
* 51 17
+ 4249 4249
* 51 112
+ 4251 4251
= 4252 1
+ 17 4249
+ 112 4251
= 4255 113
spec 56 17 2501
refl 4254
law 4258
subst 4256 4249 17 4257 4259
+ 1 4251
= 4252 4261
refl 4250
law 4263
subst 4262 4249 17 4257 4264
subst 4253 4254 4188 4260 4265
* 4191 1
+ 55 55
= 4267 4268
* 2366 1
+ 55 59
= 4270 4271
all 4272
spec 80 51 2501
spec 4273 51 4274
spec 4269 17 4275
subst 4248 4250 4188 4266 4276
* 1 112
= 3791 4278
refl 2511
law 4280
subst 4279 236 4191 4240 4281
subst 3910 4246 4188 4277 4282
subst 3910 4188 3911 4245 4283
subst 3910 3911 148 4187 4284
= 1 3791
subst 4286 2511 4188 4283 4281
+ 4188 0
add0 4188
law 4289
+ 1 0
= 3908 4291
refl 3887
law 4293
subst 4292 2511 4188 4283 4294
subst 3909 4288 4188 4290 4295
subst 3909 4188 2511 4287 4296
subst 3909 2511 148 4285 4297
mp 3888 3907 4298
intro 4299
mp 3891 3905 4300
mp 3803 3886 4301
mp 2398 4302 2501
intro 4303
intro 4304
intro 4305
gen 4306
gen 4307
gen 4308
gen 4309
mp 2405 3789 4310
intro 4311
s 6
+ 4313 1
= 4314 51
imp 4315 89
all 4316
imp 4317 89
= 193 0
imp 4318 4319
= 2235 335
= 169 1043
imp 4322 89
all 4323
imp 4324 89
imp 4325 292
all 4326
all 4327
* 3417 5
s 4329
= 297 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 234
= 17 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
imp 4343 89
imp 4328 4344
imp 4345 89
imp 4346 89
imp 252 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
* 59 335
= 4356 17
imp 4357 89
imp 403 4358
imp 4359 89
imp 4360 89
imp 2270 4361
imp 4362 89
imp 4363 89
imp 4355 4364
imp 4365 89
imp 4366 89
imp 4321 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 460 4381
imp 4382 89
imp 4320 4383
imp 4384 89
imp 2294 4385
all 4386
= 456 51
imp 4388 89
all 4389
imp 4390 89
imp 4391 231
= 456 0
imp 4393 89
all 4394
imp 4395 89
= 2235 0
= 297 239
imp 4398 89
all 4399
imp 4400 89
+ 244 234
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
imp 4409 89
imp 443 4410
imp 4411 89
imp 4412 89
imp 252 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 2270 409
imp 4422 89
imp 4423 89
imp 4421 4424
imp 4425 89
imp 4426 89
imp 4397 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4396 4441
imp 4442 89
imp 4392 4443
imp 4444 89
ind 2294
imp 469 231
imp 216 89
all 4448
imp 4449 89
= 233 0
imp 4421 412
imp 4452 89
imp 4453 89
imp 4451 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4450 4468
imp 4469 89
imp 4447 4470
imp 4471 89
imp 469 4472
spec 435 0 2501
spec 4473 51 4474
spec 92 51 2501
mp 4391 4475 4476
mp 4445 4446 4477
+ 276 1
= 4479 51
imp 4480 89
all 4481
imp 4482 89
imp 4483 191
= 456 168
imp 4485 89
all 4486
imp 4487 89
= 2235 296
= 169 1511
imp 4490 89
all 4491
imp 4492 89
imp 4493 292
all 4494
all 4495
* 3550 5
s 4497
= 297 4498
imp 4499 89
all 4500
imp 4501 89
* 1 4498
+ 4503 234
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4502 4509
imp 4510 89
imp 4511 89
imp 4496 4512
imp 4513 89
imp 4514 89
imp 252 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 2273
imp 4524 89
imp 4525 89
imp 4489 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4488 4540
imp 4541 89
imp 4484 4542
imp 4543 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2501
spec 14 51 4548
+ 5 51
= 1 4550
= 4550 1
s 4291
+ 5 0
s 4554
= 4555 193
add0 1
law 4557
refl 4553
law 4559
subst 4556 4291 1 4558 4560
addS 1 0
law 4562
subst 4552 4553 193 4561 4563
refl 4547
law 4565
subst 4551 4547 193 4564 4566
subst 4546 4547 456 4549 4567
refl 193
law 4569
subst 4545 193 456 4568 4570
imp 440 1231
= 2 17
imp 4573 89
all 4574
imp 4575 89
= 1233 234
imp 326 1291
imp 4578 89
imp 4579 89
imp 4577 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4576 4594
imp 4595 89
imp 4572 4596
imp 4597 89
imp 2240 191
= 2235 234
imp 326 2273
imp 4601 89
imp 4602 89
imp 4600 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 465 4617
imp 4618 89
imp 4599 4619
imp 4620 89
imp 4483 4393
* 59 2841
= 4623 17
imp 4624 89
imp 403 4625
imp 4626 89
imp 4627 89
imp 2270 4628
imp 4629 89
imp 4630 89
imp 4523 4631
imp 4632 89
imp 4633 89
imp 4489 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4488 4648
imp 4649 89
imp 4622 4650
imp 4651 89
imp 4621 4652
imp 4598 4653
= 374 0
imp 4655 89
all 4656
imp 4657 89
imp 4658 1461
= 2 112
imp 4660 89
all 4661
imp 4662 89
= 1233 375
imp 1282 1544
imp 4665 89
imp 4666 89
imp 1070 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4663 4684
imp 4685 89
imp 4659 4686
imp 4687 89
= 374 51
imp 4689 89
all 4690
imp 4691 89
imp 4692 191
imp 1070 2273
imp 4694 89
imp 4695 89
imp 2578 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 716 4710
imp 4711 89
imp 4693 4712
imp 4713 89
s 373
+ 4715 1
= 4716 51
imp 4717 89
all 4718
imp 4719 89
imp 4720 216
= 456 373
imp 4722 89
all 4723
imp 4724 89
= 2235 376
= 297 1923
imp 4727 89
all 4728
imp 4729 89
+ 1928 234
= 17 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 1920 4739
imp 4740 89
imp 4741 89
imp 252 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 2270 1692
imp 4751 89
imp 4752 89
imp 4750 4753
imp 4754 89
imp 4755 89
imp 4726 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4725 4770
imp 4771 89
imp 4721 4772
imp 4773 89
imp 4714 4774
imp 4688 4775
all 4776
spec 2036 1 2501
spec 2035 0 4778
spec 4777 51 4779
spec 4654 1 4780
spec 1312 1 2501
mp 1312 4781 4782
mp 2294 4783 2501
subst 4544 456 193 4571 4784
intro 4785
gen 4786
mp 4387 4478 4787
mp 2295 4312 4788
intro 4789
imp 1460 89
* 17 373
+ 2220 4792
+ 70 4792
= 4793 4794
* 17 335
+ 4796 1
= 4797 2095
= 4796 148
imp 4798 4799
* 112 296
+ 4801 1
= 4802 8
= 4801 5
imp 4803 4804
all 4805
spec 40 2220 2501
spec 4806 70 4807
spec 4800 4792 4808
* 112 335
+ 4796 4810
= 4811 1
* 18 373
+ 112 17
* 4814 335
= 4815 1
* 335 17
* 193 112
+ 148 4810
= 4818 4819
= 1 234
+ 127 5
= 1 4822
mp 2210 2501 2501
intro 4824
intro 4825
mp 2218 2501 4826
intro 4827
dne 4828
= 2406 5
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
= 8 375
imp 4835 89
all 4836
imp 4837 89
imp 4834 4838
spec 1316 127 2501
spec 4839 112 4840
mp 4791 4841 2501
mp 1466 4829 4842
refl 113
law 4844
subst 4823 113 127 4843 4845
refl 127
law 4847
subst 4821 127 113 4846 4848
s 4822
* 4850 112
= 4851 1
* 1 17
* 17 112
+ 17 4854
+ 4853 4855
= 1 4819
= 4819 1
+ 4853 4792
* 5 112
+ 4860 4810
+ 4860 1
= 4861 4862
= 4810 1
* 17 2235
* 112 2841
= 4866 1
+ 4195 4854
* 112 127
+ 4197 4869
+ 1 4869
= 4870 4871
refl 4868
law 4873
subst 4872 4195 17 4203 4874
spec 4215 112 4221
subst 4867 4868 4855 4875 4876
= 4810 478
= 335 1
+ 112 51
+ 1 127
= 128 4881
spec 15 112 2501
spec 4882 51 4883
+ 127 51
= 1 4885
= 4885 1
+ 112 0
s 4888
+ 127 0
s 4890
= 4891 193
add0 112
law 4893
refl 4889
law 4895
subst 4892 4888 112 4894 4896
addS 112 0
law 4898
subst 4887 4889 373 4897 4899
refl 4880
law 4901
subst 4886 4880 373 4900 4902
subst 4879 4880 2235 4884 4903
refl 4792
law 4905
subst 4878 373 2235 4904 4906
subst 4864 4865 4855 4877 4907
refl 4859
law 4909
subst 4863 4792 4855 4908 4910
+ 1 4810
= 4819 4912
= 478 4278
spec 66 17 2501
spec 4914 1 4915
refl 4794
law 4917
subst 4913 70 4853 4916 4918
subst 4858 4859 4856 4911 4919
subst 4857 4794 4856 4920 4918
+ 1 112
+ 51 4922
* 4923 17
+ 5 127
+ 51 4925
* 4926 112
= 4927 1
+ 4853 4854
+ 17 4929
+ 112 4862
+ 4860 113
= 4931 4932
+ 127 8
+ 5 128
= 4934 4935
all 4936
spec 34 17 2501
spec 4937 4853 4938
spec 4933 4854 4939
* 4922 17
+ 4249 4941
* 4925 112
+ 4251 4943
= 4944 1
+ 17 4941
+ 112 4943
= 4947 113
= 4943 1
+ 4853 572
+ 4860 2047
= 4951 4862
* 1 127
= 4026 4953
spec 66 112 2501
spec 4954 17 4955
refl 4950
law 4957
subst 4952 572 4854 4956 4958
* 4925 1
+ 59 4026
= 4960 4961
spec 80 1 2501
spec 79 112 4963
spec 4962 17 4964
subst 4949 4950 4929 4959 4965
refl 4946
law 4967
subst 4948 4941 4929 4966 4968
+ 1 4943
= 4944 4970
refl 4942
law 4972
subst 4971 4249 17 4257 4973
subst 4945 4946 4930 4969 4974
* 4926 1
+ 55 4960
= 4976 4977
spec 4273 4922 4274
spec 4978 17 4979
subst 4928 4942 4930 4975 4980
subst 4928 4930 4856 4940 4981
= 4851 4278
s 113
= 4850 1
+ 4922 51
+ 4925 51
= 4987 1
+ 1 2235
+ 5 456
+ 51 8
= 4990 4991
spec 34 1 2501
spec 33 51 4993
spec 4992 112 4994
+ 1 4880
+ 5 4885
= 4997 8
refl 4996
law 4999
subst 4998 4880 2235 4884 5000
+ 4925 1
= 5002 4935
spec 23 1 2501
spec 22 112 5004
spec 5003 51 5005
subst 4988 4996 4989 5001 5006
subst 4988 4989 4923 4995 5007
s 4922
= 1 4987
+ 4922 0
s 5011
+ 4925 0
s 5013
= 5014 193
add0 4922
law 5016
refl 5012
law 5018
subst 5015 5011 4922 5017 5019
addS 4922 0
law 5021
subst 4988 5012 5009 5020 5022
refl 4986
law 5024
subst 5010 4986 5009 5023 5025
= 4850 193
spec 4882 1 4883
refl 4984
law 5029
subst 5027 113 4922 5028 5030
subst 4985 5009 4986 5026 5031
subst 4985 4986 4923 5008 5032
* 4984 17
refl 5034
law 5035
subst 4983 4984 4923 5033 5036
subst 4852 4924 4856 4982 5037
subst 4852 4856 4794 4921 5038
subst 4820 113 127 4849 5039
* 296 112
= 1 5041
= 18 0
imp 1648 5043
+ 375 234
* 59 5045
= 5046 17
imp 5047 89
imp 403 5048
imp 5049 89
imp 5050 89
imp 1614 5051
imp 5052 89
imp 5053 89
imp 1685 5054
imp 5055 89
imp 5056 89
imp 1650 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 785 5071
imp 5072 89
imp 5044 5073
imp 5074 89
= 2406 234
imp 5076 89
all 5077
imp 5078 89
imp 5079 2585
= 2211 375
imp 5081 89
all 5082
imp 5083 89
+ 298 112
= 5085 327
= 336 1478
imp 5087 89
all 5088
imp 5089 89
+ 1483 127
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
imp 5098 89
imp 1475 5099
imp 5100 89
imp 5101 89
imp 252 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 3923
imp 5111 89
imp 5112 89
imp 2440 5113
imp 5114 89
imp 5115 89
imp 5086 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5084 5130
imp 5131 89
imp 5080 5132
imp 5133 89
s 376
+ 5135 1
= 5136 296
imp 5137 89
all 5138
imp 5139 89
imp 5140 191
= 297 376
imp 5142 89
all 5143
imp 5144 89
+ 299 112
= 5146 1043
= 169 2624
imp 5148 89
all 5149
imp 5150 89
imp 5151 292
all 5152
all 5153
s 1157
* 5155 5
s 5156
= 297 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 234
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
imp 5170 89
imp 5154 5171
imp 5172 89
imp 5173 89
imp 252 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
= 336 1660
imp 5183 89
all 5184
imp 5185 89
+ 1665 127
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 5194 89
imp 1657 5195
imp 5196 89
imp 5197 89
imp 252 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 1618
imp 5207 89
imp 5208 89
imp 5182 5209
imp 5210 89
imp 5211 89
imp 5147 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5145 5226
imp 5227 89
imp 5141 5228
imp 5229 89
* 1 335
= 5041 5231
imp 5230 5232
imp 5134 5233
imp 1101 1461
imp 1184 1544
imp 5236 89
imp 5237 89
imp 1147 5238
imp 5239 89
imp 5240 89
imp 1110 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 1108 5255
imp 5256 89
imp 5235 5257
imp 5258 89
= 3418 376
imp 5260 89
all 5261
imp 5262 89
imp 5263 191
= 2406 338
imp 5265 89
all 5266
imp 5267 89
+ 1043 112
= 5269 1511
= 336 5157
imp 5271 89
all 5272
imp 5273 89
+ 5162 127
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5274 5280
imp 5281 89
imp 5282 89
imp 5154 5283
imp 5284 89
imp 5285 89
imp 252 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 1618
imp 5295 89
imp 5296 89
imp 3464 5297
imp 5298 89
imp 5299 89
imp 5270 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5268 5314
imp 5315 89
imp 5264 5316
imp 5317 89
* 1 296
= 377 5319
imp 5318 5320
imp 5259 5321
all 5322
= 2605 112
imp 5324 89
all 5325
imp 5326 89
imp 5327 1461
= 113 298
imp 5329 89
all 5330
imp 5331 89
= 1771 1035
imp 2651 1823
imp 5334 89
imp 5335 89
imp 5333 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5332 5350
imp 5351 89
imp 5328 5352
imp 5353 89
= 3551 373
imp 5355 89
all 5356
imp 5357 89
imp 5358 191
= 374 299
imp 5360 89
all 5361
imp 5362 89
= 1912 1476
imp 3597 1951
imp 5365 89
imp 5366 89
imp 5364 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5363 5381
imp 5382 89
imp 5359 5383
imp 5384 89
= 339 2146
imp 5385 5386
imp 5354 5387
all 5388
all 5389
spec 2152 127 2501
spec 5390 112 5391
spec 5323 17 5392
spec 5234 18 5393
mp 2184 5394 2501
= 2406 296
imp 5396 89
all 5397
imp 5398 89
imp 5399 191
= 297 375
imp 5401 89
all 5402
imp 5403 89
= 5146 327
imp 2440 5209
imp 5406 89
imp 5407 89
imp 5405 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5404 5422
imp 5423 89
imp 5400 5424
imp 5425 89
= 113 0
imp 5140 5427
+ 337 127
* 59 5429
= 5430 17
imp 5431 89
imp 403 5432
imp 5433 89
imp 5434 89
imp 5206 5435
imp 5436 89
imp 5437 89
imp 5182 5438
imp 5439 89
imp 5440 89
imp 5147 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5145 5455
imp 5456 89
imp 5428 5457
imp 5458 89
imp 5426 5459
imp 5134 5460
= 1097 376
imp 5462 89
all 5463
imp 5464 89
imp 5465 191
= 2406 337
imp 5467 89
all 5468
imp 5469 89
= 5269 253
imp 1147 5297
imp 5472 89
imp 5473 89
imp 5471 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5470 5488
imp 5489 89
imp 5466 5490
imp 5491 89
imp 5263 216
imp 5294 1692
imp 5494 89
imp 5495 89
imp 3464 5496
imp 5497 89
imp 5498 89
imp 5270 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5268 5513
imp 5514 89
imp 5493 5515
imp 5516 89
imp 5492 5517
imp 5259 5518
all 5519
= 2605 373
imp 5521 89
all 5522
imp 5523 89
imp 5524 191
= 374 298
imp 5526 89
all 5527
imp 5528 89
= 1912 1035
imp 2651 1951
imp 5531 89
imp 5532 89
imp 5530 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5529 5547
imp 5548 89
imp 5525 5549
imp 5550 89
imp 5358 216
imp 3597 2010
imp 5553 89
imp 5554 89
imp 5364 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5363 5569
imp 5570 89
imp 5552 5571
imp 5572 89
imp 5551 5573
imp 5354 5574
all 5575
all 5576
spec 2036 127 2501
spec 5577 112 5578
spec 5520 17 5579
spec 5461 5 5580
mp 2184 5581 2501
mp 2209 5582 2501
mp 5075 5395 5583
refl 4817
law 5585
subst 5042 4817 4813 5584 5586
subst 4816 4817 4794 5040 5587
+ 4860 4855
+ 5 5589
= 1 4815
+ 5 17
* 5592 2235
+ 17 112
* 5594 2841
= 5595 1
+ 5 4860
+ 5597 4855
* 17 127
+ 17 5599
+ 5600 1
+ 5599 1
+ 17 5602
= 5601 5603
+ 112 8
= 159 5605
all 5606
spec 23 5 2501
spec 5607 4860 5608
spec 5604 4855 5609
* 5 2235
+ 5611 4865
* 17 2841
+ 5613 4866
= 5614 1
+ 5597 4865
+ 5600 4866
= 5617 5601
refl 5616
law 5619
subst 5618 4865 4855 4877 5620
+ 1 4866
= 5614 5622
= 5613 1
* 5 51
+ 5625 4860
+ 4195 5599
+ 1 5599
= 5627 5628
spec 53 5 2501
refl 5626
law 5631
subst 5629 5625 5 5630 5632
* 17 456
+ 4195 70
= 5634 5635
* 112 8
+ 148 478
= 5637 5638
all 5639
spec 74 5 2501
spec 5640 51 5641
spec 5636 112 5642
subst 5624 5626 5597 5633 5643
refl 5612
law 5645
subst 5623 5611 5597 5644 5646
subst 5615 5616 5598 5621 5647
* 5594 1
+ 70 478
= 5649 5650
* 135 1
+ 478 59
= 5652 5653
all 5654
spec 80 5 2501
spec 5655 17 5656
spec 5651 2235 5657
subst 5596 5612 5598 5648 5658
subst 5596 5598 5590 5610 5659
* 5592 373
* 5594 335
= 5662 5649
refl 5661
law 5664
subst 5663 373 2235 4904 5665
= 4815 5231
= 113 4922
spec 15 17 2501
spec 5668 5 5669
refl 4813
law 5671
subst 5667 18 5592 5670 5672
subst 4816 5661 5593 5666 5673
subst 4816 5593 5590 5660 5674
subst 5591 4813 5590 5675 5672
+ 5597 4792
+ 5600 4810
= 5678 5601
refl 5677
law 5680
subst 5679 4792 4855 4908 5681
= 4811 4912
= 4796 1
= 4796 70
refl 2220
law 5686
subst 5685 373 2235 4904 5687
subst 5684 5611 5597 5644 5688
refl 4793
law 5690
subst 5683 2220 5597 5689 5691
subst 4812 5677 5598 5682 5692
subst 4812 5598 5590 5610 5693
subst 4812 5590 4813 5676 5694
subst 4812 4813 4794 5588 5695
mp 4795 4809 5696
mp 2221 2501 5697
intro 5698
= 4796 64
= 1 112
imp 5079 191
imp 5110 1618
imp 5703 89
imp 5704 89
imp 2440 5705
imp 5706 89
imp 5707 89
imp 5086 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5084 5722
imp 5723 89
imp 5702 5724
imp 5725 89
imp 5726 191
imp 5079 5727
imp 2497 191
imp 2470 5729
all 5730
spec 1760 127 2501
spec 5731 112 5732
spec 5728 17 5733
mp 1460 5734 2501
mp 2184 5735 2501
refl 17
law 5737
subst 5701 17 0 5736 5738
* 0 5
= 5231 5740
= 1 17
imp 5426 191
imp 5399 5743
spec 5731 373 5732
spec 5744 5 5745
= 128 335
imp 5747 89
all 5748
imp 5749 89
= 2211 5
imp 5751 89
all 5752
imp 5753 89
imp 5754 4833
imp 5079 5755
= 1097 5
imp 5757 89
all 5758
imp 5759 89
imp 108 5760
imp 2470 5761
all 5762
spec 125 335 2501
spec 5763 112 5764
spec 5756 373 5765
mp 1460 5766 2501
spec 102 112 2501
mp 5750 5767 5768
mp 1572 5746 5769
mp 2209 5770 2501
refl 5
law 5772
subst 5742 5 0 5771 5773
* 0 335
= 5775 1
= 1 5740
spec 49 1 2501
refl 48
law 5779
subst 5777 48 0 5778 5780
* 0 2235
spec 49 2235 2501
= 5775 48
* 0 373
refl 5785
law 5786
subst 5784 373 2235 4904 5787
subst 5776 5782 0 5783 5788
subst 5776 0 48 5781 5789
subst 5741 0 5 5774 5790
subst 5700 0 17 5739 5791
mp 2221 2501 5792
intro 5793
mp 4791 5699 5794
intro 5795
dne 5796
intro 5797
intro 5798
intro 5799
gen 5800
gen 5801
gen 5802
gen 5803
gen 5804
mp 2229 4790 5805
intro 5806
imp 1765 89
= 297 5
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
= 8 234
imp 5814 89
all 5815
imp 5816 89
imp 5813 5817
spec 1316 112 2501
spec 5818 17 5819
mp 5808 5820 2501
= 4817 2220
= 374 301
imp 5823 89
all 5824
imp 5825 89
+ 306 112
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 295 5835
imp 5836 89
imp 5837 89
imp 252 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
spec 1031 127 2501
= 5041 4796
* 376 127
= 5851 4801
imp 403 89
all 5853
spec 1031 17 2501
* 338 234
* 127 376
= 5856 5857
= 69 193
imp 5859 89
all 5860
= 59 0
imp 5862 89
spec 198 59 2501
= 0 59
= 0 1
imp 5866 89
imp 469 5867
spec 189 0 2501
spec 5868 59 5869
= 456 148
imp 5871 89
all 5872
imp 5873 89
imp 469 5874
imp 716 5875
spec 476 5 2501
spec 5876 1 5877
= 374 1513
imp 5879 89
all 5880
imp 5881 89
+ 1518 112
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 89
imp 1510 5891
imp 5892 89
imp 5893 89
imp 252 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 469
spec 1726 375 2501
spec 5903 5 5904
mp 1820 5905 2501
mp 465 5878 5906
= 374 340
imp 5908 89
all 5909
imp 5910 89
+ 345 112
= 17 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
imp 5919 89
imp 334 5920
imp 5921 89
imp 5922 89
imp 252 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 469
spec 1726 112 2501
spec 5932 1 5933
mp 403 5934 2501
mp 469 5907 5935
mp 473 5870 5936
= 1 69
refl 59
law 5939
subst 5938 59 0 2501 5940
mp 5865 5937 5941
intro 5942
mp 5863 5864 5943
* 299 375
* 234 338
= 5945 5946
* 5945 193
* 5946 193
= 5948 5949
* 1043 337
* 5951 193
* 375 299
* 5953 193
= 5952 5954
= 5951 5953
imp 5955 5956
* 1511 298
* 5958 193
= 5959 221
= 5958 5
imp 5960 5961
all 5962
spec 229 5945 2501
spec 5963 5946 5964
spec 5957 1 5965
* 5951 1
* 5953 1
= 5967 5968
* 5951 572
= 5970 1
* 69 375
* 299 5972
* 5946 69
* 572 337
* 1043 5975
= 5976 1
* 299 112
* 1043 127
= 5979 1
* 338 17
* 5981 5
* 5982 234
* 5978 17
* 5984 375
= 5985 1
* 17 234
* 5 5987
* 234 337
* 17 5989
* 5 5990
+ 5988 5991
* 5953 572
= 1 5993
= 5993 1
+ 234 5989
* 5 17
* 5996 5997
* 375 298
+ 375 5999
* 6000 4854
= 6001 1
* 234 5997
* 5989 5997
+ 6003 6004
* 375 4854
* 5999 4854
+ 6006 6007
= 6008 1
+ 5988 6004
* 112 375
* 17 6011
+ 6012 6007
+ 6012 1
= 6013 6014
= 6007 1
* 17 337
* 5 6017
* 234 6018
* 112 298
* 17 6020
* 375 6021
= 6022 1
* 234 6017
* 5 6024
* 375 6020
* 17 6026
= 6027 70
= 6026 1
* 5987 337
* 6011 1
* 375 1
* 112 6032
= 6031 6033
* 2057 1
* 127 59
= 6035 6036
all 6037
spec 86 17 2501
spec 6038 234 6039
spec 6034 337 6040
* 234 17
* 6042 337
* 2513 298
* 1 298
= 6044 6045
* 1 375
= 6032 6047
spec 66 234 2501
spec 6048 17 6049
refl 6043
law 6051
subst 6046 6042 5987 6050 6052
= 1 6044
* 2513 1
* 375 478
= 6055 6056
* 337 5
* 6058 1
* 337 59
= 6059 6060
all 6061
spec 86 234 2501
spec 6062 17 6063
spec 6057 337 6064
subst 6054 6043 6024 6065 6052
subst 6029 6043 6030 6053 6066
subst 6029 6030 5990 6041 6067
refl 6025
law 6069
subst 6028 6024 5990 6068 6070
* 5 234
* 6072 6017
* 17 375
* 6074 1
* 17 6032
= 6075 6076
* 148 1
* 112 59
= 6078 6079
all 6080
spec 86 5 2501
spec 6081 234 6082
spec 6077 6017 6083
* 234 5
* 6085 6017
* 375 17
* 6087 6020
* 1 6020
= 6088 6089
spec 6048 5 6049
refl 6086
law 6092
subst 6090 6085 6072 6091 6093
= 1 6088
* 6087 1
* 375 70
= 6096 6097
spec 6062 5 6063
spec 6098 6017 6099
subst 6095 6086 6019 6100 6093
subst 6023 6086 6073 6094 6101
subst 6023 6073 6025 6084 6102
subst 6023 6025 5991 6071 6103
* 337 5997
* 234 6105
* 298 4854
* 375 6107
= 6108 6032
= 6107 1
* 337 17
* 5 6111
* 298 112
* 17 6113
= 6114 70
* 298 1
= 6116 6045
spec 66 337 2501
spec 6117 17 6118
refl 6112
law 6120
subst 6115 6111 6017 6119 6121
* 5 337
* 6123 17
* 17 298
* 6125 1
* 17 6116
= 6126 6127
spec 6081 337 6082
spec 6128 17 6129
* 6058 17
* 2688 112
= 6132 4278
spec 6117 5 6118
refl 6131
law 6135
subst 6133 6058 6123 6134 6136
= 1 6132
* 2688 1
* 298 70
= 6139 6140
* 327 5
* 6142 1
* 327 59
= 6143 6144
all 6145
spec 86 337 2501
spec 6146 5 6147
spec 6141 17 6148
subst 6138 6131 6105 6149 6136
subst 6110 6131 6124 6137 6150
subst 6110 6124 6112 6130 6151
subst 6110 6112 6018 6122 6152
refl 6106
law 6154
subst 6109 6105 6018 6153 6155
* 5999 1
* 375 6116
= 6157 6158
spec 6062 337 6063
spec 6159 5997 6160
subst 6016 6106 6019 6156 6161
subst 6016 6019 5991 6104 6162
refl 6010
law 6164
subst 6015 6004 5991 6163 6165
+ 1 6007
= 6008 6167
= 6006 1
* 5 6042
* 17 2513
= 6171 70
refl 6170
law 6173
subst 6172 6042 5987 6050 6174
* 6072 17
spec 6077 17 6083
* 6085 17
* 6087 112
= 6179 4278
refl 6178
law 6181
subst 6180 6085 6072 6091 6182
= 1 6179
spec 6098 17 6099
subst 6184 6178 6003 6185 6182
subst 6169 6178 6176 6183 6186
subst 6169 6176 6170 6177 6187
subst 6169 6170 5988 6175 6188
refl 6005
law 6190
subst 6168 6003 5988 6189 6191
subst 6009 6010 5992 6166 6192
* 6000 1
+ 6032 6157
= 6194 6195
+ 337 5
* 6197 1
* 337 1
+ 6199 59
= 6198 6200
all 6201
spec 80 234 2501
spec 6202 5989 6203
spec 6196 5997 6204
subst 6002 6005 5992 6193 6205
* 5996 69
* 6000 572
= 6208 6194
spec 4914 5 4915
refl 6207
law 6211
subst 6209 69 5997 6210 6212
* 1 572
= 5993 6214
= 5953 1
+ 51 337
* 234 6217
+ 51 298
* 375 6219
= 6220 1
* 234 51
+ 6222 5989
* 375 51
+ 6224 5999
+ 1 5999
= 6225 6226
spec 53 234 2501
refl 6223
law 6229
subst 6227 6222 234 6228 6230
* 375 456
+ 6224 6032
= 6232 6233
* 337 8
+ 6058 6199
= 6235 6236
all 6237
spec 74 234 2501
spec 6238 51 6239
spec 6234 337 6240
subst 6221 6223 5996 6231 6241
= 5953 6032
= 299 1
+ 1 298
= 2679 6245
spec 15 337 2501
spec 6246 51 6247
= 1 3052
= 3052 1
+ 337 0
s 6251
+ 298 0
s 6253
= 6254 193
add0 337
law 6256
refl 6252
law 6258
subst 6255 6251 337 6257 6259
addS 337 0
law 6261
subst 6250 6252 338 6260 6262
refl 2936
law 6264
subst 6249 2936 338 6263 6265
subst 6244 2936 6217 6248 6266
refl 5946
law 6268
subst 6243 338 6217 6267 6269
subst 6216 6218 5996 6242 6270
refl 5974
law 6272
subst 6215 5946 5996 6271 6273
subst 5995 6207 5998 6213 6274
subst 5995 5998 5992 6206 6275
subst 5994 5974 5992 6276 6273
+ 5997 6018
* 6278 234
+ 4854 6021
* 6280 375
= 6281 1
* 5997 234
* 6018 234
+ 6283 6284
* 4854 375
* 6021 375
+ 6286 6287
= 6288 1
+ 5988 6284
+ 6012 6287
= 6291 6014
= 6287 1
* 6017 234
* 5 6294
* 6020 375
* 17 6296
= 6297 70
= 6296 1
* 17 3856
* 298 375
* 112 6301
= 6302 478
spec 6117 234 6118
refl 6300
law 6305
subst 6303 3856 5989 6304 6306
* 6020 1
* 112 6116
= 6308 6309
spec 6038 337 6039
spec 6310 234 6311
subst 6299 6300 5990 6307 6312
refl 6295
law 6314
subst 6298 6294 5990 6313 6315
* 6021 1
* 17 6308
= 6317 6318
spec 6081 6017 6082
spec 6319 234 6320
subst 6293 6295 5991 6316 6321
refl 6290
law 6323
subst 6292 6284 5991 6322 6324
+ 1 6287
= 6288 6326
* 4854 1
* 17 478
= 6328 6329
spec 6081 17 6082
spec 6330 234 6331
refl 6285
law 6333
subst 6327 6283 5988 6332 6334
subst 6289 6290 5992 6325 6335
* 6280 1
+ 6328 6317
= 6337 6338
+ 4869 5
* 6340 1
* 4869 1
+ 6342 59
= 6341 6343
all 6344
spec 80 5997 2501
spec 6345 6018 6346
spec 6339 234 6347
subst 6282 6285 5992 6336 6348
= 5985 6047
= 5984 1
+ 17 6017
* 6352 5
+ 112 6020
* 6354 17
= 6355 1
* 6017 5
+ 69 6357
* 6020 17
+ 572 6359
= 6360 1
+ 5997 6357
+ 4854 6359
+ 4854 1
= 6363 6364
= 6359 1
* 17 6123
* 112 6125
= 6368 1
* 5997 337
spec 6330 337 6331
* 69 337
* 572 298
= 6373 6045
refl 6372
law 6375
subst 6374 69 5997 6210 6376
= 1 6373
* 572 1
* 112 70
= 6379 6380
spec 6038 5 6039
spec 6381 337 6382
subst 6378 6372 6367 6383 6376
subst 6369 6372 6370 6377 6384
subst 6369 6370 6018 6371 6385
* 17 6058
* 112 2688
= 6388 478
refl 6387
law 6390
subst 6389 6058 6123 6134 6391
spec 6310 5 6311
subst 6366 6387 6367 6392 6393
subst 6366 6367 6018 6386 6394
refl 6362
law 6396
subst 6365 6357 6018 6395 6397
+ 1 6359
= 6360 6399
refl 6358
law 6401
subst 6400 69 5997 6210 6402
subst 6361 6362 6278 6398 6403
* 6354 1
+ 478 6308
= 6405 6406
* 4822 1
+ 4026 59
= 6408 6409
all 6410
spec 80 17 2501
spec 6411 6017 6412
spec 6407 5 6413
subst 6356 6358 6278 6404 6414
= 5984 4853
= 5978 1
* 6217 17
* 6219 112
= 6419 1
+ 4249 6111
+ 4251 6113
= 6422 1
+ 17 6111
+ 112 6113
= 6425 113
refl 6424
law 6427
subst 6426 6111 6017 6119 6428
+ 1 6113
= 6422 6430
refl 6421
law 6432
subst 6431 4249 17 4257 6433
subst 6423 6424 6352 6429 6434
* 6219 1
+ 55 6116
= 6436 6437
spec 4273 337 4274
spec 6438 17 6439
subst 6420 6421 6352 6435 6440
= 5978 4278
refl 5981
law 6443
subst 6442 338 6217 6267 6444
subst 6417 6418 6352 6441 6445
refl 5982
law 6447
subst 6416 5981 6352 6446 6448
subst 6351 6353 6278 6415 6449
refl 5983
law 6451
subst 6350 5982 6278 6450 6452
subst 5986 6279 5992 6349 6453
subst 5986 5992 5974 6277 6454
= 1 5985
* 1511 234
s 6457
+ 6458 1
= 6459 1589
imp 6460 89
all 6461
imp 6462 89
+ 1594 6457
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 6471 89
imp 1586 6472
imp 6473 89
imp 6474 89
imp 252 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
* 1476 375
s 6484
+ 6485 1
= 6486 1660
imp 6487 89
all 6488
imp 6489 89
+ 1665 6484
= 17 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6498 89
imp 1657 6499
imp 6500 89
imp 6501 89
imp 252 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
+ 338 127
= 6511 299
= 3687 299
imp 6513 89
all 6514
imp 6515 89
imp 6516 3031
= 2605 1043
imp 6518 89
all 6519
imp 6520 89
+ 1476 112
= 6522 1157
= 336 3572
imp 6524 89
all 6525
imp 6526 89
+ 3577 127
= 17 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
imp 3569 6536
imp 6537 89
imp 6538 89
imp 252 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 3333
imp 6548 89
imp 6549 89
imp 3733 6550
imp 6551 89
imp 6552 89
imp 6523 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6521 6567
imp 6568 89
imp 6517 6569
imp 6570 89
+ 1587 1
= 6572 1043
imp 6573 89
all 6574
imp 6575 89
imp 6576 3362
= 2704 1511
imp 6578 89
all 6579
imp 6580 89
+ 1157 112
= 6582 1120
v n18
s 6584
= 169 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 292
all 6590
all 6591
s 3562
* 6593 5
s 6594
= 297 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 234
= 17 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
imp 6608 89
imp 6592 6609
imp 6610 89
imp 6611 89
imp 252 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
= 336 3708
imp 6621 89
all 6622
imp 6623 89
+ 3713 127
= 17 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 6632 89
imp 3705 6633
imp 6634 89
imp 6635 89
imp 252 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 3370
imp 6645 89
imp 6646 89
imp 6620 6647
imp 6648 89
imp 6649 89
imp 6583 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6581 6664
imp 6665 89
imp 6577 6666
imp 6667 89
+ 299 234
= 6669 1043
* 1157 337
s 6671
+ 6672 1
= 6673 5157
imp 6674 89
all 6675
imp 6676 89
+ 5162 6671
= 17 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 89
imp 5154 6686
imp 6687 89
imp 6688 89
imp 252 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
* 5978 1
* 6698 375
= 6699 5979
imp 5846 6700
imp 6510 6701
imp 6697 6702
imp 6670 6703
imp 6668 6704
+ 1658 1
= 6706 1511
imp 6707 89
all 6708
imp 6709 89
= 337 0
imp 6710 6711
+ 1511 1
= 6713 1476
imp 6714 89
all 6715
imp 6716 89
+ 1120 112
= 6718 2624
v n19
s 6720
= 169 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 292
all 6726
all 6727
s 3698
* 6729 5
s 6730
= 297 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 234
= 17 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
imp 6744 89
imp 6728 6745
imp 6746 89
imp 6747 89
imp 252 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
= 336 6595
imp 6757 89
all 6758
imp 6759 89
+ 6600 127
= 17 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
imp 6768 89
imp 6592 6769
imp 6770 89
imp 6771 89
imp 252 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
* 59 1035
= 6781 17
imp 6782 89
imp 403 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 89
imp 6756 6789
imp 6790 89
imp 6791 89
imp 6719 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6717 6806
imp 6807 89
imp 6712 6808
imp 6809 89
+ 1043 375
= 6811 1511
* 1120 298
s 6813
+ 6814 1
= 6815 3439
imp 6816 89
all 6817
imp 6818 89
+ 3444 6813
= 17 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6819 6825
imp 6826 89
imp 6827 89
imp 3436 6828
imp 6829 89
imp 6830 89
imp 252 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
= 374 1045
imp 6840 89
all 6841
imp 6842 89
+ 1050 112
= 17 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
imp 6851 89
imp 1042 6852
imp 6853 89
imp 6854 89
imp 252 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
= 3918 6457
imp 6863 6864
imp 5294 6865
imp 6839 6866
imp 6812 6867
imp 6810 6868
all 6869
+ 5155 1
= 6871 1476
imp 6872 89
all 6873
imp 6874 89
= 298 0
imp 6875 6876
+ 1476 1
= 6878 1157
imp 6879 89
all 6880
imp 6881 89
+ 2624 112
= 6883 2723
v n20
s 6885
= 169 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 292
all 6891
all 6892
s 6585
* 6894 5
s 6895
= 297 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 234
= 17 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
imp 6909 89
imp 6893 6910
imp 6911 89
imp 6912 89
imp 252 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
= 336 6731
imp 6922 89
all 6923
imp 6924 89
+ 6736 127
= 17 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 89
imp 6728 6934
imp 6935 89
imp 6936 89
imp 252 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
* 59 1156
= 6946 17
imp 6947 89
imp 403 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 6953 89
imp 6921 6954
imp 6955 89
imp 6956 89
imp 6884 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6882 6971
imp 6972 89
imp 6877 6973
imp 6974 89
+ 1511 337
= 6976 1476
= 336 3439
imp 6978 89
all 6979
imp 6980 89
+ 3444 127
= 17 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6981 6987
imp 6988 89
imp 6989 89
imp 3436 6990
imp 6991 89
imp 6992 89
imp 252 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 5902 1186
imp 7001 7002
imp 3597 7003
imp 6977 7004
imp 6975 7005
all 7006
all 7007
+ 3437 1
= 7009 1157
imp 7010 89
all 7011
imp 7012 89
= 327 0
imp 7013 7014
+ 1157 1
= 7016 1120
imp 7017 89
all 7018
imp 7019 89
+ 2723 112
= 7021 3562
v n21
s 7023
= 169 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 292
all 7029
all 7030
s 6721
* 7032 5
s 7033
= 297 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 234
= 17 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7047 89
imp 7031 7048
imp 7049 89
imp 7050 89
imp 252 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
= 336 6896
imp 7060 89
all 7061
imp 7062 89
+ 6901 127
= 17 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
imp 7071 89
imp 6893 7072
imp 7073 89
imp 7074 89
imp 252 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
* 59 1119
= 7084 17
imp 7085 89
imp 403 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
imp 7059 7092
imp 7093 89
imp 7094 89
imp 7022 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7020 7109
imp 7110 89
imp 7015 7111
imp 7112 89
imp 403 3329
imp 6547 7114
imp 3733 7115
imp 6523 7116
imp 7113 7117
all 7118
all 7119
all 7120
+ 3570 1
= 7122 1120
imp 7123 89
all 7124
imp 7125 89
imp 7126 1102
+ 1120 1
= 7128 2624
imp 7129 89
all 7130
imp 7131 89
+ 3562 112
= 7133 3698
v n22
s 7135
= 169 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 292
all 7141
all 7142
s 6886
* 7144 5
s 7145
= 297 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 234
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7143 7160
imp 7161 89
imp 7162 89
imp 252 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
= 336 7034
imp 7172 89
all 7173
imp 7174 89
+ 7039 127
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 7031 7184
imp 7185 89
imp 7186 89
imp 252 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 1190
imp 7196 89
imp 7197 89
imp 7171 7198
imp 7199 89
imp 7200 89
imp 7134 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7132 7215
imp 7216 89
imp 7127 7217
imp 7218 89
imp 6644 1443
imp 6620 7220
imp 6583 7221
imp 7219 7222
all 7223
all 7224
all 7225
all 7226
+ 3706 1
= 7228 375
imp 7229 89
all 7230
imp 7231 89
imp 7232 1102
= 1104 2723
imp 7234 89
all 7235
imp 7236 89
= 1109 6585
v n23
s 7239
= 169 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 292
all 7245
all 7246
s 7024
* 7248 5
s 7249
= 297 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 234
= 17 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
imp 7263 89
imp 7247 7264
imp 7265 89
imp 7266 89
imp 252 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 1193
imp 7276 89
imp 7277 89
imp 7238 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7237 7292
imp 7293 89
imp 7233 7294
imp 7295 89
= 1033 2624
imp 6756 1444
imp 7297 7298
imp 7296 7299
all 7300
all 7301
all 7302
all 7303
all 7304
spec 1453 299 2501
spec 7305 338 7306
spec 7227 234 7307
spec 7121 127 7308
spec 7008 5978 7309
spec 6870 5981 7310
spec 6705 5 7311
mp 6571 7312 2501
= 6669 1
s 5429
+ 298 234
s 7316
= 7317 193
refl 7315
law 7319
subst 7318 5429 298 2501 7320
+ 127 337
+ 51 7322
= 1 7317
= 7317 1
+ 7322 51
+ 234 298
+ 7327 51
= 7328 1
+ 127 6217
+ 234 456
+ 51 2211
= 7331 7332
+ 375 8
+ 5 1104
= 7334 7335
all 7336
spec 34 127 2501
spec 7337 51 7338
spec 7333 337 7339
+ 127 2936
+ 234 3052
= 7342 2211
refl 7341
law 7344
subst 7343 2936 6217 6248 7345
+ 7327 1
+ 234 2679
= 7347 7348
+ 2819 1
= 7350 7334
all 7351
spec 23 127 2501
spec 7352 337 7353
spec 7349 51 7354
subst 7329 7341 7330 7346 7355
subst 7329 7330 7323 7340 7356
s 7322
= 1 7328
+ 7322 0
s 7360
+ 7327 0
s 7362
= 7363 193
add0 7322
law 7365
refl 7361
law 7367
subst 7364 7360 7322 7366 7368
addS 7322 0
law 7370
subst 7329 7361 7358 7369 7371
refl 7326
law 7373
subst 7359 7326 7358 7372 7374
spec 6246 127 6247
subst 7318 5429 7322 7376 7320
subst 7325 7358 7326 7375 7377
subst 7325 7326 7323 7357 7378
subst 7324 7315 7323 7379 7320
+ 6217 127
+ 6219 234
= 7382 1
+ 51 5429
+ 51 7316
= 7385 456
refl 7384
law 7387
subst 7386 5429 7322 7376 7388
+ 6219 1
+ 51 2679
= 7390 7391
+ 2366 1
= 7393 4991
all 7394
spec 23 51 2501
spec 7395 337 7396
spec 7392 127 7397
subst 7383 7384 7323 7389 7398
+ 1 234
= 6669 7400
refl 6511
law 7402
subst 7401 338 6217 6267 7403
subst 7314 7381 7323 7399 7404
subst 7314 7323 7315 7380 7405
subst 7314 7315 299 7321 7406
mp 6512 7313 7407
= 2406 1478
imp 7409 89
all 7410
imp 7411 89
+ 1483 375
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 89
imp 1475 7421
imp 7422 89
imp 7423 89
imp 252 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
= 374 1159
imp 7433 89
all 7434
imp 7435 89
+ 1164 112
= 17 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 1155 7445
imp 7446 89
imp 7447 89
imp 252 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
* 1157 112
s 7457
+ 7458 1
= 7459 5157
imp 7460 89
all 7461
imp 7462 89
+ 5162 7457
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 5154 7472
imp 7473 89
imp 7474 89
imp 252 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7456 7483
spec 1027 298 2501
spec 7484 112 7485
mp 7432 7486 2501
mp 6510 7408 7487
= 374 1478
imp 7489 89
all 7490
imp 7491 89
+ 1483 112
= 17 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7492 7498
imp 7499 89
imp 7500 89
imp 1475 7501
imp 7502 89
imp 7503 89
imp 252 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
* 1476 112
s 7513
+ 7514 1
= 7515 1660
imp 7516 89
all 7517
imp 7518 89
+ 1665 7513
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7519 7525
imp 7526 89
imp 7527 89
imp 1657 7528
imp 7529 89
imp 7530 89
imp 252 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7512 7539
spec 1027 337 2501
spec 7540 17 7541
mp 1796 7542 2501
mp 6483 7488 7543
mp 365 7544 2501
subst 6456 5983 5978 7545 6452
subst 5980 5983 5974 6455 7546
* 1043 1
= 5976 7548
= 5429 298
= 2704 298
imp 7551 89
all 7552
imp 7553 89
imp 7554 3362
= 2679 327
imp 7556 89
all 7557
imp 7558 89
+ 1035 112
= 7560 1156
= 336 2626
imp 7562 89
all 7563
imp 7564 89
+ 2631 127
= 17 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 89
imp 2623 7574
imp 7575 89
imp 7576 89
imp 252 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 3370
imp 7586 89
imp 7587 89
imp 2750 7588
imp 7589 89
imp 7590 89
imp 7561 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7559 7605
imp 7606 89
imp 7555 7607
imp 7608 89
= 6713 327
imp 7610 89
all 7611
imp 7612 89
imp 7613 6711
= 2778 253
imp 7615 89
all 7616
imp 7617 89
+ 1156 112
= 7619 1119
= 169 6584
imp 7621 89
all 7622
imp 7623 89
imp 7624 292
all 7625
all 7626
* 3562 5
s 7628
= 297 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 234
= 17 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
imp 7642 89
imp 7627 7643
imp 7644 89
imp 7645 89
imp 252 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
= 336 2725
imp 7655 89
all 7656
imp 7657 89
+ 2730 127
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
imp 7666 89
imp 2722 7667
imp 7668 89
imp 7669 89
imp 252 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 6786
imp 7679 89
imp 7680 89
imp 7654 7681
imp 7682 89
imp 7683 89
imp 7620 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7618 7698
imp 7699 89
imp 7614 7700
imp 7701 89
= 7316 327
= 1097 1159
imp 7704 89
all 7705
imp 7706 89
+ 1164 337
= 17 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7707 7713
imp 7714 89
imp 7715 89
imp 1155 7716
imp 7717 89
imp 7718 89
imp 252 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
* 478 337
= 7728 127
imp 5846 7729
imp 7432 7730
imp 7727 7731
imp 7703 7732
imp 7702 7733
= 6878 253
imp 7735 89
all 7736
imp 7737 89
imp 7738 6876
+ 253 1
= 7740 1035
imp 7741 89
all 7742
imp 7743 89
+ 1119 112
= 7745 1148
= 169 6720
imp 7747 89
all 7748
imp 7749 89
imp 7750 292
all 7751
all 7752
* 3698 5
s 7754
= 297 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 234
= 17 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
imp 7768 89
imp 7753 7769
imp 7770 89
imp 7771 89
imp 252 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
= 336 7629
imp 7781 89
all 7782
imp 7783 89
+ 7634 127
= 17 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7784 7790
imp 7791 89
imp 7792 89
imp 7627 7793
imp 7794 89
imp 7795 89
imp 252 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 6951
imp 7805 89
imp 7806 89
imp 7780 7807
imp 7808 89
imp 7809 89
imp 7746 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7744 7824
imp 7825 89
imp 7739 7826
imp 7827 89
+ 327 375
= 7829 253
= 2605 1122
imp 7831 89
all 7832
imp 7833 89
+ 1127 298
= 17 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
imp 7842 89
imp 1118 7843
imp 7844 89
imp 7845 89
imp 252 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 1185 234
imp 6863 7855
imp 1184 7856
imp 7854 7857
imp 7830 7858
imp 7828 7859
all 7860
= 7016 1035
imp 7862 89
all 7863
imp 7864 89
imp 7865 7014
+ 1035 1
= 7867 1156
imp 7868 89
all 7869
imp 7870 89
+ 1148 112
= 7872 1111
= 169 6885
imp 7874 89
all 7875
imp 7876 89
imp 7877 292
all 7878
all 7879
* 6585 5
s 7881
= 297 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 234
= 17 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
imp 7895 89
imp 7880 7896
imp 7897 89
imp 7898 89
imp 252 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
= 336 7755
imp 7908 89
all 7909
imp 7910 89
+ 7760 127
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 89
imp 7753 7920
imp 7921 89
imp 7922 89
imp 252 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 7089
imp 7932 89
imp 7933 89
imp 7907 7934
imp 7935 89
imp 7936 89
imp 7873 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7871 7951
imp 7952 89
imp 7866 7953
imp 7954 89
+ 253 337
= 7956 1035
= 336 1122
imp 7958 89
all 7959
imp 7960 89
+ 1127 127
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 1118 7970
imp 7971 89
imp 7972 89
imp 252 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 5902 3329
imp 7981 7982
imp 2651 7983
imp 7957 7984
imp 7955 7985
all 7986
all 7987
= 7128 1156
imp 7989 89
all 7990
imp 7991 89
= 253 0
imp 7992 7993
+ 1156 1
= 7995 1119
imp 7996 89
all 7997
imp 7998 89
+ 1111 112
= 8000 2616
= 169 7023
imp 8002 89
all 8003
imp 8004 89
imp 8005 292
all 8006
all 8007
* 6721 5
s 8009
= 297 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 234
= 17 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
imp 8023 89
imp 8008 8024
imp 8025 89
imp 8026 89
imp 252 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
= 336 7882
imp 8036 89
all 8037
imp 8038 89
+ 7887 127
= 17 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
imp 8047 89
imp 7880 8048
imp 8049 89
imp 8050 89
imp 252 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
* 59 1148
= 8060 17
imp 8061 89
imp 403 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 89
imp 8035 8068
imp 8069 89
imp 8070 89
imp 8001 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 7999 8085
imp 8086 89
imp 7994 8087
imp 8088 89
imp 403 3366
imp 7585 8090
imp 2750 8091
imp 7561 8092
imp 8089 8093
all 8094
all 8095
all 8096
+ 2624 1
= 8098 1119
imp 8099 89
all 8100
imp 8101 89
imp 8102 1102
+ 1119 1
= 8104 1148
imp 8105 89
all 8106
imp 8107 89
+ 2616 112
= 8109 2715
= 169 7135
imp 8111 89
all 8112
imp 8113 89
imp 8114 292
all 8115
all 8116
* 6886 5
s 8118
= 297 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 234
= 17 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
imp 8132 89
imp 8117 8133
imp 8134 89
imp 8135 89
imp 252 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
= 336 8010
imp 8145 89
all 8146
imp 8147 89
+ 8015 127
= 17 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8148 8154
imp 8155 89
imp 8156 89
imp 8008 8157
imp 8158 89
imp 8159 89
imp 252 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 1190
imp 8169 89
imp 8170 89
imp 8144 8171
imp 8172 89
imp 8173 89
imp 8110 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8108 8188
imp 8189 89
imp 8103 8190
imp 8191 89
imp 7678 1443
imp 7654 8193
imp 7620 8194
imp 8192 8195
all 8196
all 8197
all 8198
all 8199
+ 2723 1
= 8201 375
imp 8202 89
all 8203
imp 8204 89
imp 8205 1102
= 1104 1111
imp 8207 89
all 8208
imp 8209 89
= 1109 6584
= 169 7239
imp 8212 89
all 8213
imp 8214 89
imp 8215 292
all 8216
all 8217
* 7024 5
s 8219
= 297 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 234
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
imp 8233 89
imp 8218 8234
imp 8235 89
imp 8236 89
imp 252 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 1193
imp 8246 89
imp 8247 89
imp 8211 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8210 8262
imp 8263 89
imp 8206 8264
imp 8265 89
= 1033 1148
imp 7780 1444
imp 8267 8268
imp 8266 8269
all 8270
all 8271
all 8272
all 8273
all 8274
spec 1453 298 2501
spec 8275 337 8276
spec 8200 375 8277
spec 8097 127 8278
spec 7988 112 8279
spec 7861 17 8280
spec 7734 5 8281
mp 7609 8282 2501
mp 7550 8283 2501
mp 7432 8284 2501
mp 1796 8285 2501
mp 365 8286 2501
refl 5973
law 8288
subst 7549 5972 112 8287 8289
subst 5977 5978 5974 7547 8290
* 5 6074
* 17 5999
* 5 8293
+ 8292 8294
= 1 5976
* 6219 8292
+ 51 327
* 112 337
* 17 8299
* 8298 8300
= 8301 1
* 51 8292
* 298 8292
+ 8303 8304
* 51 8300
* 327 8300
+ 8306 8307
= 8308 1
+ 8292 8304
+ 8300 8307
+ 8300 1
= 8311 8312
= 8307 1
* 298 6074
* 5 8315
* 327 8299
* 17 8317
= 8318 70
= 8317 1
* 17 6301
* 327 337
* 112 8322
= 8323 478
* 327 1
* 1 327
= 8325 8326
spec 66 298 2501
spec 8327 375 8328
refl 8321
law 8330
subst 8324 6301 5999 8329 8331
* 6125 375
* 112 327
* 8334 1
* 112 8325
= 8335 8336
spec 6038 298 6039
spec 8337 375 8338
* 2688 375
* 327 112
* 8341 337
* 1 337
= 8342 8343
spec 8327 17 8328
refl 8340
law 8346
subst 8344 2688 6125 8345 8347
= 1 8342
* 8341 1
* 327 478
= 8350 8351
* 253 5
* 8353 1
* 253 59
= 8354 8355
all 8356
spec 86 298 2501
spec 8357 17 8358
spec 8352 375 8359
subst 8349 8340 8315 8360 8347
subst 8320 8340 8333 8348 8361
subst 8320 8333 8321 8339 8362
subst 8320 8321 8293 8332 8363
refl 8316
law 8365
subst 8319 8315 8293 8364 8366
* 5 298
* 8368 6074
* 17 327
* 8370 1
* 17 8325
= 8371 8372
spec 6081 298 6082
spec 8373 6074 8374
* 298 5
* 8376 6074
* 2787 8299
* 1 8299
= 8378 8379
spec 8327 5 8328
refl 8377
law 8382
subst 8380 8376 8368 8381 8383
= 1 8378
* 2787 1
* 327 70
= 8386 8387
spec 8357 5 8358
spec 8388 6074 8389
subst 8385 8377 8304 8390 8383
subst 8314 8377 8369 8384 8391
subst 8314 8369 8316 8375 8392
subst 8314 8316 8294 8367 8393
refl 8310
law 8395
subst 8313 8304 8294 8394 8396
+ 1 8307
= 8308 8398
spec 56 8292 2501
refl 8305
law 8401
subst 8399 8303 8292 8400 8402
subst 8309 8310 8295 8397 8403
* 8298 1
+ 55 8325
= 8405 8406
spec 4273 298 4274
spec 8407 8292 8408
subst 8302 8305 8295 8404 8409
* 6219 5972
* 8298 5975
= 8412 8405
= 5975 1
* 5997 375
spec 6330 375 6331
= 5975 8343
refl 5972
law 8418
subst 8417 69 5997 6210 8419
subst 8414 8415 8292 8416 8420
refl 8411
law 8422
subst 8413 5972 8292 8421 8423
* 1 5975
= 5976 8425
= 1043 1
+ 1 327
= 2778 8428
spec 15 298 2501
spec 8429 51 8430
= 1 2866
= 2866 1
+ 327 0
s 8434
= 8435 193
add0 298
law 8437
refl 6254
law 8439
subst 8436 6253 298 8438 8440
addS 298 0
law 8442
subst 8433 6254 299 8441 8443
refl 3052
law 8445
subst 8432 3052 299 8444 8446
subst 8427 3052 6219 8431 8447
subst 8426 299 6219 8448 8289
subst 5977 8411 8297 8424 8449
subst 5977 8297 8295 8410 8450
subst 8296 5973 8295 8451 8289
* 6000 5997
* 337 327
+ 337 8454
* 8455 4854
= 8456 1
* 375 5997
* 5999 5997
+ 8458 8459
* 337 4854
* 8454 4854
+ 8461 8462
= 8463 1
+ 8292 8459
+ 8300 8462
= 8466 8312
= 8462 1
* 5 6125
* 375 8469
* 17 8334
* 337 8471
= 8472 1
* 375 6125
* 5 8474
* 337 8334
* 17 8476
= 8477 70
= 8476 1
* 6074 298
* 8299 1
* 112 6199
= 8481 8482
spec 6038 375 6039
spec 8483 298 8484
* 6087 298
* 337 112
* 8487 327
= 8488 8326
= 6199 8343
spec 66 375 2501
spec 8490 17 8491
refl 8486
law 8493
subst 8489 6087 6074 8492 8494
= 1 8488
* 8487 1
* 337 478
= 8497 8498
* 8376 1
* 298 59
= 8500 8501
all 8502
spec 86 375 2501
spec 8503 17 8504
spec 8499 298 8505
subst 8496 8486 8474 8506 8494
subst 8479 8486 8480 8495 8507
subst 8479 8480 8293 8485 8508
refl 8475
law 8510
subst 8478 8474 8293 8509 8511
* 5 375
* 8513 6125
* 6017 1
* 17 6199
= 8515 8516
spec 6081 375 6082
spec 8517 6125 8518
* 375 5
* 8520 6125
* 6111 8334
* 1 8334
= 8522 8523
spec 8490 5 8491
refl 8521
law 8526
subst 8524 8520 8513 8525 8527
= 1 8522
* 6111 1
* 337 70
= 8530 8531
spec 8503 5 8504
spec 8532 6125 8533
subst 8529 8521 8470 8534 8527
subst 8473 8521 8514 8528 8535
subst 8473 8514 8475 8519 8536
subst 8473 8475 8294 8512 8537
* 298 5997
* 375 8539
* 327 4854
* 337 8541
= 8542 6199
= 8541 1
* 5 2688
* 17 8341
= 8546 70
refl 8545
law 8548
subst 8547 2688 6125 8345 8549
* 8368 17
spec 8373 17 8374
* 8376 17
* 2787 112
= 8554 4278
refl 8553
law 8556
subst 8555 8376 8368 8381 8557
= 1 8554
spec 8388 17 8389
subst 8559 8553 8539 8560 8557
subst 8544 8553 8551 8558 8561
subst 8544 8551 8545 8552 8562
subst 8544 8545 8469 8550 8563
refl 8540
law 8565
subst 8543 8539 8469 8564 8566
* 8454 1
* 337 8325
= 8568 8569
spec 8503 298 8504
spec 8570 5997 8571
subst 8468 8540 8470 8567 8572
subst 8468 8470 8294 8538 8573
refl 8465
law 8575
subst 8467 8459 8294 8574 8576
+ 1 8462
= 8463 8578
= 8461 1
* 5 6087
* 17 8487
= 8582 70
refl 8581
law 8584
subst 8583 6087 6074 8492 8585
* 8513 17
spec 8517 17 8518
* 8520 17
* 6111 112
= 8590 4278
refl 8589
law 8592
subst 8591 8520 8513 8525 8593
= 1 8590
spec 8532 17 8533
subst 8595 8589 8458 8596 8593
subst 8580 8589 8587 8594 8597
subst 8580 8587 8581 8588 8598
subst 8580 8581 8292 8586 8599
refl 8460
law 8601
subst 8579 8458 8292 8600 8602
subst 8464 8465 8295 8577 8603
* 8455 1
+ 6199 8568
= 8605 8606
+ 298 5
* 8608 1
+ 6116 59
= 8609 8610
all 8611
spec 80 375 2501
spec 8612 5999 8613
spec 8607 5997 8614
subst 8457 8460 8295 8604 8615
* 6000 69
* 8455 572
= 8618 8605
refl 8617
law 8620
subst 8619 69 5997 6210 8621
= 5970 6214
= 5951 1
* 6219 375
* 8298 337
= 8626 1
* 51 375
+ 8628 6301
* 51 337
+ 8630 8322
= 8631 1
+ 375 6301
+ 337 8322
= 8634 2580
refl 8633
law 8636
subst 8635 6301 5999 8329 8637
+ 1 8322
= 8631 8639
spec 56 375 2501
refl 8629
law 8642
subst 8640 8628 375 8641 8643
subst 8632 8633 6000 8638 8644
spec 8407 375 8408
subst 8627 8629 6000 8645 8646
= 5951 8343
refl 5945
law 8649
subst 8648 299 6219 8448 8650
subst 8624 8625 6000 8647 8651
* 5945 69
refl 8653
law 8654
subst 8623 5945 6000 8652 8655
subst 5971 8617 8453 8622 8656
subst 5971 8453 8295 8616 8657
subst 5971 8295 5973 8452 8658
subst 5971 5973 5974 8291 8659
subst 5969 69 193 2501 8660
mp 5950 5966 8661
mp 5947 2501 8662
intro 8663
gen 8664
mp 5861 5944 8665
intro 8666
dne 8667
mp 5858 2501 8668
intro 8669
gen 8670
mp 5854 5855 8671
intro 8672
dne 8673
mp 5852 2501 8674
intro 8675
gen 8676
mp 5848 5849 8677
intro 8678
dne 8679
mp 5850 2501 8680
intro 8681
gen 8682
mp 5848 5849 8683
intro 8684
dne 8685
mp 5822 2501 8686
intro 8687
gen 8688
mp 1769 5821 8689
intro 8690
dne 8691
mp 2147 2501 8692
intro 8693
= 789 2220
imp 1460 191
imp 1538 1618
imp 8697 89
imp 8698 89
imp 1503 8699
imp 8700 89
imp 8701 89
imp 1468 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 1466 8716
imp 8717 89
imp 8696 8718
imp 8719 89
imp 8720 191
imp 1460 8721
= 2406 17
imp 8723 89
all 8724
imp 8725 89
imp 8726 191
= 25 375
imp 8728 89
all 8729
imp 8730 89
= 1033 327
imp 2440 1735
imp 8733 89
imp 8734 89
imp 8732 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8731 8749
imp 8750 89
imp 8727 8751
imp 8752 89
imp 8753 191
imp 8726 8754
all 8755
spec 1760 112 2501
spec 8756 17 8757
spec 8722 5 8758
mp 1765 8759 2501
mp 1844 8760 2501
subst 5742 5 0 8761 5773
* 335 0
* 1 373
= 8763 8764
imp 1648 191
imp 1685 1621
imp 8767 89
imp 8768 89
imp 1650 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 785 8783
imp 8784 89
imp 8766 8785
imp 8786 89
imp 8787 191
imp 1648 8788
= 5136 17
imp 8790 89
all 8791
imp 8792 89
imp 8793 191
= 25 376
imp 8795 89
all 8796
imp 8797 89
= 1033 1043
imp 5182 1735
imp 8800 89
imp 8801 89
imp 8799 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8798 8816
imp 8817 89
imp 8794 8818
imp 8819 89
imp 8820 191
imp 8793 8821
all 8822
spec 1760 373 2501
spec 8823 168 8824
spec 8789 1 8825
= 1644 6
imp 8827 89
all 8828
imp 8829 89
imp 5812 8830
spec 175 373 2501
spec 8831 17 8832
mp 1765 8833 2501
mp 1977 8826 8834
mp 2144 8835 2501
subst 2509 1 0 8836 2812
= 8763 1
* 0 168
= 1 5785
= 5785 1
* 0 2529
spec 49 2529 2501
= 5785 48
= 373 1
+ 17 51
spec 5668 51 5669
= 1 4880
= 4880 1
+ 17 0
s 8850
= 4889 193
add0 17
law 8853
refl 8851
law 8855
subst 8852 8850 17 8854 8856
addS 17 0
law 8858
subst 8849 8851 168 8857 8859
refl 8846
law 8861
subst 8848 8846 168 8860 8862
subst 8845 8846 2529 8847 8863
refl 8839
law 8865
subst 8844 168 2529 8864 8866
subst 8841 8842 0 8843 8867
subst 8840 8839 0 8868 8866
* 2235 0
mul0 2235
law 8871
* 1 0
= 8763 8873
* 373 0
refl 8875
law 8876
subst 8874 373 2235 4904 8877
subst 8838 8870 0 8872 8878
subst 8838 0 8839 8869 8879
subst 8765 0 1 8837 8880
subst 8695 0 5 8762 8881
mp 2147 2501 8882
intro 8883
mp 5808 8694 8884
intro 8885
dne 8886
intro 8887
intro 8888
gen 8889
gen 8890
gen 8891
gen 8892
mp 2153 5807 8893
intro 8894
= 0 17
spec 5868 17 5869
imp 186 469
imp 4488 8898
imp 108 469
imp 465 8900
all 8901
spec 125 51 2501
spec 8902 193 8903
spec 8899 17 8904
imp 97 460
spec 175 0 2501
spec 8906 1 8907
spec 97 1 2501
mp 97 8908 8909
mp 460 8905 8910
mp 646 2501 2501
intro 8912
intro 8913
mp 2116 2501 8914
intro 8915
dne 8916
mp 646 8911 8917
mp 716 8897 8918
subst 5701 17 0 2501 5738
mp 8896 8919 8920
intro 8921
dne 8922
intro 8923
mp 2077 2501 8924
spec 2087 1 2501
mp 2117 8926 2501
intro 8927
intro 8928
mp 2090 8925 8929
intro 8930
intro 8931
gen 8932
gen 8933
gen 8934
gen 8935
mp 2122 8895 8936
intro 8937
imp 2076 89
mp 2090 2501 2501
intro 8940
intro 8941
mp 2092 2501 8942
intro 8943
dne 8944
imp 8896 89
imp 5867 469
imp 97 8947
spec 210 0 2501
spec 8948 17 8949
spec 97 17 2501
mp 4663 8950 8951
refl 0
law 8953
subst 191 0 17 2501 8954
mp 2076 2501 8955
intro 8956
mp 8946 8952 8957
mp 716 8945 8958
= 147 234
imp 8960 89
imp 2056 8961
imp 8962 89
imp 8963 89
all 8964
imp 2585 1461
imp 8965 89
imp 583 8967
imp 8968 89
imp 8966 8969
mp 8968 2501 2501
intro 8971
intro 8972
mp 8970 2501 8973
intro 8974
dne 8975
= 0 112
imp 8977 89
= 2 127
imp 8979 89
all 8980
imp 8981 89
spec 8948 112 8949
spec 97 112 2501
mp 8982 8983 8984
subst 191 0 112 2501 8954
mp 2585 2501 8986
intro 8987
mp 8978 8985 8988
mp 583 8976 8989
= 112 17
imp 8991 187
+ 2047 5
= 8993 234
imp 8994 89
imp 734 8995
imp 8996 89
= 374 375
imp 8998 89
all 8999
imp 9000 89
* 234 127
+ 9002 17
= 9003 375
imp 9004 89
imp 9001 9005
imp 9006 89
= 7 375
imp 9008 89
all 9009
imp 9010 89
+ 3804 1
= 9012 375
imp 9013 89
imp 9011 9014
imp 9015 89
= 127 112
imp 9017 2065
imp 9018 89
imp 9016 9019
imp 9007 9020
= 336 337
imp 9022 89
all 9023
imp 9024 89
* 375 234
+ 9026 112
= 9027 337
imp 9028 89
imp 9025 9029
imp 9030 89
= 7 337
imp 9032 89
all 9033
imp 9034 89
+ 8520 1
= 9036 337
imp 9037 89
imp 9035 9038
imp 9039 89
= 234 5
imp 3827 89
imp 9041 9042
imp 9043 89
imp 9040 9044
imp 9031 9045
all 9046
* 337 375
+ 9048 17
= 9049 298
imp 9050 89
imp 5529 9051
imp 9052 89
= 7 298
imp 9054 89
all 9055
imp 9056 89
+ 6058 1
= 9058 298
imp 9059 89
imp 9057 9060
imp 9061 89
= 375 5
imp 9063 2065
imp 9064 89
imp 9062 9065
imp 9053 9066
all 9067
all 9068
+ 6113 17
= 9070 327
imp 9071 89
imp 3664 9072
imp 9073 89
= 7 327
imp 9075 89
all 9076
imp 9077 89
+ 8376 1
= 9079 327
imp 9080 89
imp 9078 9081
imp 9082 89
imp 9083 2067
imp 9074 9084
all 9085
all 9086
all 9087
= 2048 253
imp 9089 89
imp 2046 9090
imp 9091 89
= 2058 253
imp 9093 89
imp 2056 9094
imp 9095 89
imp 9096 2067
imp 9092 9097
all 9098
all 9099
all 9100
all 9101
spec 2074 234 2501
spec 9102 127 9103
spec 9088 112 9104
spec 9069 5 9105
spec 9047 17 9106
spec 9021 1 9107
mp 8997 9108 2501
mp 8963 9109 2501
mp 8991 2501 2501
intro 9111
intro 9112
mp 8992 9110 9113
intro 9114
dne 9115
intro 9116
mp 8960 2501 2501
intro 9118
intro 9119
mp 8962 2501 9120
intro 9121
dne 9122
mp 8960 9117 9123
intro 9124
mp 2056 2501 2501
intro 9126
intro 9127
mp 8962 2501 9128
intro 9129
dne 9130
mp 2056 9125 9131
intro 9132
mp 8963 9133 2501
mp 8991 2501 9134
intro 9135
gen 9136
mp 8965 8990 9137
intro 9138
dne 9139
intro 9140
mp 2083 2501 2501
intro 9142
intro 9143
mp 2085 2501 9144
intro 9145
dne 9146
mp 2083 9141 9147
intro 9148
mp 2081 2501 2501
intro 9150
intro 9151
mp 2085 2501 9152
intro 9153
dne 9154
mp 2081 9149 9155
intro 9156
mp 2086 9157 2501
mp 37 2501 9158
intro 9159
gen 9160
mp 2088 8959 9161
intro 9162
dne 9163
mp 104 2501 9164
intro 9165
mp 2094 2501 2501
intro 9167
intro 9168
mp 2105 2501 9169
intro 9170
dne 9171
mp 2076 9172 2501
subst 2509 1 0 9173 2812
mp 2077 2501 2501
intro 9175
intro 9176
mp 2092 2501 9177
intro 9178
dne 9179
mp 2076 9180 2501
subst 2064 0 1 9174 9181
mp 104 2501 9182
intro 9183
mp 8939 9166 9184
intro 9185
dne 9186
intro 9187
intro 9188
gen 9189
gen 9190
gen 9191
gen 9192
mp 2112 8938 9193
intro 9194
= 234 193
imp 9196 89
all 9197
spec 561 127 2501
= 456 335
imp 9200 89
all 9201
imp 9202 89
= 336 5
imp 9204 89
all 9205
imp 9206 89
imp 9207 469
imp 9203 9208
spec 8902 168 8903
spec 9209 127 9210
spec 8906 17 8907
mp 4663 9212 8951
mp 4725 9211 9213
mp 2046 2501 2501
intro 9215
intro 9216
mp 2051 2501 9217
intro 9218
dne 9219
mp 2046 9214 9220
mp 3956 9199 9221
= 127 17
imp 2063 89
imp 9223 9224
imp 9225 89
= 336 6
imp 9227 89
all 9228
imp 9229 89
* 193 127
+ 9231 112
= 9232 375
imp 9233 89
imp 9230 9234
imp 9235 89
* 193 17
+ 9237 5
= 9238 375
imp 9239 89
imp 173 9240
imp 9241 89
= 113 234
imp 9243 89
all 9244
imp 9245 89
= 2211 112
imp 9247 89
all 9248
imp 9249 89
= 1104 5
imp 9251 89
all 9252
imp 9253 89
= 234 1
imp 4838 9255
imp 9254 9256
spec 214 127 2501
spec 9257 17 9258
= 374 168
imp 9260 89
all 9261
imp 9262 89
* 6 112
+ 9264 17
= 9265 337
+ 58 127
= 9267 337
imp 9268 587
imp 9266 9269
imp 9263 9270
+ 273 112
= 9272 298
+ 1403 234
= 9274 298
imp 9275 204
imp 9273 9276
imp 1906 9277
all 9278
+ 2145 127
= 9280 327
= 805 327
imp 9282 204
imp 9281 9283
imp 1572 9284
all 9285
all 9286
= 787 253
= 790 253
imp 9289 204
imp 9288 9290
imp 785 9291
all 9292
all 9293
all 9294
= 787 1035
= 790 1035
imp 9297 204
imp 9296 9298
imp 785 9299
all 9300
all 9301
all 9302
all 9303
spec 799 375 2501
spec 9304 1 9305
spec 9295 5 9306
spec 9287 112 9307
spec 9279 17 9308
spec 9271 127 9309
mp 173 9310 2501
mp 9239 9311 2501
mp 9233 9312 2501
mp 9250 9259 9313
= 297 168
imp 9315 89
all 9316
imp 9317 89
* 6 234
+ 9319 127
= 9320 337
+ 58 17
= 9322 337
imp 9323 4838
imp 9321 9324
imp 9318 9325
= 2406 373
imp 9327 89
all 9328
imp 9329 89
+ 273 234
= 9331 298
+ 1403 112
= 9333 298
imp 9334 204
imp 9332 9335
imp 9330 9336
all 9337
= 1097 335
imp 9339 89
all 9340
imp 9341 89
+ 2145 375
= 9343 327
imp 9344 9283
imp 9342 9345
all 9346
all 9347
spec 9295 112 9306
spec 9348 5 9349
spec 9338 127 9350
spec 9326 17 9351
mp 9230 9352 2501
mp 9233 9353 2501
mp 9239 9354 2501
mp 9246 9314 9355
mp 9223 2501 9356
+ 9231 5
= 9232 9358
= 4881 42
imp 9360 9223
= 7400 13
imp 9362 9041
all 9363
spec 46 112 2501
spec 9364 5 9365
spec 9361 9231 9366
= 9320 1
= 337 1
= 9265 9322
subst 4821 127 17 9356 4848
refl 9238
law 9372
subst 9370 17 127 9371 9373
= 1 9265
subst 9375 9238 375 2501 9373
subst 9369 9238 9358 9374 9376
subst 9368 375 9358 9377 2501
mp 9359 9367 9378
mp 2063 9357 9379
intro 9380
intro 9381
mp 9239 2501 2501
intro 9383
intro 9384
mp 9241 2501 9385
intro 9386
dne 9387
mp 9239 9382 9388
intro 9389
mp 173 2501 2501
intro 9391
intro 9392
mp 9241 2501 9393
intro 9394
dne 9395
mp 173 9390 9396
intro 9397
= 374 5
imp 9399 89
all 9400
imp 9401 89
+ 4278 17
= 9403 337
imp 9404 89
imp 9402 9405
imp 9406 89
subst 9407 234 193 2501 2501
mp 9242 9398 9408
intro 9409
mp 9233 2501 2501
intro 9411
intro 9412
mp 9235 2501 9413
intro 9414
dne 9415
mp 9233 9410 9416
intro 9417
mp 9230 2501 2501
intro 9419
intro 9420
mp 9235 2501 9421
intro 9422
dne 9423
mp 9230 9418 9424
intro 9425
* 1 234
+ 9427 127
= 9428 337
imp 9429 89
imp 5812 9430
imp 9431 89
subst 9432 234 193 2501 2501
mp 9236 9426 9433
mp 9226 2501 9434
intro 9435
gen 9436
mp 9198 9222 9437
intro 9438
dne 9439
intro 9440
intro 9441
gen 9442
gen 9443
gen 9444
gen 9445
gen 9446
gen 9447
mp 2075 9195 9448
intro 9449
= 4716 17
imp 9451 89
all 9452
imp 9453 89
imp 9454 191
= 25 373
imp 9456 89
all 9457
imp 9458 89
= 1033 376
imp 4750 1735
imp 9461 89
imp 9462 89
imp 9460 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9459 9477
imp 9478 89
imp 9455 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
all 9484
imp 2041 9485
all 9486
imp 465 191
= 25 0
imp 9489 89
all 9490
imp 9491 89
= 1033 0
imp 4421 1735
imp 9494 89
imp 9495 89
imp 9493 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9492 9510
imp 9511 89
imp 9488 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
all 9517
ind 2041
spec 9515 0 2501
spec 4473 1 4474
spec 8948 1 8949
mp 97 9522 8909
subst 191 0 1 2501 8954
mp 191 2501 9524
intro 9525
mp 5867 9523 9526
mp 469 9521 9527
mp 4472 9520 9528
intro 9529
mp 9517 2501 9530
intro 9531
imp 469 1231
imp 4421 1880
imp 9534 89
imp 9535 89
imp 4451 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 4450 9550
imp 9551 89
imp 9533 9552
imp 9553 89
spec 9515 51 2501
subst 2509 1 0 2501 2812
spec 1312 0 2501
subst 9554 0 1 9556 9557
mp 9554 9555 9558
intro 9559
mp 9517 2501 9560
intro 9561
mp 192 9532 9562
intro 9563
dne 9564
gen 9565
mp 9518 9519 9566
spec 198 1 2501
mp 192 9568 2501
= 1973 112
imp 9570 89
all 9571
imp 9572 89
imp 9573 191
= 113 335
imp 9575 89
all 9576
imp 9577 89
= 1771 338
imp 2007 1848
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
imp 9600 89
all 9601
imp 9602 89
= 336 17
imp 9604 89
all 9605
imp 9606 89
imp 9607 191
= 25 127
imp 9609 89
all 9610
imp 9611 89
= 1033 337
imp 1796 1735
imp 9614 89
imp 9615 89
imp 9613 9616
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
imp 9627 89
all 9628
imp 9629 89
imp 9612 9630
imp 9631 89
imp 9608 9632
imp 9633 89
imp 9634 89
all 9635
= 297 17
imp 9637 89
all 9638
imp 9639 89
imp 9640 191
= 25 234
imp 9642 89
all 9643
imp 9644 89
= 1033 298
imp 1503 1735
imp 9647 89
imp 9648 89
imp 9646 9649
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
imp 9660 89
all 9661
imp 9662 89
imp 9645 9663
imp 9664 89
imp 9641 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
spec 9670 1 2501
= 1644 127
imp 9672 89
all 9673
imp 9674 89
imp 9675 191
= 128 296
imp 9677 89
all 9678
imp 9679 89
= 1467 299
imp 1685 8699
imp 9682 89
imp 9683 89
imp 9681 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9680 9698
imp 9699 89
imp 9676 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
= 297 373
imp 9706 89
all 9707
imp 9708 89
imp 9709 191
= 1912 298
imp 1503 1951
imp 9712 89
imp 9713 89
imp 9711 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 2046 9728
imp 9729 89
imp 9710 9730
imp 9731 89
imp 9732 89
all 9733
imp 8753 89
all 9735
imp 9736 89
spec 9737 6 2501
= 5136 234
imp 9739 89
all 9740
imp 9741 89
imp 9742 191
= 2211 376
imp 9744 89
all 9745
imp 9746 89
= 5085 1043
imp 5182 5705
imp 9749 89
imp 9750 89
imp 9748 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9747 9765
imp 9766 89
imp 9743 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9675 216
imp 1538 1692
imp 9774 89
imp 9775 89
imp 1685 9776
imp 9777 89
imp 9778 89
imp 9681 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9680 9793
imp 9794 89
imp 9773 9795
imp 9796 89
spec 9770 8 2501
= 5136 5
imp 9799 89
all 9800
imp 9801 89
imp 9802 5043
= 8 376
imp 9804 89
all 9805
imp 9806 89
= 233 1043
imp 365 5051
imp 9809 89
imp 9810 89
imp 5182 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9807 9828
imp 9829 89
imp 9803 9830
imp 9831 89
= 1 127
refl 112
law 9834
subst 9833 112 168 2501 9835
= 297 112
imp 9837 89
all 9838
imp 9839 89
imp 9840 1461
= 1771 298
imp 1503 1823
imp 9843 89
imp 9844 89
imp 9842 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9246 9859
imp 9860 89
imp 9841 9861
imp 9862 89
= 2406 127
imp 9864 89
all 9865
imp 9866 89
imp 9867 2076
= 128 375
imp 9869 89
all 9870
imp 9871 89
= 1467 327
imp 2440 2163
imp 9874 89
imp 9875 89
imp 9873 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9872 9890
imp 9891 89
imp 9868 9892
imp 9893 89
= 2406 335
imp 9895 89
all 9896
imp 9897 89
imp 9898 191
= 336 375
imp 9900 89
all 9901
imp 9902 89
= 1578 327
imp 2440 1621
imp 9905 89
imp 9906 89
imp 9904 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9903 9921
imp 9922 89
imp 9899 9923
imp 9924 89
= 5136 335
imp 9926 89
all 9927
imp 9928 89
imp 9929 9489
= 336 376
imp 9931 89
all 9932
imp 9933 89
= 1578 1043
+ 375 127
* 59 9936
= 9937 17
imp 9938 89
imp 403 9939
imp 9940 89
imp 9941 89
imp 1614 9942
imp 9943 89
imp 9944 89
imp 5182 9945
imp 9946 89
imp 9947 89
imp 9935 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9934 9962
imp 9963 89
imp 9930 9964
imp 9965 89
imp 9925 9966
imp 9894 9967
= 1097 234
imp 9969 89
all 9970
imp 9971 89
imp 9972 1461
= 2211 337
imp 9974 89
all 9975
imp 9976 89
= 5085 253
imp 5110 1544
imp 9979 89
imp 9980 89
imp 1147 9981
imp 9982 89
imp 9983 89
imp 9978 9984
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
imp 9995 89
all 9996
imp 9997 89
imp 9977 9998
imp 9999 89
imp 9973 10000
imp 10001 89
= 1097 296
imp 10003 89
all 10004
imp 10005 89
imp 10006 191
= 297 337
imp 10008 89
all 10009
imp 10010 89
= 5146 253
imp 1147 5209
imp 10013 89
imp 10014 89
imp 10012 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10011 10029
imp 10030 89
imp 10007 10031
imp 10032 89
= 3418 296
imp 10034 89
all 10035
imp 10036 89
imp 10037 216
= 297 338
imp 10039 89
all 10040
imp 10041 89
= 5146 1511
imp 5206 1692
imp 10044 89
imp 10045 89
imp 3464 10046
imp 10047 89
imp 10048 89
imp 10043 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10042 10063
imp 10064 89
imp 10038 10065
imp 10066 89
imp 10033 10067
imp 10002 10068
all 10069
spec 5577 17 5578
spec 10070 5 10071
spec 9968 1 10072
mp 9863 10073 2501
mp 9732 10074 2501
subst 9832 168 112 9836 10075
mp 9797 9798 10076
intro 10077
mp 9772 2501 10078
intro 10079
gen 10080
mp 9734 9738 10081
intro 10082
dne 10083
mp 9705 2501 10084
intro 10085
gen 10086
mp 9636 9671 10087
intro 10088
dne 10089
mp 9603 2501 10090
intro 10091
gen 10092
mp 196 9569 10093
intro 10094
dne 10095
mp 9484 2501 10096
intro 10097
= 4479 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 1231
= 8 168
imp 10104 89
all 10105
imp 10106 89
= 233 296
imp 4523 1880
imp 10109 89
imp 10110 89
imp 10108 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10107 10125
imp 10126 89
imp 10103 10127
imp 10128 89
spec 9482 51 2501
= 4716 5
imp 10131 89
all 10132
imp 10133 89
imp 10134 1231
= 8 373
imp 10136 89
all 10137
imp 10138 89
= 233 376
imp 4750 1880
imp 10141 89
imp 10142 89
imp 10140 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10139 10157
imp 10158 89
imp 10135 10159
imp 10160 89
spec 1312 6 2501
subst 10161 0 1 9556 10162
mp 10129 10130 10163
intro 10164
mp 9484 2501 10165
intro 10166
mp 192 10098 10167
intro 10168
dne 10169
gen 10170
intro 10171
gen 10172
mp 9487 9567 10173
mp 2042 9450 10174
intro 10175
imp 8991 89
= 17 112
imp 10178 89
imp 9042 9207
imp 853 10180
spec 210 17 2501
spec 10181 112 10182
mp 1770 10183 5821
subst 5701 17 112 2501 5738
mp 8991 2501 10185
intro 10186
mp 10179 10184 10187
+ 335 5
= 10189 234
imp 10190 5461
+ 296 17
= 10192 375
imp 10193 5519
all 10194
+ 376 17
= 10196 337
= 2605 337
imp 10198 89
all 10199
imp 10200 89
imp 10201 1461
= 2580 298
imp 10203 89
all 10204
imp 10205 89
+ 253 112
= 10207 1035
imp 7981 1544
imp 10209 89
imp 10210 89
imp 2651 10211
imp 10212 89
imp 10213 89
imp 10208 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10206 10228
imp 10229 89
imp 10202 10230
imp 10231 89
= 2605 338
imp 10233 89
all 10234
imp 10235 89
imp 10236 191
= 1097 298
imp 10238 89
all 10239
imp 10240 89
+ 1511 112
= 10242 1035
imp 7001 1618
imp 10244 89
imp 10245 89
imp 2651 10246
imp 10247 89
imp 10248 89
imp 10243 10249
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
imp 10241 10263
imp 10264 89
imp 10237 10265
imp 10266 89
= 3551 338
imp 10268 89
all 10269
imp 10270 89
imp 10271 216
= 1097 299
imp 10273 89
all 10274
imp 10275 89
= 10242 1476
imp 7001 1692
imp 10278 89
imp 10279 89
imp 3597 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10276 10297
imp 10298 89
imp 10272 10299
imp 10300 89
imp 10267 10301
imp 10232 10302
imp 10197 10303
all 10304
all 10305
= 1455 298
= 2704 127
imp 10308 89
all 10309
imp 10310 89
imp 10311 1461
= 128 327
imp 10313 89
all 10314
imp 10315 89
= 1467 1156
imp 2750 1547
imp 10318 89
imp 10319 89
imp 10317 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10316 10334
imp 10335 89
imp 10312 10336
imp 10337 89
= 2704 335
imp 10339 89
all 10340
imp 10341 89
imp 10342 191
= 336 327
imp 10344 89
all 10345
imp 10346 89
= 1578 1156
imp 2750 1621
imp 10349 89
imp 10350 89
imp 10348 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10347 10365
imp 10366 89
imp 10343 10367
imp 10368 89
= 3687 335
imp 10370 89
all 10371
imp 10372 89
imp 10373 216
= 336 1043
imp 10375 89
all 10376
imp 10377 89
= 1578 1157
imp 3733 1695
imp 10380 89
imp 10381 89
imp 10379 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10378 10396
imp 10397 89
imp 10374 10398
imp 10399 89
imp 10369 10400
imp 10338 10401
imp 10307 10402
all 10403
all 10404
all 10405
spec 1723 127 2501
spec 10406 112 10407
spec 10306 1 10408
spec 10195 17 10409
spec 10191 5 10410
mp 1908 10411 2501
mp 2184 10412 2501
mp 2209 10413 2501
mp 5075 2501 10414
intro 10415
gen 10416
mp 1910 10188 10417
intro 10418
dne 10419
mp 2031 2501 10420
intro 10421
= 1 18
= 13 51
= 374 112
imp 10425 89
all 10426
imp 10427 89
imp 10428 1231
= 113 112
imp 10430 89
all 10431
imp 10432 89
= 1771 375
imp 1820 1288
imp 10435 89
imp 10436 89
imp 1070 10437
imp 10438 89
imp 10439 89
imp 10434 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10433 10454
imp 10455 89
imp 10429 10456
imp 10457 89
imp 10428 1461
imp 1070 1823
imp 10460 89
imp 10461 89
imp 10434 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10433 10476
imp 10477 89
imp 10459 10478
imp 10479 89
= 336 127
imp 10481 89
all 10482
imp 10483 89
imp 10484 2076
= 128 127
imp 10486 89
all 10487
imp 10488 89
= 1467 337
imp 1796 2163
imp 10491 89
imp 10492 89
imp 10490 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10489 10507
imp 10508 89
imp 10485 10509
imp 10510 89
imp 10484 191
imp 1796 8699
imp 10513 89
imp 10514 89
imp 10490 10515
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
imp 10526 89
all 10527
imp 10528 89
imp 10489 10529
imp 10530 89
imp 10512 10531
imp 10532 89
imp 10533 2064
imp 10511 10534
= 297 234
imp 10536 89
all 10537
imp 10538 89
imp 10539 1461
= 2211 234
imp 10541 89
all 10542
imp 10543 89
= 5085 298
imp 1503 9981
imp 10546 89
imp 10547 89
imp 10545 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10544 10562
imp 10563 89
imp 10540 10564
imp 10565 89
imp 10539 191
imp 1503 5705
imp 10568 89
imp 10569 89
imp 10545 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10544 10584
imp 10585 89
imp 10567 10586
imp 10587 89
imp 10588 104
imp 10566 10589
all 10590
= 2406 112
imp 10592 89
all 10593
imp 10594 89
imp 10595 1461
= 113 375
imp 10597 89
all 10598
imp 10599 89
= 1771 327
imp 2440 1823
imp 10602 89
imp 10603 89
imp 10601 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10600 10618
imp 10619 89
imp 10596 10620
imp 10621 89
imp 10595 191
imp 2440 1848
imp 10624 89
imp 10625 89
imp 10601 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10600 10640
imp 10641 89
imp 10623 10642
imp 10643 89
imp 10644 104
imp 10622 10645
all 10646
all 10647
spec 1874 17 2501
spec 10648 17 10649
spec 10591 5 10650
spec 10535 51 10651
imp 2081 2076
= 1467 127
imp 1258 2163
imp 10655 89
imp 10656 89
imp 10654 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 853 10671
imp 10672 89
imp 10653 10673
imp 10674 89
subst 10675 112 17 2501 2501
mp 10480 10652 10676
spec 1901 17 2501
mp 10458 10677 10678
subst 5742 5 51 10679 5773
imp 1642 191
imp 1572 10681
spec 8756 168 8757
spec 10682 1 10683
= 7 335
imp 10685 89
all 10686
imp 10687 89
subst 9833 112 17 2501 9835
spec 92 168 2501
subst 10688 17 112 10689 10690
mp 1906 10684 10691
mp 1972 10692 2501
subst 2509 1 0 10693 2812
subst 4388 0 1 10694 4231
subst 10424 51 5 10680 10695
refl 8
law 10697
subst 10423 8 51 10696 10698
imp 10688 1231
= 1578 127
imp 1614 1288
imp 10702 89
imp 10703 89
imp 1258 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 9207 10721
imp 10722 89
imp 10700 10723
imp 10724 89
= 373 193
refl 168
law 10727
subst 10726 17 112 10689 10728
spec 1901 168 2501
subst 10725 168 373 10729 10730
subst 8787 51 8 10699 10731
mp 2031 2501 10732
intro 10733
mp 10177 10422 10734
intro 10735
dne 10736
mp 2031 2501 10737
intro 10738
= 13 0
= 2 0
= 113 373
imp 10742 89
all 10743
imp 10744 89
imp 853 5812
imp 1460 10746
imp 108 4833
imp 8726 10748
all 10749
spec 125 373 2501
spec 10750 17 10751
spec 10747 168 10752
mp 1765 10753 2501
spec 102 17 2501
mp 10745 10754 10755
mp 1906 10684 10756
mp 1972 10757 2501
subst 2509 1 0 10758 2812
add0 0
law 10760
subst 10741 0 1 10759 10761
subst 10740 0 5 8762 10762
subst 10423 8 0 10763 10698
= 1644 5
imp 10765 89
all 10766
imp 10767 89
imp 10768 231
= 8 296
imp 10770 89
all 10771
imp 10772 89
= 233 299
imp 1685 412
imp 10775 89
imp 10776 89
imp 10774 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10773 10791
imp 10792 89
imp 10769 10793
imp 10794 89
imp 10768 10795
spec 435 373 2501
spec 10796 168 10797
mp 1977 10798 8834
subst 8787 0 8 10764 10799
mp 2031 2501 10800
intro 10801
mp 5808 10739 10802
intro 10803
dne 10804
intro 10805
intro 10806
gen 10807
gen 10808
gen 10809
gen 10810
mp 2037 10176 10811
intro 10812
spec 1031 1 2501
= 169 17
imp 10815 89
all 10816
imp 10817 89
imp 10818 1231
= 25 17
imp 10820 89
all 10821
imp 10822 89
= 1033 234
imp 1094 1288
imp 10825 89
imp 10826 89
imp 326 10827
imp 10828 89
imp 10829 89
imp 10824 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10823 10844
imp 10845 89
imp 10819 10846
imp 10847 89
* 52 51
= 10849 1
= 4554 5
= 8850 17
= 1283 5
imp 10853 10458
imp 1341 10854
imp 1437 10855
imp 1437 10856
imp 10852 10857
= 4888 112
= 297 378
imp 10860 89
all 10861
imp 10862 89
+ 383 234
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 89
imp 372 10872
imp 10873 89
imp 10874 89
imp 252 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
= 336 378
imp 10884 89
all 10885
imp 10886 89
+ 383 127
= 17 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 89
imp 372 10896
imp 10897 89
imp 10898 89
imp 252 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10484 1231
imp 1538 1288
imp 10909 89
imp 10910 89
imp 1796 10911
imp 10912 89
imp 10913 89
imp 10490 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10489 10928
imp 10929 89
imp 10908 10930
imp 10931 89
imp 1284 10932
imp 1341 10933
imp 10907 10934
imp 10883 10935
imp 10859 10936
all 10937
= 4890 127
imp 10539 1231
imp 5110 1288
imp 10941 89
imp 10942 89
imp 1503 10943
imp 10944 89
imp 10945 89
imp 10545 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10544 10960
imp 10961 89
imp 10940 10962
imp 10963 89
imp 1284 10964
imp 1341 10965
imp 365 10966
imp 1258 10967
imp 10939 10968
all 10969
all 10970
= 2406 375
imp 10972 89
all 10973
imp 10974 89
imp 10975 1231
= 1104 375
imp 10977 89
all 10978
imp 10979 89
= 1109 327
imp 1184 1288
imp 10982 89
imp 10983 89
imp 2440 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 10980 11001
imp 11002 89
imp 10976 11003
imp 11004 89
imp 1284 11005
imp 403 11006
imp 1094 11007
imp 326 11008
imp 10824 11009
all 11010
all 11011
all 11012
= 1097 337
imp 11014 89
all 11015
imp 11016 89
imp 11017 1102
= 2580 337
imp 11019 89
all 11020
imp 11021 89
= 10207 253
imp 7981 1190
imp 11024 89
imp 11025 89
imp 1147 11026
imp 11027 89
imp 11028 89
imp 11023 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11022 11043
imp 11044 89
imp 11018 11045
imp 11046 89
imp 1096 11047
imp 403 11048
imp 1820 11049
imp 1070 11050
imp 10434 11051
all 11052
all 11053
all 11054
all 11055
= 2605 375
imp 11057 89
all 11058
imp 11059 89
imp 11060 1102
= 1104 298
imp 11062 89
all 11063
imp 11064 89
= 1109 1035
imp 2651 1193
imp 11067 89
imp 11068 89
imp 11066 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11065 11083
imp 11084 89
imp 11061 11085
imp 11086 89
imp 1096 11087
imp 403 11088
imp 1094 11089
imp 1796 11090
imp 9613 11091
all 11092
all 11093
all 11094
all 11095
all 11096
spec 1225 5 2501
spec 11097 5 11098
spec 11056 51 11099
spec 11013 0 11100
spec 10971 1 11101
spec 10938 1 11102
spec 10858 51 11103
add0 5
law 11105
mp 10851 11104 11106
mp 987 11107 2501
mp 987 11108 2501
mp 455 11109 2501
* 5625 51
= 11111 1
spec 53 1 2501
= 11111 52
refl 10849
law 11115
subst 11114 52 1 11113 11116
subst 11112 52 1 11113 11117
mp 10850 11110 11118
mp 10848 2501 11119
intro 11120
gen 11121
mp 1030 10814 11122
intro 11123
dne 11124
gen 11125
mp 1902 10813 11126
intro 11127
= 234 127
= 375 234
* 375 193
* 234 193
= 11131 11132
* 337 193
= 11134 11131
= 337 375
imp 11135 11136
* 298 193
= 11138 221
= 298 5
imp 11139 11140
all 11141
spec 229 375 2501
spec 11142 234 11143
spec 11137 1 11144
= 6199 6032
* 337 572
= 11147 1
* 234 69
* 69 234
* 572 375
= 11151 1
* 375 572
= 1 11153
= 11153 1
= 11153 6032
refl 11149
law 11157
subst 11156 69 5997 6210 11158
subst 11155 6003 5988 6189 11159
subst 11154 11149 5988 11160 11158
= 11151 6047
refl 11150
law 11163
subst 11162 69 5997 6210 11164
subst 11152 6283 5988 6332 11165
subst 11152 5988 11149 11161 11166
= 1 11151
imp 7554 3031
imp 7585 3333
imp 11170 89
imp 11171 89
imp 2750 11172
imp 11173 89
imp 11174 89
imp 7561 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 7559 11189
imp 11190 89
imp 11169 11191
imp 11192 89
imp 7613 3362
imp 7678 3370
imp 11195 89
imp 11196 89
imp 7654 11197
imp 11198 89
imp 11199 89
imp 7620 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 7618 11214
imp 11215 89
imp 11194 11216
imp 11217 89
* 478 375
= 11219 127
imp 5846 11220
imp 7432 11221
imp 7727 11222
imp 7703 11223
imp 11218 11224
imp 7738 6711
imp 7804 6786
imp 11227 89
imp 11228 89
imp 7780 11229
imp 11230 89
imp 11231 89
imp 7746 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 7744 11246
imp 11247 89
imp 11226 11248
imp 11249 89
= 3918 234
imp 6863 11251
imp 1184 11252
imp 7854 11253
imp 7830 11254
imp 11250 11255
all 11256
imp 7865 6876
imp 7931 6951
imp 11259 89
imp 11260 89
imp 7907 11261
imp 11262 89
imp 11263 89
imp 7873 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 7871 11278
imp 11279 89
imp 11258 11280
imp 11281 89
imp 7981 7002
imp 2651 11283
imp 7957 11284
imp 11282 11285
all 11286
all 11287
imp 7992 7014
imp 8059 7089
imp 11290 89
imp 11291 89
imp 8035 11292
imp 11293 89
imp 11294 89
imp 8001 11295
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
imp 11306 89
all 11307
imp 11308 89
imp 7999 11309
imp 11310 89
imp 11289 11311
imp 11312 89
imp 7585 7114
imp 2750 11314
imp 7561 11315
imp 11313 11316
all 11317
all 11318
all 11319
spec 8200 234 8277
spec 11320 127 11321
spec 11288 112 11322
spec 11257 17 11323
spec 11225 5 11324
mp 11193 11325 2501
mp 7550 11326 2501
mp 7432 11327 2501
mp 1796 11328 2501
mp 365 11329 2501
subst 11168 11150 112 11330 11164
subst 2506 11150 11149 11167 11331
subst 8414 112 11149 11332 8287
= 1 5975
subst 11334 5972 8292 8421 8419
= 11147 6199
* 375 69
refl 11337
law 11338
subst 11336 69 5997 6210 11339
subst 11148 8458 8292 8600 11340
subst 11148 8292 5972 11335 11341
subst 11148 5972 11149 11333 11342
subst 11146 69 193 2501 11343
mp 11133 11145 11344
mp 11130 2501 11345
intro 11346
gen 11347
mp 5861 5944 11348
intro 11349
dne 11350
mp 11129 2501 11351
intro 11352
gen 11353
mp 5854 5855 11354
intro 11355
dne 11356
mp 9017 2501 11357
intro 11358
gen 11359
mp 5848 5849 11360
intro 11361
dne 11362
mp 8991 2501 11363
intro 11364
gen 11365
mp 5848 5849 11366
intro 11367
dne 11368
mp 37 2501 11369
intro 11370
gen 11371
mp 1769 5821 11372
intro 11373
dne 11374
mp 104 2501 11375
intro 11376
spec 8722 1 8758
mp 1765 11378 2501
mp 1869 11379 2501
subst 2509 1 0 11380 2812
subst 2064 0 1 11381 8761
mp 104 2501 11382
intro 11383
mp 5808 11377 11384
intro 11385
dne 11386
intro 11387
intro 11388
gen 11389
gen 11390
gen 11391
gen 11392
mp 1875 11128 11393
intro 11394
mp 1732 2501 2501
intro 11396
intro 11397
mp 1755 2501 11398
intro 11399
dne 11400
mp 1731 11401 2501
intro 11402
intro 11403
gen 11404
gen 11405
gen 11406
mp 1761 11395 11407
intro 11408
imp 1368 469
all 11410
imp 1726 11411
all 11412
imp 1341 469
all 11414
ind 1726
spec 1343 1 2501
mp 1341 11417 2501
subst 2509 1 51 11418 2812
spec 460 0 2501
subst 469 51 1 11419 11420
intro 11421
gen 11422
mp 11415 11416 11423
= 169 338
imp 11425 89
all 11426
imp 11427 89
imp 11428 292
all 11429
all 11430
* 1643 5
s 11432
= 374 11433
imp 11434 89
all 11435
imp 11436 89
* 1 11433
+ 11438 112
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11437 11444
imp 11445 89
imp 11446 89
imp 11431 11447
imp 11448 89
imp 11449 89
imp 252 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 5 527
imp 11459 89
imp 403 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11458 11465
spec 1412 5 2501
spec 11466 1 11467
mp 1368 11468 2501
subst 5742 5 1403 2501 5773
= 456 786
imp 11471 89
all 11472
imp 11473 89
imp 469 11474
imp 9203 11475
spec 476 168 2501
spec 11476 1 11477
spec 460 17 2501
mp 4725 11478 11479
imp 403 469
spec 11481 1 2501
mp 1402 11482 2501
mp 469 11480 11483
subst 469 1403 5 11470 11484
intro 11485
mp 1404 2501 2501
intro 11487
intro 11488
mp 1406 2501 11489
intro 11490
dne 11491
mp 1404 11486 11492
intro 11493
mp 1402 2501 2501
intro 11495
intro 11496
mp 1406 2501 11497
intro 11498
dne 11499
mp 1402 11494 11500
intro 11501
mp 1407 11502 2501
mp 465 2501 11503
intro 11504
gen 11505
mp 1409 11469 11506
intro 11507
dne 11508
intro 11509
gen 11510
intro 11511
gen 11512
mp 11413 11424 11513
mp 1727 11409 11514
intro 11515
imp 5140 5043
imp 5206 5051
imp 11518 89
imp 11519 89
imp 5182 11520
imp 11521 89
imp 11522 89
imp 5147 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 5145 11537
imp 11538 89
imp 11517 11539
imp 11540 89
= 4814 0
imp 5263 11542
+ 337 375
* 59 11544
= 11545 17
imp 11546 89
imp 403 11547
imp 11548 89
imp 11549 89
imp 5294 11550
imp 11551 89
imp 11552 89
imp 3464 11553
imp 11554 89
imp 11555 89
imp 5270 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 5268 11570
imp 11571 89
imp 11543 11572
imp 11573 89
imp 10271 4451
+ 298 337
* 59 11576
= 11577 17
imp 11578 89
imp 403 11579
imp 11580 89
imp 11581 89
imp 7001 11582
imp 11583 89
imp 11584 89
imp 3597 11585
imp 11586 89
imp 11587 89
imp 10277 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 10276 11602
imp 11603 89
imp 11575 11604
imp 11605 89
* 296 1
* 377 11607
* 11608 233
= 11609 5981
s 5978
+ 11611 1
= 11612 4498
imp 11613 89
all 11614
imp 11615 89
+ 4503 5978
= 17 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 89
imp 4496 11625
imp 11626 89
imp 11627 89
imp 252 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
s 5979
+ 11637 1
= 11638 1923
imp 11639 89
all 11640
imp 11641 89
+ 1928 5979
= 17 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11642 11648
imp 11649 89
imp 11650 89
imp 1920 11651
imp 11652 89
imp 11653 89
imp 252 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
+ 376 296
= 11663 338
+ 338 376
= 11665 299
= 374 1923
imp 11667 89
all 11668
imp 11669 89
+ 1928 112
= 17 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 11670 11676
imp 11677 89
imp 11678 89
imp 1920 11679
imp 11680 89
imp 11681 89
imp 252 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
* 5981 1
* 11691 1686
= 11692 5978
= 1686 0
imp 6516 11694
+ 327 298
* 59 11696
= 11697 17
imp 11698 89
imp 403 11699
imp 11700 89
imp 11701 89
imp 6547 11702
imp 11703 89
imp 11704 89
imp 3733 11705
imp 11706 89
imp 11707 89
imp 6523 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 6521 11722
imp 11723 89
imp 11695 11724
imp 11725 89
imp 11693 11726
imp 11690 11727
imp 6483 11728
imp 6510 11729
imp 11666 11730
+ 299 338
= 11732 1043
= 374 1589
imp 11734 89
all 11735
imp 11736 89
+ 1594 112
= 17 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
imp 11745 89
imp 1586 11746
imp 11747 89
imp 11748 89
imp 252 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
= 5046 5979
= 5045 0
imp 6576 11759
+ 253 327
* 59 11761
= 11762 17
imp 11763 89
imp 403 11764
imp 11765 89
imp 11766 89
imp 6644 11767
imp 11768 89
imp 11769 89
imp 6620 11770
imp 11771 89
imp 11772 89
imp 6583 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 6581 11787
imp 11788 89
imp 11760 11789
imp 11790 89
imp 11758 11791
imp 11757 11792
imp 5206 11793
imp 6697 11794
imp 11733 11795
all 11796
+ 1043 299
= 11798 1511
= 374 1660
imp 11800 89
all 11801
imp 11802 89
+ 1665 112
= 17 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11803 11809
imp 11810 89
imp 11811 89
imp 1657 11812
imp 11813 89
imp 11814 89
imp 252 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
= 11544 0
imp 6710 11824
+ 1035 253
* 59 11826
= 11827 17
imp 11828 89
imp 403 11829
imp 11830 89
imp 11831 89
imp 6780 11832
imp 11833 89
imp 11834 89
imp 6756 11835
imp 11836 89
imp 11837 89
imp 6719 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 6717 11852
imp 11853 89
imp 11825 11854
imp 11855 89
imp 11546 11856
imp 11823 11857
imp 5294 11858
imp 3464 11859
imp 11799 11860
all 11861
all 11862
= 11576 0
imp 6875 11864
+ 1156 1035
* 59 11866
= 11867 17
imp 11868 89
imp 403 11869
imp 11870 89
imp 11871 89
imp 6945 11872
imp 11873 89
imp 11874 89
imp 6921 11875
imp 11876 89
imp 11877 89
imp 6884 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 6882 11892
imp 11893 89
imp 11865 11894
imp 11895 89
imp 11578 11896
imp 403 11897
imp 7001 11898
imp 3597 11899
imp 10277 11900
all 11901
all 11902
all 11903
imp 7013 1102
imp 7083 1190
imp 11906 89
imp 11907 89
imp 7059 11908
imp 11909 89
imp 11910 89
imp 7022 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 7020 11925
imp 11926 89
imp 11905 11927
imp 11928 89
imp 1096 11929
imp 403 11930
imp 6547 11931
imp 3733 11932
imp 6523 11933
all 11934
all 11935
all 11936
all 11937
= 1033 1120
= 7122 375
imp 11940 89
all 11941
imp 11942 89
imp 11943 1102
= 1104 2624
imp 11945 89
all 11946
imp 11947 89
= 1109 3698
imp 7171 1193
imp 11950 89
imp 11951 89
imp 11949 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11948 11966
imp 11967 89
imp 11944 11968
imp 11969 89
imp 1096 11970
imp 403 11971
imp 1094 11972
imp 6620 11973
imp 11939 11974
all 11975
all 11976
all 11977
all 11978
all 11979
spec 1225 338 2501
spec 11980 376 11981
spec 11938 233 11982
spec 11904 296 11983
spec 11863 5981 11984
spec 11797 377 11985
spec 11731 11607 11986
= 11665 1
+ 376 234
s 11989
+ 338 375
s 11991
= 11992 193
refl 11990
law 11994
subst 11993 11989 337 2501 11995
+ 234 375
+ 51 11997
+ 51 11998
= 1 11992
= 11992 1
+ 11998 51
+ 375 337
+ 51 12003
+ 12004 51
= 12005 1
+ 11997 51
+ 51 12007
+ 12003 51
+ 51 12009
= 12010 456
= 12009 1
+ 51 375
+ 234 12013
+ 375 456
+ 51 1104
= 12015 12016
+ 337 8
+ 5 2580
= 12018 12019
all 12020
spec 34 234 2501
spec 12021 51 12022
spec 12017 375 12023
+ 234 2824
+ 375 2936
= 12026 1104
+ 1 337
= 2580 12028
spec 15 375 2501
spec 12029 51 12030
refl 12025
law 12032
subst 12027 2824 12013 12031 12033
+ 12003 1
+ 375 2580
= 12035 12036
+ 6197 1
= 12038 12018
all 12039
spec 23 234 2501
spec 12040 375 12041
spec 12037 51 12042
subst 12012 12025 12014 12034 12043
subst 12012 12014 11998 12024 12044
refl 12008
law 12046
subst 12011 12007 11998 12045 12047
+ 12004 1
+ 51 12035
= 12049 12050
spec 7395 11997 7396
spec 12051 51 12052
subst 12006 12008 11999 12048 12053
s 11998
= 1 12005
+ 11998 0
s 12057
+ 12004 0
s 12059
= 12060 193
add0 11998
law 12062
refl 12058
law 12064
subst 12061 12057 11998 12063 12065
addS 11998 0
law 12067
subst 12006 12058 12055 12066 12068
refl 12002
law 12070
subst 12056 12002 12055 12069 12071
= 11991 1
+ 12013 234
+ 6217 375
= 12075 1
+ 51 5045
+ 51 11544
= 12078 456
spec 12029 234 12030
refl 12077
law 12081
subst 12079 5045 11997 12080 12082
+ 6217 1
+ 51 2580
= 12084 12085
spec 7395 375 7396
spec 12086 234 12087
subst 12076 12077 11998 12083 12088
= 11991 2814
= 338 1
= 1 2936
= 2936 1
= 6252 193
add0 375
law 12095
refl 3309
law 12097
subst 12094 3308 375 12096 12098
addS 375 0
law 12100
subst 12093 3309 376 12099 12101
refl 2824
law 12103
subst 12092 2824 376 12102 12104
subst 12091 2824 12013 12031 12105
refl 11989
law 12107
subst 12090 376 12013 12106 12108
subst 12073 12074 11998 12089 12109
subst 11993 11989 11998 12110 11995
subst 12001 12055 12002 12072 12111
subst 12001 12002 11999 12054 12112
subst 12000 11990 11999 12113 11995
+ 12013 3023
+ 6217 12013
= 12116 1
+ 375 3023
+ 51 12118
+ 337 12013
+ 51 12120
= 12121 456
= 12120 1
+ 337 456
= 12124 12085
+ 298 8
+ 5 2679
= 12126 12127
all 12128
spec 34 375 2501
spec 12129 51 12130
spec 12125 234 12131
subst 12123 12077 11998 12083 12132
refl 12119
law 12134
subst 12122 12118 11998 12133 12135
spec 12086 3023 12087
subst 12117 12119 11999 12136 12137
+ 12013 296
+ 6217 376
= 12140 12084
refl 12139
law 12142
subst 12141 296 3023 3320 12143
+ 1 376
= 11665 12145
refl 11663
law 12147
subst 12146 376 12013 12106 12148
subst 11988 12139 12115 12144 12149
subst 11988 12115 11999 12138 12150
subst 11988 11999 11990 12114 12151
subst 11988 11990 338 11996 12152
mp 11664 11987 12153
mp 6483 12154 7543
* 1511 112
s 12156
+ 12157 1
= 12158 1589
imp 12159 89
all 12160
imp 12161 89
+ 1594 12156
= 17 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12162 12168
imp 12169 89
imp 12170 89
imp 1586 12171
imp 12172 89
imp 12173 89
imp 252 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 5902 12182
spec 1027 375 2501
spec 12183 5 12184
mp 1820 12185 2501
mp 11662 12155 12186
* 1043 112
s 12188
+ 12189 1
= 12190 1923
imp 12191 89
all 12192
imp 12193 89
+ 1928 12188
= 17 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12194 12200
imp 12201 89
imp 12202 89
imp 1920 12203
imp 12204 89
imp 12205 89
imp 252 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 6863 12214
spec 1027 234 2501
spec 12215 1 12216
mp 5846 12217 2501
mp 11636 12187 12218
* 5981 377
* 12220 1686
= 12221 1
* 5 11607
* 12223 127
* 376 12224
* 377 1
* 12226 112
* 296 12227
+ 12225 12228
* 17 377
* 12230 234
* 338 12231
* 5982 127
* 376 12233
+ 12232 12234
= 12235 1
* 376 17
* 296 17
+ 12237 12238
* 338 112
* 376 112
+ 12240 12241
= 12242 4818
= 1 298
= 1 11991
subst 12245 11989 337 2501 12108
refl 337
law 12247
subst 12244 337 11989 12246 12248
= 12242 1
+ 5987 6074
+ 17 12251
+ 17 12252
* 11990 17
* 11992 112
= 1 12255
= 12255 1
* 11999 17
+ 51 12004
* 12259 112
= 12260 1
* 11998 17
+ 4249 12262
* 12004 112
+ 4251 12264
= 12265 1
+ 17 12262
+ 112 12264
= 12268 113
= 12264 1
* 11997 17
+ 4249 12271
* 12003 112
+ 4251 12273
= 12274 1
+ 17 12271
+ 112 12273
= 12277 113
= 12273 1
+ 6042 6087
+ 2513 8487
= 12281 1
+ 5987 6087
+ 6011 8487
+ 6011 1
= 12284 12285
refl 12283
law 12287
subst 12286 6087 6074 8492 12288
+ 1 8487
= 12281 12290
refl 12280
law 12292
subst 12291 6042 5987 6050 12293
subst 12282 12283 12251 12289 12294
* 12003 1
+ 6032 6199
= 12296 12297
spec 6202 375 6203
spec 12298 17 12299
subst 12279 12280 12251 12295 12300
refl 12276
law 12302
subst 12278 12271 12251 12301 12303
+ 1 12273
= 12274 12305
refl 12272
law 12307
subst 12306 4249 17 4257 12308
subst 12275 12276 12252 12304 12309
* 12004 1
+ 55 12296
= 12311 12312
spec 4273 11997 4274
spec 12313 17 12314
subst 12270 12272 12252 12310 12315
refl 12267
law 12317
subst 12269 12262 12252 12316 12318
+ 1 12264
= 12265 12320
refl 12263
law 12322
subst 12321 4249 17 4257 12323
subst 12266 12267 12253 12319 12324
* 12259 1
+ 55 12311
= 12326 12327
spec 4273 11998 4274
spec 12328 17 12329
subst 12261 12263 12253 12325 12330
= 12255 4278
refl 12254
law 12333
subst 12332 11990 11999 12113 12334
subst 12257 12258 12253 12331 12335
subst 12256 12254 12253 12336 12334
+ 17 6074
+ 17 5987
+ 12338 12339
+ 112 8299
+ 112 6011
+ 12341 12342
= 12343 1
+ 6074 12339
+ 17 12345
+ 8299 12342
+ 112 12347
= 12348 113
= 12347 1
+ 6074 5987
+ 17 12351
+ 8299 6011
+ 112 12353
= 12354 113
+ 8299 1
+ 1 8299
= 12356 12357
spec 15 6074 2501
spec 12358 5987 12359
refl 12352
law 12361
subst 12355 12351 12251 12360 12362
+ 8299 113
+ 112 12356
= 12364 12365
* 127 298
+ 12367 8
+ 12367 1
+ 5 12369
= 12368 12370
all 12371
spec 34 6074 2501
spec 12372 17 12373
spec 12366 5987 12374
subst 12350 12352 12252 12363 12375
refl 12346
law 12377
subst 12349 12345 12252 12376 12378
+ 12341 1
= 12380 12365
+ 4822 1
= 12382 4934
all 12383
spec 23 17 2501
spec 12384 6074 12385
spec 12381 12339 12386
subst 12344 12346 12253 12379 12387
+ 12338 12238
+ 12341 12241
= 12390 12380
= 12241 1
* 3023 17
* 12013 112
= 12394 1
+ 4249 6042
+ 4251 2513
= 12397 1
+ 17 6042
+ 112 2513
= 12400 113
refl 12399
law 12402
subst 12401 6042 5987 6050 12403
+ 1 2513
= 12397 12405
refl 12396
law 12407
subst 12406 4249 17 4257 12408
subst 12398 12399 12339 12404 12409
* 12013 1
+ 55 6032
= 12411 12412
spec 4273 234 4274
spec 12413 17 12414
subst 12395 12396 12339 12410 12415
= 12241 4278
refl 12238
law 12418
subst 12417 296 3023 3320 12419
subst 12392 12393 12339 12416 12420
refl 12389
law 12422
subst 12391 12238 12339 12421 12423
+ 1 12241
= 12242 12425
= 12240 1
* 12013 17
* 6217 112
= 12429 1
+ 4249 6087
+ 4251 8487
= 12432 1
+ 17 6087
+ 112 8487
= 12435 113
refl 12434
law 12437
subst 12436 6087 6074 8492 12438
= 12432 12290
refl 12431
law 12441
subst 12440 4249 17 4257 12442
subst 12433 12434 12338 12439 12443
* 6217 1
+ 55 6199
= 12445 12446
spec 4273 375 4274
spec 12447 17 12448
subst 12430 12431 12338 12444 12449
= 12240 4278
refl 12237
law 12452
subst 12451 376 12013 12106 12453
subst 12427 12428 12338 12450 12454
refl 12239
law 12456
subst 12426 12237 12338 12455 12457
subst 12250 12389 12340 12424 12458
subst 12250 12340 12253 12388 12459
subst 12250 12253 12254 12337 12460
subst 12243 11989 337 12249 12461
* 338 1
+ 12463 12234
= 12464 12242
= 1 12231
+ 375 296
= 12467 337
imp 10201 1102
imp 2651 11026
imp 12470 89
imp 12471 89
imp 10208 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 10206 12486
imp 12487 89
imp 12469 12488
imp 12489 89
+ 337 376
= 12491 298
* 70 234
= 12493 112
imp 11690 12494
imp 1796 12495
imp 7432 12496
imp 12492 12497
imp 11193 12498
+ 298 338
= 12500 327
= 2155 127
imp 11757 12502
imp 5110 12503
imp 7727 12504
imp 12501 12505
imp 11218 12506
all 12507
+ 327 299
= 12509 253
imp 11823 3919
imp 1184 12511
imp 1147 12512
imp 12510 12513
imp 11250 12514
all 12515
all 12516
imp 403 1186
imp 7981 12518
imp 2651 12519
imp 10208 12520
imp 11282 12521
all 12522
all 12523
all 12524
imp 7992 1102
imp 8059 1190
imp 12527 89
imp 12528 89
imp 8035 12529
imp 12530 89
imp 12531 89
imp 8001 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 7999 12546
imp 12547 89
imp 12526 12548
imp 12549 89
imp 7585 1443
imp 2750 12551
imp 7561 12552
imp 12550 12553
all 12554
all 12555
all 12556
all 12557
= 8098 375
imp 12559 89
all 12560
imp 12561 89
imp 12562 1102
= 1104 1148
imp 12564 89
all 12565
imp 12566 89
= 1109 2715
imp 8144 1193
imp 12569 89
imp 12570 89
imp 12568 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12567 12585
imp 12586 89
imp 12563 12587
imp 12588 89
= 1033 1119
imp 7654 1444
imp 12590 12591
imp 12589 12592
all 12593
all 12594
all 12595
all 12596
all 12597
spec 1453 337 2501
spec 12598 375 12599
spec 12558 127 12600
spec 12525 296 12601
spec 12517 17 12602
spec 12508 5 12603
spec 12499 11607 12604
mp 12490 12605 2501
= 12491 1
subst 12245 11989 11998 12110 12108
= 12491 2580
refl 12467
law 12610
subst 12609 296 3023 3320 12611
subst 12607 12118 11998 12133 12612
subst 12607 11998 11989 12608 12613
subst 12607 11989 337 2501 12614
mp 12468 12606 12615
mp 1796 12616 2501
mp 1820 12617 2501
mp 11636 12618 12218
refl 12224
law 12620
subst 12466 12224 17 12619 12621
* 376 1
+ 12240 12623
= 12624 12242
= 1 12233
= 11989 337
imp 10236 2585
imp 7001 3923
imp 12629 89
imp 12630 89
imp 2651 12631
imp 12632 89
imp 12633 89
imp 10243 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 10241 12648
imp 12649 89
imp 12628 12650
imp 12651 89
= 2704 299
imp 12653 89
all 12654
imp 12655 89
imp 12656 1102
= 2605 327
imp 12658 89
all 12659
imp 12660 89
= 6522 1156
imp 6547 1190
imp 12663 89
imp 12664 89
imp 2750 12665
imp 12666 89
imp 12667 89
imp 12662 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12661 12682
imp 12683 89
imp 12657 12684
imp 12685 89
= 11991 298
* 11691 127
= 12688 112
imp 6863 12689
imp 6483 12690
imp 7432 12691
imp 12687 12692
imp 12686 12693
= 6713 1043
imp 12695 89
all 12696
imp 12697 89
imp 12698 3031
= 2704 253
imp 12700 89
all 12701
imp 12702 89
= 6582 1119
imp 6644 3333
imp 12705 89
imp 12706 89
imp 7654 12707
imp 12708 89
imp 12709 89
imp 12704 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12703 12724
imp 12725 89
imp 12699 12726
imp 12727 89
+ 299 337
= 12729 327
= 1539 127
imp 5902 12731
imp 5206 12732
imp 7727 12733
imp 12730 12734
imp 12728 12735
all 12736
= 6878 1511
imp 12738 89
all 12739
imp 12740 89
imp 12741 3362
= 6713 1035
imp 12743 89
all 12744
imp 12745 89
= 6718 1148
imp 6780 3370
imp 12748 89
imp 12749 89
imp 7780 12750
imp 12751 89
imp 12752 89
imp 12747 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12746 12767
imp 12768 89
imp 12742 12769
imp 12770 89
+ 1043 298
= 12772 253
imp 7512 2156
imp 5294 12774
imp 1147 12775
imp 12773 12776
imp 12771 12777
all 12778
all 12779
= 7016 1476
imp 12781 89
all 12782
imp 12783 89
imp 12784 6711
= 6878 1156
imp 12786 89
all 12787
imp 12788 89
= 6883 1111
imp 6945 6786
imp 12791 89
imp 12792 89
imp 7907 12793
imp 12794 89
imp 12795 89
imp 12790 12796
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
imp 12807 89
all 12808
imp 12809 89
imp 12789 12810
imp 12811 89
imp 12785 12812
imp 12813 89
imp 403 3919
imp 7001 12815
imp 2651 12816
imp 10243 12817
imp 12814 12818
all 12819
all 12820
all 12821
= 7128 1157
imp 12823 89
all 12824
imp 12825 89
imp 12826 1102
= 7016 1119
imp 12828 89
all 12829
imp 12830 89
= 7021 2616
imp 8035 11908
imp 12833 89
imp 12834 89
imp 12832 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12831 12849
imp 12850 89
imp 12827 12851
imp 12852 89
imp 6547 1443
imp 2750 12854
imp 12662 12855
imp 12853 12856
all 12857
all 12858
all 12859
all 12860
spec 12598 376 12599
spec 12861 112 12862
spec 12822 234 12863
spec 12780 17 12864
spec 12737 377 12865
spec 12694 1 12866
mp 12652 12867 2501
mp 12627 12868 2501
mp 1796 12869 2501
mp 11662 12870 12186
mp 5846 12871 2501
refl 12227
law 12873
subst 12626 12227 17 12872 12874
subst 12625 17 12227 12875 12457
subst 12465 17 12224 12622 12876
subst 12236 12239 5981 12462 12877
* 1 4860
* 112 234
* 5 12880
* 1 12881
* 234 375
* 112 12883
* 5 12884
* 1 12885
* 5 6011
* 1 12887
* 5 127
* 1 12889
* 127 234
* 5 12891
* 1 12892
* 127 12883
* 5 12894
* 1 12895
* 127 375
* 5 12897
* 1 12898
+ 12896 12899
+ 12893 12900
+ 12890 12901
+ 12888 12902
+ 12886 12903
+ 12882 12904
+ 12879 12905
= 1 12235
+ 12886 12888
+ 12882 12908
+ 12879 12909
+ 12902 12910
* 17 12883
* 5 12912
* 375 337
* 234 12914
* 17 12915
* 5 12916
+ 12917 5991
+ 12913 12918
+ 5988 12919
* 5 5599
* 17 12897
* 5 12922
* 127 12914
* 17 12924
* 5 12925
* 127 337
* 17 12927
* 5 12928
+ 12926 12929
+ 12923 12930
+ 12921 12931
+ 12920 12932
= 12933 1
+ 12888 12901
+ 12886 12935
+ 12882 12936
+ 12879 12937
+ 12890 12938
+ 12929 12919
+ 12926 12940
+ 12923 12941
+ 12921 12942
+ 5988 12943
= 12944 1
+ 12890 12937
+ 12879 12946
+ 5988 12942
+ 12921 12948
+ 12921 1
= 12949 12950
= 12948 1
+ 12890 12936
+ 12882 12953
+ 5988 12941
+ 12923 12955
+ 12923 1
= 12956 12957
= 12955 1
+ 12890 12935
+ 12886 12960
+ 5988 12940
+ 12926 12962
+ 12926 1
= 12963 12964
+ 12929 1
+ 5988 12966
+ 5988 1
+ 12929 12968
= 12967 12969
+ 6012 8
+ 5 6014
= 12971 12972
all 12973
spec 34 12890 2501
spec 12974 12888 12975
spec 12970 12901 12976
refl 12961
law 12978
subst 12965 12960 12903 12977 12979
+ 5988 12964
+ 12926 12968
= 12981 12982
spec 12974 12886 12975
spec 12983 12935 12984
subst 12959 12961 12904 12980 12985
refl 12954
law 12987
subst 12958 12953 12904 12986 12988
+ 5988 12957
+ 12923 12968
= 12990 12991
spec 12974 12882 12975
spec 12992 12936 12993
subst 12952 12954 12905 12989 12994
refl 12947
law 12996
subst 12951 12946 12905 12995 12997
+ 5988 12950
+ 12921 12968
= 12999 13000
spec 12974 12879 12975
spec 13001 12937 13002
subst 12945 12947 12906 12998 13003
+ 12901 12910
+ 12890 13005
+ 12919 12932
+ 5988 13007
= 13008 12968
= 13007 1
+ 12888 12900
+ 12886 13011
+ 12882 13012
+ 12879 13013
+ 12893 13014
+ 12929 12918
+ 12926 13016
+ 12923 13017
+ 12921 13018
+ 12913 13019
= 13020 1
+ 12893 13013
+ 12879 13022
+ 12913 13018
+ 12921 13024
= 13025 12950
= 13024 1
+ 12893 13012
+ 12882 13028
+ 12913 13017
+ 12923 13030
= 13031 12957
= 13030 1
+ 12893 13011
+ 12886 13034
+ 12913 13016
+ 12926 13036
= 13037 12964
+ 12913 12966
+ 12913 1
+ 12929 13040
= 13039 13041
* 112 12914
* 17 13043
+ 13044 8
+ 13044 1
+ 5 13046
= 13045 13047
all 13048
spec 34 12893 2501
spec 13049 12888 13050
spec 13042 12900 13051
refl 13035
law 13053
subst 13038 13034 12935 13052 13054
+ 12913 12964
+ 12926 13040
= 13056 13057
spec 13049 12886 13050
spec 13058 13011 13059
subst 13033 13035 12936 13055 13060
refl 13029
law 13062
subst 13032 13028 12936 13061 13063
+ 12913 12957
+ 12923 13040
= 13065 13066
spec 13049 12882 13050
spec 13067 13012 13068
subst 13027 13029 12937 13064 13069
refl 13023
law 13071
subst 13026 13022 12937 13070 13072
+ 12913 12950
+ 12921 13040
= 13074 13075
spec 13049 12879 13050
spec 13076 13013 13077
subst 13021 13023 12938 13073 13078
+ 12900 12910
+ 12893 13080
+ 12918 12932
+ 12913 13082
= 13083 13040
= 13082 1
+ 12888 12899
+ 12886 13086
+ 12882 13087
+ 12879 13088
+ 12896 13089
+ 12929 5991
+ 12926 13091
+ 12923 13092
+ 12921 13093
+ 12917 13094
= 13095 1
+ 12896 13088
+ 12879 13097
+ 12917 13093
+ 12921 13099
= 13100 12950
= 13099 1
+ 12896 13087
+ 12882 13103
+ 12917 13092
+ 12923 13105
= 13106 12957
= 13105 1
+ 12896 13086
+ 12886 13109
+ 12917 13091
+ 12926 13111
= 13112 12964
+ 12917 12966
+ 12917 1
+ 12929 13115
= 13114 13116
* 337 298
* 375 13118
* 112 13119
* 17 13120
+ 13121 8
+ 13121 1
+ 5 13123
= 13122 13124
all 13125
spec 34 12896 2501
spec 13126 12888 13127
spec 13117 12899 13128
refl 13110
law 13130
subst 13113 13109 13011 13129 13131
+ 12917 12964
+ 12926 13115
= 13133 13134
spec 13126 12886 13127
spec 13135 13086 13136
subst 13108 13110 13012 13132 13137
refl 13104
law 13139
subst 13107 13103 13012 13138 13140
+ 12917 12957
+ 12923 13115
= 13142 13143
spec 13126 12882 13127
spec 13144 13087 13145
subst 13102 13104 13013 13141 13146
refl 13098
law 13148
subst 13101 13097 13013 13147 13149
+ 12917 12950
+ 12921 13115
= 13151 13152
spec 13126 12879 13127
spec 13153 13088 13154
subst 13096 13098 13014 13150 13155
+ 12899 12910
+ 12896 13157
+ 5991 12932
+ 12917 13159
= 13160 13115
= 13159 1
+ 12899 12909
+ 12879 13163
+ 5991 12931
+ 12921 13165
= 13166 12950
= 13165 1
+ 12899 12908
+ 12882 13169
+ 5991 12930
+ 12923 13171
= 13172 12957
= 13171 1
+ 12899 12888
+ 12886 13175
+ 5991 12929
+ 12926 13177
= 13178 12964
+ 5991 1
+ 1 5991
= 13180 13181
spec 15 12899 2501
spec 13182 12888 13183
refl 13176
law 13185
subst 13179 13175 13086 13184 13186
+ 5991 12964
+ 12926 13180
= 13188 13189
* 112 5999
* 17 13191
+ 13192 8
+ 13192 1
+ 5 13194
= 13193 13195
all 13196
spec 34 12899 2501
spec 13197 12886 13198
spec 13190 12888 13199
subst 13174 13176 13087 13187 13200
refl 13170
law 13202
subst 13173 13169 13087 13201 13203
+ 5991 12957
+ 12923 13180
= 13205 13206
spec 13197 12882 13198
spec 13207 12908 13208
subst 13168 13170 13088 13204 13209
refl 13164
law 13211
subst 13167 13163 13088 13210 13212
+ 5991 12950
+ 12921 13180
= 13214 13215
spec 13197 12879 13198
spec 13216 12909 13217
subst 13162 13164 13089 13213 13218
refl 13158
law 13220
subst 13161 13157 13089 13219 13221
+ 12918 1
+ 12917 13180
= 13223 13224
+ 13121 5
+ 13226 1
= 13227 13122
all 13228
spec 23 12896 2501
spec 13229 12899 13230
spec 13225 12910 13231
subst 13085 13158 13090 13222 13232
subst 13085 13090 13014 13156 13233
refl 13081
law 13235
subst 13084 13080 13014 13234 13236
+ 12919 1
+ 12913 13223
= 13238 13239
+ 13044 5
+ 13241 1
= 13242 13045
all 13243
spec 23 12893 2501
spec 13244 12900 13245
spec 13240 12910 13246
subst 13010 13081 13015 13237 13247
subst 13010 13015 12938 13079 13248
refl 13006
law 13250
subst 13009 13005 12938 13249 13251
+ 12920 1
+ 5988 13238
= 13253 13254
+ 6012 5
+ 13256 1
= 13257 12971
all 13258
spec 23 12890 2501
spec 13259 12901 13260
spec 13255 12910 13261
subst 12934 13006 12939 13252 13262
subst 12934 12939 12906 13004 13263
+ 12902 12228
+ 12920 12234
= 13266 13253
= 12234 1
+ 12879 12888
* 3023 13269
+ 12921 12929
* 12013 13271
= 13272 1
+ 12882 12886
+ 13269 13274
+ 12923 12926
+ 13271 13276
= 13277 1
+ 12888 13274
+ 12879 13279
+ 12929 13276
+ 12921 13281
= 13282 12950
= 13281 1
+ 12888 12886
+ 12882 13285
+ 12929 12926
+ 12923 13287
= 13288 12957
+ 1 12929
= 12966 13290
spec 15 12888 2501
spec 13291 12886 13292
refl 13286
law 13294
subst 13289 13285 12908 13293 13295
+ 12929 12957
+ 12923 12966
= 13297 13298
* 234 298
* 112 13300
* 17 13301
+ 13302 8
+ 13302 1
+ 5 13304
= 13303 13305
all 13306
spec 34 12888 2501
spec 13307 12882 13308
spec 13299 12886 13309
subst 13284 13286 12909 13296 13310
refl 13280
law 13312
subst 13283 13279 12909 13311 13313
+ 13271 1
+ 12921 12966
= 13315 13316
* 17 12880
+ 13318 5
+ 13319 1
+ 13318 8
= 13320 13321
all 13322
spec 23 12879 2501
spec 13323 12888 13324
spec 13317 13274 13325
subst 13278 13280 12910 13314 13326
* 51 13269
* 234 13269
+ 13328 13329
* 51 13271
* 375 13271
+ 13331 13332
= 13333 1
+ 13269 13329
+ 13271 13332
= 13336 13315
= 13332 1
* 234 12879
* 234 12888
+ 13339 13340
* 375 12921
* 375 12929
+ 13342 13343
= 13344 1
+ 12882 13340
+ 12923 13343
= 13347 12957
= 13343 1
* 234 12887
* 1 13350
* 375 12928
* 5 13352
= 13353 59
= 13352 1
* 234 6011
* 5 13356
* 375 12927
* 17 13358
= 13359 70
= 13358 1
* 12880 375
* 12897 1
* 127 6032
= 13363 13364
* 6085 1
* 234 59
= 13366 13367
all 13368
spec 86 112 2501
spec 13369 234 13370
spec 13365 375 13371
* 3804 375
* 3830 337
= 13374 8343
spec 6048 112 6049
refl 13373
law 13377
subst 13375 3804 12880 13376 13378
= 1 13374
* 3830 1
* 375 4026
= 13381 13382
spec 6062 112 6063
spec 13383 375 13384
subst 13380 13373 13356 13385 13378
subst 13361 13373 13362 13379 13386
subst 13361 13362 12884 13372 13387
refl 13357
law 13389
subst 13360 13356 12884 13388 13390
* 6072 6011
spec 6077 6011 6083
* 6085 6011
* 6087 12927
* 1 12927
= 13395 13396
refl 13394
law 13398
subst 13397 6085 6072 6091 13399
= 1 13395
spec 6098 6011 6099
subst 13401 13394 13350 13402 13399
subst 13355 13394 13392 13400 13403
subst 13355 13392 13357 13393 13404
subst 13355 13357 12885 13391 13405
refl 13351
law 13407
subst 13354 13350 12885 13406 13408
* 9427 12887
* 8513 1
* 5 6032
= 13411 13412
spec 86 1 2501
spec 85 234 13414
spec 13413 12887 13415
* 4059 12887
* 8520 12928
* 1 12928
= 13418 13419
spec 6048 1 6049
refl 13417
law 13422
subst 13420 4059 9427 13421 13423
= 1 13418
* 8520 1
* 375 59
= 13426 13427
spec 6062 1 6063
spec 13428 12887 13429
subst 13425 13417 13340 13430 13423
subst 13349 13417 13410 13424 13431
subst 13349 13410 13351 13416 13432
subst 13349 13351 12886 13409 13433
refl 13346
law 13435
subst 13348 13340 12886 13434 13436
+ 1 13343
= 13344 13438
= 13342 1
* 234 4860
* 1 13441
* 375 5599
* 5 13443
= 13444 59
= 13443 1
* 5 3804
* 17 3830
= 13448 70
refl 13447
law 13450
subst 13449 3804 12880 13376 13451
* 6072 112
spec 6077 112 6083
* 6085 112
* 6087 127
= 13456 4953
refl 13455
law 13458
subst 13457 6085 6072 6091 13459
= 1 13456
spec 6098 112 6099
subst 13461 13455 13441 13462 13459
subst 13446 13455 13453 13460 13463
subst 13446 13453 13447 13454 13464
subst 13446 13447 12881 13452 13465
refl 13442
law 13467
subst 13445 13441 12881 13466 13468
* 9427 4860
spec 13413 4860 13415
* 4059 4860
* 8520 5599
* 1 5599
= 13473 13474
refl 13472
law 13476
subst 13475 4059 9427 13421 13477
= 1 13473
spec 13428 4860 13429
subst 13479 13472 13339 13480 13477
subst 13440 13472 13470 13478 13481
subst 13440 13470 13442 13471 13482
subst 13440 13442 12882 13469 13483
refl 13341
law 13485
subst 13439 13339 12882 13484 13486
subst 13345 13346 13274 13437 13487
* 375 12950
+ 13342 6032
= 13489 13490
spec 6238 12879 6239
spec 13491 12888 13492
subst 13338 13341 13274 13488 13493
refl 13335
law 13495
subst 13337 13329 13274 13494 13496
+ 1 13332
= 13333 13498
= 13331 1
* 51 12879
* 51 12888
+ 13501 13502
* 51 12921
* 51 12929
+ 13504 13505
= 13506 1
+ 12879 13502
+ 12921 13505
= 13509 12950
spec 56 12888 2501
refl 13508
law 13512
subst 13510 13502 12888 13511 13513
+ 1 13505
= 13506 13515
spec 56 12879 2501
refl 13503
law 13518
subst 13516 13501 12879 13517 13519
subst 13507 13508 13269 13514 13520
* 51 12950
+ 13504 55
= 13522 13523
* 51 8
+ 238 55
= 13525 13526
all 13527
spec 74 51 2501
spec 13528 12879 13529
spec 13524 12888 13530
subst 13500 13503 13269 13521 13531
refl 13330
law 13533
subst 13499 13328 13269 13532 13534
subst 13334 13335 13275 13497 13535
spec 12413 13269 12414
subst 13273 13330 13275 13536 13537
subst 13273 13275 12910 13327 13538
* 3023 12227
* 12013 12233
= 13541 12411
= 12233 1
* 1 8513
+ 64 13544
* 13545 112
* 6278 127
= 13547 1
* 64 112
* 13544 112
+ 13549 13550
* 5997 127
* 6018 127
+ 13552 13553
= 13554 1
+ 12879 13550
+ 12921 13553
= 13557 12950
= 13553 1
* 8513 112
* 1 13560
* 6017 127
* 5 13562
= 13563 59
= 13562 1
* 5 2513
* 17 2590
= 13567 70
spec 8490 112 8491
refl 13566
law 13570
subst 13568 2513 6011 13569 13571
spec 8517 112 8518
subst 13565 13566 12887 13572 13573
refl 13561
law 13575
subst 13564 13560 12887 13574 13576
* 6018 1
* 5 8515
= 13578 13579
spec 85 8513 13414
spec 13580 112 13581
subst 13559 13561 12888 13577 13582
refl 13556
law 13584
subst 13558 13550 12888 13583 13585
+ 1 13553
= 13554 13587
* 5997 1
* 5 70
= 13589 13590
spec 85 5 13414
spec 13591 112 13592
refl 13551
law 13594
subst 13588 13549 12879 13593 13595
subst 13555 13556 13269 13586 13596
* 6278 1
+ 13589 13578
= 13598 13599
+ 4854 5
* 13601 1
+ 6328 59
= 13602 13603
all 13604
spec 80 64 2501
spec 13605 13544 13606
spec 13600 112 13607
subst 13548 13551 13269 13597 13608
= 12233 4953
= 5982 1
+ 5 8513
* 13612 1
= 6353 1
+ 59 13411
= 6358 1
+ 64 13411
+ 5997 1
= 6362 13618
= 6357 1
* 5 6047
= 6367 1
* 64 375
spec 13591 375 13592
= 6372 8343
= 70 4853
spec 66 5 2501
spec 13626 1 13627
refl 2155
law 13629
subst 13625 59 64 13628 13630
= 1 6372
spec 6081 1 6082
spec 84 375 13633
subst 13632 2155 13621 13634 13630
subst 13622 2155 13623 13631 13635
subst 13622 13623 13544 13624 13636
= 6387 70
spec 8490 1 8491
refl 13412
law 13640
subst 13638 6032 6047 13639 13641
spec 8517 1 8518
subst 13620 13412 13621 13642 13643
subst 13620 13621 13544 13637 13644
refl 13617
law 13646
subst 13619 13411 13544 13645 13647
+ 1 6357
= 6358 13649
refl 13615
law 13651
subst 13650 59 64 13628 13652
subst 13616 13617 13545 13648 13653
* 6352 1
+ 70 8515
= 13655 13656
spec 5655 8513 5656
spec 13657 1 13658
subst 13614 13615 13545 13654 13659
= 5982 64
= 5981 1
* 12013 5
= 6418 1
+ 238 8520
= 6421 1
+ 5 8520
= 6424 25
refl 13667
law 13669
subst 13668 8520 8513 8525 13670
+ 1 6111
= 6421 13672
spec 56 5 2501
refl 13665
law 13675
subst 13673 238 5 13674 13676
subst 13666 13667 13612 13671 13677
spec 12447 5 12448
subst 13664 13665 13612 13678 13679
= 5981 4853
refl 377
law 13682
subst 13681 376 12013 12106 13683
subst 13662 13663 13612 13680 13684
refl 12226
law 13686
subst 13661 377 13612 13685 13687
subst 13611 13613 13545 13660 13688
subst 13610 12226 13545 13689 12874
subst 13543 13546 13269 13609 13690
refl 13540
law 13692
subst 13542 12227 13269 13691 13693
* 1 12233
= 12234 13695
refl 12228
law 13697
subst 13696 296 3023 3320 13698
subst 13268 13540 13270 13694 13699
subst 13268 13270 12910 13539 13700
refl 13265
law 13702
subst 13267 12228 12910 13701 13703
+ 1 12234
= 12235 13705
= 12232 1
+ 12890 12893
* 12013 13708
+ 5988 12913
* 6217 13710
= 13711 1
+ 13708 12900
+ 13710 1
+ 5988 13040
= 13714 13715
spec 13259 12893 13260
spec 13716 12900 13717
* 51 13708
* 375 13708
+ 13719 13720
* 51 13710
* 337 13710
+ 13722 13723
= 13724 1
+ 13708 13720
+ 13710 13723
= 13727 13714
= 13723 1
+ 12899 12896
spec 13182 12896 13183
* 375 12890
* 375 12893
+ 13732 13733
* 337 5988
* 337 12913
+ 13735 13736
= 13737 1
+ 12899 13733
+ 5991 13736
= 13740 13180
= 13736 1
* 375 12892
* 1 13743
* 337 12912
* 5 13745
= 13746 59
= 13745 1
* 375 12891
* 5 13749
* 337 12883
* 17 13751
= 13752 70
= 13751 1
* 127 9026
* 234 9048
= 13756 4059
spec 8490 234 8491
refl 13755
law 13759
subst 13757 9026 12883 13758 13760
* 12897 234
* 5989 1
* 234 6199
= 13763 13764
all 13428
spec 86 127 2501
spec 13766 375 13767
spec 13765 234 13768
* 3830 234
* 3856 375
= 13771 6047
spec 8490 127 8491
refl 13770
law 13774
subst 13772 3830 12897 13773 13775
= 1 13771
* 3856 1
* 337 4059
= 13778 13779
spec 8503 127 8504
spec 13780 234 13781
subst 13777 13770 13749 13782 13775
subst 13754 13770 13762 13776 13783
subst 13754 13762 13755 13769 13784
subst 13754 13755 12894 13761 13785
refl 13750
law 13787
subst 13753 13749 12894 13786 13788
* 8513 12891
spec 8517 12891 8518
* 8520 12891
* 6111 12883
* 1 12883
= 13793 13794
refl 13792
law 13796
subst 13795 8520 8513 8525 13797
= 1 13793
spec 8532 12891 8533
subst 13799 13792 13743 13800 13797
subst 13748 13792 13790 13798 13801
subst 13748 13790 13750 13791 13802
subst 13748 13750 12895 13789 13803
refl 13744
law 13805
subst 13747 13743 12895 13804 13806
* 6047 12892
* 6123 1
* 5 6199
= 13809 13810
spec 85 375 13414
spec 13811 12892 13812
* 6032 12892
* 6058 12912
* 1 12912
= 13815 13816
refl 13814
law 13818
subst 13817 6032 6047 13639 13819
= 1 13815
spec 8503 1 8504
spec 6061 12892 13822
subst 13821 13814 13733 13823 13819
subst 13742 13814 13808 13820 13824
subst 13742 13808 13744 13813 13825
subst 13742 13744 12896 13807 13826
refl 13739
law 13828
subst 13741 13733 12896 13827 13829
+ 1 13736
= 13737 13831
= 13735 1
* 375 12889
* 1 13834
* 337 5987
* 5 13836
= 13837 59
= 13836 1
* 5 3830
= 6300 70
refl 13840
law 13842
subst 13841 3830 12897 13773 13843
* 8513 127
spec 8517 127 8518
* 8520 127
* 6111 234
= 13848 9427
refl 13847
law 13850
subst 13849 8520 8513 8525 13851
= 1 13848
spec 8532 127 8533
subst 13853 13847 13834 13854 13851
subst 13839 13847 13845 13852 13855
subst 13839 13845 13840 13846 13856
subst 13839 13840 12898 13844 13857
refl 13835
law 13859
subst 13838 13834 12898 13858 13860
* 6047 12889
spec 13811 12889 13812
* 6032 12889
* 6058 5987
* 1 5987
= 13865 13866
refl 13864
law 13868
subst 13867 6032 6047 13639 13869
= 1 13865
spec 6061 12889 13822
subst 13871 13864 13732 13872 13869
subst 13833 13864 13862 13870 13873
subst 13833 13862 13835 13863 13874
subst 13833 13835 12899 13861 13875
refl 13734
law 13877
subst 13832 13732 12899 13876 13878
subst 13738 13739 13730 13830 13879
* 337 12968
+ 13735 6199
= 13881 13882
* 298 8
+ 8376 6116
= 13884 13885
all 13886
spec 74 375 2501
spec 13887 12890 13888
spec 13883 12893 13889
subst 13729 13734 13730 13880 13890
subst 13729 13730 12900 13731 13891
refl 13726
law 13893
subst 13728 13720 12900 13892 13894
+ 1 13723
= 13724 13896
= 13722 1
* 51 12890
* 51 12893
+ 13899 13900
* 51 5988
* 51 12913
+ 13902 13903
= 13904 1
+ 12890 13900
+ 5988 13903
= 13907 12968
spec 56 12893 2501
refl 13906
law 13910
subst 13908 13900 12893 13909 13911
+ 1 13903
= 13904 13913
spec 56 12890 2501
refl 13901
law 13916
subst 13914 13899 12890 13915 13917
subst 13905 13906 13708 13912 13918
* 51 12968
+ 13902 55
= 13920 13921
spec 13528 12890 13529
spec 13922 12893 13923
subst 13898 13901 13708 13919 13924
refl 13721
law 13926
subst 13897 13719 13708 13925 13927
subst 13725 13726 13713 13895 13928
spec 12447 13708 12448
subst 13712 13721 13713 13929 13930
subst 13712 13713 12902 13718 13931
* 12013 12224
* 6217 12231
= 13934 12445
= 12231 1
* 1 6072
+ 64 13937
* 13938 127
+ 5997 8292
* 13940 234
= 13941 1
* 64 127
* 13937 127
+ 13943 13944
* 8292 234
+ 6283 13946
= 13947 1
+ 12890 13944
+ 5988 13946
= 13950 12968
= 13946 1
* 6072 127
* 1 13953
* 6074 234
* 5 13955
= 13956 59
= 13955 1
* 5 9002
* 17 9026
= 13960 70
spec 6048 127 6049
refl 13959
law 13963
subst 13961 9002 12891 13962 13964
spec 6077 127 6083
subst 13958 13959 12892 13965 13966
refl 13954
law 13968
subst 13957 13953 12892 13967 13969
* 8292 1
* 5 6075
= 13971 13972
spec 85 6072 13414
spec 13973 127 13974
subst 13952 13954 12893 13970 13975
refl 13949
law 13977
subst 13951 13944 12893 13976 13978
+ 1 13946
= 13947 13980
spec 13591 127 13592
refl 13945
law 13983
subst 13981 13943 12890 13982 13984
subst 13948 13949 13708 13979 13985
* 13940 1
+ 13589 13971
= 13987 13988
spec 13605 13937 13606
spec 13989 127 13990
subst 13942 13945 13708 13986 13991
= 12231 9427
= 12230 1
+ 1 9427
* 5 13995
* 17 13612
= 13997 1
* 5 9427
+ 59 13999
* 17 8513
+ 69 14001
= 14002 1
+ 64 13999
+ 5997 14001
= 14005 13618
= 14001 1
* 64 234
spec 13591 234 13592
= 5972 6047
refl 1539
law 14011
subst 14010 59 64 13628 14012
= 1 5972
spec 84 234 13633
subst 14014 1539 13999 14015 14012
subst 14007 1539 14008 14013 14016
subst 14007 14008 13937 14009 14017
refl 14004
law 14019
subst 14006 13999 13937 14018 14020
+ 1 14001
= 14002 14022
refl 14000
law 14024
subst 14023 59 64 13628 14025
subst 14003 14004 13938 14021 14026
spec 5640 1 5641
spec 72 9427 14028
subst 13998 14000 13938 14027 14029
= 12230 70
= 377 1
* 3023 1
= 13663 1
+ 55 4059
= 13665 1
+ 1 4059
= 13667 8
refl 14037
law 14039
subst 14038 4059 9427 13421 14040
+ 1 8520
= 13665 14042
spec 56 1 2501
refl 14035
law 14045
subst 14043 55 1 14044 14046
subst 14036 14037 13995 14041 14047
spec 12413 1 12414
subst 14034 14035 13995 14048 14049
= 377 64
refl 11607
law 14052
subst 14051 296 3023 3320 14053
subst 14032 14033 13995 14050 14054
refl 12223
law 14056
subst 14031 11607 13995 14055 14057
subst 13994 13996 13938 14030 14058
subst 13993 12223 13938 14059 12621
subst 13936 13939 13708 13992 14060
refl 13933
law 14062
subst 13935 12224 13708 14061 14063
* 1 12231
= 12232 14065
refl 12225
law 14067
subst 14066 376 12013 12106 14068
subst 13707 13933 13709 14064 14069
subst 13707 13709 12902 13932 14070
refl 12229
law 14072
subst 13706 12225 12902 14071 14073
subst 12236 13265 12911 13704 14074
subst 12236 12911 12906 13264 14075
subst 12907 12229 12906 14076 14073
* 5 12883
* 1 14078
+ 14079 13544
+ 13937 14080
+ 64 14081
+ 112 127
* 14082 14083
* 17 12914
* 5 14085
+ 14086 6018
+ 8292 14087
+ 5997 14088
+ 127 234
* 14089 14090
= 14091 1
+ 12879 12890
+ 14093 12937
+ 12921 5988
+ 14095 12942
= 14096 1
+ 14095 1
= 14098 13000
spec 13323 12890 13324
spec 14099 12937 14100
subst 14097 12947 12906 12998 14101
* 64 14083
* 14081 14083
+ 14103 14104
* 5997 14090
* 14088 14090
+ 14106 14107
= 14108 1
+ 14093 14104
+ 14095 14107
= 14111 14098
= 14107 1
+ 12882 12893
+ 14114 13012
+ 12923 12913
+ 14116 13017
= 14117 1
+ 14116 1
= 14119 13066
* 112 5989
* 17 14121
+ 14122 5
+ 14123 1
+ 14122 8
= 14124 14125
all 14126
spec 23 12882 2501
spec 14127 12893 14128
spec 14120 13012 14129
subst 14118 13029 12937 13064 14130
* 13937 14083
* 14080 14083
+ 14132 14133
* 8292 14090
* 14087 14090
+ 14135 14136
= 14137 1
+ 14114 14133
+ 14116 14136
= 14140 14119
= 14136 1
+ 12886 12896
+ 14143 13086
+ 12926 12917
+ 14145 13091
= 14146 1
+ 14145 1
= 14148 13134
* 234 13118
* 112 14150
* 17 14151
+ 14152 5
+ 14153 1
+ 14152 8
= 14154 14155
all 14156
spec 23 12886 2501
spec 14157 12896 14158
spec 14149 13086 14159
subst 14147 13110 13012 13132 14160
* 14079 14083
* 13544 14083
+ 14162 14163
* 14086 14090
* 6018 14090
+ 14165 14166
= 14167 1
+ 14143 14163
+ 14145 14166
= 14170 14148
= 14166 1
* 13544 127
+ 13550 14173
+ 13553 6284
= 14175 1
+ 12888 14173
+ 12929 6284
= 14178 12966
= 6284 1
* 1 13845
= 6295 59
= 6294 1
subst 14183 13840 12898 13844 13846
refl 14181
law 14185
subst 14182 13845 12898 14184 14186
spec 13580 127 13581
subst 14180 14181 12899 14187 14188
refl 14177
law 14190
subst 14179 14173 12899 14189 14191
+ 1 6284
= 14175 14193
refl 14174
law 14195
subst 14194 13550 12888 13583 14196
subst 14176 14177 13086 14192 14197
* 6018 128
+ 13553 13578
= 14199 14200
* 6021 8
* 6021 5
+ 14203 6317
= 14202 14204
all 14205
spec 74 13544 2501
spec 14206 112 14207
spec 14201 127 14208
subst 14172 14174 13086 14198 14209
refl 14169
law 14211
subst 14171 14163 13086 14210 14212
+ 1 14166
= 14167 14214
= 14165 1
* 14079 112
* 14079 127
+ 14217 14218
* 14086 127
* 14086 234
+ 14220 14221
= 14222 1
+ 12886 14218
+ 12926 14221
= 14225 12964
= 14221 1
* 14078 127
* 1 14228
* 14085 234
* 5 14230
= 14231 59
= 14230 1
* 12883 127
* 5 14234
* 12914 234
* 17 14236
= 14237 70
= 14236 1
* 234 12897
* 375 5989
= 14241 1
* 12891 375
* 12883 1
* 234 6032
= 14244 14245
spec 13766 234 13767
spec 14246 375 14247
* 9002 375
* 9026 337
= 14250 8343
refl 14249
law 14252
subst 14251 9002 12891 13962 14253
= 1 14250
* 9026 1
* 375 4059
= 14256 14257
spec 6062 127 6063
spec 14258 375 14259
subst 14255 14249 14240 14260 14253
subst 14242 14249 14243 14254 14261
subst 14242 14243 12894 14248 14262
* 234 3830
* 375 3856
= 14265 6032
refl 14264
law 14267
subst 14266 3830 12897 13773 14268
* 12914 1
* 375 6199
= 14270 14271
spec 6062 375 6063
spec 14272 127 14273
subst 14239 14264 14240 14269 14274
subst 14239 14240 12894 14263 14275
refl 14235
law 14277
subst 14238 14234 12894 14276 14278
* 14085 1
* 17 14270
= 14280 14281
spec 6081 12883 6082
spec 14282 127 14283
subst 14233 14235 12895 14279 14284
refl 14229
law 14286
subst 14232 14228 12895 14285 14287
* 14086 1
* 5 14280
= 14289 14290
spec 85 14078 13414
spec 14291 127 14292
subst 14227 14229 12896 14288 14293
refl 14224
law 14295
subst 14226 14218 12896 14294 14296
+ 1 14221
= 14222 14298
= 14220 1
* 14078 112
* 1 14301
* 14085 127
* 5 14303
= 14304 59
= 14303 1
* 12883 112
* 5 14307
* 12914 127
* 17 14309
= 14310 70
= 14309 1
* 234 2513
* 375 2590
= 14314 6032
refl 14313
law 14316
subst 14315 2513 6011 13569 14317
spec 14272 112 14273
subst 14312 14313 13356 14318 14319
subst 14312 13356 12884 13388 14320
refl 14308
law 14322
subst 14311 14307 12884 14321 14323
spec 14282 112 14283
subst 14306 14308 12885 14324 14325
refl 14302
law 14327
subst 14305 14301 12885 14326 14328
spec 14291 112 14292
subst 14300 14302 12886 14329 14330
refl 14219
law 14332
subst 14299 14217 12886 14331 14333
subst 14223 14224 14143 14297 14334
* 14086 128
+ 14220 14289
= 14336 14337
* 112 13118
* 17 14339
* 14340 8
* 14340 5
* 14340 1
+ 14342 14343
= 14341 14344
all 14345
spec 74 14079 2501
spec 14346 112 14347
spec 14338 127 14348
subst 14216 14219 14143 14335 14349
refl 14164
law 14351
subst 14215 14162 14143 14350 14352
subst 14168 14169 14144 14213 14353
* 14087 1
+ 14289 13578
= 14355 14356
+ 14340 5
* 14358 1
+ 14343 59
= 14359 14360
all 14361
spec 80 14079 2501
spec 14362 13544 14363
spec 14357 14083 14364
subst 14142 14164 14144 14354 14365
subst 14142 14144 13012 14161 14366
refl 14139
law 14368
subst 14141 14133 13012 14367 14369
+ 1 14136
= 14137 14371
= 14135 1
* 13937 112
+ 14374 13944
* 8292 127
+ 14376 13946
= 14377 1
+ 12882 13944
+ 12923 13946
= 14380 12957
refl 14379
law 14382
subst 14381 13944 12893 13976 14383
= 14377 13980
= 14376 1
* 1 13453
* 6074 127
* 5 14388
= 14389 59
= 14388 1
subst 14391 13447 12881 13452 13454
refl 14387
law 14393
subst 14390 13453 12881 14392 14394
spec 13973 112 13974
subst 14386 14387 12882 14395 14396
refl 14375
law 14398
subst 14385 14374 12882 14397 14399
subst 14378 14379 14114 14384 14400
* 8292 128
+ 14376 13971
= 14402 14403
* 8300 8
* 8300 5
* 8300 1
+ 14406 14407
= 14405 14408
all 14409
spec 74 13937 2501
spec 14410 112 14411
spec 14404 127 14412
subst 14373 14375 14114 14401 14413
refl 14134
law 14415
subst 14372 14132 14114 14414 14416
subst 14138 14139 14115 14370 14417
* 14088 1
+ 13971 14355
= 14419 14420
+ 8300 5
* 14422 1
+ 14407 59
= 14423 14424
all 14425
spec 80 13937 2501
spec 14426 14080 14427
spec 14421 14083 14428
subst 14113 14134 14115 14418 14429
subst 14113 14115 12937 14131 14430
refl 14110
law 14432
subst 14112 14104 12937 14431 14433
+ 1 14107
= 14108 14435
= 14106 1
+ 13549 13943
+ 13552 6283
= 14439 1
+ 12879 13943
+ 12921 6283
= 14442 12950
refl 14441
law 14444
subst 14443 13943 12890 13982 14445
+ 1 6283
= 14439 14447
refl 14438
law 14449
subst 14448 13549 12879 13593 14450
subst 14440 14441 14093 14446 14451
* 5997 128
+ 13552 13589
= 14453 14454
* 4854 8
* 4854 5
+ 14457 6328
= 14456 14458
all 14459
spec 74 64 2501
spec 14460 112 14461
spec 14455 127 14462
subst 14437 14438 14093 14452 14463
refl 14105
law 14465
subst 14436 14103 14093 14464 14466
subst 14109 14110 14094 14434 14467
* 14089 1
+ 13589 14419
= 14469 14470
spec 13605 14081 13606
spec 14471 14083 14472
subst 14092 14105 14094 14468 14473
subst 14092 14094 12906 14102 14474
* 14082 233
* 14089 1686
= 14477 14469
= 2211 7400
spec 15 127 2501
spec 14479 112 14480
refl 14476
law 14482
subst 14478 233 14083 14481 14483
* 1 1686
= 12221 14485
= 12220 1
* 13612 13995
* 6352 13612
= 14489 1
+ 13938 14080
+ 13940 1
+ 8292 1
+ 5997 14493
= 14492 14494
+ 13601 1
+ 4854 8
= 14496 14497
all 14498
spec 23 64 2501
spec 14499 13937 14500
spec 14495 14080 14501
* 8513 13995
+ 13996 14503
* 6017 13612
+ 13997 14505
= 14506 1
+ 13938 14503
+ 13940 14505
= 14509 14492
= 14505 1
+ 13544 14079
+ 6018 1
+ 1 6018
= 14513 14514
spec 15 13544 2501
spec 14515 14079 14516
* 8513 9427
+ 13411 14518
* 6017 8513
+ 6357 14520
= 14521 1
+ 13544 14518
+ 6018 14520
= 14524 14513
= 14520 1
* 5 13794
* 5 12914
* 17 14528
= 14529 1
* 64 12883
spec 13591 12883 13592
* 59 12883
* 69 12914
* 1 12914
= 14534 14535
refl 14533
law 14537
subst 14536 59 64 13628 14538
= 1 14534
spec 84 12883 13633
subst 14540 14533 14527 14541 14538
subst 14530 14533 14531 14539 14542
subst 14530 14531 14079 14532 14543
* 375 9427
* 5 14545
* 337 8513
* 17 14547
= 14548 70
= 14547 1
* 1 9026
* 5 9048
= 14552 59
refl 14551
law 14554
subst 14553 9026 12883 13758 14555
* 6047 234
spec 13811 234 13812
* 6032 234
* 6058 375
= 14560 6047
refl 14559
law 14562
subst 14561 6032 6047 13639 14563
= 1 14560
spec 6061 234 13822
subst 14565 14559 14545 14566 14563
subst 14550 14559 14557 14564 14567
subst 14550 14557 14551 14558 14568
subst 14550 14551 13794 14556 14569
refl 14546
law 14571
subst 14549 14545 13794 14570 14572
spec 8517 9427 8518
subst 14526 14546 14527 14573 14574
subst 14526 14527 14079 14544 14575
refl 14523
law 14577
subst 14525 14518 14079 14576 14578
+ 1 14520
= 14521 14580
refl 14519
law 14582
subst 14581 13411 13544 13645 14583
subst 14522 14523 14512 14579 14584
* 6017 8
+ 6357 8515
= 14586 14587
* 6020 8
* 6020 5
+ 14590 6308
= 14589 14591
all 14592
spec 74 8513 2501
spec 14593 1 14594
spec 14588 9427 14595
subst 14511 14519 14512 14585 14596
subst 14511 14512 14080 14517 14597
refl 14508
law 14599
subst 14510 14503 14080 14598 14600
+ 1 14505
= 14506 14602
refl 14504
law 14604
subst 14603 13996 13938 14030 14605
subst 14507 14508 14491 14601 14606
spec 13657 13995 13658
subst 14490 14504 14491 14607 14608
subst 14490 14491 14082 14502 14609
* 13612 11607
* 6352 377
= 14612 13655
refl 14611
law 14614
subst 14613 11607 13995 14055 14615
* 1 377
= 12220 14617
refl 11608
law 14619
subst 14618 377 13612 13685 14620
subst 14487 14611 14488 14616 14621
subst 14487 14488 14082 14610 14622
refl 11609
law 14624
subst 14486 11608 14082 14623 14625
subst 12222 14476 14084 14484 14626
subst 12222 14084 12906 14475 14627
subst 12222 12906 12229 14077 14628
subst 12222 12229 5981 12878 14629
mp 11610 12219 14630
mp 11606 2501 14631
intro 14632
gen 14633
mp 5848 5849 14634
intro 14635
dne 14636
mp 11574 2501 14637
intro 14638
gen 14639
mp 5848 5849 14640
intro 14641
dne 14642
mp 11541 2501 14643
intro 14644
gen 14645
mp 5848 5849 14646
intro 14647
dne 14648
intro 14649
intro 14650
intro 14651
gen 14652
gen 14653
gen 14654
gen 14655
gen 14656
mp 1724 11516 14657
intro 14658
mp 1211 2501 2501
intro 14660
intro 14661
mp 1213 2501 14662
intro 14663
dne 14664
spec 1106 112 2501
mp 1034 14666 2501
intro 14667
mp 1108 14665 14668
= 11150 112
= 11151 127
* 2047 337
= 14672 234
* 9002 298
= 14674 375
* 9026 327
= 14676 1
= 1 337
= 2704 1122
imp 14679 89
all 14680
imp 14681 89
+ 1127 327
= 17 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
imp 14690 89
imp 1118 14691
imp 14692 89
imp 14693 89
imp 252 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
= 6713 2626
imp 14703 89
all 14704
imp 14705 89
+ 2631 253
= 17 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
imp 14714 89
imp 2623 14715
imp 14716 89
imp 14717 89
imp 252 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
= 374 2626
imp 14727 89
all 14728
imp 14729 89
+ 2631 112
= 17 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14730 14736
imp 14737 89
imp 14738 89
imp 2623 14739
imp 14740 89
imp 14741 89
imp 252 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 9369
imp 14726 14751
= 374 2725
imp 14753 89
all 14754
imp 14755 89
+ 2730 112
= 17 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14756 14762
imp 14763 89
imp 14764 89
imp 2722 14765
imp 14766 89
imp 14767 89
imp 252 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 104
imp 7678 14777
all 14778
spec 1441 253 2501
spec 14779 375 14780
spec 14752 17 14781
mp 14702 14782 2501
mp 1147 14783 2501
refl 375
law 14785
subst 14678 375 17 14784 14786
* 9427 327
= 14788 112
= 1 375
= 2605 1159
imp 14791 89
all 14792
imp 14793 89
+ 1164 298
= 17 14795
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 14794 14800
imp 14801 89
imp 14802 89
imp 1155 14803
imp 14804 89
imp 14805 89
imp 252 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
= 374 1122
imp 14815 89
all 14816
imp 14817 89
+ 1127 112
= 17 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 14818 14824
imp 14825 89
imp 14826 89
imp 1118 14827
imp 14828 89
imp 14829 89
imp 252 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
= 375 1
imp 14838 14839
imp 14702 14840
imp 14750 104
imp 7585 14842
all 14843
spec 1441 327 2501
spec 14844 234 14845
spec 14841 5 14846
mp 14814 14847 2501
mp 1184 14848 2501
refl 234
law 14850
subst 14790 234 5 14849 14851
* 70 327
= 14853 112
= 1097 1513
imp 14855 89
all 14856
imp 14857 89
+ 1518 337
= 17 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14858 14864
imp 14865 89
imp 14866 89
imp 1510 14867
imp 14868 89
imp 14869 89
imp 252 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
= 2605 1478
imp 14879 89
all 14880
imp 14881 89
+ 1483 298
= 17 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14882 14888
imp 14889 89
imp 14890 89
imp 1475 14891
imp 14892 89
imp 14893 89
imp 252 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 7512 9255
imp 14902 14903
imp 7456 104
imp 1184 14905
all 14906
spec 1441 337 2501
spec 14907 127 14908
spec 14904 1 14909
mp 14878 14910 2501
imp 734 292
all 14912
all 14913
s 2145
= 336 14915
imp 14916 89
all 14917
imp 14918 89
* 1 14915
+ 14920 127
= 17 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14919 14926
imp 14927 89
imp 14928 89
imp 14914 14929
imp 14930 89
imp 14931 89
imp 252 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
+ 327 337
= 1109 14941
= 4881 6245
= 127 298
imp 14943 14944
spec 9364 337 9365
spec 14945 327 14946
= 3465 1
+ 253 298
= 1 14949
refl 14941
law 14951
subst 14950 14941 253 2501 14952
subst 14948 253 14941 14953 2501
mp 14942 14947 14954
subst 14940 112 337 14955 2501
mp 5902 14911 14956
subst 4821 127 1 14957 4848
subst 14854 1 127 14958 2501
subst 14789 5 234 14852 14959
subst 14677 17 375 14787 14960
intro 14961
mp 1186 2501 2501
intro 14963
intro 14964
mp 1188 2501 14965
intro 14966
dne 14967
mp 1186 14962 14968
intro 14969
mp 403 2501 2501
intro 14971
intro 14972
mp 1188 2501 14973
intro 14974
dne 14975
mp 403 14970 14976
intro 14977
mp 1189 2501 2501
intro 14979
intro 14980
mp 1191 2501 14981
intro 14982
dne 14983
mp 1189 14978 14984
intro 14985
mp 1184 2501 2501
intro 14987
intro 14988
mp 1191 2501 14989
intro 14990
dne 14991
mp 1184 14986 14992
intro 14993
mp 1192 2501 2501
intro 14995
intro 14996
mp 1194 2501 14997
intro 14998
dne 14999
mp 1192 14994 15000
intro 15001
mp 1147 2501 2501
intro 15003
intro 15004
mp 1194 2501 15005
intro 15006
dne 15007
mp 1147 15002 15008
intro 15009
mp 1195 2501 2501
intro 15011
intro 15012
mp 1197 2501 15013
intro 15014
dne 15015
mp 1195 15010 15016
intro 15017
mp 1110 2501 2501
intro 15019
intro 15020
mp 1197 2501 15021
intro 15022
dne 15023
mp 1110 15018 15024
intro 15025
mp 1198 15026 2501
mp 14675 2501 15027
intro 15028
gen 15029
mp 1200 2501 15030
intro 15031
dne 15032
mp 14673 2501 15033
intro 15034
gen 15035
mp 1203 2501 15036
intro 15037
dne 15038
mp 14671 2501 15039
intro 15040
gen 15041
mp 1206 2501 15042
intro 15043
dne 15044
mp 14670 2501 15045
intro 15046
gen 15047
mp 1209 14669 15048
intro 15049
dne 15050
intro 15051
intro 15052
intro 15053
intro 15054
intro 15055
gen 15056
gen 15057
gen 15058
gen 15059
gen 15060
gen 15061
gen 15062
mp 1454 14659 15063
intro 15064
= 336 11433
imp 15066 89
all 15067
imp 15068 89
+ 11438 127
= 17 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15069 15075
imp 15076 89
imp 15077 89
imp 11431 15078
imp 15079 89
imp 15080 89
imp 252 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 11458 104
imp 15089 15090
all 15091
all 15092
imp 1441 15093
all 15094
imp 1341 104
imp 1282 15096
all 15097
all 15098
ind 1441
spec 1343 5 2501
mp 1282 15101 2501
subst 2064 51 1 11419 15102
intro 15103
intro 15104
gen 15105
gen 15106
mp 15099 15100 15107
= 17 527
imp 15109 89
imp 403 15110
imp 15111 89
imp 15112 89
all 15113
= 169 299
imp 15115 89
all 15116
imp 15117 89
imp 15118 292
all 15119
all 15120
* 5135 5
s 15122
= 374 15123
imp 15124 89
all 15125
imp 15126 89
* 1 15123
+ 15128 112
= 17 15129
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 15127 15134
imp 15135 89
imp 15136 89
imp 15121 15137
imp 15138 89
imp 15139 89
imp 252 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
= 5 789
imp 15149 89
imp 5931 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15148 15155
spec 1412 17 2501
spec 15156 5 15157
mp 15089 15158 2501
= 17 789
imp 15160 89
imp 5931 15161
imp 15162 89
imp 15163 89
all 15164
= 336 15123
imp 15166 89
all 15167
imp 15168 89
+ 15128 127
= 17 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15169 15175
imp 15176 89
imp 15177 89
imp 15121 15178
imp 15179 89
imp 15180 89
imp 252 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
= 374 4330
imp 15190 89
all 15191
imp 15192 89
+ 4335 112
= 17 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 89
imp 4328 15202
imp 15203 89
imp 15204 89
imp 252 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
= 5 11607
imp 15214 89
imp 5846 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15213 15220
spec 1412 112 2501
spec 15221 5 15222
mp 15189 15223 2501
= 12238 1
mp 15160 2501 2501
intro 15226
intro 15227
mp 15162 2501 15228
intro 15229
dne 15230
subst 5701 17 789 15231 5738
= 12238 11607
imp 5846 2064
imp 326 15234
imp 6863 104
imp 1820 15236
all 15237
spec 15238 5 2501
spec 15235 1 15239
= 112 786
imp 15241 89
imp 365 15242
mp 365 2501 2501
intro 15244
intro 15245
mp 15243 2501 15246
intro 15247
dne 15248
mp 365 15240 15249
mp 5931 2501 2501
intro 15251
intro 15252
mp 15162 2501 15253
intro 15254
dne 15255
mp 5931 15250 15256
refl 786
law 15258
subst 15233 5 1 15257 15259
subst 15225 789 17 15232 15260
mp 15241 2501 2501
intro 15262
intro 15263
mp 15243 2501 15264
intro 15265
dne 15266
subst 2506 786 17 15261 15267
mp 8991 2501 15268
intro 15269
gen 15270
mp 15165 15224 15271
intro 15272
dne 15273
mp 37 2501 15274
intro 15275
gen 15276
mp 15114 15159 15277
intro 15278
dne 15279
intro 15280
intro 15281
gen 15282
gen 15283
intro 15284
gen 15285
mp 15095 15108 15286
mp 1442 15065 15287
intro 15288
imp 15114 89
= 112 789
imp 15291 89
imp 5931 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
s 12238
= 7 15298
imp 15299 89
all 15300
imp 15301 89
* 1 15298
+ 15303 5
= 112 15304
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15302 15309
imp 15310 89
imp 15311 89
all 15312
= 234 265
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 263 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
all 15323
spec 559 5 2501
spec 15324 1 15325
spec 557 112 15326
= 127 11607
imp 15328 89
imp 5846 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
spec 15332 1 2501
= 127 245
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 243 15340
imp 15341 89
= 375 265
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 263 15347
imp 15348 89
= 375 284
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 282 15354
imp 15355 89
imp 15349 15356
imp 369 15357
all 15358
all 15359
= 169 378
imp 15361 89
all 15362
imp 15363 89
+ 383 17
= 127 15365
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 15364 15370
imp 15371 89
imp 15372 89
imp 15360 15373
imp 15374 89
imp 15375 89
imp 15342 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
spec 5929 17 2501
s 4249
= 237 15383
imp 15384 89
all 15385
imp 15386 89
* 1 15383
+ 15388 51
= 112 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15387 15394
imp 15395 89
* 276 127
s 15397
= 275 15398
imp 15399 89
all 15400
imp 15401 89
* 1 15398
+ 15403 273
= 234 15404
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 15402 15409
imp 15410 89
imp 962 15411
imp 1372 15412
all 15413
all 15414
imp 15415 15312
imp 15416 89
imp 15417 89
imp 15396 15418
imp 15419 89
spec 15379 5 2501
mp 15396 2501 2501
= 7 607
imp 15423 89
all 15424
imp 15425 89
* 1 607
+ 15427 5
= 375 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15426 15433
imp 15434 89
+ 14915 1
* 4715 234
s 15437
= 15436 15438
imp 15439 89
all 15440
imp 15441 89
* 1 15438
+ 15443 2145
= 375 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15442 15449
imp 15450 89
imp 15435 15451
imp 5363 15452
* 276 375
s 15454
= 275 15455
imp 15456 89
all 15457
imp 15458 89
* 1 15455
+ 15460 273
= 337 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
imp 749 15468
imp 4325 15469
all 15470
spec 15471 5 2501
spec 15453 1 15472
= 2580 338
imp 15474 89
all 15475
imp 15476 89
= 2679 5
imp 15478 89
all 15479
imp 15480 89
imp 15481 9402
imp 5529 15482
imp 108 9207
imp 9607 15484
all 15485
spec 125 6 2501
spec 15486 375 15487
spec 15483 376 15488
mp 1372 15489 2501
spec 102 375 2501
mp 15477 15490 15491
mp 11428 15473 15492
mp 962 15493 2501
intro 15494
intro 15495
gen 15496
gen 15497
mp 15415 2501 15498
mp 15311 15499 2501
intro 15500
mp 15417 15422 15501
intro 15502
mp 15420 15421 15503
intro 15504
mp 15381 15382 15505
intro 15506
mp 5931 2501 15507
+ 1377 1
* 1643 17
s 15510
= 15509 15511
imp 15512 89
all 15513
imp 15514 89
* 1 15511
+ 15516 1376
= 112 15517
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 15515 15522
imp 15523 89
= 336 15511
imp 15525 89
all 15526
imp 15527 89
+ 15516 127
= 112 15529
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 15528 15534
imp 15535 89
* 5135 112
s 15537
= 297 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 234
= 127 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
= 7 15538
imp 15552 89
all 15553
imp 15554 89
+ 15543 5
= 127 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15555 15561
imp 15562 89
imp 15563 2506
imp 15551 15564
* 3417 127
s 15566
= 169 15567
imp 15568 89
all 15569
imp 15570 89
* 1 15567
+ 15572 17
= 234 15573
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15571 15578
imp 15579 89
= 7 15567
imp 15581 89
all 15582
imp 15583 89
+ 15572 5
= 234 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15584 15590
imp 15591 89
imp 15592 104
imp 15580 15593
all 15594
= 169 607
imp 15596 89
all 15597
imp 15598 89
+ 15427 17
= 375 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15599 15605
imp 15606 89
imp 15435 104
imp 15607 15608
all 15609
all 15610
= 337 685
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 683 15616
imp 15617 89
= 337 835
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 834 15623
imp 15624 89
imp 15625 104
imp 15618 15626
all 15627
all 15628
all 15629
spec 848 17 2501
spec 15630 5 15631
spec 15611 335 15632
spec 15595 112 15633
spec 15565 789 15634
mp 15536 15635 2501
= 297 296
imp 15637 89
all 15638
imp 15639 89
= 2406 376
imp 15641 89
all 15642
imp 15643 89
s 12241
= 7 15645
imp 15646 89
all 15647
imp 15648 89
* 1 15645
+ 15650 5
= 127 15651
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 15649 15656
imp 15657 89
+ 378 1
= 15659 15538
imp 15660 89
all 15661
imp 15662 89
+ 15543 377
= 127 15664
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 15663 15669
imp 15670 89
imp 15658 15671
imp 15644 15672
imp 11428 15412
all 15674
spec 15675 127 2501
spec 15673 1 15676
spec 92 335 2501
mp 15640 15677 15678
mp 15311 15679 2501
mp 15524 15636 15680
mp 15291 15508 15681
intro 15682
mp 15294 15335 15683
intro 15684
mp 15334 2501 15685
intro 15686
gen 15687
mp 15313 15327 15688
intro 15689
dne 15690
intro 15691
mp 1356 2501 2501
intro 15693
intro 15694
mp 1358 2501 15695
intro 15696
dne 15697
mp 1356 15692 15698
intro 15699
mp 994 2501 2501
intro 15701
intro 15702
mp 1358 2501 15703
intro 15704
dne 15705
mp 994 15700 15706
intro 15707
mp 1359 2501 2501
intro 15709
intro 15710
mp 1361 2501 15711
intro 15712
dne 15713
mp 1359 15708 15714
intro 15715
mp 252 2501 2501
intro 15717
intro 15718
mp 1361 2501 15719
intro 15720
dne 15721
mp 252 15716 15722
intro 15723
mp 1362 15724 2501
mp 15297 2501 15725
intro 15726
gen 15727
mp 1364 2501 15728
intro 15729
dne 15730
mp 15290 2501 15731
intro 15732
gen 15733
mp 1367 2501 15734
intro 15735
dne 15736
intro 15737
gen 15738
gen 15739
mp 1413 15289 15740
intro 15741
= 5 51
= 17 51
= 336 15383
imp 15745 89
all 15746
imp 15747 89
+ 15388 127
= 112 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15748 15754
imp 15755 89
= 7 15383
imp 15757 89
all 15758
imp 15759 89
+ 15388 5
= 112 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15760 15766
imp 15767 89
imp 15768 3827
imp 15756 15769
s 4251
= 169 15771
imp 15772 89
all 15773
imp 15774 89
* 1 15771
+ 15776 17
= 127 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 15775 15782
imp 15783 89
= 7 15771
imp 15785 89
all 15786
imp 15787 89
+ 15776 5
= 127 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15788 15794
imp 15795 89
imp 15796 104
imp 15784 15797
all 15798
= 375 685
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 683 15804
imp 15805 89
= 375 835
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 834 15811
imp 15812 89
imp 15813 104
imp 15806 15814
all 15815
all 15816
all 15817
spec 848 5 2501
spec 15818 1 15819
spec 846 0 15820
spec 15799 17 15821
spec 15770 51 15822
mp 1329 15823 2501
mp 252 15824 2501
intro 15825
mp 1329 2501 2501
intro 15827
intro 15828
mp 1331 2501 15829
intro 15830
dne 15831
mp 1329 15826 15832
intro 15833
mp 443 2501 2501
intro 15835
intro 15836
mp 1331 2501 15837
intro 15838
dne 15839
mp 443 15834 15840
intro 15841
mp 1332 2501 2501
intro 15843
intro 15844
mp 1334 2501 15845
intro 15846
dne 15847
mp 1332 15842 15848
intro 15849
mp 1334 2501 15719
intro 15851
dne 15852
mp 252 15850 15853
intro 15854
mp 1335 15855 2501
mp 15744 2501 15856
intro 15857
gen 15858
mp 1337 2501 15859
intro 15860
dne 15861
mp 15743 2501 15862
intro 15863
gen 15864
mp 1340 2501 15865
intro 15866
dne 15867
intro 15868
gen 15869
mp 1344 15742 15870
intro 15871
imp 204 89
spec 780 1 2501
spec 779 5 15874
mp 15873 15875 2501
mp 186 2501 15876
intro 15877
dne 15878
intro 15879
gen 15880
gen 15881
mp 1317 15872 15882
intro 15883
* 55 51
= 15885 1
+ 0 5
= 15887 5
+ 0 17
= 15889 17
= 15885 5
imp 4658 1231
imp 1070 1291
imp 15893 89
imp 15894 89
imp 4664 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 4663 15909
imp 15910 89
imp 15892 15911
imp 15912 89
imp 15891 15913
imp 1402 15914
imp 455 15915
imp 1437 15916
imp 15890 15917
= 1233 112
= 336 0
imp 15920 89
all 15921
imp 15922 89
imp 15923 1231
= 1233 337
imp 1796 1291
imp 15926 89
imp 15927 89
imp 15925 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 8982 15942
imp 15943 89
imp 15924 15944
imp 15945 89
imp 1284 15946
imp 403 15947
imp 1282 15948
imp 10883 15949
imp 15919 15950
all 15951
+ 0 127
= 15953 127
= 297 0
imp 15955 89
all 15956
imp 15957 89
imp 15958 1231
= 2 234
imp 15960 89
all 15961
imp 15962 89
= 1233 298
imp 1503 1291
imp 15965 89
imp 15966 89
imp 15964 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15963 15981
imp 15982 89
imp 15959 15983
imp 15984 89
imp 1284 15985
imp 5931 15986
imp 1282 15987
imp 1258 15988
imp 15954 15989
all 15990
all 15991
= 2406 0
imp 15993 89
all 15994
imp 15995 89
imp 15996 1231
= 2 375
imp 15998 89
all 15999
imp 16000 89
= 1233 327
imp 2440 1291
imp 16003 89
imp 16004 89
imp 16002 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16001 16019
imp 16020 89
imp 15997 16021
imp 16022 89
imp 1284 16023
imp 403 16024
imp 1282 16025
imp 326 16026
imp 4577 16027
all 16028
all 16029
all 16030
= 1097 0
imp 16032 89
all 16033
imp 16034 89
imp 16035 1102
= 2 337
imp 16037 89
all 16038
imp 16039 89
= 1233 253
imp 1282 1190
imp 16042 89
imp 16043 89
imp 1147 16044
imp 16045 89
imp 16046 89
imp 16041 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16040 16061
imp 16062 89
imp 16036 16063
imp 16064 89
imp 1096 16065
imp 403 16066
imp 1282 16067
imp 1070 16068
imp 4664 16069
all 16070
all 16071
all 16072
all 16073
spec 11097 0 11098
spec 16074 51 16075
spec 16031 5 16076
spec 15992 1 16077
spec 15952 51 16078
spec 15918 1 16079
spec 3 5 2501
mp 15888 16080 16081
mp 987 16082 2501
mp 455 16083 2501
mp 987 16084 2501
* 238 51
= 16086 1
= 16086 52
refl 15885
law 16089
subst 16088 55 1 14044 16090
subst 16087 52 1 11113 16091
mp 15886 16085 16092
mp 4598 2501 16093
intro 16094
gen 16095
mp 1030 10814 16096
intro 16097
dne 16098
gen 16099
mp 1313 15884 16100
intro 16101
spec 181 375 2501
= 2580 5
imp 16104 89
all 16105
imp 16106 89
= 2605 5
imp 16108 89
all 16109
imp 16110 89
imp 16107 16111
imp 10201 16112
= 2704 17
imp 16114 89
all 16115
imp 16116 89
= 2704 5
imp 16118 89
all 16119
imp 16120 89
imp 108 16121
imp 16117 16122
all 16123
spec 125 376 2501
spec 16124 234 16125
spec 16113 375 16126
mp 1101 16127 2501
mp 1108 16128 14668
mp 11017 16103 16129
intro 16130
dne 16131
intro 16132
mp 1103 2501 16133
+ 298 375
= 16135 327
imp 6863 3920
imp 16137 89
imp 16138 89
imp 5110 16139
imp 16140 89
imp 16141 89
imp 2440 16142
imp 16143 89
imp 16144 89
imp 16136 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
spec 1208 112 2501
+ 337 234
= 16158 298
= 1097 1478
imp 16160 89
all 16161
imp 16162 89
+ 1483 337
= 17 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 89
imp 1475 16172
imp 16173 89
imp 16174 89
imp 252 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 12502 89
imp 5846 16184
imp 16185 89
imp 16186 89
imp 1538 16187
imp 16188 89
imp 16189 89
imp 16183 16190
imp 16191 89
imp 16192 89
imp 16159 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
spec 16154 17 2501
= 9936 337
= 2406 1513
imp 16204 89
all 16205
imp 16206 89
+ 1518 375
= 17 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16207 16213
imp 16214 89
imp 16215 89
imp 1510 16216
imp 16217 89
imp 16218 89
imp 252 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 12494 89
imp 5931 16228
imp 16229 89
imp 16230 89
imp 1070 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
imp 16236 89
imp 16203 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
spec 16199 5 2501
spec 16240 1 2501
mp 1034 2501 2501
mp 1070 2501 2501
mp 1094 2501 2501
mp 1096 14971 2501
intro 16248
mp 1617 16247 16249
intro 16250
mp 1734 16246 16251
intro 16252
mp 1737 16245 16253
intro 16254
mp 1740 16244 16255
intro 16256
mp 16242 16243 16257
intro 16258
mp 16201 16202 16259
intro 16260
mp 16156 16157 16261
intro 16262
intro 16263
mp 1211 16134 16264
intro 16265
intro 16266
intro 16267
intro 16268
intro 16269
intro 16270
gen 16271
gen 16272
gen 16273
gen 16274
gen 16275
gen 16276
gen 16277
mp 1226 16102 16278
intro 16279
imp 1368 89
all 16281
imp 16282 89
imp 1031 16283
all 16284
imp 1341 89
all 16286
imp 16287 89
ind 1031
spec 16286 51 2501
mp 455 16290 2501
intro 16291
mp 16288 16289 16292
imp 11458 89
all 16294
imp 16295 89
spec 16294 58 2501
s 5041
+ 16298 1
= 16299 11433
imp 16300 89
all 16301
imp 16302 89
+ 11438 5041
= 17 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 16311 89
imp 11431 16312
imp 16313 89
imp 16314 89
imp 252 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 1402 16323
spec 1027 5 2501
spec 16324 1 16325
mp 987 16326 2501
mp 1025 16297 16327
intro 16328
mp 16296 2501 16329
intro 16330
gen 16331
mp 1030 2501 16332
intro 16333
dne 16334
intro 16335
gen 16336
mp 16285 16293 16337
mp 1032 16280 16338
intro 16339
* 296 127
s 16341
+ 16342 1
= 16343 11433
imp 16344 89
all 16345
imp 16346 89
+ 11438 16341
= 17 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16347 16353
imp 16354 89
imp 16355 89
imp 11431 16356
imp 16357 89
imp 16358 89
imp 252 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
* 376 234
s 16368
+ 16369 1
= 16370 15123
imp 16371 89
all 16372
imp 16373 89
+ 15128 16368
= 17 16375
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 16374 16380
imp 16381 89
imp 16382 89
imp 15121 16383
imp 16384 89
imp 16385 89
imp 252 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
= 7 604
imp 16395 89
all 16396
imp 16397 89
* 1 604
+ 16399 5
= 375 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16398 16405
imp 16406 89
imp 16407 272
imp 15118 16408
all 16409
all 16410
imp 16411 89
imp 16382 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 749 272
imp 4325 16420
all 16421
all 16422
imp 16423 89
imp 15201 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
* 373 17
= 327 908
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 906 16438
imp 16439 89
imp 16440 272
imp 900 16441
all 16442
all 16443
imp 16444 89
imp 896 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
all 16453
all 16454
spec 931 5 2501
spec 16455 1 16456
spec 929 373 16457
spec 16432 16433 16458
* 338 375
s 16460
+ 16461 1
= 16462 4330
imp 16463 89
all 16464
imp 16465 89
+ 4335 16460
= 17 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 89
imp 4328 16475
imp 16476 89
imp 16477 89
imp 252 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
* 299 337
s 16487
+ 16488 1
= 16489 4498
imp 16490 89
all 16491
imp 16492 89
+ 4503 16487
= 17 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16493 16499
imp 16500 89
imp 16501 89
imp 4496 16502
imp 16503 89
imp 16504 89
imp 252 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
= 112 245
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 243 16518
imp 16519 89
= 234 284
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 282 16525
imp 16526 89
imp 15320 16527
imp 4325 16528
all 16529
all 16530
= 112 16467
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16466 16536
imp 16537 89
imp 16538 89
imp 16531 16539
imp 16540 89
imp 16541 89
imp 16520 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
spec 16511 5 2501
spec 16545 1 2501
= 237 15771
imp 16550 89
all 16551
imp 16552 89
+ 15776 51
= 127 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16553 16559
imp 16560 89
= 456 376
imp 16562 89
all 16563
imp 16564 89
= 456 338
imp 16566 89
all 16567
imp 16568 89
* 51 127
s 16570
= 7 16571
imp 16572 89
all 16573
imp 16574 89
* 1 16571
+ 16576 5
= 234 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16575 16582
imp 16583 89
imp 16584 15768
imp 16569 16585
spec 16410 0 2501
spec 16586 51 16587
spec 460 234 2501
mp 16565 16588 16589
mp 16561 16590 2501
mp 252 2501 16591
= 5 337
imp 16593 89
* 276 234
s 16595
= 275 16596
imp 16597 89
all 16598
imp 16599 89
* 1 16596
+ 16601 273
= 375 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 16600 16607
imp 16608 89
= 4479 299
imp 16610 89
all 16611
imp 16612 89
= 4716 1043
imp 16614 89
all 16615
imp 16616 89
* 4715 375
s 16618
= 7 16619
imp 16620 89
all 16621
imp 16622 89
* 1 16619
+ 16624 5
= 337 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16623 16630
imp 16631 89
* 4715 127
s 16633
= 7 16634
imp 16635 89
all 16636
imp 16637 89
* 1 16634
+ 16639 5
= 234 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16638 16645
imp 16646 89
imp 16632 16647
imp 16617 16648
imp 915 16407
imp 4493 16650
all 16651
spec 16652 6 2501
spec 16649 58 16653
= 4716 6
imp 16655 89
all 16656
imp 16657 89
imp 9402 16658
spec 175 6 2501
spec 16659 337 16660
mp 369 16661 2501
mp 16613 16654 16662
* 373 375
s 16664
= 7 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 5
= 337 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
= 15436 16619
imp 16679 89
all 16680
imp 16681 89
+ 16624 2145
= 337 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16682 16688
imp 16689 89
imp 16678 16690
imp 3664 16691
* 276 337
s 16693
= 275 16694
imp 16695 89
all 16696
imp 16697 89
* 1 16694
+ 16699 273
= 298 16700
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 16698 16705
imp 16706 89
imp 915 16707
imp 257 16708
all 16709
spec 16710 5 2501
spec 16692 1 16711
mp 369 16712 2501
all 16652
imp 1917 948
all 16715
all 16716
imp 842 16678
imp 3696 16718
imp 16717 16719
* 168 327
s 16721
= 7 16722
imp 16723 89
all 16724
imp 16725 89
* 1 16722
+ 16727 5
= 253 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16726 16733
imp 16734 89
imp 16735 915
imp 1583 16736
all 16737
all 16738
imp 16407 915
imp 4493 16740
imp 16739 16741
all 16742
* 168 253
s 16744
= 7 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 5
= 1035 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
imp 16758 947
imp 734 16759
all 16760
all 16761
imp 749 947
imp 955 16763
imp 16762 16764
all 16765
all 16766
* 168 1035
s 16768
= 7 16769
imp 16770 89
all 16771
imp 16772 89
* 1 16769
+ 16774 5
= 1156 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
= 253 742
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 740 16787
imp 16788 89
imp 16782 16789
imp 734 16790
all 16791
all 16792
= 298 861
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 859 16798
imp 16799 89
imp 16800 16735
imp 955 16801
imp 16793 16802
all 16803
all 16804
all 16805
* 168 1156
s 16807
= 7 16808
imp 16809 89
all 16810
imp 16811 89
* 1 16808
+ 16813 5
= 1119 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16812 16819
imp 16820 89
imp 16821 749
imp 734 16822
all 16823
all 16824
imp 962 16758
imp 955 16826
imp 16825 16827
all 16828
all 16829
all 16830
all 16831
= 1148 940
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
imp 938 16837
imp 16838 89
imp 16839 749
imp 734 16840
all 16841
all 16842
= 1156 742
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 740 16848
imp 16849 89
imp 962 16850
imp 955 16851
imp 16843 16852
all 16853
all 16854
all 16855
all 16856
all 16857
spec 971 234 2501
spec 16858 127 16859
spec 16832 112 16860
spec 16806 17 16861
spec 16767 338 16862
spec 16743 5 16863
spec 16720 1 16864
mp 16714 16865 2501
mp 15118 16866 2501
mp 272 16867 2501
mp 16407 16713 16868
mp 16609 16663 16869
intro 16870
= 25 298
imp 16872 89
all 16873
imp 16874 89
imp 2065 9402
imp 121 16876
spec 210 5 2501
spec 16877 337 16878
= 374 6
imp 16880 89
all 16881
imp 16882 89
imp 16883 121
spec 492 5 2501
spec 16884 337 16885
mp 15118 16886 2501
mp 16875 16879 16887
mp 16594 16888 2501
mp 369 16871 16889
mp 291 2501 16890
intro 16891
* 6 17
s 16893
+ 16894 1
* 4313 127
s 16896
= 16895 16897
imp 16898 89
all 16899
imp 16900 89
* 1 16897
+ 16902 16893
= 234 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16901 16908
imp 16909 89
subst 5742 5 337 2501 5773
+ 1045 1
* 1921 127
s 16913
= 16912 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 1044
= 234 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
= 7 11611
imp 16928 89
all 16929
imp 16930 89
* 1 11611
+ 16932 5
= 127 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16931 16938
imp 16939 89
= 1097 11611
imp 16941 89
all 16942
imp 16943 89
+ 16932 337
= 127 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16944 16950
imp 16951 89
= 2605 11637
imp 16953 89
all 16954
imp 16955 89
* 1 11637
+ 16957 298
= 234 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
= 7 11637
imp 16966 89
all 16967
imp 16968 89
+ 16957 5
= 234 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16969 16975
imp 16976 89
imp 16977 9369
imp 16965 16978
= 169 6458
imp 16980 89
all 16981
imp 16982 89
* 1 6458
+ 16984 17
= 375 16985
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 16983 16990
imp 16991 89
= 7 6458
imp 16993 89
all 16994
imp 16995 89
+ 16984 5
= 375 16997
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 16996 17002
imp 17003 89
imp 17004 104
imp 16992 17005
all 17006
= 169 16665
imp 17008 89
all 17009
imp 17010 89
+ 16670 17
= 337 17012
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 17011 17017
imp 17018 89
imp 16678 104
imp 17019 17020
all 17021
all 17022
= 298 685
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
imp 683 17028
imp 17029 89
= 298 835
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
imp 834 17035
imp 17036 89
imp 17037 104
imp 17030 17038
all 17039
all 17040
all 17041
spec 848 112 2501
spec 17042 17 17043
spec 17023 337 17044
spec 17007 375 17045
spec 16979 1 17046
* 299 234
s 17048
= 1097 17049
imp 17050 89
all 17051
imp 17052 89
* 1 17049
+ 17054 337
= 375 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17053 17060
imp 17061 89
= 2605 299
imp 17063 89
all 17064
imp 17065 89
= 2704 1043
imp 17067 89
all 17068
imp 17069 89
* 1043 375
s 17071
= 7 17072
imp 17073 89
all 17074
imp 17075 89
* 1 17072
+ 17077 5
= 337 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17076 17083
imp 17084 89
imp 17085 16977
imp 17070 17086
spec 16652 337 2501
spec 17087 375 17088
spec 92 338 2501
mp 17066 17089 17090
mp 17062 17091 2501
mp 16952 17047 17092
= 169 648
imp 17094 89
all 17095
imp 17096 89
* 1 648
+ 17098 17
= 234 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17097 17104
imp 17105 89
subst 17106 5 337 2501 2501
mp 16940 17093 17107
subst 16927 375 1 17108 2501
subst 16910 337 5 16911 17109
mp 291 2501 17110
intro 17111
mp 16594 16892 17112
intro 17113
dne 17114
intro 17115
intro 17116
gen 17117
gen 17118
mp 15121 2501 17119
mp 16382 17120 2501
intro 17121
mp 16385 16592 17122
intro 17123
mp 16388 16549 17124
intro 17125
mp 16547 16548 17126
intro 17127
intro 17128
mp 16411 2501 2501
intro 17130
intro 17131
mp 16413 2501 17132
intro 17133
dne 17134
mp 16411 17129 17135
intro 17136
mp 16382 2501 2501
intro 17138
intro 17139
mp 16413 2501 17140
intro 17141
dne 17142
mp 16382 17137 17143
intro 17144
mp 16414 17145 2501
mp 16513 2501 17146
intro 17147
gen 17148
mp 16416 2501 17149
intro 17150
dne 17151
mp 16486 2501 17152
intro 17153
gen 17154
mp 16419 16459 17155
intro 17156
dne 17157
intro 17158
mp 896 2501 2501
intro 17160
intro 17161
mp 977 2501 17162
intro 17163
dne 17164
mp 896 17159 17165
intro 17166
mp 975 2501 2501
intro 17168
intro 17169
mp 977 2501 17170
intro 17171
dne 17172
mp 975 17167 17173
intro 17174
mp 978 2501 2501
intro 17176
intro 17177
mp 980 2501 17178
intro 17179
dne 17180
mp 978 17175 17181
intro 17182
mp 980 2501 15719
intro 17184
dne 17185
mp 252 17183 17186
intro 17187
mp 981 17188 2501
mp 16394 2501 17189
intro 17190
gen 17191
mp 983 2501 17192
intro 17193
dne 17194
mp 16367 2501 17195
intro 17196
gen 17197
mp 986 2501 17198
intro 17199
dne 17200
intro 17201
gen 17202
gen 17203
mp 1028 16340 17204
intro 17205
* 373 337
s 17207
= 7 17208
imp 17209 89
all 17210
imp 17211 89
* 1 17208
+ 17213 5
= 298 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17212 17219
imp 17220 89
imp 17221 89
all 17222
imp 947 89
all 17224
imp 17225 89
= 253 265
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
imp 263 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
all 17236
spec 559 375 2501
spec 17237 234 17238
spec 17226 5 17239
= 169 17208
imp 17241 89
all 17242
imp 17243 89
+ 17213 17
= 298 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17244 17250
imp 17251 89
* 335 298
s 17253
= 7 17254
imp 17255 89
all 17256
imp 17257 89
* 1 17254
+ 17259 5
= 327 17260
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 17258 17265
imp 17266 89
* 335 375
s 17268
= 169 17269
imp 17270 89
all 17271
imp 17272 89
* 1 17269
+ 17274 17
= 337 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17273 17280
imp 17281 89
= 7 17269
imp 17283 89
all 17284
imp 17285 89
+ 17274 5
= 337 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 17286 17292
imp 17293 89
imp 17294 104
imp 17282 17295
* 296 337
s 17297
= 169 17298
imp 17299 89
all 17300
imp 17301 89
* 1 17298
+ 17303 17
= 298 17304
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 17302 17309
imp 17310 89
= 7 17298
imp 17312 89
all 17313
imp 17314 89
+ 17303 5
= 298 17316
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
imp 17315 17321
imp 17322 89
imp 17323 104
imp 17311 17324
all 17325
* 373 298
s 17327
= 169 17328
imp 17329 89
all 17330
imp 17331 89
* 1 17328
+ 17333 17
= 327 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17332 17339
imp 17340 89
= 7 17328
imp 17342 89
all 17343
imp 17344 89
+ 17333 5
= 327 17346
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 17345 17351
imp 17352 89
imp 17353 104
imp 17341 17354
all 17355
all 17356
= 253 685
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 683 17362
imp 17363 89
= 253 835
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 834 17369
imp 17370 89
imp 17371 104
imp 17364 17372
all 17373
all 17374
all 17375
spec 848 234 2501
spec 17376 127 17377
spec 17357 17 17378
spec 17326 1 17379
spec 17296 5 17380
imp 17267 17294
imp 1577 17382
imp 900 16736
all 17384
spec 17385 17 2501
spec 17383 1 17386
mp 1911 17387 2501
mp 17221 17388 2501
mp 15435 17381 17389
mp 15607 17390 2501
subst 17267 1 5 17391 2501
mp 17252 2501 17392
intro 17393
gen 17394
mp 17223 17240 17395
intro 17396
dne 17397
intro 17398
intro 17399
intro 17400
gen 17401
gen 17402
gen 17403
gen 17404
gen 17405
gen 17406
gen 17407
mp 972 17206 17408
intro 17409
imp 587 508
imp 469 17411
all 17412
+ 234 17
+ 17414 1
= 17415 5
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17413 17420
imp 17421 89
imp 17422 89
imp 469 17423
imp 17424 89
imp 17425 89
all 17426
+ 1771 1
= 17428 5
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 511 17433
imp 17434 89
imp 17435 89
imp 469 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
spec 521 113 2501
spec 17441 5 17442
imp 947 272
imp 1372 17444
all 17445
all 17446
imp 17447 89
imp 1425 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 915 868
imp 900 17457
all 17458
all 17459
imp 17460 89
all 17461
imp 5817 508
imp 469 17463
all 17464
imp 947 868
imp 1372 17466
all 17467
all 17468
imp 17469 89
all 17470
imp 17471 89
imp 9254 17472
imp 17465 17473
imp 469 17474
imp 16735 868
imp 734 17476
all 17477
all 17478
imp 17479 89
all 17480
imp 17481 89
imp 16107 17482
imp 511 17483
imp 469 17484
all 17485
= 1035 742
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 740 17491
imp 17492 89
imp 17493 868
imp 734 17494
all 17495
all 17496
imp 17497 89
all 17498
imp 17499 89
imp 15481 17500
imp 511 17501
imp 469 17502
all 17503
all 17504
spec 881 127 2501
spec 17505 112 17506
spec 17486 17 17507
spec 17475 1 17508
mp 469 17509 2501
mp 17413 17510 2501
= 2211 17414
imp 17512 89
all 17513
imp 17514 89
= 1104 1771
imp 17516 89
all 17517
imp 17518 89
imp 17432 9254
imp 17519 17520
= 2580 17
imp 17522 89
all 17523
imp 17524 89
imp 108 16107
imp 17525 17526
all 17527
spec 125 127 2501
spec 17528 4822 17529
spec 17521 1 17530
= 4822 4822
spec 17513 5 2501
refl 4822
law 17534
mp 17532 17533 17535
intro 17536
mp 17515 17531 17537
mp 17419 17538 2501
mp 5754 17511 17539
imp 16735 272
imp 369 17541
all 17542
all 17543
imp 17544 89
imp 10871 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
= 336 16298
imp 17554 89
all 17555
imp 17556 89
* 1 16298
+ 17558 127
= 5 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
imp 17557 17564
imp 17565 89
= 127 16400
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 16398 17571
imp 17572 89
= 112 16400
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
imp 16398 17578
imp 17579 89
imp 17573 17580
imp 1372 17581
all 17582
all 17583
imp 17584 89
imp 17566 17585
imp 17586 89
imp 17587 89
all 17588
imp 5817 639
imp 469 17590
all 17591
imp 4838 720
imp 469 17593
all 17594
s 5851
= 169 17596
imp 17597 89
all 17598
imp 17599 89
* 1 17596
+ 17601 17
= 5 17602
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 17600 17607
imp 17608 89
= 234 742
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 740 17614
imp 17615 89
imp 17616 756
imp 369 17617
all 17618
all 17619
imp 17620 89
imp 17609 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 504 17626
imp 17595 17627
imp 716 17628
imp 504 591
imp 469 17630
all 17631
= 5 15600
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 15599 17637
imp 17638 89
= 375 908
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 906 17644
imp 17645 89
= 112 908
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 906 17651
imp 17652 89
imp 17646 17653
imp 734 17654
all 17655
all 17656
imp 17657 89
imp 17639 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 587 17663
imp 17632 17664
imp 583 17665
all 17666
spec 772 1 2501
spec 771 5 17668
spec 17667 112 17669
spec 17629 17 17670
mp 465 17671 2501
mp 17592 17672 2501
= 17428 17
imp 17674 89
all 17675
imp 17676 89
= 113 1771
imp 17678 89
all 17679
imp 17680 89
= 128 5429
imp 17682 89
all 17683
imp 17684 89
+ 5429 1
= 17686 5
imp 17687 89
all 17688
imp 17689 89
imp 17690 853
imp 17685 17691
= 2211 17
imp 17693 89
all 17694
imp 17695 89
imp 108 5754
imp 17696 17697
all 17698
spec 125 17 2501
spec 17699 17414 17700
spec 17692 5 17701
+ 17 234
= 17703 17414
spec 17679 234 2501
spec 5668 234 5669
mp 17704 17705 17706
intro 17707
mp 17681 17702 17708
mp 17677 17709 2501
mp 117 17673 17710
= 2406 340
imp 17712 89
all 17713
imp 17714 89
+ 345 375
= 17 17716
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 17715 17721
imp 17722 89
imp 16758 272
imp 331 17724
all 17725
all 17726
imp 17727 89
imp 17723 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
spec 17734 1 2501
imp 947 17580
imp 1372 17738
all 17739
all 17740
imp 17741 89
imp 17566 17742
imp 17743 89
spec 17548 17 2501
mp 17566 2501 2501
= 234 16671
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 16669 17751
imp 17752 89
= 127 16671
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 16669 17758
imp 17759 89
imp 17753 17760
imp 5529 17761
= 234 908
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 906 17767
imp 17768 89
imp 17646 17769
imp 331 17770
all 17771
spec 17772 5 2501
spec 17762 1 17773
mp 1372 17774 2501
* 373 327
s 17776
= 7 17777
imp 17778 89
all 17779
imp 17780 89
* 1 17777
+ 17782 5
= 253 17783
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 17781 17788
imp 17789 89
imp 17790 17753
imp 5529 17791
imp 16758 17646
imp 331 17793
all 17794
spec 17795 5 2501
spec 17792 1 17796
mp 1372 17797 2501
mp 947 17798 2501
mp 17573 17775 17799
intro 17800
intro 17801
gen 17802
gen 17803
mp 17741 17746 17804
intro 17805
mp 17744 17745 17806
intro 17807
mp 17550 17737 17808
intro 17809
intro 17810
mp 17584 2501 2501
intro 17812
intro 17813
mp 17586 2501 17814
intro 17815
dne 17816
mp 17584 17811 17817
intro 17818
intro 17746
intro 17820
mp 17586 2501 17821
intro 17822
dne 17823
mp 17566 17819 17824
intro 17825
mp 17587 17826 2501
mp 17736 2501 17827
intro 17828
gen 17829
mp 17589 17711 17830
intro 17831
dne 17832
mp 17553 2501 17833
intro 17834
gen 17835
mp 17462 17540 17836
intro 17837
dne 17838
intro 17839
mp 17419 2501 2501
intro 17841
intro 17842
mp 17421 2501 17843
intro 17844
dne 17845
mp 17419 17840 17846
intro 17847
mp 17413 2501 2501
intro 17849
intro 17850
mp 17421 2501 17851
intro 17852
dne 17853
mp 17413 17848 17854
intro 17855
mp 17422 2501 2501
intro 17857
intro 17858
mp 17424 2501 17859
intro 17860
dne 17861
mp 17422 17856 17862
intro 17863
mp 469 2501 2501
intro 17865
intro 17866
mp 17424 2501 17867
intro 17868
dne 17869
mp 469 17864 17870
intro 17871
mp 17425 17872 2501
mp 17456 2501 17873
intro 17874
gen 17875
mp 17427 17443 17876
intro 17877
dne 17878
gen 17879
gen 17880
gen 17881
gen 17882
mp 932 17410 17883
intro 17884
= 169 127
imp 17886 89
all 17887
imp 17888 89
imp 915 17580
imp 17889 17890
all 17891
all 17892
imp 17893 89
all 17894
imp 17895 89
imp 504 17896
all 17897
spec 17897 5 2501
spec 92 5 2501
mp 10823 17899 17900
intro 17901
= 169 335
imp 17903 89
all 17904
imp 17905 89
imp 17906 17890
all 17907
all 17908
imp 17909 89
all 17910
imp 17911 89
imp 646 17912
imp 17897 17913
all 17914
imp 440 869
all 17916
all 17917
imp 17918 89
all 17919
imp 17920 89
imp 4576 17921
ind 17897
= 0 265
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 263 17928
imp 17929 89
imp 16407 17930
imp 440 17931
all 17932
all 17933
spec 17919 0 2501
spec 181 5 2501
imp 97 9402
imp 4658 17937
spec 15486 0 15487
spec 17938 5 17939
mp 440 17940 2501
spec 97 5 2501
mp 4576 17941 17942
mp 10818 17936 17943
intro 17944
dne 17945
intro 17946
intro 17947
gen 17948
gen 17949
mp 17934 17935 17950
intro 17951
intro 17952
mp 17922 17923 17953
mp 504 2501 2501
= 169 296
imp 17956 89
all 17957
imp 17958 89
imp 947 756
imp 17959 17960
all 17961
all 17962
imp 17963 89
all 17964
imp 17965 89
imp 16678 89
all 17967
imp 915 89
all 17969
imp 17970 89
= 327 265
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 263 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
all 17981
spec 559 234 2501
spec 17982 127 17983
spec 17971 5 17984
imp 16735 17653
imp 991 17986
all 17987
all 17988
imp 17989 89
all 17990
imp 17991 89
* 335 234
s 17993
= 169 17994
imp 17995 89
all 17996
imp 17997 89
* 1 17994
+ 17999 17
= 5 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17998 18005
imp 18006 89
imp 17769 17653
imp 900 18008
all 18009
all 18010
imp 18011 89
imp 18007 18012
imp 18013 89
imp 18014 89
all 18015
= 59 375
imp 18017 89
all 18018
imp 18019 89
imp 5817 18020
imp 469 18021
all 18022
* 296 375
s 18024
= 169 18025
imp 18026 89
all 18027
imp 18028 89
* 1 18025
+ 18030 17
= 5 18031
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
imp 18029 18036
imp 18037 89
= 375 940
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 938 18043
imp 18044 89
= 112 940
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 938 18050
imp 18051 89
imp 18045 18052
imp 1372 18053
all 18054
all 18055
imp 18056 89
imp 18038 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 5817 18062
imp 18023 18063
imp 3956 18064
= 59 337
imp 18066 89
all 18067
imp 18068 89
imp 504 18069
imp 469 18070
all 18071
= 5 17245
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 17244 18077
imp 18078 89
= 337 16728
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 16726 18084
imp 18085 89
= 112 16728
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
imp 16726 18091
imp 18092 89
imp 18086 18093
imp 734 18094
all 18095
all 18096
imp 18097 89
imp 18079 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 4838 18103
imp 18072 18104
imp 2528 18105
all 18106
= 298 742
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 740 18112
imp 18113 89
imp 18114 756
imp 734 18115
all 18116
all 18117
imp 18118 89
imp 730 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 504 18124
imp 723 18125
imp 716 18126
all 18127
all 18128
spec 772 5 2501
spec 18129 112 18130
spec 18107 17 18131
spec 18065 1 18132
mp 583 18133 2501
= 8 337
imp 18135 89
all 18136
imp 18137 89
imp 18138 18020
imp 469 18139
spec 18140 1 2501
mp 469 18141 2501
imp 5754 108
imp 9645 18143
spec 125 1 2501
spec 124 112 18145
spec 18144 234 18146
mp 587 18147 2501
mp 9872 18148 2501
mp 4838 18142 18149
intro 18150
intro 18151
gen 18152
mp 594 18134 18153
= 2580 127
imp 18155 89
all 18156
imp 18157 89
imp 15481 108
imp 16875 18159
spec 124 375 18145
spec 18160 112 18161
* 335 337
s 18163
= 7 18164
imp 18165 89
all 18166
imp 18167 89
* 1 18164
+ 18169 5
= 298 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18168 18175
imp 18176 89
= 8 298
imp 18178 89
all 18179
imp 18180 89
imp 18177 18181
= 8 327
imp 18183 89
all 18184
imp 18185 89
imp 947 18186
all 18187
= 8 253
imp 18189 89
all 18190
imp 18191 89
imp 17233 18192
all 18193
all 18194
spec 777 375 2501
spec 18195 234 18196
spec 18188 17 18197
spec 18182 1 18198
mp 16678 18199 2501
mp 18138 18162 18200
mp 18158 18201 2501
mp 587 18154 18202
imp 16758 18052
imp 11428 18204
all 18205
all 18206
imp 18207 89
all 18208
imp 18209 89
spec 18208 1 2501
= 5 234
imp 18212 89
= 374 337
imp 18214 89
all 18215
imp 18216 89
= 375 17346
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 17345 18222
imp 18223 89
= 127 17346
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 17345 18229
imp 18230 89
imp 18224 18231
imp 18217 18232
= 234 16728
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
imp 16726 18238
imp 18239 89
imp 18086 18240
imp 369 18241
all 18242
spec 18243 5 2501
spec 18233 1 18244
mp 900 18245 2501
* 373 253
s 18247
= 7 18248
imp 18249 89
all 18250
imp 18251 89
* 1 18248
+ 18253 5
= 1035 18254
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
imp 18252 18259
imp 18260 89
imp 18261 18224
imp 18217 18262
imp 16782 18086
imp 369 18264
all 18265
spec 18266 5 2501
spec 18263 1 18267
mp 900 18268 2501
mp 16735 18269 2501
mp 17769 18246 18270
intro 18271
spec 16877 234 16878
spec 16884 234 16885
mp 991 18274 2501
mp 8731 18273 18275
mp 18213 18276 2501
mp 900 18272 18277
mp 17653 2501 18278
intro 18279
* 6 298
s 18281
= 169 18282
imp 18283 89
all 18284
imp 18285 89
* 1 18282
+ 18287 17
= 127 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18286 18293
imp 18294 89
subst 5742 5 234 2501 5773
* 376 327
s 18297
= 7 18298
imp 18299 89
all 18300
imp 18301 89
* 1 18298
+ 18303 5
= 253 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
* 338 298
s 18312
= 7 18313
imp 18314 89
all 18315
imp 18316 89
* 1 18313
+ 18318 5
= 127 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 18317 18324
imp 18325 89
= 336 18298
imp 18327 89
all 18328
imp 18329 89
+ 18303 127
= 253 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 18330 18336
imp 18337 89
* 338 253
s 18339
= 297 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 234
= 1035 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
= 7 18340
imp 18354 89
all 18355
imp 18356 89
+ 18345 5
= 1035 18358
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 18357 18363
imp 18364 89
imp 18365 2506
imp 18353 18366
* 299 1035
s 18368
= 169 18369
imp 18370 89
all 18371
imp 18372 89
* 1 18369
+ 18374 17
= 1156 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 18373 18380
imp 18381 89
= 7 18369
imp 18383 89
all 18384
imp 18385 89
+ 18374 5
= 1156 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 18386 18392
imp 18393 89
imp 18394 104
imp 18382 18395
all 18396
* 373 1156
s 18398
= 169 18399
imp 18400 89
all 18401
imp 18402 89
* 1 18399
+ 18404 17
= 1119 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
imp 18403 18410
imp 18411 89
= 7 18399
imp 18413 89
all 18414
imp 18415 89
+ 18404 5
= 1119 18417
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 18416 18422
imp 18423 89
imp 18424 104
imp 18412 18425
all 18426
all 18427
= 1148 685
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 683 18433
imp 18434 89
= 1148 835
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 834 18440
imp 18441 89
imp 18442 104
imp 18435 18443
all 18444
all 18445
all 18446
spec 848 327 2501
spec 18447 298 18448
spec 18428 234 18449
spec 18397 112 18450
spec 18367 1 18451
mp 18338 18452 2501
mp 18311 18453 2501
subst 18326 112 1 18454 2501
intro 18455
* 6 253
s 18457
= 169 18458
imp 18459 89
all 18460
imp 18461 89
* 1 18458
+ 18463 17
= 1035 18464
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 18462 18469
imp 18470 89
subst 14790 234 5 18296 14851
subst 18471 5 234 18472 2501
mp 18311 18456 18473
subst 18295 234 5 18296 18474
mp 17653 2501 18475
intro 18476
mp 18213 18280 18477
intro 18478
dne 18479
intro 18480
intro 18481
gen 18482
gen 18483
mp 17989 18211 18484
intro 18485
intro 18486
mp 18011 2501 2501
intro 18488
intro 18489
mp 18013 2501 18490
intro 18491
dne 18492
mp 18011 18487 18493
intro 18494
mp 18007 2501 2501
intro 18496
intro 18497
mp 18013 2501 18498
intro 18499
dne 18500
mp 18007 18495 18501
intro 18502
mp 18014 18503 2501
mp 18210 2501 18504
intro 18505
gen 18506
mp 18016 18203 18507
intro 18508
dne 18509
mp 17992 2501 18510
intro 18511
gen 18512
mp 17968 17985 18513
intro 18514
dne 18515
mp 17966 2501 18516
intro 18517
gen 18518
mp 17895 17955 18519
intro 18520
dne 18521
intro 18522
= 25 168
imp 18524 89
all 18525
imp 18526 89
imp 186 108
imp 18527 18528
spec 124 193 18145
spec 18529 17 18530
spec 102 1 2501
mp 102 18531 18532
mp 646 18533 2501
mp 504 18523 18534
intro 18535
intro 18536
gen 18537
mp 17915 17954 18538
mp 17898 17902 18539
intro 18540
intro 18541
intro 18542
gen 18543
gen 18544
gen 18545
gen 18546
mp 882 17885 18547
intro 18548
+ 693 5
= 18550 234
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 834 18555
imp 18556 89
+ 693 17
= 18558 234
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 683 18563
imp 18564 89
= 374 17994
imp 18566 89
all 18567
imp 18568 89
* 17994 1
+ 18570 112
= 18571 375
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18569 18576
imp 18577 89
= 7 17994
imp 18579 89
all 18580
imp 18581 89
+ 18570 5
= 18583 375
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 18582 18588
imp 18589 89
imp 18590 2064
imp 18578 18591
* 18025 1
+ 18593 17
= 18594 337
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18029 18599
imp 18600 89
= 7 18025
imp 18602 89
all 18603
imp 18604 89
+ 18593 5
= 18606 337
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 18605 18611
imp 18612 89
imp 18613 104
imp 18601 18614
all 18615
= 805 298
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
imp 804 18621
imp 18622 89
= 528 298
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 526 18628
imp 18629 89
imp 18630 104
imp 18623 18631
all 18632
all 18633
spec 824 127 2501
spec 18634 258 18635
spec 18616 5 18636
spec 18592 1 18637
+ 17999 5
= 375 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18582 18644
imp 18645 89
imp 18646 18590
* 736 1
+ 18648 5
= 18649 337
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 740 18654
imp 18655 89
imp 749 18656
all 18657
= 298 265
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 263 18663
imp 18664 89
= 542 298
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
imp 263 18670
imp 18671 89
imp 18665 18672
all 18673
all 18674
spec 829 127 2501
spec 18675 112 18676
spec 18658 17 18677
spec 18647 5 18678
mp 692 18679 2501
mp 18565 18638 18680
spec 18647 1 18678
mp 842 18682 2501
mp 18557 18681 18683
intro 18684
intro 18685
gen 18686
gen 18687
gen 18688
gen 18689
gen 18690
mp 849 18549 18691
intro 18692
mp 263 2501 2501
intro 18694
intro 18695
mp 271 2501 18696
intro 18697
dne 18698
mp 263 2501 18699
mp 269 2501 2501
intro 18701
intro 18702
mp 271 2501 18703
intro 18704
dne 18705
spec 18560 1 2501
* 651 5
+ 18708 17
= 18709 1
subst 4821 127 265 2501 4848
= 18709 42
= 693 684
spec 66 259 2501
spec 18713 1 18714
refl 542
law 18716
subst 18712 541 264 18715 18717
subst 18710 265 127 18711 18718
mp 543 18707 18719
intro 18720
mp 18562 2501 18721
intro 18722
gen 18723
mp 268 18706 18724
intro 18725
dne 18726
mp 546 18700 18727
intro 18728
intro 18729
gen 18730
gen 18731
gen 18732
gen 18733
mp 830 18693 18734
intro 18735
imp 791 89
all 18737
+ 786 17
= 787 18739
= 4881 4922
imp 18741 9017
spec 9364 17 9365
spec 18742 786 18743
+ 12238 127
= 18745 1
+ 11607 112
+ 12238 112
= 18747 18748
imp 504 2064
imp 121 18750
spec 214 5 2501
spec 18751 1 18752
= 374 296
imp 18754 89
all 18755
imp 18756 89
+ 1376 112
= 18758 375
+ 11607 127
= 18760 375
imp 18761 204
imp 18759 18762
imp 9934 18763
+ 377 127
= 18765 337
+ 12623 234
= 18767 337
imp 18768 204
imp 18766 18769
imp 10042 18770
all 18771
= 2406 299
imp 18773 89
all 18774
imp 18775 89
+ 339 234
= 18777 298
+ 12463 17
= 18779 298
imp 18780 204
imp 18778 18781
imp 18776 18782
all 18783
all 18784
+ 300 112
= 18786 327
* 299 1
+ 18788 17
= 18789 327
imp 18790 204
imp 18787 18791
imp 10378 18792
all 18793
all 18794
all 18795
all 9295
spec 799 234 2501
spec 18797 127 18798
spec 18796 17 18799
spec 18785 112 18800
spec 18772 1 18801
spec 18764 5 18802
mp 18757 18803 2501
mp 791 18804 2501
mp 788 18805 2501
mp 108 18753 18806
= 18745 375
= 18747 375
imp 18809 504
imp 18808 18810
imp 5145 18811
+ 377 234
= 18813 337
+ 12623 127
= 18815 337
imp 18816 204
imp 18814 18817
imp 5268 18818
all 18819
+ 339 375
= 18821 298
imp 18822 18781
imp 10276 18823
all 18824
all 18825
spec 18796 112 18799
spec 18826 17 18827
spec 18820 5 18828
spec 18812 1 18829
mp 785 18830 2501
mp 788 18831 2501
mp 791 18832 2501
mp 204 18807 18833
subst 5742 5 1 18834 5773
subst 2509 1 5 18835 2812
refl 18739
law 18837
subst 18749 5 1 18836 18838
= 1 18758
refl 790
law 18841
subst 18840 790 234 2501 18842
subst 14839 790 18739 18839 18843
subst 18746 234 18739 18844 2501
mp 18740 18744 18845
mp 8991 2501 18846
intro 18847
gen 18848
mp 18738 2501 18849
intro 18850
dne 18851
mp 37 2501 18852
intro 18853
gen 18854
mp 808 2501 18855
intro 18856
dne 18857
intro 18858
mp 816 2501 2501
intro 18860
intro 18861
mp 818 2501 18862
intro 18863
dne 18864
mp 816 18859 18865
intro 18866
mp 526 2501 2501
intro 18868
intro 18869
mp 818 2501 18870
intro 18871
dne 18872
mp 526 18867 18873
intro 18874
mp 819 18875 2501
intro 18876
mp 809 2501 2501
intro 18878
intro 18879
mp 811 2501 18880
intro 18881
dne 18882
mp 809 18877 18883
intro 18884
mp 804 2501 2501
intro 18886
intro 18887
mp 811 2501 18888
intro 18889
dne 18890
mp 804 18885 18891
intro 18892
mp 812 18893 2501
intro 18894
intro 18895
gen 18896
gen 18897
gen 18898
gen 18899
mp 825 18736 18900
intro 18901
s 18745
+ 18903 1
= 18904 18745
imp 18905 89
all 18906
imp 18907 89
spec 181 787 2501
+ 18758 1
= 18910 18745
imp 18911 89
all 18912
imp 18913 89
= 18904 18758
imp 18915 89
all 18916
imp 18917 89
+ 12241 234
s 18919
+ 18920 1
+ 12237 127
= 18921 18922
imp 18923 89
all 18924
imp 18925 89
+ 18922 1
= 18927 5
imp 18928 89
all 18929
imp 18930 89
= 18921 5
imp 18932 89
all 18933
imp 18934 89
imp 18931 18935
imp 18926 18936
* 338 127
+ 18938 375
s 18939
+ 18940 1
= 18941 17
imp 18942 89
all 18943
imp 18944 89
= 18941 5
imp 18946 89
all 18947
imp 18948 89
imp 108 18949
imp 18945 18950
all 18951
s 787
spec 125 18953 2501
spec 18952 790 18954
spec 18937 787 18955
+ 12238 296
+ 18957 1
= 18958 18758
imp 18959 89
all 18960
imp 18961 89
= 18904 18957
imp 18963 89
all 18964
imp 18965 89
+ 12241 376
= 18921 18967
imp 18968 89
all 18969
imp 18970 89
+ 18967 1
= 18972 5
imp 18973 89
all 18974
imp 18975 89
imp 18976 18935
imp 18971 18977
+ 786 335
spec 18952 18979 18954
spec 18978 790 18980
+ 12238 335
+ 18982 1
= 18983 18957
imp 18984 89
all 18985
imp 18986 89
= 18904 18982
imp 18988 89
all 18989
imp 18990 89
+ 12241 296
= 18921 18992
imp 18993 89
all 18994
imp 18995 89
+ 18992 1
= 18997 5
imp 18998 89
all 18999
imp 19000 89
imp 19001 18935
imp 18996 19002
+ 786 373
spec 18952 19004 18954
spec 19003 18979 19005
= 18953 19004
= 18903 1
imp 19008 18935
spec 110 18953 2501
spec 19009 19004 19010
= 1 18982
addS 786 112
law 19013
refl 19004
law 19015
subst 19012 19004 18953 19014 19016
mp 19007 19011 19017
mp 18991 19006 19018
+ 12238 1
= 19020 12238
imp 19021 89
all 19022
imp 19023 89
+ 12241 1
= 19025 12241
imp 19026 89
all 19027
imp 19028 89
+ 12241 5
= 18997 19030
imp 19031 89
all 19032
imp 19033 89
imp 5812 19034
imp 19029 19035
+ 18938 1
= 19037 18938
imp 19038 89
all 19039
imp 19040 89
+ 18938 17
+ 19042 1
+ 18938 5
= 19043 19044
imp 19045 89
all 19046
imp 19047 89
imp 108 19048
imp 19041 19049
all 19050
+ 17048 1
= 19052 112
imp 19053 89
all 19054
imp 19055 89
+ 17048 17
+ 19057 1
= 19058 135
imp 19059 89
all 19060
imp 19061 89
imp 108 19062
imp 19056 19063
all 19064
all 19065
spec 144 786 2501
spec 19066 786 19067
spec 19051 373 19068
spec 19036 335 19069
spec 92 786 2501
mp 19024 19070 19071
mp 785 19072 2501
mp 18987 19019 19073
mp 18966 18981 19074
+ 1376 1
= 19076 18758
imp 19077 89
all 19078
imp 19079 89
= 18958 1376
imp 19081 89
all 19082
imp 19083 89
= 18972 12237
imp 19085 89
all 19086
imp 19087 89
+ 12237 1
= 19089 5
imp 19090 89
all 19091
imp 19092 89
imp 19093 18976
imp 19088 19094
+ 18938 338
+ 19096 1
= 19097 17
imp 19098 89
all 19099
imp 19100 89
= 19097 5
imp 19102 89
all 19103
imp 19104 89
imp 108 19105
imp 19101 19106
all 19107
spec 125 18979 2501
spec 19108 789 19109
spec 19095 790 19110
* 296 168
+ 19112 1
= 19113 1376
imp 19114 89
all 19115
imp 19116 89
= 18958 19112
imp 19118 89
all 19119
imp 19120 89
* 376 373
= 18972 19122
imp 19123 89
all 19124
imp 19125 89
+ 19122 1
= 19127 5
imp 19128 89
all 19129
imp 19130 89
imp 19131 18976
imp 19126 19132
* 335 6
spec 19108 19134 19109
spec 19133 789 19135
= 18979 19134
= 18957 1
imp 19138 18976
spec 110 18979 2501
spec 19139 19134 19140
= 1 19112
mulS 335 5
law 19143
refl 19134
law 19145
subst 19142 19134 18979 19144 19146
mp 19137 19141 19147
mp 19121 19136 19148
= 19127 377
imp 19150 89
all 19151
imp 19152 89
imp 9402 19153
imp 15644 19154
= 1097 338
imp 19156 89
all 19157
imp 19158 89
+ 5981 1
= 19160 339
imp 19161 89
all 19162
imp 19163 89
imp 108 19164
imp 19159 19165
all 19166
* 299 17
+ 19168 1
= 19169 148
imp 19170 89
all 19171
imp 19172 89
imp 108 19173
imp 5327 19174
all 19175
all 19176
spec 157 335 2501
spec 19177 335 19178
spec 19167 6 19179
spec 19155 1 19180
mp 15640 19181 15678
mp 186 19182 2501
mp 19117 19149 19183
mp 19084 19111 19184
= 790 790
spec 19078 17 2501
mp 19186 19187 18842
intro 19188
mp 19080 19185 19189
mp 18962 19075 19190
mp 18918 18956 19191
= 790 787
= 18758 1
imp 19194 18931
spec 110 790 2501
spec 19195 787 19196
= 1 18745
refl 787
law 19199
subst 19198 787 234 2501 19200
subst 19194 234 787 19201 2501
mp 19193 19197 19202
mp 18914 19192 19203
mp 18908 18909 19204
intro 19205
mp 186 19206 15876
intro 19207
dne 19208
intro 19209
intro 19210
intro 19211
gen 19212
gen 19213
gen 19214
gen 19215
gen 19216
gen 19217
mp 800 18902 19218
intro 19219
imp 2509 89
spec 210 1 2501
spec 209 5 19222
imp 512 504
spec 206 5 2501
spec 19224 1 19225
mp 200 19226 2501
mp 204 19223 19227
imp 2064 121
spec 110 5 2501
spec 19229 1 19230
subst 2509 1 5 2501 2812
mp 104 19231 19232
mp 108 2501 19233
intro 19234
mp 19221 19228 19235
intro 19236
gen 19237
gen 19238
mp 781 19220 19239
intro 19240
+ 5 264
= 19242 127
spec 9643 264 2501
* 5 651
+ 17 19245
= 19246 1
= 25 42
spec 15 5 2501
spec 19248 264 19249
subst 19247 265 127 18711 19250
mp 19243 19244 19251
intro 19252
mp 9645 2501 19253
intro 19254
gen 19255
mp 268 18706 19256
intro 19257
dne 19258
intro 19259
gen 19260
gen 19261
gen 19262
gen 19263
mp 778 19241 19264
intro 19265
s 9319
* 19267 1
* 17994 17
s 19269
= 19268 19270
imp 19271 89
all 19272
imp 19273 89
imp 2081 19274
all 19275
imp 19276 89
all 19277
imp 204 591
imp 469 19279
all 19280
* 6 375
s 19282
* 19283 1
* 16665 17
s 19285
= 19284 19286
imp 19287 89
all 19288
imp 19289 89
imp 646 19290
all 19291
imp 19292 89
all 19293
imp 19294 89
imp 19281 19295
imp 583 19296
spec 665 17 2501
spec 19297 5 19298
mp 716 19299 2501
mp 723 19300 2501
+ 17999 112
= 5 19302
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 18569 19307
imp 19308 89
imp 915 17653
imp 900 19310
all 19311
all 19312
imp 19313 89
imp 19309 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
s 18708
* 650 234
+ 19321 17
* 19320 19322
+ 234 19323
= 19324 685
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 683 19329
imp 19330 89
* 18025 112
s 19332
* 18024 337
+ 19334 127
* 19333 19335
+ 337 19336
= 19337 742
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 740 19342
imp 19343 89
imp 749 19344
imp 734 19345
all 19346
all 19347
imp 19348 89
imp 19331 19349
imp 19350 89
s 541
* 258 127
+ 19353 5
* 19352 19354
+ 127 19355
spec 19317 19356 2501
= 25 650
imp 19358 89
all 19359
imp 19360 89
imp 121 16883
spec 175 5 2501
spec 19362 258 19363
= 128 650
imp 19365 89
all 19366
imp 19367 89
imp 5754 121
imp 9246 19369
= 128 17
imp 19371 89
all 19372
imp 19373 89
imp 108 853
imp 19374 19375
all 19376
spec 125 5 2501
spec 19377 112 19378
spec 19370 258 19379
mp 9612 19380 2501
+ 16570 1
= 19382 650
imp 19383 89
all 19384
imp 19385 89
= 128 16570
imp 19387 89
all 19388
imp 19389 89
* 51 234
= 2211 19391
imp 19392 89
all 19393
imp 19394 89
+ 19391 1
= 19396 5
imp 19397 89
all 19398
imp 19399 89
imp 19400 5754
imp 19395 19401
= 1104 17
imp 19403 89
all 19404
imp 19405 89
imp 108 9254
imp 19406 19407
all 19408
spec 125 112 2501
spec 19409 4251 19410
spec 19402 258 19411
= 112 4251
imp 2506 5754
spec 110 112 2501
spec 19414 4251 19415
= 1 16570
spec 56 112 2501
refl 4251
law 19419
subst 19417 4251 112 19418 19420
mp 19413 19416 19421
mp 19390 19412 19422
= 19396 786
imp 19424 89
all 19425
imp 19426 89
imp 5754 19427
imp 9203 19428
= 456 296
imp 19430 89
all 19431
imp 19432 89
+ 4249 1
= 19434 1376
imp 19435 89
all 19436
imp 19437 89
imp 108 19438
imp 19433 19439
all 19440
= 19434 148
imp 19442 89
all 19443
imp 19444 89
imp 108 19445
imp 716 19446
all 19447
all 19448
spec 157 51 2501
spec 19449 168 19450
spec 19441 112 19451
spec 19429 112 19452
mp 4725 19453 11479
spec 92 112 2501
mp 10489 19454 19455
mp 19386 19423 19456
mp 19368 19381 19457
mp 19361 19364 19458
mp 683 2501 19459
* 1 19354
+ 19461 127
* 19462 259
+ 19463 5
= 19356 19464
spec 19326 19462 2501
s 693
* 19467 19322
+ 234 19468
* 1 19322
+ 19470 234
* 19471 651
+ 19472 17
= 19469 19473
s 18570
* 17993 375
+ 19476 5
* 19475 19477
+ 375 19478
* 1 19477
+ 19480 375
* 19481 17994
+ 19482 5
= 19479 19483
all 19484
s 18593
* 18024 17
+ 19487 5
* 19486 19488
+ 17 19489
* 1 19488
+ 19491 17
* 19492 18025
+ 19493 5
= 19490 19494
all 19495
all 19496
spec 678 258 2501
spec 19497 127 19498
spec 19485 5 19499
spec 19474 1 19500
mp 19465 19466 19501
intro 19502
mp 19328 19460 19503
intro 19504
mp 19331 2501 19505
= 18648 19336
imp 19507 89
all 19508
imp 19509 89
* 17208 1
= 19511 5
imp 19512 89
all 19513
imp 19514 89
= 8608 17245
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 17244 19520
imp 19521 89
imp 19515 19522
imp 17252 19523
+ 19476 112
* 19270 19525
= 169 17254
imp 19527 89
all 19528
imp 19529 89
+ 17259 17
= 327 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 19530 19536
imp 19537 89
* 17254 1
= 19539 5
imp 19540 89
all 19541
imp 19542 89
+ 327 5
= 19544 19531
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 19530 19549
imp 19550 89
imp 19543 19551
imp 19538 19552
all 19553
= 169 17777
imp 19555 89
all 19556
imp 19557 89
+ 17782 17
= 253 19559
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 19558 19564
imp 19565 89
* 17777 1
= 19567 5
imp 19568 89
all 19569
imp 19570 89
+ 253 5
= 19572 19559
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19558 19577
imp 19578 89
imp 19571 19579
imp 19566 19580
all 19581
all 19582
= 1035 685
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
imp 683 19588
imp 19589 89
+ 1035 5
= 19591 685
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
imp 683 19596
imp 19597 89
imp 697 19598
imp 19590 19599
all 19600
all 19601
all 19602
spec 711 375 2501
spec 19603 234 19604
spec 19583 5 19605
spec 19554 1 19606
spec 19524 19526 19607
mp 749 19608 2501
= 18648 19333
imp 19610 89
all 19611
imp 19612 89
* 376 337
s 19614
* 19615 127
s 19616
= 19511 19617
imp 19618 89
all 19619
imp 19620 89
* 19617 5
= 19511 19622
imp 19623 89
all 19624
imp 19625 89
imp 19621 19626
= 19539 17
imp 19628 89
all 19629
imp 19630 89
= 19539 69
imp 19632 89
all 19633
imp 19634 89
imp 19631 19635
all 19636
spec 489 19267 2501
spec 19637 19270 19638
spec 19627 19525 19639
* 6 337
s 19641
* 19642 1
= 19643 19617
imp 19644 89
all 19645
imp 19646 89
imp 9011 19647
spec 19648 5 2501
mp 734 19649 2501
mp 19613 19640 19650
mp 19510 19609 19651
intro 19652
intro 19653
gen 19654
gen 19655
mp 19348 19506 19656
intro 19657
mp 19351 19357 19658
intro 19659
mp 19319 2501 19660
intro 19661
gen 19662
mp 19278 19301 19663
intro 19664
dne 19665
intro 19666
intro 19667
intro 19668
gen 19669
gen 19670
gen 19671
gen 19672
mp 773 19266 19673
intro 19674
mp 683 2501 2501
intro 19676
intro 19677
mp 691 2501 19678
intro 19679
dne 19680
mp 683 2501 19681
mp 689 2501 2501
intro 19683
intro 19684
mp 691 2501 19685
intro 19686
dne 19687
+ 375 17
= 19689 19302
imp 19690 89
all 19691
imp 19692 89
= 18570 17
imp 19694 89
all 19695
+ 18030 127
= 1467 19697
imp 19698 89
all 19699
imp 19700 89
* 8 17994
+ 19702 112
= 19689 19703
spec 19699 8 2501
* 18 18025
+ 19706 127
= 4922 19707
* 5 17994
+ 19709 112
subst 14678 375 19710 2501 14786
* 17 18025
+ 19712 127
+ 19713 1
= 19714 19707
* 18025 5
= 1 19716
refl 18570
law 19718
subst 19717 18570 17 2501 19719
subst 5701 17 18570 19720 5738
+ 19713 19716
= 19722 1
* 1 12891
+ 6072 112
+ 12892 19725
+ 5 19726
+ 9427 19727
+ 19724 19728
+ 1 19729
= 1 19707
= 19707 1
+ 12892 6072
+ 5 19733
+ 9427 19734
+ 19724 19735
+ 1 19736
+ 19737 112
+ 12912 6074
+ 17 19739
+ 8513 19740
+ 14078 19741
+ 5 19742
+ 19743 127
= 19744 1
+ 19736 112
+ 1 19746
+ 19742 127
+ 5 19748
= 19749 8
= 19748 1
+ 19735 112
+ 19724 19752
+ 19741 127
+ 14078 19754
+ 14078 1
= 19755 19756
= 19754 1
+ 19734 112
+ 9427 19759
+ 19740 127
+ 8513 19761
+ 8513 1
= 19762 19763
= 19761 1
+ 19733 112
+ 5 19766
+ 19739 127
+ 17 19768
= 19769 25
+ 19739 1
+ 6074 1
+ 12912 19772
= 19771 19773
+ 13043 5
+ 19775 1
+ 13043 8
= 19776 19777
all 19778
spec 23 12892 2501
spec 19779 6072 19780
spec 19774 112 19781
refl 19767
law 19783
subst 19770 19766 19726 19782 19784
+ 19740 1
+ 17 19771
= 19786 19787
spec 5607 19733 5608
spec 19788 112 19789
subst 19765 19767 19727 19785 19790
refl 19760
law 19792
subst 19764 19759 19727 19791 19793
+ 19741 1
+ 8513 19786
= 19795 19796
+ 6017 5
+ 19798 1
+ 6017 8
= 19799 19800
all 19801
spec 23 9427 2501
spec 19802 19734 19803
spec 19797 112 19804
subst 19758 19760 19728 19794 19805
refl 19753
law 19807
subst 19757 19752 19728 19806 19808
+ 19742 1
+ 14078 19795
= 19810 19811
+ 14085 5
+ 19813 1
+ 14085 8
= 19814 19815
all 19816
spec 23 19724 2501
spec 19817 19735 19818
spec 19812 112 19819
subst 19751 19753 19729 19809 19820
refl 19747
law 19822
subst 19750 19746 19729 19821 19823
+ 19743 1
+ 5 19810
= 19825 19826
spec 22 19736 5004
spec 19827 112 19828
subst 19745 19747 19730 19824 19829
= 19707 4881
= 19706 1
+ 12891 234
+ 51 19833
* 13 19834
+ 12883 375
+ 51 19836
* 5592 19837
= 19838 1
+ 19724 9427
+ 1 19840
+ 19841 19734
+ 14078 8513
+ 5 19843
+ 19844 19740
= 19845 1
+ 19840 19734
+ 1 19847
+ 19843 19740
+ 5 19849
= 19850 8
+ 19843 1
+ 14078 19763
= 19852 19853
spec 19817 9427 19818
spec 19854 19734 19855
refl 19848
law 19857
subst 19851 19847 19736 19856 19858
+ 19844 1
+ 5 19852
= 19860 19861
spec 22 19840 5004
spec 19862 19734 19863
subst 19846 19848 19737 19859 19864
* 1 19834
* 5 19834
+ 19866 19867
* 5 19837
* 17 19837
+ 19869 19870
= 19871 1
+ 19841 19867
+ 19844 19870
= 19874 19860
= 19870 1
* 5 19833
+ 5625 19877
* 17 19836
+ 4195 19879
= 19880 1
+ 5 19877
+ 17 19879
= 19883 25
+ 12883 1
* 17 19885
+ 12912 70
= 19886 19887
spec 5640 12891 5641
spec 19888 234 19889
refl 19882
law 19891
subst 19884 19877 19733 19890 19892
+ 1 19879
= 19880 19894
refl 19878
law 19896
subst 19895 5625 5 5630 19897
subst 19881 19882 19734 19893 19898
spec 5636 19833 5642
subst 19876 19878 19734 19899 19900
refl 19873
law 19902
subst 19875 19867 19734 19901 19903
+ 1 19870
= 19871 19905
= 19869 1
* 1 19833
+ 52 19908
* 5 19836
+ 5625 19910
= 19911 1
+ 1 19908
+ 5 19910
= 19914 8
* 5 19885
+ 14078 59
= 19916 19917
spec 74 1 2501
spec 73 12891 19919
spec 19918 234 19920
refl 19913
law 19922
subst 19915 19908 19840 19921 19923
+ 1 19910
= 19911 19925
refl 19909
law 19927
subst 19926 52 1 11113 19928
subst 19912 19913 19841 19924 19929
* 5 456
+ 5625 59
= 19931 19932
spec 73 51 19919
spec 19933 19833 19934
subst 19907 19909 19841 19930 19935
refl 19868
law 19937
subst 19906 19866 19841 19936 19938
subst 19872 19873 19842 19904 19939
* 5592 1
+ 59 70
= 19941 19942
spec 79 5 4963
spec 19943 19834 19944
subst 19839 19868 19842 19940 19945
subst 19839 19842 19737 19865 19946
* 13 17994
* 5592 18025
= 19949 19941
= 18025 1
+ 19833 51
+ 19836 51
= 19953 1
+ 12891 3023
+ 12883 456
+ 51 19885
= 19956 19957
+ 12914 8
+ 12914 1
+ 5 19960
= 19959 19961
all 19962
spec 34 12891 2501
spec 19963 51 19964
spec 19958 234 19965
+ 12891 2842
+ 12883 2824
= 19968 19885
refl 19967
law 19970
subst 19969 2842 3023 3301 19971
+ 19836 1
+ 12883 1104
= 19973 19974
+ 12914 5
+ 19976 1
= 19977 19959
all 19978
spec 23 12891 2501
spec 19979 234 19980
spec 19975 51 19981
subst 19954 19967 19955 19972 19982
subst 19954 19955 19834 19966 19983
s 19833
= 1 19953
+ 19833 0
s 19987
+ 19836 0
s 19989
= 19990 193
add0 19833
law 19992
refl 19988
law 19994
subst 19991 19987 19833 19993 19995
addS 19833 0
law 19997
subst 19954 19988 19985 19996 19998
refl 19952
law 20000
subst 19986 19952 19985 19999 20001
= 18025 193
= 18024 1
* 2841 234
* 3023 375
= 20006 1
+ 234 12891
spec 2815 12891 2816
+ 19391 12891
+ 8628 12883
+ 1 12883
= 20011 20012
spec 56 234 2501
refl 20010
law 20015
subst 20013 19391 234 20014 20016
= 14033 14035
spec 4273 127 4274
spec 20018 234 20019
subst 20007 20010 20008 20017 20020
subst 20007 20008 19833 20009 20021
= 18024 6047
= 296 1
spec 14479 51 14480
= 1 2842
= 2842 1
= 3307 193
add0 127
law 20029
refl 4891
law 20031
subst 20028 4890 127 20030 20032
addS 127 0
law 20034
subst 20027 4891 335 20033 20035
refl 4885
law 20037
subst 20026 4885 335 20036 20038
subst 20024 4885 2841 20025 20039
refl 17993
law 20041
subst 20023 335 2841 20040 20042
subst 20004 20005 19833 20022 20043
refl 17994
law 20045
subst 20003 17993 19833 20044 20046
subst 19951 19985 19952 20002 20047
subst 19951 19952 19834 19984 20048
refl 19948
law 20050
subst 19950 17994 19834 20049 20051
= 19706 18030
spec 19248 1 19249
refl 19702
law 20055
subst 20053 8 13 20054 20056
subst 19832 19948 19835 20052 20057
subst 19832 19835 19737 19947 20058
refl 19703
law 20060
subst 19831 19702 19737 20059 20061
subst 19732 19738 19730 19830 20062
subst 19731 19703 19730 20063 20061
+ 19727 19841
+ 6074 127
+ 12912 20066
+ 17 20067
+ 20068 19844
= 20069 1
+ 9427 19726
+ 19724 20071
+ 1 20072
+ 5 20073
+ 8513 20067
+ 14078 20075
+ 5 20076
+ 17 20077
= 20078 1
+ 5 20072
+ 1 20080
+ 17 20076
+ 5 20082
= 20083 8
= 20082 1
+ 5 20071
+ 19724 20086
+ 17 20075
+ 14078 20088
= 20089 19756
+ 17 19763
+ 8513 25
= 20091 20092
+ 5 113
= 5605 20094
all 20095
spec 34 5 2501
spec 20096 9427 20097
spec 20093 19726 20098
refl 20087
law 20100
subst 20090 20086 19728 20099 20101
+ 17 19756
+ 14078 25
= 20103 20104
spec 20096 19724 20097
spec 20105 20071 20106
subst 20085 20087 19729 20102 20107
refl 20081
law 20109
subst 20084 20080 19729 20108 20110
spec 20096 1 20097
spec 32 20072 20112
subst 20079 20081 19730 20111 20113
+ 19726 19841
+ 5 20115
+ 20067 19844
+ 17 20117
= 20118 25
= 20117 1
+ 9427 19725
+ 19724 20121
+ 1 20122
+ 12892 20123
+ 8513 20066
+ 14078 20125
+ 5 20126
+ 12912 20127
= 20128 1
+ 12892 20122
+ 1 20130
+ 12912 20126
+ 5 20132
= 20133 8
= 20132 1
+ 12892 20121
+ 19724 20136
+ 12912 20125
+ 14078 20138
= 20139 19756
+ 12912 19763
+ 12912 1
+ 8513 20142
= 20141 20143
+ 13043 1
+ 5 20145
= 19777 20146
all 20147
spec 34 12892 2501
spec 20148 9427 20149
spec 20144 19725 20150
refl 20137
law 20152
subst 20140 20136 20071 20151 20153
+ 12912 19756
+ 14078 20142
= 20155 20156
spec 20148 19724 20149
spec 20157 20121 20158
subst 20135 20137 20072 20154 20159
refl 20131
law 20161
subst 20134 20130 20072 20160 20162
+ 12912 8
+ 5 20142
= 20164 20165
spec 20148 1 20149
spec 20166 20122 20167
subst 20129 20131 20073 20163 20168
+ 19725 19841
+ 12892 20170
+ 20066 19844
+ 12912 20172
= 20173 20142
= 20172 1
+ 9427 112
+ 19724 20176
+ 1 20177
+ 6072 20178
+ 8513 127
+ 14078 20180
+ 5 20181
+ 6074 20182
= 20183 1
+ 6072 20177
+ 1 20185
+ 6074 20181
+ 5 20187
= 20188 8
= 20187 1
+ 6072 20176
+ 19724 20191
+ 6074 20180
+ 14078 20193
= 20194 19756
+ 6074 19763
+ 8513 19772
= 20196 20197
+ 8299 8
+ 5 12356
= 20199 20200
all 20201
spec 34 6072 2501
spec 20202 9427 20203
spec 20198 112 20204
refl 20192
law 20206
subst 20195 20191 20121 20205 20207
+ 6074 19756
+ 14078 19772
= 20209 20210
spec 20202 19724 20203
spec 20211 20176 20212
subst 20190 20192 20122 20208 20213
refl 20186
law 20215
subst 20189 20185 20122 20214 20216
+ 6074 8
+ 5 19772
= 20218 20219
spec 20202 1 20203
spec 20220 20177 20221
subst 20184 20186 20123 20217 20222
+ 112 19841
+ 6072 20224
+ 127 19844
+ 6074 20226
= 20227 19772
= 20226 1
+ 112 19840
+ 1 20230
+ 127 19843
+ 5 20232
= 20233 8
= 20232 1
+ 112 9427
+ 19724 20236
+ 127 8513
+ 14078 20238
= 20239 19756
spec 4882 9427 4883
refl 20237
law 20242
subst 20240 20236 20176 20241 20243
+ 127 19756
+ 14078 128
= 20245 20246
+ 234 8
+ 5 2211
= 20248 20249
all 20250
spec 34 112 2501
spec 20251 19724 20252
spec 20247 9427 20253
subst 20235 20237 20177 20244 20254
refl 20231
law 20256
subst 20234 20230 20177 20255 20257
spec 20251 1 20252
spec 4936 19840 20259
subst 20229 20231 20178 20258 20260
refl 20225
law 20262
subst 20228 20224 20178 20261 20263
+ 20066 1
+ 6074 128
= 20265 20266
+ 8299 5
+ 20268 1
= 20269 20199
all 20270
spec 23 6072 2501
spec 20271 112 20272
spec 20267 19841 20273
subst 20175 20225 20179 20264 20274
subst 20175 20179 20123 20223 20275
refl 20171
law 20277
subst 20174 20170 20123 20276 20278
+ 20067 1
+ 12912 20265
= 20280 20281
spec 19779 19725 19780
spec 20282 19841 20283
subst 20120 20171 20124 20279 20284
subst 20120 20124 20073 20169 20285
refl 20116
law 20287
subst 20119 20115 20073 20286 20288
+ 20068 1
+ 17 20280
= 20290 20291
spec 5607 19726 5608
spec 20292 19841 20293
subst 20070 20116 20074 20289 20294
subst 20070 20074 19730 20114 20295
+ 19727 18570
+ 20068 19716
= 20298 20290
= 19716 1
* 19834 1
* 19837 5
= 20302 1
* 19833 1
+ 55 20304
* 19836 5
+ 238 20306
= 20307 1
+ 1 20304
+ 5 20306
= 20310 8
= 20306 1
* 12891 1
+ 20313 4059
* 12883 5
+ 20315 8520
= 20316 1
+ 19724 4059
+ 14078 8520
= 20319 19756
refl 20318
law 20321
subst 20320 4059 9427 13421 20322
= 20316 14042
= 20315 1
* 127 9427
* 234 8513
= 20327 1
* 4953 234
* 6072 1
* 5 4059
= 20330 20331
spec 85 127 13414
spec 20332 234 20333
* 4026 234
* 6085 375
= 20336 6047
= 4059 9427
spec 66 127 2501
spec 20338 1 20339
refl 20335
law 20341
subst 20337 4026 4953 20340 20342
= 1 20336
spec 13766 1 13767
spec 13368 234 20345
subst 20344 20335 20326 20346 20342
subst 20328 20335 20329 20343 20347
subst 20328 20329 19724 20334 20348
* 127 4059
* 234 8520
= 20351 4059
refl 20350
law 20353
subst 20352 4059 9427 13421 20354
spec 14246 1 14247
subst 20325 20350 20326 20355 20356
subst 20325 20326 19724 20349 20357
refl 20314
law 20359
subst 20324 20313 19724 20358 20360
subst 20317 20318 19840 20323 20361
* 19836 1
+ 14244 6032
= 20363 20364
* 19976 1
+ 14270 59
= 20366 20367
all 20368
spec 80 12891 2501
spec 20369 234 20370
spec 20365 1 20371
subst 20312 20314 19840 20362 20372
refl 20309
law 20374
subst 20311 20304 19840 20373 20375
+ 1 20306
= 20307 20377
refl 20305
law 20379
subst 20378 55 1 14044 20380
subst 20308 20309 19841 20376 20381
* 19837 1
+ 55 20363
= 20383 20384
spec 4273 19833 4274
spec 20385 1 20386
subst 20303 20305 19841 20382 20387
= 19716 64
subst 20389 17994 19834 20049 19719
subst 20300 20301 19841 20388 20390
refl 20297
law 20392
subst 20299 18570 19841 20391 20393
+ 1 19716
= 19722 20395
= 19713 1
= 19713 4881
= 19712 1
= 19712 70
refl 19709
law 20401
subst 20400 17994 19834 20049 20402
subst 20399 19867 19734 19901 20403
refl 19710
law 20405
subst 20398 19709 19734 20404 20406
subst 20397 19759 19727 19791 20407
+ 19710 18570
refl 20409
law 20410
subst 20396 19710 19727 20408 20411
subst 19723 20297 20065 20394 20412
subst 19723 20065 19730 20296 20413
subst 19723 19730 19703 20064 20414
subst 19715 18570 17 19721 20415
subst 19708 19710 375 19711 20416
mp 19704 19705 20417
intro 20418
mp 19701 2501 20419
intro 20420
gen 20421
mp 19696 2501 20422
intro 20423
dne 20424
mp 19693 2501 20425
intro 20426
gen 20427
mp 688 19688 20428
intro 20429
dne 20430
mp 702 19682 20431
intro 20432
intro 20433
intro 20434
gen 20435
gen 20436
gen 20437
gen 20438
gen 20439
mp 712 19675 20440
intro 20441
* 883 2048
+ 112 20443
= 20444 1
* 1 4854
* 112 112
* 17 20447
* 1 20448
+ 5 4855
+ 20449 20450
+ 20446 20451
+ 12879 20452
+ 64 20453
* 5 2048
+ 20455 112
* 20456 335
+ 20457 17
= 1 20458
= 20458 1
+ 20449 4855
+ 20446 20461
+ 12879 20462
+ 64 20463
+ 20464 5
* 5 4869
* 127 127
* 112 20467
* 5 20468
+ 112 4869
+ 20469 20470
+ 20466 20471
+ 12921 20472
+ 5997 20473
+ 20474 17
= 20475 1
+ 20463 5
+ 64 20477
+ 20473 17
+ 5997 20479
= 20480 13618
= 20479 1
+ 20462 5
+ 12879 20483
+ 20472 17
+ 12921 20485
= 20486 12950
= 20485 1
+ 20461 5
+ 20446 20489
+ 20471 17
+ 20466 20491
+ 20466 1
= 20492 20493
= 20491 1
+ 4855 5
+ 20449 20496
+ 20470 17
+ 20469 20498
+ 20469 1
= 20499 20500
= 20498 1
+ 5 4854
+ 17 20503
+ 112 25
+ 17 113
= 20505 20506
spec 4937 5 4938
spec 20507 4854 20508
+ 17 13601
+ 4869 17
+ 112 20511
= 20512 113
+ 4869 1
= 20514 4871
spec 15 4854 2501
spec 20515 5 20516
refl 20510
law 20518
subst 20513 13601 20503 20517 20519
+ 20470 1
+ 112 20514
= 20521 20522
spec 12384 4854 12385
spec 20523 5 20524
subst 20502 20510 20504 20520 20525
subst 20502 20504 20450 20509 20526
refl 20497
law 20528
subst 20501 20496 20450 20527 20529
+ 20471 1
+ 20469 20521
= 20531 20532
* 234 234
* 127 20534
* 17 20535
+ 20536 5
+ 20537 1
+ 20536 8
= 20538 20539
all 20540
spec 23 20449 2501
spec 20541 4855 20542
spec 20533 5 20543
subst 20495 20497 20451 20530 20544
refl 20490
law 20546
subst 20494 20489 20451 20545 20547
+ 20472 1
+ 20466 20531
= 20549 20550
* 17 12891
+ 20552 5
+ 20553 1
+ 20552 8
= 20554 20555
all 20556
spec 23 20446 2501
spec 20557 20461 20558
spec 20551 5 20559
subst 20488 20490 20452 20548 20560
refl 20484
law 20562
subst 20487 20483 20452 20561 20563
+ 20473 1
+ 12921 20549
= 20565 20566
spec 13323 20462 13324
spec 20567 5 20568
subst 20482 20484 20453 20564 20569
refl 20478
law 20571
subst 20481 20477 20453 20570 20572
+ 20474 1
+ 5997 20565
= 20574 20575
spec 14499 20463 14500
spec 20576 5 20577
subst 20476 20478 20454 20573 20578
= 20458 42
= 20457 1
+ 20446 17
+ 64 20582
* 20583 2235
+ 20466 112
+ 5997 20585
* 20586 2841
= 20587 1
+ 64 12879
+ 20589 20462
+ 5997 12921
+ 20591 1
+ 5997 12950
= 20592 20593
spec 14499 12879 14500
spec 20594 20462 20595
* 64 2235
* 20582 2235
+ 20597 20598
* 5997 2841
* 20585 2841
+ 20600 20601
= 20602 1
+ 20589 20598
+ 20591 20601
= 20605 20592
= 20601 1
+ 20446 20449
+ 20608 4855
+ 20466 20469
+ 20610 1
+ 20466 20500
= 20611 20612
spec 20557 20449 20558
spec 20613 4855 20614
* 20446 2235
+ 20616 4865
* 20466 2841
+ 20618 4866
= 20619 1
+ 20608 4865
+ 20610 4866
= 20622 20611
refl 20621
law 20624
subst 20623 4865 4855 4877 20625
= 20619 5622
= 20618 1
* 20446 51
* 20446 112
+ 20629 20630
* 20466 51
* 20466 127
+ 20632 20633
= 20634 1
+ 20446 20630
+ 20466 20633
= 20637 20493
= 20633 1
* 4854 112
* 1 20640
* 4869 127
* 5 20642
= 20643 59
* 112 4026
= 6342 20645
spec 6038 112 6039
spec 20646 112 20647
refl 20641
law 20649
subst 20644 20640 20448 20648 20650
* 20466 1
* 5 6342
= 20652 20653
spec 85 4854 13414
spec 20654 112 20655
subst 20639 20641 20449 20651 20656
refl 20636
law 20658
subst 20638 20630 20449 20657 20659
+ 1 20633
= 20634 20661
spec 53 20446 2501
refl 20631
law 20664
subst 20662 20629 20446 20663 20665
subst 20635 20636 20608 20660 20666
* 20466 456
+ 20632 20652
= 20668 20669
* 20552 8
* 20552 5
* 20552 1
+ 20672 20673
= 20671 20674
all 20675
spec 74 20446 2501
spec 20676 51 20677
spec 20670 112 20678
subst 20628 20631 20608 20667 20679
refl 20617
law 20681
subst 20627 20616 20608 20680 20682
subst 20620 20621 20609 20626 20683
* 20585 1
+ 20652 478
= 20685 20686
* 20553 1
+ 20673 59
= 20688 20689
all 20690
spec 80 20446 2501
spec 20691 17 20692
spec 20687 2235 20693
subst 20607 20617 20609 20684 20694
subst 20607 20609 20462 20615 20695
refl 20604
law 20697
subst 20606 20598 20462 20696 20698
+ 1 20601
= 20602 20700
= 20600 1
* 64 51
+ 20703 13549
* 5997 51
+ 20705 13552
= 20706 1
+ 64 13549
+ 5997 13552
= 20709 13618
refl 20708
law 20711
subst 20710 13549 12879 13593 20712
+ 1 13552
= 20706 20714
spec 53 64 2501
refl 20704
law 20717
subst 20715 20703 64 20716 20718
subst 20707 20708 20589 20713 20719
* 5997 456
+ 20705 13589
= 20721 20722
spec 14460 51 14461
spec 20723 112 20724
subst 20702 20704 20589 20720 20725
refl 20599
law 20727
subst 20701 20597 20589 20726 20728
subst 20603 20604 20590 20699 20729
* 20586 1
+ 13589 20685
= 20731 20732
spec 13605 20582 13606
spec 20733 2235 20734
subst 20588 20599 20590 20730 20735
subst 20588 20590 20464 20596 20736
* 20583 373
* 20586 335
= 20739 20731
refl 20738
law 20741
subst 20740 373 2235 4904 20742
= 20457 5231
= 20456 1
+ 64 20446
+ 20746 17
+ 5997 20466
+ 20748 1
+ 5997 20493
= 20749 20750
spec 14499 20446 14500
spec 20751 17 20752
= 20456 4922
= 20455 1
* 1 20503
* 5 25
+ 5997 59
= 20757 20758
spec 73 5 19919
spec 20759 4854 20760
= 20455 59
= 2048 1
= 2048 42
refl 668
law 20765
subst 20764 572 4854 4956 20766
subst 20763 13601 20503 20517 20767
refl 671
law 20769
subst 20762 668 20503 20768 20770
subst 20755 20756 20746 20761 20771
refl 672
law 20773
subst 20754 671 20746 20772 20774
subst 20745 20747 20583 20753 20775
refl 673
law 20777
subst 20744 672 20583 20776 20778
subst 20581 20738 20584 20743 20779
subst 20581 20584 20464 20737 20780
refl 674
law 20782
subst 20580 673 20464 20781 20783
subst 20460 20465 20454 20579 20784
subst 20459 674 20454 20785 20783
+ 20449 20503
+ 20446 20787
+ 12879 20788
+ 64 20789
+ 17 20790
+ 17 4869
+ 20469 20792
+ 20466 20793
+ 12921 20794
+ 5997 20795
+ 112 20796
= 20797 1
+ 17 20789
+ 64 20799
+ 112 20795
+ 5997 20801
= 20802 13618
= 20801 1
+ 17 20788
+ 12879 20805
+ 112 20794
+ 12921 20807
= 20808 12950
= 20807 1
+ 17 20787
+ 20446 20811
+ 112 20793
+ 20466 20813
= 20814 20493
= 20813 1
+ 20449 20504
+ 112 20792
+ 20469 20818
= 20819 20500
refl 20817
law 20821
subst 20820 20504 20450 20509 20822
+ 112 20500
+ 20469 113
= 20824 20825
spec 4937 20449 4938
spec 20826 20503 20827
subst 20816 20817 20451 20823 20828
refl 20812
law 20830
subst 20815 20811 20451 20829 20831
+ 112 20493
+ 20466 113
= 20833 20834
spec 4937 20446 4938
spec 20835 20787 20836
subst 20810 20812 20452 20832 20837
refl 20806
law 20839
subst 20809 20805 20452 20838 20840
+ 112 12950
+ 12921 113
= 20842 20843
spec 4937 12879 4938
spec 20844 20788 20845
subst 20804 20806 20453 20841 20846
refl 20800
law 20848
subst 20803 20799 20453 20847 20849
+ 112 13618
+ 5997 113
= 20851 20852
spec 4937 64 4938
spec 20853 20789 20854
subst 20798 20800 20454 20850 20855
= 20444 113
= 20443 1
+ 1 4278
+ 51 20859
* 20860 20503
+ 5 12889
+ 51 20862
* 20863 20792
= 20864 1
+ 12879 20608
+ 64 20866
+ 20503 20867
+ 12921 20610
+ 5997 20869
+ 20792 20870
= 20871 1
+ 20449 4854
+ 20446 20873
+ 12879 20874
+ 64 20875
+ 5 20876
+ 20469 4869
+ 20466 20878
+ 12921 20879
+ 5997 20880
+ 17 20881
= 20882 1
+ 5 20875
+ 64 20884
+ 17 20880
+ 5997 20886
= 20887 13618
= 20886 1
+ 5 20874
+ 12879 20890
+ 17 20879
+ 12921 20892
= 20893 12950
= 20892 1
+ 5 20873
+ 20446 20896
+ 17 20878
+ 20466 20898
= 20899 20493
+ 17 20500
+ 20469 25
= 20901 20902
spec 20096 20449 20097
spec 20903 4854 20904
refl 20897
law 20906
subst 20900 20896 20787 20905 20907
+ 17 20493
+ 20466 25
= 20909 20910
spec 20096 20446 20097
spec 20911 20873 20912
subst 20895 20897 20788 20908 20913
refl 20891
law 20915
subst 20894 20890 20788 20914 20916
+ 17 12950
+ 12921 25
= 20918 20919
spec 20096 12879 20097
spec 20920 20874 20921
subst 20889 20891 20789 20917 20922
refl 20885
law 20924
subst 20888 20884 20789 20923 20925
+ 17 13618
+ 5997 25
= 20927 20928
spec 20096 64 20097
spec 20929 20875 20930
subst 20883 20885 20790 20926 20931
+ 4854 20867
+ 5 20933
+ 4869 20870
+ 17 20935
= 20936 25
= 20935 1
+ 4854 20866
+ 64 20939
+ 4869 20869
+ 5997 20941
= 20942 13618
= 20941 1
+ 4854 20608
+ 12879 20945
+ 4869 20610
+ 12921 20947
= 20948 12950
= 20947 1
+ 4854 20449
+ 20446 20951
+ 4869 20469
+ 20466 20953
= 20954 20493
spec 20515 20449 20516
refl 20952
law 20957
subst 20955 20951 20873 20956 20958
+ 4869 20493
+ 20466 20514
= 20960 20961
+ 12891 8
+ 12891 1
+ 5 20964
= 20963 20965
all 20966
spec 34 4854 2501
spec 20967 20446 20968
spec 20962 20449 20969
subst 20950 20952 20874 20959 20970
refl 20946
law 20972
subst 20949 20945 20874 20971 20973
+ 4869 12950
+ 12921 20514
= 20975 20976
spec 20967 12879 20968
spec 20977 20608 20978
subst 20944 20946 20875 20974 20979
refl 20940
law 20981
subst 20943 20939 20875 20980 20982
+ 4869 13618
+ 5997 20514
= 20984 20985
spec 20967 64 20968
spec 20986 20866 20987
subst 20938 20940 20876 20983 20988
refl 20934
law 20990
subst 20937 20933 20876 20989 20991
+ 20792 1
+ 17 20514
= 20993 20994
spec 5607 4854 5608
spec 20995 20867 20996
subst 20872 20934 20877 20992 20997
subst 20872 20877 20790 20932 20998
* 51 20503
* 20859 20503
+ 21000 21001
* 51 20792
* 20862 20792
+ 21003 21004
= 21005 1
+ 20503 21001
+ 20792 21004
= 21008 20993
= 21004 1
+ 12879 20449
+ 20746 21011
+ 12921 20469
+ 20748 21013
= 21014 1
+ 20446 21011
+ 64 21016
+ 20466 21013
+ 5997 21018
= 21019 13618
+ 20466 12950
+ 12921 20493
= 21021 21022
+ 20552 1
+ 5 21024
= 20555 21025
all 21026
spec 34 20446 2501
spec 21027 12879 21028
spec 21023 20449 21029
refl 21017
law 21031
subst 21020 21016 20866 21030 21032
spec 20751 21011 20752
subst 21015 21017 20867 21033 21034
* 4278 20503
+ 20756 21036
* 5 20792
* 12889 20792
+ 21038 21039
= 21040 1
+ 20746 21036
+ 20748 21039
= 21043 20749
= 21039 1
* 4278 5
* 4278 4854
+ 21046 21047
* 12889 17
* 12889 4869
+ 21049 21050
= 21051 1
+ 12879 21047
+ 12921 21050
= 21054 12950
= 21050 1
* 112 4854
* 1 21057
* 127 4869
* 5 21059
= 21060 59
= 21059 1
* 572 112
* 2047 127
= 21064 4953
refl 21063
law 21066
subst 21065 572 4854 4956 21067
= 1 21064
* 2047 1
* 127 478
= 21070 21071
spec 13369 17 13370
spec 21072 112 21073
subst 21069 21063 21057 21074 21067
subst 21062 21063 20640 21068 21075
subst 21062 20640 20448 20648 21076
refl 21058
law 21078
subst 21061 21057 20448 21077 21079
* 12889 1
* 5 4026
= 21081 21082
spec 85 112 13414
spec 21083 4854 21084
subst 21056 21058 20449 21080 21085
refl 21053
law 21087
subst 21055 21047 20449 21086 21088
+ 1 21050
= 21051 21090
= 21049 1
* 1 148
* 5 146
= 21094 59
spec 4954 5 4955
refl 21093
law 21097
subst 21095 148 4860 21096 21098
spec 21083 5 21084
subst 21092 21093 12879 21099 21100
refl 21048
law 21102
subst 21091 21046 12879 21101 21103
subst 21052 21053 21011 21089 21104
* 12889 25
+ 21049 21081
= 21106 21107
* 5987 8
* 5987 5
* 5987 1
+ 21110 21111
= 21109 21112
all 21113
spec 74 4278 2501
spec 21114 5 21115
spec 21108 4854 21116
subst 21045 21048 21011 21105 21117
refl 21042
law 21119
subst 21044 21036 21011 21118 21120
+ 1 21039
= 21040 21122
refl 21037
law 21124
subst 21123 20756 20746 20761 21125
subst 21041 21042 21012 21121 21126
* 20862 1
+ 59 21081
= 21128 21129
spec 79 4278 4963
spec 21130 20503 21131
subst 21010 21037 21012 21127 21132
subst 21010 21012 20867 21035 21133
refl 21007
law 21135
subst 21009 21001 20867 21134 21136
+ 1 21004
= 21005 21138
= 21003 1
* 51 4854
+ 238 21141
* 51 4869
+ 4249 21143
= 21144 1
+ 5 21141
+ 17 21143
= 21147 25
spec 56 4854 2501
refl 21146
law 21150
subst 21148 21141 4854 21149 21151
+ 1 21143
= 21144 21153
refl 21142
law 21155
subst 21154 238 5 13674 21156
subst 21145 21146 20503 21152 21157
* 51 25
+ 4249 55
= 21159 21160
spec 13528 5 13529
spec 21161 4854 21162
subst 21140 21142 20503 21158 21163
refl 21002
law 21165
subst 21139 21000 20503 21164 21166
subst 21006 21007 20868 21137 21167
* 20863 1
+ 55 21128
= 21169 21170
spec 4273 20859 4274
spec 21171 20503 21172
subst 20865 21002 20868 21168 21173
subst 20865 20868 20790 20999 21174
* 20860 668
* 20863 2048
= 21177 21169
refl 21176
law 21179
subst 21178 668 20503 20768 21180
* 1 2048
= 20443 21182
= 883 1
+ 20859 51
+ 20862 51
= 21186 1
+ 51 4278
+ 1 21188
spec 4992 4278 4994
+ 4278 51
+ 1 21191
+ 12889 51
+ 5 21193
= 21194 8
+ 12889 1
+ 1 12889
= 21196 21197
spec 15 4278 2501
spec 21198 51 21199
refl 21192
law 21201
subst 21195 21191 21188 21200 21202
+ 20862 1
+ 5 21196
= 21204 21205
spec 22 4278 5004
spec 21206 51 21207
subst 21187 21192 21189 21203 21208
subst 21187 21189 20860 21190 21209
s 20859
= 1 21186
+ 20859 0
s 21213
+ 20862 0
s 21215
= 21216 193
add0 20859
law 21218
refl 21214
law 21220
subst 21217 21213 20859 21219 21221
addS 20859 0
law 21223
subst 21187 21214 21211 21222 21224
refl 21185
law 21226
subst 21212 21185 21211 21225 21227
= 883 193
= 786 1
* 2235 1
* 2841 5
= 21232 1
+ 55 478
+ 238 2057
= 21235 1
+ 1 478
+ 5 2057
= 21238 8
spec 4954 1 4955
refl 21237
law 21241
subst 21239 478 4278 21240 21242
+ 1 2057
= 21235 21244
refl 21234
law 21246
subst 21245 55 1 14044 21247
subst 21236 21237 20859 21243 21248
* 2841 1
+ 55 4026
= 21250 21251
spec 4273 112 4274
spec 21252 1 21253
subst 21233 21234 20859 21249 21254
= 786 64
refl 527
law 21257
subst 21256 373 2235 4904 21258
subst 21230 21231 20859 21255 21259
refl 667
law 21261
subst 21229 527 20859 21260 21262
subst 21184 21211 21185 21228 21263
subst 21184 21185 20860 21210 21264
refl 669
law 21266
subst 21183 667 20860 21265 21267
subst 20858 21176 20861 21181 21268
subst 20858 20861 20790 21175 21269
refl 670
law 21271
subst 20857 669 20790 21270 21272
subst 20445 20791 20454 20856 21273
subst 20445 20454 674 20786 21274
gen 21275
gen 21276
gen 21277
gen 21278
mp 679 20442 21279
intro 21280
imp 646 19274
all 21282
imp 21283 89
all 21284
imp 21285 89
imp 204 21286
all 21287
spec 21287 1 2501
spec 92 1 2501
mp 92 21289 21290
intro 21291
imp 526 19274
all 21293
imp 21294 89
all 21295
imp 21296 89
imp 602 21297
imp 21287 21298
all 21299
imp 1230 657
all 21301
imp 21302 89
all 21303
imp 21304 89
imp 97 21305
ind 21287
s 9264
* 21308 1
* 259 0
s 21310
= 21309 21311
imp 21312 89
all 21313
imp 21314 89
imp 1230 21315
all 21316
spec 21303 0 2501
spec 181 1 2501
imp 97 186
imp 440 21320
imp 108 9402
imp 1731 21322
all 21323
spec 125 193 2501
spec 21324 0 21325
spec 21321 1 21326
mp 1230 21327 2501
mp 97 21328 8909
mp 180 21319 21329
intro 21330
dne 21331
intro 21332
gen 21333
mp 21317 21318 21334
intro 21335
intro 21336
mp 21306 21307 21337
spec 18529 5 18530
mp 102 21339 18532
mp 602 21340 2501
mp 204 2501 21341
* 18025 17
s 21343
= 19284 21344
imp 21345 89
all 21346
imp 21347 89
imp 10688 21348
all 21349
imp 21350 89
all 21351
imp 21352 89
* 607 5
= 21354 19475
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
all 21359
* 736 5
= 21361 19486
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 2081 21368
imp 10489 21369
imp 18023 21370
imp 3956 21371
imp 4838 18069
imp 469 21373
all 21374
* 902 5
s 19511
= 21376 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 602 21384
imp 9645 21385
imp 21375 21386
imp 2528 21387
all 21388
= 59 298
imp 21390 89
all 21391
imp 21392 89
imp 587 21393
imp 469 21394
all 21395
* 934 5
* 17328 1
s 21398
= 21397 21399
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 602 21406
imp 598 21407
imp 21396 21408
imp 2577 21409
all 21410
all 21411
spec 623 112 2501
spec 21412 17 21413
spec 21389 17 21414
spec 21372 5 21415
mp 583 21416 2501
mp 594 21417 2501
spec 92 17 2501
mp 10433 21418 21419
mp 955 21420 2501
= 7 296
imp 21422 89
all 21423
imp 21424 89
* 19615 17
s 21426
= 19643 21427
imp 21428 89
all 21429
imp 21430 89
imp 21425 21431
all 21432
imp 21433 89
all 21434
imp 21435 89
= 7 376
imp 21437 89
all 21438
imp 21439 89
* 18282 1
* 18313 17
s 21442
= 21441 21443
imp 21444 89
all 21445
imp 21446 89
imp 21440 21447
all 21448
imp 21449 89
all 21450
imp 21451 89
* 127 21427
+ 21453 17
* 19615 21454
s 21455
= 19643 21456
imp 21457 89
all 21458
imp 21459 89
imp 21425 21460
all 21461
* 17 19475
+ 21463 1
spec 21450 21464 2501
* 934 1
= 21466 5
imp 21467 89
all 21468
imp 21469 89
s 19716
* 19333 21471
* 112 21471
+ 21473 5
* 18025 21474
s 21475
= 1 21456
* 19615 1
s 21478
* 127 21479
+ 21480 1
* 19615 21481
s 21482
* 19617 21479
= 21483 21484
* 18313 1
s 21486
* 5 21487
+ 21488 1
* 18313 21489
s 21490
* 18313 5
s 21492
* 21493 21487
= 21491 21494
all 21495
spec 634 18025 2501
spec 21496 112 21497
spec 21485 5 21498
refl 21476
law 21500
subst 21477 21476 21472 21499 21501
imp 9833 89
* 19617 21427
= 19643 21504
imp 21505 89
all 21506
imp 21507 89
* 18313 234
s 21509
= 21466 21510
imp 21511 89
all 21512
imp 21513 89
* 21510 5
= 21466 21515
imp 21516 89
all 21517
imp 21518 89
imp 21514 21519
= 19567 17
imp 21521 89
all 21522
imp 21523 89
= 19567 69
imp 21525 89
all 21526
imp 21527 89
imp 21524 21528
all 21529
* 193 375
s 21531
spec 489 21532 2501
spec 21530 19333 21533
spec 21520 21471 21534
= 21441 21510
imp 21536 89
all 21537
imp 21538 89
imp 9011 21539
spec 21540 1 2501
spec 209 127 19222
spec 492 1 2501
spec 491 127 21543
mp 21425 21544 2501
mp 5817 21542 21545
mp 21503 21546 2501
mp 2056 21541 21547
mp 19647 21535 21548
mp 21508 2501 21549
intro 21550
* 18313 112
s 21552
* 21510 21553
= 21441 21554
imp 21555 89
all 21556
imp 21557 89
subst 2509 1 127 2501 2812
* 376 298
s 21560
* 21561 1
= 21562 5
imp 21563 89
all 21564
imp 21565 89
* 21471 19333
= 1 21504
* 19617 1
* 1 19617
= 21569 21570
spec 66 19333 2501
spec 21571 21471 21572
refl 21472
law 21574
subst 21568 21472 21567 21573 21575
* 17298 1
= 21577 21427
imp 21578 89
all 21579
imp 21580 89
= 21562 21553
imp 21582 89
all 21583
imp 21584 89
* 21553 5
= 21562 21586
imp 21587 89
all 21588
imp 21589 89
imp 21585 21590
* 338 327
s 21592
* 21593 1
= 21594 17
imp 21595 89
all 21596
imp 21597 89
= 21594 69
imp 21599 89
all 21600
imp 21601 89
imp 21598 21602
all 21603
spec 489 17269 2501
spec 21604 21471 21605
spec 21591 19333 21606
* 17269 17
= 21608 21471
spec 21579 17 2501
mp 21609 21610 2501
intro 21611
mp 21581 21607 21612
subst 21566 21567 21472 21576 21613
subst 21558 127 1 21559 21614
mp 21508 2501 21615
intro 21616
mp 21503 21551 21617
intro 21618
dne 21619
subst 21470 21472 21476 21502 21620
intro 21621
gen 21622
mp 21462 21465 21623
intro 21624
mp 21452 2501 21625
intro 21626
gen 21627
mp 21357 2501 21628
intro 21629
dne 21630
mp 21436 2501 21631
intro 21632
gen 21633
mp 21360 21421 21634
intro 21635
dne 21636
mp 21353 2501 21637
intro 21638
gen 21639
mp 21285 21342 21640
intro 21641
dne 21642
intro 21643
intro 21644
gen 21645
mp 21300 21338 21646
mp 21288 21292 21647
intro 21648
intro 21649
gen 21650
gen 21651
mp 666 21281 21652
intro 21653
s 148
* 17 21655
+ 21656 5
* 112 21657
s 21658
= 21659 1
* 17 17
* 5 21661
* 1 21662
+ 4853 5997
+ 21663 21664
+ 51 21665
s 572
* 21667 21655
= 1 21668
= 21668 1
+ 51 5997
+ 51 4853
* 21671 21672
+ 51 4854
+ 51 4860
* 21674 21675
= 21676 1
+ 21663 5997
+ 21672 21678
* 5 20448
+ 21680 4854
+ 21675 21681
= 21682 1
+ 4853 21678
+ 51 21684
+ 4860 21681
+ 51 21686
= 21687 456
+ 21680 1
+ 4860 21689
+ 21680 4862
= 21690 21691
+ 5599 8
+ 5 5602
= 21693 21694
all 21695
spec 34 4853 2501
spec 21696 21663 21697
spec 21692 5997 21698
refl 21685
law 21700
subst 21688 21684 21665 21699 21701
+ 21675 1
+ 51 4862
= 21703 21704
spec 7395 4853 7396
spec 21705 21678 21706
subst 21683 21685 21666 21702 21707
* 51 21672
* 5997 21672
+ 21709 21710
* 51 21675
* 4854 21675
+ 21712 21713
= 21714 1
+ 21672 21710
+ 21675 21713
= 21717 21703
= 21713 1
+ 5997 21663
+ 1 4854
= 6364 21721
spec 15 5997 2501
spec 21722 21663 21723
* 5997 4853
+ 20705 21725
* 4854 51
* 4854 4860
+ 21727 21728
= 21729 1
+ 5997 21725
+ 4854 21728
= 21732 6364
= 21728 1
* 1 21661
* 5 21735
* 5 20447
* 17 21737
= 21738 1
* 64 21661
spec 13591 21661 13592
* 59 21661
* 69 20447
* 1 20447
= 21743 21744
refl 21742
law 21746
subst 21745 59 64 13628 21747
= 1 21743
spec 84 21661 13633
subst 21749 21742 21736 21750 21747
subst 21739 21742 21740 21748 21751
subst 21739 21740 21663 21741 21752
* 17 4853
* 5 21754
* 112 4860
* 17 21756
= 21757 70
= 21756 1
* 4853 17
* 4860 1
* 5 478
= 21761 21762
spec 85 17 13414
spec 21763 17 21764
* 70 17
* 148 112
= 21767 4278
refl 21766
law 21769
subst 21768 70 4853 4916 21770
= 1 21767
spec 6038 1 6039
spec 6080 17 21773
subst 21772 21766 21754 21774 21770
subst 21759 21766 21760 21771 21775
subst 21759 21760 21735 21765 21776
refl 21755
law 21778
subst 21758 21754 21735 21777 21779
spec 6330 4853 6331
subst 21734 21755 21736 21780 21781
subst 21734 21736 21663 21753 21782
refl 21731
law 21784
subst 21733 21725 21663 21783 21785
+ 1 21728
= 21729 21787
spec 53 5997 2501
refl 21726
law 21790
subst 21788 20705 5997 21789 21791
subst 21730 21731 21720 21786 21792
* 4854 456
+ 21727 6328
= 21794 21795
* 4869 8
* 4869 5
+ 21798 6342
= 21797 21799
all 21800
spec 74 5997 2501
spec 21801 51 21802
spec 21796 4853 21803
subst 21719 21726 21720 21793 21804
subst 21719 21720 21678 21724 21805
refl 21716
law 21807
subst 21718 21710 21678 21806 21808
+ 1 21713
= 21714 21810
= 21712 1
* 51 51
* 51 4853
+ 21813 21814
* 51 4860
+ 21813 21816
= 21817 1
+ 51 21814
+ 51 21816
= 21820 456
spec 56 4853 2501
refl 21819
law 21823
subst 21821 21814 4853 21822 21824
+ 1 21816
= 21817 21826
spec 56 51 2501
refl 21815
law 21829
subst 21827 21813 51 21828 21830
subst 21818 21819 21672 21825 21831
* 51 456
+ 21813 55
= 21833 21834
spec 13528 51 13529
spec 21835 4853 21836
subst 21812 21815 21672 21832 21837
refl 21711
law 21839
subst 21811 21709 21672 21838 21840
subst 21715 21716 21679 21809 21841
* 21674 1
+ 55 6328
= 21843 21844
spec 4273 5997 4274
spec 21845 21672 21846
subst 21677 21711 21679 21842 21847
subst 21677 21679 21666 21708 21848
* 21671 625
* 21674 21655
= 21851 21843
= 21655 1
+ 4853 51
+ 1 4860
= 4862 21855
spec 15 4853 2501
spec 21856 51 21857
s 4853
+ 4860 51
= 1 21860
= 21860 1
+ 4853 0
s 21863
+ 4860 0
s 21865
= 21866 193
add0 4853
law 21868
refl 21864
law 21870
subst 21867 21863 4853 21869 21871
addS 4853 0
law 21873
subst 21862 21864 21859 21872 21874
refl 21854
law 21876
subst 21861 21854 21859 21875 21877
= 21655 193
refl 625
law 21880
subst 21879 70 4853 4916 21881
subst 21853 21859 21854 21878 21882
subst 21853 21854 21672 21858 21883
refl 21850
law 21885
subst 21852 625 21672 21884 21886
* 1 21655
= 21668 21888
= 21667 1
+ 5997 51
spec 21722 51 21723
s 5997
+ 4854 51
= 1 21894
= 21894 1
+ 5997 0
s 21897
+ 4854 0
s 21899
= 21900 193
add0 5997
law 21902
refl 21898
law 21904
subst 21901 21897 5997 21903 21905
addS 5997 0
law 21907
subst 21896 21898 21893 21906 21908
refl 21891
law 21910
subst 21895 21891 21893 21909 21911
= 21667 193
refl 630
law 21914
subst 21913 69 5997 6210 21915
subst 21890 21893 21891 21912 21916
subst 21890 21891 21671 21892 21917
refl 631
law 21919
subst 21889 630 21671 21918 21920
subst 21670 21850 21673 21887 21921
subst 21670 21673 21666 21849 21922
subst 21669 631 21666 21923 21920
+ 21665 51
+ 4860 4854
+ 21680 21926
+ 21927 51
= 21928 1
+ 51 21664
+ 21663 21930
+ 21680 456
+ 51 21689
= 21932 21933
* 17 20468
+ 21935 8
+ 21935 1
+ 5 21937
= 21936 21938
all 21939
spec 34 21663 2501
spec 21940 51 21941
spec 21934 21664 21942
+ 21664 51
+ 21663 21944
+ 21926 51
+ 21680 21946
= 21947 21689
= 21946 1
+ 4853 21671
+ 4860 456
= 21951 21704
spec 21696 51 21697
spec 21952 5997 21953
+ 4853 21891
+ 4860 21894
= 21956 4862
refl 21955
law 21958
subst 21957 21891 21671 21892 21959
+ 21926 1
+ 4860 6364
= 21961 21962
+ 5599 5
+ 21964 1
= 21965 21693
all 21966
spec 23 4853 2501
spec 21967 5997 21968
spec 21963 51 21969
subst 21949 21955 21950 21960 21970
subst 21949 21950 21930 21954 21971
refl 21945
law 21973
subst 21948 21944 21930 21972 21974
+ 21927 1
+ 21680 21961
= 21976 21977
+ 21935 5
+ 21979 1
= 21980 21936
all 21981
spec 23 21663 2501
spec 21982 21664 21983
spec 21978 51 21984
subst 21929 21945 21931 21975 21985
subst 21929 21931 21666 21943 21986
s 21665
= 1 21928
+ 21665 0
s 21990
+ 21927 0
s 21992
= 21993 193
add0 21665
law 21995
refl 21991
law 21997
subst 21994 21990 21665 21996 21998
addS 21665 0
law 22000
subst 21929 21991 21988 21999 22001
refl 21925
law 22003
subst 21989 21925 21988 22002 22004
= 21659 193
= 21658 1
* 1 5997
+ 22008 5
+ 1 22009
* 17 22010
* 5 4854
+ 22012 17
+ 5 22013
* 112 22014
= 22015 1
* 17 22009
+ 70 22017
* 112 22013
+ 148 22019
= 22020 1
+ 4853 22017
+ 4860 22019
= 22023 4862
= 22019 1
* 17 22008
+ 22026 69
* 112 22012
+ 22028 572
= 22029 1
+ 21663 69
+ 21680 572
= 22032 21689
refl 22031
law 22034
subst 22033 69 5997 6210 22035
+ 1 572
= 22029 22037
= 22028 1
* 17 5997
* 1 22040
* 5 21057
= 22042 59
= 21057 1
* 5997 17
spec 6330 17 6331
* 69 17
= 21063 4278
refl 22047
law 22049
subst 22048 69 5997 6210 22050
= 1 21063
spec 6381 17 6382
subst 22052 22047 22040 22053 22050
subst 22044 22047 22045 22051 22054
subst 22044 22045 21662 22046 22055
refl 22041
law 22057
subst 22043 22040 21662 22056 22058
* 4853 5997
spec 21763 5997 21764
* 70 5997
* 148 4854
= 22063 20446
refl 22062
law 22065
subst 22064 70 4853 4916 22066
= 1 22063
spec 6080 5997 21773
subst 22068 22062 22026 22069 22066
subst 22039 22062 22060 22067 22070
subst 22039 22060 22041 22061 22071
subst 22039 22041 21663 22059 22072
refl 22027
law 22074
subst 22038 22026 21663 22073 22075
subst 22030 22031 21678 22036 22076
+ 22012 1
* 112 22078
+ 22028 478
= 22079 22080
spec 4219 22008 4220
spec 22081 5 22082
subst 22025 22027 21678 22077 22083
refl 22022
law 22085
subst 22024 22017 21678 22084 22086
+ 1 22019
= 22020 22088
refl 22018
law 22090
subst 22089 70 4853 4916 22091
subst 22021 22022 21684 22087 22092
spec 4219 1 4220
spec 5639 22009 22094
subst 22016 22018 21684 22093 22095
subst 22016 21684 21665 21699 22096
= 21658 478
= 21657 1
+ 22009 1
+ 22013 5
= 22101 1
+ 22008 13
+ 22012 8
+ 5 22078
= 22104 22105
* 17 4869
+ 22107 8
+ 22107 1
+ 5 22109
= 22108 22110
all 22111
spec 34 22008 2501
spec 22112 1 22113
spec 22106 5 22114
+ 22008 8
+ 22012 18
= 22117 22078
refl 22116
law 22119
subst 22118 8 13 20054 22120
+ 22013 1
+ 22012 25
= 22122 22123
+ 22107 5
+ 22125 1
= 22126 22108
all 22127
spec 23 22008 2501
spec 22128 5 22129
spec 22124 1 22130
subst 22102 22116 22103 22121 22131
subst 22102 22103 22010 22115 22132
= 21657 13
= 21656 1
* 5 21672
* 17 21675
= 22137 1
+ 5 22008
spec 19248 22008 19249
* 5 4853
+ 5625 22141
* 17 4860
+ 4195 22143
= 22144 1
+ 5 22141
+ 17 22143
= 22147 25
= 22143 1
* 64 17
spec 13591 17 13592
* 59 17
* 69 112
= 22153 4278
refl 22152
law 22155
subst 22154 59 64 13628 22156
= 1 22153
spec 84 17 13633
subst 22158 22152 22141 22159 22156
subst 22149 22152 22150 22157 22160
subst 22149 22150 22008 22151 22161
refl 22146
law 22163
subst 22148 22141 22008 22162 22164
+ 1 22143
= 22144 22166
refl 22142
law 22168
subst 22167 5625 5 5630 22169
subst 22145 22146 22139 22165 22170
spec 5636 4853 5642
subst 22138 22142 22139 22171 22172
subst 22138 22139 22009 22140 22173
= 21656 70
refl 626
law 22176
subst 22175 625 21672 21884 22177
subst 22135 22136 22009 22174 22178
refl 627
law 22180
subst 22134 626 22009 22179 22181
subst 22099 22100 22010 22133 22182
refl 628
law 22184
subst 22098 627 22010 22183 22185
subst 22007 22011 21665 22097 22186
refl 629
law 22188
subst 22006 628 21665 22187 22189
subst 21660 21988 21925 22005 22190
subst 21660 21925 21666 21987 22191
subst 21660 21666 631 21924 22192
gen 22193
gen 22194
gen 22195
mp 635 21654 22196
intro 22197
* 16665 5
* 17269 1
s 22200
= 22199 22201
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
= 58 234
imp 22209 89
all 22210
spec 18022 193 2501
spec 460 1 2501
mp 460 22212 22213
imp 853 186
imp 17889 22215
spec 21324 17 21325
spec 22216 112 22217
+ 193 5
= 22219 17
spec 644 5 2501
+ 6 17
= 22222 1
+ 51 13
+ 168 5
= 1 22225
= 22225 1
+ 2529 5
= 22228 1
+ 51 18
= 22230 456
refl 4991
law 22232
subst 22231 8 13 20054 22233
+ 2529 1
+ 51 25
= 22235 22236
spec 7395 5 7396
spec 22237 1 22238
subst 22229 4991 22224 22234 22239
= 22225 13
= 168 1
spec 19248 51 19249
= 1 8846
= 8846 1
= 8851 193
refl 4555
law 22247
subst 22246 4554 5 11106 22248
addS 5 0
law 22250
subst 22245 4555 6 22249 22251
refl 4550
law 22253
subst 22244 4550 6 22252 22254
subst 22242 4550 2366 22243 22255
refl 7
law 22257
subst 22241 6 2366 22256 22258
subst 22227 7393 22224 22240 22259
subst 22226 7 22224 22260 22258
+ 456 5
spec 7395 1 7396
spec 7394 5 22263
= 22222 42
refl 22219
law 22266
subst 22265 193 456 4568 22267
subst 22223 22262 22224 22264 22268
subst 22223 22224 7 22261 22269
subst 22223 7 17 2501 22270
mp 22220 22221 22271
intro 22272
mp 646 22218 22273
mp 1770 22274 2501
mp 2081 22214 22275
* 18164 5
s 21577
= 22277 22278
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
* 16665 1
* 16664 16664
* 16664 22287
s 22288
= 22286 22289
imp 22290 89
all 22291
= 456 16664
imp 22293 89
all 22294
imp 22295 89
spec 570 603 2501
spec 11476 234 11477
mp 4725 22298 11479
mp 2528 22299 2501
mp 22296 22297 22300
* 296 298
s 22302
* 22303 5
s 21562
= 22304 22305
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
* 335 18163
* 4817 22313
+ 22314 5
* 18164 22315
= 22316 22278
imp 22317 89
all 22318
imp 22319 89
* 373 16664
* 2145 22321
+ 22322 1
spec 22310 22323 2501
* 16665 22323
* 17269 22322
s 22326
= 22325 22327
spec 22318 22322 2501
= 22316 1
* 16665 22322
+ 22331 22286
* 18164 22314
+ 22333 22277
= 22334 1
+ 22331 22289
* 18163 18163
* 18163 22337
s 22338
+ 22333 22339
= 22340 1
* 735 22322
s 22342
+ 22331 22343
* 17207 22314
s 22345
+ 22333 22346
= 22347 1
+ 16665 735
* 22349 22322
s 22350
+ 18164 17207
* 22352 22314
s 22353
* 1 22314
s 22355
= 22354 22356
= 1 17298
= 17298 1
+ 373 168
* 22360 375
s 22361
+ 335 373
* 22363 337
s 22364
= 22365 1
+ 16664 735
s 22367
= 1 22352
+ 18164 1
+ 18163 1
s 22371
= 22370 22372
spec 11 16664 2501
spec 22373 735 22374
refl 22349
law 22376
subst 22369 22349 22368 22375 22377
= 22365 193
* 22363 1
+ 789 527
= 22380 22381
+ 296 5
* 22383 1
+ 11607 59
= 22384 22385
all 22386
spec 80 373 2501
spec 22387 168 22388
spec 22382 375 22389
refl 22362
law 22391
subst 22379 22361 22367 22390 22392
subst 22366 22368 22349 22378 22393
s 8343
= 17298 22395
s 1455
= 1 22363
addS 373 17
law 22399
refl 22360
law 22401
subst 22398 22360 22397 22400 22402
= 296 193
+ 335 112
= 1 22405
refl 1455
law 22407
subst 22406 1455 127 2501 22408
refl 335
law 22410
subst 22404 127 1455 22409 22411
subst 20024 22397 22360 22403 22412
refl 17269
law 22414
subst 22396 335 22360 22413 22415
subst 22359 22362 22349 22394 22416
subst 22358 17269 22349 22417 22415
refl 22351
law 22419
subst 22357 22349 17269 22418 22420
+ 22331 22342
s 22422
+ 22333 22345
s 22424
= 22425 193
= 1 22353
* 22352 1
* 18164 1
* 17207 1
+ 22429 22430
= 22428 22431
+ 22303 5
* 22433 1
* 22303 1
+ 22435 59
= 22434 22436
all 22437
spec 80 16665 2501
spec 22438 735 22439
spec 22432 22322 22440
refl 22350
law 22442
subst 22427 22350 22422 22441 22443
refl 22423
law 22445
subst 22426 22422 22350 22444 22446
addS 22331 22342
law 22448
subst 22348 22423 22351 22447 22449
subst 22348 22351 22327 22421 22450
+ 22333 193
= 22340 22452
= 1 22345
= 22345 1
* 168 2145
* 375 22321
* 22456 22457
* 337 22313
* 1 22459
= 22460 22338
* 373 4817
= 1 22462
= 22462 1
* 373 273
* 335 16433
= 22466 789
refl 22465
law 22468
subst 22467 273 375 2501 22469
+ 22012 4860
+ 5997 22471
+ 5 22472
= 1 22466
= 22466 1
+ 5 5997
* 2235 22476
* 2841 4855
= 22478 1
+ 22476 22471
+ 4855 1
+ 17 6364
= 22481 22482
spec 5607 5997 5608
spec 22483 22471 22484
* 51 22476
* 112 22476
+ 22486 22487
* 51 4855
* 127 4855
+ 22489 22490
= 22491 1
+ 22476 22487
+ 4855 22490
= 22494 22481
= 22490 1
+ 4860 22012
= 5602 5628
spec 15 4860 2501
spec 22498 22012 22499
* 112 5997
+ 148 22501
* 127 4854
+ 146 22503
= 22504 1
+ 4860 22501
+ 5599 22503
= 22507 5602
= 22503 1
* 5 572
* 17 2047
= 22511 70
refl 22510
law 22513
subst 22512 572 4854 4956 22514
* 4860 17
* 5599 1
* 17 4026
= 22517 22518
spec 6081 112 6082
spec 22519 17 22520
* 148 17
* 146 112
= 22523 4278
refl 22522
law 22525
subst 22524 148 4860 21096 22526
= 1 22523
* 146 1
* 127 70
= 22529 22530
spec 13369 5 13370
spec 22531 17 22532
subst 22528 22522 22501 22533 22526
subst 22509 22522 22516 22527 22534
subst 22509 22516 22510 22521 22535
subst 22509 22510 22012 22515 22536
refl 22506
law 22538
subst 22508 22501 22012 22537 22539
+ 1 22503
= 22504 22541
refl 22502
law 22543
subst 22542 148 4860 21096 22544
subst 22505 22506 22497 22540 22545
* 127 25
+ 146 4026
= 22547 22548
* 234 8
+ 6085 4059
= 22550 22551
all 22552
spec 74 112 2501
spec 22553 5 22554
spec 22549 5997 22555
subst 22496 22502 22497 22546 22556
subst 22496 22497 22471 22500 22557
refl 22493
law 22559
subst 22495 22487 22471 22558 22560
+ 1 22490
= 22491 22562
= 22489 1
* 51 5997
+ 238 22565
+ 4249 21141
= 22567 1
+ 5 22565
+ 17 21141
= 22570 25
spec 56 5997 2501
refl 22569
law 22573
subst 22571 22565 5997 22572 22574
+ 1 21141
= 22567 22576
refl 22566
law 22578
subst 22577 238 5 13674 22579
subst 22568 22569 22476 22575 22580
spec 21161 5997 21162
subst 22564 22566 22476 22581 22582
refl 22488
law 22584
subst 22563 22486 22476 22583 22585
subst 22492 22493 22480 22561 22586
spec 21252 22476 21253
subst 22479 22488 22480 22587 22588
subst 22479 22480 22473 22485 22589
* 2235 273
* 2841 16433
= 22592 21250
= 16433 1
* 2529 5
* 2235 17
= 22596 1
+ 238 69
+ 4249 572
= 22599 1
+ 5 69
+ 17 572
= 22602 25
refl 22601
law 22604
subst 22603 69 5997 6210 22605
= 22599 22037
refl 22598
law 22608
subst 22607 238 5 13674 22609
subst 22600 22601 22476 22606 22610
= 21231 21234
spec 4273 17 4274
spec 22612 5 22613
subst 22597 22598 22476 22611 22614
= 16433 4853
refl 273
law 22617
subst 22616 168 2529 8864 22618
subst 22594 22595 22476 22615 22619
refl 22591
law 22621
subst 22593 273 22476 22620 22622
* 1 16433
= 22466 22624
subst 22625 373 2235 4904 22469
subst 22475 22591 22477 22623 22626
subst 22475 22477 22473 22590 22627
subst 22474 22465 22473 22628 22469
* 2529 5597
* 2235 5600
= 22631 1
+ 5997 22012
+ 5597 22633
+ 4854 22107
+ 5600 22635
= 22636 1
+ 4860 22633
+ 5 22638
+ 5599 22635
+ 17 22640
= 22641 25
= 22640 1
+ 5997 22497
+ 5599 22107
+ 4854 22645
= 22646 6364
refl 22644
law 22648
subst 22647 22497 22471 22500 22649
+ 5599 6364
+ 4854 5602
= 22651 22652
+ 12880 8
+ 12880 1
+ 5 22655
= 22654 22656
all 22657
spec 34 4860 2501
spec 22658 5997 22659
spec 22653 22012 22660
subst 22643 22644 22472 22650 22661
refl 22639
law 22663
subst 22642 22638 22472 22662 22664
spec 5604 22633 5609
subst 22637 22639 22473 22665 22666
* 51 5597
* 17 5597
+ 22668 22669
* 51 5600
* 112 5600
+ 22671 22672
= 22673 1
+ 5597 22669
+ 5600 22672
= 22676 5601
= 22672 1
+ 69 22143
* 112 5599
+ 572 22680
= 22681 1
+ 5997 22143
+ 4854 22680
= 22684 6364
= 22680 1
* 5997 112
spec 6330 112 6331
* 572 127
= 22689 4953
refl 22153
law 22691
subst 22690 69 5997 6210 22692
= 1 22689
spec 6381 112 6382
subst 22694 22153 22143 22695 22692
subst 22686 22153 22687 22693 22696
subst 22686 22687 22012 22688 22697
refl 22683
law 22699
subst 22685 22143 22012 22698 22700
+ 1 22680
= 22681 22702
refl 22679
law 22704
subst 22703 69 5997 6210 22705
subst 22682 22683 22633 22701 22706
* 112 25
+ 572 478
= 22708 22709
spec 4219 5 4220
spec 22710 4860 22711
subst 22678 22679 22633 22707 22712
refl 22675
law 22714
subst 22677 22669 22633 22713 22715
+ 1 22672
= 22673 22717
= 22671 1
+ 238 21816
* 51 5599
+ 4249 22721
= 22722 1
+ 5 21816
+ 17 22721
= 22725 25
spec 56 4860 2501
refl 22724
law 22728
subst 22726 21816 4860 22727 22729
+ 1 22721
= 22722 22731
refl 22720
law 22733
subst 22732 238 5 13674 22734
subst 22723 22724 5597 22730 22735
spec 21161 4860 21162
subst 22719 22720 5597 22736 22737
refl 22670
law 22739
subst 22718 22668 5597 22738 22740
subst 22674 22675 22634 22716 22741
spec 22612 5597 22613
subst 22632 22670 22634 22742 22743
subst 22632 22634 22473 22667 22744
* 2529 2145
* 2235 4817
= 22747 21231
= 4817 1
* 2235 5
* 2841 17
= 22751 1
+ 238 148
+ 4249 146
= 22754 1
+ 5 148
+ 17 146
= 22757 25
refl 22756
law 22759
subst 22758 148 4860 21096 22760
+ 1 146
= 22754 22762
refl 22753
law 22764
subst 22763 238 5 13674 22765
subst 22755 22756 5597 22761 22766
spec 21252 5 21253
subst 22752 22753 5597 22767 22768
= 4817 4853
refl 2145
law 22771
subst 22770 373 2235 4904 22772
subst 22749 22750 5597 22769 22773
refl 22746
law 22775
subst 22748 2145 5597 22774 22776
* 1 4817
= 22462 22778
refl 22456
law 22780
subst 22779 168 2529 8864 22781
subst 22464 22746 22630 22777 22782
subst 22464 22630 22473 22745 22783
subst 22464 22473 22465 22629 22784
subst 22464 22465 16664 22470 22785
subst 22463 22456 16664 22786 22781
* 18163 1
= 22788 22338
= 1 22459
= 22459 1
* 375 373
* 22792 16664
* 337 335
* 22794 18163
* 1 18163
= 22795 22796
spec 8490 373 8491
refl 22793
law 22799
subst 22797 22792 16664 22798 22800
= 1 22795
* 22794 1
* 337 789
= 22803 22804
spec 8503 373 8504
spec 22805 16664 22806
subst 22802 22793 22457 22807 22800
subst 22791 22793 22287 22801 22808
refl 22457
law 22810
subst 22790 22457 22287 22809 22811
refl 22288
law 22813
subst 22789 22287 22457 22812 22814
subst 22461 16664 22456 22787 22815
* 4817 1
* 17207 22817
* 22462 6199
= 22818 22819
* 17253 59
* 786 6116
= 22821 22822
all 22823
* 12238 59
* 1376 70
= 22825 22826
all 22827
all 22828
spec 578 168 2501
spec 22829 375 22830
spec 22824 2145 22831
spec 22820 22321 22832
subst 22455 22458 22288 22816 22833
refl 22342
law 22835
subst 22454 22342 22288 22834 22836
refl 22336
law 22838
subst 22453 22288 22342 22837 22839
subst 22341 22344 22327 22451 22840
+ 22333 1
= 22334 22842
refl 22332
law 22844
subst 22843 22286 22289 2501 22845
subst 22335 22336 22327 22841 22846
+ 22314 1
* 18164 22848
+ 22333 22429
= 22849 22850
* 22303 8
+ 22304 22435
= 22852 22853
all 22854
spec 74 16665 2501
spec 22855 22322 22856
spec 22851 1 22857
subst 22330 22332 22327 22847 22858
mp 22328 22329 22859
intro 22860
mp 22320 22324 22861
intro 22862
mp 22312 2501 22863
intro 22864
gen 22865
mp 22292 22301 22866
intro 22867
dne 22868
mp 22285 2501 22869
intro 22870
gen 22871
mp 22211 22276 22872
intro 22873
dne 22874
mp 22208 2501 22875
intro 22876
gen 22877
mp 601 2501 22878
intro 22879
dne 22880
intro 22881
intro 22882
intro 22883
intro 22884
gen 22885
gen 22886
gen 22887
gen 22888
mp 624 22198 22889
intro 22890
* 2047 69
= 22892 1
* 112 83
* 112 69
* 127 22895
= 22896 1
* 112 13590
* 146 148
= 1 22899
spec 22531 70 22532
refl 574
law 22902
subst 22900 574 22898 22901 22903
= 22896 4026
= 22895 1
* 17 148
= 1 22907
= 22907 1
= 22907 70
refl 13590
law 22911
subst 22910 70 4853 4916 22912
subst 22909 22141 22008 22162 22913
subst 22908 13590 22008 22914 22912
* 17 64
= 22501 1
* 1 69
= 22510 59
refl 22918
law 22920
subst 22919 69 5997 6210 22921
* 4853 5
spec 21763 5 21764
* 70 5
= 22522 4853
refl 22925
law 22927
subst 22926 70 4853 4916 22928
= 1 22522
spec 6080 5 21773
subst 22930 22925 22916 22931 22928
subst 22917 22925 22923 22929 22932
subst 22917 22923 22918 22924 22933
subst 22917 22918 22008 22922 22934
= 22895 478
refl 83
law 22937
subst 22936 59 64 13628 22938
subst 22906 22916 22008 22935 22939
subst 22906 22008 13590 22915 22940
refl 22894
law 22942
subst 22905 83 13590 22941 22943
subst 22897 22898 574 22904 22944
spec 21072 59 21073
subst 22893 22894 574 22945 22946
gen 22947
gen 22948
gen 22949
gen 22950
mp 579 22891 22951
intro 22952
spec 561 1 2501
mp 469 22954 2501
* 17 21661
s 22956
= 1403 22957
imp 22958 89
all 22959
imp 22960 89
s 59
* 6 22962
= 22963 565
spec 22959 22962 2501
s 64
* 193 22966
* 1 1
* 1 22968
s 22969
= 22967 22970
subst 5742 5 193 2501 5773
* 6 5
s 22973
* 4313 22974
= 22975 1
+ 22968 22969
+ 22968 22977
+ 22968 22978
+ 1 22979
+ 1 22980
+ 1 22981
+ 51 22982
+ 51 22983
* 193 193
* 193 22985
s 22986
* 6 6
* 6 22988
s 22989
= 1 22990
= 22990 1
+ 22983 51
+ 563 564
+ 563 22994
+ 563 22995
+ 5 22996
+ 5 22997
+ 5 22998
+ 51 22999
+ 23000 51
= 23001 1
+ 22982 51
+ 51 23003
+ 22999 51
+ 51 23005
= 23006 456
= 23005 1
+ 51 22981
+ 1 23009
spec 4992 22981 4994
+ 22981 51
+ 1 23012
+ 22998 51
+ 5 23014
= 23015 8
= 23014 1
+ 51 22980
+ 1 23018
spec 4992 22980 4994
+ 22980 51
+ 1 23021
+ 22997 51
+ 5 23023
= 23024 8
= 23023 1
+ 51 22979
+ 1 23027
spec 4992 22979 4994
+ 22979 51
+ 1 23030
+ 22996 51
+ 5 23032
= 23033 8
= 23032 1
+ 51 22978
+ 22968 23036
+ 563 456
+ 563 1
+ 51 23039
= 23038 23040
+ 21661 8
+ 21661 1
+ 5 23043
= 23042 23044
all 23045
spec 34 22968 2501
spec 23046 51 23047
spec 23041 22978 23048
+ 22978 51
+ 22968 23050
+ 22995 51
+ 563 23052
= 23053 23039
= 23052 1
+ 51 22977
+ 22968 23056
spec 23041 22977 23048
+ 22977 51
+ 22968 23059
+ 22994 51
+ 563 23061
= 23062 23039
= 23061 1
+ 51 22969
+ 22968 23065
spec 23041 22969 23048
+ 22969 51
+ 22968 23068
+ 564 51
+ 563 23070
= 23071 23039
+ 564 1
+ 1 564
= 23073 23074
spec 15 22969 2501
spec 23075 51 23076
refl 23069
law 23078
subst 23072 23068 23065 23077 23079
+ 22994 1
+ 563 23073
= 23081 23082
+ 21661 5
+ 23084 1
= 23085 23042
all 23086
spec 23 22968 2501
spec 23087 22969 23088
spec 23083 51 23089
subst 23064 23069 23066 23080 23090
subst 23064 23066 23056 23067 23091
refl 23060
law 23093
subst 23063 23059 23056 23092 23094
+ 22995 1
+ 563 23081
= 23096 23097
spec 23087 22977 23088
spec 23098 51 23099
subst 23055 23060 23057 23095 23100
subst 23055 23057 23036 23058 23101
refl 23051
law 23103
subst 23054 23050 23036 23102 23104
+ 22996 1
+ 563 23096
= 23106 23107
spec 23087 22978 23088
spec 23108 51 23109
subst 23035 23051 23037 23105 23110
subst 23035 23037 23027 23049 23111
refl 23031
law 23113
subst 23034 23030 23027 23112 23114
+ 22997 1
+ 5 23106
= 23116 23117
spec 22 22979 5004
spec 23118 51 23119
subst 23026 23031 23028 23115 23120
subst 23026 23028 23018 23029 23121
refl 23022
law 23123
subst 23025 23021 23018 23122 23124
+ 22998 1
+ 5 23116
= 23126 23127
spec 22 22980 5004
spec 23128 51 23129
subst 23017 23022 23019 23125 23130
subst 23017 23019 23009 23020 23131
refl 23013
law 23133
subst 23016 23012 23009 23132 23134
+ 22999 1
+ 5 23126
= 23136 23137
spec 22 22981 5004
spec 23138 51 23139
subst 23008 23013 23010 23135 23140
subst 23008 23010 22983 23011 23141
refl 23004
law 23143
subst 23007 23003 22983 23142 23144
+ 23000 1
+ 51 23136
= 23146 23147
spec 7395 22982 7396
spec 23148 51 23149
subst 23002 23004 22984 23145 23150
s 22983
= 1 23001
+ 22983 0
s 23154
+ 23000 0
s 23156
= 23157 193
add0 22983
law 23159
refl 23155
law 23161
subst 23158 23154 22983 23160 23162
addS 22983 0
law 23164
subst 23002 23155 23152 23163 23165
refl 22993
law 23167
subst 23153 22993 23152 23166 23168
= 22990 193
= 22989 1
+ 1 22968
+ 1 23172
+ 51 23173
* 456 23174
+ 5 563
+ 5 23176
+ 51 23177
* 2366 23178
= 23179 1
+ 1 22978
+ 23174 23181
+ 5 22995
+ 23178 23183
= 23184 1
+ 23173 23181
+ 51 23186
+ 23177 23183
+ 51 23188
= 23189 456
= 23188 1
+ 23172 23181
+ 1 23192
+ 23176 23183
+ 5 23194
= 23195 8
= 23194 1
+ 22968 23181
+ 1 23198
+ 563 23183
+ 5 23200
= 23201 8
+ 563 8
+ 5 23039
= 23203 23204
spec 23046 1 23047
spec 23205 22978 23206
refl 23199
law 23208
subst 23202 23198 22980 23207 23209
+ 23176 1
= 23211 23204
spec 22 22968 5004
spec 23212 23181 23213
subst 23197 23199 22981 23210 23214
refl 23193
law 23216
subst 23196 23192 22981 23215 23217
+ 23177 1
+ 5 23211
= 23219 23220
spec 22 23172 5004
spec 23221 23181 23222
subst 23191 23193 22982 23218 23223
refl 23187
law 23225
subst 23190 23186 22982 23224 23226
+ 23178 1
+ 51 23219
= 23228 23229
spec 7395 23173 7396
spec 23230 23181 23231
subst 23185 23187 22983 23227 23232
* 51 23174
* 1 23174
+ 23234 23235
* 51 23178
* 5 23178
+ 23237 23238
= 23239 1
+ 23174 23235
+ 23178 23238
= 23242 23228
= 23238 1
* 1 23173
+ 52 23245
* 5 23177
+ 5625 23247
= 23248 1
+ 1 23245
+ 5 23247
= 23251 8
= 23247 1
* 1 23172
+ 22968 23254
* 5 23176
+ 563 23256
= 23257 23039
* 5 8
+ 563 59
= 23259 23260
spec 73 1 19919
spec 23261 22968 23262
refl 23255
law 23264
subst 23258 23254 22977 23263 23265
spec 23261 23172 23262
subst 23253 23255 22978 23266 23267
refl 23250
law 23269
subst 23252 23245 22978 23268 23270
+ 1 23247
= 23248 23272
refl 23246
law 23274
subst 23273 52 1 11113 23275
subst 23249 23250 23181 23271 23276
spec 19933 23173 19934
subst 23244 23246 23181 23277 23278
refl 23241
law 23280
subst 23243 23235 23181 23279 23281
+ 1 23238
= 23239 23283
= 23237 1
* 51 23173
+ 21813 23286
* 51 23177
+ 21813 23288
= 23289 1
+ 51 23286
+ 51 23288
= 23292 456
= 23288 1
* 51 23172
+ 55 23295
* 51 23176
+ 238 23297
= 23298 1
+ 1 23295
+ 5 23297
= 23301 8
= 23297 1
* 51 22968
+ 55 23304
* 51 563
+ 238 23306
= 23307 1
+ 1 23304
+ 5 23306
= 23310 8
spec 56 22968 2501
refl 23309
law 23313
subst 23311 23304 22968 23312 23314
+ 1 23306
= 23307 23316
refl 23305
law 23318
subst 23317 55 1 14044 23319
subst 23308 23309 23172 23315 23320
spec 13528 1 13529
spec 13527 22968 23322
subst 23303 23305 23172 23321 23323
refl 23300
law 23325
subst 23302 23295 23172 23324 23326
+ 1 23297
= 23298 23328
refl 23296
law 23330
subst 23329 55 1 14044 23331
subst 23299 23300 23173 23327 23332
spec 13527 23172 23322
subst 23294 23296 23173 23333 23334
refl 23291
law 23336
subst 23293 23286 23173 23335 23337
+ 1 23288
= 23289 23339
refl 23287
law 23341
subst 23340 21813 51 21828 23342
subst 23290 23291 23174 23338 23343
spec 21835 23173 21836
subst 23285 23287 23174 23344 23345
refl 23236
law 23347
subst 23284 23234 23174 23346 23348
subst 23240 23241 23182 23282 23349
spec 4273 1 4274
spec 4272 23174 23351
subst 23180 23236 23182 23350 23352
subst 23180 23182 22983 23233 23353
* 456 22985
* 2366 22988
= 23356 4270
= 22988 1
* 456 456
* 2366 2366
= 23360 1
+ 456 23172
spec 7394 23172 22263
* 1 456
+ 21833 23364
* 51 2366
* 5 2366
+ 23366 23367
= 23368 1
+ 456 23364
+ 2366 23367
= 23371 7393
= 23367 1
+ 52 22968
+ 5625 563
+ 1 563
= 23375 23376
refl 23374
law 23378
subst 23377 52 1 11113 23379
spec 19933 1 19934
subst 23373 23374 23172 23380 23381
refl 23370
law 23383
subst 23372 23364 23172 23382 23384
+ 1 23367
= 23368 23386
= 23366 1
+ 21813 238
= 23389 1
+ 51 55
+ 51 238
= 23392 456
refl 23391
law 23394
subst 23393 55 1 14044 23395
+ 1 238
= 23389 23397
refl 21834
law 23399
subst 23398 21813 51 21828 23400
subst 23390 23391 456 23396 23401
spec 21835 1 21836
subst 23388 21834 456 23402 23403
refl 23365
law 23405
subst 23387 21833 456 23404 23406
subst 23369 23370 23362 23385 23407
spec 4272 456 23351
subst 23361 23365 23362 23408 23409
subst 23361 23362 23174 23363 23410
* 456 193
* 2366 6
= 23413 4270
refl 23412
law 23415
subst 23414 193 456 4568 23416
* 1 6
= 22988 23418
refl 22985
law 23420
subst 23419 193 456 4568 23421
subst 23358 23412 23359 23417 23422
subst 23358 23359 23174 23411 23423
refl 23355
law 23425
subst 23357 22985 23174 23424 23426
* 1 22988
= 22989 23428
refl 22986
law 23430
subst 23429 193 456 4568 23431
subst 23171 23355 23175 23427 23432
subst 23171 23175 22983 23354 23433
refl 22987
law 23435
subst 23170 22986 22983 23434 23436
subst 22992 23152 22993 23169 23437
subst 22992 22993 22984 23151 23438
subst 22991 22987 22984 23439 23436
+ 51 456
+ 51 23172
* 23441 23442
+ 51 2366
+ 51 23176
* 23444 23445
= 23446 1
+ 1 23181
+ 51 23448
+ 23442 23449
+ 5 23183
+ 51 23451
+ 23445 23452
= 23453 1
+ 23172 23449
+ 51 23455
+ 23176 23452
+ 51 23457
= 23458 456
= 23457 1
+ 22968 23449
+ 1 23461
+ 563 23452
+ 5 23463
= 23464 8
= 23463 1
+ 22968 23448
+ 51 23467
+ 563 23451
+ 51 23469
= 23470 456
= 23469 1
spec 23205 23181 23206
subst 23472 23199 22981 23210 23473
refl 23468
law 23475
subst 23471 23467 22981 23474 23476
spec 23041 23448 23048
subst 23466 23468 23009 23477 23478
refl 23462
law 23480
subst 23465 23461 23009 23479 23481
spec 23212 23449 23213
subst 23460 23462 23010 23482 23483
subst 23460 23010 22983 23011 23484
refl 23456
law 23486
subst 23459 23455 22983 23485 23487
+ 23445 1
+ 51 23211
= 23489 23490
spec 7395 23172 7396
spec 23491 23449 23492
subst 23454 23456 22984 23488 23493
* 51 23442
* 456 23442
+ 23495 23496
* 51 23445
* 2366 23445
+ 23498 23499
= 23500 1
+ 23442 23496
+ 23445 23499
= 23503 23489
= 23499 1
+ 1 22977
+ 23442 23506
+ 5 22994
+ 23445 23508
= 23509 1
+ 23172 23506
+ 51 23511
+ 23176 23508
+ 51 23513
= 23514 456
= 23513 1
+ 22968 23506
+ 1 23517
+ 563 23508
+ 5 23519
= 23520 8
spec 23205 22977 23206
refl 23518
law 23523
subst 23521 23517 23181 23522 23524
spec 23212 23506 23213
subst 23516 23518 23448 23525 23526
refl 23512
law 23528
subst 23515 23511 23448 23527 23529
spec 23491 23506 23492
subst 23510 23512 23449 23530 23531
* 1 23442
+ 23495 23533
* 5 23445
+ 23498 23535
= 23536 1
+ 23442 23533
+ 23445 23535
= 23539 23489
= 23535 1
+ 52 23254
+ 5625 23256
= 23543 1
+ 1 23254
+ 5 23256
= 23546 8
refl 23545
law 23548
subst 23547 23254 22977 23263 23549
+ 1 23256
= 23543 23551
refl 23542
law 23553
subst 23552 52 1 11113 23554
subst 23544 23545 23506 23550 23555
spec 19933 23172 19934
subst 23541 23542 23506 23556 23557
refl 23538
law 23559
subst 23540 23533 23506 23558 23560
+ 1 23535
= 23536 23562
= 23498 1
+ 21813 23295
+ 21813 23297
= 23566 1
+ 51 23295
+ 51 23297
= 23569 456
refl 23568
law 23571
subst 23570 23295 23172 23324 23572
= 23566 23328
refl 23565
law 23575
subst 23574 21813 51 21828 23576
subst 23567 23568 23442 23573 23577
spec 21835 23172 21836
subst 23564 23565 23442 23578 23579
refl 23534
law 23581
subst 23563 23495 23442 23580 23582
subst 23537 23538 23507 23561 23583
spec 4272 23442 23351
subst 23505 23534 23507 23584 23585
subst 23505 23507 23449 23532 23586
refl 23502
law 23588
subst 23504 23496 23449 23587 23589
+ 1 23499
= 23500 23591
refl 23497
law 23593
subst 23592 23495 23442 23580 23594
subst 23501 23502 23450 23590 23595
* 23444 1
+ 55 4270
= 23597 23598
spec 4273 456 4274
spec 23599 23442 23600
subst 23447 23497 23450 23596 23601
subst 23447 23450 22984 23494 23602
* 193 1
s 23604
* 23441 23605
* 23444 22974
= 23607 23597
= 22974 1
+ 23172 51
+ 23176 51
= 23611 1
+ 51 22968
+ 1 23613
spec 4992 22968 4994
+ 22968 51
+ 1 23616
+ 563 51
+ 5 23618
= 23619 8
= 23039 23376
spec 15 22968 2501
spec 23621 51 23622
refl 23617
law 23624
subst 23620 23616 23613 23623 23625
spec 23212 51 23213
subst 23612 23617 23614 23626 23627
subst 23612 23614 23442 23615 23628
s 23172
= 1 23611
+ 23172 0
s 23632
+ 23176 0
s 23634
= 23635 193
add0 23172
law 23637
refl 23633
law 23639
subst 23636 23632 23172 23638 23640
addS 23172 0
law 23642
subst 23612 23633 23630 23641 23643
refl 23610
law 23645
subst 23631 23610 23630 23644 23646
= 22974 193
= 22973 1
* 456 1
* 2366 5
= 23651 1
+ 55 22968
+ 238 563
= 23654 23376
refl 23653
law 23656
subst 23655 55 1 14044 23657
spec 4272 1 23351
subst 23652 23653 23172 23658 23659
= 22973 64
refl 23604
law 23662
subst 23661 193 456 4568 23663
subst 23649 23650 23172 23660 23664
refl 23605
law 23666
subst 23648 23604 23172 23665 23667
subst 23609 23630 23610 23647 23668
subst 23609 23610 23442 23629 23669
refl 23606
law 23671
subst 23608 23605 23442 23670 23672
* 1 22974
= 22975 23674
s 193
= 4313 1
+ 456 51
+ 2366 51
= 23679 1
+ 51 4547
+ 51 4550
= 23682 456
refl 23681
law 23684
subst 23683 4547 456 4549 23685
spec 7394 51 22263
subst 23680 23681 23441 23686 23687
s 456
= 1 23679
+ 456 0
s 23691
+ 2366 0
s 23693
= 23694 193
add0 456
law 23696
refl 23692
law 23698
subst 23695 23691 456 23697 23699
addS 456 0
law 23701
subst 23680 23692 23689 23700 23702
refl 23678
law 23704
subst 23690 23678 23689 23703 23705
= 4313 193
refl 23676
law 23708
subst 23707 193 456 4568 23709
subst 23677 23689 23678 23706 23710
subst 23677 23678 23441 23688 23711
* 23676 23605
refl 23713
law 23714
subst 23675 23676 23441 23712 23715
subst 22976 23606 23443 23673 23716
subst 22976 23443 22984 23603 23717
subst 22976 22984 22987 23440 23718
subst 22971 193 5 22972 23719
mp 22964 22965 23720
intro 23721
mp 22961 2501 23722
intro 23723
gen 23724
mp 196 22955 23725
intro 23726
dne 23727
intro 23728
gen 23729
mp 571 22953 23730
intro 23731
spec 5868 1 5869
mp 469 23733 2501
mp 5866 23734 9556
intro 23735
mp 192 9568 23736
intro 23737
gen 23738
mp 562 23732 23739
intro 23740
imp 549 89
all 23742
= 18550 17
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
imp 834 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
* 193 5
spec 539 23754 2501
spec 23753 17 23755
imp 842 89
all 23757
imp 23758 89
spec 23757 1 2501
imp 18557 842
* 604 1
+ 23762 5
= 23763 375
imp 23764 89
all 23765
imp 23766 89
imp 23767 89
imp 16398 23768
imp 23769 89
imp 23770 16407
all 23771
= 542 337
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
imp 263 23777
imp 23778 89
= 337 265
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 263 23784
imp 23785 89
imp 23779 23786
all 23787
all 23788
spec 553 112 2501
spec 23789 17 23790
spec 23772 5 23791
spec 23761 1 23792
mp 549 23793 2501
mp 272 23760 23794
intro 23795
mp 23759 2501 23796
intro 23797
gen 23798
mp 23743 23756 23799
intro 23800
dne 23801
gen 23802
gen 23803
gen 23804
mp 560 23741 23805
intro 23806
mp 548 2501 18696
intro 23808
dne 23809
mp 263 2501 23810
mp 546 2501 2501
intro 23812
intro 23813
mp 548 2501 23814
intro 23815
dne 23816
spec 687 1 2501
= 1 18709
subst 23819 542 127 2501 18717
subst 9255 542 265 18718 23820
mp 266 23818 23821
intro 23822
mp 689 2501 23823
intro 23824
gen 23825
mp 545 23817 23826
intro 23827
dne 23828
mp 269 23811 23829
intro 23830
intro 23831
gen 23832
gen 23833
gen 23834
gen 23835
mp 554 23807 23836
intro 23837
= 528 168
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 526 23843
imp 23844 89
imp 23845 89
all 23846
imp 23847 89
imp 538 23848
all 23849
= 7 168
imp 23851 89
all 23852
imp 23853 89
+ 1403 5
= 23855 0
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
imp 23854 23860
imp 23861 89
imp 23862 89
all 23863
imp 23864 89
ind 538
+ 58 0
= 23867 0
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 460 23872
imp 23873 89
spec 23863 0 2501
mp 460 2501 22213
* 193 0
+ 23877 0
= 23878 0
spec 23869 0 2501
* 6 0
+ 23881 0
= 23882 1
mul0 193
law 23884
add0 23877
law 23886
subst 23883 23877 0 23885 23887
mp 23879 23880 23888
intro 23889
mp 23871 23876 23890
intro 23891
mp 23874 23875 23892
intro 23893
mp 23865 23866 23894
+ 789 5
= 23896 373
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
imp 10688 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
mp 532 2501 2501
intro 23907
intro 23908
mp 534 2501 23909
intro 23910
dne 23911
+ 11607 5
= 23913 335
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 21425 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
= 6 373
imp 23924 89
= 4479 335
imp 23926 89
all 23927
imp 23928 89
+ 789 168
= 23930 373
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23929 23935
imp 23936 89
spec 23921 6 2501
imp 22242 89
imp 23939 10134
imp 9402 23940
spec 210 6 2501
spec 23941 373 23942
mp 17906 23943 2501
mp 23925 23944 2501
mp 23929 2501 23945
+ 527 6
= 23947 168
spec 23932 1 2501
+ 786 168
= 23950 1
s 528
s 18739
= 23953 193
refl 23952
law 23955
subst 23954 528 17 2501 23956
addS 527 5
law 23958
subst 23951 23952 168 23957 23959
mp 23948 23949 23960
intro 23961
mp 23934 23946 23962
intro 23963
mp 23937 23938 23964
intro 23965
mp 23923 2501 23966
intro 23967
+ 789 0
= 23969 373
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 9203 23974
imp 23975 89
spec 23921 0 2501
spec 460 112 2501
mp 9203 2501 23978
* 373 193
+ 23980 0
= 23981 168
spec 23971 193 2501
+ 19134 0
= 23984 1
+ 527 373
= 18979 1
+ 64 1
+ 64 168
= 23988 23989
= 1 335
= 1 168
refl 6
law 23993
subst 23992 6 373 2501 23994
refl 373
law 23996
subst 23991 373 6 23995 23997
+ 58 6
refl 23999
law 24000
subst 23990 6 373 23998 24001
subst 23987 23947 168 23960 24002
mulS 373 1
law 24004
add0 23980
law 24006
subst 23985 23980 23986 24005 24007
subst 23985 23986 168 24003 24008
mp 23982 23983 24009
intro 24010
mp 23973 23979 24011
intro 24012
mp 23976 23977 24013
intro 24014
mp 23923 2501 24015
intro 24016
mp 23925 23968 24017
intro 24018
dne 24019
mp 23923 2501 24020
intro 24021
gen 24022
mp 531 23912 24023
intro 24024
dne 24025
intro 24026
mp 534 2501 18870
intro 24028
dne 24029
mp 526 24027 24030
mp 23906 2501 24031
intro 24032
gen 24033
mp 537 2501 24034
intro 24035
dne 24036
intro 24037
gen 24038
mp 23850 23895 24039
gen 24040
mp 540 23838 24041
intro 24042
imp 10139 508
imp 469 24044
all 24045
imp 24046 512
imp 24047 89
imp 24048 89
imp 469 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
imp 520 24054
all 24055
imp 4450 508
imp 469 24057
all 24058
imp 24059 200
imp 24060 89
imp 24061 89
imp 469 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
ind 520
= 59 168
imp 24069 89
all 24070
imp 24071 89
imp 4450 24072
imp 469 24073
all 24074
imp 102 89
imp 24075 24076
imp 24077 89
imp 24078 89
imp 460 24079
imp 24080 89
spec 24065 193 2501
spec 181 0 2501
spec 8902 1 8903
spec 8901 0 24084
mp 469 24085 2501
mp 4450 24086 2501
mp 4396 24083 24087
intro 24088
dne 24089
intro 24090
intro 24091
gen 24092
mp 24075 2501 24093
mp 102 24094 18532
intro 24095
mp 24078 23876 24096
intro 24097
mp 24081 24082 24098
intro 24099
mp 24067 24068 24100
= 8 335
imp 24102 89
all 24103
imp 24104 89
imp 24105 508
imp 469 24106
all 24107
imp 853 89
imp 24108 24109
imp 24110 89
imp 24111 89
imp 469 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
* 5 168
= 456 24118
imp 24119 89
all 24120
imp 24121 89
= 59 4792
imp 24123 89
all 24124
imp 24125 89
imp 10139 24126
imp 469 24127
all 24128
= 113 24118
imp 24130 89
all 24131
imp 24132 89
imp 24133 89
imp 24129 24134
imp 24135 89
imp 24136 89
imp 24122 24137
imp 24138 89
spec 24115 23418 2501
spec 476 1 2501
spec 475 6 24141
mp 469 24142 2501
spec 460 5 2501
mp 4488 24143 24144
mp 24122 2501 24145
imp 23992 89
= 70 112
imp 24148 89
all 24149
imp 24150 89
= 70 148
imp 24152 89
all 24153
imp 24154 89
imp 24151 24155
spec 489 1 2501
spec 488 5 24157
spec 24156 168 24158
imp 587 639
imp 469 24160
spec 24161 1 2501
mp 469 24162 2501
spec 491 17 21543
spec 209 168 19222
mp 10139 24165 2501
mp 24147 24166 2501
mp 526 24164 24167
mp 504 24163 24168
mp 508 24159 24169
mp 24126 2501 24170
intro 24171
= 64 24118
spec 24124 5 2501
= 4853 4792
subst 2509 1 168 2501 2812
= 527 8764
spec 66 168 2501
spec 24177 5 24178
subst 24175 168 1 24176 24179
mp 24173 24174 24180
intro 24181
mp 24126 2501 24182
intro 24183
mp 24147 24172 24184
intro 24185
dne 24186
intro 24187
intro 24188
gen 24189
mp 24129 2501 24190
= 8 24118
imp 24192 89
all 24193
imp 24194 89
spec 17699 1 17700
spec 19376 23418 24196
mp 121 24197 2501
spec 499 1 2501
spec 498 6 24199
mp 4488 24200 24144
mp 24195 24198 24201
mp 24133 24191 24202
intro 24203
mp 24136 24146 24204
intro 24205
mp 24139 24140 24206
intro 24207
intro 24208
mp 121 2501 2501
intro 24210
intro 24211
mp 513 2501 24212
intro 24213
dne 24214
mp 121 24209 24215
intro 24216
mp 511 2501 2501
intro 24218
intro 24219
mp 513 2501 24220
intro 24221
dne 24222
mp 511 24217 24223
intro 24224
mp 514 2501 2501
intro 24226
intro 24227
mp 516 2501 24228
intro 24229
dne 24230
mp 514 24225 24231
intro 24232
mp 516 2501 17867
intro 24234
dne 24235
mp 469 24233 24236
intro 24237
mp 517 24238 2501
mp 24117 2501 24239
intro 24240
gen 24241
mp 519 2501 24242
intro 24243
dne 24244
intro 24245
gen 24246
mp 24056 24101 24247
gen 24248
mp 522 24043 24249
intro 24250
+ 4195 1
= 24252 69
imp 24253 89
all 24254
imp 24255 89
= 25 4195
imp 24257 89
all 24258
imp 24259 89
= 113 4197
imp 24261 89
all 24262
imp 24263 89
+ 4197 1
= 24265 5
imp 24266 89
all 24267
imp 24268 89
imp 24269 121
imp 24264 24270
spec 19377 5625 19378
spec 24271 59 24272
= 5 5625
spec 19229 5625 19230
= 1 4195
refl 5625
law 24277
subst 24276 5625 5 5630 24278
mp 24274 24275 24279
mp 24260 24273 24280
= 24265 148
imp 24282 89
all 24283
imp 24284 89
imp 469 24285
imp 10433 24286
= 147 2057
imp 24288 89
all 24289
imp 24290 89
imp 108 24291
imp 10489 24292
all 24293
+ 6042 1
= 24295 148
imp 24296 89
all 24297
imp 24298 89
imp 108 24299
imp 9250 24300
all 24301
all 24302
spec 157 5 2501
spec 24303 5 24304
spec 24294 51 24305
spec 24287 1 24306
mp 10823 24307 17900
mp 469 24308 2501
mp 24256 24281 24309
intro 24310
gen 24311
gen 24312
mp 500 24251 24313
intro 24314
+ 8846 1
= 24316 4550
imp 24317 89
all 24318
imp 24319 89
= 12382 18
imp 24321 89
all 24322
imp 24323 89
imp 24324 19374
all 24325
spec 166 5 2501
spec 24326 1 24327
spec 164 51 24328
= 169 4550
imp 24330 89
all 24331
imp 24332 89
= 24316 168
imp 24334 89
all 24335
imp 24336 89
+ 4880 1
= 24338 373
imp 24339 89
all 24340
imp 24341 89
= 24338 5
imp 24343 89
all 24344
imp 24345 89
imp 9402 24346
imp 24342 24347
+ 4885 1
= 24349 17
imp 24350 89
all 24351
imp 24352 89
= 24349 5
imp 24354 89
all 24355
imp 24356 89
imp 108 24357
imp 24353 24358
all 24359
spec 125 4550 2501
spec 24360 6 24361
spec 24348 4547 24362
= 4550 6
imp 22245 24346
spec 110 4550 2501
spec 24365 6 24366
subst 23992 6 2366 22256 23994
subst 22245 2366 6 24368 22243
mp 24364 24367 24369
mp 24337 24363 24370
= 7 4550
imp 24372 89
all 24373
imp 24374 89
imp 186 9402
imp 9263 24376
spec 15486 193 15487
spec 24377 4547 24378
mp 173 24379 2501
= 193 4547
imp 4546 186
spec 110 193 2501
spec 24382 4547 24383
subst 4551 4547 456 4549 4566
subst 4546 456 4547 24385 4568
mp 24381 24384 24386
mp 24375 24380 24387
mp 24333 24371 24388
mp 24320 24329 24389
intro 24390
gen 24391
gen 24392
mp 493 24315 24393
intro 24394
= 4026 572
imp 24396 89
all 24397
imp 24398 89
* 112 64
= 24400 69
spec 24397 64 2501
* 127 5997
= 24403 1
* 478 5
* 2057 17
= 24406 4853
refl 24405
law 24408
subst 24407 478 17 2501 24409
= 1 24406
spec 13369 1 13370
spec 6037 5 24412
subst 24411 24405 24400 24413 24409
subst 24404 24405 69 24410 24414
mp 24401 24402 24415
intro 24416
mp 24399 2501 24417
intro 24418
gen 24419
mp 481 2501 24420
intro 24421
dne 24422
intro 24423
gen 24424
gen 24425
gen 24426
mp 490 24395 24427
intro 24428
+ 21813 1
= 24430 69
imp 24431 89
all 24432
imp 24433 89
= 456 21813
imp 24435 89
all 24436
imp 24437 89
= 24430 5
imp 24439 89
all 24440
imp 24441 89
imp 24442 469
imp 24438 24443
spec 8902 21813 8903
spec 24444 59 24445
= 51 21813
= 51 1
imp 24448 469
spec 110 51 2501
spec 24449 21813 24450
= 1 21813
refl 21813
law 24453
subst 24452 21813 51 21828 24454
mp 24447 24451 24455
mp 24438 24446 24456
= 24430 148
imp 24458 89
all 24459
imp 24460 89
imp 469 24461
imp 716 24462
= 19434 2057
imp 24464 89
all 24465
imp 24466 89
imp 108 24467
imp 583 24468
all 24469
spec 19449 5 19450
spec 24470 51 24471
spec 24463 1 24472
mp 465 24473 2501
mp 469 24474 2501
mp 24434 24457 24475
intro 24476
intro 24477
gen 24478
gen 24479
mp 477 24429 24480
intro 24481
gen 8910
mp 461 24482 24483
intro 24484
= 51 245
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 243 24490
imp 24491 89
= 51 265
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
imp 263 24497
imp 24498 89
= 51 284
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 282 24504
imp 24505 89
imp 24499 24506
imp 440 24507
all 24508
all 24509
imp 24492 89
imp 24510 24511
imp 24512 89
imp 24513 89
imp 24492 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
spec 453 51 2501
s 21813
= 237 24521
imp 24522 89
all 24523
imp 24524 89
* 1 24521
+ 24526 51
= 51 24527
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 24525 24532
imp 24533 89
* 168 51
s 24535
= 7 24536
imp 24537 89
all 24538
imp 24539 89
* 1 24536
+ 24541 5
= 51 24542
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24540 24547
imp 24548 89
* 276 51
s 24550
= 275 24551
imp 24552 89
all 24553
imp 24554 89
* 1 24551
+ 24556 273
= 51 24557
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
imp 24555 24562
imp 24563 89
imp 24549 24564
imp 440 24565
all 24566
all 24567
imp 24534 89
imp 24568 24569
imp 24570 89
imp 24571 89
imp 24534 24572
imp 24573 89
spec 24517 51 2501
+ 236 0
= 24576 24521
spec 24523 0 2501
= 24576 1
= 1 24521
= 24521 1
= 24521 193
refl 24521
law 24583
subst 24582 21813 51 21828 24584
subst 24581 236 4191 4240 24585
subst 24580 24521 4191 24586 24584
+ 4191 0
add0 4191
law 24589
= 24576 4291
refl 24576
law 24592
subst 24591 236 4191 4240 24593
subst 24579 24588 4191 24590 24594
subst 24579 4191 24521 24587 24595
mp 24577 24578 24596
intro 24597
mp 24525 2501 24598
* 0 24521
+ 24600 51
= 51 24601
spec 24529 0 2501
= 1 24601
= 24601 1
+ 0 51
spec 3 51 2501
= 24601 4547
= 24600 1
* 0 4191
spec 49 4191 2501
= 24600 48
refl 24600
law 24613
subst 24612 24521 4191 24586 24614
subst 24609 24610 0 24611 24615
refl 24601
law 24617
subst 24608 24600 0 24616 24618
subst 24605 24606 51 24607 24619
subst 24604 24601 51 24620 24618
mp 24602 24603 24621
intro 24622
mp 24531 24599 24623
intro 24624
mp 24534 2501 24625
mp 24568 2501 17950
mp 24534 24627 24625
intro 24628
mp 24571 24626 24629
intro 24630
mp 24574 24575 24631
intro 24632
mp 24519 24520 24633
intro 24634
mp 455 24485 24635
intro 24636
intro 8954
mp 232 2501 24638
spec 15486 1 15487
spec 21323 5 24640
mp 186 24641 2501
mp 204 24642 2501
mp 10818 17936 24643
intro 24644
dne 24645
intro 24646
mp 430 24639 24647
intro 24648
intro 24649
gen 24650
gen 24651
mp 436 24637 24652
intro 24653
imp 117 89
= 221 220
* 112 193
= 220 24657
imp 24658 10178
imp 1770 24659
= 24657 221
imp 24661 2063
imp 19374 24662
all 24663
spec 226 5 2501
spec 24664 17 24665
spec 24660 1 24666
imp 24109 587
spec 206 17 2501
spec 24668 5 24669
mp 24655 24670 2501
mp 598 24667 24671
* 112 6
= 1 24673
refl 220
law 24675
subst 24674 220 221 2501 24676
mp 24656 24672 24677
subst 5742 5 17 24678 5773
mp 37 2501 24679
intro 24680
= 24657 220
imp 24682 8991
imp 132 24683
* 127 193
= 24685 221
= 127 5
imp 24686 24687
imp 17696 24688
all 24689
spec 226 17 2501
spec 24690 5 24691
spec 24684 1 24692
mp 117 24693 2501
mp 222 24694 2501
mp 37 2501 24695
intro 24696
mp 24655 24681 24697
intro 24698
dne 24699
intro 24700
gen 24701
gen 24702
gen 24703
mp 230 24654 24704
intro 24705
= 23418 0
= 127 128
= 1 4890
refl 4888
law 24710
subst 24709 4888 112 4894 24711
subst 24708 0 1 9556 24712
subst 2506 113 17 2501 24713
intro 24714
= 23988 0
= 13618 0
imp 24717 191
spec 218 64 2501
spec 24718 1 24719
+ 5997 5
= 24721 1
= 1 24118
mulS 1 5
law 24724
refl 23418
law 24726
subst 24723 23418 23988 24725 24727
subst 24722 23418 0 2501 24728
mp 24716 24720 24729
mp 191 24715 24730
intro 24731
+ 24673 23418
+ 24673 0
= 24733 24734
+ 1 24118
= 24736 4291
= 24118 0
imp 24737 24738
+ 1 4792
= 24740 13
= 4792 5
imp 24741 24742
all 24743
spec 46 23418 2501
spec 24744 0 24745
spec 24739 24673 24746
* 127 168
+ 24748 24118
= 24749 1
* 113 6
* 4822 168
= 24752 1
* 17 6
* 112 168
= 24755 1
+ 24748 0
= 1 24757
add0 24673
law 24759
refl 24734
law 24761
subst 24758 24734 24673 24760 24762
= 1 24748
refl 24673
law 24765
subst 24764 24673 24754 2501 24766
subst 24756 24673 24734 24763 24767
= 24752 2146
refl 24751
law 24770
subst 24769 113 17 2501 24771
subst 24753 24754 24734 24768 24772
+ 4860 112
+ 64 24774
+ 1 24775
= 1 24752
* 4922 2366
* 4925 2529
= 24779 1
+ 1 64
+ 24781 24774
+ 22476 1
+ 5 13618
= 24783 24784
spec 22 64 5004
spec 24785 24774 24786
* 1 2366
* 112 2366
+ 24788 24789
* 5 2529
* 127 2529
+ 24791 24792
= 24793 1
+ 24781 24789
+ 22476 24792
= 24796 24783
= 24792 1
+ 112 4860
spec 4882 4860 4883
+ 4197 148
* 127 51
+ 24802 146
= 24803 1
+ 112 148
+ 127 146
= 24806 128
refl 24805
law 24808
subst 24807 148 4860 21096 24809
= 24803 22762
spec 53 112 2501
refl 24801
law 24813
subst 24811 4197 112 24812 24814
subst 24804 24805 24799 24810 24815
* 127 456
+ 24802 4026
= 24817 24818
spec 22553 51 22554
spec 24819 5 24820
subst 24798 24801 24799 24816 24821
subst 24798 24799 24774 24800 24822
refl 24795
law 24824
subst 24797 24789 24774 24823 24825
+ 1 24792
= 24793 24827
= 24791 1
+ 52 64
+ 5625 5997
+ 1 5997
= 24831 24832
refl 24830
law 24834
subst 24833 52 1 11113 24835
spec 19933 5 19934
subst 24829 24830 24781 24836 24837
refl 24790
law 24839
subst 24828 24788 24781 24838 24840
subst 24794 24795 24782 24826 24841
spec 4962 2366 4964
subst 24780 24790 24782 24842 24843
subst 24780 24782 24776 24787 24844
* 4922 6
* 4925 168
= 24847 4960
refl 24846
law 24849
subst 24848 6 2366 22256 24850
subst 24769 113 4922 5028 24771
subst 24753 24846 24778 24851 24852
subst 24753 24778 24776 24845 24853
subst 24777 24751 24776 24854 24771
+ 24774 24781
+ 5599 127
+ 24857 22476
= 24858 1
+ 64 112
+ 1 24860
+ 4860 24861
+ 5997 127
+ 5 24863
+ 5599 24864
= 24865 1
+ 4860 24860
+ 1 24867
+ 5599 24863
+ 5 24869
= 24870 8
+ 5599 13618
+ 5997 5602
= 24872 24873
spec 22658 64 22659
spec 24874 112 24875
refl 24868
law 24877
subst 24871 24867 24775 24876 24878
spec 22658 1 22659
spec 21695 24860 24880
subst 24866 24868 24776 24879 24881
+ 112 24781
+ 4860 24883
+ 127 22476
+ 5599 24885
= 24886 5602
= 24885 1
+ 112 64
+ 1 24889
+ 127 5997
+ 5 24891
= 24892 8
spec 4882 64 4883
refl 24890
law 24895
subst 24893 24889 24860 24894 24896
spec 4936 64 20259
subst 24888 24890 24861 24897 24898
refl 24884
law 24900
subst 24887 24883 24861 24899 24901
+ 24857 1
+ 5599 128
= 24903 24904
+ 12880 5
+ 24906 1
= 24907 22654
all 24908
spec 23 4860 2501
spec 24909 112 24910
spec 24905 24781 24911
subst 24859 24884 24862 24902 24912
subst 24859 24862 24776 24882 24913
+ 24774 23418
+ 24857 24118
= 24916 24903
= 24118 1
= 24118 59
subst 24919 6 2366 22256 24727
subst 24918 24788 24781 24838 24920
refl 24915
law 24922
subst 24917 23418 24781 24921 24923
= 24749 24736
= 24748 1
= 24748 4026
subst 24927 6 2366 22256 24766
subst 24926 24789 24774 24823 24928
refl 24733
law 24930
subst 24925 24673 24774 24929 24931
subst 24750 24915 24856 24924 24932
subst 24750 24856 24776 24914 24933
subst 24750 24776 24751 24855 24934
subst 24750 24751 24734 24773 24935
mp 24735 24747 24936
mp 24707 24732 24937
mp 8991 2501 24938
intro 24939
gen 24940
mp 116 2501 24941
intro 24942
dne 24943
intro 24944
intro 24945
gen 24946
gen 24947
gen 24948
mp 227 24706 24949
intro 24950
+ 5 193
= 24952 0
imp 24953 4319
imp 217 24954
all 24955
= 4291 0
imp 24957 231
ind 217
mp 24958 24959 24638
= 9 0
nz 8
law 24962
s 18
= 24964 1
+ 17 6
= 1 24966
addS 5 1
law 24968
refl 24952
law 24970
subst 24967 24952 9 24969 24971
subst 24965 24952 0 2501 24972
mp 24961 24963 24973
intro 24974
dne 24975
intro 24976
intro 24977
gen 24978
mp 24956 24960 24979
gen 24980
mp 219 24951 24981
intro 24982
spec 16877 1 16878
mp 108 24984 2501
mp 187 24985 2501
mp 186 24641 24986
mp 204 24987 2501
mp 10818 17936 24988
intro 24989
dne 24990
intro 24991
intro 24992
gen 24993
gen 24994
mp 215 24983 24995
intro 24996
spec 1763 1 2501
= 10189 1
= 1 133
refl 135
law 25001
subst 25000 135 17 2501 25002
subst 5701 17 135 25003 5738
= 10189 128
+ 112 193
+ 127 6
= 1 25007
= 25007 1
+ 112 456
+ 127 2366
= 25011 1
+ 51 113
+ 51 4822
= 25014 456
refl 25013
law 25016
subst 25015 113 4922 5028 25017
+ 127 456
+ 51 128
= 25019 25020
spec 20251 51 20252
spec 25021 1 25022
subst 25012 25013 4923 25018 25023
= 25007 128
refl 25006
law 25026
subst 25025 193 456 4568 25027
subst 25009 25010 4923 25024 25028
subst 25008 25006 4923 25029 25027
+ 2235 1
+ 2841 5
= 25032 1
+ 2841 1
= 25034 25020
spec 7395 112 7396
spec 25035 1 25036
subst 25033 25013 4923 25018 25037
= 10189 13
refl 374
law 25040
subst 25039 373 2235 4904 25041
subst 24999 25031 4923 25038 25042
subst 24999 4923 25006 25030 25043
subst 25005 193 5 22972 25044
subst 24999 135 17 25004 25045
mp 1728 24998 25046
intro 25047
mp 1765 2501 25048
intro 25049
gen 25050
mp 196 9569 25051
intro 25052
dne 25053
mp 1731 2501 25054
intro 25055
= 112 113
= 1 4888
refl 8850
law 25059
subst 25058 8850 17 8854 25060
subst 25057 0 1 9556 25061
subst 3827 25 5 2501 25062
mp 37 2501 25063
intro 25064
dne 25065
mp 1731 2501 25066
intro 25067
mp 192 25056 25068
intro 25069
dne 25070
mp 1731 2501 25071
intro 25072
gen 25073
mp 107 2501 25074
intro 25075
dne 25076
intro 25077
intro 25078
gen 25079
gen 25080
mp 211 24997 25081
intro 25082
imp 1314 10107
all 25084
imp 206 25085
all 25086
imp 97 89
imp 25088 4450
all 25089
ind 206
mp 97 2501 8909
intro 25092
dne 25093
intro 25094
gen 25095
mp 25090 25091 25096
spec 175 1 2501
spec 174 17 25098
spec 24668 1 2501
imp 853 9230
spec 175 17 2501
spec 25101 1 25102
mp 121 25103 2501
subst 9207 193 5 22972 25104
mp 1731 2501 25105
intro 25106
mp 512 25100 25107
mp 504 25099 25108
subst 24105 193 5 22972 25109
mp 9459 2501 25110
intro 25111
gen 25112
mp 196 9569 25113
intro 25114
dne 25115
mp 10107 2501 25116
intro 25117
spec 97 6 2501
subst 10139 0 1 9556 25119
mp 10107 2501 25120
intro 25121
mp 192 25118 25122
intro 25123
dne 25124
intro 25125
gen 25126
intro 25127
gen 25128
mp 25087 25097 25129
mp 207 25083 25130
intro 25131
imp 4319 89
= 6 193
imp 25134 89
all 25135
imp 25136 89
imp 25133 25137
imp 198 25138
all 25139
imp 231 89
= 0 193
imp 25142 89
all 25143
imp 25144 89
imp 25141 25145
ind 198
mp 231 2501 8954
intro 25148
dne 25149
intro 25150
mp 25146 25147 25151
= 193 193
spec 25135 1 2501
mp 25153 25154 4570
intro 25155
intro 25156
intro 25157
gen 25158
mp 25140 25152 25159
mp 199 25132 25160
intro 25161
spec 110 1 2501
spec 109 5 25163
subst 5742 5 1 2501 5773
mp 2509 25164 25165
mp 204 24642 25166
mp 10818 17936 25167
intro 25168
intro 25169
gen 25170
gen 25171
mp 190 25162 25172
intro 25173
nz 1
law 25175
= 24952 4554
+ 1 6
= 25178 4291
= 6 0
imp 25179 25180
+ 1 168
= 25182 13
= 168 5
imp 25183 25184
all 25185
spec 46 193 2501
spec 25186 0 25187
spec 25181 5 25188
= 24966 1
= 1 8850
refl 4554
law 25192
subst 25191 4554 5 11106 25193
subst 22227 5 4554 25194 2501
+ 17 2366
= 25196 1
+ 17 456
= 25198 22236
spec 20096 51 20097
spec 25199 1 25200
subst 25197 4991 22224 22234 25201
= 24966 25
subst 25203 193 456 4568 24971
subst 25190 4990 22224 25202 25204
subst 25190 22224 7 22261 25205
subst 25190 7 4554 25195 25206
mp 25177 25189 25207
mp 4319 25176 25208
mp 89 2501 25209
intro 25210
gen 25211
mp 179 2501 25212
intro 25213
dne 25214
intro 25215
gen 25216
mp 182 25174 25217
intro 25218
spec 9261 1 2501
+ 373 5
= 25221 193
= 1 135
refl 25
law 25224
subst 25223 25 5 2501 25225
subst 5742 5 25 25226 5773
= 25221 1
+ 51 42
s 25
s 135
= 1 25231
= 25231 1
+ 42 51
+ 5 112
+ 25235 51
= 25236 1
+ 1 2529
spec 4992 17 4994
+ 1 8846
+ 5 4880
= 25241 8
refl 25240
law 25243
subst 25242 8846 2529 8847 25244
+ 25235 1
= 25246 20094
spec 22 17 5004
spec 25247 51 25248
subst 25237 25240 25238 25245 25249
subst 25237 25238 25229 25239 25250
s 42
= 1 25236
+ 42 0
s 25254
+ 25235 0
s 25256
= 25257 193
add0 42
law 25259
refl 25255
law 25261
subst 25258 25254 42 25260 25262
addS 42 0
law 25264
subst 25237 25255 25252 25263 25265
refl 25234
law 25267
subst 25253 25234 25252 25266 25268
= 25231 193
spec 5668 1 5669
refl 25230
law 25272
subst 25270 25 42 25271 25273
subst 25233 25252 25234 25269 25274
subst 25233 25234 25229 25251 25275
subst 25232 25230 25229 25276 25273
+ 2235 5
= 25278 1
+ 51 135
= 25280 456
refl 22236
law 25282
subst 25281 25 42 25271 25283
= 25031 25013
spec 7395 17 7396
spec 25285 1 25286
subst 25279 22236 25229 25284 25287
= 25221 13
refl 169
law 25290
subst 25289 168 2529 8864 25291
subst 25228 22235 25229 25288 25292
subst 25228 25229 25230 25277 25293
subst 25222 25 5 25227 25294
mp 170 25220 25295
intro 25296
mp 9263 2501 25297
intro 25298
gen 25299
mp 107 2501 25300
intro 25301
dne 25302
intro 25303
gen 25304
gen 25305
mp 176 25219 25306
intro 25307
spec 130 1 2501
+ 113 5
= 25310 18
= 12382 113
= 4822 112
imp 25312 25313
= 17415 8
= 17414 5
imp 25315 25316
all 25317
spec 40 113 2501
spec 25318 17 25319
spec 25314 5 25320
+ 4822 17
= 25322 1
+ 1 25235
+ 133 5
= 1 25325
= 25325 1
+ 17 127
+ 25328 5
= 25329 1
+ 5 4922
spec 32 112 20112
+ 17 4822
= 25333 25
refl 20094
law 25335
subst 25334 113 4922 5028 25336
+ 25328 1
+ 17 128
= 25338 25339
spec 5607 112 5608
spec 25340 1 25341
subst 25330 20094 25331 25337 25342
subst 25330 25331 25324 25332 25343
= 25325 13
spec 4882 5 4883
refl 159
law 25347
subst 25345 135 25235 25346 25348
subst 25327 25246 25324 25344 25349
subst 25326 159 25324 25350 25348
+ 4922 5
+ 4925 17
= 25353 1
+ 1 135
+ 5 133
= 25356 8
refl 25355
law 25358
subst 25357 135 25235 25346 25359
spec 5003 5 5005
subst 25354 25355 25324 25360 25361
= 25322 42
refl 25310
law 25364
subst 25363 113 4922 5028 25365
subst 25323 25352 25324 25362 25366
subst 25323 25324 159 25351 25367
subst 25323 159 18 2501 25368
mp 25311 25321 25369
mp 114 25309 25370
intro 25371
mp 132 2501 25372
intro 25373
gen 25374
mp 162 2501 25375
intro 25376
dne 25377
intro 25378
gen 25379
gen 25380
gen 25381
mp 167 25308 25382
intro 25383
= 9012 146
imp 25385 89
all 25386
imp 25387 89
+ 3830 1
= 25389 3804
imp 25390 89
all 25391
imp 25392 89
+ 4860 4026
+ 3804 25394
= 25395 146
spec 25391 25394 2501
+ 5599 64
+ 3830 25398
= 25399 4278
= 1 19689
refl 698
law 25402
subst 25401 698 127 2501 25403
subst 4821 127 698 25404 4848
* 19689 5
+ 5599 25406
+ 3830 25407
* 19689 1
= 25408 25409
subst 4823 113 17 2501 4845
subst 5701 17 113 25411 5738
= 25408 1
+ 4860 12880
+ 9427 25414
+ 64 25415
* 698 113
* 19689 4822
= 1 25418
= 25418 1
* 2504 4922
* 2507 4925
= 25422 1
+ 64 4860
+ 9427 12880
+ 25424 25425
+ 5997 5599
+ 8513 12897
+ 25427 25428
= 25429 1
+ 4860 25425
+ 64 25431
+ 5599 25428
+ 5997 25433
= 25434 13618
+ 5599 19763
+ 8513 5602
= 25436 25437
spec 22658 9427 22659
spec 25438 12880 25439
refl 25432
law 25441
subst 25435 25431 25415 25440 25442
+ 25427 1
= 25444 24873
spec 14499 4860 14500
spec 25445 25425 25446
subst 25430 25432 25416 25443 25447
* 5 4922
* 234 4922
+ 25449 25450
* 17 4925
* 375 4925
+ 25452 25453
= 25454 1
+ 25424 25450
+ 25427 25453
= 25457 25444
= 25453 1
+ 4059 3804
+ 8520 3830
= 25461 1
+ 9427 3804
+ 8513 3830
= 25464 19763
refl 25463
law 25466
subst 25465 3804 12880 13376 25467
+ 1 3830
= 25461 25469
refl 25460
law 25471
subst 25470 4059 9427 13421 25472
subst 25462 25463 25425 25468 25473
* 375 8
+ 8520 6032
= 25475 25476
spec 6238 1 6239
spec 25477 112 25478
subst 25459 25460 25425 25474 25479
refl 25456
law 25481
subst 25458 25450 25425 25480 25482
+ 1 25453
= 25454 25484
= 25452 1
+ 59 4860
+ 69 5599
= 25488 5628
refl 25487
law 25490
subst 25489 59 64 13628 25491
spec 72 112 14028
subst 25486 25487 25424 25492 25493
refl 25451
law 25495
subst 25485 25449 25424 25494 25496
subst 25455 25456 25426 25483 25497
* 2507 1
+ 70 6032
= 25499 25500
spec 5655 234 5656
spec 25501 4922 25502
subst 25423 25451 25426 25498 25503
subst 25423 25426 25416 25448 25504
* 2504 113
* 2507 4822
= 25507 25499
refl 25506
law 25509
subst 25508 113 4922 5028 25510
* 1 4822
= 25418 25512
refl 25417
law 25514
subst 25513 698 2504 2817 25515
subst 25420 25506 25421 25511 25516
subst 25420 25421 25416 25505 25517
subst 25419 25417 25416 25518 25515
+ 9427 4860
+ 64 25520
+ 12880 25521
+ 8513 5599
+ 5997 25523
+ 12897 25524
= 25525 1
+ 12880 25520
+ 64 25527
+ 12897 25523
+ 5997 25529
= 25530 13618
= 25529 1
+ 12880 4860
+ 9427 25533
+ 12897 5599
+ 8513 25535
= 25536 19763
+ 12897 1
+ 1 12897
= 25538 25539
spec 15 12880 2501
spec 25540 4860 25541
refl 25534
law 25543
subst 25537 25533 25414 25542 25544
+ 12897 19763
+ 8513 25538
= 25546 25547
+ 5989 8
+ 5989 1
+ 5 25550
= 25549 25551
all 25552
spec 34 12880 2501
spec 25553 9427 25554
spec 25548 4860 25555
subst 25532 25534 25415 25545 25556
refl 25528
law 25558
subst 25531 25527 25415 25557 25559
+ 12897 13618
+ 5997 25538
= 25561 25562
spec 25553 64 25554
spec 25563 25520 25564
subst 25526 25528 25416 25560 25565
* 698 1
+ 4860 25567
+ 12880 25568
+ 12897 25407
= 25570 25538
= 25407 1
+ 64 9427
+ 4860 25573
+ 5997 8513
+ 5599 25575
= 25576 1
+ 4860 9427
+ 64 25578
+ 5599 8513
+ 5997 25580
= 25581 13618
spec 22498 9427 22499
refl 25579
law 25584
subst 25582 25578 25520 25583 25585
spec 24874 9427 24875
subst 25577 25579 25521 25586 25587
= 25407 5602
= 25406 1
* 2504 1
* 2507 5
= 25592 1
+ 59 4059
+ 69 8520
= 25595 1
+ 64 4059
+ 5997 8520
= 25598 13618
refl 25597
law 25600
subst 25599 4059 9427 13421 25601
= 25595 14042
refl 25594
law 25604
subst 25603 59 64 13628 25605
subst 25596 25597 25573 25602 25606
spec 25501 1 25502
subst 25593 25594 25573 25607 25608
= 25406 64
refl 25567
law 25611
subst 25610 698 2504 2817 25612
subst 25590 25591 25573 25609 25613
refl 25568
law 25615
subst 25589 25567 25573 25614 25616
subst 25572 25574 25521 25588 25617
refl 25569
law 25619
subst 25571 25568 25521 25618 25620
+ 1 25407
= 25408 25622
+ 3804 25568
refl 25624
law 25625
subst 25623 3804 12880 13376 25626
subst 25413 25569 25522 25621 25627
subst 25413 25522 25416 25566 25628
subst 25413 25416 25417 25519 25629
subst 25410 113 17 25412 25630
subst 25400 698 127 25405 25631
mp 25396 25397 25632
intro 25633
mp 25393 2501 25634
intro 25635
gen 25636
mp 116 2501 25637
intro 25638
dne 25639
mp 25388 2501 25640
intro 25641
gen 25642
mp 131 2501 25643
intro 25644
dne 25645
intro 25646
intro 25647
gen 25648
gen 25649
gen 25650
gen 25651
mp 158 25384 25652
intro 25653
+ 1033 1
= 25655 133
imp 25656 89
all 25657
imp 25658 89
+ 9936 1
= 25660 1033
imp 25661 89
all 25662
imp 25663 89
+ 1033 8
= 25665 133
spec 25662 8 2501
+ 9936 18
= 25668 4922
+ 19689 1
= 25668 25670
= 25668 1
+ 112 234
+ 5 25673
+ 1 25674
+ 698 113
+ 19689 4822
= 1 25677
= 25677 1
+ 2504 4922
+ 2507 4925
= 25681 1
+ 1 25673
+ 5 25683
spec 32 25673 20112
+ 234 4922
+ 5 25686
+ 375 4925
+ 17 25688
= 25689 25
= 25688 1
+ 1 1033
+ 5 9936
= 25693 8
spec 2815 112 2816
refl 25692
law 25696
subst 25694 1033 25673 25695 25697
spec 12021 1 12022
spec 7336 112 25699
subst 25691 25692 25683 25698 25700
refl 25687
law 25702
subst 25690 25686 25683 25701 25703
+ 2507 1
+ 17 1104
= 25705 25706
spec 5607 234 5608
spec 25707 4922 25708
subst 25682 25687 25684 25704 25709
subst 25682 25684 25675 25685 25710
+ 2504 113
+ 2507 4822
= 25713 25705
refl 25712
law 25715
subst 25714 113 4922 5028 25716
+ 1 4822
= 25677 25718
refl 25676
law 25720
subst 25719 698 2504 2817 25721
subst 25679 25712 25680 25717 25722
subst 25679 25680 25675 25711 25723
subst 25678 25676 25675 25724 25721
+ 25673 13
+ 127 375
+ 25727 5592
= 25728 1
+ 1 2504
+ 112 25730
+ 5 2507
+ 127 25732
= 25733 1
+ 112 2504
+ 1 25735
+ 127 2507
+ 5 25737
= 25738 8
+ 127 25
= 25740 25339
spec 20251 5 20252
spec 25741 234 25742
refl 25736
law 25744
subst 25739 25735 25674 25743 25745
spec 4936 2504 20259
subst 25734 25736 25675 25746 25747
+ 234 13
+ 112 25749
+ 375 5592
+ 127 25751
= 25752 128
= 25751 1
+ 1 698
+ 5 19689
= 25756 8
refl 25755
law 25758
subst 25757 698 2504 2817 25759
spec 7336 5 25699
subst 25754 25755 25730 25760 25761
refl 25750
law 25763
subst 25753 25749 25730 25762 25764
+ 25727 1
+ 127 1104
= 25766 25767
+ 698 1
= 25769 20248
all 25770
spec 23 112 2501
spec 25771 234 25772
spec 25768 13 25773
subst 25729 25750 25731 25765 25774
subst 25729 25731 25675 25748 25775
+ 25673 8
+ 25727 18
= 25778 25766
refl 25777
law 25780
subst 25779 8 13 20054 25781
+ 1 18
= 25668 25783
refl 25665
law 25785
subst 25784 1033 25673 25695 25786
subst 25672 25777 25726 25782 25787
subst 25672 25726 25675 25776 25788
subst 25672 25675 25676 25725 25789
subst 25671 113 17 25412 25790
subst 25669 698 127 25405 25791
mp 25666 25667 25792
intro 25793
mp 25664 2501 25794
intro 25795
gen 25796
mp 116 2501 25797
intro 25798
dne 25799
mp 25659 2501 25800
intro 25801
gen 25802
mp 131 2501 25803
intro 25804
dne 25805
intro 25806
intro 25807
gen 25808
gen 25809
gen 25810
gen 25811
mp 145 25654 25812
intro 25813
= 4934 17
spec 9248 8 2501
+ 234 18
= 25817 1
= 25817 13
= 1 17414
subst 25820 4822 112 2501 17535
subst 9833 112 4822 25821 9835
+ 1 4925
+ 17414 5
= 1 25824
= 25824 1
+ 17703 5
= 25827 1
+ 5 4881
spec 32 127 20112
+ 17 698
= 25831 25
spec 14479 1 14480
refl 4935
law 25834
subst 25832 128 4881 25833 25835
+ 17703 1
+ 17 2211
= 25837 25838
spec 5607 127 5608
spec 25839 1 25840
subst 25828 4935 25829 25836 25841
subst 25828 25829 25823 25830 25842
= 25824 13
spec 14479 5 14480
refl 12382
law 25846
subst 25844 4822 4925 25845 25847
subst 25826 5002 25823 25843 25848
subst 25825 12382 25823 25849 25847
+ 127 13
+ 234 5592
= 25852 1
+ 5 17414
= 25854 8
refl 25718
law 25856
subst 25855 4822 4925 25845 25857
spec 7337 1 7338
spec 20250 5 25859
subst 25853 25718 25823 25858 25860
= 25817 2211
refl 4934
law 25863
subst 25862 8 13 20054 25864
subst 25818 25851 25823 25861 25865
subst 25818 25823 12382 25850 25866
subst 25819 4822 112 25822 25867
subst 25818 113 17 25412 25868
mp 25815 25816 25869
intro 25870
mp 9250 2501 25871
intro 25872
gen 25873
mp 116 2501 25874
intro 25875
dne 25876
mp 19374 2501 25877
intro 25878
gen 25879
mp 116 2501 25880
intro 25881
dne 25882
intro 25883
intro 25884
gen 25885
gen 25886
gen 25887
mp 126 25814 25888
intro 25889
= 4554 1
spec 106 0 2501
= 8850 1
subst 25893 5 1 2501 11106
mp 25891 25892 25894
intro 25895
intro 25896
gen 25897
gen 25898
mp 111 25890 25899
intro 25900
= 4547 193
spec 100 51 2501
subst 4552 456 193 4571 4549
mp 25902 25903 25904
intro 25905
gen 25906
mp 103 25901 25907
intro 25908
spec 95 1 2501
spec 3 1 2501
mp 3 25910 25911
intro 25912
gen 25913
mp 98 25909 25914
intro 25915
= 4291 1
spec 90 0 2501
mp 25917 25918 4558
intro 25919
gen 25920
mp 93 25916 25921
intro 25922
* 69 193
* 17 221
= 25924 25925
imp 84 25926
all 25927
* 5 8873
= 404 25929
ind 84
* 69 0
= 25932 1
* 5 0
* 17 0
= 25935 70
= 1 25934
mul0 1
law 25938
refl 8873
law 25940
subst 25937 8873 0 25939 25941
refl 25934
law 25943
subst 25936 0 8873 25942 25944
= 1 25935
mul0 5
law 25947
subst 25946 25934 0 25948 25944
subst 5866 25934 25929 25945 25949
mul0 59
law 25951
subst 25933 0 25929 25950 25952
mp 25930 25931 25953
* 572 6
= 25955 1
+ 82 69
* 572 5
+ 25958 572
= 25959 1
+ 83 69
+ 22895 572
= 25962 1
+ 59 5
* 17 25964
+ 69 17
* 112 25966
= 25967 478
= 1 24754
mulS 5 1
law 25970
refl 221
law 25972
subst 25969 221 25964 25971 25973
refl 25965
law 25975
subst 25968 25964 221 25974 25976
= 1 25967
* 112 2113
+ 22895 478
= 25979 25980
spec 4219 59 4220
spec 25981 5 25982
subst 25978 25965 25961 25983 25976
subst 25963 25965 25925 25977 25984
= 25959 22037
refl 25957
law 25987
subst 25986 82 83 2501 25988
subst 25960 25961 25925 25985 25989
mulS 69 1
law 25991
subst 25956 25957 25925 25990 25992
intro 25993
gen 25994
mp 25928 25954 25995
gen 25996
gen 25997
mp 87 25923 25998
intro 25999
* 4814 5
= 26001 1
* 1 18
* 5 4814
= 26004 1
+ 4853 64
+ 4860 5997
= 26007 1
+ 70 64
+ 148 5997
= 26010 2095
spec 66 1 2501
spec 65 5 26012
refl 26009
law 26014
subst 26011 64 59 26013 26015
= 26007 24832
spec 65 17 26012
refl 26006
law 26019
subst 26017 4853 70 26018 26020
subst 26008 26009 77 26016 26021
* 5 113
+ 4860 59
= 26023 26024
spec 73 17 19919
spec 26025 5 26026
subst 26005 26006 77 26022 26027
* 4814 1
* 1 4814
= 26029 26030
spec 66 18 2501
spec 26031 1 26032
subst 26002 26003 77 26028 26033
gen 26034
gen 26035
gen 26036
mp 81 26000 26037
intro 26038
* 17 24952
+ 69 220
= 26040 26041
imp 72 26042
all 26043
* 5 4291
+ 59 25934
= 26045 26046
ind 72
* 17 4554
= 26049 1
= 69 1
+ 59 0
+ 69 0
= 26053 2113
refl 26052
law 26055
subst 26054 0 25934 25949 26056
= 1 26053
add0 59
law 26059
subst 26058 26052 59 26060 26056
subst 26051 26052 26046 26057 26061
= 26049 70
refl 26045
law 26064
subst 26063 4291 1 4558 26065
subst 26050 59 26046 26062 26066
mp 26047 26048 26067
* 112 24966
= 26069 1
* 17 9
* 112 24964
= 26072 1
+ 68 17
* 112 18
+ 26075 112
= 26076 1
+ 71 17
+ 572 148
+ 26079 112
= 26080 1
+ 70 17
+ 69 26082
+ 148 112
+ 572 26084
= 26085 2082
mulS 17 1
law 26087
subst 24674 220 26082 26088 24676
refl 26083
law 26090
subst 26086 26082 220 26089 26091
+ 26079 1
+ 572 2095
= 26093 26094
+ 8993 1
+ 2047 8
= 26096 26097
all 26098
spec 23 69 2501
spec 26099 70 26100
spec 26095 17 26101
subst 26081 26083 26041 26092 26102
= 26076 4922
refl 26074
law 26105
subst 26104 68 71 2501 26106
subst 26077 26078 26041 26103 26107
mulS 17 8
law 26109
subst 26073 26074 26041 26108 26110
= 26069 478
refl 26040
law 26113
subst 26112 24952 9 24969 26114
subst 26070 26071 26041 26111 26115
intro 26116
gen 26117
mp 26044 26068 26118
gen 26119
gen 26120
mp 75 26039 26121
intro 26122
= 221 23754
imp 65 26124
all 26125
= 8873 48
ind 65
= 25934 1
subst 26129 0 48 5781 25939
mp 26127 26128 26130
= 24754 1
= 25966 1
+ 64 5
= 1 16893
spec 62 1 2501
spec 61 5 26136
refl 23754
law 26138
subst 26135 23754 26134 26137 26139
= 25966 42
refl 25964
law 26142
subst 26141 59 64 2501 26143
subst 26133 26134 23754 26140 26144
subst 26132 25964 23754 26145 25971
intro 26146
gen 26147
mp 26126 26131 26148
gen 26149
mp 67 26123 26150
intro 26151
* 6 193
+ 221 193
= 26153 26154
imp 61 26155
all 26156
+ 8873 0
= 23877 26158
ind 61
= 23881 1
+ 25934 0
= 1 26162
add0 8873
law 26164
refl 26158
law 26166
subst 26163 26158 8873 26165 26167
subst 5866 8873 26158 26168 25942
subst 26161 0 26158 26169 23885
mp 26159 26160 26170
* 168 6
= 26172 1
+ 273 168
= 26174 1
+ 60 6
+ 69 5
+ 26177 168
= 26178 1
+ 60 5
s 26180
+ 26177 17
s 26182
= 26183 1
+ 25964 1
s 26185
+ 25966 5
s 26187
= 26188 1
+ 25964 193
+ 25966 6
= 26191 25178
refl 26190
law 26193
subst 26192 25964 221 25974 26194
= 1 26191
addS 25964 1
law 26197
subst 26196 26190 26186 26198 26194
subst 26189 26190 26154 26195 26199
= 26183 193
+ 26177 1
+ 2113 5
= 26202 26203
+ 668 1
+ 2082 5
= 26205 26206
all 26207
spec 29 59 2501
spec 26208 1 26209
spec 26204 5 26210
refl 26181
law 26212
subst 26201 26180 26185 26211 26213
subst 26184 26186 26154 26200 26214
addS 60 5
law 26216
subst 26179 26181 26154 26215 26217
= 26174 25182
subst 26219 58 60 2501 24001
subst 26175 26176 26154 26218 26220
mulS 6 1
law 26222
subst 26173 23999 26154 26221 26223
intro 26224
gen 26225
mp 26157 26171 26226
gen 26227
mp 63 26152 26228
intro 26229
* 51 193
= 26231 193
imp 56 26232
all 26233
* 51 0
= 26235 0
ind 56
mul0 51
law 26238
mp 26236 26237 26239
* 51 6
= 26241 1
+ 55 51
+ 238 51
= 26244 1
+ 55 0
s 26246
+ 238 0
s 26248
= 26249 1
s 55
= 239 193
refl 26251
law 26253
subst 26252 55 1 2501 26254
= 26249 193
add0 55
law 26257
refl 26247
law 26259
subst 26256 26246 55 26258 26260
subst 26250 26251 193 26255 26261
addS 55 0
law 26263
subst 26245 26247 193 26262 26264
mulS 51 1
law 26266
subst 26242 26243 193 26265 26267
intro 26268
gen 26269
mp 26234 26240 26270
mp 57 26230 26271
intro 26272
= 5625 1
+ 8873 1
+ 25934 5
= 26276 1
= 26276 13
refl 26275
law 26279
subst 26278 8873 0 25939 26280
subst 26277 2 1 25911 26281
mulS 1 0
law 26283
subst 26274 26275 1 26282 26284
gen 26285
mp 54 26273 26286
intro 26287
* 0 193
= 26289 0
imp 49 26290
all 26291
* 0 0
= 26293 0
ind 49
mul0 0
law 26296
mp 26294 26295 26297
* 0 6
= 26299 1
+ 48 0
+ 5740 0
= 26302 1
add0 48
law 26304
subst 26303 48 0 2501 26305
mulS 0 1
law 26307
subst 26300 26301 0 26306 26308
intro 26309
gen 26310
mp 26292 26298 26311
mp 50 26288 26312
intro 26313
= 113 25
imp 26315 8991
= 128 8
imp 26317 24687
all 26318
spec 40 17 2501
spec 26319 5 26320
spec 26316 1 26321
= 135 1
= 25235 1
spec 14 5 4548
subst 26324 13 8 26325 2501
subst 26323 42 8 26326 25271
mp 36 26322 26327
intro 26328
gen 26329
gen 26330
gen 26331
mp 47 26314 26332
intro 26333
+ 17 193
= 26335 24952
imp 26336 37
imp 38 26337
all 26338
= 4554 4291
imp 26340 104
ind 38
subst 25893 4291 1 4558 2501
subst 2064 4554 1 26343 25194
intro 26344
mp 26341 26342 26345
= 25230 9
inj 25 8
law 26348
+ 112 6
= 26350 1
subst 26351 24952 9 24969 2501
= 1 26350
addS 17 1
law 26354
refl 26335
law 26356
subst 26353 26335 25230 26355 26357
subst 25233 26335 9 26352 26358
mp 26347 26349 26359
mp 36 2501 26360
intro 26361
intro 26362
gen 26363
mp 26339 26346 26364
gen 26365
gen 26366
mp 41 26334 26367
intro 26368
+ 112 18
= 26370 1
+ 4814 5
= 26372 1
+ 5592 1
+ 5594 1
= 26375 20506
spec 5607 17 5608
spec 26376 1 26377
= 26372 13
refl 19
law 26380
subst 26379 18 5592 5670 26381
subst 26373 26374 31 26378 26382
= 1 26372
+ 4814 1
= 26385 20505
spec 12384 5 12385
spec 26386 1 26387
subst 26384 19 20 26388 26381
subst 26371 19 31 26383 26389
gen 26390
gen 26391
gen 26392
mp 35 26369 26393
intro 26394
+ 17 13
+ 135 17
= 1 26397
spec 12384 1 12385
spec 5606 5 26399
refl 26
law 26401
subst 26398 26 26396 26400 26402
= 26370 113
refl 20
law 26405
subst 26404 8 13 20054 26406
subst 26371 26396 26 26403 26407
subst 26373 20 26 26408 26388
gen 26409
gen 26410
gen 26411
mp 30 26395 26412
intro 26413
+ 18 193
+ 17 24952
= 26415 26416
imp 21 26417
all 26418
+ 8 0
+ 5 4291
= 26420 26421
ind 21
+ 18 0
= 26424 1
= 18 25
= 1 4554
refl 4291
law 26428
subst 26427 4291 1 4558 26429
subst 26426 1 4291 26430 10698
add0 8
law 26432
subst 26425 8 26421 26431 26433
mp 26422 26423 26434
+ 4814 6
= 26436 1
s 19
s 26372
= 26439 1
s 20
s 26370
= 26442 1
+ 17 9
+ 112 24964
= 26445 113
refl 26444
law 26447
subst 26446 9 24952 24972 26448
= 1 26445
addS 17 8
law 26451
subst 26450 26444 26441 26452 26448
subst 26443 26444 26416 26449 26453
= 26439 193
refl 26438
law 26456
subst 26455 19 20 2501 26457
subst 26440 26441 26416 26454 26458
addS 18 1
law 26460
subst 26437 26438 26416 26459 26461
intro 26462
gen 26463
mp 26419 26435 26464
gen 26465
gen 26466
mp 24 26414 26467
intro 26468
= 24952 22219
imp 14 26470
all 26471
= 4291 2
ind 14
= 1 15887
refl 2
law 26476
subst 26475 2 1 25911 26477
subst 25891 1 2 26478 4558
mp 26473 26474 26479
s 13
= 1 22222
spec 11 1 2501
spec 10 5 26483
subst 26482 22219 26481 26484 22267
= 24964 193
refl 9
law 26487
subst 26486 8 13 2501 26488
subst 24965 26481 22219 26485 26489
subst 25190 9 22219 26490 24969
intro 26491
gen 26492
mp 26472 26480 26493
gen 26494
mp 16 26469 26495
intro 26496
+ 6 193
s 24952
= 26498 26499
imp 10 26500
all 26501
+ 193 0
= 26503 4553
ind 10
+ 6 0
= 26506 1
subst 25134 1 4291 26430 4570
add0 193
law 26509
subst 26507 193 4553 26508 26510
mp 26504 26505 26511
+ 168 6
= 26513 1
s 7
s 22225
= 26516 1
s 9
s 24964
= 26519 193
refl 26518
law 26521
subst 26520 9 24952 24972 26522
= 26516 193
refl 26515
law 26525
subst 26524 7 9 2501 26526
subst 26517 26518 26499 26523 26527
addS 6 1
law 26529
subst 26514 26515 26499 26528 26530
intro 26531
gen 26532
mp 26502 26512 26533
gen 26534
mp 12 26497 26535
intro 26536
+ 0 193
= 26538 193
imp 3 26539
all 26540
+ 0 0
= 26542 0
ind 3
mp 26543 26544 10761
+ 0 6
= 26546 1
s 2
s 15887
= 26549 193
refl 26548
law 26551
subst 26550 2 1 2501 26552
addS 0 1
law 26554
subst 26547 26548 193 26553 26555
intro 26556
gen 26557
mp 26541 26545 26558
mp 4 26537 26559"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((Nat.succ 0) + n1) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n5) = ((n0 + (Nat.succ 0)) * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n5) = (n0 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n4 + n0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → (((Nat.succ 0) + n1) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n1 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n5) = ((n0 + (Nat.succ 0)) * n1)))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n5) = (n0 * n3)))))) → (n2 = (n4 + n0))))))))))) :=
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
