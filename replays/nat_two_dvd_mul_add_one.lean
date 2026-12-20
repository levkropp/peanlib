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
* 2 3
v n1
+ 5 1
* 5 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
all 12"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 1 1
= 5 221
imp 222 89
all 223
imp 224 89
s 51
* 226 1
= 227 5
imp 228 89
all 229
imp 230 89
imp 225 231
imp 231 225
imp 233 89
imp 232 234
imp 235 89
all 236
imp 178 113
all 238
all 239
+ 51 1
= 241 6
imp 242 89
all 243
imp 244 89
all 245
= 226 0
= 1 5
imp 247 248
= 241 226
imp 250 89
all 251
imp 252 89
= 7 226
imp 254 89
all 255
imp 256 89
+ 227 5
= 258 17
imp 259 89
all 260
imp 261 89
imp 262 89
imp 257 263
imp 264 89
imp 253 265
imp 266 89
imp 249 267
imp 268 89
= 1 51
imp 197 270
imp 269 271
all 272
all 273
= 8 0
imp 275 89
all 276
imp 277 89
imp 278 196
all 279
* 117 1
= 281 17
imp 282 89
all 283
imp 284 89
= 281 18
imp 286 89
all 287
imp 288 89
= 281 5
imp 290 89
all 291
imp 292 89
imp 289 293
imp 285 294
all 295
all 296
all 297
imp 289 285
imp 293 299
all 300
all 301
all 302
+ 17 153
+ 0 281
= 304 305
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
= 70 5
imp 313 89
all 314
imp 315 89
imp 312 316
all 317
all 318
* 132 5
+ 117 320
* 132 1
+ 17 322
= 321 323
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
+ 17 320
+ 117 322
= 331 332
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
imp 330 339
all 340
all 341
all 342
= 241 5
imp 344 89
all 345
imp 346 89
imp 347 202
all 348
s 117
= 7 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 5
= 356 17
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
= 7 117
imp 369 89
all 370
imp 371 89
+ 69 1
= 373 117
imp 374 89
imp 372 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 347 383
all 384
all 385
= 17 0
= 5 0
imp 387 388
= 241 117
imp 390 89
all 391
imp 392 89
= 7 132
imp 394 89
all 395
imp 396 89
* 117 17
+ 398 1
= 399 132
imp 400 89
imp 397 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 393 406
imp 407 89
imp 389 408
imp 409 89
imp 377 410
all 411
all 412
all 413
all 414
imp 388 196
= 241 17
imp 417 89
all 418
imp 419 89
imp 420 380
imp 421 89
imp 416 422
imp 423 89
imp 424 89
all 425
imp 426 89
all 427
all 428
= 7 17
imp 430 89
all 431
imp 432 89
imp 205 433
all 434
all 435
s 132
+ 437 1
v n5
s 439
= 438 440
imp 441 89
all 442
imp 443 89
* 437 5
+ 445 117
= 446 439
* 437 1
+ 448 17
= 449 439
imp 450 209
imp 447 451
imp 444 452
all 453
all 454
all 455
all 456
all 457
all 458
+ 350 1
= 460 439
imp 461 89
all 462
imp 463 89
* 132 117
+ 465 17
= 466 439
imp 467 89
imp 464 468
imp 469 89
= 7 439
imp 471 89
all 472
imp 473 89
+ 320 1
= 475 439
imp 476 89
imp 474 477
imp 478 89
= 117 5
= 17 1
imp 481 89
imp 480 482
imp 483 89
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 1 117
imp 387 493
+ 281 5
= 495 132
imp 496 89
all 497
imp 498 89
imp 499 89
imp 372 500
imp 501 89
imp 393 502
imp 503 89
imp 494 504
imp 505 89
imp 506 377
imp 410 507
imp 393 508
all 509
all 510
all 511
all 512
imp 506 374
imp 410 514
all 515
all 516
all 517
all 518
= 1 17
imp 388 520
+ 70 5
= 522 117
imp 523 89
all 524
imp 525 89
imp 526 89
imp 433 527
imp 528 89
imp 420 529
imp 530 89
imp 521 531
imp 532 89
+ 132 281
= 304 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 533 541
all 542
all 543
all 544
imp 377 506
all 546
all 547
all 548
all 549
imp 533 89
all 551
imp 552 89
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 347 559
all 560
all 561
imp 197 113
imp 316 563
all 564
all 565
+ 17 132
* 439 5
+ 567 568
+ 17 117
* 439 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 316 312
all 599
all 600
+ 117 17
+ 602 322
= 321 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 293
imp 293 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 330 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 330 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 372 109
imp 642 643
imp 330 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 281
= 304 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 241 439
imp 701 89
all 702
imp 703 89
= 174 439
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 520
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 474 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 439 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 387 699
+ 281 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 393 766
imp 767 89
imp 758 768
imp 769 89
imp 506 109
imp 770 771
all 772
all 773
all 774
all 775
= 522 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 433 781
imp 782 89
imp 420 783
imp 784 89
imp 416 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 533 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 388 493
= 522 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 433 818
imp 819 89
imp 420 820
imp 821 89
imp 813 822
imp 823 89
imp 824 520
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 269 196
all 832
imp 225 833
imp 833 225
imp 835 89
imp 834 836
imp 837 89
all 838
imp 225 89
imp 269 270
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
+ 151 568
+ 398 571
= 849 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 588 857
all 858
all 859
all 860
all 861
* 17 132
+ 863 568
* 17 117
+ 865 571
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 588 873
all 874
all 875
all 876
all 877
+ 117 735
+ 17 737
= 879 880
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
* 439 117
+ 888 735
+ 151 737
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 887 897
imp 745 898
all 899
all 900
all 901
all 902
all 903
imp 247 520
= 258 117
imp 906 89
all 907
imp 908 89
imp 909 89
imp 257 910
imp 911 89
imp 253 912
imp 913 89
imp 905 914
imp 915 89
imp 916 270
all 917
= 1 69
imp 247 919
= 258 398
imp 921 89
all 922
imp 923 89
imp 924 89
imp 257 925
imp 926 89
imp 253 927
imp 928 89
imp 920 929
imp 930 89
imp 931 270
all 932
imp 842 933
imp 918 934
all 935
all 936
= 69 221
imp 938 89
all 939
imp 940 89
= 17 221
imp 942 89
all 943
imp 944 89
imp 945 89
imp 946 225
imp 941 947
imp 947 941
imp 949 89
imp 948 950
imp 951 89
all 952
all 953
= 51 221
imp 955 89
all 956
imp 957 89
imp 958 89
* 226 5
+ 117 960
+ 17 227
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 945 225
imp 225 945
imp 971 89
imp 970 972
imp 973 89
imp 969 974
imp 974 969
imp 976 89
imp 975 977
imp 978 89
all 979
all 980
+ 138 568
+ 602 571
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 588
all 991
all 992
all 993
all 994
imp 588 990
all 996
all 997
all 998
all 999
= 18 221
imp 1001 89
all 1002
imp 1003 89
imp 1004 974
imp 974 1004
imp 1006 89
imp 1005 1007
imp 1008 89
all 1009
all 1010
+ 5 51
= 1012 221
imp 1013 89
all 1014
imp 1015 89
imp 1016 840
imp 840 1016
imp 1018 89
imp 1017 1019
imp 1020 89
all 1021
* 5 1012
= 1023 221
imp 1024 89
all 1025
imp 1026 89
all 1027
= 227 1023
imp 1029 89
all 1030
imp 1031 89
imp 1027 1032
imp 1032 1027
imp 1034 89
imp 1033 1035
+ 1 51
* 1 1037
hyp
spec 236 1038 1039
mp 1033 1039 1039
intro 1041
intro 1042
mp 1036 1040 1043
intro 1044
dne 1045
spec 1027 1 1039
mp 1027 1046 1047
gen 1048
intro 1049
imp 1027 1018
imp 1018 1027
imp 1052 89
imp 1051 1053
spec 953 1 1039
spec 952 1037 1055
mp 1052 1039 1039
intro 1057
intro 1058
mp 1054 1056 1059
intro 1060
dne 1061
spec 1021 1 1039
mp 1018 1039 1039
intro 1064
intro 1065
mp 1020 1063 1066
intro 1067
dne 1068
mp 840 1069 1039
intro 1070
mp 1018 1062 1071
gen 1072
mp 1028 1050 1073
intro 1074
imp 225 958
imp 958 225
imp 1077 89
imp 1076 1078
imp 1079 89
imp 1016 1080
imp 1080 1016
imp 1082 89
imp 1081 1083
spec 1010 1 1039
spec 1009 51 1085
mp 1081 1039 1039
intro 1087
intro 1088
mp 1084 1086 1089
intro 1090
dne 1091
mp 1016 1092 1039
mp 1076 1039 1039
intro 1094
intro 1095
mp 1079 1093 1096
intro 1097
dne 1098
mp 225 1099 1039
mp 958 1039 1100
intro 1101
intro 1102
mp 1017 1039 1103
mp 1082 1039 1039
intro 1105
intro 1106
mp 1084 1086 1107
intro 1108
dne 1109
mp 225 1039 1039
intro 1111
dne 1112
intro 1113
mp 1076 1039 1114
mp 958 1039 1039
intro 1116
dne 1117
intro 1118
mp 1077 1115 1119
intro 1120
mp 1080 1110 1121
intro 1122
mp 1018 1104 1123
intro 1124
gen 1125
mp 1022 1075 1126
intro 1127
+ 132 960
= 1129 962
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
= 117 221
imp 1137 89
all 1138
imp 1139 89
imp 1140 225
imp 225 1140
imp 1142 89
imp 1141 1143
imp 1144 89
imp 1136 1145
imp 1145 1136
imp 1147 89
imp 1146 1148
imp 1149 89
spec 980 5 1039
spec 1150 1 1151
mp 975 1039 1039
intro 1153
intro 1154
mp 978 1152 1155
intro 1156
dne 1157
+ 602 960
+ 17 17
+ 1160 227
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
+ 138 960
+ 602 227
= 1169 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
+ 117 227
= 1129 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1177 1185
+ 439 17
+ 1187 960
= 1188 1170
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
+ 439 960
= 1196 1178
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1195 1203
all 1204
all 1186
all 1206
spec 994 226 1039
spec 1207 5 1208
spec 1205 1 1209
spec 1186 1 1210
+ 0 960
= 1212 1161
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
+ 0 227
= 1159 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
+ 132 117
+ 1228 960
= 1229 1220
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
= 1212 962
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
= 1229 962
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1243 1250
imp 1236 1251
+ 439 132
+ 1253 960
= 1254 1178
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
= 1254 962
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 969 1268
imp 1261 1269
all 1270
imp 969 1136
imp 1185 1272
all 1273
all 1274
spec 669 226 1039
spec 1275 8 1276
spec 1271 0 1277
spec 1252 221 1278
= 227 18
imp 1280 89
all 1281
imp 1282 89
+ 17 960
= 1284 1220
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 231 1291
spec 600 226 1039
spec 1292 8 1293
imp 1004 1283
imp 1283 1004
imp 1296 89
imp 1295 1297
spec 236 8 1039
mp 1295 1039 1039
intro 1300
intro 1301
mp 1298 1299 1302
intro 1303
dne 1304
mp 1004 1305 1039
mp 1283 1294 1306
mp 1227 1279 1307
+ 1160 960
= 1309 1220
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
+ 117 117
+ 1317 960
= 1318 962
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
+ 1317 227
= 1284 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1325 1333
= 1284 1178
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 969 1341
all 1342
spec 342 226 1039
spec 1343 221 1344
spec 1334 0 1345
+ 5 5
= 227 1347
imp 1348 89
all 1349
imp 1350 89
spec 1292 221 1293
= 1347 221
imp 1353 89
all 1354
imp 1355 89
imp 1356 1351
imp 1351 1356
imp 1358 89
imp 1357 1359
spec 236 221 1039
mp 1357 1039 1039
intro 1362
intro 1363
mp 1360 1361 1364
intro 1365
dne 1366
= 221 221
spec 1354 1 1039
refl 221
law 1370
mp 1368 1369 1371
intro 1372
mp 1356 1367 1373
mp 1351 1352 1374
mp 1316 1346 1375
mp 1219 1308 1376
mp 1168 1211 1377
mp 969 1158 1378
intro 1379
mp 1005 1039 1380
mp 1296 1039 1039
intro 1382
intro 1383
mp 1298 1299 1384
intro 1385
dne 1386
imp 1291 231
spec 318 226 1039
spec 1388 8 1389
= 1229 1326
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1325 1250
imp 1397 1398
spec 1271 221 1277
spec 1399 0 1400
imp 1185 1177
imp 1203 1195
all 1403
all 1402
all 1405
spec 999 226 1039
spec 1406 5 1407
spec 1404 1 1408
spec 1402 1 1409
mp 976 1039 1039
intro 1411
intro 1412
mp 978 1152 1413
intro 1414
dne 1415
mp 974 1416 1039
mp 969 1410 1417
mp 1168 1401 1418
mp 1316 1419 1375
mp 1227 1390 1420
mp 1283 1387 1421
intro 1422
mp 1006 1381 1423
intro 1424
gen 1425
gen 1426
mp 1011 1128 1427
intro 1428
+ 439 117
+ 1430 735
+ 1228 737
= 1431 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
+ 734 132
v n7
* 1441 5
+ 1440 1442
* 1441 1
+ 1253 1444
= 1443 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 734 17
+ 1430 1453
= 1454 1432
imp 1455 89
all 1456
imp 1457 89
spec 1450 5 1039
spec 1456 1 1039
= 1454 1
+ 580 17
+ 439 1453
+ 1463 117
= 1464 1
+ 581 17
+ 132 735
+ 1467 117
= 1468 1
* 1 439
+ 1470 570
+ 1228 735
= 1 1472
= 1472 1
+ 570 1470
+ 117 132
* 5 734
+ 1476 1477
= 1478 1
+ 1470 117
+ 17 1480
+ 1477 1
+ 117 1482
+ 1477 118
= 1483 1484
+ 132 8
+ 5 133
= 1486 1487
all 1488
spec 34 17 1039
spec 1489 1470 1490
spec 1485 117 1491
+ 117 1470
+ 17 1493
+ 132 1477
+ 117 1495
= 1496 118
+ 1 132
= 133 1498
spec 15 117 1039
spec 1499 1470 1500
refl 1494
law 1502
subst 1497 1493 1480 1501 1503
+ 1476 1
+ 117 133
= 1505 1506
+ 132 5
+ 1508 1
= 1509 1486
all 1510
spec 23 17 1039
spec 1511 117 1512
spec 1507 1470 1513
subst 1479 1494 1481 1504 1514
subst 1479 1481 1471 1492 1515
+ 1476 735
= 1517 1505
* 1 734
= 737 1519
spec 66 439 1039
spec 1520 1 1521
refl 572
law 1523
subst 1518 571 1470 1522 1524
+ 1 735
= 1472 1526
spec 1499 17 1500
refl 983
law 1529
subst 1527 602 570 1528 1530
subst 1474 572 1475 1525 1531
subst 1474 1475 1471 1516 1532
subst 1473 983 1471 1533 1530
+ 1480 17
+ 1477 132
+ 1536 117
= 1537 1
+ 1470 602
+ 1477 1228
= 1540 1482
refl 1539
law 1542
subst 1541 602 570 1528 1543
+ 1536 1
+ 1477 133
= 1545 1546
* 17 1441
+ 1548 5
+ 1549 1
+ 1548 8
= 1550 1551
all 1552
spec 23 1470 1039
spec 1553 117 1554
spec 1547 17 1555
subst 1538 1539 1471 1544 1556
+ 1 117
= 1468 1558
= 1467 1
= 1467 133
refl 581
law 1562
subst 1561 571 1470 1522 1563
subst 1560 1493 1480 1501 1564
refl 1466
law 1566
subst 1559 581 1480 1565 1567
subst 1469 1535 1471 1557 1568
subst 1469 1471 983 1534 1569
= 1464 1558
refl 1462
law 1572
subst 1571 580 581 1039 1573
subst 1465 1466 983 1570 1574
* 5 439
+ 1576 567
= 1 1464
+ 1576 132
+ 1579 17
* 17 734
+ 1581 439
+ 1582 117
= 1583 1
+ 1576 138
+ 1581 1430
+ 1581 1
= 1586 1587
+ 439 1
+ 1 439
= 1589 1590
spec 15 132 1039
spec 1591 17 1592
refl 1585
law 1594
subst 1588 138 567 1593 1595
+ 1582 1
+ 1581 1589
= 1597 1598
* 117 1441
+ 1600 5
+ 1601 1
+ 1600 8
= 1602 1603
all 1604
spec 23 1576 1039
spec 1605 132 1606
spec 1599 17 1607
subst 1584 1585 1577 1596 1608
= 1463 1
+ 132 1576
spec 1591 1576 1592
= 1463 1589
spec 1520 5 1521
refl 580
law 1615
subst 1613 568 1576 1614 1616
subst 1610 1611 1579 1612 1617
subst 1571 580 1579 1618 1573
subst 1465 1580 1577 1609 1619
subst 1578 1462 1577 1620 1573
+ 567 1576
+ 117 439
+ 1623 1581
= 1624 1
+ 17 1579
+ 117 1587
+ 1581 118
= 1627 1628
spec 1489 1576 1490
spec 1629 132 1630
+ 17 1611
+ 439 1581
+ 117 1633
= 1634 118
refl 1632
law 1636
subst 1635 1611 1579 1612 1637
+ 1623 1
+ 117 1589
= 1639 1640
spec 1511 132 1512
spec 1641 1576 1642
subst 1625 1632 1626 1638 1643
subst 1625 1626 1577 1631 1644
+ 1623 1453
= 1646 1639
refl 569
law 1648
subst 1647 568 1576 1614 1649
+ 1 1453
= 1454 1651
refl 982
law 1653
subst 1652 138 567 1593 1654
subst 1461 569 1622 1650 1655
subst 1461 1622 1577 1645 1656
subst 1461 1577 1462 1621 1657
subst 1461 1462 983 1575 1658
mp 984 1460 1659
intro 1660
mp 1458 1459 1661
intro 1662
mp 1452 1039 1663
intro 1664
gen 1665
mp 584 1039 1666
intro 1667
dne 1668
mp 1439 1039 1669
intro 1670
gen 1671
mp 587 1039 1672
intro 1673
dne 1674
intro 1675
gen 1676
gen 1677
gen 1678
gen 1679
mp 1000 1429 1680
intro 1681
+ 734 1442
+ 439 1444
= 1683 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 1463 738
imp 1692 89
all 1693
imp 1694 89
spec 1689 5 1039
spec 1693 1 1039
+ 17 580
+ 17 581
= 1698 1699
+ 1 1463
+ 1 1467
= 1701 1702
= 1463 1467
imp 1703 1704
* 1441 117
+ 734 1706
+ 1 1707
= 1708 13
= 1707 5
imp 1709 1710
all 1711
spec 46 580 1039
spec 1712 581 1713
spec 1705 17 1714
+ 117 1463
= 1716 1
+ 117 1467
= 1 1718
= 1718 1
= 1718 118
refl 1699
law 1722
subst 1721 581 1480 1565 1723
subst 1720 1481 1471 1492 1724
subst 1719 1699 1471 1725 1723
subst 1474 1471 1699 1726 1533
subst 1461 983 1699 1727 1039
= 1 1454
subst 1729 982 1577 1657 1654
= 1716 118
refl 1698
law 1732
subst 1731 580 1579 1618 1733
subst 1717 1626 1577 1631 1734
subst 1717 1577 982 1730 1735
subst 1717 982 1699 1728 1736
mp 1700 1715 1737
mp 582 1697 1738
intro 1739
mp 1695 1696 1740
intro 1741
mp 1691 1039 1742
intro 1743
gen 1744
mp 986 1039 1745
intro 1746
dne 1747
mp 745 1039 1748
intro 1749
gen 1750
mp 989 1039 1751
intro 1752
dne 1753
intro 1754
gen 1755
gen 1756
gen 1757
gen 1758
mp 995 1682 1759
intro 1760
spec 236 1 1039
mp 233 1039 1039
intro 1763
intro 1764
mp 235 1762 1765
intro 1766
dne 1767
spec 1388 1 1389
= 961 1220
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
+ 132 227
= 961 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1136 969
imp 1784 1785
spec 1275 1 1276
spec 1274 5 1787
spec 1786 0 1788
= 1284 1777
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1136 1796
spec 1343 5 1344
spec 1797 1 1798
mp 969 1799 1039
mp 1341 1789 1800
= 227 17
imp 1802 89
all 1803
imp 1804 89
spec 1292 5 1293
imp 945 1805
imp 1805 945
imp 1808 89
imp 1807 1809
spec 236 5 1039
mp 1807 1039 1039
intro 1812
intro 1813
mp 1810 1811 1814
intro 1815
dne 1816
mp 945 1817 1039
mp 1805 1806 1818
mp 1776 1801 1819
mp 1291 1769 1820
mp 231 1768 1821
intro 1822
mp 970 1039 1823
mp 1808 1039 1039
intro 1825
intro 1826
mp 1810 1811 1827
intro 1828
dne 1829
spec 1388 5 1389
= 1196 962
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 969 1838
imp 1203 1839
all 1840
spec 1275 5 1276
spec 1841 1 1842
spec 1273 0 1843
spec 1343 1 1344
spec 1342 5 1845
mp 1341 1846 1800
mp 969 1844 1847
spec 1292 1 1293
mp 232 1039 1039
intro 1850
intro 1851
mp 235 1762 1852
intro 1853
dne 1854
mp 225 1855 1039
mp 231 1849 1856
mp 1291 1848 1857
mp 1776 1831 1858
mp 1805 1830 1859
intro 1860
mp 971 1824 1861
intro 1862
intro 1863
mp 975 1039 1864
+ 51 960
= 1866 962
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
+ 51 227
= 961 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
= 1129 1874
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1873 1136
imp 1888 1889
spec 1841 51 1842
spec 1890 1 1891
imp 916 89
all 1893
imp 824 89
all 1895
imp 1896 89
spec 554 5 1039
spec 1897 226 1898
imp 247 493
= 258 132
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 257 1905
imp 1906 89
imp 253 1907
imp 1908 89
imp 1900 1909
imp 1910 89
imp 1911 270
imp 1140 89
all 1912
imp 1913 1914
imp 1914 1913
imp 1916 89
imp 1915 1917
spec 847 17 1039
mp 1915 1039 1039
intro 1920
intro 1921
mp 1918 1919 1922
intro 1923
dne 1924
mp 1913 1925 1039
spec 1912 1 1926
mp 916 1927 1039
spec 1342 17 1845
+ 439 227
= 1284 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1911 1937
= 1 132
imp 388 1939
= 522 439
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 433 1945
imp 1946 89
imp 420 1947
imp 1948 89
imp 1940 1949
imp 1950 89
+ 734 281
= 304 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1951 1959
all 1960
spec 544 17 1039
spec 1961 226 1962
spec 1938 1 1963
mp 916 1964 1039
mp 1796 1929 1965
subst 1838 1 51 1928 1966
mp 1888 1039 1967
intro 1968
gen 1969
mp 1894 1899 1970
intro 1971
dne 1972
mp 1881 1892 1973
= 1284 1874
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
spec 1342 51 1845
imp 269 89
all 1983
spec 554 1 1039
spec 553 226 1985
imp 946 918
imp 918 946
imp 1988 89
imp 1987 1989
spec 847 5 1039
mp 1987 1039 1039
intro 1992
intro 1993
mp 1990 1991 1994
intro 1995
dne 1996
imp 1140 945
imp 945 1140
imp 1999 89
imp 1998 2000
mp 1999 1039 1039
intro 2002
intro 2003
mp 2001 1039 2004
intro 2005
dne 2006
mp 945 2007 1039
mp 1140 1039 2008
intro 2009
mp 946 1997 2010
spec 917 1 2011
mp 269 2012 1039
imp 916 1796
+ 439 281
= 304 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 824 2022
all 2023
spec 544 5 1039
spec 2024 226 2025
spec 2014 1 2026
mp 269 2027 1039
mp 1341 1846 2028
subst 1136 1 51 2013 2029
mp 1881 1039 2030
intro 2031
gen 2032
mp 1984 1986 2033
intro 2034
dne 2035
mp 1981 1982 2036
mp 1873 1974 2037
mp 969 1039 2038
intro 2039
= 1129 1220
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 1243 1136
imp 2047 2048
spec 1841 0 1842
spec 2049 1 2050
mp 1776 2051 1819
spec 1342 0 1845
mp 970 1039 1039
intro 2054
intro 2055
mp 973 1039 2056
intro 2057
dne 2058
mp 945 2059 1039
mp 225 1855 2060
mp 231 1849 2061
mp 1291 2053 2062
mp 1243 2052 2063
mp 969 1039 2064
intro 2065
mp 946 2040 2066
intro 2067
dne 2068
intro 2069
mp 976 1865 2070
intro 2071
gen 2072
gen 2073
mp 981 1761 2074
intro 2075
imp 247 270
= 258 51
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 257 2082
imp 2083 89
imp 253 2084
imp 2085 89
imp 2077 2086
imp 2087 89
imp 2088 270
all 2089
imp 959 2090
imp 2090 959
imp 2092 89
imp 2091 2093
spec 847 51 1039
mp 2092 1039 1039
intro 2096
intro 2097
mp 2094 2095 2098
intro 2099
dne 2100
+ 226 1
= 2102 226
imp 2103 89
all 2104
imp 2105 89
= 1866 1874
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
+ 51 69
+ 51 70
= 2114 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 2102 5
imp 2123 89
all 2124
imp 2125 89
imp 388 270
= 522 51
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 433 2132
imp 2133 89
imp 420 2134
imp 2135 89
imp 2127 2136
imp 2137 89
imp 2138 270
all 2139
imp 2126 2140
imp 2122 2141
= 2114 805
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2138 520
all 2150
imp 191 2151
imp 2149 2152
all 2153
spec 830 51 1039
spec 2154 51 2155
spec 2142 226 2156
= 1284 962
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
spec 679 226 1039
spec 2164 51 2165
mp 2113 2157 2166
+ 226 0
= 2168 226
spec 2104 0 1039
= 2168 1
+ 51 51
= 1 226
= 1 2172
= 2172 1
+ 51 0
s 2176
= 2177 198
add0 51
law 2179
refl 2177
law 2181
subst 2178 2176 51 2180 2182
addS 51 0
law 2184
subst 2175 2177 226 2183 2185
refl 2172
law 2187
subst 2174 2172 226 2186 2188
refl 226
law 2190
subst 2173 226 2172 2189 2191
+ 2172 0
add0 2172
law 2194
+ 1 0
= 2168 2196
refl 2168
law 2198
subst 2197 226 2172 2189 2199
subst 2171 2193 2172 2195 2200
subst 2171 2172 226 2192 2201
mp 2169 2170 2202
intro 2203
mp 2106 2167 2204
mp 2090 2101 2205
mp 959 2076 2206
intro 2207
imp 941 89
imp 2209 933
imp 933 2209
imp 2211 89
imp 2210 2212
spec 847 59 1039
mp 2211 1039 1039
intro 2215
intro 2216
mp 2213 2214 2217
intro 2218
dne 2219
= 1 153
imp 247 2221
= 258 151
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 257 2227
imp 2228 89
imp 253 2229
imp 2230 89
imp 2222 2231
imp 2232 89
imp 2233 270
all 2234
imp 842 2235
imp 1914 2236
spec 936 5 1039
spec 2237 1 2238
mp 946 1997 1039
mp 918 2239 2240
spec 847 1 1039
mp 843 1039 1039
intro 2243
intro 2244
mp 846 2242 2245
intro 2246
dne 2247
mp 840 2248 1039
mp 842 2241 2249
mp 933 2220 2250
mp 941 2251 1039
intro 2252
dne 2253
intro 2254
intro 2255
mp 948 1039 2256
= 398 221
imp 2258 89
all 2259
imp 2260 89
= 227 398
imp 2262 89
all 2263
imp 2264 89
imp 2261 2265
imp 2265 2261
imp 2267 89
imp 2266 2268
spec 236 69 1039
mp 2267 1039 1039
intro 2271
intro 2272
mp 2269 2270 2273
intro 2274
dne 2275
* 1 17
* 226 2277
= 2278 69
spec 2263 2277 1039
* 5 117
* 226 2281
= 2282 1
* 17 227
* 117 960
= 2285 281
refl 2284
law 2287
subst 2286 227 5 1039 2288
+ 2277 2277
= 1 2285
= 2285 1
* 17 221
* 117 1347
= 2294 1
+ 70 70
+ 153 153
= 2297 1
+ 2277 70
+ 2281 153
+ 2281 1
= 2300 2301
* 1 117
= 281 2303
spec 66 17 1039
spec 2304 1 2305
refl 2299
law 2307
subst 2302 70 2277 2306 2308
+ 1 153
= 2297 2310
refl 2296
law 2312
subst 2311 70 2277 2306 2313
subst 2298 2299 2290 2309 2314
* 117 8
+ 153 281
= 2316 2317
* 132 8
+ 320 322
= 2319 2320
all 2321
spec 74 17 1039
spec 2322 1 2323
spec 2318 1 2324
subst 2295 2296 2290 2315 2325
= 960 1
* 2172 1
* 2172 5
= 2329 1
+ 55 55
* 51 5
+ 2332 2332
= 2333 1
+ 1 55
+ 5 2332
= 2336 8
spec 56 1 1039
refl 2335
law 2339
subst 2337 55 1 2338 2340
+ 1 2332
= 2333 2342
refl 2331
law 2344
subst 2343 55 1 2338 2345
subst 2334 2335 221 2341 2346
= 2328 2331
+ 51 5
* 2349 1
+ 55 59
= 2350 2351
all 2352
spec 80 51 1039
spec 2353 51 2354
spec 2348 1 2355
subst 2330 2331 221 2347 2356
= 960 64
refl 227
law 2359
subst 2358 226 2172 2189 2360
subst 2327 2328 221 2357 2361
subst 2286 227 221 2362 2288
subst 2292 2293 2290 2326 2363
subst 2291 2284 2290 2364 2288
* 2172 2277
* 2172 2281
= 2367 1
* 51 2277
+ 2369 2369
* 51 2281
+ 2371 2371
= 2372 1
+ 2277 2369
+ 2281 2371
= 2375 2301
spec 56 2277 1039
refl 2374
law 2378
subst 2376 2369 2277 2377 2379
+ 1 2371
= 2372 2381
refl 2370
law 2383
subst 2382 2369 2277 2377 2384
subst 2373 2374 2290 2380 2385
spec 2348 2277 2355
subst 2368 2370 2290 2386 2387
* 1 2281
= 2282 2389
refl 2278
law 2391
subst 2390 226 2172 2189 2392
subst 2283 2366 2290 2388 2393
subst 2283 2290 2284 2365 2394
subst 2283 2284 69 2289 2395
mp 2279 2280 2396
intro 2397
mp 2265 2276 2398
mp 2261 1039 2399
intro 2400
gen 2401
mp 230 1856 2402
intro 2403
dne 2404
intro 2405
mp 946 1039 1039
mp 225 2406 2407
mp 941 1039 2408
intro 2409
* 226 64
= 2411 69
spec 2263 64 1039
* 5 17
* 226 2414
= 2415 1
* 227 5
* 960 17
= 2418 2277
refl 2417
law 2420
subst 2419 227 17 1039 2421
+ 64 64
= 1 2418
= 2418 1
* 221 5
* 1347 1
+ 59 59
= 2427 2428
spec 80 1 1039
spec 79 1 2430
spec 2429 5 2431
subst 2419 227 221 2362 2421
subst 2425 2426 2423 2432 2433
subst 2424 2417 2423 2434 2421
* 2172 64
* 2172 2414
= 2437 1
* 51 64
+ 2439 2439
* 51 2414
+ 2441 2441
= 2442 1
+ 64 2439
+ 2414 2441
+ 2414 1
= 2445 2446
spec 56 64 1039
refl 2444
law 2449
subst 2447 2439 64 2448 2450
+ 1 2441
= 2442 2452
refl 2440
law 2454
subst 2453 2439 64 2448 2455
subst 2443 2444 2423 2451 2456
spec 2348 64 2355
subst 2438 2440 2423 2457 2458
* 1 2414
= 2415 2460
refl 2411
law 2462
subst 2461 226 2172 2189 2463
subst 2416 2436 2423 2459 2464
subst 2416 2423 2417 2435 2465
subst 2416 2417 69 2422 2466
mp 2412 2413 2467
intro 2468
mp 2265 2276 2469
mp 2261 1039 2470
intro 2471
gen 2472
mp 1804 1818 2473
intro 2474
dne 2475
mp 941 1039 2476
intro 2477
mp 946 2410 2478
intro 2479
dne 2480
intro 2481
mp 949 2257 2482
intro 2483
gen 2484
gen 2485
mp 954 2208 2486
intro 2487
+ 398 960
= 2489 1874
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
+ 465 69
= 2497 2115
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
= 1 398
imp 388 2505
= 522 465
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 433 2511
imp 2512 89
imp 420 2513
imp 2514 89
imp 2506 2515
imp 2516 89
imp 2517 270
all 2518
imp 2126 2519
imp 2504 2520
* 439 132
+ 2522 69
= 2523 805
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 1 465
imp 388 2531
= 522 2522
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 433 2537
imp 2538 89
imp 420 2539
imp 2540 89
imp 2532 2541
imp 2542 89
imp 2543 520
all 2544
imp 191 2545
imp 2530 2546
all 2547
spec 830 59 1039
spec 2548 51 2549
spec 2521 226 2550
+ 465 960
= 2552 962
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
* 51 51
spec 56 51 1039
+ 2560 227
= 1284 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
refl 59
law 2570
* 51 17
+ 2572 227
= 2552 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 969 2580
imp 1888 2581
= 1196 1874
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
+ 888 960
= 2590 2573
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 969 2597
imp 2589 2598
all 2599
+ 734 960
= 2601 1777
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
* 734 117
+ 2609 960
+ 151 227
= 2610 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 969 2618
imp 2608 2619
all 2620
all 2621
= 1196 1777
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
= 2590 2611
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 969 2636
imp 2629 2637
all 2638
all 2639
all 2640
spec 903 226 1039
spec 2641 5 2642
spec 2622 51 2643
spec 2600 1 2644
spec 2582 51 2645
spec 1912 1 1039
mp 916 2647 1039
subst 1838 1 51 2648 1966
mp 1888 1039 2649
intro 2650
gen 2651
mp 1894 1899 2652
intro 2653
dne 2654
mp 1881 2646 2655
spec 917 1 1039
mp 269 2657 1039
subst 1136 1 51 2658 2029
mp 1881 1039 2659
intro 2660
gen 2661
mp 1984 1986 2662
intro 2663
dne 2664
mp 1981 2656 2665
subst 2569 59 59 2571 2666
subst 2559 2560 51 2561 2667
mp 2496 2551 2668
mp 2106 2669 2204
intro 2670
intro 2671
gen 2672
gen 2673
mp 937 2488 2674
intro 2675
+ 465 735
= 2677 890
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
+ 465 737
= 889 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 734 132
+ 2693 1442
+ 2522 1444
= 2694 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
+ 2522 1442
+ 17 1444
= 2703 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 2694 2704
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2711 2718
imp 2702 2719
* 1441 439
v n8
* 2722 5
+ 2721 2723
* 2722 1
+ 117 2725
= 2724 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
+ 117 2723
+ 17 2725
= 2734 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
= 2724 2735
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2742 2749
imp 2733 2750
all 2751
v n9
* 2753 5
+ 132 2754
* 2753 1
+ 117 2756
= 2755 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
+ 117 2754
+ 17 2756
= 2765 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
= 2755 2766
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2773 2780
imp 2764 2781
all 2782
all 2783
spec 669 132 1039
spec 2784 153 2785
spec 2752 69 2786
spec 2720 70 2787
+ 1453 1442
* 439 17
+ 2790 1444
= 2789 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1691 2798
+ 1441 2723
= 2800 2726
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
* 1441 17
+ 2808 2723
+ 398 2725
= 2809 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2807 2817
all 2818
+ 151 2754
+ 398 2756
= 2820 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2764 2828
all 2829
all 2830
spec 861 132 1039
spec 2831 117 2832
spec 2819 17 2833
spec 2799 5 2834
mp 745 2835 1039
mp 2692 2788 2836
+ 132 1442
+ 117 1444
= 2838 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
+ 863 1442
+ 865 1444
= 2847 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2846 2855
+ 439 2723
= 2857 2726
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
* 17 439
+ 2865 2723
+ 865 2725
= 2866 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2864 2874
all 2875
+ 863 2754
+ 865 2756
= 2877 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2764 2885
all 2886
all 2887
spec 877 132 1039
spec 2888 5 2889
spec 2876 1 2890
spec 2856 17 2891
mp 887 2892 1039
mp 2684 2837 2893
intro 2894
intro 2895
gen 2896
gen 2897
gen 2898
gen 2899
gen 2900
mp 904 2676 2901
intro 2902
* 117 439
+ 2904 735
* 117 132
+ 2906 737
= 2905 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
* 132 734
+ 2915 1442
* 132 439
+ 2917 1444
= 2916 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 734 398
+ 2904 2926
= 2927 2907
imp 2928 89
all 2929
imp 2930 89
spec 2923 69 1039
* 439 69
+ 863 2933
* 439 70
+ 865 2935
= 2934 2936
spec 2929 70 1039
= 2927 1
* 17 580
* 117 1463
= 2941 1
* 17 581
* 117 1467
= 2944 1
* 1 2865
+ 2946 865
* 734 153
+ 2906 2948
= 1 2949
= 2949 1
+ 865 2946
+ 2906 1
+ 1 2906
= 2953 2954
spec 15 865 1039
spec 2955 2946 2956
= 2949 2953
= 2948 1
* 439 2277
* 734 2281
= 2961 1
* 1 2790
* 5 2609
= 2964 59
spec 1520 17 1521
refl 2963
law 2967
subst 2965 2790 2865 2966 2968
* 1470 17
* 1477 1
* 5 737
= 2971 2972
spec 86 1 1039
spec 85 439 2974
spec 2973 17 2975
* 571 17
* 735 117
= 2978 2303
refl 2977
law 2980
subst 2979 571 1470 1522 2981
= 1 2978
* 735 1
* 734 59
= 2984 2985
* 1442 1
* 1441 59
= 2987 2988
all 2989
spec 86 439 1039
spec 2990 1 2991
spec 2986 17 2992
subst 2983 2977 2960 2993 2981
subst 2962 2977 2970 2982 2994
subst 2962 2970 2963 2976 2995
subst 2962 2963 2946 2969 2996
= 2948 737
refl 2935
law 2999
subst 2998 70 2277 2306 3000
subst 2959 2960 2946 2997 3001
refl 2936
law 3003
subst 2958 2935 2946 3002 3004
subst 2951 2952 2947 2957 3005
subst 2950 2936 2947 3006 3004
* 17 1480
* 117 1536
= 3009 1
* 17 1470
+ 3011 865
* 117 1477
+ 3013 2906
= 3014 2954
= 3013 1
* 2277 439
* 2281 1
* 5 281
= 3018 3019
spec 85 17 2974
spec 3020 439 3021
* 70 439
* 153 734
= 3024 1519
refl 3023
law 3026
subst 3025 70 2277 2306 3027
= 1 3024
* 153 1
* 117 59
= 3030 3031
* 320 1
* 132 59
= 3033 3034
all 3035
spec 86 17 1039
spec 3036 1 3037
spec 3032 439 3038
subst 3029 3023 3011 3039 3027
subst 3016 3023 3017 3028 3040
subst 3016 3017 2946 3022 3041
refl 3012
law 3043
subst 3015 3011 2946 3042 3044
* 117 1482
+ 3013 281
= 3046 3047
spec 2322 1470 2323
spec 3048 117 3049
subst 3010 3012 2947 3045 3050
= 2944 281
refl 2943
law 3053
subst 3052 581 1480 1565 3054
subst 2945 3008 2947 3051 3055
subst 2945 2947 2936 3007 3056
= 2941 281
refl 2940
law 3059
subst 3058 580 581 1039 3060
subst 2942 2943 2936 3057 3061
* 5 2865
+ 3063 863
= 1 2941
* 17 1579
* 117 1582
= 3067 1
* 17 1576
+ 3069 863
* 117 1581
+ 3071 2904
+ 1 2904
= 3072 3073
= 3071 1
* 2414 439
* 865 1
* 17 281
= 3077 3078
all 3032
spec 86 5 1039
spec 3080 17 3081
spec 3079 439 3082
* 69 439
* 398 734
= 3085 1519
spec 2304 5 2305
refl 3084
law 3088
subst 3086 69 2414 3087 3089
= 1 3085
* 398 1
* 117 70
= 3092 3093
spec 3036 5 3037
spec 3094 439 3095
subst 3091 3084 3069 3096 3089
subst 3075 3084 3076 3090 3097
subst 3075 3076 3063 3083 3098
refl 3070
law 3100
subst 3074 3069 3063 3099 3101
* 117 1587
+ 3071 281
= 3103 3104
spec 2322 1576 2323
spec 3105 132 3106
subst 3068 3070 3064 3102 3107
subst 3058 580 1579 1618 3060
subst 2942 3066 3064 3108 3109
subst 3065 2940 3064 3110 3060
+ 863 3063
+ 2904 1
= 3113 3073
spec 15 863 1039
spec 3114 3063 3115
= 2927 3113
= 2926 1
* 439 2414
* 734 865
= 3120 1
* 5 2790
* 17 2609
= 3123 70
refl 3122
law 3125
subst 3124 2790 2865 2966 3126
* 1576 17
* 1581 1
* 17 737
= 3129 3130
spec 3080 439 3081
spec 3131 17 3132
* 568 17
* 1453 117
= 3135 2303
refl 3134
law 3137
subst 3136 568 1576 1614 3138
= 1 3135
* 1453 1
* 734 70
= 3141 3142
spec 2990 5 2991
spec 3143 17 3144
subst 3140 3134 3119 3145 3138
subst 3121 3134 3128 3139 3146
subst 3121 3128 3122 3133 3147
subst 3121 3122 3063 3127 3148
= 2926 737
refl 2933
law 3151
subst 3150 69 2414 3087 3152
subst 3118 3119 3063 3149 3153
refl 2934
law 3155
subst 3117 2933 3063 3154 3156
subst 2939 3112 3064 3116 3157
subst 2939 3064 2940 3111 3158
subst 2939 2940 2936 3062 3159
mp 2937 2938 3160
intro 3161
mp 2931 2932 3162
intro 3163
mp 2925 1039 3164
intro 3165
gen 3166
mp 584 1039 3167
intro 3168
dne 3169
mp 2914 1039 3170
intro 3171
gen 3172
mp 587 1039 3173
intro 3174
dne 3175
intro 3176
gen 3177
gen 3178
gen 3179
gen 3180
mp 878 2903 3181
intro 3182
+ 888 2926
= 3184 2685
imp 3185 89
all 3186
imp 3187 89
spec 2700 69 1039
+ 151 2933
+ 398 2935
= 3190 3191
spec 3186 70 1039
= 3184 1
* 580 17
* 1463 117
= 3196 1
* 581 17
* 1467 117
= 3199 1
+ 465 2948
= 1 3201
= 3201 1
+ 1 2948
= 3201 3204
* 1 132
= 322 3206
spec 66 117 1039
spec 3207 17 3208
refl 3191
law 3210
subst 3205 398 865 3209 3211
subst 3203 2936 2952 3005 3212
subst 3203 2952 2947 2957 3213
subst 3202 3191 2947 3214 3211
* 1480 17
* 1536 117
= 3217 1
+ 2970 398
* 1477 117
+ 3220 465
= 3221 1
+ 2946 398
* 117 734
* 5 3224
+ 3225 465
+ 3225 1
= 3226 3227
refl 3223
law 3229
subst 3228 398 865 3209 3230
+ 1 465
= 3221 3232
= 3220 1
subst 3234 2963 2946 2969 2976
refl 3219
law 3236
subst 3233 2970 2946 3235 3237
subst 3222 3223 2947 3231 3238
* 1536 1
+ 2971 322
= 3240 3241
* 1549 1
* 1548 1
+ 3244 59
= 3243 3245
all 3246
spec 80 1470 1039
spec 3247 117 3248
spec 3242 17 3249
subst 3218 3219 2947 3239 3250
= 3199 2303
refl 3198
law 3253
subst 3252 581 1480 1565 3254
subst 3200 3216 2947 3251 3255
subst 3200 2947 3191 3215 3256
= 3196 2303
refl 3195
law 3259
subst 3258 580 581 1039 3260
subst 3197 3198 3191 3257 3261
= 1 3196
* 1579 17
* 1582 117
= 3265 1
+ 3128 151
* 1581 117
+ 3268 888
= 3269 1
+ 3063 151
* 17 3224
+ 3272 888
+ 3272 1
= 3273 3274
= 571 1470
spec 66 132 1039
spec 3276 17 3277
refl 3271
law 3279
subst 3275 151 863 3278 3280
+ 1 888
= 3269 3282
= 3268 1
subst 3284 3122 3063 3127 3133
refl 3267
law 3286
subst 3283 3128 3063 3285 3287
subst 3270 3271 3064 3281 3288
* 1582 1
+ 3129 571
= 3290 3291
* 1601 1
* 1600 1
+ 3294 59
= 3293 3295
all 3296
spec 80 1576 1039
spec 3297 132 3298
spec 3292 17 3299
subst 3266 3267 3064 3289 3300
subst 3258 580 1579 1618 3260
subst 3197 3264 3064 3301 3302
subst 3263 3195 3064 3303 3260
+ 1 2926
= 3184 3305
refl 3190
law 3307
subst 3306 151 863 3278 3308
subst 3194 2934 3112 3157 3309
subst 3194 3112 3064 3116 3310
subst 3194 3064 3195 3304 3311
subst 3194 3195 3191 3262 3312
mp 3192 3193 3313
intro 3314
mp 3188 3189 3315
intro 3316
mp 2702 1039 3317
intro 3318
gen 3319
mp 584 1039 3320
intro 3321
dne 3322
mp 2692 1039 3323
intro 3324
gen 3325
mp 587 1039 3326
intro 3327
dne 3328
intro 3329
gen 3330
gen 3331
gen 3332
gen 3333
mp 862 3183 3334
intro 3335
imp 916 271
spec 273 5 1039
spec 3337 1 3338
mp 269 3339 1039
imp 196 1805
imp 1805 196
imp 3342 89
imp 3341 3343
= 227 117
imp 3345 89
all 3346
imp 3347 89
imp 196 3348
imp 3348 196
imp 3350 89
imp 3349 3351
imp 3352 89
imp 916 3353
= 70 132
imp 3355 89
all 3356
imp 3357 89
imp 196 3358
imp 3358 196
imp 3360 89
imp 3359 3361
imp 3362 89
imp 824 3363
all 3364
spec 802 5 1039
spec 3365 226 3366
spec 3354 1 3367
mp 269 3368 1039
mp 3341 1039 1039
intro 3370
intro 3371
mp 3344 3369 3372
intro 3373
dne 3374
mp 196 3375 1039
mp 1805 1830 3376
mp 945 1039 3377
intro 3378
mp 197 3340 3379
intro 3380
gen 3381
intro 3382
mp 843 1039 3383
= 0 51
= 241 51
imp 3386 89
all 3387
imp 3388 89
= 0 1
imp 3390 89
imp 347 3391
spec 194 0 1039
spec 3392 51 3393
spec 245 0 1039
mp 3389 3394 3395
imp 916 196
all 3397
imp 945 3398
imp 3398 945
imp 3400 89
imp 3399 3401
spec 838 5 1039
mp 3399 1039 1039
intro 3404
intro 3405
mp 3402 3403 3406
intro 3407
dne 3408
mp 945 3409 1039
spec 3397 1 3410
mp 269 3411 1039
refl 1
law 3413
subst 248 1 0 3412 3414
subst 3390 1 51 2658 3415
mp 3385 3396 3416
mp 89 1039 3417
intro 3418
gen 3419
mp 1984 1986 3420
intro 3421
dne 3422
intro 3423
intro 3424
mp 844 3384 3425
intro 3426
gen 3427
mp 848 3336 3428
intro 3429
+ 117 69
+ 0 70
= 3431 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 533 196
all 3440
imp 347 3441
imp 3439 3442
spec 830 1 1039
spec 829 0 3444
spec 3443 226 3445
mp 1291 3446 1857
= 2172 226
spec 251 51 1039
mp 3448 3449 2192
intro 3450
mp 253 3447 3451
intro 3452
mp 834 1039 3453
spec 3397 1 1039
mp 269 3455 1039
subst 1136 1 0 3456 2029
mp 1776 1039 3457
intro 3458
gen 3459
mp 1984 1986 3460
intro 3461
dne 3462
mp 1291 1769 3463
mp 231 1768 3464
intro 3465
mp 835 3454 3466
intro 3467
gen 3468
mp 839 3430 3469
intro 3470
= 460 17
imp 3472 89
all 3473
imp 3474 89
= 174 132
imp 3476 89
all 3477
imp 3478 89
imp 397 109
imp 3479 3480
imp 657 3481
all 3482
spec 647 5 1039
spec 3483 1 3484
spec 645 17 3485
+ 439 153
= 3487 534
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
+ 734 322
= 321 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
+ 734 320
= 3503 323
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 330
imp 3502 3511
+ 117 737
= 1467 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
= 1467 880
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 887 3527
imp 3520 3528
all 3529
all 3530
spec 669 5 1039
spec 3531 1 3532
spec 667 117 3533
spec 3512 17 3534
imp 387 1939
= 495 439
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 372 3541
imp 3542 89
imp 393 3543
imp 3544 89
imp 3536 3545
imp 3546 89
= 331 3495
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3547 3554
= 1 439
imp 388 3556
= 522 734
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 433 3562
imp 3563 89
imp 420 3564
imp 3565 89
imp 3557 3566
imp 3567 89
+ 1441 281
= 304 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3568 3576
all 3577
spec 544 117 1039
spec 3578 5 3579
spec 3555 1 3580
mp 824 3581 1039
mp 2022 3535 3582
mp 3494 3583 1039
mp 541 3486 3584
mp 821 1039 1039
intro 3586
intro 3587
mp 823 1039 3588
intro 3589
dne 3590
= 241 350
imp 3592 89
all 3593
imp 3594 89
= 241 437
imp 3596 89
all 3597
imp 3598 89
= 438 5
imp 3600 89
all 3601
imp 3602 89
imp 3603 347
imp 3599 3604
imp 113 347
imp 420 3606
all 3607
spec 130 51 1039
spec 3608 173 3609
spec 3605 5 3610
= 2 117
imp 3612 89
all 3613
imp 3614 89
imp 102 245
spec 180 0 1039
spec 3616 17 3617
spec 102 17 1039
mp 3615 3618 3619
mp 3595 3611 3620
mp 3475 3621 1039
mp 420 3591 3622
mp 433 1039 1039
intro 3624
intro 3625
mp 819 3623 3626
intro 3627
dne 3628
mp 433 3585 3629
mp 3475 3630 1039
intro 3631
gen 3632
intro 3633
intro 3634
gen 3635
gen 3636
gen 3637
mp 831 3471 3638
intro 3639
+ 132 153
= 3641 305
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
+ 0 322
= 331 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 293
spec 318 5 1039
spec 3657 17 3658
+ 439 320
= 3660 323
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
+ 17 568
= 3668 581
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 657 3675
all 3676
spec 342 5 1039
spec 3677 1 3678
spec 340 17 3679
+ 439 322
= 331 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 506 3688
spec 1961 5 1962
spec 3689 1 3690
mp 533 3691 1039
mp 541 3680 3692
subst 3667 1 0 1039 3693
mp 3648 3659 3694
intro 3695
mp 795 1039 3696
imp 387 196
= 495 0
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 372 3703
imp 3704 89
imp 393 3705
imp 3706 89
imp 3698 3707
imp 3708 89
imp 3709 89
all 3710
imp 787 89
all 3712
imp 3713 89
spec 554 0 1039
spec 3714 5 3715
= 117 0
imp 3717 196
= 241 132
imp 3719 89
all 3720
imp 3721 89
+ 322 5
= 3723 0
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 397 3728
imp 3729 89
imp 3722 3730
imp 3731 89
imp 3718 3732
imp 3733 89
imp 3734 196
spec 789 17 1039
spec 3735 1 3736
mp 3709 3737 1039
= 3660 3649
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 109
imp 109 3745
imp 3747 89
imp 3746 3748
= 17 132
imp 3717 3750
= 460 132
imp 3752 89
all 3753
imp 3754 89
+ 322 117
= 3756 439
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3722 3763
imp 3764 89
imp 3751 3765
imp 3766 89
+ 734 568
+ 0 571
= 3768 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 481
imp 481 3776
imp 3778 89
imp 3777 3779
imp 3780 89
imp 3734 3781
imp 3767 3782
= 5 439
imp 698 3784
= 709 734
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 708 3790
imp 3791 89
imp 704 3792
imp 3793 89
imp 3785 3794
imp 3795 89
imp 698 196
= 722 0
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 474 3802
imp 3803 89
imp 704 3804
imp 3805 89
imp 3797 3806
imp 3807 89
+ 1441 735
+ 0 737
= 3809 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 109
imp 109 3817
imp 3819 89
imp 3818 3820
imp 3821 89
imp 3808 3822
imp 3796 3823
all 3824
= 439 0
= 5 734
imp 3826 3827
= 241 734
imp 3829 89
all 3830
imp 3831 89
= 174 734
imp 3833 89
all 3834
imp 3835 89
+ 737 17
= 3837 1441
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3832 3844
imp 3845 89
imp 3828 3846
imp 3847 89
imp 3826 520
= 7 734
imp 3850 89
all 3851
imp 3852 89
+ 737 5
= 3854 117
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3832 3861
imp 3862 89
imp 3849 3863
imp 3864 89
+ 2722 1442
+ 132 1444
= 3866 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 109
imp 109 3874
imp 3876 89
imp 3875 3877
imp 3878 89
imp 3865 3879
imp 3848 3880
all 3881
all 3882
= 734 0
imp 3884 699
= 241 1441
imp 3886 89
all 3887
imp 3888 89
= 174 1441
imp 3890 89
all 3891
imp 3892 89
+ 1444 17
= 3894 132
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3889 3901
imp 3902 89
imp 3885 3903
imp 3904 89
imp 3884 520
= 7 1441
imp 3907 89
all 3908
imp 3909 89
+ 1444 5
= 3911 117
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3889 3918
imp 3919 89
imp 3906 3920
imp 3921 89
+ 132 2725
= 2857 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 109
imp 109 3930
imp 3932 89
imp 3931 3933
imp 3934 89
imp 3922 3935
imp 3905 3936
all 3937
all 3938
all 3939
spec 756 17 1039
spec 3940 117 3941
spec 3883 0 3942
spec 3825 5 3943
spec 3783 1 3944
mp 770 3945 1039
mp 3709 3946 1039
mp 3746 1039 1039
intro 3948
intro 3949
mp 3749 3947 3950
intro 3951
dne 3952
= 281 132
imp 3954 89
all 3955
imp 3956 89
= 322 5
imp 3958 89
all 3959
imp 3960 89
= 3668 3769
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3961 3968
spec 600 17 1039
spec 3969 117 3970
mp 3957 3971 1039
mp 3745 3953 3972
subst 481 1 0 3738 3973
mp 388 1039 3974
intro 3975
gen 3976
mp 3711 3716 3977
intro 3978
dne 3979
intro 3980
mp 796 3697 3981
intro 3982
intro 3983
gen 3984
gen 3985
gen 3986
mp 803 3640 3987
intro 3988
= 0 0
imp 388 3990
+ 70 0
= 3992 0
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 420 3997
imp 3998 89
imp 420 3999
imp 4000 89
imp 3991 4001
imp 4002 89
= 759 0
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 642 4008
imp 4009 89
imp 393 4010
imp 4011 89
imp 389 4012
imp 4013 89
imp 3709 109
imp 4014 4015
imp 3717 388
+ 322 17
= 4018 0
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 3479 4023
imp 4024 89
imp 3722 4025
imp 4026 89
imp 4017 4027
imp 4028 89
imp 3734 109
imp 4029 4030
all 4031
all 4016
all 4033
spec 775 0 1039
spec 4034 5 4035
spec 4032 1 4036
spec 4016 0 4037
mp 787 4038 1039
refl 0
law 4040
intro 4041
mp 3991 1039 4042
mp 420 1039 1039
* 5 0
+ 4045 0
= 4046 0
spec 3994 0 1039
* 17 0
+ 4049 0
= 4050 1
+ 0 0
add0 0
law 4053
= 4050 2196
mul0 5
law 4056
refl 4046
law 4058
subst 4055 4045 0 4057 4059
subst 4051 4052 0 4054 4060
mp 4047 4048 4061
intro 4062
mp 3996 4044 4063
intro 4064
intro 4065
mp 4000 4043 4066
intro 4067
mp 4003 4039 4068
intro 4069
gen 4070
gen 4071
mp 790 3989 4072
intro 4073
imp 387 89
imp 3755 761
imp 4076 89
= 4018 439
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 3479 4082
imp 4083 89
= 117 17
imp 464 4079
imp 4086 89
imp 4085 89
imp 109 4088
= 438 439
imp 4090 89
all 4091
imp 4092 89
+ 320 117
= 4094 439
imp 4095 89
imp 4093 4096
imp 4097 89
+ 440 1
= 4099 734
imp 4100 89
all 4101
imp 4102 89
+ 2790 132
= 4104 734
imp 4105 89
imp 4103 4106
imp 4107 89
+ 568 1
= 4109 734
imp 4110 89
imp 3853 4111
imp 4112 89
= 132 1
imp 4114 89
imp 37 4115
imp 4116 89
imp 4113 4117
imp 4108 4118
s 734
+ 4120 1
= 4121 1441
imp 4122 89
all 4123
imp 4124 89
+ 2609 439
= 4126 1441
imp 4127 89
imp 4125 4128
imp 4129 89
+ 735 1
= 4131 1441
imp 4132 89
imp 3910 4133
imp 4134 89
= 439 1
imp 4136 89
imp 480 4137
imp 4138 89
imp 4135 4139
imp 4130 4140
all 4141
= 460 2722
imp 4143 89
all 4144
imp 4145 89
* 1441 132
+ 4147 17
= 4148 2722
imp 4149 89
imp 4146 4150
imp 4151 89
= 7 2722
imp 4153 89
all 4154
imp 4155 89
+ 1442 1
= 4157 2722
imp 4158 89
imp 4156 4159
imp 4160 89
= 132 5
imp 4162 482
imp 4163 89
imp 4161 4164
imp 4152 4165
all 4166
all 4167
= 460 2753
imp 4169 89
all 4170
imp 4171 89
* 2722 117
+ 4173 17
= 4174 2753
imp 4175 89
imp 4172 4176
imp 4177 89
= 7 2753
imp 4179 89
all 4180
imp 4181 89
+ 2723 1
= 4183 2753
imp 4184 89
imp 4182 4185
imp 4186 89
imp 4187 484
imp 4178 4188
all 4189
all 4190
all 4191
v n10
= 466 4193
imp 4194 89
imp 464 4195
imp 4196 89
= 475 4193
imp 4198 89
imp 474 4199
imp 4200 89
imp 4201 484
imp 4197 4202
all 4203
all 4204
all 4205
all 4206
spec 491 439 1039
spec 4207 132 4208
spec 4192 5 4209
spec 4168 117 4210
spec 4142 1 4211
spec 4119 17 4212
mp 4098 4213 1039
mp 4087 4214 1039
mp 4085 1039 1039
intro 4216
intro 4217
mp 4089 4215 4218
intro 4219
dne 4220
intro 4221
mp 464 1039 1039
mp 4078 4223 1039
intro 4224
mp 4087 4222 4225
mp 4085 1039 4226
intro 4227
gen 4228
mp 4080 1039 4229
intro 4230
dne 4231
intro 4232
mp 4081 1039 1039
intro 4234
intro 4235
mp 4083 1039 4236
intro 4237
dne 4238
mp 4081 4233 4239
intro 4240
mp 3479 1039 1039
intro 4242
intro 4243
mp 4083 1039 4244
intro 4245
dne 4246
mp 3479 4241 4247
intro 4248
= 5 132
imp 3717 4250
imp 3722 4084
imp 4252 89
imp 4251 4253
mp 4252 1039 1039
intro 4255
intro 4256
mp 4254 1039 4257
intro 4258
dne 4259
= 0 117
imp 4261 89
= 2 132
imp 4263 89
all 4264
imp 4265 89
imp 3391 347
imp 102 4267
spec 215 0 1039
spec 4268 117 4269
spec 102 117 1039
mp 4266 4270 4271
subst 196 0 117 1039 4041
mp 3717 1039 4273
intro 4274
mp 4262 4272 4275
mp 3722 4260 4276
mp 4084 4249 4277
intro 4278
mp 3755 1039 1039
mp 760 4280 1039
intro 4281
mp 4077 4279 4282
mp 37 1039 4283
intro 4284
gen 4285
mp 762 1039 4286
intro 4287
dne 4288
intro 4289
mp 763 1039 1039
intro 4291
intro 4292
mp 765 1039 4293
intro 4294
dne 4295
mp 763 4290 4296
intro 4297
mp 642 1039 1039
intro 4299
intro 4300
mp 765 1039 4301
intro 4302
dne 4303
mp 642 4298 4304
intro 4305
mp 767 1039 1039
intro 4307
intro 4308
mp 769 1039 4309
intro 4310
dne 4311
= 0 17
imp 4313 89
spec 4268 17 4269
mp 3615 4315 3619
subst 196 0 17 1039 4041
mp 387 1039 4317
intro 4318
mp 4314 4316 4319
mp 393 4312 4320
mp 766 4306 4321
mp 109 1039 4322
intro 4323
mp 494 1039 1039
intro 4325
intro 4326
mp 505 1039 4327
intro 4328
dne 4329
mp 387 4330 1039
subst 248 1 117 4331 3414
mp 758 1039 1039
intro 4333
intro 4334
mp 769 1039 4335
intro 4336
dne 4337
mp 387 4338 1039
subst 481 117 1 4332 4339
mp 109 1039 4340
intro 4341
mp 4075 4324 4342
intro 4343
dne 4344
intro 4345
intro 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 776 4074 4351
intro 4352
imp 698 89
= 2838 2704
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 460 734
imp 4362 89
all 4363
imp 4364 89
imp 3853 481
imp 4365 4366
imp 4361 4367
imp 3910 109
imp 3893 4369
imp 2742 4370
all 4371
spec 647 132 1039
spec 4372 5 4373
spec 4368 1 4374
= 736 880
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
+ 439 737
= 879 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
+ 734 1444
= 2838 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
= 1683 2704
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 4361
imp 4398 4406
= 2857 2735
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 2742 4414
imp 2864 4415
all 4416
spec 2784 5 2785
spec 4417 117 4418
spec 4407 1 4419
imp 3826 1939
= 3854 439
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 3853 4426
imp 4427 89
imp 3832 4428
imp 4429 89
imp 4421 4430
imp 4431 89
+ 17 1442
= 4433 4391
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4432 4440
spec 3578 132 3579
spec 4441 5 4442
mp 720 4443 1039
mp 4390 4420 4444
+ 439 1442
= 4446 2704
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 4405
imp 1691 4454
= 2800 2735
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 2742 4462
imp 2807 4463
all 4464
spec 2784 117 2785
spec 4465 17 4466
spec 4455 1 4467
mp 745 4468 1039
+ 17 735
= 4470 738
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
+ 117 1442
= 4478 2704
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 4433 2839
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4485 4492
+ 17 2723
= 4494 2726
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 2742 4501
all 4502
spec 342 132 1039
spec 4503 1 4504
spec 4493 17 4505
imp 3826 493
= 3854 132
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 3853 4512
imp 4513 89
imp 3832 4514
imp 4515 89
imp 4507 4516
imp 4517 89
= 4433 1684
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4518 4525
spec 1961 132 1962
spec 4526 1 4527
mp 733 4528 1039
mp 4477 4506 4529
mp 3527 4469 4530
mp 4382 4445 4531
mp 887 4375 4532
mp 717 1039 1039
intro 4534
intro 4535
mp 719 1039 4536
intro 4537
dne 4538
= 0 132
imp 4540 89
= 2 439
imp 4542 89
all 4543
imp 4544 89
spec 4268 132 4269
spec 102 132 1039
mp 4545 4546 4547
subst 196 0 132 1039 4041
mp 698 1039 4549
intro 4550
mp 4541 4548 4551
mp 704 4539 4552
mp 708 1039 1039
intro 4554
intro 4555
mp 715 4553 4556
intro 4557
dne 4558
mp 708 4533 4559
mp 730 1039 1039
intro 4561
intro 4562
mp 732 1039 4563
intro 4564
dne 4565
mp 704 4566 4552
mp 474 1039 1039
intro 4568
intro 4569
mp 728 4567 4570
intro 4571
dne 4572
mp 474 4560 4573
mp 109 1039 4574
intro 4575
mp 721 1039 1039
intro 4577
intro 4578
mp 732 1039 4579
intro 4580
dne 4581
mp 698 4582 1039
subst 248 1 17 4583 3414
+ 439 681
+ 132 48
= 4585 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 4085
imp 4085 4593
imp 4595 89
imp 4594 4596
+ 734 681
= 4598 683
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 4114
imp 4114 4605
imp 4607 89
imp 4606 4608
imp 4609 89
spec 696 117 1039
spec 4610 17 4611
mp 4594 1039 1039
intro 4613
intro 4614
mp 4597 4612 4615
intro 4616
dne 4617
+ 734 69
+ 439 70
= 4619 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
subst 4627 132 0 1039 1039
mp 4593 4618 4628
subst 4114 17 1 4584 4629
mp 700 1039 1039
intro 4631
intro 4632
mp 719 1039 4633
intro 4634
dne 4635
mp 698 4636 1039
subst 481 117 1 4630 4637
mp 109 1039 4638
intro 4639
mp 4354 4576 4640
intro 4641
dne 4642
intro 4643
mp 746 1039 4644
= 879 738
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 736 3513
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 1683 3867
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4361 4405
imp 4666 4667
spec 4465 5 4466
spec 4668 17 4669
= 4433 3867
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4361 4677
spec 4503 5 4504
spec 4678 117 4679
mp 4390 4680 4444
mp 4659 4670 4681
refl 5
law 4683
subst 520 5 1 1039 4684
subst 4525 1 5 4685 4529
mp 4652 4682 4686
intro 4687
mp 747 4645 4688
intro 4689
intro 4690
intro 4691
gen 4692
gen 4693
gen 4694
gen 4695
gen 4696
mp 757 4353 4697
intro 4698
* 0 17
+ 132 4700
= 4701 1
= 682 1
+ 17 0
add0 17
law 4705
= 682 118
spec 49 1 1039
refl 683
law 4709
subst 4707 48 0 4708 4710
subst 4703 4704 17 4706 4711
subst 4702 683 17 4712 1039
= 1 4701
+ 117 0
add0 117
law 4716
= 4701 133
spec 49 5 1039
refl 682
law 4720
subst 4718 681 0 4719 4721
subst 4702 4715 117 4717 4722
subst 4714 682 117 4723 4721
subst 4114 682 17 4713 4724
mp 4085 1039 4725
intro 4726
gen 4727
mp 686 1039 4728
intro 4729
dne 4730
mp 37 1039 4731
intro 4732
gen 4733
mp 689 1039 4734
intro 4735
dne 4736
intro 4737
mp 691 1039 4738
+ 132 681
= 4740 683
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
+ 17 681
= 4748 683
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
spec 679 0 1039
spec 4755 5 4756
subst 4747 5 1 1039 4757
intro 4758
mp 692 4739 4759
intro 4760
gen 4761
gen 4762
mp 697 4699 4763
intro 4764
+ 5 4049
+ 5 70
= 4766 4767
imp 4768 89
all 4769
imp 4770 89
spec 676 0 1039
+ 1 4045
= 4773 4773
spec 4769 0 1039
refl 4773
law 4776
mp 4774 4775 4777
intro 4778
mp 4771 4772 4779
intro 4780
gen 4781
gen 4782
mp 680 4765 4783
intro 4784
= 4446 3867
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
+ 439 2725
= 2800 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
+ 2722 2754
+ 734 2756
= 4800 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
* 2722 138
+ 1441 4809
= 4810 4792
imp 4811 89
all 4812
imp 4813 89
spec 4806 140 1039
* 1441 140
+ 734 4816
* 1441 25
+ 132 4818
= 4817 4819
spec 4812 25 1039
= 4810 1
+ 1707 1442
* 2722 132
+ 1441 4824
* 2722 17
+ 4825 4826
= 4827 1
+ 439 2808
+ 4829 1442
+ 734 4173
+ 4831 4826
= 4832 1
+ 4446 2808
+ 734 4826
+ 4835 4173
= 4836 1
+ 3867 2808
+ 2857 4173
= 4839 1
* 1 1441
+ 1548 132
+ 4841 4842
* 2722 140
+ 439 4844
= 1 4845
= 4845 1
+ 4841 1548
+ 132 4848
* 5 2722
* 117 2722
+ 4850 4851
+ 439 4852
= 4853 1
+ 132 1548
+ 4841 4855
+ 439 4851
+ 4850 4857
+ 4850 1
= 4858 4859
spec 1591 1548 1592
refl 4856
law 4862
subst 4860 4855 4842 4861 4863
+ 439 4859
+ 4850 1589
= 4865 4866
+ 734 8
+ 734 1
+ 5 4869
= 4868 4870
all 4871
spec 34 132 1039
spec 4872 4841 4873
spec 4867 1548 4874
subst 4854 4856 4843 4864 4875
= 4845 1589
= 4844 1
* 1441 42
* 2722 629
= 4880 1
+ 1444 2808
+ 2723 4173
= 4883 1
+ 4841 2808
+ 4850 4173
= 4886 4859
* 1 2722
= 2725 4888
spec 66 1441 1039
spec 4889 17 4890
refl 4885
law 4892
subst 4887 2808 1548 4891 4893
+ 1 4173
= 4883 4895
spec 4889 1 4890
refl 4882
law 4898
subst 4896 1444 4841 4897 4899
subst 4884 4885 4848 4894 4900
* 2722 8
+ 2723 2725
= 4902 4903
* 2753 8
+ 2754 2756
= 4905 4906
all 4907
spec 74 1441 1039
spec 4908 1 4909
spec 4904 17 4910
subst 4881 4882 4848 4901 4911
= 4844 2725
= 118 1558
spec 15 17 1039
spec 4914 1 4915
refl 4818
law 4917
subst 4913 25 42 4916 4918
subst 4878 4879 4848 4912 4919
refl 4819
law 4921
subst 4877 4818 4848 4920 4922
subst 4847 4849 4843 4876 4923
subst 4846 4819 4843 4924 4922
+ 4841 132
+ 4926 1548
+ 4850 439
+ 4928 4851
= 4929 1
+ 4928 1
= 4931 4866
* 17 2753
+ 4933 5
+ 4934 1
+ 4933 8
= 4935 4936
all 4937
spec 23 4841 1039
spec 4938 132 4939
spec 4932 1548 4940
subst 4930 4856 4843 4864 4941
+ 4926 2808
+ 4928 4173
= 4944 4931
refl 4943
law 4946
subst 4945 2808 1548 4891 4947
= 4839 4895
= 2857 1
+ 132 4841
spec 1591 4841 1592
= 2857 1589
refl 3867
law 4954
subst 4953 1444 4841 4897 4955
subst 4950 4951 4926 4952 4956
refl 4838
law 4958
subst 4949 3867 4926 4957 4959
subst 4840 4943 4927 4948 4960
subst 4840 4927 4843 4942 4961
subst 4840 4843 4819 4925 4962
= 4836 4895
refl 4834
law 4965
subst 4964 4446 3867 1039 4966
subst 4837 4838 4819 4963 4967
* 5 1441
+ 1548 439
+ 4969 4970
= 1 4836
+ 4969 439
+ 4973 1548
* 17 2722
+ 4975 734
+ 4976 4851
= 4977 1
+ 439 1548
+ 4969 4979
+ 734 4851
+ 4975 4981
+ 4975 1
= 4982 4983
+ 1 734
= 4869 4985
spec 15 439 1039
spec 4986 1548 4987
refl 4980
law 4989
subst 4984 4979 4970 4988 4990
+ 4976 1
+ 4975 4869
= 4992 4993
* 117 2753
+ 4995 5
+ 4996 1
+ 4995 8
= 4997 4998
all 4999
spec 23 4969 1039
spec 5000 439 5001
spec 4994 1548 5002
subst 4978 4980 4971 4991 5003
+ 4973 2808
+ 4976 4173
= 5006 4992
refl 5005
law 5008
subst 5007 2808 1548 4891 5009
= 4835 1
+ 439 4969
spec 4986 4969 4987
= 4835 4869
spec 4889 5 4890
refl 4446
law 5016
subst 5014 1442 4969 5015 5017
subst 5011 5012 4973 5013 5018
subst 4964 4446 4973 5019 4966
subst 4837 5005 4974 5010 5020
subst 4837 4974 4971 5004 5021
subst 4972 4834 4971 5022 4966
+ 4970 4969
+ 4851 734
+ 5025 4975
= 5026 1
+ 1548 4973
+ 4851 4983
+ 4851 1
+ 4975 5030
= 5029 5031
* 132 2753
+ 5033 8
+ 5033 1
+ 5 5035
= 5034 5036
all 5037
spec 34 1548 1039
spec 5038 4969 5039
spec 5032 439 5040
+ 1548 5012
+ 734 4975
+ 4851 5043
= 5044 5030
refl 5042
law 5046
subst 5045 5012 4973 5013 5047
+ 5025 1
+ 4851 4869
= 5049 5050
+ 5033 5
+ 5052 1
= 5053 5034
all 5054
spec 23 1548 1039
spec 5055 439 5056
spec 5051 4969 5057
subst 5027 5042 5028 5048 5058
subst 5027 5028 4971 5041 5059
+ 4970 1442
+ 5025 4826
= 5062 5049
refl 5061
law 5064
subst 5063 1442 4969 5015 5065
+ 1 4826
= 4832 5067
= 4831 1
= 4831 4869
refl 4829
law 5071
subst 5070 2808 1548 4891 5072
subst 5069 4979 4970 4988 5073
refl 4830
law 5075
subst 5068 4829 4970 5074 5076
subst 4833 5061 5024 5066 5077
subst 4833 5024 4971 5060 5078
subst 4833 4971 4834 5023 5079
subst 4833 4834 4819 4968 5080
= 4827 5067
refl 4823
law 5083
subst 5082 1707 4829 1039 5084
subst 4828 4830 4819 5081 5085
+ 1600 734
+ 4969 5087
= 1 4827
+ 5087 4969
* 132 2722
+ 5091 1441
+ 5092 4975
= 5093 1
+ 4969 734
+ 1600 5095
+ 5091 4983
+ 5091 1
+ 4975 5098
= 5097 5099
* 439 2753
+ 5101 8
+ 5101 1
+ 5 5103
= 5102 5104
all 5105
spec 34 1600 1039
spec 5106 4969 5107
spec 5100 734 5108
+ 734 4969
+ 1600 5110
+ 1441 4975
+ 5091 5112
= 5113 5098
+ 1441 1
+ 1 1441
= 5115 5116
spec 15 734 1039
spec 5117 4969 5118
refl 5111
law 5120
subst 5114 5110 5095 5119 5121
+ 5092 1
+ 5091 5115
= 5123 5124
+ 5101 5
+ 5126 1
= 5127 5102
all 5128
spec 23 1600 1039
spec 5129 734 5130
spec 5125 4969 5131
subst 5094 5111 5096 5122 5132
subst 5094 5096 5088 5109 5133
+ 5087 1442
+ 5092 4826
= 5136 5123
refl 5135
law 5138
subst 5137 1442 4969 5015 5139
= 4825 1
+ 734 1600
spec 5117 1600 5118
= 4825 5115
spec 4889 117 4890
refl 1707
law 5146
subst 5144 1706 1600 5145 5147
subst 5141 5142 5087 5143 5148
subst 5082 1707 5087 5149 5084
subst 4828 5135 5090 5140 5150
subst 4828 5090 5088 5134 5151
subst 5089 4823 5088 5152 5084
+ 4969 1600
+ 734 5154
+ 4975 5091
+ 1441 5156
= 5157 1
+ 4969 5142
+ 1441 5091
+ 4975 5160
= 5161 4983
refl 5159
law 5163
subst 5162 5142 5087 5143 5164
+ 1441 4983
+ 4975 5115
= 5166 5167
+ 2722 8
+ 2722 1
+ 5 5170
= 5169 5171
all 5172
spec 34 734 1039
spec 5173 4969 5174
spec 5168 1600 5175
subst 5158 5159 5088 5165 5176
= 4810 5115
= 4809 1
* 1441 629
* 2722 567
= 5181 1
+ 1442 1706
+ 4826 4824
= 5184 1
+ 4969 1706
+ 4975 4824
= 5187 4983
refl 5186
law 5189
subst 5188 1706 1600 5145 5190
+ 1 4824
= 5184 5192
refl 5183
law 5194
subst 5193 1442 4969 5015 5195
subst 5185 5186 5154 5191 5196
* 2722 25
+ 4826 2725
= 5198 5199
spec 4908 5 4909
spec 5200 117 5201
subst 5182 5183 5154 5197 5202
= 4809 2725
spec 1499 5 1500
refl 4816
law 5206
subst 5204 140 629 5205 5207
subst 5179 5180 5154 5203 5208
refl 4817
law 5210
subst 5178 4816 5154 5209 5211
subst 4822 5155 5088 5177 5212
subst 4822 5088 4823 5153 5213
subst 4822 4823 4819 5086 5214
mp 4820 4821 5215
intro 5216
mp 4814 4815 5217
intro 5218
mp 4808 1039 5219
intro 5220
gen 5221
mp 4788 1039 5222
intro 5223
dne 5224
mp 4799 1039 5225
intro 5226
gen 5227
mp 4791 1039 5228
intro 5229
dne 5230
mp 4666 1039 5231
intro 5232
gen 5233
mp 584 1039 5234
intro 5235
dne 5236
mp 4659 1039 5237
intro 5238
gen 5239
mp 587 1039 5240
intro 5241
dne 5242
intro 5243
intro 5244
gen 5245
gen 5246
gen 5247
gen 5248
mp 670 4785 5249
intro 5250
= 8 117
imp 5252 89
all 5253
imp 5254 89
imp 5255 481
imp 126 5256
spec 219 5 1039
spec 5257 1 5258
+ 5 132
= 460 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 126
imp 664 5265
+ 5 439
= 174 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 113
imp 887 5272
all 5273
spec 637 17 1039
spec 5274 5 5275
spec 5266 1 5276
mp 330 5277 1039
= 118 629
imp 5279 89
all 5280
imp 5281 89
= 133 5
imp 5283 89
all 5284
imp 5285 89
= 460 5
imp 5287 89
all 5288
imp 5289 89
imp 5286 5290
imp 3755 5291
= 438 17
imp 5293 89
all 5294
imp 5295 89
imp 113 3603
imp 5296 5297
all 5298
spec 130 6 1039
spec 5299 17 5300
spec 5292 42 5301
mp 642 5302 1039
= 25 42
spec 5280 1 1039
mp 5304 5305 4916
intro 5306
mp 5282 5303 5307
mp 633 5278 5308
mp 113 5259 5309
= 7 570
imp 5311 89
all 5312
imp 5313 89
= 174 5260
imp 5315 89
all 5316
imp 5317 89
imp 5318 113
imp 657 5319
spec 5274 1 5275
spec 5320 5 5321
+ 132 571
= 3668 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 664 5330
= 4470 3513
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 887 5338
all 5339
spec 342 17 1039
spec 5340 5 5341
spec 5331 1 5342
mp 330 5343 1039
mp 339 5322 5344
= 118 570
imp 5346 89
all 5347
imp 5348 89
imp 5286 191
imp 3479 5350
+ 5 17
imp 113 5290
imp 3475 5353
all 5354
spec 130 198 1039
spec 5355 17 5356
spec 5351 5352 5357
mp 372 5358 1039
= 18 5352
spec 5347 5 1039
spec 4914 5 4915
mp 5360 5361 5362
intro 5363
mp 5349 5359 5364
mp 5314 5345 5365
mp 209 5310 5366
intro 5367
intro 5368
intro 5369
gen 5370
gen 5371
gen 5372
mp 648 5251 5373
intro 5374
= 174 17
imp 5376 89
all 5377
imp 5378 89
spec 186 5 1039
+ 629 1
= 5381 17
imp 5382 89
all 5383
imp 5384 89
= 460 567
imp 5386 89
all 5387
imp 5388 89
+ 567 1
= 5390 5
imp 5391 89
all 5392
imp 5393 89
imp 5394 5290
imp 5389 5395
spec 5299 42 5300
spec 5396 5 5397
mp 633 5398 1039
imp 191 5394
imp 657 5400
+ 17 439
+ 5402 1
= 5403 5
imp 5404 89
all 5405
imp 5406 89
imp 191 5407
imp 887 5408
all 5409
spec 627 17 1039
spec 5410 1 5411
spec 5401 5 5412
mp 339 5413 5344
imp 126 89
imp 5415 372
spec 435 5 1039
spec 5416 1 5417
mp 205 5418 1039
mp 433 5414 5419
mp 5385 5399 5420
mp 5379 5380 5421
intro 5422
dne 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
mp 638 5375 5429
intro 5430
= 25 173
imp 5432 89
all 5433
imp 5434 89
= 118 350
imp 5436 89
all 5437
imp 5438 89
imp 5290 126
imp 5439 5440
= 133 17
imp 5442 89
all 5443
imp 5444 89
imp 113 5286
imp 5445 5446
all 5447
spec 130 5 1039
spec 5448 6 5449
spec 5441 1 5450
spec 107 5 1039
mp 5435 5451 5452
mp 191 5453 1039
= 1505 17
imp 5455 89
all 5456
imp 5457 89
= 164 17
imp 5459 89
all 5460
imp 5461 89
= 1505 140
imp 5463 89
all 5464
imp 5465 89
+ 132 439
+ 5467 1
= 5468 138
imp 5469 89
all 5470
imp 5471 89
= 139 5
imp 5473 89
all 5474
imp 5475 89
= 5468 5
imp 5477 89
all 5478
imp 5479 89
imp 5476 5480
imp 5472 5481
+ 439 734
+ 5483 1
= 5484 17
imp 5485 89
all 5486
imp 5487 89
= 5484 5
imp 5489 89
all 5490
imp 5491 89
imp 113 5492
imp 5488 5493
all 5494
spec 130 570 1039
spec 5495 25 5496
spec 5482 5 5497
= 118 117
imp 5499 89
all 5500
imp 5501 89
= 133 132
imp 5503 89
all 5504
imp 5505 89
= 1589 5
imp 5507 89
all 5508
imp 5509 89
= 5468 1508
imp 5511 89
all 5512
imp 5513 89
imp 5510 5514
imp 5506 5515
= 1589 439
imp 5517 89
all 5518
imp 5519 89
+ 1187 1
+ 439 5
= 5521 5522
imp 5523 89
all 5524
imp 5525 89
imp 113 5526
imp 5520 5527
all 5528
= 4869 117
imp 5530 89
all 5531
imp 5532 89
+ 734 17
+ 5534 1
= 5535 140
imp 5536 89
all 5537
imp 5538 89
imp 113 5539
imp 5533 5540
all 5541
all 5542
spec 149 17 1039
spec 5543 17 5544
spec 5529 117 5545
spec 5516 1 5546
spec 97 17 1039
mp 5502 5547 5548
= 571 5
imp 5550 89
all 5551
imp 5552 89
imp 197 5510
imp 5553 5554
spec 565 117 1039
spec 5555 1 5556
+ 138 571
= 580 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 3961
imp 3961 5565
imp 5567 89
imp 5566 5568
+ 1187 737
= 736 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 5553
imp 5553 5577
imp 5579 89
imp 5578 5580
imp 5581 89
+ 602 1444
= 4478 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
= 737 5
imp 5591 89
all 5592
imp 5593 89
imp 5590 5594
imp 5594 5590
imp 5596 89
imp 5595 5597
imp 5598 89
all 5599
spec 617 117 1039
spec 5600 17 5601
spec 5582 1 5602
mp 5566 1039 1039
intro 5604
intro 5605
mp 5569 5603 5606
intro 5607
dne 5608
= 1 140
refl 25
law 5611
subst 5610 25 5 1039 5612
subst 4382 5 25 5613 1039
mp 5565 5609 5614
mp 3961 5557 5615
mp 197 5616 1039
mp 5286 5549 5617
mp 5466 5498 5618
= 140 1
imp 5620 5476
spec 115 25 1039
spec 5621 5 5622
mp 110 5623 1039
mp 5462 5619 5624
intro 5625
= 117 1
imp 5627 89
imp 3603 5628
spec 194 17 1039
spec 5629 5 5630
mp 3475 5631 1039
= 4715 1
= 4715 118
subst 248 1 0 1039 3414
refl 4704
law 5636
subst 5634 0 1 5635 5637
subst 5633 25 5 1039 5638
= 1 4715
subst 5640 4704 17 4706 5637
subst 5627 4704 5 5639 5641
mp 37 5632 5642
intro 5643
mp 197 5626 5644
mp 5458 1039 5645
intro 5646
gen 5647
mp 112 5454 5648
intro 5649
dne 5650
intro 5651
intro 5652
gen 5653
gen 5654
gen 5655
mp 628 5431 5656
intro 5657
imp 3968 3961
spec 318 17 1039
spec 5659 1 5660
+ 602 320
+ 4715 322
= 5662 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
+ 570 568
+ 4704 571
= 5671 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 649 3769
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5679 5686
+ 567 735
+ 570 737
= 5688 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 3520
all 5697
+ 567 1442
+ 570 1444
= 5699 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 2846
all 5708
all 5709
spec 592 17 1039
spec 5710 1 5711
spec 5698 0 5712
spec 5687 5 5713
+ 1228 568
= 5715 650
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
+ 5 0
= 1 4704
add0 5
law 5725
refl 5723
law 5727
subst 5724 5723 5 5726 5728
refl 8
law 5730
spec 5331 8 5342
mp 610 5732 1039
subst 5330 8 8 5731 5733
subst 5722 5 5723 5729 5734
mp 5670 5714 5735
mp 3656 5661 5736
intro 5737
mp 611 1039 5738
= 5662 332
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
+ 1228 571
= 3668 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5722 5754
spec 5340 8 5341
spec 5755 5 5756
+ 132 0
+ 5758 571
= 3668 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5686 5679
imp 3520 5696
all 5768
imp 2846 5707
all 5770
all 5771
spec 597 17 1039
spec 5772 1 5773
spec 5769 0 5774
spec 5767 5 5775
spec 3969 1 3970
mp 293 5777 1039
mp 3656 5776 5778
subst 5766 8 8 5731 5779
subst 5722 5723 5 5726 5780
mp 5746 5757 5781
intro 5782
mp 612 5739 5783
intro 5784
gen 5785
gen 5786
gen 5787
mp 618 5658 5788
intro 5789
= 321 3649
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
* 117 0
+ 17 5798
= 5799 305
imp 5800 89
all 5801
imp 5802 89
spec 5795 0 1039
= 4766 3432
spec 5801 1 1039
= 5799 1
= 153 1
+ 0 153
= 1 5809
= 5809 1
+ 0 2277
spec 3 2277 1039
= 5809 2
refl 3432
law 5815
subst 5814 70 2277 2306 5816
subst 5811 5812 2277 5813 5817
subst 5810 3432 2277 5818 5816
subst 5808 2277 3432 5819 2306
refl 70
law 5821
subst 2221 70 5 1039 5822
subst 481 70 3432 5820 5823
= 5799 25
mul0 17
law 5826
refl 4766
law 5828
subst 5825 4049 0 5827 5829
subst 5807 5723 5 5726 5830
subst 5807 5 3432 5824 5831
mp 5805 5806 5832
intro 5833
mp 5803 5804 5834
intro 5835
mp 5797 1039 5836
intro 5837
gen 5838
mp 315 1039 5839
intro 5840
dne 5841
intro 5842
gen 5843
gen 5844
mp 601 5790 5845
intro 5846
+ 1623 735
+ 1476 737
= 5848 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
+ 132 734
+ 5857 1442
+ 5467 1444
= 5858 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 1646 5849
imp 5867 89
all 5868
imp 5869 89
spec 5864 5 1039
spec 5868 1 1039
= 1646 1
= 1 1517
= 1517 1
subst 5875 1475 1471 1516 1525
subst 5874 572 1471 5876 1524
subst 1720 1471 572 5877 1725
subst 1731 580 581 1039 1733
subst 1717 1699 572 5878 5879
= 1 1716
subst 5881 1698 1577 1735 1733
subst 5873 1622 1577 1645 1650
subst 5873 1577 1698 5882 5883
subst 5873 1698 572 5880 5884
mp 573 5872 5885
intro 5886
mp 5870 5871 5887
intro 5888
mp 5866 1039 5889
intro 5890
gen 5891
mp 584 1039 5892
intro 5893
dne 5894
mp 5856 1039 5895
intro 5896
gen 5897
mp 587 1039 5898
intro 5899
dne 5900
intro 5901
gen 5902
gen 5903
gen 5904
gen 5905
mp 598 5847 5906
intro 5907
subst 5875 1471 1699 1726 5876
subst 5873 572 1699 5909 1039
= 1 1646
subst 5911 569 1577 5883 1649
subst 1717 1577 569 5912 1735
subst 1717 569 1699 5910 5913
mp 1700 1715 5914
mp 582 1697 5915
intro 5916
mp 1695 1696 5917
intro 5918
mp 1691 1039 5919
intro 5920
gen 5921
mp 575 1039 5922
intro 5923
dne 5924
mp 745 1039 5925
intro 5926
gen 5927
mp 578 1039 5928
intro 5929
dne 5930
intro 5931
gen 5932
gen 5933
gen 5934
gen 5935
mp 593 5908 5936
intro 5937
+ 153 1
= 5939 17
imp 5940 89
all 5941
imp 5942 89
= 118 153
imp 5944 89
all 5945
imp 5946 89
= 133 151
imp 5948 89
all 5949
imp 5950 89
= 152 5
imp 5952 89
all 5953
imp 5954 89
imp 5955 5286
imp 5951 5956
= 1589 17
imp 5958 89
all 5959
imp 5960 89
imp 113 5510
imp 5961 5962
all 5963
spec 130 17 1039
spec 5964 70 5965
spec 5957 5 5966
= 133 320
imp 5968 89
all 5969
imp 5970 89
imp 347 5971
spec 561 17 1039
spec 5972 1 5973
spec 4268 1 4269
spec 102 1 1039
mp 102 5975 5976
subst 196 0 1 1039 4041
mp 196 1039 5978
intro 5979
mp 3391 5977 5980
mp 347 5974 5981
mp 5947 5967 5982
imp 5808 5955
spec 115 70 1039
spec 5984 5 5985
mp 313 5986 1039
mp 5943 5983 5987
intro 5988
= 153 281
subst 5990 1 0 1039 5822
subst 5808 4049 0 5827 5991
subst 481 70 0 5992 5823
mp 388 1039 5993
intro 5994
mp 197 5989 5995
mp 122 1039 5996
intro 5997
gen 5998
mp 315 1039 5999
intro 6000
dne 6001
intro 6002
intro 6003
gen 6004
gen 6005
mp 566 5938 6006
intro 6007
* 17 51
+ 6009 1
= 6010 69
imp 6011 89
all 6012
imp 6013 89
= 25 6009
imp 6015 89
all 6016
imp 6017 89
* 117 51
= 118 6019
imp 6020 89
all 6021
imp 6022 89
+ 6019 1
= 6024 5
imp 6025 89
all 6026
imp 6027 89
imp 6028 126
imp 6023 6029
* 5 51
spec 5448 6031 5449
spec 6030 59 6032
= 5 6031
imp 481 126
spec 115 5 1039
spec 6035 6031 6036
= 1 6009
spec 53 5 1039
refl 6031
law 6040
subst 6038 6031 5 6039 6041
mp 6034 6037 6042
mp 6018 6033 6043
= 25 17
imp 6045 89
all 6046
imp 6047 89
= 6024 153
imp 6049 89
all 6050
imp 6051 89
imp 347 6052
imp 5502 6053
= 152 320
imp 6055 89
all 6056
imp 6057 89
imp 113 6058
imp 5506 6059
all 6060
= 1589 117
imp 6062 89
all 6063
imp 6064 89
+ 2790 1
= 6066 153
imp 6067 89
all 6068
imp 6069 89
imp 113 6070
imp 6065 6071
all 6072
all 6073
spec 162 5 1039
spec 6074 5 6075
spec 6061 51 6076
spec 6054 1 6077
spec 97 5 1039
mp 6048 6078 6079
mp 347 6080 1039
mp 6014 6044 6081
intro 6082
gen 6083
gen 6084
mp 562 6008 6085
intro 6086
= 373 132
imp 6088 89
imp 372 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 347 6097
spec 385 5 1039
spec 6098 1 6099
mp 347 6100 5981
imp 506 89
all 6102
imp 6103 89
imp 3717 1939
= 3723 439
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 397 6110
imp 6111 89
imp 3722 6112
imp 6113 89
imp 6105 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
spec 6117 1 1039
imp 403 6116
imp 698 3556
= 722 734
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 474 6127
imp 6128 89
imp 704 6129
imp 6130 89
imp 6122 6131
imp 6132 89
imp 479 6133
all 6134
= 373 734
imp 6136 89
imp 372 6137
imp 6138 89
= 1 734
imp 387 6140
= 495 1441
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 372 6146
imp 6147 89
imp 393 6148
imp 6149 89
imp 6141 6150
imp 6151 89
imp 6139 6152
all 6153
all 6154
spec 549 117 1039
spec 6155 17 6156
spec 6135 5 6157
spec 6121 1 6158
mp 377 6159 1039
mp 506 6120 6160
intro 6161
mp 6119 1039 6162
intro 6163
gen 6164
mp 379 1039 6165
intro 6166
dne 6167
mp 6104 1039 6168
intro 6169
gen 6170
mp 382 6101 6171
intro 6172
dne 6173
mp 553 1039 6174
intro 6175
= 5 5
imp 196 6177
+ 59 17
= 6179 17
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 191 6184
imp 6185 89
imp 347 6186
imp 6187 89
imp 6178 6188
imp 6189 89
spec 551 5 1039
intro 4684
mp 6178 1039 6192
spec 3392 1 3393
mp 347 6194 1039
mp 3390 6195 5635
intro 6196
dne 6197
intro 6198
mp 6187 6193 6199
intro 6200
mp 6190 6191 6201
intro 6202
mp 553 1039 6203
intro 6204
mp 197 6176 6205
intro 6206
dne 6207
gen 6208
gen 6209
mp 555 6087 6210
intro 6211
spec 3392 17 3393
= 241 173
imp 6214 89
all 6215
imp 6216 89
imp 191 347
imp 6217 6218
spec 3608 198 3609
spec 6219 17 6220
spec 3616 1 3617
mp 102 6222 5976
mp 245 6221 6223
mp 372 1039 1039
intro 6225
intro 6226
mp 376 1039 6227
intro 6228
dne 6229
mp 372 6224 6230
mp 393 6213 6231
refl 17
law 6233
subst 493 17 0 1039 6234
mp 4313 6232 6235
intro 6236
dne 6237
intro 6238
mp 494 1039 6239
mp 372 1039 6230
spec 497 5 1039
mp 374 1039 1039
intro 6243
intro 6244
mp 376 1039 6245
intro 6246
dne 6247
mp 374 6242 6248
intro 6249
mp 499 6241 6250
intro 6251
intro 6252
mp 503 6240 6253
intro 6254
intro 6255
gen 6256
gen 6257
gen 6258
gen 6259
mp 550 6212 6260
intro 6261
= 5939 132
imp 6263 89
imp 397 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 393 6269
imp 6270 89
imp 3698 6271
imp 6272 89
imp 6273 89
all 6274
= 373 439
imp 6276 89
imp 372 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 420 6282
imp 6283 89
imp 416 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
spec 428 17 1039
spec 6289 5 6290
= 321 3681
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
spec 6296 1 1039
+ 117 4049
= 4767 6300
spec 536 0 1039
= 304 1
+ 153 17
= 6304 1
+ 132 5798
= 1 6306
= 6306 1
= 6306 133
refl 6300
law 6310
subst 6309 4049 0 5827 6311
subst 6308 4715 117 4717 6312
subst 6307 6300 117 6313 6311
= 152 439
imp 6315 89
imp 474 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 3722 6321
imp 6322 89
imp 4017 6323
imp 6324 89
imp 6116 6263
imp 6325 6326
imp 698 388
= 6066 734
imp 6329 89
imp 3853 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 704 6335
imp 6336 89
imp 6328 6337
imp 6338 89
imp 6133 476
imp 6339 6340
all 6341
= 399 1441
imp 6343 89
imp 397 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 393 6349
imp 6350 89
imp 389 6351
imp 6352 89
imp 6152 6136
imp 6353 6354
all 6355
all 6356
spec 518 117 1039
spec 6357 17 6358
spec 6342 1 6359
spec 6327 5 6360
mp 6273 6361 1039
mp 770 6362 1039
subst 6305 117 6300 6314 6363
+ 2277 5
= 1 6304
= 6304 42
refl 522
law 6368
subst 6367 70 2277 2306 6369
subst 6366 522 6365 6370 6369
+ 5 2277
spec 15 5 1039
spec 5304 2277 6373
= 304 25
refl 4767
law 6376
subst 6375 70 2277 2306 6377
subst 6303 6372 6365 6374 6378
subst 6303 6365 522 6371 6379
subst 6303 522 6300 6364 6380
mp 6301 6302 6381
intro 6382
mp 538 6299 6383
intro 6384
mp 6298 1039 6385
intro 6386
gen 6387
mp 6275 6291 6388
intro 6389
dne 6390
intro 6391
gen 6392
gen 6393
gen 6394
mp 545 6262 6395
intro 6396
imp 3717 387
+ 465 1
= 6399 439
imp 6400 89
imp 474 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 3722 6406
imp 6407 89
imp 6398 6408
imp 6409 89
imp 6116 403
imp 6410 6411
imp 3722 6412
imp 6133 479
imp 6339 6414
imp 704 6415
all 6416
imp 6152 6139
imp 6353 6418
imp 393 6419
all 6420
all 6421
spec 512 117 1039
spec 6422 17 6423
spec 6417 5 6424
spec 6413 1 6425
mp 393 6426 4320
mp 410 6427 1039
mp 506 6428 1039
mp 376 6429 6245
intro 6430
dne 6431
mp 374 1039 6432
intro 6433
+ 398 5
= 6435 1
spec 3 1 1039
= 6435 13
= 398 1
= 398 2277
refl 69
law 6441
subst 6440 17 0 1039 6442
subst 6439 681 0 4719 6443
refl 373
law 6445
subst 6438 69 0 6444 6446
subst 6436 2 1 6437 6447
subst 6436 1 117 4331 6448
mp 374 1039 6449
intro 6450
mp 4075 6434 6451
intro 6452
dne 6453
intro 6454
intro 6455
gen 6456
gen 6457
gen 6458
gen 6459
mp 519 6397 6460
intro 6461
mp 407 1039 1039
intro 6463
intro 6464
mp 409 1039 6465
intro 6466
dne 6467
mp 393 6468 1039
= 6435 132
imp 6470 89
imp 3479 6471
imp 6472 89
+ 2522 1
= 6474 734
imp 6475 89
imp 3853 6476
imp 6477 89
= 5 17
imp 6479 89
imp 5627 6480
+ 465 5
= 6482 439
imp 6483 89
imp 708 6484
imp 6485 89
+ 2522 17
= 6487 734
imp 6488 89
imp 4365 6489
imp 6490 89
imp 4113 4164
imp 6491 6492
= 438 1441
imp 6494 89
all 6495
imp 6496 89
* 734 439
+ 6498 117
= 6499 1441
imp 6500 89
imp 6497 6501
imp 6502 89
= 439 5
imp 6504 5628
imp 6505 89
imp 4135 6506
imp 6503 6507
all 6508
* 1441 734
+ 6510 17
= 6511 2722
imp 6512 89
imp 4146 6513
imp 6514 89
= 734 5
imp 6516 482
imp 6517 89
imp 4161 6518
imp 6515 6519
all 6520
all 6521
spec 4192 117 4209
spec 6522 5 6523
spec 6509 1 6524
spec 6493 17 6525
mp 6486 6526 1039
mp 4087 6527 1039
mp 6479 1039 1039
intro 6529
intro 6530
mp 6481 6528 6531
intro 6532
dne 6533
subst 6478 5 17 6534 1039
intro 6535
mp 4087 6536 4225
mp 470 1039 6537
intro 6538
gen 6539
mp 4080 1039 6540
intro 6541
dne 6542
intro 6543
mp 4081 6544 4239
intro 6545
mp 3479 6546 4247
intro 6547
mp 3722 4260 1039
mp 4084 6548 6549
intro 6550
mp 400 1039 1039
intro 6552
intro 6553
mp 402 1039 6554
intro 6555
dne 6556
mp 400 6551 6557
intro 6558
mp 397 1039 1039
intro 6560
intro 6561
mp 402 1039 6562
intro 6563
dne 6564
mp 397 6559 6565
intro 6566
mp 403 6567 1039
mp 6473 1039 6568
intro 6569
gen 6570
mp 405 6469 6571
intro 6572
dne 6573
intro 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
mp 513 6462 6581
intro 6582
= 439 198
imp 6584 89
all 6585
spec 348 132 1039
spec 3605 132 3610
mp 3595 6588 3620
intro 4223
intro 6590
mp 469 1039 6591
intro 6592
dne 6593
mp 464 6589 6594
mp 704 6587 6595
= 132 17
imp 480 89
imp 6597 6598
imp 6599 89
= 438 6
imp 6601 89
all 6602
imp 6603 89
* 198 132
+ 6605 117
= 6606 734
imp 6607 89
imp 6604 6608
imp 6609 89
* 198 17
+ 6611 5
= 6612 734
imp 6613 89
imp 178 6614
imp 6615 89
= 118 439
imp 6617 89
all 6618
imp 6619 89
= 4869 5
imp 6621 89
all 6622
imp 6623 89
= 8 734
imp 6625 89
all 6626
imp 6627 89
imp 6628 4136
imp 6624 6629
spec 219 132 1039
spec 6630 17 6631
= 460 173
imp 6633 89
all 6634
imp 6635 89
* 6 117
+ 6637 17
= 6638 1441
+ 58 132
= 6640 1441
= 8 132
imp 6642 89
all 6643
imp 6644 89
imp 6641 6645
imp 6639 6646
imp 6636 6647
= 438 350
imp 6649 89
all 6650
imp 6651 89
* 173 5
+ 6653 117
= 6654 2722
* 173 1
+ 6656 439
= 6657 2722
imp 6658 209
imp 6655 6659
imp 6652 6660
all 6661
= 4099 437
imp 6663 89
all 6664
imp 6665 89
* 350 5
+ 6667 132
= 6668 2753
+ 355 17
= 6670 2753
imp 6671 209
imp 6669 6672
imp 6666 6673
all 6674
all 6675
= 446 4193
= 449 4193
imp 6678 209
imp 6677 6679
imp 444 6680
all 6681
all 6682
all 6683
v n11
= 446 6685
= 449 6685
imp 6687 209
imp 6686 6688
imp 444 6689
all 6690
all 6691
all 6692
all 6693
spec 458 734 1039
spec 6694 1 6695
spec 6684 5 6696
spec 6676 117 6697
spec 6662 17 6698
spec 6648 132 6699
mp 178 6700 1039
mp 6613 6701 1039
mp 6607 6702 1039
mp 6065 6632 6703
= 4099 173
imp 6705 89
all 6706
imp 6707 89
* 6 439
+ 6709 132
= 6710 1441
+ 58 17
= 6712 1441
imp 6713 6628
imp 6711 6714
imp 6708 6715
= 4121 350
imp 6717 89
all 6718
imp 6719 89
+ 6653 439
= 6721 2722
+ 6656 117
= 6723 2722
imp 6724 209
imp 6722 6725
imp 6720 6726
all 6727
s 1441
+ 6729 1
= 6730 437
imp 6731 89
all 6732
imp 6733 89
+ 6667 734
= 6735 2753
imp 6736 6672
imp 6734 6737
all 6738
all 6739
spec 6684 117 6696
spec 6740 5 6741
spec 6728 132 6742
spec 6716 17 6743
mp 6604 6744 1039
mp 6607 6745 1039
mp 6613 6746 1039
mp 6620 6704 6747
mp 6597 1039 6748
+ 6605 5
= 6606 6750
= 1498 42
imp 6752 6597
= 1590 13
imp 6754 6504
all 6755
spec 46 117 1039
spec 6756 5 6757
spec 6753 6605 6758
= 6710 1
= 1441 1
= 6638 6712
refl 132
law 6763
subst 3556 132 17 6748 6764
refl 6612
law 6766
subst 6762 17 132 6765 6767
= 1 6638
subst 6769 6612 734 1039 6767
subst 6761 6612 6750 6768 6770
subst 6760 734 6750 6771 1039
mp 6751 6759 6772
mp 480 6749 6773
intro 6774
intro 6775
mp 6613 1039 1039
intro 6777
intro 6778
mp 6615 1039 6779
intro 6780
dne 6781
mp 6613 6776 6782
intro 6783
mp 178 1039 1039
intro 6785
intro 6786
mp 6615 1039 6787
intro 6788
dne 6789
mp 178 6784 6790
intro 6791
+ 2303 17
= 6793 1441
imp 6794 89
imp 5290 6795
imp 6796 89
subst 6797 439 198 1039 1039
mp 6616 6792 6798
intro 6799
mp 6607 1039 1039
intro 6801
intro 6802
mp 6609 1039 6803
intro 6804
dne 6805
mp 6607 6800 6806
intro 6807
mp 6604 1039 1039
intro 6809
intro 6810
mp 6609 1039 6811
intro 6812
dne 6813
mp 6604 6808 6814
intro 6815
= 4099 5
imp 6817 89
all 6818
imp 6819 89
+ 1470 132
= 6821 1441
imp 6822 89
imp 6820 6823
imp 6824 89
subst 6825 439 198 1039 1039
mp 6610 6816 6826
mp 6600 1039 6827
intro 6828
gen 6829
mp 6586 6596 6830
intro 6831
dne 6832
intro 6833
intro 6834
gen 6835
gen 6836
gen 6837
gen 6838
gen 6839
gen 6840
mp 492 6583 6841
intro 6842
* 440 17
+ 6844 132
s 6845
+ 6846 1
= 6847 6845
imp 6848 89
all 6849
imp 6850 89
spec 186 446 1039
* 440 5
+ 6853 117
+ 6854 1
= 6855 6845
imp 6856 89
all 6857
imp 6858 89
= 6847 6854
imp 6860 89
all 6861
imp 6862 89
* 4120 117
+ 6864 439
s 6865
+ 6866 1
* 4120 17
+ 6868 132
= 6867 6869
imp 6870 89
all 6871
imp 6872 89
+ 6869 1
= 6874 5
imp 6875 89
all 6876
imp 6877 89
= 6867 5
imp 6879 89
all 6880
imp 6881 89
imp 6878 6882
imp 6873 6883
* 6729 132
+ 6885 734
s 6886
+ 6887 1
= 6888 17
imp 6889 89
all 6890
imp 6891 89
= 6888 5
imp 6893 89
all 6894
imp 6895 89
imp 113 6896
imp 6892 6897
all 6898
s 446
spec 130 6900 1039
spec 6899 449 6901
spec 6884 446 6902
+ 6844 440
+ 6904 1
= 6905 6854
imp 6906 89
all 6907
imp 6908 89
= 6847 6904
imp 6910 89
all 6911
imp 6912 89
+ 6864 4120
= 6867 6914
imp 6915 89
all 6916
imp 6917 89
+ 6914 1
= 6919 5
imp 6920 89
all 6921
imp 6922 89
imp 6923 6882
imp 6918 6924
+ 445 437
spec 6899 6926 6901
spec 6925 449 6927
+ 6844 437
+ 6929 1
= 6930 6904
imp 6931 89
all 6932
imp 6933 89
= 6847 6929
imp 6935 89
all 6936
imp 6937 89
+ 6864 440
= 6867 6939
imp 6940 89
all 6941
imp 6942 89
+ 6939 1
= 6944 5
imp 6945 89
all 6946
imp 6947 89
imp 6948 6882
imp 6943 6949
+ 445 350
spec 6899 6951 6901
spec 6950 6926 6952
= 6900 6951
= 6846 1
imp 6955 6882
spec 115 6900 1039
spec 6956 6951 6957
= 1 6929
addS 445 117
law 6960
refl 6951
law 6962
subst 6959 6951 6900 6961 6963
mp 6954 6958 6964
mp 6938 6953 6965
+ 6844 1
= 6967 6844
imp 6968 89
all 6969
imp 6970 89
+ 6864 1
= 6972 6864
imp 6973 89
all 6974
imp 6975 89
+ 6864 5
= 6944 6977
imp 6978 89
all 6979
imp 6980 89
imp 6820 6981
imp 6976 6982
+ 6885 1
= 6984 6885
imp 6985 89
all 6986
imp 6987 89
+ 6885 17
+ 6989 1
+ 6885 5
= 6990 6991
imp 6992 89
all 6993
imp 6994 89
imp 113 6995
imp 6988 6996
all 6997
s 2722
* 6999 439
+ 7000 1
= 7001 117
imp 7002 89
all 7003
imp 7004 89
+ 7000 17
+ 7006 1
= 7007 140
imp 7008 89
all 7009
imp 7010 89
imp 113 7011
imp 7005 7012
all 7013
all 7014
spec 149 445 1039
spec 7015 445 7016
spec 6998 350 7017
spec 6983 437 7018
spec 97 445 1039
mp 6971 7019 7020
mp 444 7021 1039
mp 6934 6966 7022
mp 6913 6928 7023
+ 6853 1
= 7025 6854
imp 7026 89
all 7027
imp 7028 89
= 6905 6853
imp 7030 89
all 7031
imp 7032 89
= 6919 6868
imp 7034 89
all 7035
imp 7036 89
+ 6868 1
= 7038 5
imp 7039 89
all 7040
imp 7041 89
imp 7042 6923
imp 7037 7043
+ 6885 6729
+ 7045 1
= 7046 17
imp 7047 89
all 7048
imp 7049 89
= 7046 5
imp 7051 89
all 7052
imp 7053 89
imp 113 7054
imp 7050 7055
all 7056
spec 130 6926 1039
spec 7057 448 7058
spec 7044 449 7059
* 440 173
+ 7061 1
= 7062 6853
imp 7063 89
all 7064
imp 7065 89
= 6905 7061
imp 7067 89
all 7068
imp 7069 89
* 4120 350
= 6919 7071
imp 7072 89
all 7073
imp 7074 89
+ 7071 1
= 7076 5
imp 7077 89
all 7078
imp 7079 89
imp 7080 6923
imp 7075 7081
* 437 6
spec 7057 7083 7058
spec 7082 448 7084
= 6926 7083
= 6904 1
imp 7087 6923
spec 115 6926 1039
spec 7088 7083 7089
= 1 7061
mulS 437 5
law 7092
refl 7083
law 7094
subst 7091 7083 6926 7093 7095
mp 7086 7090 7096
mp 7070 7085 7097
= 4099 440
imp 7099 89
all 7100
imp 7101 89
= 4121 4120
imp 7103 89
all 7104
imp 7105 89
* 4120 5
= 7076 7107
imp 7108 89
all 7109
imp 7110 89
imp 5290 7111
imp 7106 7112
= 6730 6729
imp 7114 89
all 7115
imp 7116 89
* 6729 17
+ 7118 1
* 6729 5
= 7119 7120
imp 7121 89
all 7122
imp 7123 89
imp 113 7124
imp 7117 7125
all 7126
+ 6999 1
= 7128 117
imp 7129 89
all 7130
imp 7131 89
* 6999 17
+ 7133 1
= 7134 153
imp 7135 89
all 7136
imp 7137 89
imp 113 7138
imp 7132 7139
all 7140
all 7141
spec 162 437 1039
spec 7142 437 7143
spec 7127 6 7144
spec 7113 1 7145
spec 97 437 1039
mp 7102 7146 7147
mp 191 7148 1039
mp 7066 7098 7149
mp 7033 7060 7150
= 449 449
spec 7027 17 1039
refl 449
law 7154
mp 7152 7153 7155
intro 7156
mp 7029 7151 7157
mp 6909 7024 7158
mp 6863 6903 7159
= 449 446
= 6854 1
imp 7162 6878
spec 115 449 1039
spec 7163 446 7164
= 1 6845
refl 446
law 7167
subst 7166 446 439 1039 7168
subst 7162 439 446 7169 1039
mp 7161 7165 7170
mp 6859 7160 7171
mp 6851 6852 7172
intro 7173
imp 209 89
spec 435 1 1039
spec 434 5 7176
mp 7175 7177 1039
mp 191 7174 7178
intro 7179
dne 7180
intro 7181
intro 7182
intro 7183
gen 7184
gen 7185
gen 7186
gen 7187
gen 7188
gen 7189
mp 459 6843 7190
intro 7191
imp 248 89
spec 215 1 1039
spec 214 5 7194
imp 5415 5255
spec 211 5 1039
spec 7196 1 7197
mp 205 7198 1039
mp 209 7195 7199
spec 6035 1 6036
subst 248 1 5 1039 3414
mp 109 7201 7202
mp 113 1039 7203
intro 7204
mp 7193 7200 7205
intro 7206
gen 7207
gen 7208
mp 436 7192 7209
intro 7210
imp 6275 89
imp 479 89
all 7213
imp 7214 89
imp 3722 7215
imp 7216 89
imp 3718 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
spec 7220 5 1039
imp 403 6410
imp 479 6339
all 7225
imp 6139 6353
all 7227
all 7228
spec 414 117 1039
spec 7229 17 7230
spec 7226 5 7231
spec 7224 1 7232
mp 377 7233 1039
mp 410 7223 7234
intro 7235
mp 7222 1039 7236
intro 7237
gen 7238
mp 379 1039 7239
intro 7240
dne 7241
mp 7212 1039 7242
intro 7243
gen 7244
mp 382 6101 7245
intro 7246
dne 7247
mp 427 1039 7248
intro 7249
imp 196 3990
+ 4045 1
= 7252 17
imp 7253 89
imp 433 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 347 7259
imp 7260 89
imp 7251 7261
imp 7262 89
spec 425 0 1039
mp 7251 1039 4042
mp 7260 7265 6199
intro 7266
mp 7263 7264 7267
intro 7268
mp 427 1039 7269
intro 7270
mp 197 7250 7271
intro 7272
dne 7273
gen 7274
gen 7275
mp 429 7211 7276
intro 7277
mp 389 1039 6239
spec 404 1 1039
mp 377 7280 1039
intro 7281
intro 7282
mp 407 7279 7283
intro 7284
intro 7285
gen 7286
gen 7287
gen 7288
gen 7289
mp 415 7278 7290
intro 7291
spec 348 1 1039
mp 347 7293 1039
imp 6269 89
all 7295
imp 7296 89
imp 6282 89
all 7298
imp 7299 89
subst 520 5 198 1039 4684
= 7 173
imp 7302 89
all 7303
imp 7304 89
+ 6656 5
= 7306 132
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 89
all 7314
spec 367 1 1039
spec 366 17 7316
= 7 437
imp 7318 89
all 7319
imp 7320 89
+ 6667 1
= 7322 439
imp 7323 89
imp 7321 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 7 440
imp 7333 89
all 7334
imp 7335 89
+ 445 1
= 7337 734
imp 7338 89
imp 7336 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
spec 7345 1 1039
= 174 350
imp 7349 89
all 7350
imp 7351 89
imp 7352 7308
imp 7353 89
spec 7327 5 1039
mp 7352 1039 1039
mp 7307 7356 1039
intro 7357
mp 7354 7355 7358
intro 7359
mp 7329 7348 7360
intro 7361
mp 7347 1039 7362
intro 7363
gen 7364
mp 7309 1039 7365
intro 7366
dne 7367
intro 7368
mp 7310 1039 1039
intro 7370
intro 7371
mp 7312 1039 7372
intro 7373
dne 7374
mp 7310 7369 7375
intro 7376
mp 7305 1039 1039
intro 7378
intro 7379
mp 7312 1039 7380
intro 7381
dne 7382
mp 7305 7377 7383
intro 7384
mp 7313 7385 1039
mp 7332 1039 7386
intro 7387
gen 7388
mp 7315 7317 7389
intro 7390
dne 7391
subst 7300 198 5 7301 7392
mp 7297 1039 7393
intro 7394
gen 7395
mp 201 7294 7396
intro 7397
dne 7398
intro 7399
gen 7400
gen 7401
mp 386 7292 7402
intro 7403
= 356 173
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 354 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 366 7414
all 7415
= 7306 0
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7305 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
ind 366
+ 58 0
= 7428 0
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 245 7433
imp 7434 89
spec 7424 0 1039
spec 245 1 1039
mp 245 1039 7437
* 198 0
+ 7439 0
= 7440 0
spec 7430 0 1039
* 6 0
+ 7443 0
= 7444 1
mul0 198
law 7446
add0 7439
law 7448
subst 7445 7439 0 7447 7449
mp 7441 7442 7450
intro 7451
mp 7432 7438 7452
intro 7453
mp 7435 7436 7454
intro 7455
mp 7426 7427 7456
+ 448 5
= 7458 350
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7321 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
mp 360 1039 1039
intro 7469
intro 7470
mp 362 1039 7471
intro 7472
dne 7473
* 440 1
+ 7475 5
= 7476 437
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7336 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
= 6 350
imp 7487 89
s 173
+ 7489 1
= 7490 437
imp 7491 89
all 7492
imp 7493 89
+ 448 173
= 7495 350
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
spec 7484 6 1039
= 174 437
imp 7504 89
all 7505
imp 7506 89
= 173 1
imp 7508 89
s 350
+ 7510 1
= 7511 5
imp 7512 89
all 7513
imp 7514 89
imp 7509 7515
imp 5290 7516
spec 215 6 1039
spec 7517 350 7518
mp 7507 7519 1039
mp 7488 7520 1039
mp 7494 1039 7521
+ 355 6
= 7523 173
spec 7497 1 1039
+ 445 173
= 7526 1
s 356
+ 445 17
s 7529
= 7530 198
refl 7528
law 7532
subst 7531 356 17 1039 7533
addS 355 5
law 7535
subst 7527 7528 173 7534 7536
mp 7524 7525 7537
intro 7538
mp 7499 7522 7539
intro 7540
mp 7502 7503 7541
intro 7542
mp 7486 1039 7543
intro 7544
+ 448 0
= 7546 350
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 3599 7551
imp 7552 89
spec 7484 0 1039
spec 245 117 1039
mp 3599 1039 7555
* 350 198
+ 7557 0
= 7558 173
spec 7548 198 1039
+ 7083 0
= 7561 1
+ 355 350
= 6926 1
+ 64 1
+ 64 173
= 7565 7566
= 1 437
= 1 173
refl 6
law 7570
subst 7569 6 350 1039 7571
refl 350
law 7573
subst 7568 350 6 7572 7574
+ 58 6
refl 7576
law 7577
subst 7567 6 350 7575 7578
subst 7564 7523 173 7537 7579
mulS 350 1
law 7581
add0 7557
law 7583
subst 7562 7557 7563 7582 7584
subst 7562 7563 173 7580 7585
mp 7559 7560 7586
intro 7587
mp 7550 7556 7588
intro 7589
mp 7553 7554 7590
intro 7591
mp 7486 1039 7592
intro 7593
mp 7488 7545 7594
intro 7595
dne 7596
mp 7486 1039 7597
intro 7598
gen 7599
mp 359 7474 7600
intro 7601
dne 7602
intro 7603
mp 354 1039 1039
intro 7605
intro 7606
mp 362 1039 7607
intro 7608
dne 7609
mp 354 7604 7610
mp 7468 1039 7611
intro 7612
gen 7613
mp 365 1039 7614
intro 7615
dne 7616
intro 7617
gen 7618
mp 7416 7457 7619
gen 7620
mp 368 7404 7621
intro 7622
spec 203 1 1039
mp 197 7624 6197
intro 7625
gen 7626
mp 349 7623 7627
intro 7628
= 649 5323
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
= 1467 4383
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
spec 7641 1 1039
= 323 321
spec 7631 5 1039
+ 132 2790
= 1 7647
refl 321
law 7649
subst 7648 321 323 1039 7650
mp 7645 7646 7651
intro 7652
mp 7633 7644 7653
intro 7654
mp 7643 1039 7655
intro 7656
gen 7657
mp 326 1039 7658
intro 7659
dne 7660
mp 7636 1039 7661
intro 7662
gen 7663
mp 329 1039 7664
intro 7665
dne 7666
intro 7667
gen 7668
gen 7669
gen 7670
mp 343 7629 7671
intro 7672
= 322 117
imp 7674 89
all 7675
imp 7676 89
+ 117 151
= 322 7678
imp 7679 89
all 7680
imp 7681 89
= 322 151
imp 7683 89
all 7684
imp 7685 89
= 571 1508
imp 7687 89
all 7688
imp 7689 89
= 571 132
imp 7691 89
all 7692
imp 7693 89
imp 7690 7694
imp 5553 7695
= 737 18
imp 7697 89
all 7698
imp 7699 89
= 737 17
imp 7701 89
all 7702
imp 7703 89
imp 7700 7704
imp 5594 7705
all 7706
spec 302 117 1039
spec 7707 17 7708
spec 7696 153 7709
= 153 153
spec 7684 5 1039
refl 153
law 7713
mp 7711 7712 7714
intro 7715
mp 7686 7710 7716
= 281 304
spec 7680 1 1039
= 320 1
= 1 7678
refl 304
law 7722
subst 7721 304 305 1039 7723
+ 0 320
= 1 7725
= 7725 1
+ 0 2303
spec 3 2303 1039
= 7725 2
spec 3207 1 3208
refl 305
law 7732
subst 7730 281 2303 7731 7733
subst 7727 7728 2303 7729 7734
subst 7726 305 2303 7735 7733
subst 7720 2303 305 7736 7731
subst 7720 305 304 7724 7737
mp 7718 7719 7738
intro 7739
mp 7682 7717 7740
mp 7677 1039 7741
intro 7742
gen 7743
mp 308 1039 7744
intro 7745
dne 7746
mp 285 1039 7747
intro 7748
gen 7749
mp 311 1039 7750
intro 7751
dne 7752
intro 7753
gen 7754
gen 7755
mp 319 7673 7756
intro 7757
= 281 5352
imp 7759 89
all 7760
imp 7761 89
= 322 17
imp 7763 89
all 7764
imp 7765 89
= 322 18
imp 7767 89
all 7768
imp 7769 89
imp 7770 3961
imp 7766 7771
= 571 17
imp 7773 89
all 7774
imp 7775 89
= 571 18
imp 7777 89
all 7778
imp 7779 89
imp 7780 5553
imp 7776 7781
all 7782
spec 297 17 1039
spec 7783 1 7784
spec 7772 5 7785
mp 293 7786 1039
spec 5304 1 6373
subst 3961 8 13 7788 1039
mp 7762 7787 7789
intro 7790
intro 7791
gen 7792
gen 7793
gen 7794
mp 303 7758 7795
intro 7796
= 322 602
imp 7798 89
all 7799
= 571 117
imp 7801 89
all 7802
imp 7803 89
+ 1228 1
= 7805 132
imp 7806 89
all 7807
imp 7808 89
spec 92 132 1039
subst 5594 0 17 6235 7810
intro 7811
= 118 0
imp 7813 89
all 7814
imp 7815 89
spec 279 17 1039
+ 0 132
= 1505 7818
imp 7819 89
all 7820
imp 7821 89
+ 0 5
= 1509 7823
imp 7824 89
all 7825
imp 7826 89
= 133 0
imp 7828 89
all 7829
imp 7830 89
imp 7827 7831
+ 5522 1
= 7833 18
imp 7834 89
all 7835
imp 7836 89
imp 7837 5961
all 7838
spec 171 17 1039
spec 7839 0 7840
spec 7832 117 7841
= 7805 7818
imp 7843 89
all 7844
imp 7845 89
= 1505 1228
imp 7847 89
all 7848
imp 7849 89
= 5468 1253
imp 7851 89
all 7852
imp 7853 89
+ 1253 1
= 7855 5
imp 7856 89
all 7857
imp 7858 89
imp 7859 5480
imp 7854 7860
+ 0 117
spec 5495 602 5496
spec 7861 7862 7863
= 570 602
= 1476 1
imp 7866 5480
spec 115 570 1039
spec 7867 602 7868
= 1 1228
refl 602
law 7871
subst 7870 602 570 1528 7872
mp 7865 7869 7873
mp 7850 7864 7874
= 133 7818
imp 7876 89
all 7877
imp 7878 89
= 7855 439
imp 7880 89
all 7881
imp 7882 89
imp 5510 7859
imp 7883 7884
+ 734 439
+ 7886 1
= 7887 17
imp 7888 89
all 7889
imp 7890 89
= 7887 5
imp 7892 89
all 7893
imp 7894 89
imp 113 7895
imp 7891 7896
all 7897
spec 130 602 1039
spec 7898 117 7899
spec 7885 7862 7900
mp 7809 7901 1039
= 117 7862
imp 4114 5510
spec 115 117 1039
spec 7904 7862 7905
= 1 7818
spec 3 117 1039
refl 7862
law 7909
subst 7907 7862 117 7908 7910
mp 7903 7906 7911
mp 7879 7902 7912
mp 7846 7875 7913
mp 7822 7842 7914
mp 7816 7817 7915
mp 387 7812 7916
intro 7917
= 4109 132
imp 7919 89
all 7920
imp 7921 89
= 7805 568
imp 7923 89
all 7924
imp 7925 89
= 7855 1453
imp 7927 89
all 7928
imp 7929 89
+ 1453 1
= 7931 5
imp 7932 89
all 7933
imp 7934 89
imp 7935 7859
imp 7930 7936
spec 7898 322 7899
spec 7937 117 7938
= 602 322
= 1228 1
imp 7941 7859
spec 115 602 1039
spec 7942 322 7943
= 1 568
refl 322
law 7946
subst 7945 322 602 1039 7947
mp 7940 7944 7948
mp 7926 7939 7949
= 6066 132
imp 7951 89
all 7952
imp 7953 89
= 4109 2790
imp 7955 89
all 7956
imp 7957 89
= 7931 2609
imp 7959 89
all 7960
imp 7961 89
+ 2609 1
= 7963 5
imp 7964 89
all 7965
imp 7966 89
imp 7967 7935
imp 7962 7968
+ 1706 1
= 7970 17
imp 7971 89
all 7972
imp 7973 89
= 7970 5
imp 7975 89
all 7976
imp 7977 89
imp 113 7978
imp 7974 7979
all 7980
spec 130 322 1039
spec 7981 320 7982
spec 7969 117 7983
= 4869 734
imp 7985 89
all 7986
imp 7987 89
= 7931 735
imp 7989 89
all 7990
imp 7991 89
imp 113 7992
imp 7988 7993
= 5115 1441
imp 7995 89
all 7996
imp 7997 89
+ 2808 1
= 7999 1442
imp 8000 89
all 8001
imp 8002 89
imp 113 8003
imp 7998 8004
all 8005
= 5170 117
imp 8007 89
all 8008
imp 8009 89
+ 4826 1
= 8011 153
imp 8012 89
all 8013
imp 8014 89
imp 113 8015
imp 8010 8016
all 8017
all 8018
spec 162 132 1039
spec 8019 132 8020
spec 8006 1 8021
spec 7994 5 8022
spec 97 132 1039
mp 5520 8023 8024
mp 209 8025 7199
mp 7958 7984 8026
= 320 117
= 2790 1
imp 8029 7967
spec 115 320 1039
spec 8030 117 8031
mp 8028 8032 1039
mp 7954 8027 8033
mp 7922 7950 8034
mp 7809 7918 8035
mp 7804 1039 8036
intro 8037
= 737 132
imp 8039 89
all 8040
imp 8041 89
spec 8040 1 1039
= 5323 1228
= 1526 1498
= 735 132
imp 8045 8046
+ 1 2808
= 8048 13
= 2808 5
imp 8049 8050
all 8051
spec 46 571 1039
spec 8052 117 8053
spec 8047 132 8054
= 736 1
+ 2790 571
+ 2609 735
= 8058 1
* 439 25
* 734 140
= 8061 1
= 8061 737
refl 8060
law 8064
subst 8063 25 5 1039 8065
subst 8062 568 1228 1039 8066
= 1 8061
* 734 118
+ 2609 737
= 8069 8070
* 1441 8
+ 1442 1444
= 8072 8073
all 8074
spec 74 439 1039
spec 8075 17 8076
spec 8071 1 8077
subst 8068 8060 8057 8078 8065
subst 8059 8060 1228 8067 8079
= 736 1526
= 1 2609
refl 2790
law 8083
subst 8082 2790 132 1039 8084
refl 5323
law 8086
subst 8081 132 2790 8085 8087
subst 8056 8057 1228 8080 8088
mp 8044 8055 8089
mp 7801 8043 8090
intro 8091
mp 8042 1039 8092
intro 8093
gen 8094
mp 112 1039 8095
intro 8096
dne 8097
mp 7804 1039 8098
intro 8099
mp 205 8038 8100
intro 8101
dne 8102
mp 7804 1039 8103
intro 8104
gen 8105
mp 7800 1039 8106
intro 8107
dne 8108
mp 7766 1039 8109
intro 8110
gen 8111
mp 284 1039 8112
intro 8113
dne 8114
intro 8115
intro 8116
gen 8117
gen 8118
gen 8119
mp 298 7797 8120
intro 8121
spec 219 1 1039
spec 218 0 8123
mp 278 8124 1039
mp 102 8125 5976
intro 8126
gen 8127
mp 280 8122 8128
intro 8129
= 8 51
imp 8131 89
all 8132
imp 8133 89
spec 218 51 8123
spec 239 1 1039
spec 238 51 8136
mp 266 1039 1039
intro 8138
intro 8139
mp 268 1039 8140
intro 8141
dne 8142
spec 245 51 1039
mp 253 8143 8144
mp 257 1039 1039
intro 8146
intro 8147
mp 264 8145 8148
intro 8149
dne 8150
mp 257 8137 8151
mp 8134 8135 8152
mp 347 8153 5981
intro 8154
intro 8155
gen 8156
gen 8157
mp 274 8130 8158
intro 8159
gen 6223
mp 246 8160 8161
intro 8162
+ 17 51
+ 8164 1
= 8165 1012
imp 8166 89
all 8167
imp 8168 89
= 1509 18
imp 8170 89
all 8171
imp 8172 89
imp 8173 5445
all 8174
spec 171 5 1039
spec 8175 1 8176
spec 169 51 8177
= 174 1012
imp 8179 89
all 8180
imp 8181 89
= 8165 173
imp 8183 89
all 8184
imp 8185 89
+ 117 51
+ 8187 1
= 8188 350
imp 8189 89
all 8190
imp 8191 89
= 8188 5
imp 8193 89
all 8194
imp 8195 89
imp 5290 8196
imp 8192 8197
+ 132 51
+ 8199 1
= 8200 17
imp 8201 89
all 8202
imp 8203 89
= 8200 5
imp 8205 89
all 8206
imp 8207 89
imp 113 8208
imp 8204 8209
all 8210
spec 130 1012 1039
spec 8211 6 8212
spec 8198 1037 8213
= 1012 6
= 8164 1
imp 8216 8196
spec 115 1012 1039
spec 8217 6 8218
spec 5304 51 6373
= 1 8164
s 5723
s 4704
= 8223 198
refl 8222
law 8225
subst 8224 5723 5 5726 8226
addS 5 0
law 8228
subst 8216 8222 6 8227 8229
refl 1012
law 8231
subst 8221 1012 6 8230 8232
subst 7508 1012 2349 8220 8233
subst 7569 6 2349 8234 7571
subst 8216 2349 6 8235 8220
mp 8215 8219 8236
mp 8186 8214 8237
= 7 1012
imp 8239 89
all 8240
imp 8241 89
imp 191 5290
imp 6636 8243
spec 5299 198 5300
spec 8244 1037 8245
mp 178 8246 1039
= 198 1037
= 6 1
imp 8249 191
spec 115 198 1039
spec 8250 1037 8251
= 1 1012
spec 15 1 1039
spec 14 51 8254
refl 1037
law 8256
subst 8253 1037 241 8255 8257
= 1012 1
s 2196
= 8222 198
add0 1
law 8262
refl 8260
law 8264
subst 8261 2196 1 8263 8265
addS 1 0
law 8267
subst 8259 8260 198 8266 8268
subst 8253 1037 198 8269 8257
subst 8249 1037 241 8255 8270
subst 8249 241 1037 8258 8271
mp 8248 8252 8272
mp 8242 8247 8273
mp 8182 8238 8274
mp 8169 8178 8275
intro 8276
gen 8277
gen 8278
mp 240 8163 8279
intro 8280
spec 1803 1 1039
subst 520 5 221 1039 4684
subst 2327 221 5 8283 2362
mp 228 8282 8284
intro 8285
mp 1805 1039 8286
intro 8287
gen 8288
mp 224 1039 8289
intro 8290
dne 8291
intro 8292
mp 232 1039 8293
spec 943 1 1039
= 1 960
subst 8296 227 5 1039 2360
subst 481 227 221 2362 8297
mp 222 8295 8298
intro 8299
mp 945 1039 8300
intro 8301
gen 8302
mp 230 1039 8303
intro 8304
dne 8305
intro 8306
mp 233 8294 8307
intro 8308
gen 8309
mp 237 8281 8310
intro 8311
spec 5299 1 5300
spec 5354 5 8313
imp 482 5290
imp 126 8315
spec 215 5 1039
spec 8316 1 8317
mp 113 8318 1039
mp 192 8319 1039
mp 191 8314 8320
mp 209 8321 1039
mp 5379 5380 8322
intro 8323
dne 8324
intro 8325
intro 8326
gen 8327
gen 8328
mp 220 8312 8329
intro 8330
mp 197 7624 1039
= 438 117
imp 8333 89
all 8334
imp 8335 89
spec 8334 1 1039
+ 437 5
= 8338 1
= 1 138
refl 140
law 8341
subst 8340 140 17 1039 8342
subst 493 17 140 8343 6234
= 8338 133
+ 51 1558
+ 117 198
+ 132 6
= 1 8348
= 8348 1
+ 117 241
+ 132 2349
= 8352 1
+ 51 118
+ 51 1508
= 8355 241
spec 1499 1 1500
refl 8354
law 8358
subst 8356 118 1558 8357 8359
+ 132 241
+ 51 133
= 8361 8362
+ 439 8
+ 5 1589
= 8364 8365
all 8366
spec 34 117 1039
spec 8367 51 8368
spec 8363 1 8369
subst 8353 8354 8346 8360 8370
= 8348 133
refl 8347
law 8373
subst 8372 198 241 8271 8374
subst 8350 8351 8346 8371 8375
subst 8349 8347 8346 8376 8374
+ 51 117
+ 8378 1
+ 51 132
+ 8380 5
= 8381 1
+ 8380 1
= 8383 8362
+ 2349 1
+ 51 8
= 8385 8386
all 8387
spec 23 51 1039
spec 8388 117 8389
spec 8384 1 8390
subst 8382 8354 8346 8360 8391
= 8338 13
= 437 1
spec 1499 51 1500
= 1 8199
= 8199 1
s 4715
s 5758
= 8399 198
refl 8398
law 8401
subst 8400 4715 117 4717 8402
addS 117 0
law 8404
subst 8397 8398 350 8403 8405
refl 8187
law 8407
subst 8396 8187 350 8406 8408
subst 8394 8187 8378 8395 8409
refl 460
law 8411
subst 8393 350 8378 8410 8412
subst 8339 8379 8346 8392 8413
subst 8339 8346 8347 8377 8414
subst 8345 198 5 7301 8415
subst 8339 140 17 8344 8416
mp 3472 8337 8417
intro 8418
mp 8336 1039 8419
intro 8420
gen 8421
mp 201 8332 8422
intro 8423
dne 8424
mp 3475 1039 8425
intro 8426
= 117 118
subst 8428 0 1 5635 5641
subst 5627 25 5 1039 8429
mp 37 1039 8430
intro 8431
dne 8432
mp 3475 1039 8433
intro 8434
mp 197 8427 8435
intro 8436
dne 8437
mp 3475 1039 8438
intro 8439
gen 8440
mp 112 1039 8441
intro 8442
dne 8443
intro 8444
intro 8445
gen 8446
gen 8447
mp 216 8331 8448
intro 8449
imp 191 89
= 8 173
imp 8452 89
all 8453
imp 8454 89
imp 8451 8455
all 8456
imp 211 8457
all 8458
imp 102 89
imp 8460 278
all 8461
ind 211
mp 102 1039 5976
intro 8464
dne 8465
intro 8466
gen 8467
mp 8462 8463 8468
= 25 350
imp 8470 89
all 8471
imp 8472 89
= 8 437
imp 8474 89
all 8475
imp 8476 89
spec 180 1 1039
spec 179 17 8478
imp 5286 89
imp 8480 6645
spec 8481 1 1039
imp 5286 6604
spec 180 17 1039
spec 8483 1 8484
mp 126 8485 1039
subst 3603 198 5 7301 8486
mp 3475 1039 8487
intro 8488
mp 5415 8482 8489
mp 5255 8479 8490
subst 8477 198 5 7301 8491
mp 8473 1039 8492
intro 8493
gen 8494
mp 201 8332 8495
intro 8496
dne 8497
mp 8455 1039 8498
intro 8499
= 8 350
imp 8501 89
all 8502
imp 8503 89
spec 102 6 1039
subst 8504 0 1 5635 8505
mp 8455 1039 8506
intro 8507
mp 197 8500 8508
intro 8509
dne 8510
intro 8511
gen 8512
intro 8513
gen 8514
mp 8459 8469 8515
mp 212 8450 8516
intro 8517
= 198 0
imp 8519 89
= 6 198
imp 8521 89
all 8522
imp 8523 89
imp 8520 8524
imp 203 8525
all 8526
imp 3990 89
= 0 198
imp 8529 89
all 8530
imp 8531 89
imp 8528 8532
ind 203
mp 3990 1039 4041
intro 8535
dne 8536
intro 8537
mp 8533 8534 8538
= 198 198
spec 8522 1 1039
refl 198
law 8542
mp 8540 8541 8543
intro 8544
intro 8545
intro 8546
gen 8547
mp 8527 8539 8548
mp 204 8518 8549
intro 8550
mp 191 8314 1039
spec 115 1 1039
spec 114 5 8553
mp 248 8554 4685
mp 209 8552 8555
mp 5379 5380 8556
intro 8557
intro 8558
gen 8559
gen 8560
mp 195 8551 8561
intro 8562
nz 1
law 8564
+ 5 198
= 8566 5723
+ 1 6
= 8568 2196
= 6 0
imp 8569 8570
+ 1 173
= 8572 13
= 173 5
imp 8573 8574
all 8575
spec 46 198 1039
spec 8576 0 8577
spec 8571 5 8578
+ 17 6
= 8580 1
+ 173 5
= 8582 1
subst 8583 5 5723 5729 1039
+ 51 13
= 1 8582
+ 51 17
+ 8587 5
= 8588 1
+ 51 18
= 8590 241
refl 8386
law 8592
subst 8591 8 13 7788 8593
+ 8587 1
+ 51 25
= 8595 8596
spec 8388 5 8389
spec 8597 1 8598
subst 8589 8386 8585 8594 8599
= 8582 13
refl 7
law 8602
subst 8601 6 2349 8234 8603
subst 8583 8385 8585 8600 8604
subst 8586 7 8585 8605 8603
+ 5 241
+ 17 2349
= 8608 1
+ 17 241
= 8610 8596
+ 117 8
+ 5 118
= 8612 8613
all 8614
spec 34 5 1039
spec 8615 51 8616
spec 8611 1 8617
subst 8609 8386 8585 8594 8618
= 8580 25
refl 8566
law 8621
subst 8620 198 241 8271 8622
subst 8581 8607 8585 8619 8623
subst 8581 8585 7 8606 8624
subst 8581 7 5723 8584 8625
mp 8567 8579 8626
mp 8519 8565 8627
mp 89 1039 8628
intro 8629
gen 8630
mp 184 1039 8631
intro 8632
dne 8633
intro 8634
gen 8635
mp 187 8563 8636
intro 8637
spec 6634 1 1039
+ 350 5
= 8640 198
subst 520 5 25 5613 4684
= 8640 1
+ 51 42
s 25
s 140
= 1 8646
= 8646 1
+ 42 51
+ 629 51
= 8650 1
+ 1 8587
= 8607 8386
spec 34 1 1039
spec 33 51 8654
spec 8653 17 8655
+ 1 8164
+ 5 8187
= 8658 8
spec 4914 51 4915
refl 8657
law 8661
subst 8659 8164 8587 8660 8662
= 5381 8613
spec 23 1 1039
spec 22 17 8665
spec 8664 51 8666
subst 8651 8657 8652 8663 8667
subst 8651 8652 8644 8656 8668
s 42
= 1 8650
+ 42 0
s 8672
+ 629 0
s 8674
= 8675 198
add0 42
law 8677
refl 8673
law 8679
subst 8676 8672 42 8678 8680
addS 42 0
law 8682
subst 8651 8673 8670 8681 8683
refl 8649
law 8685
subst 8671 8649 8670 8684 8686
= 8646 198
refl 8645
law 8689
subst 8688 25 42 4916 8690
subst 8648 8670 8649 8687 8691
subst 8648 8649 8644 8669 8692
subst 8647 8645 8644 8693 8690
+ 8378 5
= 8695 1
+ 51 140
= 8697 241
refl 8596
law 8699
subst 8698 25 42 4916 8700
= 8379 8354
spec 8388 17 8389
spec 8702 1 8703
subst 8696 8596 8644 8701 8704
= 8640 13
= 350 1
= 1 8187
= 8187 1
= 8398 198
refl 8223
law 8711
subst 8710 4704 17 4706 8712
addS 17 0
law 8714
subst 8709 8223 173 8713 8715
refl 8164
law 8717
subst 8708 8164 173 8716 8718
subst 8707 8164 8587 8660 8719
refl 174
law 8721
subst 8706 173 8587 8720 8722
subst 8643 8595 8644 8705 8723
subst 8643 8644 8645 8694 8724
subst 8641 25 5 8642 8725
mp 175 8639 8726
intro 8727
mp 6636 1039 8728
intro 8729
gen 8730
mp 112 1039 8731
intro 8732
dne 8733
intro 8734
gen 8735
gen 8736
mp 181 8638 8737
intro 8738
spec 135 1 1039
+ 118 5
= 8741 18
= 1509 118
= 1508 117
imp 8743 8744
= 5521 8
= 1187 5
imp 8746 8747
all 8748
spec 40 118 1039
spec 8749 17 8750
spec 8745 5 8751
+ 1508 17
= 8753 1
+ 1 629
+ 138 5
= 1 8756
= 8756 1
+ 567 5
= 8759 1
+ 5 1558
spec 8615 1 8616
spec 32 117 8762
+ 17 1508
= 8764 25
refl 8613
law 8766
subst 8765 118 1558 8357 8767
+ 17 133
= 5390 8769
= 164 8612
all 8771
spec 23 5 1039
spec 8772 117 8773
spec 8770 1 8774
subst 8760 8613 8761 8768 8775
subst 8760 8761 8755 8763 8776
= 8756 13
refl 164
law 8779
subst 8778 140 629 5205 8780
subst 8758 5381 8755 8777 8781
subst 8757 164 8755 8782 8780
+ 1558 5
+ 5260 17
= 8785 1
+ 1 140
+ 5 138
= 8788 8
refl 8787
law 8790
subst 8789 140 629 5205 8791
+ 5260 1
= 8793 1487
spec 22 117 8665
spec 8794 5 8795
subst 8786 8787 8755 8792 8796
= 8753 42
refl 8741
law 8799
subst 8798 118 1558 8357 8800
subst 8754 8784 8755 8797 8801
subst 8754 8755 164 8783 8802
subst 8754 164 18 1039 8803
mp 8742 8752 8804
mp 119 8740 8805
intro 8806
mp 137 1039 8807
intro 8808
gen 8809
mp 167 1039 8810
intro 8811
dne 8812
intro 8813
gen 8814
gen 8815
gen 8816
mp 172 8739 8817
intro 8818
+ 888 1
= 8820 151
imp 8821 89
all 8822
imp 8823 89
+ 2693 1
= 8825 888
imp 8826 89
all 8827
imp 8828 89
+ 2281 322
+ 888 8830
= 8831 151
spec 8827 8830 1039
+ 863 64
+ 2693 8834
= 8835 2303
= 1 5534
refl 5522
law 8838
subst 8837 5522 132 1039 8839
subst 3556 132 5522 8840 6764
* 5534 5
+ 863 8842
+ 2693 8843
* 5534 1
= 8844 8845
= 1 1508
refl 118
law 8848
subst 8847 118 17 1039 8849
subst 493 17 118 8850 6234
= 8844 1
+ 2281 2904
+ 1470 8853
+ 64 8854
* 5522 118
* 5534 1508
= 1 8857
= 8857 1
* 5267 1558
+ 17 734
* 8861 5260
= 8862 1
+ 64 2281
+ 1470 2904
+ 8864 8865
+ 2414 863
+ 1477 2915
+ 8867 8868
= 8869 1
+ 2281 8865
+ 64 8871
+ 863 8868
+ 2414 8873
= 8874 2446
+ 863 1482
+ 863 1
+ 1477 8877
= 8876 8878
+ 2904 8
+ 5 3113
= 8880 8881
all 8882
spec 34 2281 1039
spec 8883 1470 8884
spec 8879 2904 8885
refl 8872
law 8887
subst 8875 8871 8854 8886 8888
+ 8867 1
+ 2414 8877
= 8890 8891
+ 865 5
+ 8893 1
+ 865 8
= 8894 8895
all 8896
spec 23 64 1039
spec 8897 2281 8898
spec 8892 8865 8899
subst 8870 8872 8855 8889 8900
* 5 1558
* 439 1558
+ 8902 8903
* 17 5260
* 734 5260
+ 8905 8906
= 8907 1
+ 8864 8903
+ 8867 8906
= 8910 8890
= 8906 1
+ 571 888
+ 735 2693
= 8914 1
+ 1470 888
+ 1477 2693
= 8917 1482
spec 1520 117 1521
refl 8916
law 8920
subst 8918 888 2904 8919 8921
+ 1 2693
= 8914 8923
refl 8913
law 8925
subst 8924 571 1470 1522 8926
subst 8915 8916 8865 8922 8927
* 734 8
+ 735 737
= 8929 8930
spec 8075 1 8076
spec 8931 117 8932
subst 8912 8913 8865 8928 8933
refl 8909
law 8935
subst 8911 8903 8865 8934 8936
+ 1 8906
= 8907 8938
= 8905 1
+ 59 2281
+ 69 863
+ 1 863
= 8942 8943
= 70 2277
spec 66 5 1039
spec 8945 1 8946
refl 8941
law 8948
subst 8944 59 64 8947 8949
all 2318
spec 74 5 1039
spec 8951 1 8952
spec 72 117 8953
subst 8940 8941 8864 8950 8954
refl 8904
law 8956
subst 8939 8902 8864 8955 8957
subst 8908 8909 8866 8937 8958
* 8861 1
+ 70 737
= 8960 8961
* 140 1
+ 281 59
= 8963 8964
all 8965
spec 80 5 1039
spec 8966 439 8967
spec 8962 1558 8968
subst 8863 8904 8866 8959 8969
subst 8863 8866 8855 8901 8970
* 5267 118
* 8861 1508
= 8973 8960
refl 8972
law 8975
subst 8974 118 1558 8357 8976
* 1 1508
= 8857 8978
spec 4986 5 4987
refl 8856
law 8981
subst 8979 5522 5267 8980 8982
subst 8859 8972 8860 8977 8983
subst 8859 8860 8855 8971 8984
subst 8858 8856 8855 8985 8982
+ 1470 2281
+ 64 8987
+ 2904 8988
+ 1477 863
+ 2414 8990
+ 2915 8991
= 8992 1
+ 2904 8987
+ 64 8994
+ 2915 8990
+ 2414 8996
= 8997 2446
= 8996 1
+ 2904 2281
+ 1470 9000
+ 2915 863
+ 1477 9002
= 9003 1482
+ 2915 1
+ 1 2915
= 9005 9006
spec 15 2904 1039
spec 9007 2281 9008
refl 9001
law 9010
subst 9004 9000 8853 9009 9011
+ 2915 1482
+ 1477 9005
= 9013 9014
* 439 1441
+ 9016 8
+ 9016 1
+ 5 9018
= 9017 9019
all 9020
spec 34 2904 1039
spec 9021 1470 9022
spec 9015 2281 9023
subst 8999 9001 8854 9012 9024
refl 8995
law 9026
subst 8998 8994 8854 9025 9027
+ 2915 2446
+ 2414 9005
= 9029 9030
spec 9021 64 9022
spec 9031 8987 9032
subst 8993 8995 8855 9028 9033
* 5522 1
+ 2281 9035
+ 2904 9036
+ 2915 8843
= 9038 9005
= 8843 1
+ 64 1470
+ 2281 9041
+ 2414 1477
+ 863 9043
= 9044 1
+ 2281 1470
+ 64 9046
+ 863 1477
+ 2414 9048
= 9049 2446
= 8877 8943
spec 15 2281 1039
spec 9051 1470 9052
refl 9047
law 9054
subst 9050 9046 8987 9053 9055
+ 863 2446
= 9057 8891
spec 8883 64 8884
spec 9058 1470 9059
subst 9045 9047 8988 9056 9060
= 8843 8877
= 8842 1
* 5267 1
* 8861 5
= 9065 1
+ 59 571
+ 69 735
= 9068 1
+ 64 571
+ 2414 735
= 9071 2446
refl 9070
law 9073
subst 9072 571 1470 1522 9074
= 9068 1526
refl 9067
law 9077
subst 9076 59 64 8947 9078
subst 9069 9070 9041 9075 9079
spec 8962 1 8968
subst 9066 9067 9041 9080 9081
= 8842 64
refl 9035
law 9084
subst 9083 5522 5267 8980 9085
subst 9063 9064 9041 9082 9086
refl 9036
law 9088
subst 9062 9035 9041 9087 9089
subst 9040 9042 8988 9061 9090
refl 9037
law 9092
subst 9039 9036 8988 9091 9093
+ 1 8843
= 8844 9095
+ 888 9036
refl 9097
law 9098
subst 9096 888 2904 8919 9099
subst 8852 9037 8989 9094 9100
subst 8852 8989 8855 9034 9101
subst 8852 8855 8856 8986 9102
subst 8846 118 17 8851 9103
subst 8836 5522 132 8841 9104
mp 8832 8833 9105
intro 9106
mp 8829 1039 9107
intro 9108
gen 9109
mp 121 1039 9110
intro 9111
dne 9112
mp 8824 1039 9113
intro 9114
gen 9115
mp 136 1039 9116
intro 9117
dne 9118
intro 9119
intro 9120
gen 9121
gen 9122
gen 9123
gen 9124
mp 163 8819 9125
intro 9126
+ 1430 1
= 9128 138
imp 9129 89
all 9130
imp 9131 89
+ 1440 1
= 9133 1430
imp 9134 89
all 9135
imp 9136 89
+ 1430 8
= 9138 138
spec 9135 8 1039
+ 1440 18
= 9141 1558
= 9141 5535
= 9141 1
+ 5 1623
+ 1 9145
+ 5522 118
+ 5534 1508
= 1 9148
= 9148 1
+ 5267 1558
+ 8861 5260
= 9152 1
+ 1 1623
+ 5 9154
spec 32 1623 8762
+ 439 1558
+ 5 9157
+ 734 5260
+ 17 9159
= 9160 25
= 9159 1
+ 1 1430
+ 5 1440
= 9164 8
spec 4986 117 4987
refl 9163
law 9167
subst 9165 1430 1623 9166 9168
+ 1441 8
+ 5 5115
= 9170 9171
all 9172
spec 34 439 1039
spec 9173 1 9174
spec 4871 117 9175
subst 9162 9163 9154 9169 9176
refl 9158
law 9178
subst 9161 9157 9154 9177 9179
+ 8861 1
+ 17 4869
= 9181 9182
spec 8772 439 8773
spec 9183 1558 9184
subst 9153 9158 9155 9180 9185
subst 9153 9155 9146 9156 9186
+ 5267 118
+ 8861 1508
= 9189 9181
refl 9188
law 9191
subst 9190 118 1558 8357 9192
+ 1 1508
= 9148 9194
refl 9147
law 9196
subst 9195 5522 5267 8980 9197
subst 9150 9188 9151 9193 9198
subst 9150 9151 9146 9187 9199
subst 9149 9147 9146 9200 9197
+ 1623 13
+ 5857 5352
= 9203 1
+ 1 5267
+ 117 9205
+ 5 8861
+ 132 9207
= 9208 1
+ 117 5267
+ 1 9210
+ 132 8861
+ 5 9212
= 9213 8
+ 132 25
= 9215 8769
spec 8367 5 8368
spec 9216 439 9217
refl 9211
law 9219
subst 9214 9210 9145 9218 9220
spec 8367 1 8368
spec 1488 5267 9222
subst 9209 9211 9146 9221 9223
+ 439 13
+ 117 9225
+ 734 5352
+ 132 9227
= 9228 133
= 9227 1
+ 1 5522
+ 5 5534
= 9232 8
refl 9231
law 9234
subst 9233 5522 5267 8980 9235
spec 4871 5 9175
subst 9230 9231 9205 9236 9237
refl 9226
law 9239
subst 9229 9225 9205 9238 9240
+ 5857 1
+ 132 4869
= 9242 9243
= 7833 8364
all 9245
spec 23 117 1039
spec 9246 439 9247
spec 9244 13 9248
subst 9204 9226 9206 9241 9249
subst 9204 9206 9146 9224 9250
+ 1623 8
+ 5857 18
= 9253 9242
refl 9252
law 9255
subst 9254 8 13 7788 9256
+ 1 18
= 9141 9258
refl 9138
law 9260
subst 9259 1430 1623 9166 9261
subst 9144 9252 9202 9257 9262
subst 9144 9202 9146 9251 9263
subst 9144 9146 9147 9201 9264
subst 9143 118 17 8851 9265
subst 9142 5522 132 8841 9266
mp 9139 9140 9267
intro 9268
mp 9137 1039 9269
intro 9270
gen 9271
mp 121 1039 9272
intro 9273
dne 9274
mp 9132 1039 9275
intro 9276
gen 9277
mp 136 1039 9278
intro 9279
dne 9280
intro 9281
intro 9282
gen 9283
gen 9284
gen 9285
gen 9286
mp 150 9127 9287
intro 9288
= 1486 17
spec 6063 8 1039
+ 439 18
= 9292 1
= 9292 13
= 1 1187
refl 1508
law 9296
subst 9295 1508 117 1039 9297
refl 117
law 9299
subst 1939 117 1508 9298 9300
+ 1 5260
+ 1187 5
= 1 9303
= 9303 1
+ 5402 5
= 9306 1
+ 5 1498
spec 32 132 8762
+ 17 5522
= 9310 25
spec 1591 1 1592
refl 1487
law 9313
subst 9311 133 1498 9312 9314
+ 17 1589
= 5403 9316
spec 8772 132 8773
spec 9317 1 9318
subst 9307 1487 9308 9315 9319
subst 9307 9308 9302 9309 9320
= 9303 13
spec 1591 5 1592
refl 1509
law 9324
subst 9322 1508 5260 9323 9325
subst 9305 8793 9302 9321 9326
subst 9304 1509 9302 9327 9325
+ 132 13
+ 439 5352
= 9330 1
+ 5 1187
= 9332 8
refl 9194
law 9334
subst 9333 1508 5260 9323 9335
spec 4872 1 4873
spec 8366 5 9337
subst 9331 9194 9302 9336 9338
= 9292 1589
refl 1486
law 9341
subst 9340 8 13 7788 9342
subst 9293 9329 9302 9339 9343
subst 9293 9302 1509 9328 9344
subst 9294 1508 117 9301 9345
subst 9293 118 17 8851 9346
mp 9290 9291 9347
intro 9348
mp 6065 1039 9349
intro 9350
gen 9351
mp 121 1039 9352
intro 9353
dne 9354
mp 5445 1039 9355
intro 9356
gen 9357
mp 121 1039 9358
intro 9359
dne 9360
intro 9361
intro 9362
gen 9363
gen 9364
gen 9365
mp 131 9289 9366
intro 9367
= 5723 1
spec 111 0 1039
= 4704 1
subst 9371 5 1 1039 5726
mp 9369 9370 9372
intro 9373
intro 9374
gen 9375
gen 9376
mp 116 9368 9377
intro 9378
= 1037 198
spec 105 51 1039
= 1 6
subst 9382 198 241 8271 8543
subst 8259 241 198 9383 8255
mp 9380 9381 9384
intro 9385
gen 9386
mp 108 9379 9387
intro 9388
spec 100 1 1039
mp 3 9390 6437
intro 9391
gen 9392
mp 103 9389 9393
intro 9394
= 2196 1
spec 95 0 1039
mp 9396 9397 8263
intro 9398
gen 9399
mp 98 9395 9400
intro 9401
* 1 0
= 9403 0
spec 90 0 1039
mul0 1
law 9406
mp 9404 9405 9407
intro 9408
gen 9409
mp 93 9402 9410
intro 9411
* 69 198
* 5 198
* 17 9414
= 9413 9415
imp 84 9416
all 9417
* 59 0
* 5 9403
= 9419 9420
ind 84
* 69 0
= 9423 1
= 4049 70
= 1 4045
refl 9403
law 9427
subst 9426 9403 0 9407 9428
refl 4045
law 9430
subst 9425 0 9403 9429 9431
= 1 4049
subst 9433 4045 0 4057 9431
subst 3390 4045 9420 9432 9434
mul0 59
law 9436
subst 9424 0 9420 9435 9437
mp 9421 9422 9438
* 398 6
= 9440 1
+ 82 69
* 398 5
+ 9443 398
= 9444 1
+ 83 69
* 117 69
+ 9447 398
= 9448 1
+ 59 5
* 17 9450
+ 69 17
* 117 9452
= 9453 281
* 17 6
= 1 9455
mulS 5 1
law 9457
refl 9414
law 9459
subst 9456 9414 9450 9458 9460
refl 9451
law 9462
subst 9454 9450 9414 9461 9463
= 1 9453
* 117 373
+ 9447 281
= 9466 9467
spec 2322 59 2323
spec 9468 5 9469
subst 9465 9451 9446 9470 9463
subst 9449 9451 9415 9464 9471
+ 1 398
= 9444 9473
refl 9442
law 9475
subst 9474 82 83 1039 9476
subst 9445 9446 9415 9472 9477
mulS 69 1
law 9479
subst 9441 9442 9415 9478 9480
intro 9481
gen 9482
mp 9418 9439 9483
gen 9484
gen 9485
mp 87 9412 9486
intro 9487
* 602 5
= 9489 1
* 1 18
* 5 602
= 9492 1
+ 2277 64
+ 2281 2414
= 9495 1
+ 70 64
+ 153 2414
= 9498 5939
spec 66 1 1039
spec 65 5 9500
refl 9497
law 9502
subst 9499 64 59 9501 9503
+ 1 2414
= 9495 9505
spec 65 17 9500
refl 9494
law 9508
subst 9506 2277 70 9507 9509
subst 9496 9497 77 9504 9510
* 5 118
+ 2281 59
= 9512 9513
spec 74 1 1039
spec 73 17 9515
spec 9514 5 9516
subst 9493 9494 77 9511 9517
* 602 1
* 1 602
= 9519 9520
spec 66 18 1039
spec 9521 1 9522
subst 9490 9491 77 9518 9523
gen 9524
gen 9525
gen 9526
mp 81 9488 9527
intro 9528
* 17 8566
* 17 198
+ 69 9531
= 9530 9532
imp 72 9533
all 9534
* 5 2196
+ 59 4045
= 9536 9537
ind 72
* 17 5723
= 9540 1
= 69 1
+ 59 0
+ 69 0
= 9544 373
refl 9543
law 9546
subst 9545 0 4045 9434 9547
= 1 9544
add0 59
law 9550
subst 9549 9543 59 9551 9547
subst 9542 9543 9537 9548 9552
= 9540 70
refl 9536
law 9555
subst 9554 2196 1 8263 9556
subst 9541 59 9537 9553 9557
mp 9538 9539 9558
* 117 8580
= 9560 1
* 17 9
s 18
* 117 9563
= 9564 1
+ 68 17
* 117 18
+ 9567 117
= 9568 1
+ 71 17
+ 398 153
+ 9571 117
= 9572 1
+ 70 17
+ 69 9574
+ 153 117
+ 398 9576
= 9577 399
* 117 6
= 1 9579
mulS 17 1
law 9581
refl 9531
law 9583
subst 9580 9531 9574 9582 9584
refl 9575
law 9586
subst 9578 9574 9531 9585 9587
+ 9571 1
+ 398 5939
= 9589 9590
+ 6482 1
+ 465 8
= 9592 9593
all 9594
spec 23 69 1039
spec 9595 70 9596
spec 9591 17 9597
subst 9573 9575 9532 9588 9598
= 9568 1558
refl 9566
law 9601
subst 9600 68 71 1039 9602
subst 9569 9570 9532 9599 9603
mulS 17 8
law 9605
subst 9565 9566 9532 9604 9606
= 9560 281
addS 5 1
law 9609
refl 9530
law 9611
subst 9608 8566 9 9610 9612
subst 9561 9562 9532 9607 9613
intro 9614
gen 9615
mp 9535 9559 9616
gen 9617
gen 9618
mp 75 9529 9619
intro 9620
* 198 5
= 9414 9622
imp 65 9623
all 9624
= 9403 48
ind 65
= 4045 1
= 1 681
refl 48
law 9630
subst 9629 48 0 4708 9631
subst 9628 0 48 9632 9407
mp 9626 9627 9633
= 9455 1
= 9452 1
+ 64 5
* 6 17
= 1 9638
spec 62 1 1039
spec 61 5 9640
refl 9622
law 9642
subst 9639 9622 9637 9641 9643
= 9452 42
refl 9450
law 9646
subst 9645 59 64 1039 9647
subst 9636 9637 9622 9644 9648
subst 9635 9450 9622 9649 9458
intro 9650
gen 9651
mp 9625 9634 9652
gen 9653
mp 67 9621 9654
intro 9655
* 6 198
+ 9414 198
= 9657 9658
imp 61 9659
all 9660
+ 9403 0
= 7439 9662
ind 61
= 7443 1
= 1 4046
add0 9403
law 9667
refl 9662
law 9669
subst 9666 9662 9403 9668 9670
subst 3390 9403 9662 9671 9429
subst 9665 0 9662 9672 7447
mp 9663 9664 9673
* 173 6
= 9675 1
+ 6653 173
= 9677 1
+ 60 6
+ 69 5
+ 9680 173
= 9681 1
+ 60 5
s 9683
+ 9680 17
s 9685
= 9686 1
+ 9450 1
s 9688
+ 9452 5
s 9690
= 9691 1
+ 9450 198
+ 9452 6
= 9694 8568
refl 9693
law 9696
subst 9695 9450 9414 9461 9697
= 1 9694
addS 9450 1
law 9700
subst 9699 9693 9689 9701 9697
subst 9692 9693 9658 9698 9702
= 9686 198
+ 9680 1
+ 373 5
= 9705 9706
+ 6435 1
+ 399 5
= 9708 9709
all 9710
spec 29 59 1039
spec 9711 1 9712
spec 9707 5 9713
refl 9684
law 9715
subst 9704 9683 9688 9714 9716
subst 9687 9689 9658 9703 9717
addS 60 5
law 9719
subst 9682 9684 9658 9718 9720
= 9677 8572
subst 9722 58 60 1039 7578
subst 9678 9679 9658 9721 9723
mulS 6 1
law 9725
subst 9676 7576 9658 9724 9726
intro 9727
gen 9728
mp 9661 9674 9729
gen 9730
mp 63 9656 9731
intro 9732
* 51 198
= 9734 198
imp 56 9735
all 9736
* 51 0
= 9738 0
ind 56
mul0 51
law 9741
mp 9739 9740 9742
* 51 6
= 9744 1
+ 55 51
+ 2332 51
= 9747 1
+ 55 0
s 9749
+ 2332 0
s 9751
= 9752 1
s 55
s 2332
= 9755 198
refl 9754
law 9757
subst 9756 55 1 1039 9758
= 9752 198
add0 55
law 9761
refl 9750
law 9763
subst 9760 9749 55 9762 9764
subst 9753 9754 198 9759 9765
addS 55 0
law 9767
subst 9748 9750 198 9766 9768
mulS 51 1
law 9770
subst 9745 9746 198 9769 9771
intro 9772
gen 9773
mp 9737 9743 9774
mp 57 9733 9775
intro 9776
= 6031 1
+ 9403 1
+ 4045 5
= 9780 1
= 9780 13
refl 9779
law 9783
subst 9782 9403 0 9407 9784
subst 9781 2 1 6437 9785
mulS 1 0
law 9787
subst 9778 9779 1 9786 9788
gen 9789
mp 54 9777 9790
intro 9791
* 0 198
= 9793 0
imp 49 9794
all 9795
* 0 0
= 9797 0
ind 49
mul0 0
law 9800
mp 9798 9799 9801
* 0 6
= 9803 1
+ 48 0
+ 681 0
= 9806 1
add0 48
law 9808
subst 9807 48 0 1039 9809
mulS 0 1
law 9811
subst 9804 9805 0 9810 9812
intro 9813
gen 9814
mp 9796 9802 9815
mp 50 9792 9816
intro 9817
= 118 25
imp 9819 4085
= 133 8
imp 9821 4162
all 9822
spec 40 17 1039
spec 9823 5 9824
spec 9820 1 9825
= 629 1
spec 14 5 8254
subst 9827 13 8 9828 1039
subst 5620 42 8 9829 4916
mp 36 9826 9830
intro 9831
gen 9832
gen 9833
gen 9834
mp 47 9818 9835
intro 9836
+ 17 198
= 9838 8566
imp 9839 37
imp 38 9840
all 9841
= 5723 2196
imp 9843 109
ind 38
subst 9371 2196 1 8263 1039
subst 481 5723 1 9846 5729
intro 9847
mp 9844 9845 9848
= 8645 9
inj 25 8
law 9851
+ 117 6
= 9853 1
subst 9854 8566 9 9610 1039
= 1 9853
addS 17 1
law 9857
refl 9838
law 9859
subst 9856 9838 8645 9858 9860
subst 8648 9838 9 9855 9861
mp 9850 9852 9862
mp 36 1039 9863
intro 9864
intro 9865
gen 9866
mp 9842 9849 9867
gen 9868
gen 9869
mp 41 9837 9870
intro 9871
+ 117 18
= 9873 1
+ 602 5
= 9875 1
+ 5352 1
+ 17 118
= 619 9878
spec 8772 17 8773
spec 9879 1 9880
= 9875 13
refl 19
law 9883
subst 9882 18 5352 5362 9884
subst 9876 9877 31 9881 9885
= 1 9875
+ 602 1
+ 117 25
= 9888 9889
spec 1511 5 1512
spec 9890 1 9891
subst 9887 19 20 9892 9884
subst 9874 19 31 9886 9893
gen 9894
gen 9895
gen 9896
mp 35 9872 9897
intro 9898
+ 17 13
+ 140 17
= 1 9901
spec 1511 1 1512
spec 8771 5 9903
refl 26
law 9905
subst 9902 26 9900 9904 9906
= 9873 118
refl 20
law 9909
subst 9908 8 13 7788 9910
subst 9874 9900 26 9907 9911
subst 9876 20 26 9912 9892
gen 9913
gen 9914
gen 9915
mp 30 9899 9916
intro 9917
+ 18 198
+ 17 8566
= 9919 9920
imp 21 9921
all 9922
+ 8 0
+ 5 2196
= 9924 9925
ind 21
+ 18 0
= 9928 1
= 18 25
= 1 5723
refl 2196
law 9932
subst 9931 2196 1 8263 9933
subst 9930 1 2196 9934 5731
add0 8
law 9936
subst 9929 8 9925 9935 9937
mp 9926 9927 9938
+ 602 6
= 9940 1
s 19
s 9875
= 9943 1
s 20
s 9873
= 9946 1
+ 17 9
+ 117 9563
= 9949 118
= 1 8580
subst 9951 8566 9 9610 8622
refl 9948
law 9953
subst 9950 9 8566 9952 9954
= 1 9949
addS 17 8
law 9957
subst 9956 9948 9945 9958 9954
subst 9947 9948 9920 9955 9959
= 9943 198
refl 9942
law 9962
subst 9961 19 20 1039 9963
subst 9944 9945 9920 9960 9964
addS 18 1
law 9966
subst 9941 9942 9920 9965 9967
intro 9968
gen 9969
mp 9923 9939 9970
gen 9971
gen 9972
mp 24 9918 9973
intro 9974
+ 198 5
= 8566 9976
imp 14 9977
all 9978
= 2196 2
ind 14
= 1 7823
refl 2
law 9983
subst 9982 2 1 6437 9984
subst 9369 1 2 9985 8263
mp 9980 9981 9986
= 9563 1
s 13
+ 6 17
= 1 9990
spec 11 1 1039
spec 10 5 9992
refl 9976
law 9994
subst 9991 9976 9989 9993 9995
= 9563 198
refl 9
law 9998
subst 9997 8 13 1039 9999
subst 9988 9989 9976 9996 10000
subst 8581 9 9976 10001 9610
intro 10002
gen 10003
mp 9979 9987 10004
gen 10005
mp 16 9975 10006
intro 10007
+ 6 198
s 8566
= 10009 10010
imp 10 10011
all 10012
+ 198 0
= 10014 8260
ind 10
+ 6 0
= 10017 1
subst 8521 1 2196 9934 8543
add0 198
law 10020
subst 10018 198 8260 10019 10021
mp 10015 10016 10022
+ 173 6
= 10024 1
s 7
s 8582
= 10027 1
s 9
s 9563
= 10030 198
refl 10029
law 10032
subst 10031 9 8566 9952 10033
= 10027 198
refl 10026
law 10036
subst 10035 7 9 1039 10037
subst 10028 10029 10010 10034 10038
addS 6 1
law 10040
subst 10025 10026 10010 10039 10041
intro 10042
gen 10043
mp 10013 10023 10044
gen 10045
mp 12 10008 10046
intro 10047
+ 0 198
= 10049 198
imp 3 10050
all 10051
= 4052 0
ind 3
mp 10053 10054 4054
+ 0 6
= 10056 1
s 2
s 7823
= 10059 198
refl 10058
law 10061
subst 10060 2 1 1039 10062
addS 0 1
law 10064
subst 10057 10058 198 10063 10065
intro 10066
gen 10067
mp 10052 10055 10068
mp 4 10048 10069"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = (n0 * (n0 + (Nat.succ 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = (n0 * (n0 + (Nat.succ 0)))))) :=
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
