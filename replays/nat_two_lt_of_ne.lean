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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
= 0 5
imp 6 3
s 5
= 0 8
imp 9 3
s 8
+ 11 0
v n1
= 12 13
imp 14 3
all 15
imp 16 3
imp 10 17
imp 7 18
imp 4 19
all 20"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 1 0
imp 82 77
s 1
= 5 84
imp 85 77
all 86
imp 87 77
imp 83 88
all 89
= 25 5
imp 91 77
all 92
imp 93 77
= 5 1
imp 95 77
s 17
+ 97 1
= 98 5
imp 99 77
all 100
imp 101 77
imp 96 102
imp 94 103
all 104
all 105
s 39
= 107 1
imp 108 77
+ 107 1
= 110 5
imp 111 77
all 112
imp 113 77
s 107
+ 115 1
= 116 5
imp 117 77
all 118
imp 119 77
imp 109 120
imp 114 121
hyp
spec 105 107 123
spec 122 1 124
= 39 1
imp 126 77
+ 39 1
= 128 5
imp 129 77
all 130
imp 131 77
imp 127 114
imp 132 133
spec 105 39 123
spec 134 1 135
= 0 1
imp 137 77
imp 138 132
imp 80 139
spec 105 0 123
spec 140 1 141
spec 80 1 123
mp 80 142 143
refl 0
law 145
subst 82 0 1 123 146
mp 82 123 147
intro 148
mp 138 144 149
mp 132 136 150
= 1 39
refl 39
law 153
subst 152 39 1 123 154
mp 152 123 155
intro 156
mp 127 151 157
mp 114 125 158
= 1 107
refl 107
law 161
subst 160 107 1 123 162
mp 160 123 163
intro 164
mp 109 159 165
intro 166
intro 167
intro 168
gen 169
intro 170
v n3
s 172
+ 173 1
= 174 17
imp 175 77
all 176
imp 177 77
spec 89 1 123
mp 83 179 123
v n4
s 181
+ 182 1
= 183 172
imp 184 77
all 185
imp 186 77
spec 185 1 123
+ 182 5
= 189 1
+ 172 5
= 1 172
+ 181 17
= 1 193
refl 191
law 195
subst 194 191 17 123 196
refl 17
law 198
subst 192 17 191 197 199
+ 181 1
= 189 201
= 1 17
refl 5
law 204
subst 203 5 84 123 205
+ 1 172
+ 39 207
+ 172 84
+ 181 6
= 1 210
= 210 1
+ 172 128
+ 39 5
+ 181 214
= 215 1
+ 172 1
+ 39 217
+ 181 5
+ 39 219
= 220 128
+ 1 181
= 201 222
spec 15 172 123
spec 223 1 224
refl 218
law 226
subst 221 217 207 225 227
+ 181 128
+ 39 201
= 229 230
v n5
+ 232 8
+ 232 1
+ 5 234
= 233 235
all 236
spec 34 172 123
spec 237 39 238
spec 231 1 239
subst 216 218 208 228 240
= 210 201
= 6 1
+ 1 39
spec 15 1 123
spec 14 39 245
+ 5 39
= 1 247
= 247 1
+ 1 0
s 250
+ 5 0
s 252
= 253 84
add0 1
law 255
refl 251
law 257
subst 254 250 1 256 258
addS 1 0
law 260
subst 249 251 84 259 261
refl 244
law 263
subst 248 244 84 262 264
subst 243 244 128 246 265
refl 209
law 267
subst 242 84 128 266 268
subst 212 213 208 241 269
subst 211 209 208 270 268
+ 39 172
+ 272 1
+ 39 181
+ 274 5
= 275 1
+ 274 1
= 277 230
+ 214 1
+ 39 8
= 279 280
all 281
spec 23 39 123
spec 282 172 283
spec 278 1 284
subst 276 218 208 228 285
= 189 13
= 182 1
+ 172 39
spec 223 39 224
+ 181 39
= 1 291
= 291 1
+ 172 0
s 294
+ 181 0
s 296
= 297 84
add0 172
law 299
refl 295
law 301
subst 298 294 172 300 302
addS 172 0
law 304
subst 293 295 173 303 305
refl 289
law 307
subst 292 289 173 306 308
subst 288 289 272 290 309
refl 174
law 311
subst 287 173 272 310 312
subst 190 273 208 286 313
subst 190 208 209 271 314
subst 202 84 5 206 315
subst 190 191 17 200 316
mp 175 188 317
intro 318
mp 187 123 319
intro 320
gen 321
mp 87 180 322
intro 323
dne 324
mp 178 123 325
intro 326
= 17 5
= 172 1
= 172 217
= 1 5
refl 1
law 332
subst 331 1 0 123 333
= 1 294
+ 17 0
add0 17
law 337
refl 336
law 339
subst 335 336 17 338 340
subst 330 0 1 334 341
subst 329 25 5 123 342
mp 328 123 343
intro 344
dne 345
mp 178 123 346
intro 347
mp 83 327 348
intro 349
dne 350
mp 178 123 351
intro 352
gen 353
mp 93 123 354
intro 355
dne 356
intro 357
intro 358
gen 359
gen 360
mp 106 171 361
intro 362
= 84 0
imp 364 77
= 6 84
imp 366 77
all 367
imp 368 77
imp 365 369
imp 89 370
all 371
= 0 0
imp 373 77
= 0 84
imp 375 77
all 376
imp 377 77
imp 374 378
ind 89
mp 373 123 146
intro 381
dne 382
intro 383
mp 379 380 384
= 84 84
spec 367 1 123
refl 84
law 388
mp 386 387 389
intro 390
intro 391
intro 392
gen 393
mp 372 385 394
mp 90 363 395
intro 396
spec 78 1 123
spec 3 1 123
mp 3 398 399
intro 400
gen 401
mp 81 397 402
intro 403
* 57 84
* 5 84
* 17 406
= 405 407
imp 72 408
all 409
* 47 0
* 1 0
* 5 412
= 411 413
ind 72
* 57 0
= 416 1
* 5 0
* 17 0
= 419 58
= 1 418
mul0 1
law 422
refl 412
law 424
subst 421 412 0 423 425
refl 418
law 427
subst 420 0 412 426 428
= 1 419
mul0 5
law 431
subst 430 418 0 432 428
subst 137 418 413 429 433
mul0 47
law 435
subst 417 0 413 434 436
mp 414 415 437
* 172 17
* 439 6
= 440 1
+ 70 57
* 439 5
+ 443 439
= 444 1
+ 71 57
* 172 57
+ 447 439
= 448 1
+ 47 5
* 17 450
+ 57 17
* 172 452
* 172 1
= 453 454
* 17 6
= 1 456
mulS 5 1
law 458
refl 406
law 460
subst 457 406 450 459 461
refl 451
law 463
subst 455 450 406 462 464
= 1 453
+ 57 1
* 172 467
+ 447 454
= 468 469
* 181 8
* 181 5
* 181 1
+ 472 473
= 471 474
all 475
spec 62 17 123
spec 476 47 477
spec 470 5 478
subst 466 451 446 479 464
subst 449 451 407 465 480
+ 1 439
= 444 482
refl 442
law 484
subst 483 70 71 123 485
subst 445 446 407 481 486
mulS 57 1
law 488
subst 441 442 407 487 489
intro 490
gen 491
mp 410 438 492
gen 493
gen 494
mp 75 404 495
intro 496
+ 172 17
* 498 5
= 499 1
* 1 18
* 5 498
= 502 1
* 1 17
+ 504 52
* 5 172
* 5 17
+ 506 507
= 508 1
+ 58 52
* 172 5
+ 511 507
+ 511 1
= 512 513
spec 54 1 123
spec 53 5 515
refl 510
law 517
subst 514 52 47 516 518
+ 1 507
= 508 520
spec 53 17 515
refl 505
law 523
subst 521 504 58 522 524
subst 509 510 65 519 525
* 5 217
+ 506 47
= 527 528
spec 62 1 123
spec 61 17 530
spec 529 5 531
subst 503 505 65 526 532
* 498 1
* 1 498
= 534 535
spec 54 18 123
spec 536 1 537
subst 500 501 65 533 538
gen 539
gen 540
gen 541
mp 69 497 542
intro 543
+ 5 84
* 17 545
* 17 84
+ 57 547
= 546 548
imp 60 549
all 550
* 5 250
+ 47 418
= 552 553
ind 60
* 17 252
= 556 1
= 57 1
+ 47 0
+ 57 0
= 560 467
refl 559
law 562
subst 561 0 418 433 563
= 1 560
add0 47
law 566
subst 565 559 47 567 563
subst 558 559 553 564 568
= 556 58
refl 552
law 571
subst 570 250 1 256 572
subst 557 47 553 569 573
mp 554 555 574
+ 17 6
* 172 576
= 577 1
* 17 9
s 18
* 172 580
= 581 1
+ 56 17
* 172 18
+ 584 172
= 585 1
+ 59 17
+ 439 511
+ 588 172
= 589 1
+ 58 17
+ 57 591
+ 511 172
+ 439 593
+ 439 1
= 594 595
* 172 6
= 1 597
mulS 17 1
law 599
refl 547
law 601
subst 598 547 591 600 602
refl 592
law 604
subst 596 591 547 603 605
+ 588 1
+ 439 513
= 607 608
* 181 172
+ 610 5
+ 611 1
+ 610 8
= 612 613
all 614
spec 23 57 123
spec 615 58 616
spec 609 17 617
subst 590 592 548 606 618
= 585 207
refl 583
law 621
subst 620 56 59 123 622
subst 586 587 548 619 623
mulS 17 8
law 625
subst 582 583 548 624 626
= 577 454
addS 5 1
law 629
refl 546
law 631
subst 628 545 9 630 632
subst 578 579 548 627 633
intro 634
gen 635
mp 551 575 636
gen 637
gen 638
mp 63 544 639
intro 640
* 84 5
= 406 642
imp 53 643
all 644
= 412 36
ind 53
= 418 1
* 0 5
= 1 649
spec 37 1 123
refl 36
law 652
subst 650 36 0 651 653
subst 648 0 36 654 423
mp 646 647 655
= 456 1
= 452 1
+ 52 5
* 6 17
= 1 660
spec 50 1 123
spec 49 5 662
refl 642
law 664
subst 661 642 659 663 665
+ 1 17
= 452 667
refl 450
law 669
subst 668 47 52 123 670
subst 658 659 642 666 671
subst 657 450 642 672 459
intro 673
gen 674
mp 645 656 675
gen 676
mp 55 641 677
intro 678
* 6 84
+ 406 84
= 680 681
imp 49 682
all 683
* 84 0
+ 412 0
= 685 686
ind 49
* 6 0
= 689 1
+ 418 0
= 1 691
add0 412
law 693
refl 686
law 695
subst 692 686 412 694 696
subst 137 412 686 697 426
mul0 84
law 699
subst 690 0 686 698 700
mp 687 688 701
* 97 6
= 703 1
+ 46 6
* 97 5
+ 706 97
= 707 1
+ 48 6
+ 57 5
+ 710 97
= 711 1
+ 48 5
s 713
+ 710 17
s 715
= 716 1
+ 450 1
s 718
+ 452 5
s 720
= 721 1
+ 450 84
+ 452 6
+ 1 6
= 724 725
refl 723
law 727
subst 726 450 406 462 728
= 1 724
addS 450 1
law 731
subst 730 723 719 732 728
subst 722 723 681 729 733
= 716 84
+ 710 1
+ 467 5
= 736 737
+ 439 5
+ 739 1
+ 595 5
= 740 741
all 742
spec 29 47 123
spec 743 1 744
spec 738 5 745
refl 714
law 747
subst 735 713 718 746 748
subst 717 719 681 734 749
addS 48 5
law 751
subst 712 714 681 750 752
+ 1 97
= 707 754
refl 705
law 756
subst 755 46 48 123 757
subst 708 709 681 753 758
mulS 6 1
law 760
subst 704 705 681 759 761
intro 762
gen 763
mp 684 702 764
gen 765
mp 51 679 766
intro 767
* 39 84
= 769 84
imp 44 770
all 771
* 39 0
= 773 0
ind 44
mul0 39
law 776
mp 774 775 777
* 39 6
= 779 1
+ 43 39
* 39 5
+ 782 39
= 783 1
+ 43 0
s 785
+ 782 0
s 787
= 788 1
s 43
s 782
= 791 84
refl 790
law 793
subst 792 43 1 123 794
= 788 84
add0 43
law 797
refl 786
law 799
subst 796 785 43 798 800
subst 789 790 84 795 801
addS 43 0
law 803
subst 784 786 84 802 804
mulS 39 1
law 806
subst 780 781 84 805 807
intro 808
gen 809
mp 772 778 810
mp 45 768 811
intro 812
* 5 39
= 814 1
+ 412 1
+ 418 5
= 817 1
= 817 13
refl 816
law 820
subst 819 412 0 423 821
subst 818 2 1 399 822
mulS 1 0
law 824
subst 815 816 1 823 825
gen 826
mp 42 813 827
intro 828
* 0 84
= 830 0
imp 37 831
all 832
* 0 0
= 834 0
ind 37
mul0 0
law 837
mp 835 836 838
* 0 6
= 840 1
+ 36 0
+ 649 0
= 843 1
add0 36
law 845
subst 844 36 0 123 846
mulS 0 1
law 848
subst 841 842 0 847 849
intro 850
gen 851
mp 833 839 852
mp 38 829 853
intro 854
+ 172 18
= 856 1
+ 498 5
= 858 1
+ 5 17
+ 860 1
+ 17 172
+ 862 1
+ 17 217
= 863 864
+ 191 1
+ 172 8
= 866 867
all 868
spec 23 5 123
spec 869 17 870
spec 865 1 871
= 858 13
= 217 207
spec 15 17 123
spec 874 5 875
refl 19
law 877
subst 873 18 860 876 878
subst 859 861 31 872 879
= 1 858
+ 498 1
+ 172 25
= 882 883
+ 219 1
+ 181 8
= 885 886
all 887
spec 23 17 123
spec 888 5 889
spec 884 1 890
subst 881 19 20 891 878
subst 857 19 31 880 892
gen 893
gen 894
gen 895
mp 35 855 896
intro 897
+ 17 13
+ 191 17
= 1 900
spec 888 1 889
spec 868 5 902
refl 26
law 904
subst 901 26 899 903 905
= 856 217
= 25 667
spec 15 5 123
spec 908 1 909
refl 20
law 911
subst 907 8 13 910 912
subst 857 899 26 906 913
subst 859 20 26 914 891
gen 915
gen 916
gen 917
mp 30 898 918
intro 919
+ 18 84
+ 17 545
= 921 922
imp 21 923
all 924
+ 8 0
+ 5 250
= 926 927
ind 21
+ 18 0
= 930 1
= 18 25
= 1 252
refl 250
law 934
subst 933 250 1 256 935
refl 8
law 937
subst 932 1 250 936 938
add0 8
law 940
subst 931 8 927 939 941
mp 928 929 942
+ 498 6
= 944 1
s 19
s 858
= 947 1
s 20
s 856
= 950 1
+ 17 9
+ 172 580
= 953 217
= 1 576
refl 545
law 956
subst 955 545 9 630 957
refl 952
law 959
subst 954 9 545 958 960
= 1 953
addS 17 8
law 963
subst 962 952 949 964 960
subst 951 952 922 961 965
= 947 84
refl 946
law 968
subst 967 19 20 123 969
subst 948 949 922 966 970
addS 18 1
law 972
subst 945 946 922 971 973
intro 974
gen 975
mp 925 943 976
gen 977
gen 978
mp 24 920 979
intro 980
+ 84 5
= 545 982
imp 14 983
all 984
= 250 2
ind 14
= 252 1
+ 0 5
= 1 989
refl 2
law 991
subst 990 2 1 399 992
subst 988 1 2 993 256
mp 986 987 994
= 576 1
= 580 1
s 13
+ 6 17
= 1 999
spec 11 1 123
spec 10 5 1001
refl 982
law 1003
subst 1000 982 998 1002 1004
= 580 84
refl 9
law 1007
subst 1006 8 13 123 1008
subst 997 998 982 1005 1009
subst 996 9 982 1010 630
intro 1011
gen 1012
mp 985 995 1013
gen 1014
mp 16 981 1015
intro 1016
+ 6 84
s 545
= 1018 1019
imp 10 1020
all 1021
+ 84 0
= 1023 251
ind 10
+ 6 0
= 1026 1
subst 366 1 250 936 389
add0 84
law 1029
subst 1027 84 251 1028 1030
mp 1024 1025 1031
+ 97 6
= 1033 1
s 7
+ 97 5
s 1036
= 1037 1
s 9
s 580
= 1040 84
refl 1039
law 1042
subst 1041 9 545 958 1043
= 1037 84
refl 1035
law 1046
subst 1045 7 9 123 1047
subst 1038 1039 1019 1044 1048
addS 6 1
law 1050
subst 1034 1035 1019 1049 1051
intro 1052
gen 1053
mp 1022 1032 1054
gen 1055
mp 12 1017 1056
intro 1057
+ 0 84
= 1059 84
imp 3 1060
all 1061
+ 0 0
= 1063 0
ind 3
add0 0
law 1066
mp 1064 1065 1067
+ 0 6
= 1069 1
s 2
s 989
= 1072 84
refl 1071
law 1074
subst 1073 2 1 123 1075
addS 0 1
law 1077
subst 1070 1071 84 1076 1078
intro 1079
gen 1080
mp 1062 1068 1081
mp 4 1058 1082"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)))))) :=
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
