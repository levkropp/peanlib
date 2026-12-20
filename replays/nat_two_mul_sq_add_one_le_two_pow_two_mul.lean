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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n7
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 38
+ 72 3
s 2
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 38
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
* 2 48
= 24 102
imp 103 9
all 104
imp 105 9
* 5 2
s 107
+ 108 3
= 109 54
imp 110 9
all 111
imp 112 9
+ 59 107
= 38 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 113 119
imp 120 9
imp 47 121
imp 106 122
all 123
all 124
s 31
+ 126 3
v n5
* 2 128
s 129
* 130 5
s 131
= 127 132
imp 133 9
all 134
imp 135 9
* 3 132
+ 137 31
= 13 138
imp 139 9
all 140
imp 141 9
imp 142 9
imp 136 143
imp 144 9
imp 145 9
imp 125 146
imp 147 9
imp 148 9
imp 22 149
imp 150 9
imp 151 9
all 152
imp 153 9
imp 154 9
all 155
imp 156 9
* 2 13
+ 158 1
+ 159 3
= 160 5
imp 161 9
all 162
imp 163 9
imp 157 164
imp 101 165
all 166
all 167
all 168"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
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
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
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
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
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
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
imp 988 89
all 1126
imp 1127 89
all 1128
all 1129
= 8 653
imp 1131 89
all 1132
imp 1133 89
all 1134
* 6 6
* 341 1136
+ 1137 51
+ 1138 1
* 341 653
+ 1140 51
s 1097
* 1141 1142
= 1139 1143
imp 1144 89
all 1145
imp 1146 89
all 1147
* 5 939
s 1149
+ 1150 1
= 1151 368
imp 1152 89
all 1153
imp 1154 89
+ 373 1149
= 127 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1155 1161
imp 1162 89
imp 292 1163
imp 900 1164
all 1165
all 1166
imp 1167 977
imp 1168 89
imp 1169 89
imp 357 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
+ 501 362
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 1164
all 1184
all 1185
* 225 112
s 1187
+ 1188 1
+ 362 127
s 1190
* 1191 5
s 1192
= 1189 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 1187
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1186 1207
imp 1208 89
imp 1209 89
imp 357 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1178 1218
all 1219
all 1220
imp 988 1221
all 1222
all 1223
all 1224
* 341 362
= 169 1226
imp 1227 89
all 1228
imp 1229 89
* 5 341
s 1231
+ 1232 1
= 1233 368
imp 1234 89
all 1235
imp 1236 89
+ 373 1231
= 127 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 292 1245
imp 1230 1246
all 1247
all 1248
* 341 127
s 1250
* 1251 5
s 1252
= 386 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 112
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1249 1267
imp 1268 89
imp 1269 89
imp 357 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
* 17 17
* 341 1279
+ 1280 51
+ 1281 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 1278 1286
all 1287
all 1288
+ 1059 51
+ 1290 1
= 1291 17
imp 1292 89
all 1293
imp 1294 89
imp 1090 465
all 1296
all 1297
= 224 1099
imp 1299 89
all 1300
imp 1301 89
+ 1104 127
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 1310 89
imp 1298 1311
imp 1312 89
imp 1313 89
imp 357 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
* 225 225
s 1323
+ 1324 1
= 1325 1099
imp 1326 89
all 1327
imp 1328 89
+ 1104 1323
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1298 1338
imp 1339 89
imp 1340 89
imp 357 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1090 517
all 1350
all 1351
* 362 362
s 1353
+ 1354 1
= 1355 1099
imp 1356 89
all 1357
imp 1358 89
+ 1104 1353
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 89
imp 1352 1368
imp 1369 89
imp 1370 89
imp 357 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
= 386 1099
imp 1380 89
all 1381
imp 1382 89
+ 1104 112
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1352 1392
imp 1393 89
imp 1394 89
imp 357 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 1094 1
imp 1403 1404
imp 1379 1405
imp 1090 1164
all 1407
all 1408
imp 1409 1311
imp 1410 89
imp 1411 89
imp 357 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1409 1392
imp 1421 89
imp 1422 89
imp 357 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 104
imp 1420 1432
all 1433
v n10
* 5 1435
s 1436
+ 1437 1
= 1438 368
imp 1439 89
all 1440
imp 1441 89
+ 373 1436
= 127 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 292 1450
imp 500 1451
all 1452
all 1453
imp 1454 572
imp 1455 89
imp 1456 89
imp 357 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1454 536
imp 1466 89
imp 1467 89
imp 357 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 104
imp 1465 1477
all 1478
all 1479
hyp
spec 588 17 1481
spec 1480 341 1482
spec 1434 1279 1483
spec 1406 5 1484
spec 1124 17 1481
mp 1349 1485 1486
mp 1322 1487 1481
* 341 449
= 169 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 1246
all 1494
all 1495
* 341 225
s 1497
* 1498 5
s 1499
= 386 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 112
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 89
imp 1496 1514
imp 1515 89
imp 1516 89
imp 357 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
* 341 501
= 169 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 1246
all 1531
all 1532
s 1226
* 1534 5
s 1535
= 386 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 112
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
imp 1533 1550
imp 1551 89
imp 1552 89
imp 357 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
* 127 127
* 341 1562
+ 1563 51
+ 1564 1
= 1565 5
imp 1566 89
all 1567
imp 1568 89
imp 1561 1569
spec 1288 17 1481
spec 1570 1 1571
mp 1525 1572 1481
subst 1295 1279 5 1488 1573
intro 1574
intro 1575
gen 1576
gen 1577
gen 1578
intro 1579
* 341 444
= 169 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 1246
all 1586
all 1587
* 341 223
s 1589
* 1590 5
s 1591
= 386 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 112
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1588 1606
imp 1607 89
imp 1608 89
imp 357 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
* 168 168
* 341 1618
+ 1619 51
+ 1620 1
= 1621 5
imp 1622 89
all 1623
imp 1624 89
imp 1617 1625
all 1626
imp 1288 1627
all 1628
* 341 0
= 169 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 1246
all 1635
all 1636
s 1630
* 1638 5
s 1639
= 386 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 112
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1653 89
imp 1637 1654
imp 1655 89
imp 1656 89
imp 357 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
* 0 0
* 341 1666
+ 1667 51
+ 1668 1
= 1669 5
imp 1670 89
all 1671
imp 1672 89
imp 1665 1673
all 1674
ind 1288
= 1668 1
imp 1677 1673
spec 110 1668 1481
spec 1678 1 1679
= 1 5
imp 361 1246
all 1682
all 1683
imp 1684 399
imp 1685 89
imp 1686 89
imp 357 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 411
spec 413 341 1481
spec 1696 1 1697
imp 805 1246
all 1699
all 1700
* 246 5
s 1702
= 224 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 127
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
imp 1716 89
imp 1701 1717
imp 1718 89
imp 1719 89
imp 357 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 1630 1
+ 51 51
* 1730 0
mul0 1730
law 1732
* 1 0
= 1630 1734
= 1 1730
= 1730 1
+ 51 0
s 1738
= 1739 193
add0 51
law 1741
refl 1739
law 1743
subst 1740 1738 51 1742 1744
addS 51 0
law 1746
subst 1737 1739 341 1745 1747
refl 1730
law 1749
subst 1736 1730 341 1748 1750
refl 1630
law 1752
subst 1735 341 1730 1751 1753
subst 1729 1731 0 1733 1754
subst 1728 1630 0 1755 1481
mp 1695 1698 1756
refl 1
law 1758
subst 1681 1 51 1757 1759
+ 0 51
spec 3 51 1481
+ 1 51
= 1668 1763
= 1667 1
* 1730 1666
* 1730 1
= 1766 1767
mul0 0
law 1769
refl 1766
law 1771
subst 1768 1666 0 1770 1772
* 1 1666
= 1667 1774
refl 1667
law 1776
subst 1775 341 1730 1751 1777
subst 1765 1766 1731 1773 1778
subst 1765 1731 0 1733 1779
refl 1668
law 1781
subst 1764 1667 0 1780 1782
subst 1677 1761 51 1762 1783
subst 1677 51 1 1760 1784
mp 1677 1680 1785
intro 1786
gen 1787
mp 1675 1676 1788
imp 1525 89
all 1790
imp 900 1246
all 1792
all 1793
imp 1794 977
imp 1795 89
imp 1796 89
imp 357 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
spec 1129 341 1481
spec 1808 1059 1809
* 246 246
* 341 1811
+ 1812 51
+ 1813 1
= 1814 17
imp 1815 89
all 1816
imp 1817 89
* 341 1094
+ 1819 51
* 1820 1142
+ 1821 1
= 1822 17
imp 1823 89
all 1824
imp 1825 89
= 1814 1821
imp 1827 89
all 1828
imp 1829 89
* 223 223
* 341 1831
+ 1832 51
+ 1833 1
* 1564 1142
= 1834 1835
imp 1836 89
all 1837
imp 1838 89
+ 1835 1
= 1840 5
imp 1841 89
all 1842
imp 1843 89
= 1834 5
imp 1845 89
all 1846
imp 1847 89
imp 1844 1848
imp 1839 1849
* 226 226
* 341 1851
+ 1852 51
+ 1853 1
= 1854 17
imp 1855 89
all 1856
imp 1857 89
= 1854 5
imp 1859 89
all 1860
imp 1861 89
imp 108 1862
imp 1858 1863
all 1864
* 1281 1142
spec 125 1620 1481
spec 1865 1866 1867
spec 1850 5 1868
spec 1147 17 1481
mp 1830 1869 1870
* 1 1142
s 449
* 341 1873
= 169 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 1246
all 1879
all 1880
* 341 226
s 1882
* 1883 5
s 1884
= 224 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 127
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 89
imp 1881 1899
imp 1900 89
imp 1901 89
imp 357 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
* 112 1142
s 1911
+ 1912 1
= 1913 1885
imp 1914 89
all 1915
imp 1916 89
+ 1890 1911
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 1925 89
imp 1881 1926
imp 1927 89
imp 1928 89
imp 357 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
s 501
* 341 1938
= 169 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 1246
all 1944
all 1945
* 127 1142
s 1947
+ 1948 1
s 1581
* 1950 5
s 1951
= 1949 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1947
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1946 1966
imp 1967 89
imp 1968 89
imp 357 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 386 1952
imp 1978 89
all 1979
imp 1980 89
+ 1957 112
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 1989 89
imp 1946 1990
imp 1991 89
imp 1992 89
imp 357 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
* 5 1142
= 2002 1
imp 2001 2003
imp 1977 2004
s 939
* 341 2006
= 169 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 1246
all 2012
all 2013
s 1874
* 2015 5
s 2016
= 224 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 127
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2014 2031
imp 2032 89
imp 2033 89
imp 357 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 386 2017
imp 2043 89
all 2044
imp 2045 89
+ 2022 112
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 2014 2055
imp 2056 89
imp 2057 89
imp 357 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 104
imp 2042 2067
all 2068
imp 500 1246
all 2070
all 2071
imp 2072 572
imp 2073 89
imp 2074 89
imp 357 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2072 536
imp 2084 89
imp 2085 89
imp 357 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 104
imp 2083 2095
all 2096
all 2097
* 341 168
spec 588 341 1481
spec 2098 2099 2100
spec 2069 1872 2101
spec 2005 5 2102
= 1949 1703
imp 2104 89
all 2105
imp 2106 89
+ 1708 1947
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2115 89
imp 1701 2116
imp 2117 89
imp 2118 89
imp 357 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
* 341 17
+ 2128 341
* 341 112
+ 2130 341
= 2131 1
+ 17 17
+ 51 2133
+ 51 2134
* 341 246
= 1 2136
= 2136 1
+ 51 17
* 1730 2139
+ 51 112
* 1730 2141
= 2142 1
+ 2139 2139
+ 2141 2141
= 2145 1
+ 17 2139
+ 51 2147
+ 112 2141
+ 51 2149
= 2150 415
+ 112 415
+ 51 113
= 2152 2153
+ 127 8
+ 5 128
= 2155 2156
all 2157
spec 34 17 1481
spec 2158 51 2159
spec 2154 17 2160
refl 2148
law 2162
subst 2151 2147 2134 2161 2163
+ 2141 1
= 2165 2153
+ 51 5
+ 2167 1
+ 51 8
= 2168 2169
all 2170
spec 23 51 1481
spec 2171 17 2172
spec 2166 2139 2173
subst 2146 2148 2135 2164 2174
* 51 2139
+ 2176 2176
* 51 2141
+ 2178 2178
= 2179 1
+ 2139 2176
+ 2141 2178
= 2182 2165
= 2178 1
* 51 51
* 51 17
+ 2185 2186
* 51 112
+ 2185 2188
= 2189 1
+ 51 2186
+ 51 2188
= 2192 415
spec 56 17 1481
refl 2191
law 2195
subst 2193 2186 17 2194 2196
+ 1 2188
= 2189 2198
spec 56 51 1481
refl 2187
law 2201
subst 2199 2185 51 2200 2202
subst 2190 2191 2139 2197 2203
* 51 415
+ 2185 55
= 2205 2206
* 51 8
+ 343 55
= 2208 2209
all 2210
spec 74 51 1481
spec 2211 51 2212
spec 2207 17 2213
subst 2184 2187 2139 2204 2214
refl 2181
law 2216
subst 2183 2176 2139 2215 2217
+ 1 2178
= 2179 2219
refl 2177
law 2221
subst 2220 2176 2139 2215 2222
subst 2180 2181 2144 2218 2223
+ 55 55
= 1767 2225
* 2167 1
+ 55 59
= 2227 2228
all 2229
spec 80 51 1481
spec 2230 51 2231
spec 2226 2139 2232
subst 2143 2177 2144 2224 2233
subst 2143 2144 2135 2175 2234
* 1730 168
* 1730 246
= 2237 1767
= 246 1
+ 17 51
+ 1 112
= 113 2241
spec 15 17 1481
spec 2242 51 2243
+ 112 51
= 1 2245
= 2245 1
+ 17 0
s 2248
+ 112 0
s 2250
= 2251 193
add0 17
law 2253
refl 2249
law 2255
subst 2252 2248 17 2254 2256
addS 17 0
law 2258
subst 2247 2249 168 2257 2259
refl 2240
law 2261
subst 2246 2240 168 2260 2262
subst 2239 2240 2139 2244 2263
refl 2236
law 2265
subst 2238 168 2139 2264 2266
* 1 246
= 2136 2268
refl 2099
law 2270
subst 2269 341 1730 1751 2271
subst 2138 2236 2140 2267 2272
subst 2138 2140 2135 2235 2273
subst 2137 2099 2135 2274 2271
+ 2133 1730
+ 112 112
+ 2277 1730
= 2278 1
+ 51 2139
+ 17 2280
+ 51 2141
+ 112 2282
= 2283 1
spec 2154 2139 2160
subst 2284 2148 2135 2164 2285
+ 17 1730
+ 17 2287
+ 112 1730
+ 112 2289
= 2290 113
= 2289 1
+ 51 2240
+ 51 2245
= 2294 415
refl 2293
law 2296
subst 2295 2240 2139 2244 2297
spec 2154 51 2160
subst 2292 2293 2280 2298 2299
refl 2288
law 2301
subst 2291 2287 2280 2300 2302
+ 2277 1
+ 112 113
= 2304 2305
+ 127 5
+ 2307 1
= 2308 2155
all 2309
spec 23 17 1481
spec 2310 17 2311
spec 2306 1730 2312
subst 2279 2288 2281 2303 2313
subst 2279 2281 2135 2286 2314
+ 2133 341
+ 2277 341
= 2317 2304
refl 2316
law 2319
subst 2318 341 1730 1751 2320
+ 1 341
= 2131 2322
= 2130 1
* 1730 17
* 1730 112
= 2326 1
+ 2186 2186
+ 2188 2188
= 2329 1
+ 17 2186
+ 112 2188
= 2332 113
refl 2331
law 2334
subst 2333 2186 17 2194 2335
= 2329 2198
refl 2328
law 2338
subst 2337 2186 17 2194 2339
subst 2330 2331 2133 2336 2340
spec 2226 17 2232
subst 2327 2328 2133 2341 2342
= 2130 548
refl 2128
law 2345
subst 2344 341 1730 1751 2346
subst 2324 2325 2133 2343 2347
refl 2129
law 2349
subst 2323 2128 2133 2348 2350
subst 2132 2316 2276 2321 2351
subst 2132 2276 2135 2315 2352
subst 2132 2135 2099 2275 2353
imp 1090 1246
all 2355
all 2356
s 1142
+ 2358 1
= 2359 1099
imp 2360 89
all 2361
imp 2362 89
+ 1104 1142
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 89
imp 2357 2372
imp 2373 89
imp 2374 89
imp 357 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2357 1392
imp 2384 89
imp 2385 89
imp 357 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
+ 1526 341
= 169 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 1246
all 2400
all 2401
* 127 112
s 2403
+ 2404 1
+ 1226 341
s 2406
* 2407 5
s 2408
= 2405 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 2403
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
imp 2422 89
imp 2402 2423
imp 2424 89
imp 2425 89
imp 357 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2394 2434
* 341 939
+ 2436 362
= 169 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 1246
all 2442
all 2443
+ 1489 127
s 2445
* 2446 5
s 2447
= 1189 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 1187
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2461 89
imp 2444 2462
imp 2463 89
imp 2464 89
imp 357 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1805 2473
all 2474
* 341 1435
+ 2476 362
= 169 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 1246
all 2482
all 2483
+ 1526 127
s 2485
* 2486 5
s 2487
= 1189 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 1187
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2484 2502
imp 2503 89
imp 2504 89
imp 357 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 1805 2513
all 2514
all 2515
imp 1561 2516
imp 1183 1246
all 2518
all 2519
imp 2520 1207
imp 2521 89
imp 2522 89
imp 357 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 1805 2531
all 2532
all 2533
imp 1805 2534
all 2535
spec 1224 341 1481
spec 2536 2128 2537
spec 2517 1 2538
mp 1525 2539 1481
spec 2475 341 2540
spec 2435 1142 2541
* 341 341
= 2543 1
+ 51 1730
+ 51 2545
= 1 1142
= 1142 1
+ 2545 51
= 2549 1
+ 1730 51
+ 51 2551
= 2552 415
+ 1730 1
+ 51 415
= 2554 2555
spec 2171 51 2172
spec 2556 51 2557
refl 2552
law 2559
subst 2553 2551 2545 2558 2560
+ 2545 1
+ 51 2554
= 2562 2563
spec 2171 1730 2172
spec 2564 51 2565
subst 2550 2552 2546 2561 2566
s 2545
= 1 2549
+ 2545 0
s 2570
= 2571 193
add0 2545
law 2573
refl 2571
law 2575
subst 2572 2570 2545 2574 2576
addS 2545 0
law 2578
subst 2550 2571 2568 2577 2579
refl 2549
law 2581
subst 2569 2549 2568 2580 2582
= 1142 193
= 1097 1
s 1730
= 1 2551
= 2551 1
+ 1730 0
s 2589
= 2590 193
add0 1730
law 2592
refl 2590
law 2594
subst 2591 2589 1730 2593 2595
addS 1730 0
law 2597
subst 2588 2590 2586 2596 2598
refl 2551
law 2600
subst 2587 2551 2586 2599 2601
= 1097 193
refl 1097
law 2604
subst 2603 341 1730 1751 2605
subst 2585 2586 2551 2602 2606
subst 2585 2551 2545 2558 2607
refl 1142
law 2609
subst 2584 1097 2545 2608 2610
subst 2548 2568 2549 2583 2611
subst 2548 2549 2546 2567 2612
subst 2547 1142 2546 2613 2610
* 1730 1730
= 2615 1
+ 1730 1730
spec 2556 1730 2557
* 51 1730
+ 2619 2619
= 2620 1
+ 1730 2619
= 2622 2554
= 2619 1
+ 2185 2185
= 2625 1
+ 51 2185
= 2627 415
refl 2627
law 2629
subst 2628 2185 51 2200 2630
+ 1 2185
= 2625 2632
refl 2625
law 2634
subst 2633 2185 51 2200 2635
subst 2626 2627 1730 2631 2636
spec 2207 51 2213
subst 2624 2625 1730 2637 2638
refl 2622
law 2640
subst 2623 2619 1730 2639 2641
+ 1 2619
= 2620 2643
refl 2620
law 2645
subst 2644 2619 1730 2639 2646
subst 2621 2622 2617 2642 2647
spec 2226 1730 2232
subst 2616 2620 2617 2648 2649
subst 2616 2617 2546 2618 2650
* 1730 341
= 2652 1767
refl 2652
law 2654
subst 2653 341 1730 1751 2655
* 1 341
= 2543 2657
refl 2543
law 2659
subst 2658 341 1730 1751 2660
subst 2544 2652 2615 2656 2661
subst 2544 2615 2546 2651 2662
subst 2544 2546 1142 2614 2663
spec 1124 341 1481
subst 2394 2543 1142 2664 2665
mp 2383 2542 2666
subst 2127 2129 2099 2354 2667
mp 1937 2103 2668
mp 1910 2669 1481
+ 1142 1
= 2671 1142
imp 2672 89
all 2673
imp 2674 89
+ 1820 1
= 2676 5
imp 2677 89
all 2678
imp 2679 89
= 1565 17
imp 2681 89
all 2682
imp 2683 89
= 2671 5
imp 2685 89
all 2686
imp 2687 89
= 1840 69
imp 2689 89
all 2690
imp 2691 89
imp 2688 2692
imp 2684 2693
* 341 1323
+ 2695 51
+ 2696 1
= 2697 112
imp 2698 89
all 2699
imp 2700 89
* 2696 17
+ 2702 1
= 2703 148
imp 2704 89
all 2705
imp 2706 89
imp 108 2707
imp 2701 2708
all 2709
* 341 1353
+ 2711 51
+ 2712 1
= 2713 112
imp 2714 89
all 2715
imp 2716 89
* 2712 17
+ 2718 1
= 2719 148
imp 2720 89
all 2721
imp 2722 89
imp 108 2723
imp 2717 2724
all 2725
all 2726
spec 157 1281 1481
spec 2727 1 2728
spec 2710 1142 2729
spec 2694 1142 2730
spec 1570 1 1481
mp 1525 2732 1481
mp 2680 2731 2733
spec 92 1142 1481
mp 2675 2734 2735
subst 1844 1872 5 2670 2736
mp 1826 1871 2737
mp 1818 1481 2738
intro 2739
gen 2740
mp 1791 1810 2741
intro 2742
dne 2743
intro 2744
gen 2745
intro 2746
gen 2747
mp 1629 1789 2748
mp 1289 1580 2749
intro 2750
imp 448 1164
all 2752
all 2753
imp 2754 485
imp 2755 89
imp 2756 89
imp 357 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
+ 501 444
= 169 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 1164
all 2771
all 2772
+ 362 223
s 2774
* 2775 5
s 2776
= 1189 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 1187
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2773 2791
imp 2792 89
imp 2793 89
imp 357 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2765 2802
all 2803
imp 1220 2804
all 2805
imp 361 517
all 2807
all 2808
imp 2809 399
imp 2810 89
imp 2811 89
imp 357 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
+ 449 0
= 169 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 517
all 2826
all 2827
+ 225 0
s 2829
* 2830 5
s 2831
= 2405 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 2403
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
imp 2845 89
imp 2828 2846
imp 2847 89
imp 2848 89
imp 357 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2820 2857
all 2858
ind 1220
+ 501 0
= 169 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 1164
all 2866
all 2867
+ 362 0
s 2869
* 2870 5
s 2871
= 386 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 112
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2868 2886
imp 2887 89
imp 2888 89
imp 357 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 1 69
= 70 17
imp 361 1164
all 2900
all 2901
imp 2902 399
imp 2903 89
imp 2904 89
imp 357 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 411
spec 413 112 1481
spec 2914 1 2915
mp 2820 2916 1481
subst 1681 1 51 2917 1759
spec 53 5 1481
subst 2899 51 1 2918 2919
refl 59
law 2921
subst 2898 59 5 2920 2922
imp 805 1164
all 2924
all 2925
+ 226 1
= 2927 1703
imp 2928 89
all 2929
imp 2930 89
+ 1708 225
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 2926 2940
imp 2941 89
imp 2942 89
imp 357 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
= 1 2250
refl 2248
law 2953
subst 2952 2248 17 2254 2954
subst 2951 17 2248 2955 1481
subst 2897 5 59 2923 2956
intro 2957
gen 2958
mp 2859 2860 2959
* 1 225
= 5 2961
imp 2962 89
imp 1476 2963
imp 2964 89
imp 2965 89
all 2966
= 169 1873
imp 2968 89
all 2969
imp 2970 89
imp 2971 1451
all 2972
all 2973
s 226
* 2975 5
s 2976
= 386 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 112
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2974 2991
imp 2992 89
imp 2993 89
imp 357 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
= 169 501
imp 3003 89
all 3004
imp 3005 89
v n11
* 5 3007
s 3008
+ 3009 1
= 3010 368
imp 3011 89
all 3012
imp 3013 89
+ 373 3008
= 127 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 292 3022
imp 3006 3023
all 3024
all 3025
* 444 5
s 3027
= 386 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 112
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3041 89
imp 3026 3042
imp 3043 89
imp 3044 89
imp 357 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
* 1 362
= 5 3054
imp 3055 89
imp 3053 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3002 3061
imp 448 3023
all 3063
all 3064
imp 3065 485
imp 3066 89
imp 3067 89
imp 357 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
v n12
* 5 3077
s 3078
+ 3079 1
= 3080 368
imp 3081 89
all 3082
imp 3083 89
+ 373 3078
= 127 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 292 3092
imp 500 3093
all 3094
all 3095
imp 3096 536
imp 3097 89
imp 3098 89
imp 357 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
* 1 449
= 5 3108
imp 3109 89
imp 3107 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3076 3115
all 3116
spec 558 127 1481
spec 3117 5 3118
spec 3062 1 3119
mp 2765 3120 1481
+ 939 1873
= 169 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 1451
all 3127
all 3128
* 362 127
s 3130
+ 3131 1
+ 449 226
s 3133
* 3134 5
s 3135
= 3132 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 3130
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 89
imp 3129 3150
imp 3151 89
imp 3152 89
imp 357 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
+ 1435 1938
= 169 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 3023
all 3167
all 3168
s 2766
* 3170 5
s 3171
= 386 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 112
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3169 3186
imp 3187 89
imp 3188 89
imp 357 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
* 606 225
* 127 5
* 3199 362
= 3200 1
* 112 2961
* 127 363
* 127 1
= 3203 3204
= 1 17
refl 5
law 3207
subst 3206 5 2961 1481 3208
refl 3202
law 3210
subst 3205 2961 5 3209 3211
* 1 989
= 1 3203
= 3203 1
* 548 225
* 5 127
* 3217 1
* 5 3204
= 3218 3219
spec 86 1 1481
spec 85 112 3221
spec 3220 225 3222
= 3200 3054
* 1 127
= 3204 3225
spec 66 112 1481
spec 3226 1 3227
refl 3198
law 3229
subst 3224 606 548 3228 3230
= 1 3200
* 3199 1
* 127 59
= 3233 3234
* 225 5
* 3236 1
* 225 59
= 3237 3238
all 3239
spec 86 112 1481
spec 3240 1 3241
spec 3235 225 3242
subst 3232 3198 3202 3243 3230
subst 3215 3198 3216 3231 3244
subst 3215 3216 3213 3223 3245
subst 3214 3202 3213 3246 3211
subst 3201 3216 3213 3223 3231
subst 3201 3213 3202 3247 3248
subst 3201 3202 148 3212 3249
imp 805 3023
all 3251
all 3252
* 449 127
* 3254 939
s 3255
+ 3256 1
= 3257 1703
imp 3258 89
all 3259
imp 3260 89
+ 1708 3255
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3269 89
imp 3253 3270
imp 3271 89
imp 3272 89
imp 357 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
s 133
+ 127 168
+ 225 112
s 3284
= 3285 1
+ 17 127
+ 51 3287
+ 225 246
= 1 3289
= 3289 1
+ 127 2139
+ 225 2141
= 3293 1
+ 51 133
+ 51 3284
= 3296 415
+ 225 1
+ 1 225
= 3298 3299
spec 15 127 1481
spec 3300 17 3301
refl 3295
law 3303
subst 3297 133 3287 3302 3304
+ 225 415
+ 51 3298
= 3306 3307
+ 362 8
+ 362 1
+ 5 3310
= 3309 3311
all 3312
spec 34 127 1481
spec 3313 51 3314
spec 3308 17 3315
subst 3294 3295 3288 3305 3316
= 3289 3298
refl 3283
law 3319
subst 3318 168 2139 2264 3320
subst 3291 3292 3288 3317 3321
subst 3290 3283 3288 3322 3320
+ 3287 51
+ 112 225
+ 3325 51
= 3326 1
+ 51 127
+ 17 3328
spec 2154 127 2160
+ 127 51
+ 17 3331
+ 225 51
+ 112 3333
= 3334 113
spec 3300 51 3301
refl 3332
law 3337
subst 3335 3331 3328 3336 3338
+ 3325 1
+ 112 3298
= 3340 3341
spec 2310 127 2311
spec 3342 51 3343
subst 3327 3332 3329 3339 3344
subst 3327 3329 3288 3330 3345
s 3287
= 1 3326
+ 3287 0
s 3349
+ 3325 0
s 3351
= 3352 193
add0 3287
law 3354
refl 3350
law 3356
subst 3353 3349 3287 3355 3357
addS 3287 0
law 3359
subst 3327 3350 3347 3358 3360
refl 3324
law 3362
subst 3348 3324 3347 3361 3363
= 3285 193
refl 3282
law 3366
subst 3365 133 3287 3302 3367
subst 3286 3347 3324 3364 3368
subst 3286 3324 3288 3346 3369
subst 3286 3288 3283 3323 3370
+ 939 449
= 169 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 1451
all 3377
all 3378
* 362 112
s 3380
+ 3381 1
+ 449 225
s 3383
* 3384 5
s 3385
= 3382 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 3380
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
imp 3399 89
imp 3379 3400
imp 3401 89
imp 3402 89
imp 357 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
+ 1435 501
= 169 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 3023
all 3417
all 3418
s 1179
* 3420 5
s 3421
= 386 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 112
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 89
imp 3419 3436
imp 3437 89
imp 3438 89
imp 357 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
s 3412
= 169 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 3023
all 3453
all 3454
* 112 939
s 3456
+ 3457 1
s 3420
* 3459 5
s 3460
= 3458 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 3456
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3455 3475
imp 3476 89
imp 3477 89
imp 357 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3447 3486
imp 900 3093
all 3488
all 3489
imp 3490 977
imp 3491 89
imp 3492 89
imp 357 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 448 3093
all 3502
all 3503
* 112 1435
s 3505
+ 3506 1
= 3507 471
imp 3508 89
all 3509
imp 3510 89
+ 476 3505
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 89
imp 3504 3520
imp 3521 89
imp 3522 89
imp 357 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3501 3531
all 3532
spec 1018 225 1481
spec 3533 133 3534
spec 3487 606 3535
* 449 112
s 3537
+ 3538 1
= 3539 3422
imp 3540 89
all 3541
imp 3542 89
+ 3427 3537
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3543 3549
imp 3550 89
imp 3551 89
imp 3419 3552
imp 3553 89
imp 3554 89
imp 357 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3053 3563
spec 3564 1 1481
mp 1476 3565 1481
mp 3411 3536 3566
subst 3281 3282 3283 3371 3567
subst 3197 3198 148 3250 3568
intro 3569
mp 2962 1481 1481
intro 3571
intro 3572
mp 2964 1481 3573
intro 3574
dne 3575
mp 2962 3570 3576
intro 3577
mp 1476 1481 1481
intro 3579
intro 3580
mp 2964 1481 3581
intro 3582
dne 3583
mp 1476 3578 3584
intro 3585
mp 2965 3586 1481
mp 3161 1481 3587
intro 3588
gen 3589
mp 2967 3121 3590
intro 3591
dne 3592
intro 3593
gen 3594
intro 3595
gen 3596
mp 2806 2960 3597
intro 3598
gen 3599
gen 3600
gen 3601
mp 1225 2751 3602
intro 3603
+ 1140 1097
* 1142 5
+ 3605 3606
+ 3607 1
= 3608 1143
imp 3609 89
all 3610
imp 3611 89
= 1139 3607
imp 3613 89
all 3614
imp 3615 89
+ 1280 1097
* 1142 17
+ 3617 3618
= 1621 3619
imp 3620 89
all 3621
imp 3622 89
+ 3619 1
= 3624 5
imp 3625 89
all 3626
imp 3627 89
imp 3628 1625
imp 3623 3629
* 1 1
* 341 3631
+ 3632 51
* 3633 1142
= 1814 5
imp 3635 89
all 3636
imp 3637 89
imp 108 3638
imp 1818 3639
all 3640
+ 3632 1097
* 1142 1
+ 3642 3643
* 193 193
* 341 3645
+ 3646 51
spec 125 3647 1481
spec 3641 3644 3648
spec 3630 3634 3649
= 3647 3644
= 1138 1
imp 3652 1625
spec 110 3647 1481
spec 3653 3644 3654
+ 3631 3631
+ 1 3656
+ 1 3657
+ 1 3658
+ 1 3659
+ 51 3660
+ 51 3661
+ 51 3662
= 1 3607
= 3607 1
+ 51 3656
+ 51 3666
+ 51 3667
+ 1 1
+ 1 3669
+ 1 3670
+ 3668 3671
+ 653 653
+ 51 3673
+ 51 3674
+ 51 3675
+ 5 5
+ 5 3677
+ 5 3678
+ 3676 3679
= 3680 1
+ 3667 3671
+ 51 3682
+ 3675 3679
+ 51 3684
= 3685 415
= 3684 1
+ 3666 3671
+ 51 3688
+ 3674 3679
+ 51 3690
= 3691 415
= 3690 1
+ 3656 3671
+ 51 3694
+ 3673 3679
+ 51 3696
= 3697 415
= 3696 1
+ 1 3631
+ 1 3700
+ 1 3701
+ 1 3702
+ 3631 3703
+ 5 653
+ 5 3705
+ 5 3706
+ 5 3707
+ 653 3708
= 3709 1
+ 3631 3702
+ 1 3711
+ 653 3707
+ 5 3713
= 3714 8
= 3713 1
+ 3631 3701
+ 1 3717
+ 653 3706
+ 5 3719
= 3720 8
= 3719 1
+ 3631 3700
+ 1 3723
+ 653 3705
+ 5 3725
= 3726 8
+ 653 8
+ 653 1
+ 5 3729
= 3728 3730
+ 1279 8
+ 1279 1
+ 5 3733
= 3732 3734
all 3735
spec 34 3631 1481
spec 3736 1 3737
spec 3731 3631 3738
refl 3724
law 3740
subst 3727 3723 3657 3739 3741
spec 3731 3700 3738
subst 3722 3724 3658 3742 3743
refl 3718
law 3745
subst 3721 3717 3658 3744 3746
spec 3731 3701 3738
subst 3716 3718 3659 3747 3748
refl 3712
law 3750
subst 3715 3711 3659 3749 3751
spec 3731 3702 3738
subst 3710 3712 3660 3752 3753
+ 3631 3671
+ 3631 3755
+ 653 3679
+ 653 3757
= 3758 3729
= 3757 1
+ 3631 3670
+ 1 3761
+ 653 3678
+ 5 3763
= 3764 8
= 3763 1
+ 3631 3669
+ 1 3767
+ 653 3677
+ 5 3769
= 3770 8
= 3769 1
+ 3631 1
+ 1 3773
+ 653 5
+ 5 3775
= 3776 8
+ 1 653
= 3729 3778
spec 15 3631 1481
spec 3779 1 3780
refl 3774
law 3782
subst 3777 3773 3700 3781 3783
spec 3731 1 3738
subst 3772 3774 3701 3784 3785
refl 3768
law 3787
subst 3771 3767 3701 3786 3788
spec 3731 3669 3738
subst 3766 3768 3702 3789 3790
refl 3762
law 3792
subst 3765 3761 3702 3791 3793
spec 3731 3670 3738
subst 3760 3762 3703 3794 3795
refl 3756
law 3797
subst 3759 3755 3703 3796 3798
+ 3673 1
+ 653 3729
= 3800 3801
+ 1279 5
+ 3803 1
= 3804 3732
all 3805
spec 23 3631 1481
spec 3806 3631 3807
spec 3802 3671 3808
subst 3699 3756 3704 3799 3809
subst 3699 3704 3660 3754 3810
refl 3695
law 3812
subst 3698 3694 3660 3811 3813
+ 3674 1
+ 51 3800
= 3815 3816
spec 2171 3656 2172
spec 3817 3671 3818
subst 3693 3695 3661 3814 3819
refl 3689
law 3821
subst 3692 3688 3661 3820 3822
+ 3675 1
+ 51 3815
= 3824 3825
spec 2171 3666 2172
spec 3826 3671 3827
subst 3687 3689 3662 3823 3828
refl 3683
law 3830
subst 3686 3682 3662 3829 3831
+ 3676 1
+ 51 3824
= 3833 3834
spec 2171 3667 2172
spec 3835 3671 3836
subst 3681 3683 3663 3832 3837
+ 3668 3643
+ 3676 3606
= 3840 3833
= 3606 1
* 2546 1
* 2546 5
= 3844 1
* 2545 1
+ 55 3846
* 2545 5
+ 343 3848
= 3849 1
+ 1 3846
+ 5 3848
= 3852 8
= 3848 1
+ 55 1767
* 1730 5
+ 343 3856
= 3857 1
+ 1 1767
+ 5 3856
= 3860 8
= 3856 1
+ 343 343
= 3863 1
+ 1 55
+ 5 343
= 3866 8
spec 56 1 1481
refl 3865
law 3869
subst 3867 55 1 3868 3870
+ 1 343
= 3863 3872
refl 2225
law 3874
subst 3873 55 1 3868 3875
subst 3864 3865 3669 3871 3876
spec 2226 1 2232
subst 3862 2225 3669 3877 3878
refl 3859
law 3880
subst 3861 1767 3669 3879 3881
+ 1 3856
= 3857 3883
refl 3855
law 3885
subst 3884 55 1 3868 3886
subst 3858 3859 3670 3882 3887
= 3846 3855
spec 2230 1730 2231
spec 3889 1 3890
subst 3854 3855 3670 3888 3891
refl 3851
law 3893
subst 3853 3846 3670 3892 3894
+ 1 3848
= 3849 3896
refl 3847
law 3898
subst 3897 55 1 3868 3899
subst 3850 3851 3671 3895 3900
= 3843 3847
spec 2230 2545 2231
spec 3902 1 3903
subst 3845 3847 3671 3901 3904
= 3606 64
refl 3643
law 3907
subst 3906 1142 2546 2613 3908
subst 3842 3843 3671 3905 3909
refl 3839
law 3911
subst 3841 3643 3671 3910 3912
+ 1 3606
= 3607 3914
= 3605 1
+ 3656 2545
+ 3673 2545
= 3918 1
+ 51 3631
+ 51 3920
+ 51 3921
+ 3631 3922
+ 51 653
+ 51 3924
+ 51 3925
+ 653 3926
= 3927 1
+ 3631 3921
+ 51 3929
+ 653 3925
+ 51 3931
= 3932 415
= 3931 1
+ 3631 3920
+ 51 3935
+ 653 3924
+ 51 3937
= 3938 415
+ 653 415
+ 51 3729
= 3940 3941
spec 3736 51 3737
spec 3942 3631 3943
refl 3936
law 3945
subst 3939 3935 3666 3944 3946
spec 3942 3920 3943
subst 3934 3936 3667 3947 3948
refl 3930
law 3950
subst 3933 3929 3667 3949 3951
spec 3942 3921 3943
subst 3928 3930 3668 3952 3953
+ 3631 2545
+ 3631 3955
+ 653 2545
+ 653 3957
= 3958 3729
= 3957 1
+ 3631 1730
+ 51 3961
+ 653 1730
+ 51 3963
= 3964 415
= 3963 1
+ 3631 51
+ 51 3967
+ 653 51
+ 51 3969
= 3970 415
spec 3779 51 3780
refl 3968
law 3973
subst 3971 3967 3920 3972 3974
spec 3942 51 3943
subst 3966 3968 3921 3975 3976
refl 3962
law 3978
subst 3965 3961 3921 3977 3979
spec 3942 1730 3943
subst 3960 3962 3922 3980 3981
refl 3956
law 3983
subst 3959 3955 3922 3982 3984
spec 3802 2545 3808
subst 3919 3956 3923 3985 3986
subst 3919 3923 3668 3954 3987
+ 3656 1097
+ 3673 1097
= 3990 3800
refl 3989
law 3992
subst 3991 1097 2545 2608 3993
+ 1 1097
= 3605 3995
= 1140 1
* 1730 3631
* 1730 653
= 3999 1
* 51 3631
+ 4001 4001
* 51 653
+ 4003 4003
= 4004 1
+ 3631 4001
+ 653 4003
= 4007 3729
spec 56 3631 1481
refl 4006
law 4010
subst 4008 4001 3631 4009 4011
+ 1 4003
= 4004 4013
refl 4002
law 4015
subst 4014 4001 3631 4009 4016
subst 4005 4006 3656 4012 4017
spec 2226 3631 2232
subst 4000 4002 3656 4018 4019
* 1 653
= 1140 4021
refl 3632
law 4023
subst 4022 341 1730 1751 4024
subst 3997 3998 3656 4020 4025
refl 3642
law 4027
subst 3996 3632 3656 4026 4028
subst 3916 3989 3917 3994 4029
subst 3916 3917 3668 3988 4030
refl 3644
law 4032
subst 3915 3642 3668 4031 4033
subst 3665 3839 3672 3913 4034
subst 3665 3672 3663 3838 4035
subst 3664 3644 3663 4036 4033
+ 3662 51
+ 5 3673
+ 5 4039
+ 5 4040
+ 5 4041
+ 51 4042
+ 51 4043
+ 4044 51
= 4045 1
+ 3661 51
+ 51 4047
+ 4043 51
+ 51 4049
= 4050 415
= 4049 1
+ 3660 51
+ 51 4053
+ 4042 51
+ 51 4055
= 4056 415
= 4055 1
+ 51 3659
+ 1 4059
+ 5 415
= 4061 2169
spec 34 1 1481
spec 33 51 4063
spec 4062 3659 4064
+ 3659 51
+ 1 4066
+ 4041 51
+ 5 4068
= 4069 8
= 4068 1
+ 51 3658
+ 1 4072
spec 4062 3658 4064
+ 3658 51
+ 1 4075
+ 4040 51
+ 5 4077
= 4078 8
= 4077 1
+ 51 3657
+ 1 4081
spec 4062 3657 4064
+ 3657 51
+ 1 4084
+ 4039 51
+ 5 4086
= 4087 8
= 4086 1
+ 1 3666
spec 4062 3656 4064
+ 3656 51
+ 1 4092
+ 3673 51
+ 5 4094
= 4095 8
= 4094 1
+ 3631 3967
+ 653 3969
= 4099 3729
refl 4098
law 4101
subst 4100 3967 3920 3972 4102
spec 3802 51 3808
subst 4097 4098 3935 4103 4104
subst 4097 3935 3666 3944 4105
refl 4093
law 4107
subst 4096 4092 3666 4106 4108
+ 4039 1
+ 5 3800
= 4110 4111
spec 23 1 1481
spec 22 3656 4113
spec 4112 51 4114
subst 4089 4093 4090 4109 4115
subst 4089 4090 4081 4091 4116
refl 4085
law 4118
subst 4088 4084 4081 4117 4119
+ 4040 1
+ 5 4110
= 4121 4122
spec 22 3657 4113
spec 4123 51 4124
subst 4080 4085 4082 4120 4125
subst 4080 4082 4072 4083 4126
refl 4076
law 4128
subst 4079 4075 4072 4127 4129
+ 4041 1
+ 5 4121
= 4131 4132
spec 22 3658 4113
spec 4133 51 4134
subst 4071 4076 4073 4130 4135
subst 4071 4073 4059 4074 4136
refl 4067
law 4138
subst 4070 4066 4059 4137 4139
+ 4042 1
+ 5 4131
= 4141 4142
spec 22 3659 4113
spec 4143 51 4144
subst 4058 4067 4060 4140 4145
subst 4058 4060 3661 4065 4146
refl 4054
law 4148
subst 4057 4053 3661 4147 4149
+ 4043 1
+ 51 4141
= 4151 4152
spec 2171 3660 2172
spec 4153 51 4154
subst 4052 4054 3662 4150 4155
refl 4048
law 4157
subst 4051 4047 3662 4156 4158
+ 4044 1
+ 51 4151
= 4160 4161
spec 2171 3661 2172
spec 4162 51 4163
subst 4046 4048 3663 4159 4164
= 1138 1763
= 1137 1
+ 51 3701
* 1730 4168
+ 51 3706
* 1730 4170
= 4171 1
+ 4168 4168
+ 4170 4170
= 4174 1
+ 3701 4168
+ 51 4176
+ 3706 4170
+ 51 4178
= 4179 415
= 4178 1
+ 3700 4168
+ 1 4182
+ 3705 4170
+ 5 4184
= 4185 8
= 4184 1
+ 3631 4168
+ 1 4188
+ 653 4170
+ 5 4190
= 4191 8
= 4190 1
+ 51 3717
+ 51 3719
= 4195 415
refl 4194
law 4197
subst 4196 3717 3658 3744 4198
spec 3942 3701 3943
subst 4193 4194 4072 4199 4200
refl 4189
law 4202
subst 4192 4188 4072 4201 4203
+ 3705 1
= 4205 3730
spec 22 3631 4113
spec 4206 4168 4207
subst 4187 4189 4073 4204 4208
subst 4187 4073 4059 4074 4209
refl 4183
law 4211
subst 4186 4182 4059 4210 4212
+ 3706 1
+ 5 4205
= 4214 4215
spec 22 3700 4113
spec 4216 4168 4217
subst 4181 4183 4060 4213 4218
subst 4181 4060 3661 4065 4219
refl 4177
law 4221
subst 4180 4176 3661 4220 4222
+ 4170 1
+ 51 4214
= 4224 4225
spec 2171 3701 2172
spec 4226 4168 4227
subst 4175 4177 3662 4223 4228
* 51 4168
+ 4230 4230
* 51 4170
+ 4232 4232
= 4233 1
+ 4168 4230
+ 4170 4232
= 4236 4224
= 4232 1
* 51 3701
+ 2185 4239
* 51 3706
+ 2185 4241
= 4242 1
+ 51 4239
+ 51 4241
= 4245 415
= 4241 1
* 51 3700
+ 55 4248
* 51 3705
+ 343 4250
= 4251 1
+ 1 4248
+ 5 4250
= 4254 8
= 4250 1
+ 55 4001
+ 343 4003
= 4258 1
+ 1 4001
+ 5 4003
= 4261 8
refl 4260
law 4263
subst 4262 4001 3631 4009 4264
= 4258 4013
refl 4257
law 4267
subst 4266 55 1 3868 4268
subst 4259 4260 3700 4265 4269
spec 2211 1 2212
spec 2210 3631 4271
subst 4256 4257 3700 4270 4272
refl 4253
law 4274
subst 4255 4248 3700 4273 4275
+ 1 4250
= 4251 4277
refl 4249
law 4279
subst 4278 55 1 3868 4280
subst 4252 4253 3701 4276 4281
spec 2210 3700 4271
subst 4247 4249 3701 4282 4283
refl 4244
law 4285
subst 4246 4239 3701 4284 4286
+ 1 4241
= 4242 4288
refl 4240
law 4290
subst 4289 2185 51 2200 4291
subst 4243 4244 4168 4287 4292
spec 2207 3701 2213
subst 4238 4240 4168 4293 4294
refl 4235
law 4296
subst 4237 4230 4168 4295 4297
+ 1 4232
= 4233 4299
refl 4231
law 4301
subst 4300 4230 4168 4295 4302
subst 4234 4235 4173 4298 4303
spec 2226 4168 2232
subst 4172 4231 4173 4304 4305
subst 4172 4173 3662 4229 4306
* 1730 3645
* 1730 1136
= 4309 1767
= 1136 1
* 415 415
* 2167 2167
= 4313 1
+ 415 3700
spec 2171 1 2172
spec 2170 3700 4316
* 1 415
+ 2205 4318
* 51 2167
* 5 2167
+ 4320 4321
= 4322 1
+ 415 4318
+ 2167 4321
= 4325 2168
= 4321 1
+ 52 3631
* 5 51
+ 4329 653
= 4330 3778
spec 53 1 1481
refl 4328
law 4333
subst 4331 52 1 4332 4334
* 5 415
+ 4329 59
= 4336 4337
spec 74 1 1481
spec 73 51 4339
spec 4338 1 4340
subst 4327 4328 3700 4335 4341
refl 4324
law 4343
subst 4326 4318 3700 4342 4344
+ 1 4321
= 4322 4346
= 4320 1
+ 2185 343
= 4349 1
+ 51 55
+ 51 343
= 4352 415
refl 4351
law 4354
subst 4353 55 1 3868 4355
= 4349 3872
refl 2206
law 4358
subst 4357 2185 51 2200 4359
subst 4350 4351 415 4356 4360
spec 2207 1 2213
subst 4348 2206 415 4361 4362
refl 4319
law 4364
subst 4347 2205 415 4363 4365
subst 4323 4324 4315 4345 4366
spec 2230 1 2231
spec 2229 415 4368
subst 4314 4319 4315 4367 4369
subst 4314 4315 4168 4317 4370
* 415 193
* 2167 6
= 4373 2227
= 6 1
spec 15 1 1481
spec 14 51 4376
+ 5 51
= 1 4378
= 4378 1
+ 1 0
s 4381
+ 5 0
s 4383
= 4384 193
add0 1
law 4386
refl 4382
law 4388
subst 4385 4381 1 4387 4389
addS 1 0
law 4391
subst 4380 4382 193 4390 4392
refl 1763
law 4394
subst 4379 1763 193 4393 4395
subst 4375 1763 415 4377 4396
refl 4372
law 4398
subst 4374 193 415 4397 4399
* 1 6
= 1136 4401
refl 3645
law 4403
subst 4402 193 415 4397 4404
subst 4311 4372 4312 4400 4405
subst 4311 4312 4168 4371 4406
refl 4308
law 4408
subst 4310 3645 4168 4407 4409
* 1 1136
= 1137 4411
refl 3646
law 4413
subst 4412 341 1730 1751 4414
subst 4167 4308 4169 4410 4415
subst 4167 4169 3662 4307 4416
refl 3647
law 4418
subst 4166 3646 3662 4417 4419
subst 3652 4038 3663 4165 4420
subst 3652 3663 3644 4037 4421
mp 3651 3655 4422
mp 3616 3650 4423
+ 1140 1142
s 2358
* 4426 653
+ 4425 4427
+ 4428 1
= 4429 1143
imp 4430 89
all 4431
imp 4432 89
= 3608 4428
imp 4434 89
all 4435
imp 4436 89
+ 1280 1142
* 4426 1279
+ 4438 4439
= 3624 4440
imp 4441 89
all 4442
imp 4443 89
+ 4440 1
= 4445 5
imp 4446 89
all 4447
imp 4448 89
imp 4449 3628
imp 4444 4450
+ 1819 1097
* 1142 112
+ 4452 4453
+ 4454 1
= 4455 17
imp 4456 89
all 4457
imp 4458 89
= 4455 5
imp 4460 89
all 4461
imp 4462 89
imp 108 4463
imp 4459 4464
all 4465
+ 3632 1142
* 4426 3631
+ 4467 4468
spec 125 3644 1481
spec 4466 4469 4470
spec 4451 3634 4471
+ 3606 1
= 4473 4427
imp 4474 89
all 4475
imp 4476 89
+ 3605 1
= 4478 4425
imp 4479 89
all 4480
imp 4481 89
+ 3617 1
= 4483 4438
imp 4484 89
all 4485
imp 4486 89
+ 3618 1
= 4488 5
imp 4489 89
all 4490
imp 4491 89
+ 4438 5
= 3624 4493
imp 4494 89
all 4495
imp 4496 89
imp 4492 4497
imp 4487 4498
+ 4452 1
+ 1819 1142
= 4500 4501
imp 4502 89
all 4503
imp 4504 89
+ 4452 17
+ 4506 1
+ 4501 5
= 4507 4508
imp 4509 89
all 4510
imp 4511 89
imp 108 4512
imp 4505 4513
all 4514
+ 1563 1097
+ 4516 1
= 4517 112
imp 4518 89
all 4519
imp 4520 89
+ 4516 17
+ 4522 1
= 4523 135
imp 4524 89
all 4525
imp 4526 89
imp 108 4527
imp 4521 4528
all 4529
all 4530
spec 144 3642 1481
spec 4531 4467 4532
spec 4515 3643 4533
spec 4499 4468 4534
+ 3642 51
= 4536 4467
spec 4480 51 1481
+ 3605 51
= 4539 1
+ 51 3668
= 1 4425
= 4425 1
+ 3656 2546
+ 3673 2546
= 4545 1
+ 51 3922
+ 3631 4547
+ 51 3926
+ 653 4549
= 4550 1
+ 51 3923
+ 51 3927
= 4553 415
refl 4552
law 4555
subst 4554 3923 3668 3954 4556
spec 3942 3922 3943
subst 4551 4552 4541 4557 4558
+ 3631 2546
+ 3631 4560
+ 653 2546
+ 653 4562
= 4563 3729
= 4562 1
+ 51 3955
+ 51 3957
= 4567 415
refl 4566
law 4569
subst 4568 3955 3922 3982 4570
spec 3942 2545 3943
subst 4565 4566 4547 4571 4572
refl 4561
law 4574
subst 4564 4560 4547 4573 4575
spec 3802 2546 3808
subst 4546 4561 4548 4576 4577
subst 4546 4548 4541 4559 4578
+ 3656 1142
+ 3673 1142
= 4581 3800
refl 4580
law 4583
subst 4582 1142 2546 2613 4584
+ 1 1142
= 4425 4586
refl 4467
law 4588
subst 4587 3632 3656 4026 4589
subst 4543 4580 4544 4585 4590
subst 4543 4544 4541 4579 4591
subst 4542 4467 4541 4592 4589
+ 3668 51
+ 3676 51
= 4595 1
+ 3667 51
+ 51 4597
+ 3675 51
+ 51 4599
= 4600 415
= 4599 1
+ 3666 51
+ 51 4603
+ 3674 51
+ 51 4605
= 4606 415
= 4605 1
+ 51 4092
+ 51 4094
= 4610 415
refl 4609
law 4612
subst 4611 4092 3666 4106 4613
spec 3817 51 3818
subst 4608 4609 3667 4614 4615
refl 4604
law 4617
subst 4607 4603 3667 4616 4618
spec 3826 51 3827
subst 4602 4604 3668 4619 4620
refl 4598
law 4622
subst 4601 4597 3668 4621 4623
spec 3835 51 3836
subst 4596 4598 4541 4624 4625
= 4539 1763
refl 4536
law 4628
subst 4627 3642 3668 4031 4629
subst 4540 4594 4541 4626 4630
subst 4540 4541 4467 4593 4631
mp 4537 4538 4632
intro 4633
mp 4482 4535 4634
= 2671 4426
imp 4636 89
all 4637
imp 4638 89
* 4426 5
= 4488 4640
imp 4641 89
all 4642
imp 4643 89
imp 108 4644
imp 4639 4645
all 4646
= 2671 112
imp 4648 89
all 4649
imp 4650 89
= 4488 148
imp 4652 89
all 4653
imp 4654 89
imp 108 4655
imp 4651 4656
all 4657
all 4658
spec 157 1142 1481
spec 4659 4426 4660
spec 4647 1 4661
spec 4646 3631 4662
+ 1142 341
= 4664 4426
spec 4637 341 1481
= 4664 1
+ 51 2546
+ 51 4668
= 1 4426
= 4426 1
+ 4668 51
= 4672 1
+ 2546 51
+ 51 4674
= 4675 415
= 4674 1
+ 51 2549
= 4678 415
refl 4678
law 4680
subst 4679 2549 2546 2567 4681
+ 2546 1
+ 51 2562
= 4683 4684
spec 2171 2545 2172
spec 4685 51 4686
subst 4677 4678 4668 4682 4687
refl 4675
law 4689
subst 4676 4674 4668 4688 4690
+ 4668 1
+ 51 4683
= 4692 4693
spec 2171 2546 2172
spec 4694 51 4695
subst 4673 4675 4669 4691 4696
s 4668
= 1 4672
+ 4668 0
s 4700
= 4701 193
add0 4668
law 4703
refl 4701
law 4705
subst 4702 4700 4668 4704 4706
addS 4668 0
law 4708
subst 4673 4701 4698 4707 4709
refl 4672
law 4711
subst 4699 4672 4698 4710 4712
= 4426 193
= 2358 1
s 2546
= 1 4674
+ 2546 0
s 4718
= 4719 193
add0 2546
law 4721
refl 4719
law 4723
subst 4720 4718 2546 4722 4724
addS 2546 0
law 4726
subst 4677 4719 4716 4725 4727
refl 4674
law 4729
subst 4717 4674 4716 4728 4730
= 2358 193
refl 2358
law 4733
subst 4732 1142 2546 2613 4734
subst 4715 4716 4674 4731 4735
subst 4715 4674 4668 4688 4736
refl 4426
law 4738
subst 4714 2358 4668 4737 4739
subst 4671 4698 4672 4713 4740
subst 4671 4672 4669 4697 4741
subst 4670 4426 4669 4742 4739
+ 2546 1730
= 4744 1
+ 2545 1730
+ 51 4746
= 4747 415
= 4746 1
+ 51 2617
= 4750 415
refl 4750
law 4752
subst 4751 2617 2546 2618 4753
spec 2564 1730 2565
subst 4749 4750 4668 4754 4755
refl 4747
law 4757
subst 4748 4746 4668 4756 4758
spec 4685 1730 4686
subst 4745 4747 4669 4759 4760
+ 2546 341
= 4762 4683
refl 4762
law 4764
subst 4763 341 1730 1751 4765
= 4664 2322
refl 4664
law 4768
subst 4767 1142 2546 2613 4769
subst 4667 4762 4744 4766 4770
subst 4667 4744 4669 4761 4771
subst 4667 4669 4426 4743 4772
mp 4665 4666 4773
intro 4774
mp 4639 4663 4775
spec 1134 1 1481
mp 1134 4776 4777
mp 4477 4635 4778
mp 4437 4472 4779
= 4469 3634
= 4428 1
imp 4782 4449
spec 110 4469 1481
spec 4783 3634 4784
+ 3631 3656
+ 3631 4786
+ 3631 4787
+ 3631 4788
+ 3631 4789
+ 3631 4790
+ 51 4791
+ 51 4792
+ 51 4793
+ 51 4794
= 1 1143
= 1143 1
* 3666 2546
* 3674 2546
= 4799 1
+ 2546 4791
+ 653 3673
+ 653 4802
+ 653 4803
+ 653 4804
+ 653 4805
+ 653 4806
+ 2546 4807
= 4808 1
+ 2545 4791
+ 51 4810
+ 2545 4807
+ 51 4812
= 4813 415
= 4812 1
+ 1730 4791
+ 51 4816
+ 1730 4807
+ 51 4818
= 4819 415
spec 2556 4791 2557
refl 4817
law 4822
subst 4820 4816 4793 4821 4823
spec 2564 4791 2565
subst 4815 4817 4794 4824 4825
refl 4811
law 4827
subst 4814 4810 4794 4826 4828
spec 4685 4791 4686
subst 4809 4811 4795 4829 4830
* 51 2546
* 3656 2546
+ 4832 4833
* 3673 2546
+ 4832 4835
= 4836 1
+ 2546 4833
+ 2546 4835
= 4839 4683
= 4835 1
+ 4787 4787
+ 4803 4803
= 4843 1
+ 4786 4787
+ 3631 4845
+ 4802 4803
+ 653 4847
= 4848 3729
= 4847 1
+ 3656 4787
+ 3631 4851
+ 3673 4803
+ 653 4853
= 4854 3729
spec 3802 4787 3808
refl 4852
law 4857
subst 4855 4851 4789 4856 4858
+ 4802 1
+ 653 3800
= 4860 4861
spec 3806 3656 3807
spec 4862 4787 4863
subst 4850 4852 4790 4859 4864
refl 4846
law 4866
subst 4849 4845 4790 4865 4867
+ 4803 1
+ 653 4860
= 4869 4870
spec 3806 4786 3807
spec 4871 4787 4872
subst 4844 4846 4791 4868 4873
* 3631 2546
+ 4875 4875
* 653 2546
+ 4877 4877
= 4878 1
+ 4787 4875
+ 4803 4877
= 4881 4869
= 4877 1
* 3631 51
* 3631 2545
+ 4884 4885
* 653 51
* 653 2545
+ 4887 4888
= 4889 1
+ 3631 4885
+ 653 4888
= 4892 3729
= 4888 1
* 3631 1730
+ 4884 4895
* 653 1730
+ 4887 4897
= 4898 1
+ 3631 4895
+ 653 4897
= 4901 3729
= 4897 1
+ 4884 4884
+ 4887 4887
= 4905 1
+ 3631 4884
+ 653 4887
= 4908 3729
spec 53 3631 1481
refl 4907
law 4911
subst 4909 4884 3631 4910 4912
+ 1 4887
= 4905 4914
refl 4904
law 4916
subst 4915 4884 3631 4910 4917
subst 4906 4907 3656 4913 4918
* 653 415
* 653 1
+ 4887 4921
= 4920 4922
* 1279 8
* 1279 5
* 1279 1
+ 4925 4926
= 4924 4927
all 4928
spec 74 3631 1481
spec 4929 51 4930
spec 4923 51 4931
subst 4903 4904 3656 4919 4932
refl 4900
law 4934
subst 4902 4895 3656 4933 4935
+ 1 4897
= 4898 4937
refl 4896
law 4939
subst 4938 4884 3631 4910 4940
subst 4899 4900 4786 4936 4941
spec 4923 1730 4931
subst 4894 4896 4786 4942 4943
refl 4891
law 4945
subst 4893 4885 4786 4944 4946
+ 1 4888
= 4889 4948
refl 4886
law 4950
subst 4949 4884 3631 4910 4951
subst 4890 4891 4787 4947 4952
spec 4923 2545 4931
subst 4883 4886 4787 4953 4954
refl 4880
law 4956
subst 4882 4875 4787 4955 4957
+ 1 4877
= 4878 4959
refl 4876
law 4961
subst 4960 4875 4787 4955 4962
subst 4879 4880 4842 4958 4963
* 3673 1
+ 4921 4921
= 4965 4966
* 3803 1
+ 4926 59
= 4968 4969
all 4970
spec 80 3631 1481
spec 4971 3631 4972
spec 4967 2546 4973
subst 4841 4876 4842 4964 4974
subst 4841 4842 4791 4874 4975
refl 4838
law 4977
subst 4840 4833 4791 4976 4978
+ 1 4835
= 4836 4980
= 4832 1
* 51 2545
+ 2185 4983
= 4984 1
+ 51 4983
= 4986 415
= 4983 1
+ 2185 2619
= 4989 1
+ 51 2619
= 4991 415
refl 4991
law 4993
subst 4992 2619 1730 2639 4994
= 4989 2643
refl 4989
law 4997
subst 4996 2185 51 2200 4998
subst 4990 4991 2545 4995 4999
spec 2207 1730 2213
subst 4988 4989 2545 5000 5001
refl 4986
law 5003
subst 4987 4983 2545 5002 5004
+ 1 4983
= 4984 5006
refl 4984
law 5008
subst 5007 2185 51 2200 5009
subst 4985 4986 2546 5005 5010
spec 2207 2545 2213
subst 4982 4984 2546 5011 5012
refl 4834
law 5014
subst 4981 4832 2546 5013 5015
subst 4837 4838 4801 4979 5016
* 3674 1
+ 55 4965
= 5018 5019
spec 2230 3656 2231
spec 5020 2546 5021
subst 4800 4834 4801 5017 5022
subst 4800 4801 4795 4831 5023
* 3666 1142
* 3674 1142
= 5026 5018
refl 5025
law 5028
subst 5027 1142 2546 2613 5029
= 1143 1872
= 1141 1
= 1141 1763
refl 3633
law 5034
subst 5033 3632 3656 4026 5035
subst 5032 4092 3666 4106 5036
refl 3634
law 5038
subst 5031 3633 3666 5037 5039
subst 4797 5025 4798 5030 5040
subst 4797 4798 4795 5024 5041
subst 4796 3634 4795 5042 5039
+ 4541 4789
+ 51 3676
+ 5045 4805
= 5046 1
+ 3668 4789
+ 51 5048
+ 3676 4805
+ 51 5050
= 5051 415
= 5050 1
+ 3667 4789
+ 51 5054
+ 3675 4805
+ 51 5056
= 5057 415
= 5056 1
+ 3666 4789
+ 51 5060
+ 3674 4805
+ 51 5062
= 5063 415
= 5062 1
+ 3656 4789
+ 51 5066
+ 3673 4805
+ 51 5068
= 5069 415
spec 3802 4789 3808
refl 5067
law 5072
subst 5070 5066 4791 5071 5073
spec 3817 4789 3818
subst 5065 5067 4792 5074 5075
refl 5061
law 5077
subst 5064 5060 4792 5076 5078
spec 3826 4789 3827
subst 5059 5061 4793 5079 5080
refl 5055
law 5082
subst 5058 5054 4793 5081 5083
spec 3835 4789 3836
subst 5053 5055 4794 5084 5085
refl 5049
law 5087
subst 5052 5048 4794 5086 5088
+ 5045 1
+ 51 3833
= 5090 5091
spec 2171 3668 2172
spec 5092 4789 5093
subst 5047 5049 4795 5089 5094
+ 4541 4468
+ 5045 4427
= 5097 5090
= 4427 1
* 4669 3631
* 4669 653
= 5101 1
* 4668 3631
+ 4001 5103
* 4668 653
+ 4003 5105
= 5106 1
+ 3631 5103
+ 653 5105
= 5109 3729
= 5105 1
* 2546 3631
+ 4001 5112
* 2546 653
+ 4003 5114
= 5115 1
+ 3631 5112
+ 653 5114
= 5118 3729
= 5114 1
* 2545 3631
+ 4001 5121
* 2545 653
+ 4003 5123
= 5124 1
+ 3631 5121
+ 653 5123
= 5127 3729
= 5123 1
+ 4001 3998
+ 4003 3999
= 5131 1
+ 3631 3998
+ 653 3999
= 5134 3729
refl 5133
law 5136
subst 5135 3998 3656 4020 5137
+ 1 3999
= 5131 5139
refl 5130
law 5141
subst 5140 4001 3631 4009 5142
subst 5132 5133 4786 5138 5143
spec 3889 3631 3890
subst 5129 5130 4786 5144 5145
refl 5126
law 5147
subst 5128 5121 4786 5146 5148
+ 1 5123
= 5124 5150
refl 5122
law 5152
subst 5151 4001 3631 4009 5153
subst 5125 5126 4787 5149 5154
spec 3902 3631 3903
subst 5120 5122 4787 5155 5156
refl 5117
law 5158
subst 5119 5112 4787 5157 5159
+ 1 5114
= 5115 5161
refl 5113
law 5163
subst 5162 4001 3631 4009 5164
subst 5116 5117 4788 5160 5165
* 4668 1
+ 55 3843
= 5167 5168
spec 2230 2546 2231
spec 5169 3631 5170
subst 5111 5113 4788 5166 5171
refl 5108
law 5173
subst 5110 5103 4788 5172 5174
+ 1 5105
= 5106 5176
refl 5104
law 5178
subst 5177 4001 3631 4009 5179
subst 5107 5108 4789 5175 5180
* 4669 1
+ 55 5167
= 5182 5183
spec 2230 4668 2231
spec 5184 3631 5185
subst 5102 5104 4789 5181 5186
= 4427 4021
refl 4468
law 5189
subst 5188 4426 4669 4742 5190
subst 5099 5100 4789 5187 5191
refl 5096
law 5193
subst 5098 4468 4789 5192 5194
+ 1 4427
= 4428 5196
refl 4469
law 5198
subst 5197 4467 4541 4592 5199
subst 4782 5096 5044 5195 5200
subst 4782 5044 4795 5095 5201
subst 4782 4795 3634 5043 5202
mp 4781 4785 5203
mp 4433 4780 5204
mp 3612 4424 5205
gen 5206
mp 1148 3604 5207
intro 5208
+ 4329 1
= 5210 653
imp 5211 89
all 5212
imp 5213 89
= 8 4329
imp 5215 89
all 5216
imp 5217 89
* 17 51
= 25 5219
imp 5220 89
all 5221
imp 5222 89
+ 5219 1
= 5224 5
imp 5225 89
all 5226
imp 5227 89
imp 5228 108
imp 5223 5229
spec 125 1 1481
spec 124 52 5231
spec 5230 3631 5232
= 1 52
spec 110 1 1481
spec 109 52 5235
= 1 4329
refl 52
law 5238
subst 5237 52 1 4332 5239
mp 5234 5236 5240
mp 5218 5233 5241
= 3729 653
imp 5243 89
all 5244
imp 5245 89
= 5224 1279
imp 5247 89
all 5248
imp 5249 89
= 3733 5
imp 5251 89
all 5252
imp 5253 89
imp 5254 5228
imp 5250 5255
* 112 51
+ 5257 1
= 5258 17
imp 5259 89
all 5260
imp 5261 89
= 5258 5
imp 5263 89
all 5264
imp 5265 89
imp 108 5266
imp 5262 5267
all 5268
spec 125 52 1481
spec 5269 3631 5270
spec 5256 3631 5271
= 25 17
imp 5273 89
all 5274
imp 5275 89
= 5224 69
imp 5277 89
all 5278
imp 5279 89
imp 597 5280
imp 5276 5281
= 113 112
imp 5283 89
all 5284
imp 5285 89
+ 662 1
= 5287 148
imp 5288 89
all 5289
imp 5290 89
imp 108 5291
imp 5286 5292
all 5293
spec 157 1 1481
spec 156 1 5295
spec 5294 51 5296
spec 5282 1 5297
spec 92 1 1481
mp 92 5298 5299
= 0 1
imp 5301 89
imp 5302 597
imp 97 5303
spec 210 0 1481
spec 5304 1 5305
spec 97 1 1481
mp 97 5306 5307
refl 0
law 5309
subst 191 0 1 1481 5310
mp 191 1481 5311
intro 5312
mp 5302 5308 5313
mp 597 5300 5314
mp 5214 5272 5315
= 3631 3631
= 653 1
imp 5318 5254
spec 110 3631 1481
spec 5319 3631 5320
refl 3631
law 5322
mp 5317 5321 5323
mp 5246 5316 5324
mp 5214 5242 5325
mp 1134 1481 5326
intro 5327
= 1 3631
spec 109 3631 5235
subst 1681 1 0 1481 1759
= 1 1666
refl 1666
law 5333
subst 5332 1666 0 1770 5334
subst 5329 0 1 5331 5335
mp 5329 5330 5336
mp 1134 1481 5337
intro 5338
mp 192 5328 5339
intro 5340
dne 5341
gen 5342
mp 1135 5209 5343
intro 5344
imp 496 89
all 5346
imp 5347 89
imp 1128 5348
all 5349
imp 410 89
all 5351
imp 5352 89
ind 1128
spec 5351 51 1481
spec 1050 1 1481
mp 1050 5355 5356
intro 5357
mp 5353 5354 5358
imp 2971 517
all 5360
all 5361
imp 5362 2991
imp 5363 89
imp 5364 89
imp 357 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
* 1 17
spec 5374 5377 1481
* 112 362
s 5379
+ 5380 1
= 5381 2977
imp 5382 89
all 5383
imp 5384 89
+ 2982 5379
= 17 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
imp 5362 5394
imp 5395 89
imp 5396 89
imp 357 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 547 5405
* 112 449
s 5407
+ 5408 1
= 5409 471
imp 5410 89
all 5411
imp 5412 89
+ 476 5407
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 2754 5422
imp 5423 89
imp 5424 89
imp 357 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 1178 5433
all 5434
spec 1018 17 1481
spec 5435 5 5436
spec 5406 1 5437
mp 988 5438 1481
mp 1015 5378 5439
intro 5440
mp 5376 1481 5441
intro 5442
gen 5443
mp 1127 1481 5444
intro 5445
dne 5446
intro 5447
gen 5448
mp 5350 5359 5449
gen 5450
mp 1130 5345 5451
intro 5452
imp 1055 382
all 5454
all 5455
imp 5456 1074
imp 5457 89
imp 5458 89
imp 357 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1090 382
all 5468
all 5469
* 112 127
s 5471
+ 5472 1
= 5473 1099
imp 5474 89
all 5475
imp 5476 89
+ 1104 5471
= 17 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 5485 89
imp 5470 5486
imp 5487 89
imp 5488 89
imp 357 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5467 5497
spec 1018 1 1481
spec 1017 51 5499
spec 5498 1 5500
spec 1085 1 1481
mp 1085 5501 5502
gen 5503
mp 1125 5453 5504
intro 5505
= 5473 1060
imp 5507 89
all 5508
imp 5509 89
+ 1065 5471
= 17 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5510 5516
imp 5517 89
imp 5518 89
imp 5456 5519
imp 5520 89
imp 5521 89
imp 357 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 410 5530
spec 1017 0 5499
spec 5531 51 5532
mp 1050 5533 5356
subst 5467 55 1 3868 5534
gen 5535
mp 1086 5506 5536
intro 5537
= 51 350
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 348 5543
imp 5544 89
= 51 285
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 283 5550
imp 5551 89
s 3217
+ 5553 1
= 5554 368
imp 5555 89
all 5556
imp 5557 89
+ 373 3217
= 51 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5552 5566
imp 361 5567
all 5568
all 5569
imp 5545 89
imp 5570 5571
imp 5572 89
imp 5573 89
imp 5545 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
spec 1048 51 1481
s 2185
= 342 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 51
= 51 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
* 168 51
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 51 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
* 5 112
s 5610
+ 5611 1
* 366 51
s 5613
= 5612 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 5610
= 51 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5609 5627
imp 361 5628
all 5629
all 5630
imp 5594 89
imp 5631 5632
imp 5633 89
imp 5634 89
imp 5594 5635
imp 5636 89
spec 5577 51 1481
+ 341 0
= 5639 5581
spec 5583 0 1481
= 5639 1
= 1 5581
= 5581 1
= 5581 193
refl 5581
law 5646
subst 5645 2185 51 2200 5647
subst 5644 341 1730 1751 5648
subst 5643 5581 1730 5649 5647
= 5639 4381
refl 5639
law 5652
subst 5651 341 1730 1751 5653
subst 5642 2589 1730 2593 5654
subst 5642 1730 5581 5650 5655
mp 5640 5641 5656
intro 5657
mp 5585 1481 5658
* 0 5581
+ 5660 51
= 51 5661
spec 5589 0 1481
= 1 5661
= 5661 1
= 5661 1763
= 5660 1
* 0 1730
spec 49 1730 1481
= 5660 48
refl 5660
law 5671
subst 5670 5581 1730 5649 5672
subst 5667 5668 0 5669 5673
refl 5661
law 5675
subst 5666 5660 0 5674 5676
subst 5665 1761 51 1762 5677
subst 5664 5661 51 5678 5676
mp 5662 5663 5679
intro 5680
mp 5591 5659 5681
intro 5682
mp 5594 1481 5683
= 169 17
imp 5685 89
all 5686
imp 5687 89
spec 181 5 1481
= 2 17
imp 5690 89
all 5691
imp 5692 89
= 386 0
imp 5694 89
all 5695
imp 5696 89
= 386 5
imp 5698 89
all 5699
imp 5700 89
imp 97 5701
imp 5697 5702
= 224 17
imp 5704 89
all 5705
imp 5706 89
= 224 5
imp 5708 89
all 5709
imp 5710 89
imp 108 5711
imp 5707 5712
all 5713
spec 125 6 1481
spec 5714 0 5715
spec 5703 5 5716
mp 361 5717 1481
spec 97 5 1481
mp 5693 5718 5719
mp 5688 5689 5720
intro 5721
dne 5722
intro 5723
intro 5724
gen 5725
gen 5726
mp 5631 1481 5727
mp 5594 5728 5683
intro 5729
mp 5634 5684 5730
intro 5731
mp 5637 5638 5732
intro 5733
mp 5579 5580 5734
intro 5735
gen 5736
mp 1051 5538 5737
intro 5738
* 127 362
s 5740
+ 5741 1
= 5742 2977
imp 5743 89
all 5744
imp 5745 89
+ 2982 5740
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5362 5755
imp 5756 89
imp 5757 89
imp 357 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
= 169 1938
imp 5767 89
all 5768
imp 5769 89
imp 5770 1164
all 5771
all 5772
* 225 449
s 5774
+ 5775 1
s 444
* 5777 5
s 5778
= 5776 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 5774
= 17 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 89
imp 5773 5793
imp 5794 89
imp 5795 89
imp 357 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
= 7 690
imp 5805 89
all 5806
imp 5807 89
* 1 690
+ 5809 5
= 362 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 292
imp 5770 5818
all 5819
all 5820
imp 5821 89
imp 5792 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
s 1873
* 5830 5
s 5831
= 386 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 112
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
= 169 2006
imp 5846 89
all 5847
imp 5848 89
imp 820 292
imp 5849 5850
all 5851
all 5852
imp 5853 89
imp 5845 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
* 17 127
= 939 908
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 906 5868
imp 5869 89
imp 5870 292
imp 900 5871
all 5872
all 5873
imp 5874 89
imp 896 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
all 5883
all 5884
spec 931 5 1481
spec 5885 1 5886
spec 929 246 5887
spec 5862 5863 5888
imp 5849 1451
all 5890
all 5891
* 362 501
s 5893
+ 5894 1
= 5895 5832
imp 5896 89
all 5897
imp 5898 89
+ 5837 5893
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 5892 5908
imp 5909 89
imp 5910 89
imp 357 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
s 1435
= 169 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 3023
all 5925
all 5926
* 449 939
s 5928
+ 5929 1
s 1938
* 5931 5
s 5932
= 5930 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 5928
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5927 5947
imp 5948 89
imp 5949 89
imp 357 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
= 112 350
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 348 5963
imp 5964 89
= 225 285
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 283 5970
imp 5971 89
= 225 1443
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 1442 5977
imp 5978 89
imp 5972 5979
imp 5849 5980
all 5981
all 5982
= 112 5900
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5899 5988
imp 5989 89
imp 5990 89
imp 5983 5991
imp 5992 89
imp 5993 89
imp 5965 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
spec 5956 5 1481
spec 5997 1 1481
s 2188
= 342 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 51
= 127 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
= 415 444
imp 6016 89
all 6017
imp 6018 89
= 415 1873
imp 6020 89
all 6021
imp 6022 89
* 51 127
s 6024
= 7 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 5
= 225 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
s 2186
= 7 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 5
= 112 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
imp 6038 6052
imp 6023 6053
spec 5820 0 1481
spec 6054 51 6055
spec 419 225 1481
mp 6019 6056 6057
mp 6015 6058 1481
mp 357 1481 6059
= 5 449
imp 6061 89
* 366 225
s 6063
= 1151 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 1149
= 362 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
+ 366 1
= 6078 1938
imp 6079 89
all 6080
imp 6081 89
s 246
+ 6083 1
= 6084 2006
imp 6085 89
all 6086
imp 6087 89
* 6083 362
s 6089
= 7 6090
imp 6091 89
all 6092
imp 6093 89
* 1 6090
+ 6095 5
= 449 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6094 6101
imp 6102 89
* 6083 127
s 6104
= 7 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 5
= 225 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
imp 6103 6118
imp 6088 6119
* 1 501
imp 915 5817
imp 5924 6122
all 6123
spec 6124 6 1481
spec 6120 6121 6125
= 6084 6
imp 6127 89
all 6128
imp 6129 89
imp 5701 6130
spec 175 6 1481
spec 6131 449 6132
mp 3006 6133 1481
mp 6082 6126 6134
= 386 939
imp 6136 89
all 6137
imp 6138 89
* 246 362
s 6140
= 7 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 5
= 449 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
= 1438 6090
imp 6155 89
all 6156
imp 6157 89
+ 6095 1436
= 449 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6154 6166
imp 6139 6167
= 169 1435
imp 6169 89
all 6170
imp 6171 89
* 366 449
s 6173
= 3010 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 3008
= 501 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
imp 915 6187
imp 6172 6188
all 6189
spec 6190 5 1481
spec 6168 1 6191
mp 3006 6192 1481
all 6124
s 3007
= 169 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 949
all 6200
all 6201
= 386 2006
imp 6203 89
all 6204
imp 6205 89
imp 333 6154
imp 6206 6207
imp 6202 6208
s 3077
= 169 6210
imp 6211 89
all 6212
imp 6213 89
* 168 939
s 6215
= 7 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 5
= 1435 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
imp 6229 915
imp 6214 6230
all 6231
all 6232
imp 5817 915
imp 5924 6234
imp 6233 6235
all 6236
* 168 1435
s 6238
= 7 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 5
= 3007 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
imp 6252 948
imp 805 6253
all 6254
all 6255
imp 820 948
imp 956 6257
imp 6256 6258
all 6259
all 6260
* 168 3007
s 6262
= 7 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 5
= 3077 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
= 1435 813
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 811 6281
imp 6282 89
imp 6276 6283
imp 805 6284
all 6285
all 6286
= 501 861
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 859 6292
imp 6293 89
imp 6294 6229
imp 956 6295
imp 6287 6296
all 6297
all 6298
all 6299
* 168 3077
s 6301
= 7 6302
imp 6303 89
all 6304
imp 6305 89
v n13
* 1 6302
+ 6308 5
= 6307 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6306 6314
imp 6315 89
imp 6316 820
imp 805 6317
all 6318
all 6319
imp 963 6252
imp 956 6321
imp 6320 6322
all 6323
all 6324
all 6325
all 6326
v n14
= 6328 941
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 938 6333
imp 6334 89
imp 6335 820
imp 805 6336
all 6337
all 6338
= 3077 813
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 811 6344
imp 6345 89
imp 963 6346
imp 956 6347
imp 6339 6348
all 6349
all 6350
all 6351
all 6352
all 6353
spec 972 225 1481
spec 6354 127 6355
spec 6327 112 6356
spec 6300 17 6357
spec 6261 1873 6358
spec 6237 5 6359
spec 6209 1 6360
mp 6194 6361 1481
mp 5770 6362 1481
mp 292 6363 1481
mp 5817 6193 6364
mp 6077 6135 6365
intro 6366
= 25 501
imp 6368 89
all 6369
imp 6370 89
= 17 1
imp 6372 89
imp 6373 5701
imp 121 6374
spec 210 5 1481
spec 6375 449 6376
= 386 6
imp 6378 89
all 6379
imp 6380 89
imp 6381 121
spec 620 5 1481
spec 6382 449 6383
mp 5770 6384 1481
mp 6371 6377 6385
mp 6062 6386 1481
mp 3006 6367 6387
mp 1163 1481 6388
intro 6389
* 17 1435
s 6391
+ 6392 1
s 6
* 6394 127
s 6395
= 6393 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 6391
= 225 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
subst 3206 5 449 1481 3208
s 2006
* 6411 127
s 6412
= 1438 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 1436
= 225 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
* 1938 112
s 6427
= 7 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 5
= 127 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
+ 1873 1
= 6442 6428
imp 6443 89
all 6444
imp 6445 89
+ 6433 449
= 127 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6446 6452
imp 6453 89
+ 1938 1
* 2006 127
s 6456
= 6455 6457
imp 6458 89
all 6459
imp 6460 89
* 1 6457
+ 6462 501
= 225 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 6461 6468
imp 6469 89
= 7 6457
imp 6471 89
all 6472
imp 6473 89
+ 6462 5
= 225 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6474 6480
imp 6481 89
= 449 1
imp 6482 6483
imp 6470 6484
* 5920 225
s 6486
= 169 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 17
= 362 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
= 7 6487
imp 6501 89
all 6502
imp 6503 89
+ 6492 5
= 362 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
imp 6512 104
imp 6500 6513
all 6514
= 169 6141
imp 6516 89
all 6517
imp 6518 89
+ 6146 17
= 449 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
imp 6154 104
imp 6527 6528
all 6529
all 6530
= 501 314
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 312 6536
imp 6537 89
= 501 326
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 325 6543
imp 6544 89
imp 6545 104
imp 6538 6546
all 6547
all 6548
all 6549
spec 339 112 1481
spec 6550 17 6551
spec 6531 449 6552
spec 6515 362 6553
spec 6485 1 6554
* 1938 225
s 6556
= 6442 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 449
= 362 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
= 6455 1938
imp 6571 89
all 6572
imp 6573 89
+ 2006 1
= 6575 2006
imp 6576 89
all 6577
imp 6578 89
* 2006 362
s 6580
= 7 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 5
= 449 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
imp 6594 6482
imp 6579 6595
spec 6124 449 1481
spec 6596 362 6597
spec 92 1873 1481
mp 6574 6598 6599
mp 6570 6600 1481
mp 6454 6555 6601
= 169 734
imp 6603 89
all 6604
imp 6605 89
* 1 734
+ 6607 17
= 225 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
subst 6615 5 449 1481 1481
mp 6441 6602 6616
subst 6426 362 1 6617 1481
subst 6409 449 5 6410 6618
mp 1163 1481 6619
intro 6620
mp 6062 6390 6621
intro 6622
dne 6623
intro 6624
intro 6625
gen 6626
gen 6627
mp 5773 1481 6628
mp 5792 6629 1481
intro 6630
mp 5795 6060 6631
intro 6632
mp 5798 6001 6633
intro 6634
mp 5999 6000 6635
intro 6636
intro 6637
mp 5821 1481 1481
intro 6639
intro 6640
mp 5823 1481 6641
intro 6642
dne 6643
mp 5821 6638 6644
intro 6645
mp 5792 1481 1481
intro 6647
intro 6648
mp 5823 1481 6649
intro 6650
dne 6651
mp 5792 6646 6652
intro 6653
mp 5824 6654 1481
mp 5958 1481 6655
intro 6656
gen 6657
mp 5826 1481 6658
intro 6659
dne 6660
mp 5919 1481 6661
intro 6662
gen 6663
mp 5829 5889 6664
intro 6665
dne 6666
intro 6667
mp 896 1481 1481
intro 6669
intro 6670
mp 978 1481 6671
intro 6672
dne 6673
mp 896 6668 6674
intro 6675
mp 976 1481 1481
intro 6677
intro 6678
mp 978 1481 6679
intro 6680
dne 6681
mp 976 6676 6682
intro 6683
mp 979 1481 1481
intro 6685
intro 6686
mp 981 1481 6687
intro 6688
dne 6689
mp 979 6684 6690
intro 6691
mp 357 1481 1481
intro 6693
intro 6694
mp 981 1481 6695
intro 6696
dne 6697
mp 357 6692 6698
intro 6699
mp 982 6700 1481
mp 5804 1481 6701
intro 6702
gen 6703
mp 984 1481 6704
intro 6705
dne 6706
mp 5766 1481 6707
intro 6708
gen 6709
mp 987 1481 6710
intro 6711
dne 6712
intro 6713
gen 6714
gen 6715
gen 6716
mp 1019 5739 6717
intro 6718
* 246 449
s 6720
= 7 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 5
= 501 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
imp 6734 89
all 6735
imp 948 89
all 6737
imp 6738 89
= 1435 285
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 283 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
all 6749
spec 442 362 1481
spec 6750 225 6751
spec 6739 5 6752
= 169 6721
imp 6754 89
all 6755
imp 6756 89
+ 6726 17
= 501 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
* 223 501
s 6766
= 7 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 5
= 939 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 169 693
imp 6781 89
all 6782
imp 6783 89
* 1 693
+ 6785 17
= 362 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
= 7 693
imp 6794 89
all 6795
imp 6796 89
+ 6785 5
= 362 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6797 6803
imp 6804 89
* 223 362
s 6806
= 169 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 17
= 449 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
= 7 6807
imp 6821 89
all 6822
imp 6823 89
+ 6812 5
= 449 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
imp 6832 104
imp 6820 6833
* 226 449
s 6835
= 169 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 17
= 501 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
= 7 6836
imp 6850 89
all 6851
imp 6852 89
+ 6841 5
= 501 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6853 6859
imp 6860 89
imp 6861 104
imp 6849 6862
all 6863
* 246 501
s 6865
= 169 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 17
= 939 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
= 7 6866
imp 6880 89
all 6881
imp 6882 89
+ 6871 5
= 939 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
imp 6891 104
imp 6879 6892
all 6893
all 6894
= 1435 314
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 312 6900
imp 6901 89
= 1435 326
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 325 6907
imp 6908 89
imp 6909 104
imp 6902 6910
all 6911
all 6912
all 6913
spec 339 225 1481
spec 6914 127 6915
spec 6895 17 6916
spec 6864 1 6917
spec 6834 5 6918
= 386 127
imp 6920 89
all 6921
imp 6922 89
= 224 225
imp 6924 89
all 6925
imp 6926 89
imp 6780 6832
imp 6927 6928
imp 900 6230
all 6930
spec 6931 17 1481
spec 6929 1 6932
mp 6923 6933 1481
mp 6734 6934 1481
mp 6805 6919 6935
mp 6793 6936 1481
subst 6780 1 5 6937 1481
mp 6765 1481 6938
intro 6939
gen 6940
mp 6736 6753 6941
intro 6942
dne 6943
intro 6944
intro 6945
intro 6946
gen 6947
gen 6948
gen 6949
gen 6950
gen 6951
gen 6952
gen 6953
mp 973 6719 6954
intro 6955
imp 677 636
imp 597 6957
all 6958
+ 225 17
+ 6960 1
= 6961 5
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6959 6966
imp 6967 89
imp 6968 89
imp 597 6969
imp 6970 89
imp 6971 89
all 6972
+ 362 112
+ 6974 1
= 6975 5
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 639 6980
imp 6981 89
imp 6982 89
imp 597 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
spec 649 113 1481
spec 6988 5 6989
imp 948 292
imp 500 6991
all 6992
all 6993
imp 6994 89
imp 571 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 915 868
imp 900 7004
all 7005
all 7006
imp 7007 89
all 7008
= 3298 5
imp 7010 89
all 7011
imp 7012 89
= 8 225
imp 7014 89
all 7015
imp 7016 89
imp 7017 636
imp 597 7018
all 7019
= 3310 5
imp 7021 89
all 7022
imp 7023 89
imp 948 868
imp 500 7025
all 7026
all 7027
imp 7028 89
all 7029
imp 7030 89
imp 7024 7031
imp 7020 7032
imp 597 7033
+ 449 1
= 7035 5
imp 7036 89
all 7037
imp 7038 89
imp 6229 868
imp 805 7040
all 7041
all 7042
imp 7043 89
all 7044
imp 7045 89
imp 7039 7046
imp 639 7047
imp 597 7048
all 7049
+ 501 1
= 7051 5
imp 7052 89
all 7053
imp 7054 89
= 3007 813
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 811 7060
imp 7061 89
imp 7062 868
imp 805 7063
all 7064
all 7065
imp 7066 89
all 7067
imp 7068 89
imp 7055 7069
imp 639 7070
imp 597 7071
all 7072
all 7073
spec 881 127 1481
spec 7074 112 7075
spec 7050 17 7076
spec 7034 1 7077
mp 597 7078 1481
mp 6959 7079 1481
= 3298 6960
imp 7081 89
all 7082
imp 7083 89
= 3310 6974
imp 7085 89
all 7086
imp 7087 89
imp 6979 7024
imp 7088 7089
= 7035 17
imp 7091 89
all 7092
imp 7093 89
imp 108 7039
imp 7094 7095
all 7096
spec 125 127 1481
spec 7097 2307 7098
spec 7090 1 7099
= 2307 2307
spec 7082 5 1481
refl 2307
law 7103
mp 7101 7102 7104
intro 7105
mp 7084 7100 7106
mp 6965 7107 1481
mp 7013 7080 7108
= 2927 3028
imp 7110 89
all 7111
imp 7112 89
+ 3033 225
= 17 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 6229 292
imp 3006 7122
all 7123
all 7124
imp 7125 89
imp 7121 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
* 226 112
s 7135
= 224 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 127
= 5 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
= 127 5810
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 5808 7154
imp 7155 89
= 112 5810
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 5808 7161
imp 7162 89
imp 7156 7163
imp 500 7164
all 7165
all 7166
imp 7167 89
imp 7149 7168
imp 7169 89
imp 7170 89
all 7171
imp 7017 725
imp 597 7173
all 7174
= 8 362
imp 7176 89
all 7177
imp 7178 89
imp 7179 791
imp 597 7180
all 7181
* 444 127
s 7183
= 169 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 17
= 5 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
= 225 813
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 811 7202
imp 7203 89
imp 7204 827
imp 3006 7205
all 7206
all 7207
imp 7208 89
imp 7197 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 632 7214
imp 7182 7215
imp 787 7216
imp 632 681
imp 597 7218
all 7219
= 5 6786
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 6784 7225
imp 7226 89
= 362 908
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 906 7232
imp 7233 89
= 112 908
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 906 7239
imp 7240 89
imp 7234 7241
imp 805 7242
all 7243
all 7244
imp 7245 89
imp 7227 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 677 7251
imp 7220 7252
imp 673 7253
all 7254
spec 843 1 1481
spec 842 5 7256
spec 7255 112 7257
spec 7217 17 7258
mp 593 7259 1481
mp 7175 7260 1481
= 6975 17
imp 7262 89
all 7263
imp 7264 89
= 113 6974
imp 7266 89
all 7267
imp 7268 89
+ 449 127
= 128 7270
imp 7271 89
all 7272
imp 7273 89
+ 7270 1
= 7275 5
imp 7276 89
all 7277
imp 7278 89
imp 7279 853
imp 7274 7280
= 3298 17
imp 7282 89
all 7283
imp 7284 89
imp 108 7013
imp 7285 7286
all 7287
spec 125 17 1481
spec 7288 6960 7289
spec 7281 5 7290
+ 17 225
= 7292 6960
spec 7267 225 1481
spec 2242 225 2243
mp 7293 7294 7295
intro 7296
mp 7269 7291 7297
mp 7265 7298 1481
mp 117 7261 7299
+ 444 1
* 1873 5
s 7302
= 7301 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 362
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
= 169 939
imp 7317 89
all 7318
imp 7319 89
imp 6252 292
imp 7320 7321
all 7322
all 7323
imp 7324 89
imp 7316 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
spec 7331 1 1481
imp 948 7163
imp 500 7335
all 7336
all 7337
imp 7338 89
imp 7149 7339
imp 7340 89
spec 7129 17 1481
mp 7149 1481 1481
= 386 501
imp 7344 89
all 7345
imp 7346 89
= 225 6147
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 6145 7352
imp 7353 89
= 127 6147
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 6145 7359
imp 7360 89
imp 7354 7361
imp 7347 7362
= 225 908
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 906 7368
imp 7369 89
imp 7234 7370
imp 7320 7371
all 7372
spec 7373 5 1481
spec 7363 1 7374
mp 500 7375 1481
* 246 939
s 7377
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 1435 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 7354
imp 7347 7392
imp 6252 7234
imp 7320 7394
all 7395
spec 7396 5 1481
spec 7393 1 7397
mp 500 7398 1481
mp 948 7399 1481
mp 7156 7376 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 7338 7343 7405
intro 7406
mp 7341 7342 7407
intro 7408
mp 7131 7334 7409
intro 7410
intro 7411
mp 7167 1481 1481
intro 7413
intro 7414
mp 7169 1481 7415
intro 7416
dne 7417
mp 7167 7412 7418
intro 7419
intro 7343
intro 7421
mp 7169 1481 7422
intro 7423
dne 7424
mp 7149 7420 7425
intro 7426
mp 7170 7427 1481
mp 7333 1481 7428
intro 7429
gen 7430
mp 7172 7300 7431
intro 7432
dne 7433
mp 7134 1481 7434
intro 7435
gen 7436
mp 7009 7109 7437
intro 7438
dne 7439
intro 7440
mp 6965 1481 1481
intro 7442
intro 7443
mp 6967 1481 7444
intro 7445
dne 7446
mp 6965 7441 7447
intro 7448
mp 6959 1481 1481
intro 7450
intro 7451
mp 6967 1481 7452
intro 7453
dne 7454
mp 6959 7449 7455
intro 7456
mp 6968 1481 1481
intro 7458
intro 7459
mp 6970 1481 7460
intro 7461
dne 7462
mp 6968 7457 7463
intro 7464
mp 597 1481 1481
intro 7466
intro 7467
mp 6970 1481 7468
intro 7469
dne 7470
mp 597 7465 7471
intro 7472
mp 6971 7473 1481
mp 7003 1481 7474
intro 7475
gen 7476
mp 6973 6990 7477
intro 7478
dne 7479
gen 7480
gen 7481
gen 7482
gen 7483
mp 932 6956 7484
intro 7485
= 169 127
imp 7487 89
all 7488
imp 7489 89
imp 915 7163
imp 7490 7491
all 7492
all 7493
imp 7494 89
all 7495
imp 7496 89
imp 632 7497
all 7498
spec 7498 5 1481
spec 92 5 1481
mp 5276 7500 7501
intro 7502
= 169 223
imp 7504 89
all 7505
imp 7506 89
imp 7507 7491
all 7508
all 7509
imp 7510 89
all 7511
imp 7512 89
imp 732 7513
imp 7498 7514
all 7515
imp 361 869
all 7517
all 7518
imp 7519 89
all 7520
imp 7521 89
imp 5693 7522
ind 7498
= 0 285
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 283 7529
imp 7530 89
imp 5817 7531
imp 361 7532
all 7533
all 7534
spec 7520 0 1481
mp 7535 7536 5727
intro 7537
intro 7538
mp 7523 7524 7539
mp 632 1481 1481
= 169 226
imp 7542 89
all 7543
imp 7544 89
imp 948 827
imp 7545 7546
all 7547
all 7548
imp 7549 89
all 7550
imp 7551 89
imp 6154 89
all 7553
imp 915 89
all 7555
imp 7556 89
= 939 285
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 283 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
all 7567
spec 442 225 1481
spec 7568 127 7569
spec 7557 5 7570
imp 6229 7241
imp 448 7572
all 7573
all 7574
imp 7575 89
all 7576
imp 7577 89
* 223 225
s 7579
= 169 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 17
= 5 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
imp 7370 7241
imp 900 7594
all 7595
all 7596
imp 7597 89
imp 7593 7598
imp 7599 89
imp 7600 89
all 7601
= 415 225
imp 7603 89
all 7604
imp 7605 89
= 59 362
imp 7607 89
all 7608
imp 7609 89
imp 7017 7610
imp 597 7611
all 7612
* 226 362
s 7614
= 169 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 17
= 5 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
= 362 941
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 938 7633
imp 7634 89
= 112 941
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 938 7640
imp 7641 89
imp 7635 7642
imp 500 7643
all 7644
all 7645
imp 7646 89
imp 7628 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7017 7652
imp 7613 7653
imp 7606 7654
= 415 362
imp 7656 89
all 7657
imp 7658 89
= 59 449
imp 7660 89
all 7661
imp 7662 89
imp 632 7663
imp 597 7664
all 7665
= 5 6758
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 6757 7671
imp 7672 89
= 449 6222
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 6220 7678
imp 7679 89
= 112 6222
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 6220 7685
imp 7686 89
imp 7680 7687
imp 805 7688
all 7689
all 7690
imp 7691 89
imp 7673 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7179 7697
imp 7666 7698
imp 7659 7699
all 7700
= 501 813
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 811 7706
imp 7707 89
imp 7708 827
imp 805 7709
all 7710
all 7711
imp 7712 89
imp 801 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 632 7718
imp 794 7719
imp 787 7720
all 7721
all 7722
spec 843 5 1481
spec 7723 112 7724
spec 7701 17 7725
spec 7655 1 7726
mp 673 7727 1481
= 8 449
imp 7729 89
all 7730
imp 7731 89
imp 7732 7610
imp 597 7733
spec 7734 1 1481
mp 597 7735 1481
= 128 362
imp 7737 89
all 7738
imp 7739 89
= 25 225
imp 7741 89
all 7742
imp 7743 89
imp 7013 108
imp 7744 7745
spec 124 112 5231
spec 7746 225 7747
mp 677 7748 1481
mp 7740 7749 1481
mp 7179 7736 7750
intro 7751
intro 7752
gen 7753
mp 684 7728 7754
= 7035 127
imp 7756 89
all 7757
imp 7758 89
imp 7055 108
imp 6371 7760
spec 124 362 5231
spec 7761 112 7762
* 223 449
s 7764
= 7 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 5
= 501 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
= 8 501
imp 7779 89
all 7780
imp 7781 89
imp 7778 7782
= 8 939
imp 7784 89
all 7785
imp 7786 89
imp 948 7787
all 7788
= 8 1435
imp 7790 89
all 7791
imp 7792 89
imp 6746 7793
all 7794
all 7795
spec 848 362 1481
spec 7796 225 7797
spec 7789 17 7798
spec 7783 1 7799
mp 6154 7800 1481
mp 7732 7763 7801
mp 7759 7802 1481
mp 677 7755 7803
imp 6252 7642
imp 2971 7805
all 7806
all 7807
imp 7808 89
all 7809
imp 7810 89
spec 7809 1 1481
= 5 225
imp 7813 89
= 386 449
imp 7815 89
all 7816
imp 7817 89
= 362 6884
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 6883 7823
imp 7824 89
= 127 6884
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 6883 7830
imp 7831 89
imp 7825 7832
imp 7818 7833
= 225 6222
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 6220 7839
imp 7840 89
imp 7680 7841
imp 3006 7842
all 7843
spec 7844 5 1481
spec 7834 1 7845
mp 900 7846 1481
* 246 1435
s 7848
= 7 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 5
= 3007 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
imp 7862 7825
imp 7818 7863
imp 6276 7680
imp 3006 7865
all 7866
spec 7867 5 1481
spec 7864 1 7868
mp 900 7869 1481
mp 6229 7870 1481
mp 7370 7847 7871
intro 7872
= 25 362
imp 7874 89
all 7875
imp 7876 89
spec 6375 225 6376
spec 6382 225 6383
mp 448 7879 1481
mp 7877 7878 7880
mp 7814 7881 1481
mp 900 7873 7882
mp 7241 1481 7883
intro 7884
* 6 501
s 7886
= 169 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 17
= 127 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
subst 3206 5 225 1481 3208
* 444 939
s 7902
= 7 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 5
= 1435 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
* 1873 501
s 7917
= 7 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 5
= 127 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
= 224 7903
imp 7932 89
all 7933
imp 7934 89
+ 7908 127
= 1435 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
* 1873 1435
s 7944
= 2927 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 225
= 3007 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
= 7 7945
imp 7959 89
all 7960
imp 7961 89
+ 7950 5
= 3007 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7962 7968
imp 7969 89
= 127 1
imp 7970 7971
imp 7958 7972
* 1938 3007
s 7974
= 169 7975
imp 7976 89
all 7977
imp 7978 89
* 1 7975
+ 7980 17
= 3077 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
= 7 7975
imp 7989 89
all 7990
imp 7991 89
+ 7980 5
= 3077 7993
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7992 7998
imp 7999 89
imp 8000 104
imp 7988 8001
all 8002
* 246 3077
s 8004
= 169 8005
imp 8006 89
all 8007
imp 8008 89
* 1 8005
+ 8010 17
= 6307 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
= 7 8005
imp 8019 89
all 8020
imp 8021 89
+ 8010 5
= 6307 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 8030 104
imp 8018 8031
all 8032
all 8033
= 6328 314
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 312 8039
imp 8040 89
= 6328 326
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 325 8046
imp 8047 89
imp 8048 104
imp 8041 8049
all 8050
all 8051
all 8052
spec 339 939 1481
spec 8053 501 8054
spec 8034 225 8055
spec 8003 112 8056
spec 7973 1 8057
mp 7943 8058 1481
mp 7916 8059 1481
subst 7931 112 1 8060 1481
intro 8061
* 6 1435
s 8063
= 169 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 17
= 3007 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
= 1 362
refl 225
law 8079
subst 8078 225 5 7901 8080
subst 8077 5 225 8081 1481
mp 7916 8062 8082
subst 7900 225 5 7901 8083
mp 7241 1481 8084
intro 8085
mp 7814 7885 8086
intro 8087
dne 8088
intro 8089
intro 8090
gen 8091
gen 8092
mp 7575 7812 8093
intro 8094
intro 8095
mp 7597 1481 1481
intro 8097
intro 8098
mp 7599 1481 8099
intro 8100
dne 8101
mp 7597 8096 8102
intro 8103
mp 7593 1481 1481
intro 8105
intro 8106
mp 7599 1481 8107
intro 8108
dne 8109
mp 7593 8104 8110
intro 8111
mp 7600 8112 1481
mp 7811 1481 8113
intro 8114
gen 8115
mp 7602 7804 8116
intro 8117
dne 8118
mp 7578 1481 8119
intro 8120
gen 8121
mp 7554 7571 8122
intro 8123
dne 8124
mp 7552 1481 8125
intro 8126
gen 8127
mp 7496 7541 8128
intro 8129
dne 8130
intro 8131
= 25 168
imp 8133 89
all 8134
imp 8135 89
imp 186 108
imp 8136 8137
spec 124 193 5231
spec 8138 17 8139
spec 102 1 1481
mp 102 8140 8141
mp 732 8142 1481
mp 632 8132 8143
intro 8144
intro 8145
gen 8146
mp 7516 7540 8147
mp 7499 7503 8148
intro 8149
intro 8150
intro 8151
gen 8152
gen 8153
gen 8154
gen 8155
mp 882 7486 8156
intro 8157
mp 289 1481 1481
intro 8159
intro 8160
mp 291 1481 8161
intro 8162
dne 8163
+ 5 284
= 8165 127
spec 7742 284 1481
* 5 308
+ 17 8168
= 8169 1
= 1 225
refl 127
law 8172
subst 8171 127 285 1481 8173
= 25 42
spec 15 5 1481
spec 8175 284 8176
subst 8170 285 127 8174 8177
mp 8166 8167 8178
intro 8179
mp 7744 1481 8180
intro 8181
gen 8182
mp 288 8164 8183
intro 8184
dne 8185
intro 8186
gen 8187
gen 8188
gen 8189
gen 8190
mp 849 8158 8191
intro 8192
= 7 127
imp 8194 89
all 8195
imp 8196 89
* 6 225
s 8198
* 8199 1
* 7580 17
s 8201
= 8200 8202
imp 8203 89
all 8204
imp 8205 89
imp 8197 8206
all 8207
imp 8208 89
all 8209
imp 204 681
imp 597 8211
all 8212
* 6 362
s 8214
* 8215 1
* 6141 17
s 8217
= 8216 8218
imp 8219 89
all 8220
imp 8221 89
imp 732 8222
all 8223
imp 8224 89
all 8225
imp 8226 89
imp 8213 8227
imp 673 8228
spec 749 17 1481
spec 8229 5 8230
mp 787 8231 1481
mp 794 8232 1481
= 386 7580
imp 8234 89
all 8235
imp 8236 89
+ 7585 112
= 5 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 915 7241
imp 900 8246
all 8247
all 8248
imp 8249 89
imp 8245 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
* 308 5
s 8256
* 307 225
+ 8258 17
* 8257 8259
+ 225 8260
= 8261 314
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 312 8266
imp 8267 89
* 7615 112
s 8269
* 7614 449
+ 8271 127
* 8270 8272
+ 449 8273
= 8274 813
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 811 8279
imp 8280 89
imp 820 8281
imp 805 8282
all 8283
all 8284
imp 8285 89
imp 8268 8286
imp 8287 89
s 293
* 278 127
+ 8290 5
* 8289 8291
+ 127 8292
spec 8253 8293 1481
= 25 307
imp 8295 89
all 8296
imp 8297 89
imp 121 6381
spec 175 5 1481
spec 8299 278 8300
= 128 307
imp 8302 89
all 8303
imp 8304 89
= 25 127
imp 8306 89
all 8307
imp 8308 89
= 113 225
imp 8310 89
all 8311
imp 8312 89
imp 7013 121
imp 8313 8314
= 128 17
imp 8316 89
all 8317
imp 8318 89
imp 108 853
imp 8319 8320
all 8321
spec 125 5 1481
spec 8322 112 8323
spec 8315 278 8324
mp 8309 8325 1481
+ 6024 1
= 8327 307
imp 8328 89
all 8329
imp 8330 89
= 128 6024
imp 8332 89
all 8333
imp 8334 89
* 51 225
= 3298 8336
imp 8337 89
all 8338
imp 8339 89
+ 8336 1
= 8341 5
imp 8342 89
all 8343
imp 8344 89
imp 8345 7013
imp 8340 8346
= 3310 17
imp 8348 89
all 8349
imp 8350 89
imp 108 7024
imp 8351 8352
all 8353
spec 125 112 1481
spec 8354 2188 8355
spec 8347 278 8356
= 112 2188
imp 7971 7013
spec 110 112 1481
spec 8359 2188 8360
= 1 6024
spec 56 112 1481
refl 2188
law 8364
subst 8362 2188 112 8363 8365
mp 8358 8361 8366
mp 8335 8357 8367
= 128 127
imp 8369 89
all 8370
imp 8371 89
= 415 246
imp 8373 89
all 8374
imp 8375 89
= 415 223
imp 8377 89
all 8378
imp 8379 89
= 8341 231
imp 8381 89
all 8382
imp 8383 89
imp 7013 8384
imp 8380 8385
= 415 226
imp 8387 89
all 8388
imp 8389 89
+ 2186 1
= 8391 521
imp 8392 89
all 8393
imp 8394 89
imp 108 8395
imp 8390 8396
all 8397
= 8391 148
imp 8399 89
all 8400
imp 8401 89
imp 108 8402
imp 787 8403
all 8404
all 8405
spec 157 51 1481
spec 8406 168 8407
spec 8398 112 8408
spec 8386 112 8409
spec 419 17 1481
mp 8376 8410 8411
spec 92 112 1481
mp 8372 8412 8413
mp 8331 8368 8414
mp 8305 8326 8415
mp 8298 8301 8416
mp 312 1481 8417
* 1 8291
+ 8419 127
* 8420 279
+ 8421 5
= 8293 8422
spec 8263 8420 1481
s 764
* 8425 8259
+ 225 8426
* 1 8259
+ 8428 225
* 8429 308
+ 8430 17
= 8427 8431
* 7580 1
s 8433
* 7579 362
+ 8435 5
* 8434 8436
+ 362 8437
* 1 8436
+ 8439 362
* 8440 7580
+ 8441 5
= 8438 8442
all 8443
* 7615 1
s 8445
* 7614 17
+ 8447 5
* 8446 8448
+ 17 8449
* 1 8448
+ 8451 17
* 8452 7615
+ 8453 5
= 8450 8454
all 8455
all 8456
spec 762 278 1481
spec 8457 127 8458
spec 8444 5 8459
spec 8432 1 8460
mp 8423 8424 8461
intro 8462
mp 8265 8418 8463
intro 8464
mp 8268 1481 8465
* 807 1
= 8467 8273
imp 8468 89
all 8469
imp 8470 89
* 6721 1
= 8472 5
imp 8473 89
all 8474
imp 8475 89
+ 501 5
= 8477 6758
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 6757 8482
imp 8483 89
imp 8476 8484
imp 6765 8485
+ 8435 112
* 8202 8487
= 169 6767
imp 8489 89
all 8490
imp 8491 89
+ 6772 17
= 939 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
* 6767 1
= 8501 5
imp 8502 89
all 8503
imp 8504 89
+ 939 5
= 8506 8493
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8492 8511
imp 8512 89
imp 8505 8513
imp 8500 8514
all 8515
= 169 7378
imp 8517 89
all 8518
imp 8519 89
+ 7383 17
= 1435 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8520 8526
imp 8527 89
* 7378 1
= 8529 5
imp 8530 89
all 8531
imp 8532 89
+ 1435 5
= 8534 8521
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8520 8539
imp 8540 89
imp 8533 8541
imp 8528 8542
all 8543
all 8544
= 3007 314
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 312 8550
imp 8551 89
+ 3007 5
= 8553 314
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 312 8558
imp 8559 89
imp 768 8560
imp 8552 8561
all 8562
all 8563
all 8564
spec 782 362 1481
spec 8565 225 8566
spec 8545 5 8567
spec 8516 1 8568
spec 8486 8488 8569
mp 820 8570 1481
= 8467 8270
imp 8572 89
all 8573
imp 8574 89
* 444 449
s 8576
* 8577 127
s 8578
= 8472 8579
imp 8580 89
all 8581
imp 8582 89
* 8579 5
= 8472 8584
imp 8585 89
all 8586
imp 8587 89
imp 8583 8588
= 8501 17
imp 8590 89
all 8591
imp 8592 89
= 8501 69
imp 8594 89
all 8595
imp 8596 89
imp 8593 8597
all 8598
spec 617 8199 1481
spec 8599 8202 8600
spec 8589 8487 8601
= 7 362
imp 8603 89
all 8604
imp 8605 89
* 6 449
s 8607
* 8608 1
= 8609 8579
imp 8610 89
all 8611
imp 8612 89
imp 8606 8613
spec 8614 5 1481
mp 805 8615 1481
mp 8575 8602 8616
mp 8471 8571 8617
intro 8618
intro 8619
gen 8620
gen 8621
mp 8285 8466 8622
intro 8623
mp 8288 8294 8624
intro 8625
mp 8255 1481 8626
intro 8627
gen 8628
mp 8210 8233 8629
intro 8630
dne 8631
intro 8632
intro 8633
intro 8634
gen 8635
gen 8636
gen 8637
gen 8638
mp 844 8193 8639
intro 8640
mp 312 1481 1481
intro 8642
intro 8643
mp 320 1481 8644
intro 8645
dne 8646
mp 312 1481 8647
mp 318 1481 1481
intro 8649
intro 8650
mp 320 1481 8651
intro 8652
dne 8653
+ 362 17
= 8655 8238
imp 8656 89
all 8657
imp 8658 89
= 8433 17
imp 8660 89
all 8661
+ 449 112
+ 7620 127
= 8663 8664
imp 8665 89
all 8666
imp 8667 89
* 8 7580
+ 8669 112
= 8655 8670
spec 8666 8 1481
* 18 7615
+ 8673 127
= 2241 8674
* 5 7580
+ 8676 112
= 1 449
refl 362
law 8679
subst 8678 362 8677 1481 8680
* 17 7615
+ 8682 127
+ 8683 1
= 8684 8674
= 1 112
* 7615 5
= 1 8687
refl 8433
law 8689
subst 8688 8433 17 1481 8690
refl 17
law 8692
subst 8686 17 8433 8691 8693
+ 8683 8687
= 8695 1
* 127 225
* 1 8697
* 5 8697
+ 1020 112
+ 8699 8700
+ 5 8701
+ 2961 8702
+ 8698 8703
+ 1 8704
= 1 8674
= 8674 1
+ 8699 1020
+ 5 8708
+ 2961 8709
+ 8698 8710
+ 1 8711
+ 8712 112
* 225 362
* 5 8714
* 17 8714
* 17 362
+ 8716 8717
+ 17 8718
+ 363 8719
+ 8715 8720
+ 5 8721
+ 8722 127
= 8723 1
+ 8711 112
+ 1 8725
+ 8721 127
+ 5 8727
= 8728 8
= 8727 1
+ 8710 112
+ 8698 8731
+ 8720 127
+ 8715 8733
+ 8715 1
= 8734 8735
= 8733 1
+ 8709 112
+ 2961 8738
+ 8719 127
+ 363 8740
+ 363 1
= 8741 8742
= 8740 1
+ 8708 112
+ 5 8745
+ 8718 127
+ 17 8747
= 8748 25
+ 8718 1
+ 8717 1
+ 8716 8751
= 8750 8752
* 362 449
* 112 8754
+ 8755 5
+ 8756 1
+ 8755 8
= 8757 8758
all 8759
spec 23 8699 1481
spec 8760 1020 8761
spec 8753 112 8762
refl 8746
law 8764
subst 8749 8745 8701 8763 8765
+ 8719 1
+ 17 8750
= 8767 8768
+ 112 8
= 159 8770
all 8771
spec 23 5 1481
spec 8772 8708 8773
spec 8769 112 8774
subst 8744 8746 8702 8766 8775
refl 8739
law 8777
subst 8743 8738 8702 8776 8778
+ 8720 1
+ 363 8767
= 8780 8781
* 17 449
+ 8783 5
+ 8784 1
+ 8783 8
= 8785 8786
all 8787
spec 23 2961 1481
spec 8788 8709 8789
spec 8782 112 8790
subst 8737 8739 8703 8779 8791
refl 8732
law 8793
subst 8736 8731 8703 8792 8794
+ 8721 1
+ 8715 8780
= 8796 8797
* 17 8754
+ 8799 5
+ 8800 1
+ 8799 8
= 8801 8802
all 8803
spec 23 8698 1481
spec 8804 8710 8805
spec 8798 112 8806
subst 8730 8732 8704 8795 8807
refl 8726
law 8809
subst 8729 8725 8704 8808 8810
+ 8722 1
+ 5 8796
= 8812 8813
spec 22 8711 4113
spec 8814 112 8815
subst 8724 8726 8705 8811 8816
+ 1 127
= 8674 8818
= 8673 1
+ 8697 225
+ 51 8821
* 13 8822
+ 5 17
+ 8714 362
+ 51 8825
* 8824 8826
= 8827 1
+ 8698 2961
+ 1 8829
+ 8830 8709
+ 8715 363
+ 5 8832
+ 8833 8719
= 8834 1
+ 8829 8709
+ 1 8836
+ 8832 8719
+ 5 8838
= 8839 8
+ 8832 1
+ 8715 8742
= 8841 8842
spec 8804 2961 8805
spec 8843 8709 8844
refl 8837
law 8846
subst 8840 8836 8711 8845 8847
+ 8833 1
+ 5 8841
= 8849 8850
spec 22 8829 4113
spec 8851 8709 8852
subst 8835 8837 8712 8848 8853
* 1 8822
* 5 8822
+ 8855 8856
* 5 8826
* 17 8826
+ 8858 8859
= 8860 1
+ 8830 8856
+ 8833 8859
= 8863 8849
= 8859 1
* 5 8821
+ 4329 8866
* 17 8825
+ 5219 8868
= 8869 1
+ 5 8866
+ 17 8868
= 8872 25
+ 8714 1
* 17 8874
+ 8716 70
= 8875 8876
* 112 8
+ 148 606
= 8878 8879
all 8880
spec 74 5 1481
spec 8881 8697 8882
spec 8877 225 8883
refl 8871
law 8885
subst 8873 8866 8708 8884 8886
+ 1 8868
= 8869 8888
refl 8867
law 8890
subst 8889 4329 5 2919 8891
subst 8870 8871 8709 8887 8892
* 17 415
+ 5219 70
= 8894 8895
spec 8881 51 8882
spec 8896 8821 8897
subst 8865 8867 8709 8893 8898
refl 8862
law 8900
subst 8864 8856 8709 8899 8901
+ 1 8859
= 8860 8903
= 8858 1
* 1 8821
+ 52 8906
* 5 8825
+ 4329 8908
= 8909 1
+ 1 8906
+ 5 8908
= 8912 8
* 5 8874
+ 8715 59
= 8914 8915
spec 73 8697 4339
spec 8916 225 8917
refl 8911
law 8919
subst 8913 8906 8829 8918 8920
+ 1 8908
= 8909 8922
refl 8907
law 8924
subst 8923 52 1 4332 8925
subst 8910 8911 8830 8921 8926
spec 4338 8821 4340
subst 8905 8907 8830 8927 8928
refl 8857
law 8930
subst 8904 8855 8830 8929 8931
subst 8861 8862 8831 8902 8932
* 8824 1
+ 59 70
= 8934 8935
spec 80 1 1481
spec 79 5 8937
spec 8936 8822 8938
subst 8828 8857 8831 8933 8939
subst 8828 8831 8712 8854 8940
* 13 7580
* 8824 7615
= 8943 8934
= 7615 1
+ 8821 51
+ 8825 51
= 8947 1
+ 51 225
+ 8697 8949
+ 8714 415
+ 51 8874
= 8951 8952
+ 8754 8
+ 8754 1
+ 5 8955
= 8954 8956
all 8957
spec 34 8697 1481
spec 8958 51 8959
spec 8953 225 8960
+ 8697 3333
+ 362 51
+ 8714 8963
= 8964 8874
+ 1 362
= 3310 8966
spec 15 225 1481
spec 8967 51 8968
refl 8962
law 8970
subst 8965 3333 8949 8969 8971
+ 8825 1
+ 8714 3310
= 8973 8974
+ 8754 5
+ 8976 1
= 8977 8954
all 8978
spec 23 8697 1481
spec 8979 225 8980
spec 8975 51 8981
subst 8948 8962 8950 8972 8982
subst 8948 8950 8822 8961 8983
s 8821
= 1 8947
+ 8821 0
s 8987
+ 8825 0
s 8989
= 8990 193
add0 8821
law 8992
refl 8988
law 8994
subst 8991 8987 8821 8993 8995
addS 8821 0
law 8997
subst 8948 8988 8985 8996 8998
refl 8946
law 9000
subst 8986 8946 8985 8999 9001
= 7615 193
= 7614 1
* 3328 225
* 8949 362
= 9006 1
+ 225 8697
spec 8967 8697 8968
+ 8336 8697
* 51 362
+ 9011 8714
+ 1 8714
= 9012 9013
spec 56 225 1481
refl 9010
law 9016
subst 9014 8336 225 9015 9017
* 8949 1
* 225 1
+ 55 9020
= 9019 9021
spec 2230 127 2231
spec 9022 225 9023
subst 9007 9010 9008 9018 9024
subst 9007 9008 8821 9009 9025
= 7614 3054
= 226 1
= 1 3333
= 3333 1
+ 127 0
s 9031
= 2830 193
add0 127
law 9034
refl 9032
law 9036
subst 9033 9031 127 9035 9037
addS 127 0
law 9039
subst 9030 9032 223 9038 9040
refl 3331
law 9042
subst 9029 3331 223 9041 9043
subst 9028 3331 3328 3336 9044
refl 7579
law 9046
subst 9027 223 3328 9045 9047
subst 9004 9005 8821 9026 9048
refl 7580
law 9050
subst 9003 7579 8821 9049 9051
subst 8945 8985 8946 9002 9052
subst 8945 8946 8822 8984 9053
refl 8942
law 9055
subst 8944 7580 8822 9054 9056
= 8673 7620
spec 8175 1 8176
refl 8669
law 9060
subst 9058 8 13 9059 9061
subst 8820 8942 8823 9057 9062
subst 8820 8823 8712 8941 9063
refl 8670
law 9065
subst 8819 8669 8712 9064 9066
subst 8707 8713 8705 8817 9067
subst 8706 8670 8705 9068 9066
+ 8702 8830
+ 8717 127
+ 8716 9071
+ 17 9072
+ 9073 8833
= 9074 1
+ 2961 8701
+ 8698 9076
+ 1 9077
+ 5 9078
+ 363 9072
+ 8715 9080
+ 5 9081
+ 17 9082
= 9083 1
+ 5 9077
+ 1 9085
+ 17 9081
+ 5 9087
= 9088 8
= 9087 1
+ 5 9076
+ 8698 9091
+ 17 9080
+ 8715 9093
= 9094 8735
+ 17 8742
+ 363 25
= 9096 9097
+ 5 113
= 8770 9099
all 9100
spec 34 5 1481
spec 9101 2961 9102
spec 9098 8701 9103
refl 9092
law 9105
subst 9095 9091 8703 9104 9106
+ 17 8735
+ 8715 25
= 9108 9109
spec 9101 8698 9102
spec 9110 9076 9111
subst 9090 9092 8704 9107 9112
refl 9086
law 9114
subst 9089 9085 8704 9113 9115
spec 9101 1 9102
spec 32 9077 9117
subst 9084 9086 8705 9116 9118
+ 8701 8830
+ 5 9120
+ 9072 8833
+ 17 9122
= 9123 25
= 9122 1
+ 2961 8700
+ 8698 9126
+ 1 9127
+ 8699 9128
+ 363 9071
+ 8715 9130
+ 5 9131
+ 8716 9132
= 9133 1
+ 8699 9127
+ 1 9135
+ 8716 9131
+ 5 9137
= 9138 8
= 9137 1
+ 8699 9126
+ 8698 9141
+ 8716 9130
+ 8715 9143
= 9144 8735
+ 8716 8742
+ 8716 1
+ 363 9147
= 9146 9148
+ 8755 1
+ 5 9150
= 8758 9151
all 9152
spec 34 8699 1481
spec 9153 2961 9154
spec 9149 8700 9155
refl 9142
law 9157
subst 9145 9141 9076 9156 9158
+ 8716 8735
+ 8715 9147
= 9160 9161
spec 9153 8698 9154
spec 9162 9126 9163
subst 9140 9142 9077 9159 9164
refl 9136
law 9166
subst 9139 9135 9077 9165 9167
+ 8716 8
+ 5 9147
= 9169 9170
spec 9153 1 9154
spec 9171 9127 9172
subst 9134 9136 9078 9168 9173
+ 8700 8830
+ 8699 9175
+ 9071 8833
+ 8716 9177
= 9178 9147
= 9177 1
+ 2961 112
+ 8698 9181
+ 1 9182
+ 1020 9183
+ 363 127
+ 8715 9185
+ 5 9186
+ 8717 9187
= 9188 1
+ 1020 9182
+ 1 9190
+ 8717 9186
+ 5 9192
= 9193 8
= 9192 1
+ 1020 9181
+ 8698 9196
+ 8717 9185
+ 8715 9198
= 9199 8735
+ 8717 8742
+ 363 8751
= 9201 9202
+ 5407 8
+ 5407 1
+ 5 9205
= 9204 9206
all 9207
spec 34 1020 1481
spec 9208 2961 9209
spec 9203 112 9210
refl 9197
law 9212
subst 9200 9196 9126 9211 9213
+ 8717 8735
+ 8715 8751
= 9215 9216
spec 9208 8698 9209
spec 9217 9181 9218
subst 9195 9197 9127 9214 9219
refl 9191
law 9221
subst 9194 9190 9127 9220 9222
+ 8717 8
+ 5 8751
= 9224 9225
spec 9208 1 9209
spec 9226 9182 9227
subst 9189 9191 9128 9223 9228
+ 112 8830
+ 1020 9230
+ 127 8833
+ 8717 9232
= 9233 8751
= 9232 1
+ 112 8829
+ 1 9236
+ 127 8832
+ 5 9238
= 9239 8
= 9238 1
+ 112 2961
+ 8698 9242
+ 127 363
+ 8715 9244
= 9245 8735
= 128 8818
spec 15 112 1481
spec 9247 2961 9248
refl 9243
law 9250
subst 9246 9242 9181 9249 9251
+ 127 8735
+ 8715 128
= 9253 9254
+ 225 8
+ 5 3298
= 9256 9257
all 9258
spec 34 112 1481
spec 9259 8698 9260
spec 9255 2961 9261
subst 9241 9243 9182 9252 9262
refl 9237
law 9264
subst 9240 9236 9182 9263 9265
spec 9259 1 9260
spec 2157 8829 9267
subst 9235 9237 9183 9266 9268
refl 9231
law 9270
subst 9234 9230 9183 9269 9271
+ 9071 1
+ 8717 128
= 9273 9274
+ 5407 5
+ 9276 1
= 9277 9204
all 9278
spec 23 1020 1481
spec 9279 112 9280
spec 9275 8830 9281
subst 9180 9231 9184 9272 9282
subst 9180 9184 9128 9229 9283
refl 9176
law 9285
subst 9179 9175 9128 9284 9286
+ 9072 1
+ 8716 9273
= 9288 9289
spec 8760 8700 8761
spec 9290 8830 9291
subst 9125 9176 9129 9287 9292
subst 9125 9129 9078 9174 9293
refl 9121
law 9295
subst 9124 9120 9078 9294 9296
+ 9073 1
+ 17 9288
= 9298 9299
spec 8772 8701 8773
spec 9300 8830 9301
subst 9075 9121 9079 9297 9302
subst 9075 9079 8705 9119 9303
+ 8702 8433
+ 9073 8687
= 9306 9298
= 8687 1
* 8822 1
* 8826 5
= 9310 1
* 8821 1
+ 55 9312
* 8825 5
+ 343 9314
= 9315 1
+ 1 9312
+ 5 9314
= 9318 8
= 9314 1
* 8697 1
+ 9321 9020
* 8714 5
* 362 5
+ 9323 9324
= 9325 1
+ 8698 9020
+ 8715 9324
= 9328 8735
* 362 1
= 9330 3054
spec 66 225 1481
spec 9331 1 9332
refl 9327
law 9334
subst 9329 9020 2961 9333 9335
+ 1 9324
= 9325 9337
= 9323 1
* 127 2961
* 225 363
= 9341 1
* 3225 225
* 1020 1
* 5 9020
= 9344 9345
spec 85 127 3221
spec 9346 225 9347
* 3204 225
* 3236 362
= 9350 3054
= 9020 2961
spec 66 127 1481
spec 9352 1 9353
refl 9349
law 9355
subst 9351 3204 3225 9354 9356
= 1 9350
* 9324 1
* 362 59
= 9359 9360
all 9361
spec 86 127 1481
spec 9362 1 9363
spec 3239 225 9364
subst 9358 9349 9340 9365 9356
subst 9342 9349 9343 9357 9366
subst 9342 9343 8698 9348 9367
* 127 9020
* 225 9324
= 9370 9020
refl 9369
law 9372
subst 9371 9020 2961 9333 9373
* 8714 1
* 225 9330
= 9375 9376
spec 9362 225 9363
spec 9377 1 9378
subst 9339 9369 9340 9374 9379
subst 9339 9340 8698 9368 9380
refl 9322
law 9382
subst 9338 9321 8698 9381 9383
subst 9326 9327 8829 9336 9384
* 8825 1
+ 9375 9330
= 9386 9387
* 8976 1
* 8754 1
+ 9390 59
= 9389 9391
all 9392
spec 80 8697 1481
spec 9393 225 9394
spec 9388 1 9395
subst 9320 9322 8829 9385 9396
refl 9317
law 9398
subst 9319 9312 8829 9397 9399
+ 1 9314
= 9315 9401
refl 9313
law 9403
subst 9402 55 1 3868 9404
subst 9316 9317 8830 9400 9405
* 8826 1
+ 55 9386
= 9407 9408
spec 2230 8821 2231
spec 9409 1 9410
subst 9311 9313 8830 9406 9411
= 8687 64
subst 9413 7580 8822 9054 8690
subst 9308 9309 8830 9412 9414
refl 9305
law 9416
subst 9307 8433 8830 9415 9417
+ 1 8687
= 8695 9419
= 8683 1
= 8683 8818
= 8682 1
= 8682 70
refl 8676
law 9425
subst 9424 7580 8822 9054 9426
subst 9423 8856 8709 8899 9427
refl 8677
law 9429
subst 9422 8676 8709 9428 9430
subst 9421 8738 8702 8776 9431
+ 8677 8433
refl 9433
law 9434
subst 9420 8677 8702 9432 9435
subst 8696 9305 9070 9418 9436
subst 8696 9070 8705 9304 9437
subst 8696 8705 8670 9069 9438
subst 8685 8433 17 8694 9439
subst 8675 8677 362 8681 9440
mp 8671 8672 9441
intro 9442
mp 8668 1481 9443
intro 9444
gen 9445
mp 8662 1481 9446
intro 9447
dne 9448
mp 8659 1481 9449
intro 9450
gen 9451
mp 317 8654 9452
intro 9453
dne 9454
mp 773 8648 9455
intro 9456
intro 9457
intro 9458
gen 9459
gen 9460
gen 9461
gen 9462
gen 9463
mp 783 8641 9464
intro 9465
+ 2403 17
* 883 9467
+ 112 9468
= 9469 1
* 1 5610
* 17 112
* 1 9472
* 17 1094
* 1 9474
+ 17 9472
+ 5 9476
+ 9475 9477
+ 9473 9478
+ 9471 9479
+ 64 9480
* 5 9467
+ 9482 112
* 9483 223
+ 9484 17
= 1 9485
= 9485 1
+ 9475 9476
+ 9473 9488
+ 9471 9489
+ 64 9490
+ 9491 5
* 5 17
* 5 5863
* 5 5471
* 112 1562
* 5 9496
+ 112 5471
+ 9497 9498
+ 9495 9499
+ 9494 9500
+ 9493 9501
+ 9502 17
= 9503 1
+ 9490 5
+ 64 9505
+ 9501 17
+ 9493 9507
+ 9493 1
= 9508 9509
= 9507 1
+ 9489 5
+ 9471 9512
+ 9500 17
+ 9494 9514
+ 9494 1
= 9515 9516
= 9514 1
+ 9488 5
+ 9473 9519
+ 9499 17
+ 9495 9521
+ 9495 1
= 9522 9523
= 9521 1
+ 9476 5
+ 9475 9526
+ 9498 17
+ 9497 9528
+ 9497 1
= 9529 9530
= 9528 1
+ 5 9472
+ 17 9533
+ 112 25
+ 17 113
= 9535 9536
spec 2158 5 2159
spec 9537 9472 9538
+ 9472 5
+ 17 9540
+ 5471 17
+ 112 9542
= 9543 113
+ 5471 1
+ 1 5471
= 9545 9546
spec 15 9472 1481
spec 9547 5 9548
refl 9541
law 9550
subst 9544 9540 9533 9549 9551
+ 9498 1
+ 112 9545
= 9553 9554
spec 2310 9472 2311
spec 9555 5 9556
subst 9532 9541 9534 9552 9557
subst 9532 9534 9477 9539 9558
refl 9527
law 9560
subst 9531 9526 9477 9559 9561
+ 9499 1
+ 9497 9553
= 9563 9564
* 127 1323
* 17 9566
+ 9567 5
+ 9568 1
+ 9567 8
= 9569 9570
all 9571
spec 23 9475 1481
spec 9572 9476 9573
spec 9565 5 9574
subst 9525 9527 9478 9562 9575
refl 9520
law 9577
subst 9524 9519 9478 9576 9578
+ 9500 1
+ 9495 9563
= 9580 9581
* 17 8697
+ 9583 5
+ 9584 1
+ 9583 8
= 9585 9586
all 9587
spec 23 9473 1481
spec 9588 9488 9589
spec 9582 5 9590
subst 9518 9520 9479 9579 9591
refl 9513
law 9593
subst 9517 9512 9479 9592 9594
+ 9501 1
+ 9494 9580
= 9596 9597
* 17 989
+ 9599 5
+ 9600 1
+ 9599 8
= 9601 9602
all 9603
spec 23 9471 1481
spec 9604 9489 9605
spec 9598 5 9606
subst 9511 9513 9480 9595 9607
refl 9506
law 9609
subst 9510 9505 9480 9608 9610
+ 9502 1
+ 9493 9596
= 9612 9613
+ 9540 1
+ 9472 8
= 9615 9616
all 9617
spec 23 64 1481
spec 9618 9490 9619
spec 9614 5 9620
subst 9504 9506 9481 9611 9621
= 9485 42
= 9484 1
+ 9473 17
+ 64 9625
* 9626 2141
+ 9495 112
+ 9493 9628
* 9629 3328
= 9630 1
+ 64 9471
+ 9632 9489
+ 9493 9494
+ 9634 1
+ 9493 9516
= 9635 9636
spec 9618 9471 9619
spec 9637 9489 9638
* 64 2141
* 9625 2141
+ 9640 9641
* 9493 3328
* 9628 3328
+ 9643 9644
= 9645 1
+ 9632 9641
+ 9634 9644
= 9648 9635
= 9644 1
+ 9473 9475
+ 9651 9476
+ 9495 9497
+ 9653 1
+ 9495 9530
= 9654 9655
spec 9588 9475 9589
spec 9656 9476 9657
* 9473 2141
* 17 2141
+ 9659 9660
* 9495 3328
* 112 3328
+ 9662 9663
= 9664 1
+ 9651 9660
+ 9653 9663
= 9667 9654
= 9663 1
+ 5219 9472
+ 5257 5471
= 9671 9546
spec 53 17 1481
refl 9670
law 9674
subst 9672 5219 17 9673 9675
* 112 415
+ 5257 606
= 9677 9678
* 127 8
+ 3199 3204
= 9680 9681
all 9682
spec 74 17 1481
spec 9683 51 9684
spec 9679 112 9685
subst 9669 9670 9476 9676 9686
refl 9666
law 9688
subst 9668 9660 9476 9687 9689
+ 1 9663
= 9664 9691
= 9662 1
* 9473 51
* 9473 112
+ 9694 9695
* 9495 51
* 9495 127
+ 9697 9698
= 9699 1
+ 9473 9695
+ 9495 9698
= 9702 9523
= 9698 1
* 9472 112
* 1 9705
* 5471 127
* 5 9707
= 9708 59
* 5471 1
* 112 3204
= 9710 9711
all 3235
spec 86 17 1481
spec 9713 112 9714
spec 9712 112 9715
refl 9706
law 9717
subst 9709 9705 9474 9716 9718
* 9495 1
* 5 9710
= 9720 9721
spec 85 9472 3221
spec 9722 112 9723
subst 9704 9706 9475 9719 9724
refl 9701
law 9726
subst 9703 9695 9475 9725 9727
+ 1 9698
= 9699 9729
spec 53 9473 1481
refl 9696
law 9732
subst 9730 9694 9473 9731 9733
subst 9700 9701 9651 9728 9734
* 9495 415
+ 9697 9720
= 9736 9737
* 9583 8
* 9583 5
* 9583 1
+ 9740 9741
= 9739 9742
all 9743
spec 74 9473 1481
spec 9744 51 9745
spec 9738 112 9746
subst 9693 9696 9651 9735 9747
refl 9661
law 9749
subst 9692 9659 9651 9748 9750
subst 9665 9666 9652 9690 9751
* 9628 1
+ 9720 606
= 9753 9754
* 9584 1
+ 9741 59
= 9756 9757
all 9758
spec 80 9473 1481
spec 9759 17 9760
spec 9755 2141 9761
subst 9650 9661 9652 9752 9762
subst 9650 9652 9489 9658 9763
refl 9647
law 9765
subst 9649 9641 9489 9764 9766
+ 1 9644
= 9645 9768
= 9643 1
* 64 51
* 64 112
+ 9771 9772
* 9493 51
* 9493 127
+ 9774 9775
= 9776 1
+ 64 9772
+ 9493 9775
= 9779 9509
* 9493 1
* 5 70
= 9781 9782
spec 85 5 3221
spec 9783 112 9784
refl 9778
law 9786
subst 9780 9772 9471 9785 9787
+ 1 9775
= 9776 9789
spec 53 64 1481
refl 9773
law 9792
subst 9790 9771 64 9791 9793
subst 9777 9778 9632 9788 9794
* 9493 415
+ 9774 9781
= 9796 9797
* 9472 8
* 9472 5
* 9472 1
+ 9800 9801
= 9799 9802
all 9803
spec 74 64 1481
spec 9804 51 9805
spec 9798 112 9806
subst 9770 9773 9632 9795 9807
refl 9642
law 9809
subst 9769 9640 9632 9808 9810
subst 9646 9647 9633 9767 9811
* 9629 1
+ 9781 9753
= 9813 9814
* 9540 1
+ 9801 59
= 9816 9817
all 9818
spec 80 64 1481
spec 9819 9625 9820
spec 9815 2141 9821
subst 9631 9642 9633 9812 9822
subst 9631 9633 9491 9639 9823
* 9626 246
* 9629 223
= 9826 9813
= 223 1
spec 9247 51 9248
= 1 3331
= 3331 1
= 9032 193
add0 112
law 9833
refl 2251
law 9835
subst 9832 2250 112 9834 9836
addS 112 0
law 9838
subst 9831 2251 246 9837 9839
refl 2245
law 9841
subst 9830 2245 246 9840 9842
subst 9828 2245 2141 9829 9843
refl 9825
law 9845
subst 9827 246 2141 9844 9846
* 1 223
= 9484 9848
= 9483 1
+ 64 9473
+ 9851 17
+ 9493 9495
+ 9853 1
+ 9493 9523
= 9854 9855
spec 9618 9473 9619
spec 9856 17 9857
= 9483 2241
= 9482 1
* 1 9533
* 5 25
+ 9493 59
= 9862 9863
spec 73 5 4339
spec 9864 9472 9865
= 9482 59
= 9467 1
= 9467 42
spec 3226 17 3227
refl 752
law 9871
subst 9869 662 9472 9870 9872
subst 9868 9540 9533 9549 9873
refl 755
law 9875
subst 9867 752 9533 9874 9876
subst 9860 9861 9851 9866 9877
refl 756
law 9879
subst 9859 755 9851 9878 9880
subst 9850 9852 9626 9858 9881
refl 757
law 9883
subst 9849 756 9626 9882 9884
subst 9624 9825 9627 9847 9885
subst 9624 9627 9491 9824 9886
refl 758
law 9888
subst 9623 757 9491 9887 9889
subst 9487 9492 9481 9622 9890
subst 9486 758 9481 9891 9889
+ 9475 9533
+ 9473 9893
+ 9471 9894
+ 64 9895
+ 17 9896
+ 17 5471
+ 9497 9898
+ 9495 9899
+ 9494 9900
+ 9493 9901
+ 112 9902
= 9903 1
+ 17 9895
+ 64 9905
+ 112 9901
+ 9493 9907
= 9908 9509
= 9907 1
+ 17 9894
+ 9471 9911
+ 112 9900
+ 9494 9913
= 9914 9516
= 9913 1
+ 17 9893
+ 9473 9917
+ 112 9899
+ 9495 9919
= 9920 9523
= 9919 1
+ 9475 9534
+ 112 9898
+ 9497 9924
= 9925 9530
refl 9923
law 9927
subst 9926 9534 9477 9539 9928
+ 112 9530
+ 9497 113
= 9930 9931
spec 2158 9475 2159
spec 9932 9533 9933
subst 9922 9923 9478 9929 9934
refl 9918
law 9936
subst 9921 9917 9478 9935 9937
+ 112 9523
+ 9495 113
= 9939 9940
spec 2158 9473 2159
spec 9941 9893 9942
subst 9916 9918 9479 9938 9943
refl 9912
law 9945
subst 9915 9911 9479 9944 9946
+ 112 9516
+ 9494 113
= 9948 9949
spec 2158 9471 2159
spec 9950 9894 9951
subst 9910 9912 9480 9947 9952
refl 9906
law 9954
subst 9909 9905 9480 9953 9955
+ 112 9509
+ 9493 113
= 9957 9958
spec 2158 64 2159
spec 9959 9895 9960
subst 9904 9906 9481 9956 9961
= 9469 113
= 9468 1
+ 1 548
+ 51 9965
* 9966 9533
+ 5 3217
+ 51 9968
* 9969 9898
= 9970 1
+ 9471 9651
+ 64 9972
+ 9533 9973
+ 9494 9653
+ 9493 9975
+ 9898 9976
= 9977 1
+ 9475 9472
+ 9473 9979
+ 9471 9980
+ 64 9981
+ 5 9982
+ 9497 5471
+ 9495 9984
+ 9494 9985
+ 9493 9986
+ 17 9987
= 9988 1
+ 5 9981
+ 64 9990
+ 17 9986
+ 9493 9992
= 9993 9509
= 9992 1
+ 5 9980
+ 9471 9996
+ 17 9985
+ 9494 9998
= 9999 9516
= 9998 1
+ 5 9979
+ 9473 10002
+ 17 9984
+ 9495 10004
= 10005 9523
+ 17 9530
+ 9497 25
= 10007 10008
spec 9101 9475 9102
spec 10009 9472 10010
refl 10003
law 10012
subst 10006 10002 9893 10011 10013
+ 17 9523
+ 9495 25
= 10015 10016
spec 9101 9473 9102
spec 10017 9979 10018
subst 10001 10003 9894 10014 10019
refl 9997
law 10021
subst 10000 9996 9894 10020 10022
+ 17 9516
+ 9494 25
= 10024 10025
spec 9101 9471 9102
spec 10026 9980 10027
subst 9995 9997 9895 10023 10028
refl 9991
law 10030
subst 9994 9990 9895 10029 10031
+ 17 9509
+ 9493 25
= 10033 10034
spec 9101 64 9102
spec 10035 9981 10036
subst 9989 9991 9896 10032 10037
+ 9472 9973
+ 5 10039
+ 5471 9976
+ 17 10041
= 10042 25
= 10041 1
+ 9472 9972
+ 64 10045
+ 5471 9975
+ 9493 10047
= 10048 9509
= 10047 1
+ 9472 9651
+ 9471 10051
+ 5471 9653
+ 9494 10053
= 10054 9516
= 10053 1
+ 9472 9475
+ 9473 10057
+ 5471 9497
+ 9495 10059
= 10060 9523
spec 9547 9475 9548
refl 10058
law 10063
subst 10061 10057 9979 10062 10064
+ 5471 9523
+ 9495 9545
= 10066 10067
+ 8697 8
+ 8697 1
+ 5 10070
= 10069 10071
all 10072
spec 34 9472 1481
spec 10073 9473 10074
spec 10068 9475 10075
subst 10056 10058 9980 10065 10076
refl 10052
law 10078
subst 10055 10051 9980 10077 10079
+ 5471 9516
+ 9494 9545
= 10081 10082
spec 10073 9471 10074
spec 10083 9651 10084
subst 10050 10052 9981 10080 10085
refl 10046
law 10087
subst 10049 10045 9981 10086 10088
+ 5471 9509
+ 9493 9545
= 10090 10091
spec 10073 64 10074
spec 10092 9972 10093
subst 10044 10046 9982 10089 10094
refl 10040
law 10096
subst 10043 10039 9982 10095 10097
+ 9898 1
+ 17 9545
= 10099 10100
spec 8772 9472 8773
spec 10101 9973 10102
subst 9978 10040 9983 10098 10103
subst 9978 9983 9896 10038 10104
* 51 9533
* 9965 9533
+ 10106 10107
* 51 9898
* 9968 9898
+ 10109 10110
= 10111 1
+ 9533 10107
+ 9898 10110
= 10114 10099
= 10110 1
+ 9471 9475
+ 9851 10117
+ 9494 9497
+ 9853 10119
= 10120 1
+ 9473 10117
+ 64 10122
+ 9495 10119
+ 9493 10124
= 10125 9509
+ 9495 9516
+ 9494 9523
= 10127 10128
+ 9583 1
+ 5 10130
= 9586 10131
all 10132
spec 34 9473 1481
spec 10133 9471 10134
spec 10129 9475 10135
refl 10123
law 10137
subst 10126 10122 9972 10136 10138
spec 9856 10117 9857
subst 10121 10123 9973 10139 10140
* 548 9533
+ 9861 10142
* 5 9898
* 3217 9898
+ 10144 10145
= 10146 1
+ 9851 10142
+ 9853 10145
= 10149 9854
= 10145 1
* 548 5
* 548 9472
+ 10152 10153
* 3217 17
* 3217 5471
+ 10155 10156
= 10157 1
+ 9471 10153
+ 9494 10156
= 10160 9516
= 10156 1
* 112 9472
* 1 10163
* 127 5471
* 5 10165
= 10166 59
= 10165 1
* 662 112
* 2403 127
= 10170 3225
refl 10169
law 10172
subst 10171 662 9472 9870 10173
= 1 10170
* 2403 1
* 127 606
= 10176 10177
spec 3240 17 3241
spec 10178 112 10179
subst 10175 10169 10163 10180 10173
subst 10168 10169 9705 10174 10181
subst 10168 9705 9474 9716 10182
refl 10164
law 10184
subst 10167 10163 9474 10183 10185
spec 3220 9472 3222
subst 10162 10164 9475 10186 10187
refl 10159
law 10189
subst 10161 10153 9475 10188 10190
+ 1 10156
= 10157 10192
= 10155 1
* 1 148
* 5 146
= 10196 59
spec 3226 5 3227
refl 10195
law 10199
subst 10197 148 5610 10198 10200
spec 3220 5 3222
subst 10194 10195 9471 10201 10202
refl 10154
law 10204
subst 10193 10152 9471 10203 10205
subst 10158 10159 10117 10191 10206
* 3217 25
+ 10155 3218
= 10208 10209
* 17 225
* 10211 8
* 10211 5
* 10211 1
+ 10213 10214
= 10212 10215
all 10216
spec 74 548 1481
spec 10217 5 10218
spec 10210 9472 10219
subst 10151 10154 10117 10207 10220
refl 10148
law 10222
subst 10150 10142 10117 10221 10223
+ 1 10145
= 10146 10225
refl 10143
law 10227
subst 10226 9861 9851 9866 10228
subst 10147 10148 10118 10224 10229
* 9968 1
+ 59 3218
= 10231 10232
spec 79 548 8937
spec 10233 9533 10234
subst 10116 10143 10118 10230 10235
subst 10116 10118 9973 10141 10236
refl 10113
law 10238
subst 10115 10107 9973 10237 10239
+ 1 10110
= 10111 10241
= 10109 1
* 51 9472
+ 343 10244
* 51 5471
+ 2186 10246
= 10247 1
+ 5 10244
+ 17 10246
= 10250 25
spec 56 9472 1481
refl 10249
law 10253
subst 10251 10244 9472 10252 10254
+ 1 10246
= 10247 10256
spec 56 5 1481
refl 10245
law 10259
subst 10257 343 5 10258 10260
subst 10248 10249 9533 10255 10261
* 51 25
+ 2186 55
= 10263 10264
spec 2211 5 2212
spec 10265 9472 10266
subst 10243 10245 9533 10262 10267
refl 10108
law 10269
subst 10242 10106 9533 10268 10270
subst 10112 10113 9974 10240 10271
* 9969 1
+ 55 10231
= 10273 10274
spec 2230 9965 2231
spec 10275 9533 10276
subst 9971 10108 9974 10272 10277
subst 9971 9974 9896 10105 10278
* 9966 752
* 9969 9467
= 10281 10273
refl 10280
law 10283
subst 10282 752 9533 9874 10284
* 1 9467
= 9468 10286
= 883 1
+ 9965 51
+ 9968 51
= 10290 1
+ 51 548
+ 1 10292
spec 4062 548 4064
+ 548 51
+ 1 10295
+ 3217 51
+ 5 10297
= 10298 8
+ 3217 1
+ 1 3217
= 10300 10301
spec 15 548 1481
spec 10302 51 10303
refl 10296
law 10305
subst 10299 10295 10292 10304 10306
+ 9968 1
+ 5 10300
= 10308 10309
spec 22 548 4113
spec 10310 51 10311
subst 10291 10296 10293 10307 10312
subst 10291 10293 9966 10294 10313
s 9965
= 1 10290
+ 9965 0
s 10317
+ 9968 0
s 10319
= 10320 193
add0 9965
law 10322
refl 10318
law 10324
subst 10321 10317 9965 10323 10325
addS 9965 0
law 10327
subst 10291 10318 10315 10326 10328
refl 10289
law 10330
subst 10316 10289 10315 10329 10331
= 883 193
= 231 1
* 2141 1
* 3328 5
= 10336 1
+ 55 606
+ 343 3199
= 10339 1
+ 1 606
+ 5 3199
= 10342 8
refl 10341
law 10344
subst 10343 606 548 3228 10345
+ 1 3199
= 10339 10347
refl 10338
law 10349
subst 10348 55 1 3868 10350
subst 10340 10341 9965 10346 10351
* 3328 1
+ 55 3204
= 10353 10354
spec 2230 112 2231
spec 10355 1 10356
subst 10337 10338 9965 10352 10357
= 231 64
refl 251
law 10360
subst 10359 246 2141 9844 10361
subst 10334 10335 9965 10358 10362
refl 751
law 10364
subst 10333 251 9965 10363 10365
subst 10288 10315 10289 10332 10366
subst 10288 10289 9966 10314 10367
refl 753
law 10369
subst 10287 751 9966 10368 10370
subst 9964 10280 9967 10285 10371
subst 9964 9967 9896 10279 10372
refl 754
law 10374
subst 9963 753 9896 10373 10375
subst 9470 9897 9481 9962 10376
subst 9470 9481 758 9892 10377
gen 10378
gen 10379
gen 10380
gen 10381
mp 763 9466 10382
intro 10383
imp 732 8206
all 10385
imp 10386 89
all 10387
imp 10388 89
imp 204 10389
all 10390
spec 10390 1 1481
mp 92 10392 5299
intro 10393
imp 263 8206
all 10395
imp 10396 89
all 10397
imp 10398 89
imp 219 10399
imp 10390 10400
all 10401
= 7 0
imp 10403 89
all 10404
imp 10405 89
imp 10406 741
all 10407
imp 10408 89
all 10409
imp 10410 89
imp 97 10411
ind 10390
* 6 112
s 10414
* 10415 1
* 279 0
s 10417
= 10416 10418
imp 10419 89
all 10420
imp 10421 89
imp 10406 10422
all 10423
spec 10409 0 1481
spec 181 1 1481
imp 97 186
imp 361 10427
= 386 17
imp 10429 89
all 10430
imp 10431 89
imp 108 5701
imp 10432 10433
all 10434
spec 125 193 1481
spec 10435 0 10436
spec 10428 1 10437
mp 10406 10438 1481
mp 97 10439 5307
mp 180 10426 10440
intro 10441
dne 10442
intro 10443
gen 10444
mp 10424 10425 10445
intro 10446
intro 10447
mp 10412 10413 10448
spec 8138 5 8139
mp 102 10450 8141
mp 219 10451 1481
mp 204 1481 10452
= 7 223
imp 10454 89
all 10455
imp 10456 89
* 7615 17
s 10458
= 8216 10459
imp 10460 89
all 10461
imp 10462 89
imp 10457 10463
all 10464
imp 10465 89
all 10466
imp 10467 89
* 693 5
= 10469 8434
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
* 807 5
= 10476 8446
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 8197 10483
imp 8372 10484
imp 7613 10485
imp 7606 10486
imp 7179 7663
imp 597 10488
all 10489
* 902 5
s 8472
= 10491 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 219 10499
imp 7744 10500
imp 10490 10501
imp 7659 10502
all 10503
= 415 449
imp 10505 89
all 10506
imp 10507 89
= 59 501
imp 10509 89
all 10510
imp 10511 89
imp 677 10512
imp 597 10513
all 10514
* 934 5
* 6866 1
s 10517
= 10516 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 219 10525
imp 688 10526
imp 10515 10527
imp 10508 10528
all 10529
all 10530
spec 709 112 1481
spec 10531 17 10532
spec 10504 17 10533
spec 10487 5 10534
mp 673 10535 1481
mp 684 10536 1481
spec 92 17 1481
mp 5286 10537 10538
mp 956 10539 1481
= 7 226
imp 10541 89
all 10542
imp 10543 89
* 8577 17
s 10545
= 8609 10546
imp 10547 89
all 10548
imp 10549 89
imp 10544 10550
all 10551
imp 10552 89
all 10553
imp 10554 89
= 7 444
imp 10556 89
all 10557
imp 10558 89
* 7887 1
* 7918 17
s 10561
= 10560 10562
imp 10563 89
all 10564
imp 10565 89
imp 10559 10566
all 10567
imp 10568 89
all 10569
imp 10570 89
* 127 10546
+ 10572 17
* 8577 10573
s 10574
= 8609 10575
imp 10576 89
all 10577
imp 10578 89
imp 10544 10579
all 10580
* 17 8434
+ 10582 1
spec 10569 10583 1481
* 934 1
= 10585 5
imp 10586 89
all 10587
imp 10588 89
s 8687
* 8270 10590
* 112 10590
+ 10592 5
* 7615 10593
s 10594
= 1 10575
* 8577 1
s 10597
* 127 10598
+ 10599 1
* 8577 10600
s 10601
* 8579 10598
= 10602 10603
* 7918 1
s 10605
* 5 10606
+ 10607 1
* 7918 10608
s 10609
* 7918 5
s 10611
* 10612 10606
= 10610 10613
all 10614
spec 720 7615 1481
spec 10615 112 10616
spec 10604 5 10617
refl 10595
law 10619
subst 10596 10595 10591 10618 10620
= 1 127
imp 10622 89
* 8579 10546
= 8609 10624
imp 10625 89
all 10626
imp 10627 89
* 7918 225
s 10629
= 10585 10630
imp 10631 89
all 10632
imp 10633 89
* 10630 5
= 10585 10635
imp 10636 89
all 10637
imp 10638 89
imp 10634 10639
= 8529 17
imp 10641 89
all 10642
imp 10643 89
= 8529 69
imp 10645 89
all 10646
imp 10647 89
imp 10644 10648
all 10649
* 193 362
s 10651
spec 617 10652 1481
spec 10650 8270 10653
spec 10640 10590 10654
= 7 225
imp 10656 89
all 10657
imp 10658 89
= 10560 10630
imp 10660 89
all 10661
imp 10662 89
imp 8606 10663
spec 10664 1 1481
spec 210 1 1481
spec 209 127 10666
spec 620 1 1481
spec 619 127 10668
mp 10544 10669 1481
mp 7017 10667 10670
mp 10623 10671 1481
mp 10659 10665 10672
mp 8613 10655 10673
mp 10628 1481 10674
intro 10675
* 7918 112
s 10677
* 10630 10678
= 10560 10679
imp 10680 89
all 10681
imp 10682 89
subst 1681 1 127 1481 1759
* 444 501
s 10685
* 10686 1
= 10687 5
imp 10688 89
all 10689
imp 10690 89
* 10590 8270
= 1 10624
* 8579 1
* 1 8579
= 10694 10695
spec 66 8270 1481
spec 10696 10590 10697
refl 10591
law 10699
subst 10693 10591 10692 10698 10700
* 6836 1
= 10702 10546
imp 10703 89
all 10704
imp 10705 89
= 10687 10678
imp 10707 89
all 10708
imp 10709 89
* 10678 5
= 10687 10711
imp 10712 89
all 10713
imp 10714 89
imp 10710 10715
* 1873 939
s 10717
* 10718 1
= 10719 17
imp 10720 89
all 10721
imp 10722 89
= 10719 69
imp 10724 89
all 10725
imp 10726 89
imp 10723 10727
all 10728
spec 617 6807 1481
spec 10729 10590 10730
spec 10716 8270 10731
* 6807 17
= 10733 10590
spec 10704 17 1481
mp 10734 10735 1481
intro 10736
mp 10706 10732 10737
subst 10691 10692 10591 10701 10738
subst 10683 127 1 10684 10739
mp 10628 1481 10740
intro 10741
mp 10623 10676 10742
intro 10743
dne 10744
subst 10589 10591 10595 10621 10745
intro 10746
gen 10747
mp 10581 10584 10748
intro 10749
mp 10571 1481 10750
intro 10751
gen 10752
mp 10472 1481 10753
intro 10754
dne 10755
mp 10555 1481 10756
intro 10757
gen 10758
mp 10475 10540 10759
intro 10760
dne 10761
mp 10468 1481 10762
intro 10763
gen 10764
mp 10388 10453 10765
intro 10766
dne 10767
intro 10768
intro 10769
gen 10770
mp 10402 10449 10771
mp 10391 10394 10772
intro 10773
intro 10774
gen 10775
gen 10776
mp 750 10384 10777
intro 10778
s 148
* 17 10780
+ 10781 5
* 112 10782
s 10783
= 10784 1
* 5 1279
* 1 10786
+ 5377 9493
+ 10787 10788
+ 51 10789
s 662
* 10791 10780
= 1 10792
= 10792 1
+ 51 9493
+ 51 5377
* 10795 10796
+ 51 9472
+ 51 5610
* 10798 10799
= 10800 1
+ 10787 9493
+ 10796 10802
* 5 9474
+ 10804 9472
+ 10799 10805
= 10806 1
+ 5377 10802
+ 51 10808
+ 5610 10805
+ 51 10810
= 10811 415
+ 10804 1
+ 5610 10813
+ 5610 1
+ 10804 10815
= 10814 10816
+ 5863 8
+ 5863 1
+ 5 10819
= 10818 10820
all 10821
spec 34 5377 1481
spec 10822 10787 10823
spec 10817 9493 10824
refl 10809
law 10826
subst 10812 10808 10789 10825 10827
+ 10799 1
+ 51 10815
= 10829 10830
spec 2171 5377 2172
spec 10831 10802 10832
subst 10807 10809 10790 10828 10833
* 51 10796
* 9493 10796
+ 10835 10836
* 51 10799
* 9472 10799
+ 10838 10839
= 10840 1
+ 10796 10836
+ 10799 10839
= 10843 10829
= 10839 1
+ 9493 10787
+ 9472 1
+ 1 9472
= 10847 10848
spec 15 9493 1481
spec 10849 10787 10850
* 9493 5377
+ 9774 10852
* 9472 51
* 9472 5610
+ 10854 10855
= 10856 1
+ 9493 10852
+ 9472 10855
= 10859 10847
= 10855 1
* 1 1279
* 5 10862
* 5 1094
* 17 10864
= 10865 1
* 64 1279
spec 9783 1279 9784
* 59 1279
* 69 1094
* 1 1094
= 10870 10871
= 70 5377
spec 66 5 1481
spec 10873 1 10874
refl 10869
law 10876
subst 10872 59 64 10875 10877
= 1 10870
* 148 1
* 112 59
= 10880 10881
all 10882
spec 86 5 1481
spec 10883 1 10884
spec 84 1279 10885
subst 10879 10869 10863 10886 10877
subst 10866 10869 10867 10878 10887
subst 10866 10867 10787 10868 10888
* 17 5377
* 5 10890
* 112 5610
* 17 10892
= 10893 70
= 10892 1
* 5377 17
* 5610 1
* 5 606
= 10897 10898
spec 85 17 3221
spec 10899 17 10900
* 70 17
* 148 112
= 10903 548
= 606 548
spec 66 17 1481
spec 10905 1 10906
refl 10902
law 10908
subst 10904 70 5377 10907 10909
= 1 10903
spec 9713 1 9714
spec 10882 17 10912
subst 10911 10902 10890 10913 10909
subst 10895 10902 10896 10910 10914
subst 10895 10896 10862 10901 10915
refl 10891
law 10917
subst 10894 10890 10862 10916 10918
* 17 606
= 9801 10920
spec 10883 17 10884
spec 10921 5377 10922
subst 10861 10891 10863 10919 10923
subst 10861 10863 10787 10889 10924
refl 10858
law 10926
subst 10860 10852 10787 10925 10927
+ 1 10855
= 10856 10929
spec 53 9493 1481
refl 10853
law 10932
subst 10930 9774 9493 10931 10933
subst 10857 10858 10846 10928 10934
* 9472 415
+ 10854 9801
= 10936 10937
* 5471 8
* 5471 5
+ 10940 9710
= 10939 10941
all 10942
spec 74 9493 1481
spec 10943 51 10944
spec 10938 5377 10945
subst 10845 10853 10846 10935 10946
subst 10845 10846 10802 10851 10947
refl 10842
law 10949
subst 10844 10836 10802 10948 10950
+ 1 10839
= 10840 10952
= 10838 1
* 51 5377
+ 2185 10955
* 51 5610
+ 2185 10957
= 10958 1
+ 51 10955
+ 51 10957
= 10961 415
spec 56 5377 1481
refl 10960
law 10964
subst 10962 10955 5377 10963 10965
+ 1 10957
= 10958 10967
refl 10956
law 10969
subst 10968 2185 51 2200 10970
subst 10959 10960 10796 10966 10971
spec 2207 5377 2213
subst 10954 10956 10796 10972 10973
refl 10837
law 10975
subst 10953 10835 10796 10974 10976
subst 10841 10842 10803 10951 10977
* 10798 1
+ 55 9801
= 10979 10980
spec 2230 9493 2231
spec 10981 10796 10982
subst 10801 10837 10803 10978 10983
subst 10801 10803 10790 10834 10984
* 10795 711
* 10798 10780
= 10987 10979
= 10780 1
+ 5377 51
+ 1 5610
= 10815 10991
spec 15 5377 1481
spec 10992 51 10993
s 5377
+ 5610 51
= 1 10996
= 10996 1
+ 5377 0
s 10999
+ 5610 0
s 11001
= 11002 193
add0 5377
law 11004
refl 11000
law 11006
subst 11003 10999 5377 11005 11007
addS 5377 0
law 11009
subst 10998 11000 10995 11008 11010
refl 10990
law 11012
subst 10997 10990 10995 11011 11013
= 10780 193
refl 711
law 11016
subst 11015 70 5377 10907 11017
subst 10989 10995 10990 11014 11018
subst 10989 10990 10796 10994 11019
refl 10986
law 11021
subst 10988 711 10796 11020 11022
* 1 10780
= 10792 11024
= 10791 1
+ 9493 51
spec 10849 51 10850
s 9493
+ 9472 51
= 1 11030
= 11030 1
+ 9493 0
s 11033
+ 9472 0
s 11035
= 11036 193
add0 9493
law 11038
refl 11034
law 11040
subst 11037 11033 9493 11039 11041
addS 9493 0
law 11043
subst 11032 11034 11029 11042 11044
refl 11027
law 11046
subst 11031 11027 11029 11045 11047
= 10791 193
spec 10905 5 10906
refl 716
law 11051
subst 11049 69 9493 11050 11052
subst 11026 11029 11027 11048 11053
subst 11026 11027 10795 11028 11054
refl 717
law 11056
subst 11025 716 10795 11055 11057
subst 10794 10986 10797 11023 11058
subst 10794 10797 10790 10985 11059
subst 10793 717 10790 11060 11057
+ 10789 51
+ 5610 9472
+ 10804 11063
+ 11064 51
= 11065 1
+ 51 10788
+ 10787 11067
+ 10804 415
+ 51 10813
= 11069 11070
* 17 9496
+ 11072 8
+ 11072 1
+ 5 11074
= 11073 11075
all 11076
spec 34 10787 1481
spec 11077 51 11078
spec 11071 10788 11079
+ 10788 51
+ 10787 11081
+ 11063 51
+ 10804 11083
= 11084 10813
= 11083 1
+ 5377 10795
+ 5610 415
= 11088 10830
spec 10822 51 10823
spec 11089 9493 11090
+ 5377 11027
+ 5610 11030
= 11093 10815
refl 11092
law 11095
subst 11094 11027 10795 11028 11096
+ 11063 1
+ 5610 10847
= 11098 11099
+ 5863 5
+ 11101 1
= 11102 10818
all 11103
spec 23 5377 1481
spec 11104 9493 11105
spec 11100 51 11106
subst 11086 11092 11087 11097 11107
subst 11086 11087 11067 11091 11108
refl 11082
law 11110
subst 11085 11081 11067 11109 11111
+ 11064 1
+ 10804 11098
= 11113 11114
+ 11072 5
+ 11116 1
= 11117 11073
all 11118
spec 23 10787 1481
spec 11119 10788 11120
spec 11115 51 11121
subst 11066 11082 11068 11112 11122
subst 11066 11068 10790 11080 11123
s 10789
= 1 11065
+ 10789 0
s 11127
+ 11064 0
s 11129
= 11130 193
add0 10789
law 11132
refl 11128
law 11134
subst 11131 11127 10789 11133 11135
addS 10789 0
law 11137
subst 11066 11128 11125 11136 11138
refl 11062
law 11140
subst 11126 11062 11125 11139 11141
= 10784 193
= 10783 1
* 1 9493
+ 11145 5
+ 1 11146
* 17 11147
* 5 9472
+ 11149 17
+ 5 11150
* 112 11151
= 11152 1
* 17 11146
+ 70 11154
* 112 11150
+ 148 11156
= 11157 1
+ 5377 11154
+ 5610 11156
= 11160 10815
= 11156 1
* 17 11145
+ 11163 69
* 112 11149
+ 11165 662
= 11166 1
+ 10787 69
+ 10804 662
= 11169 10813
refl 11168
law 11171
subst 11170 69 9493 11050 11172
+ 1 662
= 11166 11174
= 11165 1
* 17 9493
* 1 11177
* 5 10163
= 11179 59
= 10163 1
* 9493 17
spec 10921 17 10922
* 69 17
= 10169 548
refl 11184
law 11186
subst 11185 69 9493 11050 11187
= 1 10169
* 662 1
* 112 70
= 11190 11191
spec 9713 5 9714
spec 11192 17 11193
subst 11189 11184 11177 11194 11187
subst 11181 11184 11182 11188 11195
subst 11181 11182 10786 11183 11196
refl 11178
law 11198
subst 11180 11177 10786 11197 11199
* 5377 9493
spec 10899 9493 10900
* 70 9493
* 148 9472
= 11204 9473
refl 11203
law 11206
subst 11205 70 5377 10907 11207
= 1 11204
spec 10882 9493 10912
subst 11209 11203 11163 11210 11207
subst 11176 11203 11201 11208 11211
subst 11176 11201 11178 11202 11212
subst 11176 11178 10787 11200 11213
refl 11164
law 11215
subst 11175 11163 10787 11214 11216
subst 11167 11168 10802 11173 11217
+ 11149 1
* 112 11219
+ 11165 606
= 11220 11221
spec 9683 11145 9684
spec 11222 5 11223
subst 11162 11164 10802 11218 11224
refl 11159
law 11226
subst 11161 11154 10802 11225 11227
+ 1 11156
= 11157 11229
refl 11155
law 11231
subst 11230 70 5377 10907 11232
subst 11158 11159 10808 11228 11233
spec 9683 1 9684
spec 8880 11146 11235
subst 11153 11155 10808 11234 11236
subst 11153 10808 10789 10825 11237
= 10783 606
= 10782 1
+ 11146 1
+ 11150 5
= 11242 1
+ 11145 13
+ 11149 8
+ 5 11219
= 11245 11246
* 17 5471
+ 11248 8
+ 11248 1
+ 5 11250
= 11249 11251
all 11252
spec 34 11145 1481
spec 11253 1 11254
spec 11247 5 11255
+ 11145 8
+ 11149 18
= 11258 11219
refl 11257
law 11260
subst 11259 8 13 9059 11261
+ 11150 1
+ 11149 25
= 11263 11264
+ 11248 5
+ 11266 1
= 11267 11249
all 11268
spec 23 11145 1481
spec 11269 5 11270
spec 11265 1 11271
subst 11243 11257 11244 11262 11272
subst 11243 11244 11147 11256 11273
= 10782 13
= 10781 1
* 5 10796
* 17 10799
= 11278 1
+ 5 11145
spec 8175 11145 8176
* 5 5377
+ 4329 11282
* 17 5610
+ 5219 11284
= 11285 1
+ 5 11282
+ 17 11284
= 11288 25
= 11284 1
* 64 17
spec 9783 17 9784
* 59 17
* 69 112
= 11294 548
refl 11293
law 11296
subst 11295 59 64 10875 11297
= 1 11294
spec 84 17 10885
subst 11299 11293 11282 11300 11297
subst 11290 11293 11291 11298 11301
subst 11290 11291 11145 11292 11302
refl 11287
law 11304
subst 11289 11282 11145 11303 11305
+ 1 11284
= 11285 11307
refl 11283
law 11309
subst 11308 4329 5 2919 11310
subst 11286 11287 11280 11306 11311
spec 8896 5377 8897
subst 11279 11283 11280 11312 11313
subst 11279 11280 11146 11281 11314
= 10781 70
refl 712
law 11317
subst 11316 711 10796 11020 11318
subst 11276 11277 11146 11315 11319
refl 713
law 11321
subst 11275 712 11146 11320 11322
subst 11240 11241 11147 11274 11323
refl 714
law 11325
subst 11239 713 11147 11324 11326
subst 11144 11148 10789 11238 11327
refl 715
law 11329
subst 11143 714 10789 11328 11330
subst 10785 11125 11062 11142 11331
subst 10785 11062 10790 11124 11332
subst 10785 10790 717 11061 11333
gen 11334
gen 11335
gen 11336
mp 721 10779 11337
intro 11338
* 6141 5
* 6807 1
s 11341
= 11340 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
= 58 225
imp 11350 89
all 11351
spec 7612 193 1481
spec 419 1 1481
mp 419 11353 11354
= 113 127
imp 11356 89
all 11357
imp 11358 89
imp 853 186
imp 7490 11360
spec 10435 17 10436
spec 11361 112 11362
+ 193 5
= 11364 17
spec 730 5 1481
+ 6 17
= 11367 1
+ 51 13
+ 168 5
= 1 11370
= 11370 1
+ 2139 5
= 11373 1
+ 51 18
= 11375 415
refl 2169
law 11377
subst 11376 8 13 9059 11378
+ 2139 1
+ 51 25
= 11380 11381
spec 2171 5 2172
spec 11382 1 11383
subst 11374 2169 11369 11379 11384
= 11370 13
= 168 1
spec 8175 51 8176
= 1 2240
= 2240 1
= 2249 193
add0 5
law 11392
refl 4384
law 11394
subst 11391 4383 5 11393 11395
addS 5 0
law 11397
subst 11390 4384 6 11396 11398
refl 4378
law 11400
subst 11389 4378 6 11399 11401
subst 11387 4378 2167 11388 11402
refl 7
law 11404
subst 11386 6 2167 11403 11405
subst 11372 2168 11369 11385 11406
subst 11371 7 11369 11407 11405
+ 415 5
spec 2170 5 4316
= 11367 42
refl 11364
law 11412
subst 11411 193 415 4397 11413
subst 11368 11409 11369 11410 11414
subst 11368 11369 7 11408 11415
subst 11368 7 17 1481 11416
mp 11365 11366 11417
intro 11418
mp 732 11363 11419
mp 11359 11420 1481
mp 8197 11355 11421
* 7765 5
s 10702
= 11423 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
* 6141 1
* 6140 6140
* 6140 11433
s 11434
= 11432 11435
imp 11436 89
all 11437
= 415 6140
imp 11439 89
all 11440
imp 11441 89
spec 660 689 1481
= 415 231
imp 11444 89
all 11445
imp 11446 89
imp 597 11447
imp 8380 11448
spec 604 168 1481
spec 11449 225 11450
mp 8376 11451 8411
mp 7659 11452 1481
mp 11442 11443 11453
* 226 501
s 11455
* 11456 5
s 10687
= 11457 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
* 223 17
* 223 7764
* 11466 11467
+ 11468 5
* 7765 11469
= 11470 11424
imp 11471 89
all 11472
imp 11473 89
* 246 6140
* 1702 11475
+ 11476 1
spec 11463 11477 1481
* 6141 11477
* 6807 11476
s 11480
= 11479 11481
spec 11472 11476 1481
= 11470 1
* 6141 11476
+ 11485 11432
* 7765 11468
+ 11487 11423
= 11488 1
+ 11485 11435
* 7764 7764
* 7764 11491
s 11492
+ 11487 11493
= 11494 1
* 806 11476
s 11496
+ 11485 11497
* 6720 11468
s 11499
+ 11487 11500
= 11501 1
+ 6141 806
* 11503 11476
s 11504
+ 7765 6720
* 11506 11468
s 11507
* 1 11468
s 11509
= 11508 11510
= 1 6836
= 6836 1
+ 246 168
* 11514 362
s 11515
+ 223 246
* 11517 449
s 11518
= 11519 1
+ 6140 806
s 11521
= 1 11506
+ 7765 1
+ 7764 1
s 11525
= 11524 11526
spec 11 6140 1481
spec 11527 806 11528
refl 11503
law 11530
subst 11523 11503 11522 11529 11531
= 11519 193
* 11517 1
+ 234 251
= 11534 11535
+ 226 5
* 11537 1
* 226 1
+ 11539 59
= 11538 11540
all 11541
spec 80 246 1481
spec 11542 168 11543
spec 11536 362 11544
refl 11516
law 11546
subst 11533 11515 11521 11545 11547
subst 11520 11522 11503 11532 11548
s 3108
= 6836 11550
+ 246 17
s 11552
= 1 11517
addS 246 17
law 11555
refl 11514
law 11557
subst 11554 11514 11553 11556 11558
= 226 193
+ 223 112
= 1 11561
refl 11552
law 11563
subst 11562 11552 127 1481 11564
refl 223
law 11566
subst 11560 127 11552 11565 11567
subst 9028 11553 11514 11559 11568
refl 6807
law 11570
subst 11551 223 11514 11569 11571
subst 11513 11516 11503 11549 11572
subst 11512 6807 11503 11573 11571
refl 11505
law 11575
subst 11511 11503 6807 11574 11576
+ 11485 11496
s 11578
+ 11487 11499
s 11580
= 11581 193
= 1 11507
* 11506 1
* 7765 1
* 6720 1
+ 11585 11586
= 11584 11587
+ 11456 5
* 11589 1
* 11456 1
+ 11591 59
= 11590 11592
all 11593
spec 80 6141 1481
spec 11594 806 11595
spec 11588 11476 11596
refl 11504
law 11598
subst 11583 11504 11578 11597 11599
refl 11579
law 11601
subst 11582 11578 11504 11600 11602
addS 11485 11496
law 11604
subst 11502 11579 11505 11603 11605
subst 11502 11505 11481 11577 11606
+ 11487 193
= 11494 11608
= 1 11499
= 11499 1
* 168 1702
* 362 11475
* 11612 11613
* 449 11467
* 1 11615
= 11616 11492
* 246 11466
= 1 11618
= 11618 1
* 168 5
* 246 11621
* 246 17
* 223 11623
= 11624 234
refl 11622
law 11626
subst 11625 11621 362 1481 11627
+ 11149 5610
+ 9493 11629
+ 5 11630
= 1 11624
= 11624 1
+ 5 9493
* 2141 11634
* 3328 9476
= 11636 1
+ 11634 11629
+ 9476 1
+ 17 10847
= 11639 11640
spec 8772 9493 8773
spec 11641 11629 11642
* 51 11634
* 112 11634
+ 11644 11645
* 51 9476
* 127 9476
+ 11647 11648
= 11649 1
+ 11634 11645
+ 9476 11648
= 11652 11639
= 11648 1
+ 5610 11149
+ 1 5863
= 10819 11656
spec 15 5610 1481
spec 11657 11149 11658
* 112 9493
+ 148 11660
* 127 9472
+ 146 11662
= 11663 1
+ 5610 11660
+ 5863 11662
= 11666 10819
= 11662 1
* 5 662
* 17 2403
= 11670 70
refl 11669
law 11672
subst 11671 662 9472 9870 11673
* 5610 17
* 5863 1
* 17 3204
= 11676 11677
spec 10883 112 10884
spec 11678 17 11679
* 148 17
* 146 112
= 11682 548
refl 11681
law 11684
subst 11683 148 5610 10198 11685
= 1 11682
* 146 1
* 127 70
= 11688 11689
spec 3240 5 3241
spec 11690 17 11691
subst 11687 11681 11660 11692 11685
subst 11668 11681 11675 11686 11693
subst 11668 11675 11669 11680 11694
subst 11668 11669 11149 11674 11695
refl 11665
law 11697
subst 11667 11660 11149 11696 11698
+ 1 11662
= 11663 11700
refl 11661
law 11702
subst 11701 148 5610 10198 11703
subst 11664 11665 11655 11699 11704
* 127 25
+ 146 3204
= 11706 11707
* 225 8
+ 3236 9020
= 11709 11710
all 11711
spec 74 112 1481
spec 11712 5 11713
spec 11708 9493 11714
subst 11654 11661 11655 11705 11715
subst 11654 11655 11629 11659 11716
refl 11651
law 11718
subst 11653 11645 11629 11717 11719
+ 1 11648
= 11649 11721
= 11647 1
* 51 9493
+ 343 11724
+ 2186 10244
= 11726 1
+ 5 11724
+ 17 10244
= 11729 25
spec 56 9493 1481
refl 11728
law 11732
subst 11730 11724 9493 11731 11733
+ 1 10244
= 11726 11735
refl 11725
law 11737
subst 11736 343 5 10258 11738
subst 11727 11728 11634 11734 11739
spec 10265 9493 10266
subst 11723 11725 11634 11740 11741
refl 11646
law 11743
subst 11722 11644 11634 11742 11744
subst 11650 11651 11638 11720 11745
spec 10355 11634 10356
subst 11637 11646 11638 11746 11747
subst 11637 11638 11631 11643 11748
* 2141 11621
* 3328 11623
= 11751 10353
= 11623 1
* 2139 5
* 2141 17
= 11755 1
+ 343 69
+ 2186 662
= 11758 1
+ 5 69
+ 17 662
= 11761 25
refl 11760
law 11763
subst 11762 69 9493 11050 11764
= 11758 11174
refl 11757
law 11767
subst 11766 343 5 10258 11768
subst 11759 11760 11634 11765 11769
= 10335 10338
spec 2230 17 2231
spec 11771 5 11772
subst 11756 11757 11634 11770 11773
= 11623 5377
refl 11621
law 11776
subst 11775 168 2139 2264 11777
subst 11753 11754 11634 11774 11778
refl 11750
law 11780
subst 11752 11621 11634 11779 11781
* 1 11623
= 11624 11783
subst 11784 246 2141 9844 11627
subst 11633 11750 11635 11782 11785
subst 11633 11635 11631 11749 11786
subst 11632 11622 11631 11787 11627
+ 5 5610
* 2139 11789
+ 17 5863
* 2141 11791
= 11792 1
+ 9493 11149
+ 11789 11794
+ 9472 11248
+ 11791 11796
= 11797 1
+ 5610 11794
+ 5 11799
+ 5863 11796
+ 17 11801
= 11802 25
= 11801 1
+ 9493 11655
+ 5863 11248
+ 9472 11806
= 11807 10847
refl 11805
law 11809
subst 11808 11655 11629 11659 11810
+ 5863 10847
+ 9472 10819
= 11812 11813
+ 989 8
+ 989 1
+ 5 11816
= 11815 11817
all 11818
spec 34 5610 1481
spec 11819 9493 11820
spec 11814 11149 11821
subst 11804 11805 11630 11811 11822
refl 11800
law 11824
subst 11803 11799 11630 11823 11825
+ 11791 1
+ 17 10819
= 11827 11828
spec 8772 5610 8773
spec 11829 11794 11830
subst 11798 11800 11631 11826 11831
* 51 11789
* 17 11789
+ 11833 11834
* 51 11791
* 112 11791
+ 11836 11837
= 11838 1
+ 11789 11834
+ 11791 11837
= 11841 11827
= 11837 1
+ 69 11284
* 112 5863
+ 662 11845
= 11846 1
+ 9493 11284
+ 9472 11845
= 11849 10847
= 11845 1
* 9493 112
spec 10921 112 10922
* 662 127
= 11854 3225
refl 11294
law 11856
subst 11855 69 9493 11050 11857
= 1 11854
spec 11192 112 11193
subst 11859 11294 11284 11860 11857
subst 11851 11294 11852 11858 11861
subst 11851 11852 11149 11853 11862
refl 11848
law 11864
subst 11850 11284 11149 11863 11865
+ 1 11845
= 11846 11867
refl 11844
law 11869
subst 11868 69 9493 11050 11870
subst 11847 11848 11794 11866 11871
* 112 25
+ 662 606
= 11873 11874
spec 9683 5 9684
spec 11875 5610 11876
subst 11843 11844 11794 11872 11877
refl 11840
law 11879
subst 11842 11834 11794 11878 11880
+ 1 11837
= 11838 11882
= 11836 1
+ 343 10957
* 51 5863
+ 2186 11886
= 11887 1
+ 5 10957
+ 17 11886
= 11890 25
spec 56 5610 1481
refl 11889
law 11893
subst 11891 10957 5610 11892 11894
+ 1 11886
= 11887 11896
refl 11885
law 11898
subst 11897 343 5 10258 11899
subst 11888 11889 11789 11895 11900
spec 10265 5610 10266
subst 11884 11885 11789 11901 11902
refl 11835
law 11904
subst 11883 11833 11789 11903 11905
subst 11839 11840 11795 11881 11906
spec 11771 11789 11772
subst 11793 11835 11795 11907 11908
subst 11793 11795 11631 11832 11909
* 2139 1702
* 2141 11466
= 11912 10335
= 11466 1
* 2141 5
* 3328 17
= 11916 1
+ 343 148
+ 2186 146
= 11919 1
+ 5 148
+ 17 146
= 11922 25
refl 11921
law 11924
subst 11923 148 5610 10198 11925
+ 1 146
= 11919 11927
refl 11918
law 11929
subst 11928 343 5 10258 11930
subst 11920 11921 11789 11926 11931
spec 10355 5 10356
subst 11917 11918 11789 11932 11933
= 11466 5377
refl 1702
law 11936
subst 11935 246 2141 9844 11937
subst 11914 11915 11789 11934 11938
refl 11911
law 11940
subst 11913 1702 11789 11939 11941
* 1 11466
= 11618 11943
refl 11612
law 11945
subst 11944 168 2139 2264 11946
subst 11620 11911 11790 11942 11947
subst 11620 11790 11631 11910 11948
subst 11620 11631 11622 11788 11949
subst 11620 11622 6140 11628 11950
subst 11619 11612 6140 11951 11946
* 7764 1
= 11953 11492
= 1 11615
= 11615 1
* 362 246
* 11957 6140
* 449 223
* 11959 7764
* 1 7764
= 11960 11961
* 449 1
= 11963 3108
spec 66 362 1481
spec 11964 246 11965
refl 11958
law 11967
subst 11962 11957 6140 11966 11968
= 1 11960
* 11959 1
* 449 234
= 11971 11972
* 501 5
* 11974 1
* 501 59
= 11975 11976
all 11977
spec 86 362 1481
spec 11978 246 11979
spec 11973 6140 11980
subst 11970 11958 11613 11981 11968
subst 11956 11958 11433 11969 11982
refl 11613
law 11984
subst 11955 11613 11433 11983 11985
refl 11434
law 11987
subst 11954 11433 11613 11986 11988
subst 11617 6140 11612 11952 11989
* 11466 1
* 6720 11991
* 11618 11963
= 11992 11993
* 6766 59
* 501 1
* 231 11996
= 11995 11997
all 11998
* 226 17
* 12000 59
* 521 70
= 12001 12002
all 12003
all 12004
spec 668 168 1481
spec 12005 362 12006
spec 11999 1702 12007
spec 11994 11475 12008
subst 11611 11614 11434 11990 12009
refl 11496
law 12011
subst 11610 11496 11434 12010 12012
refl 11490
law 12014
subst 11609 11434 11496 12013 12015
subst 11495 11498 11481 11607 12016
+ 11487 1
= 11488 12018
refl 11486
law 12020
subst 12019 11432 11435 1481 12021
subst 11489 11490 11481 12017 12022
+ 11468 1
* 7765 12024
+ 11487 11585
= 12025 12026
* 11456 8
+ 11457 11591
= 12028 12029
all 12030
spec 74 6141 1481
spec 12031 11476 12032
spec 12027 1 12033
subst 11484 11486 11481 12023 12034
mp 11482 11483 12035
intro 12036
mp 11474 11478 12037
intro 12038
mp 11465 1481 12039
intro 12040
gen 12041
mp 11438 11454 12042
intro 12043
dne 12044
mp 11431 1481 12045
intro 12046
gen 12047
mp 11352 11422 12048
intro 12049
dne 12050
mp 11349 1481 12051
intro 12052
gen 12053
mp 218 1481 12054
intro 12055
dne 12056
intro 12057
intro 12058
intro 12059
intro 12060
gen 12061
gen 12062
gen 12063
gen 12064
mp 710 11339 12065
intro 12066
* 2403 69
= 12068 1
* 112 83
* 112 69
* 127 12071
= 12072 1
* 112 9782
* 146 148
= 1 12075
spec 11690 70 11691
refl 664
law 12078
subst 12076 664 12074 12077 12079
= 12072 3204
= 12071 1
* 17 148
= 1 12083
= 12083 1
= 12083 70
refl 9782
law 12087
subst 12086 70 5377 10907 12088
subst 12085 11282 11145 11303 12089
subst 12084 9782 11145 12090 12088
* 17 64
= 11660 1
* 1 69
= 11669 59
refl 12094
law 12096
subst 12095 69 9493 11050 12097
* 5377 5
spec 10899 5 10900
* 70 5
= 11681 5377
refl 12101
law 12103
subst 12102 70 5377 10907 12104
= 1 11681
spec 10882 5 10912
subst 12106 12101 12092 12107 12104
subst 12093 12101 12099 12105 12108
subst 12093 12099 12094 12100 12109
subst 12093 12094 11145 12098 12110
= 12071 606
refl 83
law 12113
subst 12112 59 64 10875 12114
subst 12082 12092 11145 12111 12115
subst 12082 11145 9782 12091 12116
refl 12070
law 12118
subst 12081 83 9782 12117 12119
subst 12073 12074 664 12080 12120
spec 10178 59 10179
subst 12069 12070 664 12121 12122
gen 12123
gen 12124
gen 12125
gen 12126
mp 669 12067 12127
intro 12128
spec 651 1 1481
mp 597 12130 1481
* 168 1
* 17 1279
s 12133
= 12132 12134
imp 12135 89
all 12136
imp 12137 89
s 59
* 6 12139
= 12140 655
spec 12136 12139 1481
s 64
* 193 12143
* 1 3631
s 12145
= 12144 12146
subst 3206 5 193 1481 3208
* 6 5
s 12149
* 6394 12150
= 12151 1
+ 3631 12145
+ 3631 12153
+ 3631 12154
+ 1 12155
+ 1 12156
+ 1 12157
+ 51 12158
+ 51 12159
* 193 3645
s 12161
* 6 1136
s 12163
= 1 12164
= 12164 1
+ 12159 51
+ 653 654
+ 653 12168
+ 653 12169
+ 5 12170
+ 5 12171
+ 5 12172
+ 51 12173
+ 12174 51
= 12175 1
+ 12158 51
+ 51 12177
+ 12173 51
+ 51 12179
= 12180 415
= 12179 1
+ 51 12157
+ 1 12183
spec 4062 12157 4064
+ 12157 51
+ 1 12186
+ 12172 51
+ 5 12188
= 12189 8
= 12188 1
+ 51 12156
+ 1 12192
spec 4062 12156 4064
+ 12156 51
+ 1 12195
+ 12171 51
+ 5 12197
= 12198 8
= 12197 1
+ 51 12155
+ 1 12201
spec 4062 12155 4064
+ 12155 51
+ 1 12204
+ 12170 51
+ 5 12206
= 12207 8
= 12206 1
+ 51 12154
+ 3631 12210
spec 3942 12154 3943
+ 12154 51
+ 3631 12213
+ 12169 51
+ 653 12215
= 12216 3729
= 12215 1
+ 51 12153
+ 3631 12219
spec 3942 12153 3943
+ 12153 51
+ 3631 12222
+ 12168 51
+ 653 12224
= 12225 3729
= 12224 1
+ 51 12145
+ 3631 12228
spec 3942 12145 3943
+ 12145 51
+ 3631 12231
+ 654 51
+ 653 12233
= 12234 3729
+ 654 1
+ 1 654
= 12236 12237
spec 15 12145 1481
spec 12238 51 12239
refl 12232
law 12241
subst 12235 12231 12228 12240 12242
+ 12168 1
+ 653 12236
= 12244 12245
spec 3806 12145 3807
spec 12246 51 12247
subst 12227 12232 12229 12243 12248
subst 12227 12229 12219 12230 12249
refl 12223
law 12251
subst 12226 12222 12219 12250 12252
+ 12169 1
+ 653 12244
= 12254 12255
spec 3806 12153 3807
spec 12256 51 12257
subst 12218 12223 12220 12253 12258
subst 12218 12220 12210 12221 12259
refl 12214
law 12261
subst 12217 12213 12210 12260 12262
+ 12170 1
+ 653 12254
= 12264 12265
spec 3806 12154 3807
spec 12266 51 12267
subst 12209 12214 12211 12263 12268
subst 12209 12211 12201 12212 12269
refl 12205
law 12271
subst 12208 12204 12201 12270 12272
+ 12171 1
+ 5 12264
= 12274 12275
spec 22 12155 4113
spec 12276 51 12277
subst 12200 12205 12202 12273 12278
subst 12200 12202 12192 12203 12279
refl 12196
law 12281
subst 12199 12195 12192 12280 12282
+ 12172 1
+ 5 12274
= 12284 12285
spec 22 12156 4113
spec 12286 51 12287
subst 12191 12196 12193 12283 12288
subst 12191 12193 12183 12194 12289
refl 12187
law 12291
subst 12190 12186 12183 12290 12292
+ 12173 1
+ 5 12284
= 12294 12295
spec 22 12157 4113
spec 12296 51 12297
subst 12182 12187 12184 12293 12298
subst 12182 12184 12159 12185 12299
refl 12178
law 12301
subst 12181 12177 12159 12300 12302
+ 12174 1
+ 51 12294
= 12304 12305
spec 2171 12158 2172
spec 12306 51 12307
subst 12176 12178 12160 12303 12308
s 12159
= 1 12175
+ 12159 0
s 12312
+ 12174 0
s 12314
= 12315 193
add0 12159
law 12317
refl 12313
law 12319
subst 12316 12312 12159 12318 12320
addS 12159 0
law 12322
subst 12176 12313 12310 12321 12323
refl 12167
law 12325
subst 12311 12167 12310 12324 12326
= 12164 193
= 12163 1
* 415 4168
* 2167 4170
= 12331 1
+ 1 12154
+ 4168 12333
+ 5 12169
+ 4170 12335
= 12336 1
+ 3701 12333
+ 51 12338
+ 3706 12335
+ 51 12340
= 12341 415
= 12340 1
+ 3700 12333
+ 1 12344
+ 3705 12335
+ 5 12346
= 12347 8
= 12346 1
+ 3631 12333
+ 1 12350
+ 653 12335
+ 5 12352
= 12353 8
spec 3731 12154 3738
refl 12351
law 12356
subst 12354 12350 12156 12355 12357
spec 4206 12333 4207
subst 12349 12351 12157 12358 12359
refl 12345
law 12361
subst 12348 12344 12157 12360 12362
spec 4216 12333 4217
subst 12343 12345 12158 12363 12364
refl 12339
law 12366
subst 12342 12338 12158 12365 12367
spec 4226 12333 4227
subst 12337 12339 12159 12368 12369
* 1 4168
+ 4230 12371
* 5 4170
+ 4232 12373
= 12374 1
+ 4168 12371
+ 4170 12373
= 12377 4224
= 12373 1
* 1 3701
+ 52 12380
* 5 3706
+ 4329 12382
= 12383 1
+ 1 12380
+ 5 12382
= 12386 8
= 12382 1
* 1 3700
+ 3631 12389
* 5 3705
+ 653 12391
= 12392 3729
* 5 8
+ 653 59
= 12394 12395
spec 73 1 4339
spec 12396 3631 12397
refl 12390
law 12399
subst 12393 12389 12153 12398 12400
spec 12396 3700 12397
subst 12388 12390 12154 12401 12402
refl 12385
law 12404
subst 12387 12380 12154 12403 12405
+ 1 12382
= 12383 12407
refl 12381
law 12409
subst 12408 52 1 4332 12410
subst 12384 12385 12333 12406 12411
spec 4338 3701 4340
subst 12379 12381 12333 12412 12413
refl 12376
law 12415
subst 12378 12371 12333 12414 12416
+ 1 12373
= 12374 12418
refl 12372
law 12420
subst 12419 4230 4168 4295 12421
subst 12375 12376 12334 12417 12422
spec 2229 4168 4368
subst 12332 12372 12334 12423 12424
subst 12332 12334 12159 12370 12425
* 415 3645
* 2167 1136
= 12428 2227
refl 12427
law 12430
subst 12429 3645 4168 4407 12431
= 12163 4411
refl 12161
law 12434
subst 12433 193 415 4397 12435
subst 12329 12427 12330 12432 12436
subst 12329 12330 12159 12426 12437
refl 12162
law 12439
subst 12328 12161 12159 12438 12440
subst 12166 12310 12167 12327 12441
subst 12166 12167 12160 12309 12442
subst 12165 12162 12160 12443 12440
+ 51 3700
* 2555 12445
+ 51 2167
+ 51 3705
* 12447 12448
= 12449 1
+ 1 12333
+ 51 12451
+ 12445 12452
+ 5 12335
+ 51 12454
+ 12448 12455
= 12456 1
+ 3700 12452
+ 51 12458
+ 3705 12455
+ 51 12460
= 12461 415
= 12460 1
+ 3631 12452
+ 1 12464
+ 653 12455
+ 5 12466
= 12467 8
= 12466 1
+ 3631 12451
+ 51 12470
+ 653 12454
+ 51 12472
= 12473 415
= 12472 1
spec 3731 12333 3738
subst 12475 12351 12157 12358 12476
refl 12471
law 12478
subst 12474 12470 12157 12477 12479
spec 3942 12451 3943
subst 12469 12471 12183 12480 12481
refl 12465
law 12483
subst 12468 12464 12183 12482 12484
spec 4206 12452 4207
subst 12463 12465 12184 12485 12486
subst 12463 12184 12159 12185 12487
refl 12459
law 12489
subst 12462 12458 12159 12488 12490
+ 12448 1
+ 51 4205
= 12492 12493
spec 2171 3700 2172
spec 12494 12452 12495
subst 12457 12459 12160 12491 12496
* 51 12445
* 415 12445
+ 12498 12499
* 51 12448
* 2167 12448
+ 12501 12502
= 12503 1
+ 12445 12499
+ 12448 12502
= 12506 12492
= 12502 1
+ 1 12153
+ 12445 12509
+ 5 12168
+ 12448 12511
= 12512 1
+ 3700 12509
+ 51 12514
+ 3705 12511
+ 51 12516
= 12517 415
= 12516 1
+ 3631 12509
+ 1 12520
+ 653 12511
+ 5 12522
= 12523 8
spec 3731 12153 3738
refl 12521
law 12526
subst 12524 12520 12333 12525 12527
spec 4206 12509 4207
subst 12519 12521 12451 12528 12529
refl 12515
law 12531
subst 12518 12514 12451 12530 12532
spec 12494 12509 12495
subst 12513 12515 12452 12533 12534
* 1 12445
+ 12498 12536
* 5 12448
+ 12501 12538
= 12539 1
+ 12445 12536
+ 12448 12538
= 12542 12492
= 12538 1
+ 52 12389
+ 4329 12391
= 12546 1
+ 1 12389
+ 5 12391
= 12549 8
refl 12548
law 12551
subst 12550 12389 12153 12398 12552
+ 1 12391
= 12546 12554
refl 12545
law 12556
subst 12555 52 1 4332 12557
subst 12547 12548 12509 12553 12558
spec 4338 3700 4340
subst 12544 12545 12509 12559 12560
refl 12541
law 12562
subst 12543 12536 12509 12561 12563
+ 1 12538
= 12539 12565
= 12501 1
+ 2185 4248
+ 2185 4250
= 12569 1
+ 51 4248
+ 51 4250
= 12572 415
refl 12571
law 12574
subst 12573 4248 3700 4273 12575
= 12569 4277
refl 12568
law 12578
subst 12577 2185 51 2200 12579
subst 12570 12571 12445 12576 12580
spec 2207 3700 2213
subst 12567 12568 12445 12581 12582
refl 12537
law 12584
subst 12566 12498 12445 12583 12585
subst 12540 12541 12510 12564 12586
spec 2229 12445 4368
subst 12508 12537 12510 12587 12588
subst 12508 12510 12452 12535 12589
refl 12505
law 12591
subst 12507 12499 12452 12590 12592
+ 1 12502
= 12503 12594
refl 12500
law 12596
subst 12595 12498 12445 12583 12597
subst 12504 12505 12453 12593 12598
* 12447 1
+ 55 2227
= 12600 12601
spec 2230 415 2231
spec 12602 12445 12603
subst 12450 12500 12453 12599 12604
subst 12450 12453 12160 12497 12605
* 193 1
s 12607
* 2555 12608
* 12447 12150
= 12610 12600
= 12150 1
+ 3700 51
+ 3705 51
= 12614 1
+ 1 3920
spec 4062 3631 4064
+ 1 3967
+ 5 3969
= 12619 8
refl 12618
law 12621
subst 12620 3967 3920 3972 12622
spec 4206 51 4207
subst 12615 12618 12616 12623 12624
subst 12615 12616 12445 12617 12625
s 3700
= 1 12614
+ 3700 0
s 12629
+ 3705 0
s 12631
= 12632 193
add0 3700
law 12634
refl 12630
law 12636
subst 12633 12629 3700 12635 12637
addS 3700 0
law 12639
subst 12615 12630 12627 12638 12640
refl 12613
law 12642
subst 12628 12613 12627 12641 12643
= 12150 193
= 12149 1
* 415 1
* 2167 5
= 12648 1
+ 55 3631
+ 343 653
= 12651 3778
refl 12650
law 12653
subst 12652 55 1 3868 12654
spec 2229 1 4368
subst 12649 12650 3700 12655 12656
= 12149 64
refl 12607
law 12659
subst 12658 193 415 4397 12660
subst 12646 12647 3700 12657 12661
refl 12608
law 12663
subst 12645 12607 3700 12662 12664
subst 12612 12627 12613 12644 12665
subst 12612 12613 12445 12626 12666
refl 12609
law 12668
subst 12611 12608 12445 12667 12669
* 1 12150
= 12151 12671
s 193
= 6394 1
+ 415 51
+ 2167 51
= 12676 1
+ 51 1763
+ 51 4378
= 12679 415
refl 12678
law 12681
subst 12680 1763 415 4377 12682
spec 2170 51 4316
subst 12677 12678 2555 12683 12684
s 415
= 1 12676
+ 415 0
s 12688
+ 2167 0
s 12690
= 12691 193
add0 415
law 12693
refl 12689
law 12695
subst 12692 12688 415 12694 12696
addS 415 0
law 12698
subst 12677 12689 12686 12697 12699
refl 12675
law 12701
subst 12687 12675 12686 12700 12702
= 6394 193
refl 12673
law 12705
subst 12704 193 415 4397 12706
subst 12674 12686 12675 12703 12707
subst 12674 12675 2555 12685 12708
* 12673 12608
refl 12710
law 12711
subst 12672 12673 2555 12709 12712
subst 12152 12609 12446 12670 12713
subst 12152 12446 12160 12606 12714
subst 12152 12160 12162 12444 12715
subst 12147 193 5 12148 12716
mp 12141 12142 12717
intro 12718
mp 12138 1481 12719
intro 12720
gen 12721
mp 196 12131 12722
intro 12723
dne 12724
intro 12725
gen 12726
mp 661 12129 12727
intro 12728
spec 198 1 1481
imp 597 5302
spec 189 0 1481
spec 12731 1 12732
mp 597 12733 1481
mp 5301 12734 5331
intro 12735
mp 192 12730 12736
intro 12737
gen 12738
mp 652 12729 12739
intro 12740
= 8 246
imp 12742 89
all 12743
imp 12744 89
imp 12745 636
imp 597 12746
all 12747
imp 12748 640
imp 12749 89
imp 12750 89
imp 597 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 648 12756
all 12757
= 8 0
imp 12759 89
all 12760
imp 12761 89
imp 12762 636
imp 597 12763
all 12764
imp 12765 200
imp 12766 89
imp 12767 89
imp 597 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
ind 648
= 59 168
imp 12775 89
all 12776
imp 12777 89
imp 12762 12778
imp 597 12779
all 12780
imp 102 89
imp 12781 12782
imp 12783 89
imp 12784 89
imp 419 12785
imp 12786 89
spec 12771 193 1481
mp 419 1481 11354
= 415 0
imp 12790 89
all 12791
imp 12792 89
spec 181 0 1481
imp 108 597
imp 593 12795
all 12796
spec 125 51 1481
spec 12797 1 12798
spec 12796 0 12799
mp 597 12800 1481
mp 12762 12801 1481
mp 12793 12794 12802
intro 12803
dne 12804
intro 12805
intro 12806
gen 12807
mp 12781 1481 12808
mp 102 12809 8141
intro 12810
mp 12784 12789 12811
intro 12812
mp 12787 12788 12813
intro 12814
mp 12773 12774 12815
= 8 223
imp 12817 89
all 12818
imp 12819 89
imp 12820 636
imp 597 12821
all 12822
imp 853 89
imp 12823 12824
imp 12825 89
imp 12826 89
imp 597 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
* 5 168
= 415 12833
imp 12834 89
all 12835
imp 12836 89
* 17 246
= 59 12838
imp 12839 89
all 12840
imp 12841 89
imp 12745 12842
imp 597 12843
all 12844
= 113 12833
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12845 12850
imp 12851 89
imp 12852 89
imp 12837 12853
imp 12854 89
spec 12830 4401 1481
= 415 168
imp 12857 89
all 12858
imp 12859 89
spec 604 1 1481
spec 603 6 12861
mp 597 12862 1481
spec 419 5 1481
mp 12860 12863 12864
mp 12837 1481 12865
= 1 168
imp 12867 89
= 70 112
imp 12869 89
all 12870
imp 12871 89
= 70 148
imp 12873 89
all 12874
imp 12875 89
imp 12872 12876
spec 617 1 1481
spec 616 5 12878
spec 12877 168 12879
imp 677 725
imp 597 12881
spec 12882 1 1481
mp 597 12883 1481
spec 619 17 10668
spec 209 168 10666
mp 12745 12886 1481
mp 12868 12887 1481
mp 263 12885 12888
mp 632 12884 12889
mp 636 12880 12890
mp 12842 1481 12891
intro 12892
= 64 12833
spec 12840 5 1481
= 5377 12838
subst 1681 1 168 1481 1759
= 251 2268
spec 66 168 1481
spec 12898 5 12899
subst 12896 168 1 12897 12900
mp 12894 12895 12901
intro 12902
mp 12842 1481 12903
intro 12904
mp 12868 12893 12905
intro 12906
dne 12907
intro 12908
intro 12909
gen 12910
mp 12845 1481 12911
= 8 12833
imp 12913 89
all 12914
imp 12915 89
spec 7288 1 7289
spec 8321 4401 12917
mp 121 12918 1481
spec 627 1 1481
spec 626 6 12920
mp 12860 12921 12864
mp 12916 12919 12922
mp 12849 12912 12923
intro 12924
mp 12852 12866 12925
intro 12926
mp 12855 12856 12927
intro 12928
intro 12929
mp 121 1481 1481
intro 12931
intro 12932
mp 641 1481 12933
intro 12934
dne 12935
mp 121 12930 12936
intro 12937
mp 639 1481 1481
intro 12939
intro 12940
mp 641 1481 12941
intro 12942
dne 12943
mp 639 12938 12944
intro 12945
mp 642 1481 1481
intro 12947
intro 12948
mp 644 1481 12949
intro 12950
dne 12951
mp 642 12946 12952
intro 12953
mp 644 1481 7468
intro 12955
dne 12956
mp 597 12954 12957
intro 12958
mp 645 12959 1481
mp 12832 1481 12960
intro 12961
gen 12962
mp 647 1481 12963
intro 12964
dne 12965
intro 12966
gen 12967
mp 12758 12816 12968
gen 12969
mp 650 12741 12970
intro 12971
= 113 5257
imp 12973 89
all 12974
imp 12975 89
imp 5266 121
imp 12976 12977
spec 8322 4329 8323
spec 12978 59 12979
= 5 4329
imp 6372 121
spec 110 5 1481
spec 12982 4329 12983
= 1 5219
refl 4329
law 12986
subst 12985 4329 5 2919 12987
mp 12981 12984 12988
mp 5223 12980 12989
= 5258 148
imp 12991 89
all 12992
imp 12993 89
imp 597 12994
imp 5286 12995
= 147 3199
imp 12997 89
all 12998
imp 12999 89
imp 108 13000
imp 8372 13001
all 13002
= 3298 112
imp 13004 89
all 13005
imp 13006 89
* 225 17
+ 13008 1
= 13009 148
imp 13010 89
all 13011
imp 13012 89
imp 108 13013
imp 13007 13014
all 13015
all 13016
spec 157 5 1481
spec 13017 5 13018
spec 13003 51 13019
spec 12996 1 13020
mp 5276 13021 7501
mp 597 13022 1481
mp 5280 12990 13023
intro 13024
gen 13025
gen 13026
mp 628 12972 13027
intro 13028
+ 2240 1
= 13030 4378
imp 13031 89
all 13032
imp 13033 89
= 2308 18
imp 13035 89
all 13036
imp 13037 89
imp 13038 8319
all 13039
spec 166 5 1481
spec 13040 1 13041
spec 164 51 13042
= 169 4378
imp 13044 89
all 13045
imp 13046 89
= 13030 168
imp 13048 89
all 13049
imp 13050 89
+ 2245 1
= 13052 246
imp 13053 89
all 13054
imp 13055 89
= 13052 5
imp 13057 89
all 13058
imp 13059 89
imp 5701 13060
imp 13056 13061
+ 3331 1
= 13063 17
imp 13064 89
all 13065
imp 13066 89
= 13063 5
imp 13068 89
all 13069
imp 13070 89
imp 108 13071
imp 13067 13072
all 13073
spec 125 4378 1481
spec 13074 6 13075
spec 13062 1763 13076
= 4378 6
imp 11390 13060
spec 110 4378 1481
spec 13079 6 13080
refl 6
law 13082
subst 12867 6 2167 11403 13083
subst 11390 2167 6 13084 11388
mp 13078 13081 13085
mp 13051 13077 13086
= 7 4378
imp 13088 89
all 13089
imp 13090 89
= 386 168
imp 13092 89
all 13093
imp 13094 89
imp 186 5701
imp 13095 13096
spec 5714 193 5715
spec 13097 1763 13098
mp 173 13099 1481
= 193 1763
imp 4375 186
spec 110 193 1481
spec 13102 1763 13103
subst 4379 1763 415 4377 4395
subst 4375 415 1763 13105 4397
mp 13101 13104 13106
mp 13091 13100 13107
mp 13047 13087 13108
mp 13034 13043 13109
intro 13110
gen 13111
gen 13112
mp 621 13029 13113
intro 13114
= 3204 662
imp 13116 89
all 13117
imp 13118 89
* 112 64
= 13120 69
spec 13117 64 1481
* 127 9493
= 13123 1
* 606 5
* 3199 17
= 13126 5377
refl 13125
law 13128
subst 13127 606 17 1481 13129
= 1 13126
spec 3235 5 3242
subst 13131 13125 13120 13132 13129
subst 13124 13125 69 13130 13133
mp 13121 13122 13134
intro 13135
mp 13119 1481 13136
intro 13137
gen 13138
mp 609 1481 13139
intro 13140
dne 13141
intro 13142
gen 13143
gen 13144
gen 13145
mp 618 13115 13146
intro 13147
+ 2185 1
= 13149 69
imp 13150 89
all 13151
imp 13152 89
= 415 2185
imp 13154 89
all 13155
imp 13156 89
= 13149 5
imp 13158 89
all 13159
imp 13160 89
imp 13161 597
imp 13157 13162
spec 12797 2185 12798
spec 13163 59 13164
= 51 2185
= 51 1
imp 13167 597
spec 110 51 1481
spec 13168 2185 13169
= 1 2185
refl 2185
law 13172
subst 13171 2185 51 2200 13173
mp 13166 13170 13174
mp 13157 13165 13175
= 13149 148
imp 13177 89
all 13178
imp 13179 89
imp 597 13180
imp 787 13181
= 8391 3199
imp 13183 89
all 13184
imp 13185 89
imp 108 13186
imp 673 13187
all 13188
spec 8406 5 8407
spec 13189 51 13190
spec 13182 1 13191
mp 593 13192 1481
mp 597 13193 1481
mp 13153 13176 13194
intro 13195
intro 13196
gen 13197
gen 13198
mp 605 13148 13199
intro 13200
= 224 2977
imp 13202 89
all 13203
imp 13204 89
+ 2982 127
= 17 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 13205 13211
imp 13212 89
imp 13213 89
imp 5362 13214
imp 13215 89
imp 13216 89
imp 357 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 5373 104
imp 13225 13226
all 13227
all 13228
imp 587 13229
all 13230
imp 361 465
all 13232
all 13233
= 224 344
imp 13235 89
all 13236
imp 13237 89
+ 349 127
= 17 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13238 13244
imp 13245 89
imp 13246 89
imp 13234 13247
imp 13248 89
imp 13249 89
imp 357 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13234 399
imp 13259 89
imp 13260 89
imp 357 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 104
imp 13258 13270
all 13271
all 13272
ind 587
imp 2820 411
spec 413 17 1481
spec 13275 1 13276
mp 13269 13277 1481
subst 1681 1 51 13278 1759
spec 13275 5 13276
mp 13258 13280 1481
subst 6372 51 1 13279 13281
intro 13282
intro 13283
gen 13284
gen 13285
mp 13273 13274 13286
imp 3006 1164
all 13288
all 13289
imp 13290 3042
imp 13291 89
imp 13292 89
imp 357 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
= 17 3225
imp 13302 89
imp 13301 13303
imp 13304 89
imp 13305 89
all 13306
= 386 5779
imp 13308 89
all 13309
imp 13310 89
+ 5784 112
= 17 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13311 13317
imp 13318 89
imp 13319 89
imp 5773 13320
imp 13321 89
imp 13322 89
imp 357 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 7320 1451
all 13332
all 13333
= 386 7303
imp 13335 89
all 13336
imp 13337 89
+ 7308 112
= 17 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13338 13344
imp 13345 89
imp 13346 89
imp 13334 13347
imp 13348 89
imp 13349 89
imp 357 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 2963
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13331 13363
imp 448 1451
all 13365
all 13366
imp 13367 485
imp 13368 89
imp 13369 89
imp 357 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 500 3023
all 13379
all 13380
imp 13381 536
imp 13382 89
imp 13383 89
imp 357 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 3056
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13378 13397
all 13398
spec 558 112 1481
spec 13399 17 13400
spec 13364 5 13401
mp 13225 13402 1481
= 17 2961
imp 13404 89
imp 13358 13405
imp 13406 89
imp 13407 89
all 13408
= 224 5779
imp 13410 89
all 13411
imp 13412 89
+ 5784 127
= 17 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13413 13419
imp 13420 89
imp 13421 89
imp 5773 13422
imp 13423 89
imp 13424 89
imp 357 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 5845 89
imp 5892 13434
imp 13435 89
imp 13436 89
imp 357 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 6172 3023
all 13446
all 13447
* 1938 5
s 13449
= 386 13450
imp 13451 89
all 13452
imp 13453 89
* 1 13450
+ 13455 112
= 17 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13454 13461
imp 13462 89
imp 13463 89
imp 13448 13464
imp 13465 89
imp 13466 89
imp 357 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 3056
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13445 13480
spec 3117 112 3118
spec 13481 5 13482
mp 13433 13483 1481
= 112 17
= 8717 1
mp 13404 1481 1481
intro 13487
intro 13488
mp 13406 1481 13489
intro 13490
dne 13491
subst 8686 17 2961 13492 8693
= 8717 3054
= 224 7303
imp 13495 89
all 13496
imp 13497 89
+ 7308 127
= 17 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
imp 13506 89
imp 13334 13507
imp 13508 89
imp 13509 89
imp 357 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
= 2927 13450
imp 13519 89
all 13520
imp 13521 89
+ 13455 225
= 17 13523
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 13522 13528
imp 13529 89
imp 13530 89
imp 13448 13531
imp 13532 89
imp 13533 89
imp 357 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13475 6372
imp 13542 13543
= 169 3007
imp 13545 89
all 13546
imp 13547 89
imp 13548 3093
all 13549
all 13550
* 2006 5
s 13552
= 224 13553
imp 13554 89
all 13555
imp 13556 89
* 1 13553
+ 13558 127
= 17 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13557 13564
imp 13565 89
imp 13566 89
imp 13551 13567
imp 13568 89
imp 13569 89
imp 357 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
= 386 13553
imp 13579 89
all 13580
imp 13581 89
+ 13558 112
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 89
imp 13551 13591
imp 13592 89
imp 13593 89
imp 357 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 104
imp 13578 13603
all 13604
spec 13605 5 1481
spec 13544 1 13606
= 112 1020
imp 13608 89
imp 13518 13609
mp 13518 1481 1481
intro 13611
intro 13612
mp 13610 1481 13613
intro 13614
dne 13615
mp 13518 13607 13616
mp 13358 1481 1481
intro 13618
intro 13619
mp 13406 1481 13620
intro 13621
dne 13622
mp 13358 13617 13623
refl 1020
law 13625
subst 13494 5 1 13624 13626
subst 13486 2961 17 13493 13627
mp 13608 1481 1481
intro 13629
intro 13630
mp 13610 1481 13631
intro 13632
dne 13633
subst 7971 1020 17 13628 13634
mp 13485 1481 13635
intro 13636
gen 13637
mp 13409 13484 13638
intro 13639
dne 13640
mp 37 1481 13641
intro 13642
gen 13643
mp 13307 13403 13644
intro 13645
dne 13646
intro 13647
intro 13648
gen 13649
gen 13650
intro 13651
gen 13652
mp 13231 13287 13653
gen 13654
mp 589 13201 13655
intro 13656
imp 13307 89
= 112 2961
imp 13659 89
imp 13358 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
s 12000
= 7 13666
imp 13667 89
all 13668
imp 13669 89
* 1 13666
+ 13671 5
= 112 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13670 13677
imp 13678 89
imp 13679 89
all 13680
imp 5972 89
all 13682
imp 13683 89
all 13684
spec 442 5 1481
spec 13685 1 13686
spec 440 112 13687
= 127 3054
imp 13689 89
imp 13475 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
spec 13693 1 1481
= 127 350
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 348 13701
imp 13702 89
= 362 285
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 283 13708
imp 13709 89
= 362 1156
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 1155 13715
imp 13716 89
imp 13710 13717
imp 3006 13718
all 13719
all 13720
= 169 3028
imp 13722 89
all 13723
imp 13724 89
+ 3033 17
= 127 13726
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13725 13731
imp 13732 89
imp 13733 89
imp 13721 13734
imp 13735 89
imp 13736 89
imp 13703 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
spec 13356 17 1481
= 342 6039
imp 13744 89
all 13745
imp 13746 89
+ 6044 51
= 112 13748
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13747 13753
imp 13754 89
* 366 127
s 13756
= 504 13757
imp 13758 89
all 13759
imp 13760 89
* 1 13757
+ 13762 502
= 225 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13761 13768
imp 13769 89
imp 963 13770
imp 500 13771
all 13772
all 13773
imp 13774 13680
imp 13775 89
imp 13776 89
imp 13755 13777
imp 13778 89
spec 13740 5 1481
mp 13755 1481 1481
= 386 1938
imp 13782 89
all 13783
imp 13784 89
* 6083 225
s 13786
= 1151 13787
imp 13788 89
all 13789
imp 13790 89
* 1 13787
+ 13792 1149
= 362 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13791 13798
imp 13799 89
imp 6805 13800
imp 13785 13801
* 366 362
s 13803
= 1438 13804
imp 13805 89
all 13806
imp 13807 89
* 1 13804
+ 13809 1436
= 449 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13808 13815
imp 13816 89
imp 820 13817
imp 5849 13818
all 13819
spec 13820 5 1481
spec 13802 1 13821
= 7035 1873
imp 13823 89
all 13824
imp 13825 89
imp 7055 5701
imp 7347 13827
spec 5714 362 5715
spec 13828 444 13829
mp 500 13830 1481
spec 102 362 1481
mp 13826 13831 13832
mp 2971 13822 13833
mp 963 13834 1481
intro 13835
intro 13836
gen 13837
gen 13838
mp 13774 1481 13839
mp 13679 13840 1481
intro 13841
mp 13776 13781 13842
intro 13843
mp 13779 13780 13844
intro 13845
mp 13742 13743 13846
intro 13847
mp 13358 1481 13848
* 2975 17
s 13850
= 365 13851
imp 13852 89
all 13853
imp 13854 89
* 1 13851
+ 13856 363
= 112 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13855 13862
imp 13863 89
= 224 13851
imp 13865 89
all 13866
imp 13867 89
+ 13856 127
= 112 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13868 13874
imp 13875 89
* 5777 112
s 13877
= 2927 13878
imp 13879 89
all 13880
imp 13881 89
* 1 13878
+ 13883 225
= 127 13884
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 13882 13889
imp 13890 89
= 7 13878
imp 13892 89
all 13893
imp 13894 89
+ 13883 5
= 127 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13895 13901
imp 13902 89
imp 13903 7971
imp 13891 13904
* 5830 127
s 13906
= 169 13907
imp 13908 89
all 13909
imp 13910 89
* 1 13907
+ 13912 17
= 225 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13911 13918
imp 13919 89
= 7 13907
imp 13921 89
all 13922
imp 13923 89
+ 13912 5
= 225 13925
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 13924 13930
imp 13931 89
imp 13932 104
imp 13920 13933
all 13934
imp 6805 104
imp 6793 13936
all 13937
all 13938
= 449 314
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 312 13944
imp 13945 89
= 449 326
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 325 13951
imp 13952 89
imp 13953 104
imp 13946 13954
all 13955
all 13956
all 13957
spec 339 17 1481
spec 13958 5 13959
spec 13939 223 13960
spec 13935 112 13961
spec 13905 2961 13962
mp 13876 13963 1481
= 2927 226
imp 13965 89
all 13966
imp 13967 89
= 7301 444
imp 13969 89
all 13970
imp 13971 89
* 444 112
s 13973
= 7 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 5
= 127 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
= 452 13878
imp 13988 89
all 13989
imp 13990 89
+ 13883 450
= 127 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
imp 13987 13999
imp 13972 14000
imp 2971 13771
all 14002
spec 14003 127 1481
spec 14001 1 14004
spec 92 223 1481
mp 13968 14005 14006
mp 13679 14007 1481
mp 13864 13964 14008
mp 13659 13849 14009
intro 14010
mp 13662 13696 14011
intro 14012
mp 13695 1481 14013
intro 14014
gen 14015
mp 13681 13688 14016
intro 14017
dne 14018
intro 14019
mp 484 1481 1481
intro 14021
intro 14022
mp 486 1481 14023
intro 14024
dne 14025
mp 484 14020 14026
intro 14027
mp 468 1481 1481
intro 14029
intro 14030
mp 486 1481 14031
intro 14032
dne 14033
mp 468 14028 14034
intro 14035
mp 487 1481 1481
intro 14037
intro 14038
mp 489 1481 14039
intro 14040
dne 14041
mp 487 14036 14042
intro 14043
mp 489 1481 6695
intro 14045
dne 14046
mp 357 14044 14047
intro 14048
mp 490 14049 1481
mp 13665 1481 14050
intro 14051
gen 14052
mp 492 1481 14053
intro 14054
dne 14055
mp 13658 1481 14056
intro 14057
gen 14058
mp 495 1481 14059
intro 14060
dne 14061
intro 14062
gen 14063
gen 14064
gen 14065
mp 559 13657 14066
intro 14067
imp 301 89
all 14069
+ 764 5
= 14071 17
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 325 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
* 193 5
spec 431 14082 1481
spec 14081 17 14083
imp 333 89
all 14085
imp 14086 89
spec 14085 1 1481
= 14071 225
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 325 14093
imp 14094 89
imp 14095 333
* 690 1
+ 14097 5
= 14098 362
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 5808 14103
imp 14104 89
imp 14105 5817
all 14106
= 294 449
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 283 14112
imp 14113 89
= 449 285
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 283 14119
imp 14120 89
imp 14114 14121
all 14122
all 14123
spec 436 112 1481
spec 14124 17 14125
spec 14107 5 14126
spec 14096 1 14127
mp 301 14128 1481
mp 292 14088 14129
intro 14130
mp 14087 1481 14131
intro 14132
gen 14133
mp 14070 14084 14134
intro 14135
dne 14136
gen 14137
gen 14138
gen 14139
mp 443 14068 14140
intro 14141
mp 283 1481 1481
intro 14143
intro 14144
mp 300 1481 14145
intro 14146
dne 14147
mp 283 1481 14148
mp 298 1481 1481
intro 14150
intro 14151
mp 300 1481 14152
intro 14153
dne 14154
spec 316 1 1481
= 225 1
+ 8256 17
= 14158 42
= 764 313
spec 66 279 1481
spec 14160 1 14161
refl 294
law 14163
subst 14159 293 284 14162 14164
= 1 14158
subst 14166 294 127 1481 14164
subst 14157 294 285 14165 14167
mp 286 14156 14168
intro 14169
mp 318 1481 14170
intro 14171
gen 14172
mp 297 14155 14173
intro 14174
dne 14175
mp 289 14149 14176
intro 14177
intro 14178
gen 14179
gen 14180
gen 14181
gen 14182
mp 437 14142 14183
intro 14184
= 264 168
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 263 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 430 14195
all 14196
= 7 168
imp 14198 89
all 14199
imp 14200 89
+ 12132 5
= 14202 0
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
ind 430
+ 58 0
= 14214 0
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 419 14219
imp 14220 89
spec 14210 0 1481
* 193 0
+ 14223 0
= 14224 0
spec 14216 0 1481
* 6 0
+ 14227 0
= 14228 1
mul0 193
law 14230
add0 14223
law 14232
subst 14229 14223 0 14231 14233
mp 14225 14226 14234
intro 14235
mp 14218 12789 14236
intro 14237
mp 14221 14222 14238
intro 14239
mp 14212 14213 14240
+ 234 5
= 14242 246
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 10457 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
mp 424 1481 1481
intro 14253
intro 14254
mp 426 1481 14255
intro 14256
dne 14257
+ 11539 5
= 14259 223
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 10544 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
= 6 246
imp 14270 89
= 6078 223
imp 14272 89
all 14273
imp 14274 89
+ 234 168
= 14276 246
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 14275 14281
imp 14282 89
spec 14267 6 1481
imp 11387 89
= 6084 5
imp 14286 89
all 14287
imp 14288 89
imp 14285 14289
imp 5701 14290
spec 210 6 1481
spec 14291 246 14292
mp 7507 14293 1481
mp 14271 14294 1481
mp 14275 1481 14295
+ 251 6
= 14297 168
spec 14278 1 1481
+ 231 168
= 14300 1
s 264
+ 231 17
s 14303
= 14304 193
refl 14302
law 14306
subst 14305 264 17 1481 14307
addS 251 5
law 14309
subst 14301 14302 168 14308 14310
mp 14298 14299 14311
intro 14312
mp 14280 14296 14313
intro 14314
mp 14283 14284 14315
intro 14316
mp 14269 1481 14317
intro 14318
+ 234 0
= 14320 246
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 8380 14325
imp 14326 89
spec 14267 0 1481
spec 419 112 1481
mp 8380 1481 14329
* 246 193
+ 14331 0
= 14332 168
spec 14322 193 1481
* 223 6
+ 14335 0
= 14336 1
+ 251 246
+ 231 223
= 14339 1
+ 64 1
+ 64 168
= 14341 14342
= 1 223
subst 12867 6 246 1481 13083
refl 246
law 14346
subst 14344 246 6 14345 14347
+ 58 6
refl 14349
law 14350
subst 14343 6 246 14348 14351
subst 14340 14297 168 14311 14352
mulS 246 1
law 14354
add0 14331
law 14356
subst 14337 14331 14338 14355 14357
subst 14337 14338 168 14353 14358
mp 14333 14334 14359
intro 14360
mp 14324 14330 14361
intro 14362
mp 14327 14328 14363
intro 14364
mp 14269 1481 14365
intro 14366
mp 14271 14319 14367
intro 14368
dne 14369
mp 14269 1481 14370
intro 14371
gen 14372
mp 423 14258 14373
intro 14374
dne 14375
intro 14376
mp 263 1481 1481
intro 14378
intro 14379
mp 426 1481 14380
intro 14381
dne 14382
mp 263 14377 14383
mp 14252 1481 14384
intro 14385
gen 14386
mp 429 1481 14387
intro 14388
dne 14389
intro 14390
gen 14391
mp 14197 14241 14392
gen 14393
mp 432 14185 14394
intro 14395
imp 97 419
spec 175 0 1481
spec 14397 1 14398
mp 97 14399 5307
gen 14400
mp 420 14396 14401
intro 14402
= 5 51
= 17 51
= 224 6039
imp 14406 89
all 14407
imp 14408 89
+ 6044 127
= 112 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
= 112 1
imp 6052 14418
imp 14417 14419
= 169 6002
imp 14421 89
all 14422
imp 14423 89
+ 6007 17
= 127 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 14424 14430
imp 14431 89
= 7 6002
imp 14433 89
all 14434
imp 14435 89
+ 6007 5
= 127 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14436 14442
imp 14443 89
imp 14444 104
imp 14432 14445
all 14446
= 362 314
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 312 14452
imp 14453 89
= 362 326
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 325 14459
imp 14460 89
imp 14461 104
imp 14454 14462
all 14463
all 14464
all 14465
spec 339 5 1481
spec 14466 1 14467
spec 337 0 14468
spec 14447 17 14469
spec 14420 51 14470
mp 398 14471 1481
mp 357 14472 1481
intro 14473
mp 398 1481 1481
intro 14475
intro 14476
mp 400 1481 14477
intro 14478
dne 14479
mp 398 14474 14480
intro 14481
mp 385 1481 1481
intro 14483
intro 14484
mp 400 1481 14485
intro 14486
dne 14487
mp 385 14482 14488
intro 14489
mp 401 1481 1481
intro 14491
intro 14492
mp 403 1481 14493
intro 14494
dne 14495
mp 401 14490 14496
intro 14497
mp 403 1481 6695
intro 14499
dne 14500
mp 357 14498 14501
intro 14502
mp 404 14503 1481
mp 14405 1481 14504
intro 14505
gen 14506
mp 406 1481 14507
intro 14508
dne 14509
mp 14404 1481 14510
intro 14511
gen 14512
mp 409 1481 14513
intro 14514
dne 14515
intro 14516
gen 14517
gen 14518
mp 414 14403 14519
intro 14520
+ 764 17
= 14522 225
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 312 14527
imp 14528 89
+ 8433 112
= 14530 362
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 8237 14535
imp 14536 89
= 7 7580
imp 14538 89
all 14539
imp 14540 89
+ 8433 5
= 14542 362
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14541 14547
imp 14548 89
imp 14549 6372
imp 14537 14550
+ 8445 17
= 14552 449
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 7619 14557
imp 14558 89
= 7 7615
imp 14560 89
all 14561
imp 14562 89
+ 8445 5
= 14564 449
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
imp 14571 104
imp 14559 14572
all 14573
= 252 501
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 250 14579
imp 14580 89
= 264 501
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 263 14586
imp 14587 89
imp 14588 104
imp 14581 14589
all 14590
all 14591
spec 276 127 1481
spec 14592 278 14593
spec 14574 5 14594
spec 14551 1 14595
+ 7585 5
= 362 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14541 14602
imp 14603 89
imp 14604 14549
+ 8467 5
= 14606 449
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 811 14611
imp 14612 89
imp 820 14613
all 14614
= 501 285
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 283 14620
imp 14621 89
= 294 501
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 283 14627
imp 14628 89
imp 14622 14629
all 14630
all 14631
spec 305 127 1481
spec 14632 112 14633
spec 14615 17 14634
spec 14605 5 14635
mp 321 14636 1481
mp 14529 14596 14637
spec 14605 1 14635
mp 333 14639 1481
mp 14095 14638 14640
intro 14641
intro 14642
gen 14643
gen 14644
gen 14645
gen 14646
gen 14647
mp 340 14521 14648
intro 14649
mp 291 1481 14145
intro 14651
dne 14652
mp 283 1481 14653
spec 14524 1 1481
= 14158 1
subst 14656 285 127 8174 14165
mp 295 14655 14657
intro 14658
mp 14526 1481 14659
intro 14660
gen 14661
mp 288 8164 14662
intro 14663
dne 14664
mp 298 14654 14665
intro 14666
intro 14667
gen 14668
gen 14669
gen 14670
gen 14671
mp 306 14650 14672
intro 14673
imp 236 89
all 14675
= 232 14303
= 8818 2241
= 127 112
imp 14678 14679
= 3299 13
= 225 5
imp 14681 14682
all 14683
spec 46 112 1481
spec 14684 17 14685
spec 14680 231 14686
+ 12000 127
= 14688 1
= 362 1
+ 11539 112
+ 12000 112
= 14691 14692
imp 632 6372
imp 121 14694
spec 214 5 1481
spec 14695 1 14696
= 386 226
imp 14698 89
all 14699
imp 14700 89
= 224 444
imp 14702 89
all 14703
imp 14704 89
+ 521 112
= 14706 362
+ 11539 127
= 14708 362
imp 14709 204
imp 14707 14710
imp 14705 14711
= 2927 1873
imp 14713 89
all 14714
imp 14715 89
+ 3027 127
= 14717 449
* 444 1
+ 14719 225
= 14720 449
imp 14721 204
imp 14718 14722
imp 14716 14723
all 14724
= 7301 1938
imp 14726 89
all 14727
imp 14728 89
+ 7302 225
= 14730 501
* 1873 1
+ 14732 17
= 14733 501
imp 14734 204
imp 14731 14735
imp 14729 14736
all 14737
all 14738
= 224 2006
imp 14740 89
all 14741
imp 14742 89
+ 13449 112
= 14744 939
* 1938 1
+ 14746 17
= 14747 939
imp 14748 204
imp 14745 14749
imp 14743 14750
all 14751
all 14752
all 14753
= 232 1435
= 235 1435
imp 14756 204
imp 14755 14757
imp 230 14758
all 14759
all 14760
all 14761
all 14762
spec 244 225 1481
spec 14763 127 14764
spec 14754 17 14765
spec 14739 112 14766
spec 14725 1 14767
spec 14712 5 14768
mp 14701 14769 1481
mp 236 14770 1481
mp 233 14771 1481
mp 108 14697 14772
= 2927 444
imp 14774 89
all 14775
imp 14776 89
= 14688 362
= 14691 362
imp 14779 632
imp 14778 14780
imp 14777 14781
= 7301 1873
imp 14783 89
all 14784
imp 14785 89
+ 3027 225
= 14787 449
+ 14719 127
= 14789 449
imp 14790 204
imp 14788 14791
imp 14786 14792
all 14793
= 6442 1938
imp 14795 89
all 14796
imp 14797 89
+ 7302 362
= 14799 501
imp 14800 14735
imp 14798 14801
all 14802
all 14803
spec 14754 112 14765
spec 14804 17 14805
spec 14794 5 14806
spec 14782 1 14807
mp 230 14808 1481
mp 233 14809 1481
mp 236 14810 1481
mp 204 14773 14811
subst 3206 5 1 14812 3208
subst 1681 1 5 14813 1759
refl 14303
law 14815
subst 14693 5 1 14814 14816
= 1 14706
refl 235
law 14819
subst 14818 235 225 1481 14820
subst 14690 235 14303 14817 14821
subst 14689 225 14303 14822 1481
mp 14677 14687 14823
mp 13485 1481 14824
intro 14825
gen 14826
mp 14676 1481 14827
intro 14828
dne 14829
mp 37 1481 14830
intro 14831
gen 14832
mp 255 1481 14833
intro 14834
dne 14835
intro 14836
mp 268 1481 1481
intro 14838
intro 14839
mp 270 1481 14840
intro 14841
dne 14842
mp 268 14837 14843
intro 14844
mp 270 1481 14380
intro 14846
dne 14847
mp 263 14845 14848
intro 14849
mp 271 14850 1481
intro 14851
mp 256 1481 1481
intro 14853
intro 14854
mp 258 1481 14855
intro 14856
dne 14857
mp 256 14852 14858
intro 14859
mp 250 1481 1481
intro 14861
intro 14862
mp 258 1481 14863
intro 14864
dne 14865
mp 250 14860 14866
intro 14867
mp 259 14868 1481
intro 14869
intro 14870
gen 14871
gen 14872
gen 14873
gen 14874
mp 277 14674 14875
intro 14876
s 14688
+ 14878 1
= 14879 14688
imp 14880 89
all 14881
imp 14882 89
spec 181 232 1481
+ 14706 1
= 14885 14688
imp 14886 89
all 14887
imp 14888 89
= 14879 14706
imp 14890 89
all 14891
imp 14892 89
+ 13973 225
s 14894
+ 14895 1
* 444 17
+ 14897 127
= 14896 14898
imp 14899 89
all 14900
imp 14901 89
+ 14898 1
= 14903 5
imp 14904 89
all 14905
imp 14906 89
= 14896 5
imp 14908 89
all 14909
imp 14910 89
imp 14907 14911
imp 14902 14912
* 1873 127
+ 14914 362
s 14915
+ 14916 1
= 14917 17
imp 14918 89
all 14919
imp 14920 89
= 14917 5
imp 14922 89
all 14923
imp 14924 89
imp 108 14925
imp 14921 14926
all 14927
s 232
spec 125 14929 1481
spec 14928 235 14930
spec 14913 232 14931
+ 12000 226
+ 14933 1
= 14934 14706
imp 14935 89
all 14936
imp 14937 89
= 14879 14933
imp 14939 89
all 14940
imp 14941 89
+ 13973 444
= 14896 14943
imp 14944 89
all 14945
imp 14946 89
+ 14943 1
= 14948 5
imp 14949 89
all 14950
imp 14951 89
imp 14952 14911
imp 14947 14953
spec 14928 14339 14930
spec 14954 235 14955
+ 12000 223
+ 14957 1
= 14958 14933
imp 14959 89
all 14960
imp 14961 89
= 14879 14957
imp 14963 89
all 14964
imp 14965 89
+ 13973 226
= 14896 14967
imp 14968 89
all 14969
imp 14970 89
+ 14967 1
= 14972 5
imp 14973 89
all 14974
imp 14975 89
imp 14976 14911
imp 14971 14977
+ 231 246
spec 14928 14979 14930
spec 14978 14339 14980
= 14929 14979
= 14878 1
imp 14983 14911
spec 110 14929 1481
spec 14984 14979 14985
= 1 14957
addS 231 112
law 14988
refl 14979
law 14990
subst 14987 14979 14929 14989 14991
mp 14982 14986 14992
mp 14966 14981 14993
+ 12000 1
= 14995 12000
imp 14996 89
all 14997
imp 14998 89
+ 13973 1
= 15000 13973
imp 15001 89
all 15002
imp 15003 89
= 2927 5
imp 15005 89
all 15006
imp 15007 89
+ 13973 5
= 14972 15009
imp 15010 89
all 15011
imp 15012 89
imp 15008 15013
imp 15004 15014
+ 14914 1
= 15016 14914
imp 15017 89
all 15018
imp 15019 89
+ 14914 17
+ 15021 1
+ 14914 5
= 15022 15023
imp 15024 89
all 15025
imp 15026 89
imp 108 15027
imp 15020 15028
all 15029
+ 6556 1
= 15031 112
imp 15032 89
all 15033
imp 15034 89
+ 6556 17
+ 15036 1
= 15037 135
imp 15038 89
all 15039
imp 15040 89
imp 108 15041
imp 15035 15042
all 15043
all 15044
spec 144 231 1481
spec 15045 231 15046
spec 15030 246 15047
spec 15015 223 15048
spec 92 231 1481
mp 14999 15049 15050
mp 230 15051 1481
mp 14962 14994 15052
mp 14942 14956 15053
+ 521 1
= 15055 14706
imp 15056 89
all 15057
imp 15058 89
= 14934 521
imp 15060 89
all 15061
imp 15062 89
= 14948 14897
imp 15064 89
all 15065
imp 15066 89
+ 14897 1
= 15068 5
imp 15069 89
all 15070
imp 15071 89
imp 15072 14952
imp 15067 15073
+ 14914 1873
+ 15075 1
= 15076 17
imp 15077 89
all 15078
imp 15079 89
= 15076 5
imp 15081 89
all 15082
imp 15083 89
imp 108 15084
imp 15080 15085
all 15086
spec 125 14339 1481
spec 15087 234 15088
spec 15074 235 15089
* 226 168
+ 15091 1
= 15092 521
imp 15093 89
all 15094
imp 15095 89
= 14934 15091
imp 15097 89
all 15098
imp 15099 89
* 444 246
= 14948 15101
imp 15102 89
all 15103
imp 15104 89
+ 15101 1
= 15106 5
imp 15107 89
all 15108
imp 15109 89
imp 15110 14952
imp 15105 15111
spec 15087 14335 15088
spec 15112 234 15113
= 14339 14335
= 14933 1
imp 15116 14952
spec 110 14339 1481
spec 15117 14335 15118
= 1 15091
mulS 223 5
law 15121
refl 14335
law 15123
subst 15120 14335 14339 15122 15124
mp 15115 15119 15125
mp 15100 15114 15126
= 15106 3027
imp 15128 89
all 15129
imp 15130 89
imp 5701 15131
imp 13972 15132
= 6442 1873
imp 15134 89
all 15135
imp 15136 89
* 1873 17
+ 15138 1
= 15139 7302
imp 15140 89
all 15141
imp 15142 89
imp 108 15143
imp 15137 15144
all 15145
= 6455 112
imp 15147 89
all 15148
imp 15149 89
* 1938 17
+ 15151 1
= 15152 148
imp 15153 89
all 15154
imp 15155 89
imp 108 15156
imp 15150 15157
all 15158
all 15159
spec 157 223 1481
spec 15160 223 15161
spec 15146 6 15162
spec 15133 1 15163
mp 13968 15164 14006
mp 186 15165 1481
mp 15096 15127 15166
mp 15063 15090 15167
= 235 235
spec 15057 17 1481
mp 15169 15170 14820
intro 15171
mp 15059 15168 15172
mp 14938 15054 15173
mp 14893 14932 15174
= 235 232
= 14706 1
imp 15177 14907
spec 110 235 1481
spec 15178 232 15179
= 1 14688
refl 232
law 15182
subst 15181 232 225 1481 15183
subst 15177 225 232 15184 1481
mp 15176 15180 15185
mp 14889 15175 15186
mp 14883 14884 15187
intro 15188
imp 204 89
spec 221 1 1481
spec 220 5 15191
mp 15190 15192 1481
mp 186 15189 15193
intro 15194
dne 15195
intro 15196
intro 15197
intro 15198
gen 15199
gen 15200
gen 15201
gen 15202
gen 15203
gen 15204
mp 245 14877 15205
intro 15206
imp 1681 89
spec 209 5 10666
imp 640 632
spec 206 5 1481
spec 15210 1 15211
mp 200 15212 1481
mp 204 15209 15213
spec 12982 1 12983
subst 1681 1 5 1481 1759
mp 104 15215 15216
mp 108 1481 15217
intro 15218
mp 15208 15214 15219
intro 15220
gen 15221
gen 15222
mp 222 15207 15223
intro 15224
spec 5714 1 5715
spec 10434 5 15226
spec 6375 1 6376
mp 108 15228 1481
mp 187 15229 1481
mp 186 15227 15230
mp 204 15231 1481
mp 5688 5689 15232
intro 15233
dne 15234
intro 15235
intro 15236
gen 15237
gen 15238
mp 215 15225 15239
intro 15240
mp 192 12730 1481
= 224 112
imp 15243 89
all 15244
imp 15245 89
spec 15244 1 1481
+ 223 5
= 15248 1
= 1 133
refl 135
law 15251
subst 15250 135 17 1481 15252
subst 8686 17 135 15253 8693
= 15248 128
+ 51 2241
+ 112 193
+ 127 6
= 1 15258
= 15258 1
+ 127 2167
= 15261 1
+ 51 2307
= 15263 415
spec 9247 1 9248
refl 2153
law 15266
subst 15264 113 2241 15265 15267
+ 127 415
+ 51 128
= 15269 15270
spec 9259 51 9260
spec 15271 1 15272
subst 15262 2153 15256 15268 15273
= 15258 128
refl 15257
law 15276
subst 15275 193 415 4397 15277
subst 15260 2152 15256 15274 15278
subst 15259 15257 15256 15279 15277
+ 3328 5
= 15281 1
+ 3328 1
= 15283 15270
spec 2171 112 2172
spec 15284 1 15285
subst 15282 2153 15256 15268 15286
= 15248 13
refl 386
law 15289
subst 15288 246 2141 9844 15290
subst 15249 2165 15256 15287 15291
subst 15249 15256 15257 15280 15292
subst 15255 193 5 12148 15293
subst 15249 135 17 15254 15294
mp 10429 15247 15295
intro 15296
mp 15246 1481 15297
intro 15298
gen 15299
mp 196 15242 15300
intro 15301
dne 15302
mp 10432 1481 15303
intro 15304
= 112 113
subst 15306 0 1 5331 2955
subst 14418 25 5 1481 15307
mp 37 1481 15308
intro 15309
dne 15310
mp 10432 1481 15311
intro 15312
mp 192 15305 15313
intro 15314
dne 15315
mp 10432 1481 15316
intro 15317
gen 15318
mp 107 1481 15319
intro 15320
dne 15321
intro 15322
intro 15323
gen 15324
gen 15325
mp 211 15241 15326
intro 15327
imp 186 89
= 8 168
imp 15330 89
all 15331
imp 15332 89
imp 15329 15333
all 15334
imp 206 15335
all 15336
imp 97 89
imp 15338 12762
all 15339
ind 206
mp 97 1481 5307
intro 15342
dne 15343
intro 15344
gen 15345
mp 15340 15341 15346
= 25 246
imp 15348 89
all 15349
imp 15350 89
spec 175 1 1481
spec 174 17 15352
imp 12824 677
spec 15354 1 1481
= 224 6
imp 15356 89
all 15357
imp 15358 89
imp 853 15359
spec 175 17 1481
spec 15360 1 15361
mp 121 15362 1481
subst 5711 193 5 12148 15363
mp 10432 1481 15364
intro 15365
mp 640 15355 15366
mp 632 15353 15367
subst 12820 193 5 12148 15368
mp 15351 1481 15369
intro 15370
gen 15371
mp 196 15242 15372
intro 15373
dne 15374
mp 15333 1481 15375
intro 15376
spec 97 6 1481
subst 12745 0 1 5331 15378
mp 15333 1481 15379
intro 15380
mp 192 15377 15381
intro 15382
dne 15383
intro 15384
gen 15385
intro 15386
gen 15387
mp 15337 15347 15388
mp 207 15328 15389
intro 15390
= 193 0
imp 15392 89
= 6 193
imp 15394 89
all 15395
imp 15396 89
imp 15393 15397
imp 198 15398
all 15399
= 0 0
imp 15401 89
= 0 193
imp 15403 89
all 15404
imp 15405 89
imp 15402 15406
ind 198
mp 15401 1481 5310
intro 15409
dne 15410
intro 15411
mp 15407 15408 15412
= 193 193
spec 15395 1 1481
refl 193
law 15416
mp 15414 15415 15417
intro 15418
intro 15419
intro 15420
gen 15421
mp 15400 15413 15422
mp 199 15391 15423
intro 15424
mp 186 15227 1481
spec 109 5 5235
subst 3206 5 1 1481 3208
mp 1681 15427 15428
mp 204 15426 15429
mp 5688 5689 15430
intro 15431
intro 15432
gen 15433
gen 15434
mp 190 15425 15435
intro 15436
nz 1
law 15438
+ 5 193
= 15440 4383
+ 1 6
= 15442 4381
= 6 0
imp 15443 15444
+ 1 168
= 15446 13
= 168 5
imp 15447 15448
all 15449
spec 46 193 1481
spec 15450 0 15451
spec 15445 5 15452
+ 17 6
= 15454 1
= 1 2248
refl 4383
law 15457
subst 15456 4383 5 11393 15458
subst 11372 5 4383 15459 1481
+ 17 2167
= 15461 1
+ 17 415
= 15463 11381
spec 9101 51 9102
spec 15464 1 15465
subst 15462 2169 11369 11379 15466
= 15454 25
refl 15440
law 15469
subst 15468 193 415 4397 15470
subst 15455 4061 11369 15467 15471
subst 15455 11369 7 11408 15472
subst 15455 7 4383 15460 15473
mp 15441 15453 15474
mp 15392 15439 15475
mp 89 1481 15476
intro 15477
gen 15478
mp 179 1481 15479
intro 15480
dne 15481
intro 15482
gen 15483
mp 182 15437 15484
intro 15485
spec 13093 1 1481
+ 246 5
= 15488 193
= 1 135
refl 25
law 15491
subst 15490 25 5 1481 15492
subst 3206 5 25 15493 3208
= 15488 1
+ 51 42
s 25
s 135
= 1 15498
= 15498 1
+ 42 51
+ 5 112
+ 15502 51
= 15503 1
+ 1 2139
spec 4062 17 4064
+ 1 2240
+ 5 2245
= 15508 8
refl 15507
law 15510
subst 15509 2240 2139 2244 15511
+ 15502 1
= 15513 9099
spec 22 17 4113
spec 15514 51 15515
subst 15504 15507 15505 15512 15516
subst 15504 15505 15496 15506 15517
s 42
= 1 15503
+ 42 0
s 15521
+ 15502 0
s 15523
= 15524 193
add0 42
law 15526
refl 15522
law 15528
subst 15525 15521 42 15527 15529
addS 42 0
law 15531
subst 15504 15522 15519 15530 15532
refl 15501
law 15534
subst 15520 15501 15519 15533 15535
= 15498 193
spec 2242 1 2243
refl 15497
law 15539
subst 15537 25 42 15538 15540
subst 15500 15519 15501 15536 15541
subst 15500 15501 15496 15518 15542
subst 15499 15497 15496 15543 15540
+ 2141 5
= 15545 1
+ 51 135
= 15547 415
refl 11381
law 15549
subst 15548 25 42 15538 15550
spec 2166 1 2173
subst 15546 11381 15496 15551 15552
= 15488 13
refl 169
law 15555
subst 15554 168 2139 2264 15556
subst 15495 11380 15496 15553 15557
subst 15495 15496 15497 15544 15558
subst 15489 25 5 15494 15559
mp 170 15487 15560
intro 15561
mp 13095 1481 15562
intro 15563
gen 15564
mp 107 1481 15565
intro 15566
dne 15567
intro 15568
gen 15569
gen 15570
mp 176 15486 15571
intro 15572
spec 130 1 1481
+ 113 5
= 15575 18
= 2308 113
= 2307 112
imp 15577 15578
= 6961 8
= 6960 5
imp 15580 15581
all 15582
spec 40 113 1481
spec 15583 17 15584
spec 15579 5 15585
+ 2307 17
= 15587 1
+ 1 15502
+ 133 5
= 1 15590
= 15590 1
+ 3287 5
= 15593 1
+ 5 2241
spec 32 112 9117
+ 17 2307
= 15597 25
refl 9099
law 15599
subst 15598 113 2241 15265 15600
+ 3287 1
+ 17 128
= 15602 15603
spec 8772 112 8773
spec 15604 1 15605
subst 15594 9099 15595 15601 15606
subst 15594 15595 15589 15596 15607
= 15590 13
spec 9247 5 9248
refl 159
law 15611
subst 15609 135 15502 15610 15612
subst 15592 15513 15589 15608 15613
subst 15591 159 15589 15614 15612
+ 2241 5
+ 5 127
+ 15617 17
= 15618 1
+ 1 135
+ 5 133
= 15621 8
refl 15620
law 15623
subst 15622 135 15502 15610 15624
+ 15617 1
= 15626 2156
spec 22 112 4113
spec 15627 5 15628
subst 15619 15620 15589 15625 15629
= 15587 42
refl 15575
law 15632
subst 15631 113 2241 15265 15633
subst 15588 15616 15589 15630 15634
subst 15588 15589 159 15615 15635
subst 15588 159 18 1481 15636
mp 15576 15586 15637
mp 114 15574 15638
intro 15639
mp 132 1481 15640
intro 15641
gen 15642
mp 162 1481 15643
intro 15644
dne 15645
intro 15646
gen 15647
gen 15648
gen 15649
mp 167 15573 15650
intro 15651
+ 1187 1
= 15653 146
imp 15654 89
all 15655
imp 15656 89
+ 3130 1
= 15658 1187
imp 15659 89
all 15660
imp 15661 89
+ 5610 3204
+ 1187 15663
= 15664 146
spec 15660 15663 1481
+ 5863 64
+ 3130 15667
= 15668 548
= 1 8655
refl 769
law 15671
subst 15670 769 127 1481 15672
subst 8171 127 769 15673 8173
* 8655 5
+ 5863 15675
+ 3130 15676
* 8655 1
= 15677 15678
= 1 2307
refl 113
law 15681
subst 15680 113 17 1481 15682
subst 8686 17 113 15683 8693
= 15677 1
+ 5610 989
+ 2961 15686
+ 64 15687
* 769 113
* 8655 2307
= 1 15690
= 15690 1
+ 5 225
* 15693 2241
+ 17 362
* 15695 15617
= 15696 1
+ 64 5610
+ 2961 989
+ 15698 15699
+ 9493 5863
+ 363 5740
+ 15701 15702
= 15703 1
+ 5610 15699
+ 64 15705
+ 5863 15702
+ 9493 15707
= 15708 9509
+ 5863 8742
+ 363 10819
= 15710 15711
spec 11819 2961 11820
spec 15712 989 15713
refl 15706
law 15715
subst 15709 15705 15687 15714 15716
+ 15701 1
+ 9493 10819
= 15718 15719
spec 9618 5610 9619
spec 15720 15699 15721
subst 15704 15706 15688 15717 15722
* 5 2241
* 225 2241
+ 15724 15725
* 17 15617
* 362 15617
+ 15727 15728
= 15729 1
+ 15698 15725
+ 15701 15728
= 15732 15718
= 15728 1
+ 9020 1187
+ 9324 3130
= 15736 1
+ 2961 1187
+ 363 3130
= 15739 8742
spec 9331 112 9332
refl 15738
law 15742
subst 15740 1187 989 15741 15743
+ 1 3130
= 15736 15745
refl 15735
law 15747
subst 15746 9020 2961 9333 15748
subst 15737 15738 15699 15744 15749
* 362 8
+ 9324 9330
= 15751 15752
* 449 8
* 449 5
+ 15755 11963
= 15754 15756
all 15757
spec 74 225 1481
spec 15758 1 15759
spec 15753 112 15760
subst 15734 15735 15699 15750 15761
refl 15731
law 15763
subst 15733 15725 15699 15762 15764
+ 1 15728
= 15729 15766
= 15727 1
+ 59 5610
+ 69 5863
= 15770 11656
refl 15769
law 15772
subst 15771 59 64 10875 15773
spec 8881 1 8882
spec 72 112 15775
subst 15768 15769 15698 15774 15776
refl 15726
law 15778
subst 15767 15724 15698 15777 15779
subst 15730 15731 15700 15765 15780
* 15695 1
+ 70 9330
= 15782 15783
* 135 1
+ 606 59
= 15785 15786
all 15787
spec 80 5 1481
spec 15788 225 15789
spec 15784 2241 15790
subst 15697 15726 15700 15781 15791
subst 15697 15700 15688 15723 15792
* 15693 113
* 15695 2307
= 15795 15782
refl 15794
law 15797
subst 15796 113 2241 15265 15798
* 1 2307
= 15690 15800
spec 8967 5 8968
refl 15689
law 15803
subst 15801 769 15693 15802 15804
subst 15692 15794 15694 15799 15805
subst 15692 15694 15688 15793 15806
subst 15691 15689 15688 15807 15804
+ 2961 5610
+ 64 15809
+ 989 15810
+ 363 5863
+ 9493 15812
+ 5740 15813
= 15814 1
+ 989 15809
+ 64 15816
+ 5740 15812
+ 9493 15818
= 15819 9509
= 15818 1
+ 989 5610
+ 2961 15822
+ 5740 5863
+ 363 15824
= 15825 8742
+ 5740 1
+ 1 5740
= 15827 15828
spec 15 989 1481
spec 15829 5610 15830
refl 15823
law 15832
subst 15826 15822 15686 15831 15833
+ 5740 8742
+ 363 15827
= 15835 15836
+ 5774 8
+ 5774 1
+ 5 15839
= 15838 15840
all 15841
spec 34 989 1481
spec 15842 2961 15843
spec 15837 5610 15844
subst 15821 15823 15687 15834 15845
refl 15817
law 15847
subst 15820 15816 15687 15846 15848
+ 5740 9509
+ 9493 15827
= 15850 15851
spec 15842 64 15843
spec 15852 15809 15853
subst 15815 15817 15688 15849 15854
* 769 1
+ 5610 15856
+ 989 15857
+ 5740 15676
= 15859 15827
= 15676 1
+ 64 2961
+ 5610 15862
+ 9493 363
+ 5863 15864
= 15865 1
+ 5610 2961
+ 64 15867
+ 5863 363
+ 9493 15869
= 15870 9509
spec 11657 2961 11658
refl 15868
law 15873
subst 15871 15867 15809 15872 15874
+ 5863 9509
= 15876 15719
spec 11819 64 11820
spec 15877 2961 15878
subst 15866 15868 15810 15875 15879
= 15676 10819
= 15675 1
* 15693 1
* 15695 5
= 15884 1
+ 59 9020
+ 69 9324
= 15887 1
+ 64 9020
+ 9493 9324
= 15890 9509
refl 15889
law 15892
subst 15891 9020 2961 9333 15893
= 15887 9337
refl 15886
law 15896
subst 15895 59 64 10875 15897
subst 15888 15889 15862 15894 15898
spec 15784 1 15790
subst 15885 15886 15862 15899 15900
= 15675 64
refl 15856
law 15903
subst 15902 769 15693 15802 15904
subst 15882 15883 15862 15901 15905
refl 15857
law 15907
subst 15881 15856 15862 15906 15908
subst 15861 15863 15810 15880 15909
refl 15858
law 15911
subst 15860 15857 15810 15910 15912
+ 1 15676
= 15677 15914
+ 1187 15857
refl 15916
law 15917
subst 15915 1187 989 15741 15918
subst 15685 15858 15811 15913 15919
subst 15685 15811 15688 15855 15920
subst 15685 15688 15689 15808 15921
subst 15679 113 17 15684 15922
subst 15669 769 127 15674 15923
mp 15665 15666 15924
intro 15925
mp 15662 1481 15926
intro 15927
gen 15928
mp 116 1481 15929
intro 15930
dne 15931
mp 15657 1481 15932
intro 15933
gen 15934
mp 131 1481 15935
intro 15936
dne 15937
intro 15938
intro 15939
gen 15940
gen 15941
gen 15942
gen 15943
mp 158 15652 15944
intro 15945
+ 3284 1
= 15947 133
imp 15948 89
all 15949
imp 15950 89
+ 1190 1
= 15952 3284
imp 15953 89
all 15954
imp 15955 89
+ 3284 8
= 15957 133
spec 15954 8 1481
+ 1190 18
= 15960 2241
+ 8655 1
= 15960 15962
= 15960 1
+ 5 3325
+ 1 15965
+ 769 113
+ 8655 2307
= 1 15968
= 15968 1
+ 15693 2241
+ 15695 15617
= 15972 1
+ 1 3325
+ 5 15974
spec 32 3325 9117
+ 225 2241
+ 5 15977
+ 362 15617
+ 17 15979
= 15980 25
= 15979 1
+ 1 3284
+ 5 1190
= 15984 8
spec 8967 112 8968
refl 15983
law 15987
subst 15985 3284 3325 15986 15988
+ 449 8
+ 5 7035
= 15990 15991
all 15992
spec 34 225 1481
spec 15993 1 15994
spec 3312 112 15995
subst 15982 15983 15974 15989 15996
refl 15978
law 15998
subst 15981 15977 15974 15997 15999
+ 15695 1
+ 17 3310
= 16001 16002
spec 8772 225 8773
spec 16003 2241 16004
subst 15973 15978 15975 16000 16005
subst 15973 15975 15966 15976 16006
+ 15693 113
+ 15695 2307
= 16009 16001
refl 16008
law 16011
subst 16010 113 2241 15265 16012
+ 1 2307
= 15968 16014
refl 15967
law 16016
subst 16015 769 15693 15802 16017
subst 15970 16008 15971 16013 16018
subst 15970 15971 15966 16007 16019
subst 15969 15967 15966 16020 16017
+ 3325 13
+ 127 362
+ 16023 8824
= 16024 1
+ 1 15693
+ 112 16026
+ 5 15695
+ 127 16028
= 16029 1
+ 112 15693
+ 1 16031
+ 127 15695
+ 5 16033
= 16034 8
+ 127 25
= 16036 15603
spec 9259 5 9260
spec 16037 225 16038
refl 16032
law 16040
subst 16035 16031 15965 16039 16041
spec 2157 15693 9267
subst 16030 16032 15966 16042 16043
+ 225 13
+ 112 16045
+ 362 8824
+ 127 16047
= 16048 128
= 16047 1
+ 1 769
+ 5 8655
= 16052 8
refl 16051
law 16054
subst 16053 769 15693 15802 16055
spec 3312 5 15995
subst 16050 16051 16026 16056 16057
refl 16046
law 16059
subst 16049 16045 16026 16058 16060
+ 16023 1
+ 127 3310
= 16062 16063
+ 769 1
= 16065 9256
all 16066
spec 23 112 1481
spec 16067 225 16068
spec 16064 13 16069
subst 16025 16046 16027 16061 16070
subst 16025 16027 15966 16044 16071
+ 3325 8
+ 16023 18
= 16074 16062
refl 16073
law 16076
subst 16075 8 13 9059 16077
+ 1 18
= 15960 16079
refl 15957
law 16081
subst 16080 3284 3325 15986 16082
subst 15964 16073 16022 16078 16083
subst 15964 16022 15966 16072 16084
subst 15964 15966 15967 16021 16085
subst 15963 113 17 15684 16086
subst 15961 769 127 15674 16087
mp 15958 15959 16088
intro 16089
mp 15956 1481 16090
intro 16091
gen 16092
mp 116 1481 16093
intro 16094
dne 16095
mp 15951 1481 16096
intro 16097
gen 16098
mp 131 1481 16099
intro 16100
dne 16101
intro 16102
intro 16103
gen 16104
gen 16105
gen 16106
gen 16107
mp 145 15946 16108
intro 16109
= 2155 17
spec 13005 8 1481
+ 225 18
= 16113 1
= 16113 13
= 1 6960
subst 16116 2307 112 1481 7104
refl 112
law 16118
subst 10622 112 2307 16117 16119
+ 1 15617
+ 6960 5
= 1 16122
= 16122 1
+ 7292 5
= 16125 1
+ 5 8818
spec 32 127 9117
+ 17 769
= 16129 25
spec 3300 1 3301
refl 2156
law 16132
subst 16130 128 8818 16131 16133
+ 7292 1
+ 17 3298
= 16135 16136
spec 8772 127 8773
spec 16137 1 16138
subst 16126 2156 16127 16134 16139
subst 16126 16127 16121 16128 16140
= 16122 13
spec 3300 5 3301
refl 2308
law 16144
subst 16142 2307 15617 16143 16145
subst 16124 15626 16121 16141 16146
subst 16123 2308 16121 16147 16145
+ 127 13
+ 225 8824
= 16150 1
+ 5 6960
= 16152 8
refl 16014
law 16154
subst 16153 2307 15617 16143 16155
spec 3313 1 3314
spec 9258 5 16157
subst 16151 16014 16121 16156 16158
= 16113 3298
refl 2155
law 16161
subst 16160 8 13 9059 16162
subst 16114 16149 16121 16159 16163
subst 16114 16121 2308 16148 16164
subst 16115 2307 112 16120 16165
subst 16114 113 17 15684 16166
mp 16111 16112 16167
intro 16168
mp 13007 1481 16169
intro 16170
gen 16171
mp 116 1481 16172
intro 16173
dne 16174
mp 8319 1481 16175
intro 16176
gen 16177
mp 116 1481 16178
intro 16179
dne 16180
intro 16181
intro 16182
gen 16183
gen 16184
gen 16185
mp 126 16110 16186
intro 16187
= 4383 1
spec 106 0 1481
= 2248 1
subst 16191 5 1 1481 11393
mp 16189 16190 16192
intro 16193
intro 16194
gen 16195
gen 16196
mp 111 16188 16197
intro 16198
= 1763 193
spec 100 51 1481
= 1 6
subst 16202 193 415 4397 15417
subst 4380 415 193 16203 4377
mp 16200 16201 16204
intro 16205
gen 16206
mp 103 16199 16207
intro 16208
spec 95 1 1481
spec 3 1 1481
mp 3 16210 16211
intro 16212
gen 16213
mp 98 16209 16214
intro 16215
= 4381 1
spec 90 0 1481
mp 16217 16218 4387
intro 16219
gen 16220
mp 93 16216 16221
intro 16222
* 69 193
* 5 193
* 17 16225
= 16224 16226
imp 84 16227
all 16228
* 59 0
* 5 1734
= 16230 16231
ind 84
* 69 0
= 16234 1
* 5 0
* 17 0
= 16237 70
= 1 16236
mul0 1
law 16240
refl 1734
law 16242
subst 16239 1734 0 16241 16243
refl 16236
law 16245
subst 16238 0 1734 16244 16246
= 1 16237
mul0 5
law 16249
subst 16248 16236 0 16250 16246
subst 5301 16236 16231 16247 16251
mul0 59
law 16253
subst 16235 0 16231 16252 16254
mp 16232 16233 16255
* 662 6
= 16257 1
+ 82 69
* 662 5
+ 16260 662
= 16261 1
+ 83 69
+ 12071 662
= 16264 1
+ 59 5
* 17 16266
+ 69 17
* 112 16268
= 16269 606
* 17 6
= 1 16271
mulS 5 1
law 16273
refl 16225
law 16275
subst 16272 16225 16266 16274 16276
refl 16267
law 16278
subst 16270 16266 16225 16277 16279
= 1 16269
+ 69 1
* 112 16282
+ 12071 606
= 16283 16284
spec 9683 59 9684
spec 16285 5 16286
subst 16281 16267 16263 16287 16279
subst 16265 16267 16226 16280 16288
= 16261 11174
refl 16259
law 16291
subst 16290 82 83 1481 16292
subst 16262 16263 16226 16289 16293
mulS 69 1
law 16295
subst 16258 16259 16226 16294 16296
intro 16297
gen 16298
mp 16229 16256 16299
gen 16300
gen 16301
mp 87 16223 16302
intro 16303
+ 112 17
* 16305 5
= 16306 1
* 1 18
* 5 16305
= 16309 1
+ 5377 64
+ 5610 9493
= 16312 1
+ 70 64
+ 148 9493
+ 148 1
= 16315 16316
spec 66 1 1481
spec 65 5 16318
refl 16314
law 16320
subst 16317 64 59 16319 16321
+ 1 9493
= 16312 16323
spec 65 17 16318
refl 16311
law 16326
subst 16324 5377 70 16325 16327
subst 16313 16314 77 16322 16328
* 5 113
+ 5610 59
= 16330 16331
spec 73 17 4339
spec 16332 5 16333
subst 16310 16311 77 16329 16334
* 16305 1
* 1 16305
= 16336 16337
spec 66 18 1481
spec 16338 1 16339
subst 16307 16308 77 16335 16340
gen 16341
gen 16342
gen 16343
mp 81 16304 16344
intro 16345
* 17 15440
* 17 193
+ 69 16348
= 16347 16349
imp 72 16350
all 16351
* 5 4381
+ 59 16236
= 16353 16354
ind 72
* 17 4383
= 16357 1
= 69 1
+ 59 0
+ 69 0
= 16361 16282
refl 16360
law 16363
subst 16362 0 16236 16251 16364
= 1 16361
add0 59
law 16367
subst 16366 16360 59 16368 16364
subst 16359 16360 16354 16365 16369
= 16357 70
refl 16353
law 16372
subst 16371 4381 1 4387 16373
subst 16358 59 16354 16370 16374
mp 16355 16356 16375
* 112 15454
= 16377 1
* 17 9
s 18
* 112 16380
= 16381 1
+ 68 17
* 112 18
+ 16384 112
= 16385 1
+ 71 17
+ 662 148
+ 16388 112
= 16389 1
+ 70 17
+ 69 16391
+ 148 112
+ 662 16393
= 16394 5287
* 112 6
= 1 16396
mulS 17 1
law 16398
refl 16348
law 16400
subst 16397 16348 16391 16399 16401
refl 16392
law 16403
subst 16395 16391 16348 16402 16404
+ 16388 1
+ 662 16316
= 16406 16407
+ 2403 5
+ 16409 1
+ 2403 8
= 16410 16411
all 16412
spec 23 69 1481
spec 16413 70 16414
spec 16408 17 16415
subst 16390 16392 16349 16405 16416
= 16385 2241
refl 16383
law 16419
subst 16418 68 71 1481 16420
subst 16386 16387 16349 16417 16421
mulS 17 8
law 16423
subst 16382 16383 16349 16422 16424
= 16377 606
addS 5 1
law 16427
refl 16347
law 16429
subst 16426 15440 9 16428 16430
subst 16378 16379 16349 16425 16431
intro 16432
gen 16433
mp 16352 16376 16434
gen 16435
gen 16436
mp 75 16346 16437
intro 16438
= 16225 14082
imp 65 16440
all 16441
= 1734 48
ind 65
= 16236 1
* 0 5
= 1 16446
spec 49 1 1481
refl 48
law 16449
subst 16447 48 0 16448 16450
subst 16445 0 48 16451 16241
mp 16443 16444 16452
= 16271 1
= 16268 1
+ 64 5
* 6 17
= 1 16457
spec 62 1 1481
spec 61 5 16459
refl 14082
law 16461
subst 16458 14082 16456 16460 16462
= 16268 42
refl 16266
law 16465
subst 16464 59 64 1481 16466
subst 16455 16456 14082 16463 16467
subst 16454 16266 14082 16468 16274
intro 16469
gen 16470
mp 16442 16453 16471
gen 16472
mp 67 16439 16473
intro 16474
* 6 193
+ 16225 193
= 16476 16477
imp 61 16478
all 16479
+ 1734 0
= 14223 16481
ind 61
= 14227 1
+ 16236 0
= 1 16485
add0 1734
law 16487
refl 16481
law 16489
subst 16486 16481 1734 16488 16490
subst 5301 1734 16481 16491 16244
subst 16484 0 16481 16492 14231
mp 16482 16483 16493
* 168 6
= 16495 1
+ 11621 168
= 16497 1
+ 60 6
+ 69 5
+ 16500 168
= 16501 1
+ 60 5
s 16503
+ 16500 17
s 16505
= 16506 1
+ 16266 1
s 16508
+ 16268 5
s 16510
= 16511 1
+ 16266 193
+ 16268 6
= 16514 15442
refl 16513
law 16516
subst 16515 16266 16225 16277 16517
= 1 16514
addS 16266 1
law 16520
subst 16519 16513 16509 16521 16517
subst 16512 16513 16477 16518 16522
= 16506 193
+ 16500 1
+ 16282 5
= 16525 16526
+ 752 1
+ 5287 5
= 16528 16529
all 16530
spec 29 59 1481
spec 16531 1 16532
spec 16527 5 16533
refl 16504
law 16535
subst 16524 16503 16508 16534 16536
subst 16507 16509 16477 16523 16537
addS 60 5
law 16539
subst 16502 16504 16477 16538 16540
= 16497 15446
subst 16542 58 60 1481 14351
subst 16498 16499 16477 16541 16543
mulS 6 1
law 16545
subst 16496 14349 16477 16544 16546
intro 16547
gen 16548
mp 16480 16494 16549
gen 16550
mp 63 16475 16551
intro 16552
* 51 193
= 16554 193
imp 56 16555
all 16556
* 51 0
= 16558 0
ind 56
mul0 51
law 16561
mp 16559 16560 16562
* 51 6
= 16564 1
+ 55 51
+ 343 51
= 16567 1
+ 55 0
s 16569
+ 343 0
s 16571
= 16572 1
s 55
= 344 193
refl 16574
law 16576
subst 16575 55 1 1481 16577
= 16572 193
add0 55
law 16580
refl 16570
law 16582
subst 16579 16569 55 16581 16583
subst 16573 16574 193 16578 16584
addS 55 0
law 16586
subst 16568 16570 193 16585 16587
mulS 51 1
law 16589
subst 16565 16566 193 16588 16590
intro 16591
gen 16592
mp 16557 16563 16593
mp 57 16553 16594
intro 16595
= 4329 1
+ 1734 1
+ 16236 5
= 16599 1
= 16599 13
refl 16598
law 16602
subst 16601 1734 0 16241 16603
subst 16600 2 1 16211 16604
mulS 1 0
law 16606
subst 16597 16598 1 16605 16607
gen 16608
mp 54 16596 16609
intro 16610
* 0 193
= 16612 0
imp 49 16613
all 16614
= 1666 0
ind 49
mp 16616 16617 1770
* 0 6
= 16619 1
+ 48 0
+ 16446 0
= 16622 1
add0 48
law 16624
subst 16623 48 0 1481 16625
mulS 0 1
law 16627
subst 16620 16621 0 16626 16628
intro 16629
gen 16630
mp 16615 16618 16631
mp 50 16611 16632
intro 16633
= 113 25
imp 16635 13485
= 128 8
= 127 5
imp 16637 16638
all 16639
spec 40 17 1481
spec 16640 5 16641
spec 16636 1 16642
= 135 1
= 15502 1
spec 14 5 4376
subst 16645 13 8 16646 1481
subst 16644 42 8 16647 15538
mp 36 16643 16648
intro 16649
gen 16650
gen 16651
gen 16652
mp 47 16634 16653
intro 16654
+ 17 193
= 16656 15440
imp 16657 37
imp 38 16658
all 16659
= 4383 4381
imp 16661 104
ind 38
subst 16191 4381 1 4387 1481
subst 6372 4383 1 16664 15459
intro 16665
mp 16662 16663 16666
= 15497 9
inj 25 8
law 16669
+ 112 6
= 16671 1
subst 16672 15440 9 16428 1481
= 1 16671
addS 17 1
law 16675
refl 16656
law 16677
subst 16674 16656 15497 16676 16678
subst 15500 16656 9 16673 16679
mp 16668 16670 16680
mp 36 1481 16681
intro 16682
intro 16683
gen 16684
mp 16660 16667 16685
gen 16686
gen 16687
mp 41 16655 16688
intro 16689
+ 112 18
= 16691 1
+ 16305 5
= 16693 1
+ 8824 1
+ 17 112
+ 16696 1
= 16697 9536
spec 8772 17 8773
spec 16698 1 16699
= 16693 13
spec 2242 5 2243
refl 19
law 16703
subst 16701 18 8824 16702 16704
subst 16694 16695 31 16700 16705
= 1 16693
+ 16305 1
= 16708 9535
spec 2310 5 2311
spec 16709 1 16710
subst 16707 19 20 16711 16704
subst 16692 19 31 16706 16712
gen 16713
gen 16714
gen 16715
mp 35 16690 16716
intro 16717
+ 17 13
+ 135 17
= 1 16720
spec 2310 1 2311
spec 8771 5 16722
refl 26
law 16724
subst 16721 26 16719 16723 16725
= 16691 113
refl 20
law 16728
subst 16727 8 13 9059 16729
subst 16692 16719 26 16726 16730
subst 16694 20 26 16731 16711
gen 16732
gen 16733
gen 16734
mp 30 16718 16735
intro 16736
+ 18 193
+ 17 15440
= 16738 16739
imp 21 16740
all 16741
+ 8 0
+ 5 4381
= 16743 16744
ind 21
+ 18 0
= 16747 1
= 18 25
= 1 4383
refl 4381
law 16751
subst 16750 4381 1 4387 16752
refl 8
law 16754
subst 16749 1 4381 16753 16755
add0 8
law 16757
subst 16748 8 16744 16756 16758
mp 16745 16746 16759
+ 16305 6
= 16761 1
s 19
s 16693
= 16764 1
s 20
s 16691
= 16767 1
+ 17 9
+ 112 16380
= 16770 113
= 1 15454
subst 16772 15440 9 16428 15470
refl 16769
law 16774
subst 16771 9 15440 16773 16775
= 1 16770
addS 17 8
law 16778
subst 16777 16769 16766 16779 16775
subst 16768 16769 16739 16776 16780
= 16764 193
refl 16763
law 16783
subst 16782 19 20 1481 16784
subst 16765 16766 16739 16781 16785
addS 18 1
law 16787
subst 16762 16763 16739 16786 16788
intro 16789
gen 16790
mp 16742 16760 16791
gen 16792
gen 16793
mp 24 16737 16794
intro 16795
= 15440 11364
imp 14 16797
all 16798
= 4381 2
ind 14
+ 0 5
= 1 16802
refl 2
law 16804
subst 16803 2 1 16211 16805
subst 16189 1 2 16806 4387
mp 16800 16801 16807
= 16380 1
s 13
= 1 11367
spec 11 1 1481
spec 10 5 16812
subst 16811 11364 16810 16813 11413
= 16380 193
refl 9
law 16816
subst 16815 8 13 1481 16817
subst 16809 16810 11364 16814 16818
subst 15455 9 11364 16819 16428
intro 16820
gen 16821
mp 16799 16808 16822
gen 16823
mp 16 16796 16824
intro 16825
+ 6 193
s 15440
= 16827 16828
imp 10 16829
all 16830
+ 193 0
= 16832 4382
ind 10
+ 6 0
= 16835 1
subst 15394 1 4381 16753 15417
add0 193
law 16838
subst 16836 193 4382 16837 16839
mp 16833 16834 16840
+ 168 6
= 16842 1
s 7
s 11370
= 16845 1
s 9
s 16380
= 16848 193
refl 16847
law 16850
subst 16849 9 15440 16773 16851
= 16845 193
refl 16844
law 16854
subst 16853 7 9 1481 16855
subst 16846 16847 16828 16852 16856
addS 6 1
law 16858
subst 16843 16844 16828 16857 16859
intro 16860
gen 16861
mp 16831 16841 16862
gen 16863
mp 12 16826 16864
intro 16865
+ 0 193
= 16867 193
imp 3 16868
all 16869
+ 0 0
= 16871 0
ind 3
add0 0
law 16874
mp 16872 16873 16875
+ 0 6
= 16877 1
s 2
s 16802
= 16880 193
refl 16879
law 16882
subst 16881 2 1 1481 16883
addS 0 1
law 16885
subst 16878 16879 193 16884 16886
intro 16887
gen 16888
mp 16870 16876 16889
mp 4 16866 16890"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n2)))))))) → (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) + n3) = n2))))))) :=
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
