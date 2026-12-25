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
v n8
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n6
s 75
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 1 3
v n5
s 106
+ 0 107
= 105 108
imp 109 9
all 110
imp 111 9
+ 0 73
= 105 113
imp 112 114
+ 108 3
= 116 1
imp 117 9
all 118
imp 119 9
= 3 0
imp 120 121
imp 122 9
imp 115 123
imp 124 9
= 32 107
imp 126 9
all 127
imp 128 9
= 5 0
imp 129 130
+ 107 3
= 132 5
imp 133 9
all 134
imp 135 9
+ 26 33
= 137 40
v n9
= 24 139
imp 140 9
all 141
imp 142 9
imp 143 69
all 144
all 145
v n7
s 147
* 148 5
s 149
= 132 150
imp 151 9
all 152
imp 153 9
* 3 150
+ 155 106
= 13 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 154 161
imp 162 9
imp 163 9
imp 146 164
imp 165 9
imp 166 9
imp 22 167
imp 168 9
imp 169 9
all 170
imp 171 9
imp 172 9
all 173
imp 174 9
v n13
s 176
= 24 177
imp 178 9
all 179
imp 180 9
imp 181 69
all 182
all 183
v n11
s 185
s 186
* 187 5
s 188
= 74 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 40
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 184 203
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 24 25
imp 215 9
all 216
imp 217 9
imp 218 69
all 219
all 220
s 33
+ 222 3
* 76 5
s 224
= 223 225
imp 226 9
all 227
imp 228 9
* 3 225
+ 230 33
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 229 236
imp 237 9
imp 238 9
imp 221 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
* 5 3
* 251 106
= 252 13
imp 253 9
imp 250 254
imp 255 9
imp 256 9
imp 214 257
imp 258 9
imp 259 9
imp 175 260
imp 261 9
imp 262 9
imp 138 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 9
all 269
imp 270 9
imp 271 9
all 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 136 277
imp 278 9
imp 131 279
imp 280 9
imp 281 9
imp 125 282
imp 283 9
imp 284 9
all 285
imp 286 9
= 13 251
imp 288 9
imp 287 289
imp 290 9
imp 291 9
imp 104 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 300 121
all 301
all 302"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
imp 446 201
imp 117 191
imp 891 89
imp 890 892
imp 893 89
imp 894 89
all 895
imp 896 89
all 897
all 898
= 0 0
imp 186 900
+ 127 112
= 902 435
v n10
= 169 904
imp 905 89
all 906
imp 907 89
imp 908 286
all 909
all 910
+ 634 1
s 761
* 913 5
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 435
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 911 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 794
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
s 590
* 948 5
s 949
= 633 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 947 964
imp 965 89
imp 966 89
imp 247 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 169 761
imp 976 89
all 977
imp 978 89
imp 979 286
all 980
all 981
* 844 5
s 983
= 736 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
* 59 0
= 1010 17
imp 1011 89
imp 1009 1012
imp 1013 89
imp 1014 89
imp 975 1015
imp 1016 89
imp 1017 89
imp 940 1018
imp 1019 89
imp 1020 89
imp 903 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 204 1035
imp 1036 89
imp 901 1037
imp 1038 89
imp 186 1039
all 1040
all 1041
+ 435 112
= 1043 583
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 286
all 1050
all 1051
s 794
* 1053 5
s 1054
= 912 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 435
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 247 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 633 915
imp 1081 89
all 1082
imp 1083 89
+ 920 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 911 1093
imp 1094 89
imp 1095 89
imp 247 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 948 1
= 1107 583
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 583 1
= 1114 590
imp 1115 89
all 1116
imp 1117 89
+ 794 112
= 1119 904
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 286
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 912 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 435
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 286
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 633 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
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
imp 247 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 761
= 1195 17
imp 1196 89
imp 1009 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 1009 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 912 950
imp 1245 89
all 1246
imp 1247 89
+ 955 435
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 947 1257
imp 1258 89
imp 1259 89
imp 247 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 633 234
imp 1269 89
all 1270
imp 1271 89
+ 239 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 289 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 1009 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 736 234
imp 1328 89
all 1329
imp 1330 89
+ 239 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 289 1340
imp 1341 89
imp 1342 89
imp 247 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 736 857
imp 1355 89
all 1356
imp 1357 89
+ 862 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 851 1367
imp 1368 89
imp 1369 89
imp 247 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 590
imp 1379 89
all 1380
imp 1381 89
imp 1382 286
all 1383
all 1384
* 634 5
s 1386
= 736 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 247 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 633 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 247 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 1009 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 369 17
= 1465 127
= 912 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 435
imp 1473 89
all 1474
imp 1475 89
+ 590 112
= 1477 761
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 286
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 912 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 435
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 247 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 286
all 1518
all 1519
s 904
* 1521 5
s 1522
= 633 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 247 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 435
= 1549 17
imp 1550 89
imp 1009 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 912 632
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 633 435
imp 1584 89
all 1585
imp 1586 89
+ 948 112
= 1588 761
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 286
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 633 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 247 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 1009 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 634
+ 1653 1
= 1654 632
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 913
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 286
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 912 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 435
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 247 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 435 127
* 59 1696
= 1697 17
imp 1698 89
imp 1009 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 638 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 843 315
all 1735
all 1736
= 736 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 446 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 633 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 583 112
= 1781 590
= 912 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 435
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 247 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 633 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 247 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 902 127
imp 975 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 633 369
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 736 127
imp 1918 89
all 1919
imp 1920 89
+ 844 112
= 1922 590
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 286
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 633 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 247 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 855 1
= 1983 369
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 736 632
imp 1989 89
all 1990
imp 1991 89
= 1922 948
= 912 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 435
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 247 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 302 902
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 302 2057
imp 2056 2058
+ 902 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 494 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 633 984
imp 2103 89
all 2104
imp 2105 89
+ 989 127
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 982 2115
imp 2116 89
imp 2117 89
imp 247 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
+ 583 435
= 302 2127
imp 2128 89
all 2129
imp 2130 89
= 302 1696
imp 2131 2132
+ 2127 1
= 2134 51
imp 2135 89
all 2136
imp 2137 89
imp 2138 191
imp 2139 89
imp 2133 2140
imp 2141 89
= 7 435
imp 2143 89
all 2144
imp 2145 89
imp 2146 1471
+ 435 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
+ 761 112
= 2153 127
= 633 1488
imp 2155 89
all 2156
imp 2157 89
+ 1493 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 1485 2167
imp 2168 89
imp 2169 89
imp 247 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 1554
imp 2179 89
imp 2180 89
imp 1268 2181
imp 2182 89
imp 2183 89
imp 2154 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2152 2198
imp 2199 89
imp 2147 2200
imp 2201 89
imp 2202 89
imp 2142 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
= 17 59
imp 2209 89
imp 2208 2210
imp 2211 89
imp 2212 89
imp 2126 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
all 2224
all 2225
imp 1111 191
imp 1194 1628
imp 2228 89
imp 2229 89
imp 1157 2230
imp 2231 89
imp 2232 89
imp 1120 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1118 2247
imp 2248 89
imp 2227 2249
imp 2250 89
= 127 59
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
imp 1104 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 1470 191
imp 1548 1628
imp 2266 89
imp 2267 89
imp 1513 2268
imp 2269 89
imp 2270 89
imp 1478 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1476 2285
imp 2286 89
imp 2265 2287
imp 2288 89
imp 2289 2209
imp 2126 2290
imp 2264 2291
all 2292
all 2293
all 2294
all 2295
all 2296
imp 1987 191
imp 2017 1961
imp 2299 89
imp 2300 89
imp 1993 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 1992 2315
imp 2316 89
imp 2298 2317
imp 2318 89
* 369 5
* 1 168
= 2320 2321
imp 2319 2322
imp 1854 2323
all 2324
all 2325
all 2326
all 2327
= 17 0
imp 1470 2329
* 59 583
= 2331 17
imp 2332 89
imp 1009 2333
imp 2334 89
imp 2335 89
imp 1548 2336
imp 2337 89
imp 2338 89
imp 1513 2339
imp 2340 89
imp 2341 89
imp 1478 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 1476 2356
imp 2357 89
imp 2330 2358
imp 2359 89
imp 1582 1471
imp 1624 1554
imp 2362 89
imp 2363 89
imp 1513 2364
imp 2365 89
imp 2366 89
imp 1589 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1587 2381
imp 2382 89
imp 2361 2383
imp 2384 89
imp 1476 1777
= 2148 127
imp 2387 89
all 2388
imp 2389 89
imp 2390 191
imp 2391 89
imp 2386 2392
imp 2393 89
* 5 369
= 2395 70
imp 2394 2396
imp 2385 2397
imp 2360 2398
all 2399
all 2400
all 2401
all 2402
all 2403
+ 904 51
= 169 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 286
all 2410
all 2411
+ 761 51
s 2413
* 2414 5
s 2415
= 633 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2412 2430
imp 2431 89
imp 2432 89
imp 247 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
+ 583 51
= 1107 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 191
+ 2442 1
= 2448 590
imp 2449 89
all 2450
imp 2451 89
+ 794 51
+ 2453 112
= 2454 904
+ 1158 51
= 169 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 286
all 2461
all 2462
+ 1166 51
s 2464
* 2465 5
s 2466
= 633 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 127
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2463 2481
imp 2482 89
imp 2483 89
imp 247 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 1628
imp 2493 89
imp 2494 89
imp 1157 2495
imp 2496 89
imp 2497 89
imp 2455 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2452 2512
imp 2513 89
imp 2447 2514
imp 2515 89
imp 2516 2253
imp 2517 89
imp 2518 89
imp 2441 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
= 135 127
imp 1476 2528
imp 2390 1471
imp 2530 89
imp 2529 2531
imp 2532 89
imp 2251 2210
imp 2534 89
imp 2535 89
imp 1104 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 2209
imp 2533 2545
imp 2527 2546
all 2547
all 2548
all 2549
all 2550
all 2551
= 18 112
imp 1780 2553
imp 132 1471
imp 2555 89
imp 2554 2556
imp 2557 89
imp 1780 443
imp 132 191
imp 2560 89
imp 2559 2561
imp 2562 89
imp 2563 104
imp 2558 2564
all 2565
all 2566
all 2567
all 2568
imp 2132 89
all 2570
imp 2571 89
imp 2572 2053
+ 1696 1
= 2574 51
imp 2575 89
all 2576
imp 2577 89
imp 2578 191
imp 2579 89
imp 2573 2580
imp 2581 89
= 7 127
imp 2583 89
all 2584
imp 2585 89
imp 2586 2329
= 1477 127
imp 1268 2339
imp 2589 89
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 706 2605
imp 2606 89
imp 2587 2607
imp 2608 89
imp 2609 89
imp 2582 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2068 2091
imp 2615 2616
all 2617
all 2618
all 2619
all 2620
imp 2586 1471
imp 1268 1557
imp 2623 89
imp 2624 89
imp 2588 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 706 2639
imp 2640 89
imp 2622 2641
imp 2642 89
imp 2643 89
imp 2582 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 104
imp 2615 2650
all 2651
all 2652
all 2653
all 2654
+ 761 590
= 302 2656
imp 2657 89
all 2658
imp 2659 89
+ 590 583
= 302 2661
imp 2660 2662
+ 2656 1
= 2664 51
imp 2665 89
all 2666
imp 2667 89
imp 2668 191
imp 2669 89
imp 2663 2670
imp 2671 89
= 7 590
imp 2673 89
all 2674
imp 2675 89
imp 2676 1471
+ 590 1
= 2678 5
imp 2679 89
all 2680
imp 2681 89
+ 904 112
= 2683 127
= 633 1132
imp 2685 89
all 2686
imp 2687 89
+ 1137 127
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 1128 2697
imp 2698 89
imp 2699 89
imp 247 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 1554
imp 2709 89
imp 2710 89
imp 1268 2711
imp 2712 89
imp 2713 89
imp 2684 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2682 2728
imp 2729 89
imp 2677 2730
imp 2731 89
imp 2732 89
imp 2672 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 2253
imp 2739 89
imp 2740 89
imp 1104 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2208 2209
imp 2126 2750
imp 2749 2751
all 2752
all 2753
all 2754
all 2755
all 2756
imp 2662 89
all 2758
imp 2759 89
imp 2760 2128
+ 2661 1
= 2762 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 191
imp 2767 89
imp 2761 2768
imp 2769 89
= 7 583
imp 2771 89
all 2772
imp 2773 89
imp 2774 1471
= 1114 5
imp 2776 89
all 2777
imp 2778 89
= 1119 127
imp 1194 1554
imp 2781 89
imp 2782 89
imp 1268 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2779 2800
imp 2801 89
imp 2775 2802
imp 2803 89
imp 2804 89
imp 2770 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 112 59
imp 2811 89
imp 2810 2812
imp 2813 89
imp 2814 89
imp 975 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 736 435
imp 2824 89
all 2825
imp 2826 89
imp 2827 191
= 2148 112
imp 2829 89
all 2830
imp 2831 89
= 2153 583
imp 2178 1628
imp 2834 89
imp 2835 89
imp 1080 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2832 2853
imp 2854 89
imp 2828 2855
imp 2856 89
imp 2857 2812
imp 2858 89
imp 2859 89
imp 975 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2068 2868
imp 2823 2869
all 2870
all 2871
all 2872
all 2873
imp 201 894
all 2875
all 2876
all 2877
= 169 2453
imp 2879 89
all 2880
imp 2881 89
imp 2882 286
all 2883
all 2884
+ 590 51
s 2886
* 2887 5
s 2888
= 633 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 127
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2902 89
imp 2885 2903
imp 2904 89
imp 2905 89
imp 247 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
+ 590 2442
= 302 2915
imp 2916 89
all 2917
imp 2918 89
+ 435 51
+ 583 2920
= 302 2921
imp 2919 2922
+ 2915 1
= 2924 51
imp 2925 89
all 2926
imp 2927 89
imp 2928 191
imp 2929 89
imp 2923 2930
imp 2931 89
= 7 2442
imp 2933 89
all 2934
imp 2935 89
imp 2936 1471
= 2448 5
imp 2938 89
all 2939
imp 2940 89
= 2454 127
imp 2492 1554
imp 2943 89
imp 2944 89
imp 1268 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2941 2962
imp 2963 89
imp 2937 2964
imp 2965 89
imp 2966 89
imp 2932 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 2812
imp 2973 89
imp 2974 89
imp 2914 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
+ 948 583
= 302 2984
imp 2985 89
all 2986
imp 2987 89
+ 844 435
= 302 2989
imp 2988 2990
+ 2984 1
= 2992 51
imp 2993 89
all 2994
imp 2995 89
imp 2996 191
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 2805
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 2210
imp 3006 89
imp 3007 89
imp 975 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 5 324
imp 3016 3017
imp 2983 3018
all 3019
all 3020
all 3021
all 3022
+ 51 583
= 302 3024
imp 3025 89
all 3026
imp 3027 89
+ 51 435
= 302 3029
imp 3028 3030
+ 3024 1
= 3032 51
imp 3033 89
all 3034
imp 3035 89
imp 3036 191
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 2805
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 2210
imp 3046 89
imp 3047 89
imp 975 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3030 89
all 3059
imp 3060 89
+ 51 127
= 302 3062
imp 3061 3063
+ 3029 1
= 3065 51
imp 3066 89
all 3067
imp 3068 89
imp 3069 191
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 2203
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 2210
imp 3079 89
imp 3080 89
imp 2126 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
hyp
spec 2225 51 3093
spec 3092 5 3094
= 17 1
spec 49 1 3093
+ 0 2442
= 302 3098
imp 3099 89
all 3100
imp 3101 89
+ 0 2920
= 302 3103
imp 3102 3104
+ 3098 1
= 3106 51
imp 3107 89
all 3108
imp 3109 89
imp 3110 191
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3114 2967
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 2812
imp 3120 89
imp 3121 89
imp 2914 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
+ 0 2886
= 302 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 3099
+ 3131 1
= 3137 51
imp 3138 89
all 3139
imp 3140 89
imp 3141 191
imp 3142 89
imp 3136 3143
imp 3144 89
= 7 2886
imp 3146 89
all 3147
imp 3148 89
imp 3149 1471
+ 2886 1
= 3151 5
imp 3152 89
all 3153
imp 3154 89
+ 2405 112
= 3156 127
+ 1121 51
= 169 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 286
all 3163
all 3164
+ 1129 51
s 3166
* 3167 5
s 3168
= 633 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 127
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
imp 3182 89
imp 3165 3183
imp 3184 89
imp 3185 89
imp 247 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 1554
imp 3195 89
imp 3196 89
imp 1268 3197
imp 3198 89
imp 3199 89
imp 3157 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3155 3214
imp 3215 89
imp 3150 3216
imp 3217 89
imp 3218 89
imp 3145 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 2253
imp 3225 89
imp 3226 89
imp 2441 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
+ 51 590
= 302 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 3025
+ 3236 1
= 3242 51
imp 3243 89
all 3244
imp 3245 89
imp 3246 191
imp 3247 89
imp 3241 3248
imp 3249 89
imp 3250 2733
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 2210
imp 3256 89
imp 3257 89
imp 1104 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
= 17 48
imp 3266 3267
imp 3235 3268
+ 1045 51
= 169 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 286
all 3275
all 3276
s 2453
* 3278 5
s 3279
= 633 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 127
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3277 3294
imp 3295 89
imp 3296 89
imp 247 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
+ 0 2413
= 302 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 3132
+ 3306 1
= 3312 51
imp 3313 89
all 3314
imp 3315 89
imp 3316 191
imp 3317 89
imp 3311 3318
imp 3319 89
= 7 2413
imp 3321 89
all 3322
imp 3323 89
imp 3324 1471
+ 2413 1
= 3326 5
imp 3327 89
all 3328
imp 3329 89
+ 3270 112
= 3331 127
v n16
+ 3333 51
= 169 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 286
all 3339
all 3340
s 2456
* 3342 5
s 3343
= 633 3344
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
imp 3341 3358
imp 3359 89
imp 3360 89
imp 247 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 1554
imp 3370 89
imp 3371 89
imp 1268 3372
imp 3373 89
imp 3374 89
imp 3332 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3330 3389
imp 3390 89
imp 3325 3391
imp 3392 89
imp 3393 89
imp 3320 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 2812
imp 3400 89
imp 3401 89
imp 3305 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
+ 51 761
= 302 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 3237
+ 3411 1
= 3417 51
imp 3418 89
all 3419
imp 3420 89
imp 3421 191
imp 3422 89
imp 3416 3423
imp 3424 89
= 7 761
imp 3426 89
all 3427
imp 3428 89
imp 3429 1471
+ 761 1
= 3431 5
imp 3432 89
all 3433
imp 3434 89
+ 1045 112
= 3436 127
= 169 3333
imp 3438 89
all 3439
imp 3440 89
imp 3441 286
all 3442
all 3443
s 1158
* 3445 5
s 3446
= 633 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 127
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3444 3461
imp 3462 89
imp 3463 89
imp 247 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 1554
imp 3473 89
imp 3474 89
imp 1268 3475
imp 3476 89
imp 3477 89
imp 3437 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3435 3492
imp 3493 89
imp 3430 3494
imp 3495 89
imp 3496 89
imp 3425 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 2210
imp 3503 89
imp 3504 89
imp 1830 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 5 48
imp 3513 3514
imp 3410 3515
all 3516
imp 3056 3514
imp 3130 3518
all 3519
all 3520
spec 3022 0 3093
spec 3521 17 3522
spec 3517 5 3523
spec 3269 1 3524
+ 0 127
= 302 3526
imp 3527 89
all 3528
imp 3529 89
= 302 1243
imp 3530 3531
+ 3526 1
= 3533 51
imp 3534 89
all 3535
imp 3536 89
imp 3537 191
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 2644
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 2253
imp 3547 89
imp 3548 89
imp 1447 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
+ 17 51
= 369 1
+ 51 17
+ 112 51
= 1 3561
+ 1 112
= 113 3563
spec 15 17 3093
spec 3564 51 3565
refl 3558
law 3567
subst 3562 3558 3560 3566 3568
= 3561 1
+ 17 0
s 3571
+ 112 0
s 3573
= 3574 193
add0 17
law 3576
refl 3572
law 3578
subst 3575 3571 17 3577 3579
addS 17 0
law 3581
subst 3570 3572 168 3580 3582
subst 3562 3558 168 3583 3568
subst 3559 3558 3560 3566 3584
subst 3559 3560 3558 3569 3585
subst 3557 168 3558 3586 3093
mp 3130 3525 3587
mp 3056 3588 3093
subst 3096 48 0 3097 3589
mp 1471 3093 3590
intro 3591
gen 3592
mp 3058 3095 3593
intro 3594
dne 3595
intro 3596
gen 3597
gen 3598
intro 3599
s 2127
+ 3601 1
= 3602 435
imp 3603 89
all 3604
imp 3605 89
imp 3606 191
= 2148 2127
imp 3608 89
all 3609
imp 3610 89
+ 794 761
= 2153 3612
+ 1158 1129
= 169 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 286
all 3619
all 3620
+ 1166 1045
s 3622
* 3623 5
s 3624
= 912 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 435
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 89
imp 3621 3639
imp 3640 89
imp 3641 89
imp 247 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 2836
imp 3651 89
imp 3652 89
imp 3613 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3611 3667
imp 3668 89
imp 3607 3669
imp 3670 89
imp 3671 2210
imp 3672 89
imp 3673 89
imp 975 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 113 902
imp 3683 89
all 3684
imp 3685 89
+ 17 112
= 3687 2057
imp 3686 3688
= 2060 112
imp 3690 89
all 3691
imp 3692 89
= 112 0
imp 3693 3694
imp 3695 89
imp 3689 3696
imp 3697 89
= 3602 2920
imp 3699 89
all 3700
imp 3701 89
imp 3702 191
+ 2920 1
= 3704 2127
imp 3705 89
all 3706
imp 3707 89
+ 2413 112
= 3709 3612
= 169 3166
imp 3711 89
all 3712
imp 3713 89
imp 3714 286
all 3715
all 3716
s 3270
* 3718 5
s 3719
= 633 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 127
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
imp 3733 89
imp 3717 3734
imp 3735 89
imp 3736 89
imp 247 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 1628
imp 3746 89
imp 3747 89
imp 3650 3748
imp 3749 89
imp 3750 89
imp 3710 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3708 3765
imp 3766 89
imp 3703 3767
imp 3768 89
imp 3769 2812
imp 3770 89
imp 3771 89
imp 2914 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
s 2661
+ 3781 1
= 3782 2442
imp 3783 89
all 3784
imp 3785 89
imp 3786 191
= 2448 2661
imp 3788 89
all 3789
imp 3790 89
+ 904 794
= 2454 3792
+ 1121 1158
= 169 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 286
all 3799
all 3800
+ 1129 1166
s 3802
* 3803 5
s 3804
= 912 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 435
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3801 3819
imp 3820 89
imp 3821 89
imp 247 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 2495
imp 3831 89
imp 3832 89
imp 3793 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3791 3847
imp 3848 89
imp 3787 3849
imp 3850 89
imp 3851 2253
imp 3852 89
imp 3853 89
imp 2441 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 128 1696
imp 3863 89
all 3864
imp 3865 89
+ 112 127
= 3867 902
imp 3866 3868
= 2574 127
imp 3870 89
all 3871
imp 3872 89
imp 3873 1112
imp 3874 89
imp 3869 3875
imp 3876 89
= 3782 583
imp 3878 89
all 3879
imp 3880 89
imp 3881 191
= 1114 2661
imp 3883 89
all 3884
imp 3885 89
= 1119 3792
imp 3830 2230
imp 3888 89
imp 3889 89
imp 3887 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3886 3904
imp 3905 89
imp 3882 3906
imp 3907 89
imp 3908 2210
imp 3909 89
imp 3910 89
imp 1104 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
* 127 1
= 17 3920
imp 3919 3921
imp 3877 3922
imp 3862 3923
s 2656
+ 3925 1
= 3926 2886
imp 3927 89
all 3928
imp 3929 89
imp 3930 191
= 3151 2656
imp 3932 89
all 3933
imp 3934 89
+ 1045 904
= 3156 3936
+ 3333 1121
= 169 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 286
all 3943
all 3944
s 3614
* 3946 5
s 3947
= 912 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 435
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 89
imp 3945 3962
imp 3963 89
imp 3964 89
imp 247 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3194 1628
imp 3974 89
imp 3975 89
imp 3973 3976
imp 3977 89
imp 3978 89
imp 3937 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3935 3993
imp 3994 89
imp 3931 3995
imp 3996 89
= 435 59
imp 3998 89
imp 3997 3999
imp 4000 89
imp 4001 89
imp 3305 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
+ 127 5
= 4011 1696
imp 3611 4012
= 2134 435
imp 4014 89
all 4015
imp 4016 89
imp 4017 1471
imp 4018 89
imp 4013 4019
imp 4020 89
= 3926 590
imp 4022 89
all 4023
imp 4024 89
imp 4025 191
= 2678 2656
imp 4027 89
all 4028
imp 4029 89
= 2683 3936
imp 2708 1628
imp 4032 89
imp 4033 89
imp 3973 4034
imp 4035 89
imp 4036 89
imp 4031 4037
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
imp 4048 89
all 4049
imp 4050 89
imp 4030 4051
imp 4052 89
imp 4026 4053
imp 4054 89
imp 4055 2210
imp 4056 89
imp 4057 89
imp 1830 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 2811
imp 4021 4067
imp 4010 4068
all 4069
= 169 2464
imp 4071 89
all 4072
imp 4073 89
imp 4074 286
all 4075
all 4076
s 2405
* 4078 5
s 4079
= 633 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 127
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
imp 4093 89
imp 4077 4094
imp 4095 89
imp 4096 89
imp 247 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
s 3612
+ 4106 1
= 4107 2413
imp 4108 89
all 4109
imp 4110 89
imp 4111 191
= 3326 3612
imp 4113 89
all 4114
imp 4115 89
= 3331 3622
v n17
+ 4118 3333
= 169 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 286
all 4124
all 4125
s 3794
* 4127 5
s 4128
= 912 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 435
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
imp 4142 89
imp 4126 4143
imp 4144 89
imp 4145 89
imp 247 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 3369 1628
imp 4155 89
imp 4156 89
imp 4154 4157
imp 4158 89
imp 4159 89
imp 4117 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4116 4174
imp 4175 89
imp 4112 4176
imp 4177 89
imp 4178 2253
imp 4179 89
imp 4180 89
imp 4105 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
= 546 2127
imp 3886 4190
= 2762 583
imp 4192 89
all 4193
imp 4194 89
imp 4195 1471
imp 4196 89
imp 4191 4197
imp 4198 89
= 4107 761
imp 4200 89
all 4201
imp 4202 89
imp 4203 191
= 3431 3612
imp 4205 89
all 4206
imp 4207 89
= 3436 3622
imp 3472 1628
imp 4210 89
imp 4211 89
imp 4154 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4208 4229
imp 4230 89
imp 4204 4231
imp 4232 89
imp 4233 2210
imp 4234 89
imp 4235 89
imp 1548 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 2209
imp 4199 4245
imp 4189 4246
all 4247
all 4248
s 3792
+ 4250 1
= 4251 2442
imp 4252 89
all 4253
imp 4254 89
imp 4255 191
= 2448 3792
imp 4257 89
all 4258
imp 4259 89
= 2454 3802
v n18
+ 4262 4118
= 169 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 286
all 4268
all 4269
s 3938
* 4271 5
s 4272
= 912 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 435
= 17 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
imp 4286 89
imp 4270 4287
imp 4288 89
imp 4289 89
imp 247 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 2495
imp 4299 89
imp 4300 89
imp 4261 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4260 4315
imp 4316 89
imp 4256 4317
imp 4318 89
imp 4319 2253
imp 4320 89
imp 4321 89
imp 2441 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
= 128 2656
imp 4331 89
all 4332
imp 4333 89
= 135 2661
imp 4334 4335
= 2664 127
imp 4337 89
all 4338
imp 4339 89
imp 4340 1471
imp 4341 89
imp 4336 4342
imp 4343 89
= 4251 583
imp 4345 89
all 4346
imp 4347 89
imp 4348 191
= 1114 3792
imp 4350 89
all 4351
imp 4352 89
= 1119 3802
imp 4298 2230
imp 4355 89
imp 4356 89
imp 4354 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4349 4373
imp 4374 89
imp 4375 2210
imp 4376 89
imp 4377 89
imp 1104 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 2209
imp 4344 4387
imp 4330 4388
all 4389
all 4390
all 4391
spec 2551 2057 3093
spec 4392 17 4393
spec 4249 5 4394
spec 4070 112 4395
spec 3924 1 4396
+ 127 3561
= 302 4398
imp 4399 89
all 4400
imp 4401 89
+ 51 2057
+ 112 3558
= 4403 4404
imp 4402 4405
+ 4398 1
= 4407 51
imp 4408 89
all 4409
imp 4410 89
= 2057 0
imp 4411 4412
imp 4413 89
imp 4406 4414
imp 4415 89
+ 761 2886
= 302 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 2916
+ 4417 1
= 4423 51
imp 4424 89
all 4425
imp 4426 89
imp 4427 191
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 3219
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 2253
imp 4437 89
imp 4438 89
imp 2441 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
+ 127 51
+ 435 4448
= 302 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 4399
+ 4449 1
= 4455 51
imp 4456 89
all 4457
imp 4458 89
imp 4459 191
imp 4460 89
imp 4454 4461
imp 4462 89
= 736 2442
imp 4464 89
all 4465
imp 4466 89
imp 4467 191
= 2448 112
imp 4469 89
all 4470
imp 4471 89
= 2454 583
imp 1080 2495
imp 4474 89
imp 4475 89
imp 4473 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4472 4490
imp 4491 89
imp 4468 4492
imp 4493 89
imp 4494 2253
imp 4495 89
imp 4496 89
imp 2441 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4463 4505
imp 4447 4506
+ 794 2413
= 302 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 4418
+ 4508 1
= 4514 51
imp 4515 89
all 4516
imp 4517 89
imp 4518 191
imp 4519 89
imp 4513 4520
imp 4521 89
imp 4522 3394
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 2812
imp 4528 89
imp 4529 89
imp 3305 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 2922 89
all 4539
imp 4540 89
imp 4541 4450
+ 2921 1
= 4543 51
imp 4544 89
all 4545
imp 4546 89
imp 4547 191
imp 4548 89
imp 4542 4549
imp 4550 89
= 736 2886
imp 4552 89
all 4553
imp 4554 89
imp 4555 191
= 3151 112
imp 4557 89
all 4558
imp 4559 89
= 3156 583
imp 1080 3976
imp 4562 89
imp 4563 89
imp 4561 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4560 4578
imp 4579 89
imp 4556 4580
imp 4581 89
imp 4582 2812
imp 4583 89
imp 4584 89
imp 3305 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4551 4593
imp 4538 4594
all 4595
+ 904 583
= 302 4597
imp 4598 89
all 4599
imp 4600 89
+ 794 435
= 302 4602
imp 4601 4603
+ 4597 1
= 4605 51
imp 4606 89
all 4607
imp 4608 89
imp 4609 191
imp 4610 89
imp 4604 4611
imp 4612 89
imp 4613 2805
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 2812
imp 4619 89
imp 4620 89
imp 975 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
= 302 1477
imp 4630 89
all 4631
imp 4632 89
+ 583 17
= 302 4634
imp 4633 4635
+ 1477 1
= 4637 51
imp 4638 89
all 4639
imp 4640 89
imp 4641 191
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 2868
imp 4629 4646
all 4647
all 4648
spec 2873 112 3093
spec 4649 3558 4650
spec 4596 5 4651
spec 4507 2057 4652
mp 2983 4653 3093
imp 4399 4463
= 8 4449
= 25 2921
imp 4657 89
all 4658
imp 4659 89
imp 4660 4656
= 4543 17
imp 4662 89
all 4663
imp 4664 89
imp 4665 191
imp 4666 89
imp 4661 4667
imp 4668 89
imp 4656 4669
all 4670
spec 2877 4404 3093
spec 4671 51 4672
spec 4655 2057 4673
+ 51 902
= 4675 1
+ 51 3687
= 1 4398
= 4398 1
+ 112 3560
+ 51 112
+ 127 4681
= 4682 1
= 4675 302
+ 1 127
= 128 4685
spec 15 112 3093
spec 4686 17 4687
refl 4403
law 4689
subst 4684 2057 3687 4688 4690
+ 127 302
+ 51 128
= 4692 4693
+ 435 8
+ 5 2148
= 4695 4696
all 4697
spec 34 112 3093
spec 4698 51 4699
spec 4694 17 4700
subst 4683 4403 4677 4691 4701
= 4398 128
refl 4404
law 4704
subst 4703 3558 3560 3566 4705
subst 4679 4680 4677 4702 4706
subst 4678 4404 4677 4707 4705
subst 4676 4677 4404 4708 4691
mp 4405 4674 4709
mp 4416 4654 4710
mp 3780 4397 4711
imp 3866 3683
imp 3873 191
imp 4714 89
imp 4713 4715
imp 4716 89
imp 3683 4717
= 8 1696
= 25 2127
imp 4720 89
all 4721
imp 4722 89
imp 4723 4719
= 2134 17
imp 4725 89
all 4726
imp 4727 89
imp 4728 191
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4719 4732
all 4733
spec 2877 2057 3093
spec 4734 17 4735
spec 4718 112 4736
= 1 902
refl 2057
law 4739
subst 4738 2057 3687 4688 4740
mp 3688 4737 4741
mp 3698 4712 4742
+ 632 112
= 302 4744
imp 4745 89
all 4746
imp 4747 89
= 4403 1465
imp 4748 4749
+ 4744 1
= 4751 51
imp 4752 89
all 4753
imp 4754 89
imp 4755 4412
imp 4756 89
imp 4750 4757
imp 4758 89
+ 913 590
= 302 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 2985
+ 4760 1
= 4766 51
imp 4767 89
all 4768
imp 4769 89
imp 4770 191
imp 4771 89
imp 4765 4772
imp 4773 89
imp 4774 2733
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 2812
imp 4780 89
imp 4781 89
imp 1104 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
+ 634 127
= 302 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 4745
+ 4791 1
= 4797 51
imp 4798 89
all 4799
imp 4800 89
imp 4801 191
imp 4802 89
imp 4796 4803
imp 4804 89
= 736 583
imp 4806 89
all 4807
imp 4808 89
imp 4809 191
= 1114 112
imp 4811 89
all 4812
imp 4813 89
= 1119 583
imp 1080 2230
imp 4816 89
imp 4817 89
imp 4815 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4814 4832
imp 4833 89
imp 4810 4834
imp 4835 89
imp 4836 2812
imp 4837 89
imp 4838 89
imp 1104 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4805 4847
imp 4790 4848
+ 1053 761
= 302 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 4761
+ 4850 1
= 4856 51
imp 4857 89
all 4858
imp 4859 89
imp 4860 191
imp 4861 89
imp 4855 4862
imp 4863 89
imp 4864 3497
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 2812
imp 4870 89
imp 4871 89
imp 1830 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 2990 89
all 4881
imp 4882 89
imp 4883 4792
+ 2989 1
= 4885 51
imp 4886 89
all 4887
imp 4888 89
imp 4889 191
imp 4890 89
imp 4884 4891
imp 4892 89
= 736 590
imp 4894 89
all 4895
imp 4896 89
imp 4897 191
= 2678 112
imp 4899 89
all 4900
imp 4901 89
= 2683 583
imp 1080 4034
imp 4904 89
imp 4905 89
imp 4903 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4902 4920
imp 4921 89
imp 4898 4922
imp 4923 89
imp 4924 2812
imp 4925 89
imp 4926 89
imp 1830 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4893 4935
imp 4880 4936
all 4937
+ 1521 583
= 302 4939
imp 4940 89
all 4941
imp 4942 89
+ 1053 435
= 302 4944
imp 4943 4945
+ 4939 1
= 4947 51
imp 4948 89
all 4949
imp 4950 89
imp 4951 191
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4955 2805
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 2812
imp 4961 89
imp 4962 89
imp 975 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
= 302 1588
imp 4972 89
all 4973
imp 4974 89
+ 844 17
= 302 4976
imp 4975 4977
+ 1588 1
= 4979 51
imp 4980 89
all 4981
imp 4982 89
imp 4983 191
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4987 2868
imp 4971 4988
all 4989
all 4990
spec 2873 369 3093
spec 4991 17 4992
spec 4938 1 4993
spec 4849 2057 4994
mp 3016 4995 3093
imp 4745 4805
= 8 4791
= 25 2989
imp 4999 89
all 5000
imp 5001 89
imp 5002 4998
= 4885 17
imp 5004 89
all 5005
imp 5006 89
imp 5007 191
imp 5008 89
imp 5003 5009
imp 5010 89
imp 4998 5011
all 5012
spec 2877 1465 3093
spec 5013 51 5014
spec 4997 2057 5015
= 1 4744
= 4744 1
+ 4681 17
+ 3062 112
= 5020 1
+ 3062 1
= 5022 4693
+ 51 5
+ 5024 1
+ 51 8
= 5025 5026
all 5027
spec 23 51 3093
spec 5028 112 5029
spec 5023 17 5030
subst 5021 4403 4677 4691 5031
= 4744 3563
= 632 1
spec 4686 51 4687
= 1 4448
= 4448 1
+ 127 0
s 5038
= 5039 193
add0 112
law 5041
refl 3574
law 5043
subst 5040 3573 112 5042 5044
addS 112 0
law 5046
subst 5037 3574 369 5045 5047
refl 3561
law 5049
subst 5036 3561 369 5048 5050
subst 5034 3561 4681 5035 5051
refl 1465
law 5053
subst 5033 369 4681 5052 5054
subst 5018 5019 4677 5032 5055
subst 5017 1465 4677 5056 5054
subst 4676 4677 1465 5057 4691
mp 4749 5016 5058
mp 4759 4996 5059
mp 3682 4743 5060
intro 5061
intro 5062
gen 5063
gen 5064
gen 5065
gen 5066
mp 3023 3600 5067
intro 5068
imp 2563 89
all 5070
= 25 435
imp 5072 89
all 5073
imp 5074 89
imp 5075 431
= 2148 17
imp 5077 89
all 5078
imp 5079 89
imp 5080 191
imp 5081 89
imp 5076 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
spec 898 17 3093
spec 5087 5 5088
= 25 18
= 13 42
= 5 17
imp 5091 5092
spec 46 1 3093
spec 45 5 5094
spec 5093 17 5095
= 135 1
= 1 2057
refl 18
law 5099
subst 5098 18 112 3093 5100
mp 2559 3093 3093
intro 5102
intro 5103
mp 2562 3093 5104
intro 5105
dne 5106
spec 1778 5 3093
mp 2553 5108 3093
intro 5109
mp 1780 5107 5110
subst 5097 112 18 5101 5111
mp 5090 5096 5112
subst 2394 1 5 5113 3093
mp 2558 3093 5114
intro 5115
gen 5116
mp 5071 5089 5117
intro 5118
dne 5119
intro 5120
gen 5121
gen 5122
gen 5123
mp 2878 5069 5124
intro 5125
imp 1009 89
all 5127
spec 888 17 3093
= 633 583
imp 5130 89
all 5131
imp 5132 89
imp 5133 191
= 1114 127
imp 5135 89
all 5136
imp 5137 89
= 1119 590
imp 1806 2230
imp 5140 89
imp 5141 89
imp 5139 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5138 5156
imp 5157 89
imp 5134 5158
imp 5159 89
imp 5160 2253
imp 5161 89
imp 5162 89
imp 1104 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 2810 89
all 5172
= 302 2153
imp 5174 89
all 5175
imp 5176 89
+ 590 17
= 302 5178
imp 5177 5179
+ 2153 1
= 5181 51
imp 5182 89
all 5183
imp 5184 89
imp 5185 191
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 2092
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
spec 2101 127 3093
spec 5197 112 5198
= 912 590
imp 5200 89
all 5201
imp 5202 89
imp 5203 191
= 2678 435
imp 5205 89
all 5206
imp 5207 89
= 2683 761
imp 1513 4034
imp 5210 89
imp 5211 89
imp 5209 5212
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
imp 5208 5226
imp 5227 89
imp 5204 5228
imp 5229 89
imp 5230 3999
imp 5231 89
imp 5232 89
imp 1830 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 127 70
imp 5242 89
imp 5160 5243
imp 5244 89
imp 5245 89
imp 940 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
spec 5239 5 3093
spec 5249 1 3093
mp 975 3093 3093
= 3560 1696
imp 2131 5255
imp 2138 2329
imp 5257 89
imp 5256 5258
imp 5259 89
imp 2676 2329
imp 2708 2336
imp 5262 89
imp 5263 89
imp 1268 5264
imp 5265 89
imp 5266 89
imp 2684 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 2682 5281
imp 5282 89
imp 5261 5283
imp 5284 89
imp 5285 89
imp 2672 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 2770 2804
imp 5291 5292
= 302 3612
imp 5294 89
all 5295
imp 5296 89
imp 5297 2657
+ 3612 1
= 5299 51
imp 5300 89
all 5301
imp 5302 89
imp 5303 191
imp 5304 89
imp 5298 5305
imp 5306 89
imp 3429 2329
imp 3472 2336
imp 5309 89
imp 5310 89
imp 1268 5311
imp 5312 89
imp 5313 89
imp 3437 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 3435 5328
imp 5329 89
imp 5308 5330
imp 5331 89
imp 5332 89
imp 5307 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 2672 2732
imp 5338 5339
all 5340
+ 904 127
= 302 5342
imp 5343 89
all 5344
imp 5345 89
= 302 1119
imp 5346 5347
+ 5342 1
= 5349 51
imp 5350 89
all 5351
imp 5352 89
imp 5353 191
imp 5354 89
imp 5348 5355
imp 5356 89
imp 5357 2610
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5347 89
all 5363
imp 5364 89
+ 761 17
= 302 5366
imp 5365 5367
+ 1119 1
= 5369 51
imp 5370 89
all 5371
imp 5372 89
imp 5373 191
imp 5374 89
imp 5368 5375
imp 5376 89
imp 5377 2091
imp 5362 5378
all 5379
all 5380
spec 2620 435 3093
spec 5381 127 5382
spec 5341 1 5383
spec 5293 17 5384
mp 2810 5385 3093
mp 5260 5386 3093
mp 2857 3093 5387
imp 5307 3497
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 3999
imp 5394 89
imp 5395 89
imp 1830 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 302 3792
imp 5405 89
all 5406
imp 5407 89
imp 5408 5294
+ 3792 1
= 5410 51
imp 5411 89
all 5412
imp 5413 89
imp 5414 191
imp 5415 89
imp 5409 5416
imp 5417 89
= 7 794
imp 5419 89
all 5420
imp 5421 89
imp 5422 1471
+ 794 1
= 5424 5
imp 5425 89
all 5426
imp 5427 89
+ 1166 112
= 5429 127
= 169 4118
imp 5431 89
all 5432
imp 5433 89
imp 5434 286
all 5435
all 5436
s 1121
* 5438 5
s 5439
= 633 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 127
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
imp 5453 89
imp 5437 5454
imp 5455 89
imp 5456 89
imp 247 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 1554
imp 5466 89
imp 5467 89
imp 1268 5468
imp 5469 89
imp 5470 89
imp 5430 5471
imp 5472 89
imp 5473 89
all 5474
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
imp 5428 5485
imp 5486 89
imp 5423 5487
imp 5488 89
imp 5489 89
imp 5418 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
= 583 59
imp 5496 89
imp 5495 5497
imp 5498 89
imp 5499 89
imp 1548 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 2738 5242
imp 940 5509
imp 5508 5510
= 302 3936
imp 5512 89
all 5513
imp 5514 89
imp 5515 5405
+ 3936 1
= 5517 51
imp 5518 89
all 5519
imp 5520 89
imp 5521 191
imp 5522 89
imp 5516 5523
imp 5524 89
= 7 904
imp 5526 89
all 5527
imp 5528 89
imp 5529 1471
+ 904 1
= 5531 5
imp 5532 89
all 5533
imp 5534 89
+ 1129 112
= 5536 127
= 169 4262
imp 5538 89
all 5539
imp 5540 89
imp 5541 286
all 5542
all 5543
s 3333
* 5545 5
s 5546
= 633 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 127
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 89
imp 5544 5561
imp 5562 89
imp 5563 89
imp 247 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 1554
imp 5573 89
imp 5574 89
imp 1268 5575
imp 5576 89
imp 5577 89
imp 5537 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5535 5592
imp 5593 89
imp 5530 5594
imp 5595 89
imp 5596 89
imp 5525 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
= 590 59
imp 5603 89
imp 5602 5604
imp 5605 89
imp 5606 89
imp 2178 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5393 3998
imp 1830 5616
imp 5615 5617
all 5618
= 302 3622
imp 5620 89
all 5621
imp 5622 89
imp 5623 5512
+ 3622 1
= 5625 51
imp 5626 89
all 5627
imp 5628 89
imp 5629 191
imp 5630 89
imp 5624 5631
imp 5632 89
= 7 1045
imp 5634 89
all 5635
imp 5636 89
imp 5637 1471
+ 1045 1
= 5639 5
imp 5640 89
all 5641
imp 5642 89
+ 1158 112
= 5644 127
v n19
= 169 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 286
all 5651
all 5652
s 4118
* 5654 5
s 5655
= 633 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 127
= 17 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
imp 5669 89
imp 5653 5670
imp 5671 89
imp 5672 89
imp 247 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 1554
imp 5682 89
imp 5683 89
imp 1268 5684
imp 5685 89
imp 5686 89
imp 5645 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5643 5701
imp 5702 89
imp 5638 5703
imp 5704 89
imp 5705 89
imp 5633 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 2253
imp 5712 89
imp 5713 89
imp 1194 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5495 2209
imp 1548 5723
imp 5722 5724
all 5725
all 5726
+ 1129 590
= 302 5728
imp 5729 89
all 5730
imp 5731 89
+ 1166 583
= 302 5733
imp 5732 5734
+ 5728 1
= 5736 51
imp 5737 89
all 5738
imp 5739 89
imp 5740 191
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 2733
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 2253
imp 5750 89
imp 5751 89
imp 1104 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
+ 1045 435
= 302 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 5343
+ 5761 1
= 5767 51
imp 5768 89
all 5769
imp 5770 89
imp 5771 191
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 2203
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 2209
imp 2126 5781
imp 5760 5782
all 5783
all 5784
all 5785
spec 2756 435 3093
spec 5786 127 5787
spec 5727 112 5788
spec 5619 5 5789
spec 5511 1 5790
mp 5404 5791 3093
mp 975 5792 3093
mp 2810 5793 3093
mp 2811 5388 5794
intro 5795
mp 2859 5254 5796
intro 5797
mp 2862 5253 5798
intro 5799
mp 5251 5252 5800
intro 5801
mp 5241 3093 5802
intro 5803
gen 5804
mp 5173 5199 5805
intro 5806
dne 5807
mp 5171 3093 5808
intro 5809
gen 5810
mp 5128 5129 5811
intro 5812
dne 5813
intro 5814
intro 5815
gen 5816
gen 5817
gen 5818
gen 5819
mp 2874 5126 5820
intro 5821
= 112 69
= 127 419
= 435 1
* 127 112
= 64 5826
= 1 17
+ 844 1
= 5829 915
imp 5830 89
all 5831
imp 5832 89
+ 920 583
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 911 5842
imp 5843 89
imp 5844 89
imp 247 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
= 736 1055
imp 5854 89
all 5855
imp 5856 89
+ 1060 112
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 1052 5866
imp 5867 89
imp 5868 89
imp 247 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 3096
imp 1080 5878
= 736 1523
imp 5880 89
all 5881
imp 5882 89
+ 1528 112
= 17 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
imp 5891 89
imp 1520 5892
imp 5893 89
imp 5894 89
imp 247 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 104
imp 1548 5904
all 5905
spec 1451 435 3093
spec 5906 5 5907
spec 5879 112 5908
mp 1104 5909 3093
mp 5853 5910 3093
refl 5
law 5912
subst 5828 5 112 5911 5913
= 3920 5826
= 1 5
imp 2676 3694
* 59 590
= 5918 17
imp 5919 89
imp 1009 5920
imp 5921 89
imp 5922 89
imp 2708 5923
imp 5924 89
imp 5925 89
imp 1268 5926
imp 5927 89
imp 5928 89
imp 2684 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 2682 5943
imp 5944 89
imp 5917 5945
imp 5946 89
imp 5947 89
imp 2672 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5393 104
imp 5338 5954
imp 5422 2329
imp 5465 2336
imp 5957 89
imp 5958 89
imp 1268 5959
imp 5960 89
imp 5961 89
imp 5430 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5428 5976
imp 5977 89
imp 5956 5978
imp 5979 89
imp 5980 89
imp 5418 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5495 104
imp 5986 5987
all 5988
+ 1045 127
= 302 5990
imp 5991 89
all 5992
imp 5993 89
= 302 2683
imp 5994 5995
+ 5990 1
= 5997 51
imp 5998 89
all 5999
imp 6000 89
imp 6001 191
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 2610
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6005 2644
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 104
imp 6010 6016
all 6017
all 6018
spec 2654 583 3093
spec 6019 435 6020
spec 5989 1 6021
spec 5955 17 6022
mp 2738 6023 3093
mp 5953 6024 3093
refl 1
law 6026
subst 5916 1 17 6025 6027
refl 419
law 6029
subst 5915 17 1 6028 6030
subst 5827 112 5 5914 6031
subst 5825 59 419 6032 3093
intro 6033
mp 2252 3093 3093
intro 6035
intro 6036
mp 2739 3093 6037
intro 6038
dne 6039
mp 2252 6034 6040
intro 6041
mp 2738 3093 3093
intro 6043
intro 6044
mp 2739 3093 6045
intro 6046
dne 6047
mp 2738 6042 6048
intro 6049
mp 2740 3093 3093
intro 6051
intro 6052
mp 2742 3093 6053
intro 6054
dne 6055
mp 2740 6050 6056
intro 6057
mp 1104 3093 3093
intro 6059
intro 6060
mp 2742 3093 6061
intro 6062
dne 6063
mp 1104 6058 6064
intro 6065
mp 2743 6066 3093
mp 5824 3093 6067
intro 6068
gen 6069
mp 2745 3093 6070
intro 6071
dne 6072
mp 5823 3093 6073
intro 6074
gen 6075
mp 2748 3093 6076
intro 6077
dne 6078
intro 6079
intro 6080
intro 6081
gen 6082
gen 6083
gen 6084
gen 6085
gen 6086
mp 2757 5822 6087
intro 6088
imp 582 3694
= 2153 435
imp 2178 5923
imp 6092 89
imp 6093 89
imp 940 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 5080 6111
imp 6112 89
imp 6090 6113
imp 6114 89
imp 582 191
imp 940 2836
imp 6117 89
imp 6118 89
imp 6091 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 5080 6133
imp 6134 89
imp 6116 6135
imp 6136 89
= 112 1
imp 6137 6138
imp 6115 6139
imp 4809 1471
imp 1080 2783
imp 6142 89
imp 6143 89
imp 4815 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 4814 6158
imp 6159 89
imp 6141 6160
imp 6161 89
imp 4836 104
imp 6162 6163
all 6164
spec 1884 1 3093
spec 1883 112 6166
spec 6165 17 6167
spec 6140 5 6168
mp 2609 6169 3093
imp 2146 2329
imp 2178 2336
imp 6172 89
imp 6173 89
imp 1268 6174
imp 6175 89
imp 6176 89
imp 2154 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 2152 6191
imp 6192 89
imp 6171 6193
imp 6194 89
imp 6195 89
imp 2142 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 2774 3694
imp 1194 5923
imp 6203 89
imp 6204 89
imp 1268 6205
imp 6206 89
imp 6207 89
imp 2780 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 2779 6222
imp 6223 89
imp 6202 6224
imp 6225 89
imp 6226 89
imp 2770 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 2142 6195
imp 6232 6233
all 5293
+ 794 127
= 302 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 5174
+ 6236 1
= 6242 51
imp 6243 89
all 6244
imp 6245 89
imp 6246 191
imp 6247 89
imp 6241 6248
imp 6249 89
imp 6250 2610
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 5189 2091
imp 6255 6256
all 6257
all 6258
spec 2620 127 3093
spec 6259 112 6260
spec 6235 5 6261
spec 6234 1 6262
mp 6201 6263 3093
mp 2582 6264 3093
mp 2643 6170 6265
intro 6266
mp 2609 3093 3093
intro 6268
intro 6269
mp 2611 3093 6270
intro 6271
dne 6272
mp 2609 6267 6273
intro 6274
mp 2582 3093 3093
intro 6276
intro 6277
mp 2611 3093 6278
intro 6279
dne 6280
mp 2582 6275 6281
intro 6282
mp 2612 6283 3093
mp 37 3093 6284
intro 6285
gen 6286
mp 2614 3093 6287
intro 6288
dne 6289
intro 6290
intro 6291
gen 6292
gen 6293
gen 6294
gen 6295
mp 2655 6089 6296
intro 6297
= 169 127
imp 6299 89
all 6300
imp 6301 89
imp 6302 2329
= 128 17
imp 6304 89
all 6305
imp 6306 89
= 1477 435
imp 940 2339
imp 6309 89
imp 6310 89
imp 6308 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6307 6325
imp 6326 89
imp 6303 6327
imp 6328 89
imp 2146 3694
imp 1268 6094
imp 6331 89
imp 6332 89
imp 2154 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 2152 6347
imp 6348 89
imp 6330 6349
imp 6350 89
= 5024 902
imp 2572 6352
imp 2578 1471
imp 6354 89
imp 6353 6355
imp 6356 89
= 5024 1696
imp 2131 6358
imp 2138 1471
imp 6360 89
imp 6359 6361
imp 6362 89
imp 2142 104
imp 6363 6364
= 5024 2127
imp 2760 6366
imp 2766 1471
imp 6368 89
imp 6367 6369
imp 6370 89
imp 2770 104
imp 6371 6372
all 6373
= 113 2656
imp 6375 89
all 6376
imp 6377 89
= 18 2661
imp 6378 6379
= 2664 112
imp 6381 89
all 6382
imp 6383 89
imp 6384 1471
imp 6385 89
imp 6380 6386
imp 6387 89
= 25 2661
imp 6378 6389
imp 6384 191
imp 6391 89
imp 6390 6392
imp 6393 89
imp 6394 104
imp 6388 6395
all 6396
all 6397
spec 2568 902 3093
spec 6398 51 6399
spec 6374 1 6400
spec 6365 5 6401
mp 2582 6402 3093
mp 6357 6403 3093
subst 6351 1 5 6404 3093
intro 6405
mp 2609 6406 6273
intro 6407
mp 2582 6408 6281
intro 6409
mp 2612 6410 3093
mp 6329 3093 6411
intro 6412
gen 6413
mp 2614 3093 6414
intro 6415
dne 6416
intro 6417
intro 6418
gen 6419
gen 6420
gen 6421
gen 6422
mp 2621 6298 6423
intro 6424
imp 132 89
= 18 25
= 3563 13
= 112 5
imp 6428 6429
all 6430
spec 46 5 3093
spec 6431 1 6432
spec 44 17 6433
= 2057 1
= 1 135
imp 2152 89
= 8 435
imp 6438 89
all 6439
imp 6440 89
imp 6437 6441
spec 206 112 3093
spec 6442 17 6443
mp 6426 6444 3093
mp 1780 5107 6445
refl 25
law 6447
subst 6436 25 112 6446 6448
mp 2554 3093 3093
intro 6450
intro 6451
mp 2557 3093 6452
intro 6453
dne 6454
mp 1780 6455 6445
subst 6435 112 25 6449 6456
mp 6427 6434 6457
mp 104 3093 6458
intro 6459
mp 2560 3093 3093
intro 6461
intro 6462
mp 2562 3093 6463
intro 6464
dne 6465
mp 132 6466 3093
subst 5916 1 0 6467 6027
mp 2555 3093 3093
intro 6469
intro 6470
mp 2557 3093 6471
intro 6472
dne 6473
mp 132 6474 3093
subst 3096 0 1 6468 6475
mp 104 3093 6476
intro 6477
mp 6426 6460 6478
intro 6479
dne 6480
intro 6481
intro 6482
gen 6483
gen 6484
gen 6485
gen 6486
mp 2569 6425 6487
intro 6488
= 736 950
imp 6490 89
all 6491
imp 6492 89
+ 955 112
= 17 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 6501 89
imp 947 6502
imp 6503 89
imp 6504 89
imp 247 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
spec 888 112 3093
imp 2251 89
all 6517
+ 913 1
= 6519 17
imp 6520 89
all 6521
imp 6522 89
imp 6523 191
= 25 761
imp 6525 89
all 6526
imp 6527 89
= 1043 1045
= 912 3447
imp 6530 89
all 6531
imp 6532 89
+ 3452 435
= 17 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6533 6539
imp 6540 89
imp 6541 89
imp 3444 6542
imp 6543 89
imp 6544 89
imp 247 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 1745
imp 6554 89
imp 6555 89
imp 6529 6556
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
imp 6567 89
all 6568
imp 6569 89
imp 6528 6570
imp 6571 89
imp 6524 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
spec 2051 435 3093
spec 6577 127 6578
= 6519 2886
imp 6580 89
all 6581
imp 6582 89
imp 6583 191
= 3151 761
imp 6585 89
all 6586
imp 6587 89
= 3156 1045
imp 6553 3976
imp 6590 89
imp 6591 89
imp 6589 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6588 6606
imp 6607 89
imp 6584 6608
imp 6609 89
imp 6610 89
all 6611
+ 1053 1
= 6613 17
imp 6614 89
all 6615
imp 6616 89
imp 6617 191
= 25 794
imp 6619 89
all 6620
imp 6621 89
= 1043 1166
= 912 5440
imp 6624 89
all 6625
imp 6626 89
+ 5445 435
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 6635 89
imp 5437 6636
imp 6637 89
imp 6638 89
imp 247 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 1745
imp 6648 89
imp 6649 89
imp 6623 6650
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
imp 6622 6664
imp 6665 89
imp 6618 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
spec 2051 583 3093
spec 6671 2920 6672
= 435 5826
= 583 1
* 844 17
* 6676 1
* 948 112
* 6678 5
= 6679 1
* 1 844
* 17 6681
* 5 948
* 112 6683
= 6684 1
* 5 127
* 17 6686
* 435 127
= 1 6688
* 435 1
* 17 435
* 112 6691
= 6690 6692
= 1 127
= 6519 590
imp 6695 89
all 6696
imp 6697 89
imp 6698 1471
= 2678 761
imp 6700 89
all 6701
imp 6702 89
= 2683 1045
imp 6553 2711
imp 6705 89
imp 6706 89
imp 6704 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6703 6721
imp 6722 89
imp 6699 6723
imp 6724 89
+ 1521 1
= 6726 794
imp 6727 89
all 6728
imp 6729 89
imp 6730 191
= 5424 904
imp 6732 89
all 6733
imp 6734 89
= 5429 1129
= 912 5547
imp 6737 89
all 6738
imp 6739 89
+ 5552 435
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 5544 6749
imp 6750 89
imp 6751 89
imp 247 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 5465 1628
imp 6761 89
imp 6762 89
imp 6760 6763
imp 6764 89
imp 6765 89
imp 6736 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6735 6780
imp 6781 89
imp 6731 6782
imp 6783 89
imp 6784 3999
imp 6785 89
imp 6786 89
imp 2178 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
+ 1486 1
= 6796 904
imp 6797 89
all 6798
imp 6799 89
imp 6800 191
= 5531 1045
imp 6802 89
all 6803
imp 6804 89
= 5536 1158
= 912 5656
imp 6807 89
all 6808
imp 6809 89
+ 5661 435
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 89
imp 5653 6819
imp 6820 89
imp 6821 89
imp 247 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 5572 1628
imp 6831 89
imp 6832 89
imp 6830 6833
imp 6834 89
imp 6835 89
imp 6806 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6805 6850
imp 6851 89
imp 6801 6852
imp 6853 89
imp 6854 5497
imp 6855 89
imp 6856 89
imp 1194 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
= 5829 1523
imp 6866 89
all 6867
imp 6868 89
+ 1528 583
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
imp 1520 6878
imp 6879 89
imp 6880 89
imp 247 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
= 6613 761
imp 6890 89
all 6891
imp 6892 89
imp 6893 191
= 3431 794
imp 6895 89
all 6896
imp 6897 89
= 3436 1166
imp 6647 4212
imp 6900 89
imp 6901 89
imp 6899 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6898 6916
imp 6917 89
imp 6894 6918
imp 6919 89
= 127 324
imp 6920 6921
imp 6889 6922
imp 6865 6923
+ 1167 1
= 6925 1045
imp 6926 89
all 6927
imp 6928 89
imp 6929 191
= 5639 1166
imp 6931 89
all 6932
imp 6933 89
= 5644 1121
v n20
= 169 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 286
all 6941
all 6942
s 4262
* 6944 5
s 6945
= 912 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 435
= 17 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6959 89
imp 6943 6960
imp 6961 89
imp 6962 89
imp 247 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 5681 1628
imp 6972 89
imp 6973 89
imp 6971 6974
imp 6975 89
imp 6976 89
imp 6935 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6934 6991
imp 6992 89
imp 6930 6993
imp 6994 89
imp 6995 5604
imp 6996 89
imp 6997 89
imp 2708 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 6784 3998
imp 2178 7007
imp 7006 7008
all 7009
+ 1130 1
= 7011 1166
imp 7012 89
all 7013
imp 7014 89
imp 7015 191
+ 1166 1
= 7017 1129
imp 7018 89
all 7019
imp 7020 89
+ 1121 112
= 7022 3333
v n21
= 169 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 286
all 7029
all 7030
s 5646
* 7032 5
s 7033
= 912 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 435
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
imp 247 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
= 633 6946
imp 7060 89
all 7061
imp 7062 89
+ 6951 127
= 17 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
imp 7071 89
imp 6943 7072
imp 7073 89
imp 7074 89
imp 247 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 1628
imp 7084 89
imp 7085 89
imp 7059 7086
imp 7087 89
imp 7088 89
imp 7023 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7021 7103
imp 7104 89
imp 7016 7105
imp 7106 89
imp 7107 2253
imp 7108 89
imp 7109 89
imp 3472 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 6854 2209
imp 1194 7119
imp 7118 7120
all 7121
all 7122
+ 3445 1
= 7124 583
imp 7125 89
all 7126
imp 7127 89
imp 7128 191
= 1114 1158
imp 7130 89
all 7131
imp 7132 89
= 1119 4118
v n22
= 169 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 286
all 7140
all 7141
s 6936
* 7143 5
s 7144
= 912 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 435
= 17 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
imp 7158 89
imp 7142 7159
imp 7160 89
imp 7161 89
imp 247 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 2230
imp 7171 89
imp 7172 89
imp 7134 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7133 7187
imp 7188 89
imp 7129 7189
imp 7190 89
imp 7191 2253
imp 7192 89
imp 7193 89
imp 1104 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
= 6925 127
imp 7203 89
all 7204
imp 7205 89
imp 7206 191
= 128 1166
imp 7208 89
all 7209
imp 7210 89
= 1477 1121
imp 6971 2268
imp 7213 89
imp 7214 89
imp 7212 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7211 7229
imp 7230 89
imp 7207 7231
imp 7232 89
imp 7233 2209
imp 2126 7234
imp 7202 7235
all 7236
all 7237
all 7238
spec 2296 590 3093
spec 7239 583 7240
spec 7123 112 7241
spec 7010 17 7242
spec 6924 5 7243
mp 6795 7244 3093
mp 1080 7245 3093
mp 6725 7246 3093
refl 112
law 7248
subst 6694 112 69 7247 7249
* 435 419
= 7251 1
* 17 127
* 5 7253
= 1 6692
= 6692 1
* 5 17
* 7257 127
* 17 112
* 7259 1
* 17 324
= 7260 7261
* 148 1
* 112 59
= 7263 7264
all 7265
spec 86 5 3093
spec 7266 17 7267
spec 7262 127 7268
* 69 127
* 419 435
* 1 435
= 7271 7272
* 1 112
= 324 7274
spec 66 17 3093
spec 7275 5 7276
refl 7270
law 7278
subst 7273 69 7257 7277 7279
= 1 7271
* 419 1
* 112 70
= 7282 7283
* 127 5
* 7285 1
* 127 59
= 7286 7287
all 7288
spec 86 17 3093
spec 7289 5 7290
spec 7284 127 7291
subst 7281 7270 6687 7292 7279
subst 7256 7270 7258 7280 7293
subst 7256 7258 7254 7269 7294
refl 6687
law 7296
subst 7255 6687 7254 7295 7297
* 127 7257
* 435 7259
= 7300 1
* 5 146
* 435 112
* 17 7303
= 7304 70
= 6690 7272
spec 66 127 3093
spec 7306 17 7307
refl 7302
law 7309
subst 7305 146 7253 7308 7310
* 6686 17
* 6691 1
* 17 6690
= 7313 7314
spec 7266 127 7267
spec 7315 17 7316
* 7285 17
* 435 17
* 7319 112
= 7320 7274
spec 7306 5 7307
refl 7318
law 7323
subst 7321 7285 6686 7322 7324
= 1 7320
* 7319 1
* 435 70
= 7327 7328
* 583 5
* 7330 1
* 583 59
= 7331 7332
all 7333
spec 86 127 3093
spec 7334 5 7335
spec 7329 17 7336
subst 7326 7318 7299 7337 7324
subst 7301 7318 7312 7325 7338
subst 7301 7312 7302 7317 7339
subst 7301 7302 7254 7311 7340
= 7251 6690
* 127 69
refl 7343
law 7344
subst 7342 69 7257 7277 7345
subst 7252 7299 7254 7341 7346
subst 7252 7254 6687 7298 7347
subst 6693 69 112 7250 7348
refl 5826
law 7350
subst 6689 5826 6687 7349 7351
= 6684 324
+ 583 127
= 7354 590
imp 6703 7355
= 3431 590
imp 7357 89
all 7358
imp 7359 89
imp 7360 1112
imp 7361 89
imp 7356 7362
imp 7363 89
= 6519 948
imp 7365 89
all 7366
imp 7367 89
imp 7368 191
= 1107 761
imp 7370 89
all 7371
imp 7372 89
+ 1521 112
= 7374 1045
= 169 5438
imp 7376 89
all 7377
imp 7378 89
imp 7379 286
all 7380
all 7381
s 1130
* 7383 5
s 7384
= 633 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 127
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
imp 7398 89
imp 7382 7399
imp 7400 89
imp 7401 89
imp 247 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 1628
imp 7411 89
imp 7412 89
imp 6553 7413
imp 7414 89
imp 7415 89
imp 7375 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7373 7430
imp 7431 89
imp 7369 7432
imp 7433 89
imp 6893 2329
imp 6647 5311
imp 7436 89
imp 7437 89
imp 6899 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 6898 7452
imp 7453 89
imp 7435 7454
imp 7455 89
= 6613 913
imp 7457 89
all 7458
imp 7459 89
imp 7460 1471
= 6519 794
imp 7462 89
all 7463
imp 7464 89
+ 1486 112
= 7466 1166
= 169 5545
imp 7468 89
all 7469
imp 7470 89
imp 7471 286
all 7472
all 7473
s 3445
* 7475 5
s 7476
= 633 7477
imp 7478 89
all 7479
imp 7480 89
* 1 7477
+ 7482 127
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7481 7488
imp 7489 89
imp 7490 89
imp 7474 7491
imp 7492 89
imp 7493 89
imp 247 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 1554
imp 7503 89
imp 7504 89
imp 6647 7505
imp 7506 89
imp 7507 89
imp 7467 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7465 7522
imp 7523 89
imp 7461 7524
imp 7525 89
imp 6898 6700
= 5424 761
imp 7528 89
all 7529
imp 7530 89
imp 7531 191
imp 7532 89
imp 7527 7533
imp 7534 89
= 6683 70
imp 7535 7536
imp 7526 7537
imp 7456 7538
imp 6730 3694
imp 5465 5923
imp 7541 89
imp 7542 89
imp 6760 7543
imp 7544 89
imp 7545 89
imp 6736 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 6735 7560
imp 7561 89
imp 7540 7562
imp 7563 89
= 6726 1053
imp 7565 89
all 7566
imp 7567 89
imp 7568 1471
= 6613 904
imp 7570 89
all 7571
imp 7572 89
+ 1167 112
= 7574 1129
= 169 5654
imp 7576 89
all 7577
imp 7578 89
imp 7579 286
all 7580
all 7581
s 5438
* 7583 5
s 7584
= 633 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 127
= 17 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
imp 7598 89
imp 7582 7599
imp 7600 89
imp 7601 89
imp 247 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 1554
imp 7611 89
imp 7612 89
imp 6760 7613
imp 7614 89
imp 7615 89
imp 7575 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7573 7630
imp 7631 89
imp 7569 7632
imp 7633 89
imp 6735 6895
= 5531 794
imp 7636 89
all 7637
imp 7638 89
imp 7639 191
imp 7640 89
imp 7635 7641
imp 7642 89
* 5 913
= 7644 324
imp 7643 7645
imp 7634 7646
imp 7564 7647
all 7648
imp 6800 2329
imp 5572 2336
imp 7651 89
imp 7652 89
imp 6830 7653
imp 7654 89
imp 7655 89
imp 6806 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 6805 7670
imp 7671 89
imp 7650 7672
imp 7673 89
= 6796 1521
imp 7675 89
all 7676
imp 7677 89
imp 7678 1471
= 6726 1045
imp 7680 89
all 7681
imp 7682 89
+ 1130 112
= 7684 1158
= 169 6944
imp 7686 89
all 7687
imp 7688 89
imp 7689 286
all 7690
all 7691
s 5545
* 7693 5
s 7694
= 633 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 127
= 17 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
imp 7708 89
imp 7692 7709
imp 7710 89
imp 7711 89
imp 247 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 1554
imp 7721 89
imp 7722 89
imp 6830 7723
imp 7724 89
imp 7725 89
imp 7685 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7683 7740
imp 7741 89
imp 7679 7742
imp 7743 89
imp 6805 6732
= 5639 904
imp 7746 89
all 7747
imp 7748 89
imp 7749 191
imp 7750 89
imp 7745 7751
imp 7752 89
* 5 1053
= 7754 70
imp 7753 7755
imp 7744 7756
imp 7674 7757
all 7758
all 7759
imp 7206 2329
imp 6971 2339
imp 7762 89
imp 7763 89
imp 7212 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7211 7778
imp 7779 89
imp 7761 7780
imp 7781 89
= 6925 632
imp 7783 89
all 7784
imp 7785 89
imp 7786 1471
= 633 1166
imp 7788 89
all 7789
imp 7790 89
= 1588 1121
imp 6971 2364
imp 7793 89
imp 7794 89
imp 7792 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7791 7809
imp 7810 89
imp 7787 7811
imp 7812 89
= 113 1045
imp 7211 7814
= 7017 127
imp 7816 89
all 7817
imp 7818 89
imp 7819 191
imp 7820 89
imp 7815 7821
imp 7822 89
imp 7823 2396
imp 7813 7824
imp 7782 7825
all 7826
all 7827
all 7828
spec 2403 590 3093
spec 7829 583 7830
spec 7760 5 7831
spec 7649 1 7832
spec 7539 127 7833
mp 6725 7834 3093
= 6613 5
imp 7836 89
all 7837
imp 7838 89
imp 7839 1471
= 8 794
imp 7841 89
all 7842
imp 7843 89
= 902 1166
imp 975 1554
imp 7846 89
imp 7847 89
imp 6647 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7844 7865
imp 7866 89
imp 7840 7867
imp 7868 89
= 2886 1
= 1 948
= 948 1
+ 1 590
= 2678 7873
spec 15 583 3093
spec 7874 51 7875
= 1 2886
+ 583 0
s 7878
+ 590 0
s 7880
= 7881 193
add0 583
law 7883
refl 7879
law 7885
subst 7882 7878 583 7884 7886
addS 583 0
law 7888
subst 7870 7879 844 7887 7889
refl 2442
law 7891
subst 7877 2442 844 7890 7892
subst 7872 2442 3024 7876 7893
refl 844
law 7895
subst 7871 844 3024 7894 7896
subst 7870 3024 844 7897 7876
subst 7869 2442 844 7898 3093
mp 7434 7835 7899
mp 7364 7900 3093
refl 6682
law 7902
subst 7353 6681 6686 7901 7903
subst 6685 6687 5826 7352 7904
* 1 17
* 17 583
* 1 7907
+ 7906 7908
= 1 6684
* 1 583
+ 1 7911
* 17 7912
* 5 590
+ 5 7914
* 112 7915
= 7916 1
* 17 7911
+ 70 7918
* 112 7914
+ 148 7920
= 7921 1
+ 7906 7918
* 5 112
+ 7924 7920
+ 7924 1
= 7925 7926
= 7920 1
* 7906 583
* 7924 1
* 5 324
= 7930 7931
spec 86 1 3093
spec 85 17 7933
spec 7932 583 7934
* 70 583
* 148 590
* 1 590
= 7937 7938
spec 7275 1 7276
refl 7936
law 7941
subst 7939 70 7906 7940 7942
= 1 7937
spec 7289 1 7290
spec 7265 583 7945
subst 7944 7936 7918 7946 7942
subst 7928 7936 7929 7943 7947
subst 7928 7929 7908 7935 7948
refl 7923
law 7950
subst 7927 7918 7908 7949 7951
+ 1 7920
= 7921 7953
refl 7919
law 7955
subst 7954 70 7906 7940 7956
subst 7922 7923 7909 7952 7957
* 112 8
+ 148 324
= 7959 7960
* 127 8
+ 7285 3920
= 7962 7963
all 7964
spec 74 17 3093
spec 7965 1 7966
spec 7961 7911 7967
subst 7917 7919 7909 7958 7968
= 6683 1
* 1 3024
* 5 3236
= 7972 1
+ 52 7911
* 5 51
+ 7975 7914
+ 1 7914
= 7976 7977
spec 53 1 3093
refl 7974
law 7980
subst 7978 52 1 7979 7981
* 5 302
+ 7975 59
= 7983 7984
spec 74 1 3093
spec 73 51 7986
spec 7985 583 7987
subst 7973 7974 7912 7982 7988
= 6683 59
refl 6681
law 7991
subst 7990 844 3024 7894 7992
subst 7970 7971 7912 7989 7993
subst 7353 6681 7912 7994 7903
subst 6685 7913 7909 7969 7995
subst 7910 6682 7909 7996 7903
+ 17 7907
* 7998 1
* 112 590
+ 112 8000
* 8001 5
= 8002 1
* 7907 1
+ 70 8004
* 8000 5
+ 148 8006
= 8007 1
+ 7906 8004
+ 7924 8006
= 8010 7926
= 8006 1
* 583 1
* 17 8013
* 590 5
* 112 8015
= 8016 324
* 590 1
= 8018 7938
spec 66 583 3093
spec 8019 1 8020
refl 8014
law 8022
subst 8017 8013 7911 8021 8023
* 8000 1
* 112 8018
= 8025 8026
spec 7289 583 7290
spec 8027 1 8028
subst 8012 8014 7918 8024 8029
subst 8012 7918 7908 7949 8030
refl 8009
law 8032
subst 8011 8004 7908 8031 8033
+ 1 8006
= 8007 8035
refl 8005
law 8037
subst 8036 70 7906 7940 8038
subst 8008 8009 7909 8034 8039
* 8001 1
+ 324 8025
= 8041 8042
* 4011 1
+ 3920 59
= 8044 8045
all 8046
spec 80 17 3093
spec 8047 7907 8048
spec 8043 1 8049
subst 8003 8005 7909 8040 8050
= 6679 64
= 6678 1
* 3024 17
* 3236 112
= 8055 1
* 51 17
* 583 17
+ 8057 8058
* 51 112
* 590 112
+ 8060 8061
= 8062 1
+ 17 8058
+ 112 8061
= 8065 113
spec 8019 17 8020
refl 8064
law 8068
subst 8066 8058 7907 8067 8069
+ 1 8061
= 8062 8071
spec 56 17 3093
refl 8059
law 8074
subst 8072 8057 17 8073 8075
subst 8063 8064 7998 8070 8076
* 3236 1
+ 55 8018
= 8078 8079
* 5024 1
+ 55 59
= 8081 8082
all 8083
spec 80 51 3093
spec 8084 583 8085
spec 8080 17 8086
subst 8056 8059 7998 8077 8087
= 6678 7274
refl 6676
law 8090
subst 8089 844 3024 7894 8091
subst 8053 8054 7998 8088 8092
refl 6677
law 8094
subst 8052 6676 7998 8093 8095
subst 6680 7999 7909 8051 8096
subst 6680 7909 6682 7997 8097
subst 6680 6682 5826 7905 8098
* 1053 435
s 8100
+ 8101 1
= 8102 3280
imp 8103 89
all 8104
imp 8105 89
+ 3285 8100
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 89
imp 3277 8115
imp 8116 89
imp 8117 89
imp 247 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
= 6726 2453
imp 8127 89
all 8128
imp 8129 89
imp 8130 191
+ 2453 1
= 8132 904
imp 8133 89
all 8134
imp 8135 89
+ 2464 112
= 8137 1129
+ 4118 51
= 169 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 286
all 8144
all 8145
s 3158
* 8147 5
s 8148
= 633 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 127
= 17 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
imp 8162 89
imp 8146 8163
imp 8164 89
imp 8165 89
imp 247 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 1628
imp 8175 89
imp 8176 89
imp 6760 8177
imp 8178 89
imp 8179 89
imp 8138 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8136 8194
imp 8195 89
imp 8131 8196
imp 8197 89
imp 8198 5604
imp 8199 89
imp 8200 89
imp 3745 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
= 6796 2405
imp 8210 89
all 8211
imp 8212 89
imp 8213 191
+ 2405 1
= 8215 1045
imp 8216 89
all 8217
imp 8218 89
+ 3166 112
= 8220 1158
+ 4262 51
= 169 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 286
all 8227
all 8228
s 3334
* 8230 5
s 8231
= 633 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 127
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
imp 8245 89
imp 8229 8246
imp 8247 89
imp 8248 89
imp 247 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 1628
imp 8258 89
imp 8259 89
imp 6830 8260
imp 8261 89
imp 8262 89
imp 8221 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8219 8277
imp 8278 89
imp 8214 8279
imp 8280 89
= 761 59
imp 8282 89
imp 8281 8283
imp 8284 89
imp 8285 89
imp 2492 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
* 1521 583
s 8295
+ 8296 1
= 8297 4080
imp 8298 89
all 8299
imp 8300 89
+ 4085 8295
= 17 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8301 8307
imp 8308 89
imp 8309 89
imp 4077 8310
imp 8311 89
imp 8312 89
imp 247 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
= 6613 2413
imp 8322 89
all 8323
imp 8324 89
imp 8325 191
= 3326 794
imp 8327 89
all 8328
imp 8329 89
= 3331 1166
imp 6647 4157
imp 8332 89
imp 8333 89
imp 8331 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8330 8348
imp 8349 89
imp 8326 8350
imp 8351 89
* 6678 1
= 583 8353
imp 8352 8354
imp 8321 8355
imp 8294 8356
= 6925 3270
imp 8358 89
all 8359
imp 8360 89
imp 8361 191
+ 3270 1
= 8363 1166
imp 8364 89
all 8365
imp 8366 89
+ 2456 112
= 8368 1121
+ 5646 51
= 169 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 286
all 8375
all 8376
s 8139
* 8378 5
s 8379
= 633 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 127
= 17 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
imp 8393 89
imp 8377 8394
imp 8395 89
imp 8396 89
imp 247 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 1628
imp 8406 89
imp 8407 89
imp 6971 8408
imp 8409 89
imp 8410 89
imp 8369 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8367 8425
imp 8426 89
imp 8362 8427
imp 8428 89
= 794 59
imp 8430 89
imp 8429 8431
imp 8432 89
imp 8433 89
imp 3194 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8198 5603
imp 3745 8443
imp 8442 8444
all 8445
= 7011 2464
imp 8447 89
all 8448
imp 8449 89
imp 8450 191
+ 2464 1
= 8452 1129
imp 8453 89
all 8454
imp 8455 89
+ 3158 112
= 8457 3333
+ 6936 51
= 169 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 286
all 8464
all 8465
s 8222
* 8467 5
s 8468
= 633 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 127
= 17 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 89
imp 8466 8483
imp 8484 89
imp 8485 89
imp 247 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 1628
imp 8495 89
imp 8496 89
imp 7059 8497
imp 8498 89
imp 8499 89
imp 8458 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8456 8514
imp 8515 89
imp 8451 8516
imp 8517 89
imp 8518 2253
imp 8519 89
imp 8520 89
imp 3369 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8281 2209
imp 2492 8530
imp 8529 8531
all 8532
all 8533
spec 7239 2442 7240
spec 8534 435 8535
spec 8446 6676 8536
spec 8357 1 8537
mp 8209 8538 3093
imp 582 286
all 8540
all 8541
s 2320
= 8297 8543
imp 8544 89
all 8545
imp 8546 89
* 1 8543
+ 8548 8295
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
imp 8556 89
imp 8542 8557
imp 8558 89
imp 8559 89
imp 247 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
subst 7877 2442 3024 7876 7892
subst 7872 3024 2442 8569 7894
* 1521 112
s 8571
+ 8572 1
= 8573 1599
imp 8574 89
all 8575
imp 8576 89
+ 1604 8571
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 89
imp 1596 8586
imp 8587 89
imp 8588 89
imp 247 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 5903 8597
spec 884 583 3093
spec 8598 17 8599
mp 1080 8600 3093
subst 8568 844 2442 8570 8601
mp 8126 8539 8602
mp 6610 8603 3093
subst 6675 6677 5826 8099 8604
mp 6674 3093 8605
intro 8606
gen 8607
mp 6612 6673 8608
intro 8609
dne 8610
mp 5824 3093 8611
intro 8612
gen 8613
mp 6518 6579 8614
intro 8615
dne 8616
mp 5823 3093 8617
intro 8618
gen 8619
mp 6515 6516 8620
intro 8621
dne 8622
intro 8623
intro 8624
intro 8625
gen 8626
gen 8627
gen 8628
gen 8629
gen 8630
mp 2552 6489 8631
intro 8632
imp 1470 89
* 17 369
+ 2395 8635
+ 70 8635
= 8636 8637
* 17 632
+ 8639 1
+ 148 1
= 8640 8641
= 8639 148
imp 8642 8643
* 112 634
+ 8645 1
= 8646 8
= 8645 5
imp 8647 8648
all 8649
spec 40 2395 3093
spec 8650 70 8651
spec 8644 8635 8652
* 112 632
+ 8639 8654
= 8655 1
* 18 369
* 2057 632
= 8658 1
* 632 17
* 193 112
+ 148 8654
= 8661 8662
= 1 435
= 1 4011
mp 2386 3093 3093
intro 8666
intro 8667
mp 2393 3093 8668
intro 8669
dne 8670
= 5829 5
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
= 8 583
imp 8677 89
all 8678
imp 8679 89
imp 8676 8680
spec 1326 127 3093
spec 8681 112 8682
mp 8634 8683 3093
mp 1476 8671 8684
refl 113
law 8686
subst 8665 113 127 8685 8687
refl 127
law 8689
subst 8664 127 113 8688 8690
s 4011
* 8692 112
= 8693 1
+ 17 7259
+ 7906 8695
= 1 8662
= 8662 1
+ 7906 8635
+ 7924 8654
= 8700 7926
= 8654 1
* 17 4681
* 112 3062
= 8704 1
* 17 51
+ 8706 7259
* 112 51
* 112 127
+ 8708 8709
+ 1 8709
= 8710 8711
spec 53 17 3093
refl 8707
law 8714
subst 8712 8706 17 8713 8715
* 112 302
+ 8708 324
= 8717 8718
spec 7965 51 7966
spec 8719 112 8720
subst 8705 8707 8695 8716 8721
= 8654 324
refl 8635
law 8724
subst 8723 369 4681 5052 8725
subst 8702 8703 8695 8722 8726
refl 8699
law 8728
subst 8701 8635 8695 8727 8729
+ 1 8654
= 8662 8731
refl 8637
law 8733
subst 8732 70 7906 7940 8734
subst 8698 8699 8696 8730 8735
subst 8697 8637 8696 8736 8734
+ 51 3563
* 8738 17
+ 5 127
+ 51 8740
* 8741 112
= 8742 1
+ 7906 7259
+ 17 8744
+ 112 7926
+ 7924 113
= 8746 8747
+ 127 8
+ 5 128
= 8749 8750
all 8751
spec 34 17 3093
spec 8752 7906 8753
spec 8748 7259 8754
* 3563 17
+ 8057 8756
* 8740 112
+ 8060 8758
= 8759 1
+ 17 8756
+ 112 8758
= 8762 113
= 8758 1
+ 7906 419
+ 7924 5826
= 8766 7926
* 1 127
= 3920 8768
spec 66 112 3093
spec 8769 17 8770
refl 8765
law 8772
subst 8767 419 7259 8771 8773
* 8740 1
+ 59 3920
= 8775 8776
spec 80 1 3093
spec 79 112 8778
spec 8777 17 8779
subst 8764 8765 8744 8774 8780
refl 8761
law 8782
subst 8763 8756 8744 8781 8783
+ 1 8758
= 8759 8785
refl 8757
law 8787
subst 8786 8057 17 8073 8788
subst 8760 8761 8745 8784 8789
* 8741 1
+ 55 8775
= 8791 8792
spec 8084 3563 8085
spec 8793 17 8794
subst 8743 8757 8745 8790 8795
subst 8743 8745 8696 8755 8796
= 8693 7274
s 113
= 8692 1
+ 3563 51
+ 8740 51
= 8802 1
+ 1 4681
+ 5 302
= 8805 5026
spec 34 1 3093
spec 33 51 8807
spec 8806 112 8808
+ 1 3561
+ 5 4448
= 8811 8
refl 8810
law 8813
subst 8812 3561 4681 5035 8814
+ 8740 1
= 8816 8750
spec 23 1 3093
spec 22 112 8818
spec 8817 51 8819
subst 8803 8810 8804 8815 8820
subst 8803 8804 8738 8809 8821
s 3563
= 1 8802
+ 3563 0
s 8825
+ 8740 0
s 8827
= 8828 193
add0 3563
law 8830
refl 8826
law 8832
subst 8829 8825 3563 8831 8833
addS 3563 0
law 8835
subst 8803 8826 8823 8834 8836
refl 8801
law 8838
subst 8824 8801 8823 8837 8839
= 8692 193
spec 4686 1 4687
refl 8799
law 8843
subst 8841 113 3563 8842 8844
subst 8800 8823 8801 8840 8845
subst 8800 8801 8738 8822 8846
* 8799 17
refl 8848
law 8849
subst 8798 8799 8738 8847 8850
subst 8694 8739 8696 8797 8851
subst 8694 8696 8637 8737 8852
subst 8663 113 127 8691 8853
* 634 112
= 1 8855
= 18 0
imp 1658 8857
* 59 2127
= 8859 17
imp 8860 89
imp 1009 8861
imp 8862 89
imp 8863 89
imp 1624 8864
imp 8865 89
imp 8866 89
imp 1695 8867
imp 8868 89
imp 8869 89
imp 1660 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 638 8884
imp 8885 89
imp 8858 8886
imp 8887 89
= 5829 435
imp 8889 89
all 8890
imp 8891 89
imp 8892 3694
= 2148 583
imp 8894 89
all 8895
imp 8896 89
= 2153 794
= 912 1169
imp 8899 89
all 8900
imp 8901 89
+ 1174 435
= 17 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
imp 8910 89
imp 1165 8911
imp 8912 89
imp 8913 89
imp 247 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 6094
imp 8923 89
imp 8924 89
imp 8898 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8897 8939
imp 8940 89
imp 8893 8941
imp 8942 89
s 844
+ 8944 1
= 8945 634
imp 8946 89
all 8947
imp 8948 89
imp 8949 191
= 912 844
imp 8951 89
all 8952
imp 8953 89
+ 913 112
= 8955 1053
= 169 3445
imp 8957 89
all 8958
imp 8959 89
imp 8960 286
all 8961
all 8962
s 1167
* 8964 5
s 8965
= 912 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 435
= 17 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
imp 8979 89
imp 8963 8980
imp 8981 89
imp 8982 89
imp 247 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
= 633 1670
imp 8992 89
all 8993
imp 8994 89
+ 1675 127
= 17 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8995 9001
imp 9002 89
imp 9003 89
imp 1667 9004
imp 9005 89
imp 9006 89
imp 247 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 1628
imp 9016 89
imp 9017 89
imp 8991 9018
imp 9019 89
imp 9020 89
imp 8956 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 8954 9035
imp 9036 89
imp 8950 9037
imp 9038 89
* 1 632
= 8855 9040
imp 9039 9041
imp 8943 9042
imp 1111 1471
imp 1157 2783
imp 9045 89
imp 9046 89
imp 1120 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 1118 9061
imp 9062 89
imp 9044 9063
imp 9064 89
s 948
+ 9066 1
= 9067 844
imp 9068 89
all 9069
imp 9070 89
imp 9071 191
= 5829 948
imp 9073 89
all 9074
imp 9075 89
+ 1053 112
= 9077 1521
= 912 7385
imp 9079 89
all 9080
imp 9081 89
+ 7390 435
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 89
imp 7382 9091
imp 9092 89
imp 9093 89
imp 247 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
= 633 8966
imp 9103 89
all 9104
imp 9105 89
+ 8971 127
= 17 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9114 89
imp 8963 9115
imp 9116 89
imp 9117 89
imp 247 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 1628
imp 9127 89
imp 9128 89
imp 9102 9129
imp 9130 89
imp 9131 89
imp 9078 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9076 9146
imp 9147 89
imp 9072 9148
imp 9149 89
* 1 634
= 983 9151
imp 9150 9152
imp 9065 9153
all 9154
= 6519 112
imp 9156 89
all 9157
imp 9158 89
imp 9159 1471
= 113 761
imp 9161 89
all 9162
imp 9163 89
= 1781 1045
imp 6553 1833
imp 9166 89
imp 9167 89
imp 9165 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9164 9182
imp 9183 89
imp 9160 9184
imp 9185 89
s 913
+ 9187 1
= 9188 369
imp 9189 89
all 9190
imp 9191 89
imp 9192 191
= 736 913
imp 9194 89
all 9195
imp 9196 89
= 1922 1486
= 912 7477
imp 9199 89
all 9200
imp 9201 89
+ 7482 435
= 17 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
imp 9210 89
imp 7474 9211
imp 9212 89
imp 9213 89
imp 247 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 1961
imp 9223 89
imp 9224 89
imp 9198 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9197 9239
imp 9240 89
imp 9193 9241
imp 9242 89
= 949 2321
imp 9243 9244
imp 9186 9245
all 9246
all 9247
spec 2327 127 3093
spec 9248 112 9249
spec 9155 17 9250
spec 9043 18 9251
mp 2360 9252 3093
= 5829 634
imp 9254 89
all 9255
imp 9256 89
imp 9257 191
= 912 583
imp 9259 89
all 9260
imp 9261 89
= 8955 794
imp 8922 9018
imp 9264 89
imp 9265 89
imp 9263 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9262 9280
imp 9281 89
imp 9258 9282
imp 9283 89
= 113 0
imp 8949 9285
+ 590 127
* 59 9287
= 9288 17
imp 9289 89
imp 1009 9290
imp 9291 89
imp 9292 89
imp 9015 9293
imp 9294 89
imp 9295 89
imp 8991 9296
imp 9297 89
imp 9298 89
imp 8956 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 8954 9313
imp 9314 89
imp 9286 9315
imp 9316 89
imp 9284 9317
imp 8943 9318
= 1107 844
imp 9320 89
all 9321
imp 9322 89
imp 9323 191
= 5829 590
imp 9325 89
all 9326
imp 9327 89
= 9077 904
imp 1157 9129
imp 9330 89
imp 9331 89
imp 9329 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9328 9346
imp 9347 89
imp 9324 9348
imp 9349 89
imp 9071 216
imp 9126 1702
imp 9352 89
imp 9353 89
imp 9102 9354
imp 9355 89
imp 9356 89
imp 9078 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9076 9371
imp 9372 89
imp 9351 9373
imp 9374 89
imp 9350 9375
imp 9065 9376
all 9377
= 6519 369
imp 9379 89
all 9380
imp 9381 89
imp 9382 191
= 736 761
imp 9384 89
all 9385
imp 9386 89
= 1922 1045
imp 6553 1961
imp 9389 89
imp 9390 89
imp 9388 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9387 9405
imp 9406 89
imp 9383 9407
imp 9408 89
imp 9192 216
imp 9222 2020
imp 9411 89
imp 9412 89
imp 9198 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9197 9427
imp 9428 89
imp 9410 9429
imp 9430 89
imp 9409 9431
imp 9186 9432
all 9433
all 9434
spec 2046 127 3093
spec 9435 112 9436
spec 9378 17 9437
spec 9319 5 9438
mp 2360 9439 3093
mp 2385 9440 3093
mp 8888 9253 9441
refl 8660
law 9443
subst 8856 8660 8657 9442 9444
subst 8659 8660 8637 8854 9445
+ 7924 8695
+ 5 9447
= 1 8658
+ 5 17
* 9450 4681
* 3687 3062
= 9452 1
+ 5 7924
+ 9454 8695
+ 17 7253
+ 9456 1
+ 7253 1
+ 17 9458
= 9457 9459
+ 112 8
= 159 9461
all 9462
spec 23 5 3093
spec 9463 7924 9464
spec 9460 8695 9465
* 5 4681
+ 9467 8703
* 17 3062
+ 9469 8704
= 9470 1
+ 9454 8703
+ 9456 8704
= 9473 9457
refl 9472
law 9475
subst 9474 8703 8695 8722 9476
+ 1 8704
= 9470 9478
= 9469 1
+ 7975 7924
+ 8706 7253
+ 1 7253
= 9482 9483
spec 53 5 3093
refl 9481
law 9486
subst 9484 7975 5 9485 9487
* 17 302
+ 8706 70
= 9489 9490
all 7961
spec 74 5 3093
spec 9492 51 9493
spec 9491 112 9494
subst 9480 9481 9454 9488 9495
refl 9468
law 9497
subst 9479 9467 9454 9496 9498
subst 9471 9472 9455 9477 9499
* 3687 1
+ 70 324
= 9501 9502
* 135 1
+ 324 59
= 9504 9505
all 9506
spec 80 5 3093
spec 9507 17 9508
spec 9503 4681 9509
subst 9453 9468 9455 9500 9510
subst 9453 9455 9448 9466 9511
* 9450 369
* 3687 632
= 9514 9501
refl 9513
law 9516
subst 9515 369 4681 5052 9517
= 8658 9040
spec 3564 5 3565
refl 8657
law 9521
subst 9519 18 9450 9520 9522
subst 8659 9513 9451 9518 9523
subst 8659 9451 9448 9512 9524
subst 9449 8657 9448 9525 9522
+ 9454 8635
+ 9456 8654
= 9528 9457
refl 9527
law 9530
subst 9529 8635 8695 8727 9531
= 8655 8731
= 8639 1
= 8639 70
refl 2395
law 9536
subst 9535 369 4681 5052 9537
subst 9534 9467 9454 9496 9538
refl 8636
law 9540
subst 9533 2395 9454 9539 9541
subst 8656 9527 9455 9532 9542
subst 8656 9455 9448 9466 9543
subst 8656 9448 8657 9526 9544
subst 8656 8657 8637 9446 9545
mp 8638 8653 9546
mp 2396 3093 9547
intro 9548
= 8639 64
= 1 112
imp 8892 191
imp 8922 2836
imp 9553 89
imp 9554 89
imp 8898 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 8897 9569
imp 9570 89
imp 9552 9571
imp 9572 89
imp 9573 191
imp 8892 9574
= 1107 17
imp 9576 89
all 9577
imp 9578 89
imp 9579 191
= 25 590
imp 9581 89
all 9582
imp 9583 89
= 1043 904
imp 1157 1745
imp 9586 89
imp 9587 89
imp 9585 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9584 9602
imp 9603 89
imp 9580 9604
imp 9605 89
imp 9606 191
imp 9579 9607
all 9608
spec 1770 127 3093
spec 9609 112 9610
spec 9575 17 9611
mp 1470 9612 3093
mp 2360 9613 3093
refl 17
law 9615
subst 9551 17 0 9614 9616
* 0 5
= 9040 9618
imp 9284 191
imp 9257 9620
spec 9609 369 9610
spec 9621 5 9622
= 128 632
imp 9624 89
all 9625
imp 9626 89
imp 2152 8675
imp 8892 9628
= 1107 5
imp 9630 89
all 9631
imp 9632 89
imp 108 9633
imp 9579 9634
all 9635
spec 125 632 3093
spec 9636 112 9637
spec 9629 369 9638
mp 1470 9639 3093
spec 102 112 3093
mp 9627 9640 9641
mp 1582 9623 9642
mp 2385 9643 3093
subst 5828 5 0 9644 5913
* 0 632
= 9646 1
= 1 9618
refl 48
law 9649
subst 9648 48 0 3097 9650
* 0 4681
spec 49 4681 3093
= 9646 48
* 0 369
refl 9655
law 9656
subst 9654 369 4681 5052 9657
subst 9647 9652 0 9653 9658
subst 9647 0 48 9651 9659
subst 9619 0 5 9645 9660
subst 9550 0 17 9617 9661
mp 2396 3093 9662
intro 9663
mp 8634 9549 9664
intro 9665
dne 9666
intro 9667
intro 9668
intro 9669
gen 9670
gen 9671
gen 9672
gen 9673
gen 9674
mp 2404 8633 9675
intro 9676
imp 1775 89
= 912 5
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9683 6441
spec 1326 112 3093
spec 9684 17 9685
mp 9678 9686 3093
= 8660 2395
= 736 915
imp 9689 89
all 9690
imp 9691 89
+ 920 112
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 89
imp 911 9701
imp 9702 89
imp 9703 89
imp 247 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
spec 888 127 3093
= 8855 8639
* 844 127
= 9717 8645
* 948 435
* 127 844
= 9719 9720
= 69 193
imp 9722 89
all 9723
= 59 0
imp 9725 89
spec 198 59 3093
= 0 59
= 0 1
imp 9729 89
imp 315 9730
spec 189 0 3093
spec 9731 59 9732
= 302 148
imp 9734 89
all 9735
imp 9736 89
imp 315 9737
imp 564 9738
spec 322 5 3093
spec 9739 1 9740
imp 5903 315
spec 1736 583 3093
spec 9742 5 9743
mp 1830 9744 3093
mp 311 9741 9745
imp 6513 315
spec 1736 112 3093
spec 9747 1 9748
mp 1009 9749 3093
mp 315 9746 9750
mp 319 9733 9751
= 1 69
refl 59
law 9754
subst 9753 59 0 3093 9755
mp 9728 9752 9756
intro 9757
mp 9726 9727 9758
* 913 583
* 435 948
= 9760 9761
* 9760 193
* 9761 193
= 9763 9764
* 1053 590
* 9766 193
* 583 913
* 9768 193
= 9767 9769
= 9766 9768
imp 9770 9771
* 1521 761
* 9773 193
= 9774 221
= 9773 5
imp 9775 9776
all 9777
spec 229 9760 3093
spec 9778 9761 9779
spec 9772 1 9780
* 9766 1
* 9768 1
= 9782 9783
* 9766 419
= 9785 1
* 69 583
* 913 9787
* 9761 69
* 419 590
* 1053 9790
= 9791 1
* 913 112
* 1053 127
= 9794 1
* 948 17
* 9796 5
* 9797 435
* 9793 17
* 9799 583
= 9800 1
* 5 6691
* 435 590
* 17 9803
* 5 9804
+ 9802 9805
* 9768 419
= 1 9807
= 9807 1
+ 435 9803
* 9810 7257
* 583 761
+ 583 9812
* 9813 7259
= 9814 1
* 435 7257
* 9803 7257
+ 9816 9817
* 583 7259
* 9812 7259
+ 9819 9820
= 9821 1
+ 9802 9817
* 112 583
* 17 9824
+ 9825 9820
+ 9825 1
= 9826 9827
= 9820 1
* 17 590
* 5 9830
* 435 9831
* 112 761
* 17 9833
* 583 9834
= 9835 1
* 435 9830
* 5 9837
* 583 9833
* 17 9839
= 9840 70
= 9839 1
* 6691 590
* 9824 1
* 112 8013
= 9844 9845
spec 7289 435 7290
spec 9846 590 9847
* 7319 590
* 583 112
* 9850 761
* 1 761
= 9851 9852
= 8013 7911
spec 66 435 3093
spec 9854 17 9855
refl 9849
law 9857
subst 9853 7319 6691 9856 9858
= 1 9851
* 9850 1
* 583 324
= 9861 9862
* 8015 1
* 590 59
= 9864 9865
all 9866
spec 86 435 3093
spec 9867 17 9868
spec 9863 590 9869
subst 9860 9849 9837 9870 9858
subst 9842 9849 9843 9859 9871
subst 9842 9843 9804 9848 9872
refl 9838
law 9874
subst 9841 9837 9804 9873 9875
* 5 435
* 9877 9830
= 8004 8014
spec 7266 435 7267
spec 9879 9830 9880
* 435 5
* 9882 9830
* 8058 9833
* 1 9833
= 9884 9885
spec 9854 5 9855
refl 9883
law 9888
subst 9886 9882 9877 9887 9889
= 1 9884
* 8058 1
* 583 70
= 9892 9893
spec 9867 5 9868
spec 9894 9830 9895
subst 9891 9883 9832 9896 9889
subst 9836 9883 9878 9890 9897
subst 9836 9878 9838 9881 9898
subst 9836 9838 9805 9876 9899
* 590 7257
* 435 9901
* 761 7259
* 583 9903
= 9904 8013
= 9903 1
* 590 17
* 5 9907
* 761 112
* 17 9909
= 9910 70
* 761 1
= 9912 9852
spec 66 590 3093
spec 9913 17 9914
refl 9908
law 9916
subst 9911 9907 9830 9915 9917
* 7914 17
* 17 761
* 9920 1
* 17 9912
= 9921 9922
spec 7266 590 7267
spec 9923 17 9924
* 8015 17
* 761 17
* 9927 112
= 9928 7274
spec 9913 5 9914
refl 9926
law 9931
subst 9929 8015 7914 9930 9932
= 1 9928
* 9927 1
* 761 70
= 9935 9936
* 794 5
* 9938 1
* 794 59
= 9939 9940
all 9941
spec 86 590 3093
spec 9942 5 9943
spec 9937 17 9944
subst 9934 9926 9901 9945 9932
subst 9906 9926 9919 9933 9946
subst 9906 9919 9908 9925 9947
subst 9906 9908 9831 9918 9948
refl 9902
law 9950
subst 9905 9901 9831 9949 9951
* 9812 1
* 583 9912
= 9953 9954
spec 9867 590 9868
spec 9955 7257 9956
subst 9829 9902 9832 9952 9957
subst 9829 9832 9805 9900 9958
refl 9823
law 9960
subst 9828 9817 9805 9959 9961
+ 1 9820
= 9821 9963
= 9819 1
* 5 7319
* 17 9850
= 9967 70
refl 9966
law 9969
subst 9968 7319 6691 9856 9970
* 9877 17
spec 9879 17 9880
* 9882 17
* 8058 112
= 9975 7274
refl 9974
law 9977
subst 9976 9882 9877 9887 9978
= 1 9975
spec 9894 17 9895
subst 9980 9974 9816 9981 9978
subst 9965 9974 9972 9979 9982
subst 9965 9972 9966 9973 9983
subst 9965 9966 9802 9971 9984
refl 9818
law 9986
subst 9964 9816 9802 9985 9987
subst 9822 9823 9806 9962 9988
* 9813 1
+ 8013 9953
= 9990 9991
+ 590 5
* 9993 1
+ 8018 59
= 9994 9995
all 9996
spec 80 435 3093
spec 9997 9803 9998
spec 9992 7257 9999
subst 9815 9818 9806 9989 10000
* 9810 69
* 9813 419
= 10003 9990
refl 10002
law 10005
subst 10004 69 7257 7277 10006
* 1 419
= 9807 10008
= 9768 1
* 435 3236
* 583 3411
= 10012 1
* 435 51
+ 10014 9803
* 583 51
+ 10016 9812
+ 1 9812
= 10017 10018
spec 53 435 3093
refl 10015
law 10021
subst 10019 10014 435 10020 10022
* 583 302
+ 10016 8013
= 10024 10025
* 590 8
+ 8015 8018
= 10027 10028
all 10029
spec 74 435 3093
spec 10030 51 10031
spec 10026 590 10032
subst 10013 10015 9810 10023 10033
= 9768 8013
= 913 1
+ 1 761
= 3431 10037
spec 15 590 3093
spec 10038 51 10039
= 1 2413
= 2413 1
+ 761 0
s 10043
= 10044 193
add0 590
law 10046
refl 7881
law 10048
subst 10045 7880 590 10047 10049
addS 590 0
law 10051
subst 10042 7881 948 10050 10052
refl 2886
law 10054
subst 10041 2886 948 10053 10055
subst 10036 2886 3236 10040 10056
refl 9761
law 10058
subst 10035 948 3236 10057 10059
subst 10010 10011 9810 10034 10060
refl 9789
law 10062
subst 10009 9761 9810 10061 10063
subst 9809 10002 9811 10007 10064
subst 9809 9811 9806 10001 10065
subst 9808 9789 9806 10066 10063
+ 7257 9831
* 10068 435
+ 7259 9834
* 10070 583
= 10071 1
* 7257 435
* 9831 435
+ 10073 10074
* 7259 583
* 9834 583
+ 10076 10077
= 10078 1
+ 9802 10074
+ 9825 10077
= 10081 9827
= 10077 1
* 9830 435
* 5 10084
* 9833 583
* 17 10086
= 10087 70
= 10086 1
* 590 435
* 17 10090
* 761 583
* 112 10092
= 10093 324
spec 9913 435 9914
refl 10091
law 10096
subst 10094 10090 9803 10095 10097
* 9833 1
* 112 9912
= 10099 10100
spec 7289 590 7290
spec 10101 435 10102
subst 10089 10091 9804 10098 10103
refl 10085
law 10105
subst 10088 10084 9804 10104 10106
* 9834 1
* 17 10099
= 10108 10109
spec 7266 9830 7267
spec 10110 435 10111
subst 10083 10085 9805 10107 10112
refl 10080
law 10114
subst 10082 10074 9805 10113 10115
+ 1 10077
= 10078 10117
spec 7262 435 7268
refl 10075
law 10120
subst 10118 10073 9802 10119 10121
subst 10079 10080 9806 10116 10122
* 10070 1
+ 7260 10108
= 10124 10125
+ 8709 5
* 10127 1
* 8709 1
+ 10129 59
= 10128 10130
all 10131
spec 80 7257 3093
spec 10132 9831 10133
spec 10126 435 10134
subst 10072 10075 9806 10123 10135
= 9800 7911
= 9799 1
+ 17 9830
* 10139 5
+ 112 9833
* 10141 17
= 10142 1
* 9830 5
+ 69 10144
* 9833 17
+ 419 10146
= 10147 1
+ 7257 10144
+ 7259 10146
+ 7259 1
= 10150 10151
= 10146 1
* 17 7914
* 112 9920
= 10155 1
* 7257 590
spec 7262 590 7268
* 69 590
* 419 761
= 10160 9852
refl 10159
law 10162
subst 10161 69 7257 7277 10163
= 1 10160
spec 7284 590 7291
subst 10165 10159 10154 10166 10163
subst 10156 10159 10157 10164 10167
subst 10156 10157 9831 10158 10168
* 17 8015
* 112 9927
= 10171 324
refl 10170
law 10173
subst 10172 8015 7914 9930 10174
spec 10101 5 10102
subst 10153 10170 10154 10175 10176
subst 10153 10154 9831 10169 10177
refl 10149
law 10179
subst 10152 10144 9831 10178 10180
+ 1 10146
= 10147 10182
refl 10145
law 10184
subst 10183 69 7257 7277 10185
subst 10148 10149 10068 10181 10186
* 10141 1
+ 324 10099
= 10188 10189
spec 8047 9830 8048
spec 10190 5 10191
subst 10143 10145 10068 10187 10192
= 9799 7906
= 9793 1
* 3236 17
* 3411 112
= 10197 1
+ 8057 9907
+ 8060 9909
= 10200 1
+ 17 9907
+ 112 9909
= 10203 113
refl 10202
law 10205
subst 10204 9907 9830 9915 10206
+ 1 9909
= 10200 10208
refl 10199
law 10210
subst 10209 8057 17 8073 10211
subst 10201 10202 10139 10207 10212
* 3411 1
+ 55 9912
= 10214 10215
spec 8084 590 8085
spec 10216 17 10217
subst 10198 10199 10139 10213 10218
= 9793 7274
refl 9796
law 10221
subst 10220 948 3236 10057 10222
subst 10195 10196 10139 10219 10223
refl 9797
law 10225
subst 10194 9796 10139 10224 10226
subst 10138 10140 10068 10193 10227
refl 9798
law 10229
subst 10137 9797 10068 10228 10230
subst 9801 10069 9806 10136 10231
subst 9801 9806 9789 10067 10232
= 1 9800
* 1521 435
s 10235
+ 10236 1
= 10237 1599
imp 10238 89
all 10239
imp 10240 89
+ 1604 10235
= 17 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 89
imp 1596 10250
imp 10251 89
imp 10252 89
imp 247 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
* 1486 583
s 10262
+ 10263 1
= 10264 1670
imp 10265 89
all 10266
imp 10267 89
+ 1675 10262
= 17 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10268 10274
imp 10275 89
imp 10276 89
imp 1667 10277
imp 10278 89
imp 10279 89
imp 247 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
+ 948 127
= 10289 913
+ 1931 1
= 10291 913
imp 10292 89
all 10293
imp 10294 89
= 435 0
imp 10295 10296
= 6519 1053
imp 10298 89
all 10299
imp 10300 89
= 7466 1167
= 912 7585
imp 10303 89
all 10304
imp 10305 89
+ 7590 435
= 17 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10306 10312
imp 10313 89
imp 10314 89
imp 7582 10315
imp 10316 89
imp 10317 89
imp 247 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
* 59 794
= 10327 17
imp 10328 89
imp 1009 10329
imp 10330 89
imp 10331 89
imp 7502 10332
imp 10333 89
imp 10334 89
imp 10326 10335
imp 10336 89
imp 10337 89
imp 10302 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10301 10352
imp 10353 89
imp 10297 10354
imp 10355 89
+ 1597 1
= 10357 1053
imp 10358 89
all 10359
imp 10360 89
= 583 0
imp 10361 10362
= 6613 1521
imp 10364 89
all 10365
imp 10366 89
= 7574 1130
= 912 7695
imp 10369 89
all 10370
imp 10371 89
+ 7700 435
= 17 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 89
imp 7692 10381
imp 10382 89
imp 10383 89
imp 247 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
* 59 904
= 10393 17
imp 10394 89
imp 1009 10395
imp 10396 89
imp 10397 89
imp 7610 10398
imp 10399 89
imp 10400 89
imp 10392 10401
imp 10402 89
imp 10403 89
imp 10368 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10367 10418
imp 10419 89
imp 10363 10420
imp 10421 89
+ 913 435
= 10423 1053
* 1167 590
s 10425
+ 10426 1
= 10427 8966
imp 10428 89
all 10429
imp 10430 89
+ 8971 10425
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10431 10437
imp 10438 89
imp 10439 89
imp 8963 10440
imp 10441 89
imp 10442 89
imp 247 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
* 9793 1
* 10452 583
= 10453 9794
imp 9712 10454
imp 10288 10455
imp 10451 10456
imp 10424 10457
imp 10422 10458
+ 1668 1
= 10460 1521
imp 10461 89
all 10462
imp 10463 89
= 590 0
imp 10464 10465
= 6726 1486
imp 10467 89
all 10468
imp 10469 89
= 7684 3445
= 169 7032
imp 10472 89
all 10473
imp 10474 89
imp 10475 286
all 10476
all 10477
s 5654
* 10479 5
s 10480
= 912 10481
imp 10482 89
all 10483
imp 10484 89
* 1 10481
+ 10486 435
= 17 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10485 10492
imp 10493 89
imp 10494 89
imp 10478 10495
imp 10496 89
imp 10497 89
imp 247 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
* 59 1045
= 10507 17
imp 10508 89
imp 1009 10509
imp 10510 89
imp 10511 89
imp 7720 10512
imp 10513 89
imp 10514 89
imp 10506 10515
imp 10516 89
imp 10517 89
imp 10471 10518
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
imp 10529 89
all 10530
imp 10531 89
imp 10470 10532
imp 10533 89
imp 10466 10534
imp 10535 89
+ 1053 583
= 10537 1521
* 1130 761
s 10539
+ 10540 1
= 10541 7385
imp 10542 89
all 10543
imp 10544 89
+ 7390 10539
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
imp 10553 89
imp 7382 10554
imp 10555 89
imp 10556 89
imp 247 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
= 5918 10235
imp 5877 10566
imp 9126 10567
imp 10565 10568
imp 10538 10569
imp 10536 10570
all 10571
+ 8964 1
= 10573 1486
imp 10574 89
all 10575
imp 10576 89
= 761 0
imp 10577 10578
= 6796 1167
imp 10580 89
all 10581
imp 10582 89
+ 3445 112
= 10584 5438
= 169 7143
imp 10586 89
all 10587
imp 10588 89
imp 10589 286
all 10590
all 10591
s 6944
* 10593 5
s 10594
= 912 10595
imp 10596 89
all 10597
imp 10598 89
* 1 10595
+ 10600 435
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
imp 10608 89
imp 10592 10609
imp 10610 89
imp 10611 89
imp 247 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
= 633 10481
imp 10621 89
all 10622
imp 10623 89
+ 10486 127
= 17 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
imp 10632 89
imp 10478 10633
imp 10634 89
imp 10635 89
imp 247 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
* 59 1166
= 10645 17
imp 10646 89
imp 1009 10647
imp 10648 89
imp 10649 89
imp 10644 10650
imp 10651 89
imp 10652 89
imp 10620 10653
imp 10654 89
imp 10655 89
imp 10585 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10583 10670
imp 10671 89
imp 10579 10672
imp 10673 89
+ 1521 590
= 10675 1486
imp 5903 1196
imp 7410 10677
imp 9222 10678
imp 10676 10679
imp 10674 10680
all 10681
all 10682
+ 7383 1
= 10684 1167
imp 10685 89
all 10686
imp 10687 89
= 794 0
imp 10688 10689
= 6925 1130
imp 10691 89
all 10692
imp 10693 89
+ 5438 112
= 10695 5545
s 7024
= 169 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 286
all 10702
all 10703
s 7032
* 10705 5
s 10706
= 912 10707
imp 10708 89
all 10709
imp 10710 89
* 1 10707
+ 10712 435
= 17 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10711 10718
imp 10719 89
imp 10720 89
imp 10704 10721
imp 10722 89
imp 10723 89
imp 247 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
= 633 10595
imp 10733 89
all 10734
imp 10735 89
+ 10600 127
= 17 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10736 10742
imp 10743 89
imp 10744 89
imp 10592 10745
imp 10746 89
imp 10747 89
imp 247 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
* 59 1129
= 10757 17
imp 10758 89
imp 1009 10759
imp 10760 89
imp 10761 89
imp 10756 10762
imp 10763 89
imp 10764 89
imp 10732 10765
imp 10766 89
imp 10767 89
imp 10696 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10694 10782
imp 10783 89
imp 10690 10784
imp 10785 89
imp 1009 10328
imp 7502 10787
imp 10326 10788
imp 10302 10789
imp 10786 10790
all 10791
all 10792
all 10793
+ 7475 1
= 10795 1130
imp 10796 89
all 10797
imp 10798 89
imp 10799 1112
= 7011 3445
imp 10801 89
all 10802
imp 10803 89
+ 5545 112
= 10805 5654
s 7135
= 169 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 286
all 10812
all 10813
s 7143
* 10815 5
s 10816
= 912 10817
imp 10818 89
all 10819
imp 10820 89
* 1 10817
+ 10822 435
= 17 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10821 10828
imp 10829 89
imp 10830 89
imp 10814 10831
imp 10832 89
imp 10833 89
imp 247 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
= 633 10707
imp 10843 89
all 10844
imp 10845 89
+ 10712 127
= 17 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10846 10852
imp 10853 89
imp 10854 89
imp 10704 10855
imp 10856 89
imp 10857 89
imp 247 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 1200
imp 10867 89
imp 10868 89
imp 10842 10869
imp 10870 89
imp 10871 89
imp 10806 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10804 10886
imp 10887 89
imp 10800 10888
imp 10889 89
imp 7610 1453
imp 10392 10891
imp 10368 10892
imp 10890 10893
all 10894
all 10895
all 10896
all 10897
+ 7583 1
= 10899 583
imp 10900 89
all 10901
imp 10902 89
imp 10903 1112
= 1114 5438
imp 10905 89
all 10906
imp 10907 89
= 1119 6944
v n23
s 10910
= 169 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 286
all 10916
all 10917
s 10697
* 10919 5
s 10920
= 912 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 435
= 17 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
imp 10934 89
imp 10918 10935
imp 10936 89
imp 10937 89
imp 247 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 1203
imp 10947 89
imp 10948 89
imp 10909 10949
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
imp 10960 89
all 10961
imp 10962 89
imp 10908 10963
imp 10964 89
imp 10904 10965
imp 10966 89
= 1043 3445
imp 10506 1454
imp 10968 10969
imp 10967 10970
all 10971
all 10972
all 10973
all 10974
all 10975
spec 1463 913 3093
spec 10976 948 10977
spec 10898 435 10978
spec 10794 127 10979
spec 10683 9793 10980
spec 10572 9796 10981
spec 10459 5 10982
mp 10356 10983 3093
= 10423 1
s 9287
+ 761 435
s 10987
= 10988 193
refl 10986
law 10990
subst 10989 9287 761 3093 10991
+ 127 590
+ 51 10993
= 1 10988
= 10988 1
+ 10993 51
+ 435 761
+ 10998 51
= 10999 1
+ 127 3236
+ 435 302
+ 51 2148
= 11002 11003
+ 583 8
+ 5 1114
= 11005 11006
all 11007
spec 34 127 3093
spec 11008 51 11009
spec 11004 590 11010
+ 127 2886
+ 435 2413
= 11013 2148
refl 11012
law 11015
subst 11014 2886 3236 10040 11016
+ 10998 1
+ 435 3431
= 11018 11019
+ 583 5
+ 11021 1
= 11022 11005
all 11023
spec 23 127 3093
spec 11024 590 11025
spec 11020 51 11026
subst 11000 11012 11001 11017 11027
subst 11000 11001 10994 11011 11028
s 10993
= 1 10999
+ 10993 0
s 11032
+ 10998 0
s 11034
= 11035 193
add0 10993
law 11037
refl 11033
law 11039
subst 11036 11032 10993 11038 11040
addS 10993 0
law 11042
subst 11000 11033 11030 11041 11043
refl 10997
law 11045
subst 11031 10997 11030 11044 11046
spec 10038 127 10039
subst 10989 9287 10993 11048 10991
subst 10996 11030 10997 11047 11049
subst 10996 10997 10994 11029 11050
subst 10995 10986 10994 11051 10991
+ 3236 127
+ 3411 435
= 11054 1
+ 51 9287
+ 51 10987
= 11057 302
refl 11056
law 11059
subst 11058 9287 10993 11048 11060
+ 51 3431
= 3417 11062
spec 5028 590 5029
spec 11063 127 11064
subst 11055 11056 10994 11061 11065
+ 1 435
= 10423 11067
refl 10289
law 11069
subst 11068 948 3236 10057 11070
subst 10985 11053 10994 11066 11071
subst 10985 10994 10986 11052 11072
subst 10985 10986 913 10992 11073
mp 10290 10984 11074
= 5829 1488
imp 11076 89
all 11077
imp 11078 89
+ 1493 583
= 17 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11079 11085
imp 11086 89
imp 11087 89
imp 1485 11088
imp 11089 89
imp 11090 89
imp 247 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
= 736 1169
imp 11100 89
all 11101
imp 11102 89
+ 1174 112
= 17 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 11103 11109
imp 11110 89
imp 11111 89
imp 1165 11112
imp 11113 89
imp 11114 89
imp 247 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
* 1167 112
s 11124
+ 11125 1
= 11126 8966
imp 11127 89
all 11128
imp 11129 89
+ 8971 11124
= 17 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 89
imp 8963 11139
imp 11140 89
imp 11141 89
imp 247 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11123 11150
spec 884 761 3093
spec 11151 112 11152
mp 11099 11153 3093
mp 10288 11075 11154
= 736 1488
imp 11156 89
all 11157
imp 11158 89
+ 1493 112
= 17 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11159 11165
imp 11166 89
imp 11167 89
imp 1485 11168
imp 11169 89
imp 11170 89
imp 247 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
* 1486 112
s 11180
+ 11181 1
= 11182 1670
imp 11183 89
all 11184
imp 11185 89
+ 1675 11180
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 1667 11195
imp 11196 89
imp 11197 89
imp 247 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11179 11206
spec 884 590 3093
spec 11207 17 11208
mp 1806 11209 3093
mp 10261 11155 11210
mp 975 11211 3093
subst 10234 9798 9793 11212 10230
subst 9795 9798 9789 10233 11213
* 1053 1
= 9791 11215
= 9287 761
imp 6893 10362
imp 3472 10398
imp 11219 89
imp 11220 89
imp 6647 11221
imp 11222 89
imp 11223 89
imp 6899 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 6898 11238
imp 11239 89
imp 11218 11240
imp 11241 89
imp 6730 10465
imp 5465 10512
imp 11244 89
imp 11245 89
imp 6760 11246
imp 11247 89
imp 11248 89
imp 6736 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 6735 11263
imp 11264 89
imp 11243 11265
imp 11266 89
= 10987 794
= 1107 1169
imp 11269 89
all 11270
imp 11271 89
+ 1174 590
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11272 11278
imp 11279 89
imp 11280 89
imp 1165 11281
imp 11282 89
imp 11283 89
imp 247 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
* 324 590
= 11293 127
imp 9712 11294
imp 11099 11295
imp 11292 11296
imp 11268 11297
imp 11267 11298
imp 6800 10578
imp 5572 10650
imp 11301 89
imp 11302 89
imp 6830 11303
imp 11304 89
imp 11305 89
imp 6806 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 6805 11320
imp 11321 89
imp 11300 11322
imp 11323 89
+ 794 583
= 11325 904
= 6519 1132
imp 11327 89
all 11328
imp 11329 89
+ 1137 761
= 17 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11330 11336
imp 11337 89
imp 11338 89
imp 1128 11339
imp 11340 89
imp 11341 89
imp 247 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
= 1195 435
imp 5877 11351
imp 1194 11352
imp 11350 11353
imp 11326 11354
imp 11324 11355
all 11356
imp 6929 10689
imp 5681 10762
imp 11359 89
imp 11360 89
imp 6971 11361
imp 11362 89
imp 11363 89
imp 6935 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 6934 11378
imp 11379 89
imp 11358 11380
imp 11381 89
+ 904 590
= 11383 1045
imp 5903 10328
imp 2708 11385
imp 6553 11386
imp 11384 11387
imp 11382 11388
all 11389
all 11390
= 904 0
imp 7015 11392
* 59 1158
= 11394 17
imp 11395 89
imp 1009 11396
imp 11397 89
imp 11398 89
imp 7083 11399
imp 11400 89
imp 11401 89
imp 7059 11402
imp 11403 89
imp 11404 89
imp 7023 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 7021 11419
imp 11420 89
imp 11393 11421
imp 11422 89
imp 1009 10394
imp 3472 11424
imp 6647 11425
imp 6899 11426
imp 11423 11427
all 11428
all 11429
all 11430
= 7124 1129
imp 11432 89
all 11433
imp 11434 89
imp 11435 1112
+ 1129 1
= 11437 1158
imp 11438 89
all 11439
imp 11440 89
+ 3333 112
= 11442 4118
= 633 7034
imp 11444 89
all 11445
imp 11446 89
+ 7039 127
= 17 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11447 11453
imp 11454 89
imp 11455 89
imp 7031 11456
imp 11457 89
imp 11458 89
imp 247 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 1200
imp 11468 89
imp 11469 89
imp 7170 11470
imp 11471 89
imp 11472 89
imp 11443 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11441 11487
imp 11488 89
imp 11436 11489
imp 11490 89
imp 5465 1453
imp 6760 11492
imp 6736 11493
imp 11491 11494
all 11495
all 11496
all 11497
all 11498
+ 5438 1
= 11500 583
imp 11501 89
all 11502
imp 11503 89
imp 11504 1112
= 1114 1121
imp 11506 89
all 11507
imp 11508 89
= 1119 4262
= 169 10910
imp 11511 89
all 11512
imp 11513 89
imp 11514 286
all 11515
all 11516
* 10697 5
s 11518
= 912 11519
imp 11520 89
all 11521
imp 11522 89
* 1 11519
+ 11524 435
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11523 11530
imp 11531 89
imp 11532 89
imp 11517 11533
imp 11534 89
imp 11535 89
imp 247 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 1203
imp 11545 89
imp 11546 89
imp 11510 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11509 11561
imp 11562 89
imp 11505 11563
imp 11564 89
= 1043 1158
imp 6830 1454
imp 11566 11567
imp 11565 11568
all 11569
all 11570
all 11571
all 11572
all 11573
spec 1463 761 3093
spec 11574 590 11575
spec 11499 583 11576
spec 11431 127 11577
spec 11391 112 11578
spec 11357 17 11579
spec 11299 5 11580
mp 11242 11581 3093
mp 11217 11582 3093
mp 11099 11583 3093
mp 1806 11584 3093
mp 975 11585 3093
refl 9788
law 11587
subst 11216 9787 112 11586 11588
subst 9792 9793 9789 11214 11589
* 5 7907
* 17 9812
* 5 11592
+ 11591 11593
= 1 9791
* 3411 11591
+ 51 794
* 17 8000
* 11597 11598
= 11599 1
* 51 11591
* 761 11591
+ 11601 11602
* 51 11598
* 794 11598
+ 11604 11605
= 11606 1
+ 11591 11602
+ 11598 11605
+ 11598 1
= 11609 11610
= 11605 1
* 761 7907
* 5 11613
* 794 8000
* 17 11615
= 11616 70
= 11615 1
* 17 10092
* 794 590
* 112 11620
= 11621 324
* 794 1
* 1 794
= 11623 11624
spec 66 761 3093
spec 11625 583 11626
refl 11619
law 11628
subst 11622 10092 9812 11627 11629
* 9920 583
* 112 794
* 11632 1
* 112 11623
= 11633 11634
spec 7289 761 7290
spec 11635 583 11636
* 9927 583
* 794 112
* 11639 590
= 11640 7938
spec 11625 17 11626
refl 11638
law 11643
subst 11641 9927 9920 11642 11644
= 1 11640
* 11639 1
* 794 324
= 11647 11648
* 904 5
* 11650 1
* 904 59
= 11651 11652
all 11653
spec 86 761 3093
spec 11654 17 11655
spec 11649 583 11656
subst 11646 11638 11613 11657 11644
subst 11618 11638 11631 11645 11658
subst 11618 11631 11619 11637 11659
subst 11618 11619 11592 11630 11660
refl 11614
law 11662
subst 11617 11613 11592 11661 11663
* 5 761
* 11665 7907
* 17 794
* 11667 1
* 17 11623
= 11668 11669
spec 7266 761 7267
spec 11670 7907 11671
* 761 5
* 11673 7907
* 794 17
* 11675 8000
* 1 8000
= 11676 11677
spec 11625 5 11626
refl 11674
law 11680
subst 11678 11673 11665 11679 11681
= 1 11676
* 11675 1
* 794 70
= 11684 11685
spec 11654 5 11655
spec 11686 7907 11687
subst 11683 11674 11602 11688 11681
subst 11612 11674 11666 11682 11689
subst 11612 11666 11614 11672 11690
subst 11612 11614 11593 11664 11691
refl 11608
law 11693
subst 11611 11602 11593 11692 11694
+ 1 11605
= 11606 11696
spec 56 11591 3093
refl 11603
law 11699
subst 11697 11601 11591 11698 11700
subst 11607 11608 11594 11695 11701
* 11597 1
+ 55 11623
= 11703 11704
spec 8084 761 8085
spec 11705 11591 11706
subst 11600 11603 11594 11702 11707
* 3411 9787
* 11597 9790
= 11710 11703
= 9790 1
* 7257 583
spec 7262 583 7268
= 9790 7938
refl 9787
law 11716
subst 11715 69 7257 7277 11717
subst 11712 11713 11591 11714 11718
refl 11709
law 11720
subst 11711 9787 11591 11719 11721
* 1 9790
= 9791 11723
= 1053 1
+ 1 794
= 5424 11726
spec 15 761 3093
spec 11727 51 11728
= 1 2453
= 2453 1
+ 794 0
s 11732
= 11733 193
add0 761
law 11735
refl 10044
law 11737
subst 11734 10043 761 11736 11738
addS 761 0
law 11740
subst 11731 10044 913 11739 11741
refl 2413
law 11743
subst 11730 2413 913 11742 11744
subst 11725 2413 3411 11729 11745
subst 11724 913 3411 11746 11588
subst 9792 11709 11596 11722 11747
subst 9792 11596 11594 11708 11748
subst 11595 9788 11594 11749 11588
* 9813 7257
* 590 794
+ 590 11752
* 11753 7259
= 11754 1
* 583 7257
* 9812 7257
+ 11756 11757
* 590 7259
* 11752 7259
+ 11759 11760
= 11761 1
+ 11591 11757
+ 11598 11760
= 11764 11610
= 11760 1
* 5 9920
* 583 11767
* 17 11632
* 590 11769
= 11770 1
* 583 9920
* 5 11772
* 590 11632
* 17 11774
= 11775 70
= 11774 1
* 7907 761
spec 8027 761 8028
* 8058 761
* 8061 794
= 11781 11624
refl 11780
law 11783
subst 11782 8058 7907 8067 11784
= 1 11781
* 8061 1
* 590 324
= 11787 11788
* 11673 1
* 761 59
= 11790 11791
all 11792
spec 86 583 3093
spec 11793 17 11794
spec 11789 761 11795
subst 11786 11780 11772 11796 11784
subst 11777 11780 11778 11785 11797
subst 11777 11778 11592 11779 11798
refl 11773
law 11800
subst 11776 11772 11592 11799 11801
* 5 583
* 11803 9920
* 9830 1
* 17 8018
= 11805 11806
spec 7266 583 7267
spec 11807 9920 11808
* 7330 9920
* 9907 11632
* 1 11632
= 11811 11812
spec 8019 5 8020
refl 11810
law 11815
subst 11813 7330 11803 11814 11816
= 1 11811
* 9907 1
* 590 70
= 11819 11820
spec 11793 5 11794
spec 11821 9920 11822
subst 11818 11810 11768 11823 11816
subst 11771 11810 11804 11817 11824
subst 11771 11804 11773 11809 11825
subst 11771 11773 11593 11802 11826
* 761 7257
* 583 11828
* 794 7259
* 590 11830
= 11831 8018
= 11830 1
* 5 9927
* 17 11639
= 11835 70
refl 11834
law 11837
subst 11836 9927 9920 11642 11838
* 11665 17
spec 11670 17 11671
* 11673 17
* 11675 112
= 11843 7274
refl 11842
law 11845
subst 11844 11673 11665 11679 11846
= 1 11843
spec 11686 17 11687
subst 11848 11842 11828 11849 11846
subst 11833 11842 11840 11847 11850
subst 11833 11840 11834 11841 11851
subst 11833 11834 11767 11839 11852
refl 11829
law 11854
subst 11832 11828 11767 11853 11855
* 11752 1
* 590 11623
= 11857 11858
spec 11793 761 11794
spec 11859 7257 11860
subst 11766 11829 11768 11856 11861
subst 11766 11768 11593 11827 11862
refl 11763
law 11864
subst 11765 11757 11593 11863 11865
+ 1 11760
= 11761 11867
= 11759 1
* 5 8058
* 17 8061
= 11871 70
refl 11870
law 11873
subst 11872 8058 7907 8067 11874
* 11803 17
spec 11807 17 11808
* 7330 17
* 9907 112
= 11879 7274
refl 11878
law 11881
subst 11880 7330 11803 11814 11882
= 1 11879
spec 11821 17 11822
subst 11884 11878 11756 11885 11882
subst 11869 11878 11876 11883 11886
subst 11869 11876 11870 11877 11887
subst 11869 11870 11591 11875 11888
refl 11758
law 11890
subst 11868 11756 11591 11889 11891
subst 11762 11763 11594 11866 11892
* 11753 1
+ 8018 11857
= 11894 11895
+ 761 5
* 11897 1
+ 9912 59
= 11898 11899
all 11900
spec 80 583 3093
spec 11901 9812 11902
spec 11896 7257 11903
subst 11755 11758 11594 11893 11904
* 9813 69
* 11753 419
= 11907 11894
refl 11906
law 11909
subst 11908 69 7257 7277 11910
= 9785 10008
= 9766 1
* 3411 583
* 11597 590
= 11915 1
* 51 583
+ 11917 10092
* 51 590
+ 11919 11620
= 11920 1
+ 583 10092
+ 590 11620
= 11923 2678
refl 11922
law 11925
subst 11924 10092 9812 11627 11926
+ 1 11620
= 11920 11928
spec 56 583 3093
refl 11918
law 11931
subst 11929 11917 583 11930 11932
subst 11921 11922 9813 11927 11933
spec 11705 583 11706
subst 11916 11918 9813 11934 11935
= 9766 7938
refl 9760
law 11938
subst 11937 913 3411 11746 11939
subst 11913 11914 9813 11936 11940
* 9760 69
refl 11942
law 11943
subst 11912 9760 9813 11941 11944
subst 9786 11906 11751 11911 11945
subst 9786 11751 11594 11905 11946
subst 9786 11594 9788 11750 11947
subst 9786 9788 9789 11590 11948
subst 9784 69 193 3093 11949
mp 9765 9781 11950
mp 9762 3093 11951
intro 11952
gen 11953
mp 9724 9759 11954
intro 11955
dne 11956
mp 9721 3093 11957
intro 11958
gen 11959
mp 5128 5129 11960
intro 11961
dne 11962
mp 9718 3093 11963
intro 11964
gen 11965
mp 9714 9715 11966
intro 11967
dne 11968
mp 9716 3093 11969
intro 11970
gen 11971
mp 9714 9715 11972
intro 11973
dne 11974
mp 9688 3093 11975
intro 11976
gen 11977
mp 1779 9687 11978
intro 11979
dne 11980
mp 2322 3093 11981
intro 11982
= 642 2395
imp 2289 191
imp 1470 11985
= 5829 17
imp 11987 89
all 11988
imp 11989 89
imp 11990 191
= 25 583
imp 11992 89
all 11993
imp 11994 89
= 1043 794
imp 8922 1745
imp 11997 89
imp 11998 89
imp 11996 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 11995 12013
imp 12014 89
imp 11991 12015
imp 12016 89
imp 12017 191
imp 11990 12018
all 12019
spec 1770 112 3093
spec 12020 17 12021
spec 11986 5 12022
mp 1775 12023 3093
mp 1854 12024 3093
subst 5828 5 0 12025 5913
* 632 0
* 1 369
= 12027 12028
imp 1658 191
imp 1695 1631
imp 12031 89
imp 12032 89
imp 1660 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 638 12047
imp 12048 89
imp 12030 12049
imp 12050 89
imp 12051 191
imp 1658 12052
= 8945 17
imp 12054 89
all 12055
imp 12056 89
imp 12057 191
= 25 844
imp 12059 89
all 12060
imp 12061 89
= 1043 1053
imp 8991 1745
imp 12064 89
imp 12065 89
imp 12063 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12062 12080
imp 12081 89
imp 12058 12082
imp 12083 89
imp 12084 191
imp 12057 12085
all 12086
spec 1770 369 3093
spec 12087 168 12088
spec 12053 1 12089
= 1654 6
imp 12091 89
all 12092
imp 12093 89
imp 9682 12094
spec 175 369 3093
spec 12095 17 12096
mp 1775 12097 3093
mp 1987 12090 12098
mp 2319 12099 3093
subst 5916 1 0 12100 6027
= 12027 1
* 0 168
= 1 9655
= 9655 1
* 0 3560
spec 49 3560 3093
= 9655 48
refl 12103
law 12109
subst 12108 168 3560 3585 12110
subst 12105 12106 0 12107 12111
subst 12104 12103 0 12112 12110
* 4681 0
mul0 4681
law 12115
* 1 0
= 12027 12117
* 369 0
refl 12119
law 12120
subst 12118 369 4681 5052 12121
subst 12102 12114 0 12116 12122
subst 12102 0 12103 12113 12123
subst 12029 0 1 12101 12124
subst 11984 0 5 12026 12125
mp 2322 3093 12126
intro 12127
mp 9678 11983 12128
intro 12129
dne 12130
intro 12131
intro 12132
gen 12133
gen 12134
gen 12135
gen 12136
mp 2328 9677 12137
intro 12138
imp 1111 2329
imp 1194 2336
imp 12141 89
imp 12142 89
imp 1157 12143
imp 12144 89
imp 12145 89
imp 1120 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 1118 12160
imp 12161 89
imp 12140 12162
imp 12163 89
imp 6698 191
imp 6553 4034
imp 12166 89
imp 12167 89
imp 6704 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 6703 12182
imp 12183 89
imp 12165 12184
imp 12185 89
imp 12186 104
imp 6725 12187
imp 6893 1471
imp 6647 3475
imp 12190 89
imp 12191 89
imp 6899 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 6898 12206
imp 12207 89
imp 12189 12208
imp 12209 89
imp 6920 104
imp 12210 12211
all 12212
= 6726 112
imp 12214 89
all 12215
imp 12216 89
imp 12217 1471
= 113 904
imp 12219 89
all 12220
imp 12221 89
= 1781 1129
imp 6760 1833
imp 12224 89
imp 12225 89
imp 12223 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12222 12240
imp 12241 89
imp 12218 12242
imp 12243 89
imp 12217 191
imp 6760 1858
imp 12246 89
imp 12247 89
imp 12223 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12222 12262
imp 12263 89
imp 12245 12264
imp 12265 89
imp 12266 104
imp 12244 12267
all 12268
all 12269
spec 1884 583 3093
spec 12270 435 12271
spec 12213 1 12272
spec 12188 17 12273
mp 2251 12274 3093
mp 12164 12275 3093
subst 5916 1 17 12276 6027
subst 5915 17 1 12277 6030
subst 5827 112 5 5914 12278
subst 5825 59 419 12279 3093
intro 12280
mp 2254 3093 6037
intro 12282
dne 12283
mp 2252 12281 12284
intro 12285
mp 2251 3093 3093
intro 12287
intro 12288
mp 2254 3093 12289
intro 12290
dne 12291
mp 2251 12286 12292
intro 12293
mp 2255 3093 3093
intro 12295
intro 12296
mp 2257 3093 12297
intro 12298
dne 12299
mp 2255 12294 12300
intro 12301
mp 2257 3093 6061
intro 12303
dne 12304
mp 1104 12302 12305
intro 12306
mp 2258 12307 3093
mp 5824 3093 12308
intro 12309
gen 12310
mp 2260 3093 12311
intro 12312
dne 12313
mp 5823 3093 12314
intro 12315
gen 12316
mp 2263 3093 12317
intro 12318
dne 12319
intro 12320
intro 12321
intro 12322
gen 12323
gen 12324
gen 12325
gen 12326
gen 12327
mp 2297 12139 12328
intro 12329
spec 888 1 3093
imp 2810 2210
imp 12332 89
imp 12333 89
imp 975 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 2649 89
all 12346
= 302 1781
imp 12348 89
all 12349
imp 12350 89
+ 435 17
= 302 12352
imp 12351 12353
+ 1781 1
= 12355 51
imp 12356 89
all 12357
imp 12358 89
imp 12359 191
imp 12360 89
imp 12354 12361
imp 12362 89
imp 12363 2092
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
spec 2101 17 3093
spec 12371 5 12372
imp 2738 2210
imp 12374 89
imp 12375 89
imp 1104 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
= 419 59
imp 12388 89
imp 2810 12389
imp 12390 89
imp 12391 89
imp 975 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
spec 12385 59 3093
= 912 984
imp 12402 89
all 12403
imp 12404 89
+ 989 435
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12405 12411
imp 12412 89
imp 12413 89
imp 982 12414
imp 12415 89
imp 12416 89
imp 247 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
= 69 70
imp 12426 89
imp 2208 12427
imp 12428 89
imp 12429 89
imp 12425 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
spec 12398 5 3093
= 59 59
imp 12437 89
imp 2649 12438
imp 12439 89
imp 12440 89
imp 1447 12441
imp 12442 89
spec 12433 1 3093
mp 1447 3093 3093
mp 2649 3093 3093
mp 12437 12446 9755
intro 12447
mp 12440 12445 12448
intro 12449
mp 12443 12444 12450
intro 12451
mp 12435 12436 12452
intro 12453
mp 12400 12401 12454
intro 12455
mp 12387 3093 12456
intro 12457
gen 12458
mp 12347 12373 12459
intro 12460
dne 12461
mp 12345 3093 12462
intro 12463
gen 12464
mp 887 12331 12465
intro 12466
dne 12467
gen 12468
gen 12469
mp 2226 12330 12470
intro 12471
imp 2058 89
all 12473
imp 12474 89
= 302 18
imp 12475 12476
+ 2057 1
= 12478 51
imp 12479 89
all 12480
imp 12481 89
imp 12482 191
imp 12483 89
imp 12477 12484
imp 12485 89
imp 12486 89
all 12487
= 25 902
imp 12489 89
all 12490
imp 12491 89
= 8 2057
imp 12492 12493
= 2060 17
imp 12495 89
all 12496
imp 12497 89
imp 12498 191
imp 12499 89
imp 12494 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
spec 898 8 3093
spec 12505 51 12506
imp 12347 89
imp 811 191
= 1781 435
imp 940 1858
imp 12511 89
imp 12512 89
imp 12510 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 117 12527
imp 12528 89
imp 12509 12529
imp 12530 89
imp 12531 89
all 12532
spec 2051 1 3093
spec 2050 5 12534
imp 2208 89
all 12536
imp 12537 89
spec 12536 1 3093
= 5024 2057
imp 2056 12540
imp 2064 1471
imp 12542 89
imp 12541 12543
imp 12544 89
imp 12545 12532
imp 12546 89
spec 2647 5 3093
mp 12545 3093 3093
mp 12531 12549 3093
intro 12550
mp 12547 12548 12551
intro 12552
mp 2649 12539 12553
intro 12554
mp 12538 3093 12555
intro 12556
gen 12557
mp 12533 12535 12558
intro 12559
dne 12560
mp 12508 3093 12561
intro 12562
gen 12563
mp 12488 12507 12564
intro 12565
dne 12566
gen 12567
gen 12568
mp 2102 12472 12569
intro 12570
s 369
+ 12572 1
= 12573 17
imp 12574 89
all 12575
imp 12576 89
imp 12577 191
= 25 369
imp 12579 89
all 12580
imp 12581 89
= 1043 844
= 912 1933
imp 12584 89
all 12585
imp 12586 89
+ 1938 435
= 17 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12587 12593
imp 12594 89
imp 12595 89
imp 1930 12596
imp 12597 89
imp 12598 89
imp 247 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 1745
imp 12608 89
imp 12609 89
imp 12583 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12582 12624
imp 12625 89
imp 12578 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
all 12631
imp 2051 12632
all 12633
imp 311 191
= 25 0
imp 12636 89
all 12637
imp 12638 89
= 1043 0
= 912 234
imp 12641 89
all 12642
imp 12643 89
+ 239 435
= 17 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
imp 12652 89
imp 289 12653
imp 12654 89
imp 12655 89
imp 247 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 1745
imp 12665 89
imp 12666 89
imp 12640 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12639 12681
imp 12682 89
imp 12635 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
all 12688
ind 2051
imp 315 900
imp 216 89
all 12692
imp 12693 89
= 902 0
imp 12664 1018
imp 12696 89
imp 12697 89
imp 12695 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12694 12712
imp 12713 89
imp 12691 12714
imp 12715 89
spec 12686 0 3093
imp 315 12716
spec 1041 0 3093
spec 12718 1 12719
imp 9730 315
imp 97 12721
spec 210 0 3093
spec 12722 1 12723
spec 97 1 3093
mp 97 12724 12725
refl 0
law 12727
subst 191 0 1 3093 12728
mp 191 3093 12729
intro 12730
mp 9730 12726 12731
mp 315 12720 12732
mp 12716 12717 12733
intro 12734
mp 12688 3093 12735
intro 12736
imp 315 1241
imp 12664 1890
imp 12739 89
imp 12740 89
imp 12695 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12694 12755
imp 12756 89
imp 12738 12757
imp 12758 89
spec 12686 51 3093
subst 5916 1 0 3093 6027
spec 1322 0 3093
subst 12759 0 1 12761 12762
mp 12759 12760 12763
intro 12764
mp 12688 3093 12765
intro 12766
mp 192 12737 12767
intro 12768
dne 12769
gen 12770
mp 12689 12690 12771
spec 198 1 3093
mp 192 12773 3093
= 1983 112
imp 12775 89
all 12776
imp 12777 89
imp 12778 191
= 113 632
imp 12780 89
all 12781
imp 12782 89
= 1781 948
imp 2017 1858
imp 12785 89
imp 12786 89
imp 12784 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12783 12801
imp 12802 89
imp 12779 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
= 633 17
imp 12809 89
all 12810
imp 12811 89
imp 12812 191
= 25 127
imp 12814 89
all 12815
imp 12816 89
= 1043 590
imp 1806 1745
imp 12819 89
imp 12820 89
imp 12818 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12817 12835
imp 12836 89
imp 12813 12837
imp 12838 89
imp 12839 89
all 12840
= 912 17
imp 12842 89
all 12843
imp 12844 89
imp 12845 191
= 1043 761
imp 1513 1745
imp 12848 89
imp 12849 89
imp 12847 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 5075 12864
imp 12865 89
imp 12846 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
spec 12871 1 3093
= 1654 127
imp 12873 89
all 12874
imp 12875 89
imp 12876 191
= 128 634
imp 12878 89
all 12879
imp 12880 89
= 1477 913
imp 1695 2268
imp 12883 89
imp 12884 89
imp 12882 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12881 12899
imp 12900 89
imp 12877 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
= 912 369
imp 12907 89
all 12908
imp 12909 89
imp 12910 191
= 1922 761
imp 1513 1961
imp 12913 89
imp 12914 89
imp 12912 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 2827 12929
imp 12930 89
imp 12911 12931
imp 12932 89
imp 12933 89
all 12934
imp 12017 89
all 12936
imp 12937 89
spec 12938 6 3093
= 8945 435
imp 12940 89
all 12941
imp 12942 89
imp 12943 191
= 2148 844
imp 12945 89
all 12946
imp 12947 89
= 2153 1053
imp 8991 2836
imp 12950 89
imp 12951 89
imp 12949 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12948 12966
imp 12967 89
imp 12944 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12876 216
imp 1548 1702
imp 12975 89
imp 12976 89
imp 1695 12977
imp 12978 89
imp 12979 89
imp 12882 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12881 12994
imp 12995 89
imp 12974 12996
imp 12997 89
spec 12971 8 3093
= 8945 5
imp 13000 89
all 13001
imp 13002 89
imp 13003 8857
= 8 844
imp 13005 89
all 13006
imp 13007 89
= 902 1053
imp 975 8864
imp 13010 89
imp 13011 89
imp 8991 13012
imp 13013 89
imp 13014 89
imp 13009 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 13008 13029
imp 13030 89
imp 13004 13031
imp 13032 89
subst 6694 112 168 3093 7249
= 912 112
imp 13035 89
all 13036
imp 13037 89
imp 13038 1471
= 113 435
imp 13040 89
all 13041
imp 13042 89
= 1781 761
imp 1513 1833
imp 13045 89
imp 13046 89
imp 13044 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13043 13061
imp 13062 89
imp 13039 13063
imp 13064 89
= 5829 127
imp 13066 89
all 13067
imp 13068 89
imp 13069 2329
= 128 583
imp 13071 89
all 13072
imp 13073 89
= 1477 794
imp 8922 2339
imp 13076 89
imp 13077 89
imp 13075 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13074 13092
imp 13093 89
imp 13070 13094
imp 13095 89
= 5829 632
imp 13097 89
all 13098
imp 13099 89
imp 13100 191
= 1588 794
imp 8922 1631
imp 13103 89
imp 13104 89
imp 13102 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 5133 13119
imp 13120 89
imp 13101 13121
imp 13122 89
= 8945 632
imp 13124 89
all 13125
imp 13126 89
imp 13127 12636
= 633 844
imp 13129 89
all 13130
imp 13131 89
= 1588 1053
* 59 7354
= 13134 17
imp 13135 89
imp 1009 13136
imp 13137 89
imp 13138 89
imp 1624 13139
imp 13140 89
imp 13141 89
imp 8991 13142
imp 13143 89
imp 13144 89
imp 13133 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13132 13159
imp 13160 89
imp 13128 13161
imp 13162 89
imp 13123 13163
imp 13096 13164
= 1107 435
imp 13166 89
all 13167
imp 13168 89
imp 13169 1471
= 2148 590
imp 13171 89
all 13172
imp 13173 89
= 2153 904
imp 1157 2181
imp 13176 89
imp 13177 89
imp 13175 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13174 13192
imp 13193 89
imp 13170 13194
imp 13195 89
= 1107 634
imp 13197 89
all 13198
imp 13199 89
imp 13200 191
= 8955 904
imp 1157 9018
imp 13203 89
imp 13204 89
imp 13202 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 5203 13219
imp 13220 89
imp 13201 13221
imp 13222 89
= 9067 634
imp 13224 89
all 13225
imp 13226 89
imp 13227 216
= 912 948
imp 13229 89
all 13230
imp 13231 89
= 8955 1521
imp 9015 1702
imp 13234 89
imp 13235 89
imp 9102 13236
imp 13237 89
imp 13238 89
imp 13233 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13232 13253
imp 13254 89
imp 13228 13255
imp 13256 89
imp 13223 13257
imp 13196 13258
all 13259
spec 9435 17 9436
spec 13260 5 13261
spec 13165 1 13262
mp 13065 13263 3093
mp 12933 13264 3093
subst 13033 168 112 13034 13265
mp 12998 12999 13266
intro 13267
mp 12973 3093 13268
intro 13269
gen 13270
mp 12935 12939 13271
intro 13272
dne 13273
mp 12906 3093 13274
intro 13275
gen 13276
mp 12841 12872 13277
intro 13278
dne 13279
mp 12808 3093 13280
intro 13281
gen 13282
mp 196 12774 13283
intro 13284
dne 13285
mp 12631 3093 13286
intro 13287
+ 270 1
= 13289 5
imp 13290 89
all 13291
imp 13292 89
imp 13293 1241
= 8 168
imp 13295 89
all 13296
imp 13297 89
= 902 634
= 169 1521
imp 13300 89
all 13301
imp 13302 89
imp 13303 286
all 13304
all 13305
* 9187 5
s 13307
= 912 13308
imp 13309 89
all 13310
imp 13311 89
* 1 13308
+ 13313 435
= 17 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13312 13319
imp 13320 89
imp 13321 89
imp 13306 13322
imp 13323 89
imp 13324 89
imp 247 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 1890
imp 13334 89
imp 13335 89
imp 13299 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13298 13350
imp 13351 89
imp 13294 13352
imp 13353 89
spec 12629 51 3093
= 12573 5
imp 13356 89
all 13357
imp 13358 89
imp 13359 1241
= 8 369
imp 13361 89
all 13362
imp 13363 89
= 902 844
imp 12607 1890
imp 13366 89
imp 13367 89
imp 13365 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13364 13382
imp 13383 89
imp 13360 13384
imp 13385 89
spec 1322 6 3093
subst 13386 0 1 12761 13387
mp 13354 13355 13388
intro 13389
mp 12631 3093 13390
intro 13391
mp 192 13288 13392
intro 13393
dne 13394
gen 13395
intro 13396
gen 13397
mp 12634 12772 13398
mp 2052 12571 13399
intro 13400
= 112 17
imp 13402 89
= 17 112
imp 13404 89
imp 6138 89
= 633 5
imp 13407 89
all 13408
imp 13409 89
imp 13406 13410
imp 706 13411
spec 210 17 3093
spec 13412 112 13413
mp 1780 13414 9687
subst 9551 17 112 3093 9616
mp 13402 3093 13416
intro 13417
mp 13405 13415 13418
+ 632 5
= 13420 435
imp 13421 9319
+ 634 17
= 13423 583
imp 13424 9377
all 13425
= 4976 590
= 9188 948
imp 13428 89
all 13429
imp 13430 89
imp 13431 216
= 1107 913
imp 13433 89
all 13434
imp 13435 89
= 7374 1486
imp 7410 1702
imp 13438 89
imp 13439 89
imp 9222 13440
imp 13441 89
imp 13442 89
imp 13437 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13436 13457
imp 13458 89
imp 13432 13459
imp 13460 89
imp 7434 13461
imp 6725 13462
imp 13427 13463
all 13464
all 13465
= 1465 761
= 6613 127
imp 13468 89
all 13469
imp 13470 89
imp 13471 1471
= 128 794
imp 13473 89
all 13474
imp 13475 89
= 1477 1166
imp 6647 1557
imp 13478 89
imp 13479 89
imp 13477 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13476 13494
imp 13495 89
imp 13472 13496
imp 13497 89
= 6613 632
imp 13499 89
all 13500
imp 13501 89
imp 13502 191
= 633 794
imp 13504 89
all 13505
imp 13506 89
= 1588 1166
imp 6647 1631
imp 13509 89
imp 13510 89
imp 13508 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13507 13525
imp 13526 89
imp 13503 13527
imp 13528 89
= 10291 632
imp 13530 89
all 13531
imp 13532 89
imp 13533 216
= 633 1053
imp 13535 89
all 13536
imp 13537 89
= 1588 1167
imp 10326 1705
imp 13540 89
imp 13541 89
imp 13539 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13538 13556
imp 13557 89
imp 13534 13558
imp 13559 89
imp 13529 13560
imp 13498 13561
imp 13467 13562
all 13563
all 13564
all 13565
spec 1733 127 3093
spec 13566 112 13567
spec 13466 1 13568
spec 13426 17 13569
spec 13422 5 13570
mp 1918 13571 3093
mp 2360 13572 3093
mp 2385 13573 3093
mp 8888 3093 13574
intro 13575
gen 13576
mp 1920 13419 13577
intro 13578
dne 13579
mp 2041 3093 13580
intro 13581
= 1 18
= 13 51
= 736 112
imp 13585 89
all 13586
imp 13587 89
imp 13588 1241
= 113 112
imp 13590 89
all 13591
imp 13592 89
= 1781 583
imp 1830 1298
imp 13595 89
imp 13596 89
imp 1080 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13593 13614
imp 13615 89
imp 13589 13616
imp 13617 89
imp 13588 1471
imp 1080 1833
imp 13620 89
imp 13621 89
imp 13594 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13593 13636
imp 13637 89
imp 13619 13638
imp 13639 89
= 633 127
imp 13641 89
all 13642
imp 13643 89
imp 13644 2329
= 128 127
imp 13646 89
all 13647
imp 13648 89
= 1477 590
imp 1806 2339
imp 13651 89
imp 13652 89
imp 13650 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13649 13667
imp 13668 89
imp 13645 13669
imp 13670 89
imp 13644 191
imp 1806 2268
imp 13673 89
imp 13674 89
imp 13650 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13649 13689
imp 13690 89
imp 13672 13691
imp 13692 89
imp 13693 3096
imp 13671 13694
= 912 435
imp 13696 89
all 13697
imp 13698 89
imp 13699 1471
= 2148 435
imp 13701 89
all 13702
imp 13703 89
= 2153 761
imp 1513 2181
imp 13706 89
imp 13707 89
imp 13705 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13704 13722
imp 13723 89
imp 13700 13724
imp 13725 89
imp 13699 191
imp 1513 2836
imp 13728 89
imp 13729 89
imp 13705 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13704 13744
imp 13745 89
imp 13727 13746
imp 13747 89
imp 13748 104
imp 13726 13749
all 13750
= 5829 112
imp 13752 89
all 13753
imp 13754 89
imp 13755 1471
= 113 583
imp 13757 89
all 13758
imp 13759 89
= 1781 794
imp 8922 1833
imp 13762 89
imp 13763 89
imp 13761 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13760 13778
imp 13779 89
imp 13756 13780
imp 13781 89
imp 13755 191
imp 8922 1858
imp 13784 89
imp 13785 89
imp 13761 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13760 13800
imp 13801 89
imp 13783 13802
imp 13803 89
imp 13804 104
imp 13782 13805
all 13806
all 13807
spec 1884 17 3093
spec 13808 17 13809
spec 13751 5 13810
spec 13695 51 13811
subst 2609 112 17 3093 3093
mp 13640 13812 13813
spec 1911 17 3093
mp 13618 13814 13815
subst 5828 5 51 13816 5913
= 302 51
imp 1652 191
imp 1582 13819
spec 12020 168 12021
spec 13820 1 13821
= 7 632
imp 13823 89
all 13824
imp 13825 89
subst 6694 112 17 3093 7249
spec 92 168 3093
subst 13826 17 112 13827 13828
mp 1916 13822 13829
mp 1982 13830 3093
subst 5916 1 0 13831 6027
add0 51
law 13833
subst 13818 0 1 13832 13834
subst 13584 51 5 13817 13835
refl 8
law 13837
subst 13583 8 51 13836 13838
imp 13826 1241
= 1588 127
imp 1624 1298
imp 13842 89
imp 13843 89
imp 1268 13844
imp 13845 89
imp 13846 89
imp 13841 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13410 13861
imp 13862 89
imp 13840 13863
imp 13864 89
= 369 193
refl 168
law 13867
subst 13866 17 112 13827 13868
spec 1911 168 3093
subst 13865 168 369 13869 13870
subst 12051 51 8 13839 13871
mp 2041 3093 13872
intro 13873
mp 13403 13582 13874
intro 13875
dne 13876
mp 2041 3093 13877
intro 13878
= 13 0
= 2 0
= 113 369
imp 13882 89
all 13883
imp 13884 89
imp 706 9682
imp 1470 13886
imp 108 8675
imp 11990 13888
all 13889
spec 125 369 3093
spec 13890 17 13891
spec 13887 168 13892
mp 1775 13893 3093
spec 102 17 3093
mp 13885 13894 13895
mp 1916 13822 13896
mp 1982 13897 3093
subst 5916 1 0 13898 6027
add0 0
law 13900
subst 13881 0 1 13899 13901
subst 13880 0 5 12026 13902
subst 13583 8 0 13903 13838
= 1654 5
imp 13905 89
all 13906
imp 13907 89
imp 13908 900
= 8 634
imp 13910 89
all 13911
imp 13912 89
= 902 913
imp 1695 1018
imp 13915 89
imp 13916 89
imp 13914 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13913 13931
imp 13932 89
imp 13909 13933
imp 13934 89
imp 13908 13935
spec 1041 369 3093
spec 13936 168 13937
mp 1987 13938 12098
subst 12051 0 8 13904 13939
mp 2041 3093 13940
intro 13941
mp 9678 13879 13942
intro 13943
dne 13944
intro 13945
intro 13946
gen 13947
gen 13948
gen 13949
gen 13950
mp 2047 13401 13951
intro 13952
= 169 17
imp 13954 89
all 13955
imp 13956 89
imp 13957 1241
= 25 17
imp 13959 89
all 13960
imp 13961 89
= 1043 435
imp 1104 1298
imp 13964 89
imp 13965 89
imp 940 13966
imp 13967 89
imp 13968 89
imp 13963 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13962 13983
imp 13984 89
imp 13958 13985
imp 13986 89
* 52 51
= 13988 1
+ 5 0
= 13990 5
= 3571 17
= 1293 5
imp 13993 13618
imp 1351 13994
imp 1447 13995
imp 1447 13996
imp 13992 13997
= 3573 112
imp 13644 1241
imp 1548 1298
imp 14001 89
imp 14002 89
imp 1806 14003
imp 14004 89
imp 14005 89
imp 13650 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 13649 14020
imp 14021 89
imp 14000 14022
imp 14023 89
imp 1294 14024
imp 1351 14025
imp 2126 14026
imp 12425 14027
imp 13999 14028
all 14029
= 5038 127
imp 13699 1241
imp 2178 1298
imp 14033 89
imp 14034 89
imp 1513 14035
imp 14036 89
imp 14037 89
imp 13705 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 13704 14052
imp 14053 89
imp 14032 14054
imp 14055 89
imp 1294 14056
imp 1351 14057
imp 975 14058
imp 1268 14059
imp 14031 14060
all 14061
all 14062
= 5829 583
imp 14064 89
all 14065
imp 14066 89
imp 14067 1241
= 1114 583
imp 14069 89
all 14070
imp 14071 89
= 1119 794
imp 1194 1298
imp 14074 89
imp 14075 89
imp 8922 14076
imp 14077 89
imp 14078 89
imp 14073 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14072 14093
imp 14094 89
imp 14068 14095
imp 14096 89
imp 1294 14097
imp 1009 14098
imp 1104 14099
imp 940 14100
imp 13963 14101
all 14102
all 14103
all 14104
= 1107 590
imp 14106 89
all 14107
imp 14108 89
imp 14109 1112
= 2678 590
imp 14111 89
all 14112
imp 14113 89
= 2683 904
imp 2708 1200
imp 14116 89
imp 14117 89
imp 1157 14118
imp 14119 89
imp 14120 89
imp 14115 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14114 14135
imp 14136 89
imp 14110 14137
imp 14138 89
imp 1106 14139
imp 1009 14140
imp 1830 14141
imp 1080 14142
imp 13594 14143
all 14144
all 14145
all 14146
all 14147
= 6519 583
imp 14149 89
all 14150
imp 14151 89
imp 14152 1112
= 1114 761
imp 14154 89
all 14155
imp 14156 89
= 1119 1045
imp 6553 1203
imp 14159 89
imp 14160 89
imp 14158 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14157 14175
imp 14176 89
imp 14153 14177
imp 14178 89
imp 1106 14179
imp 1009 14180
imp 1104 14181
imp 1806 14182
imp 12818 14183
all 14184
all 14185
all 14186
all 14187
all 14188
spec 1235 5 3093
spec 14189 5 14190
spec 14148 51 14191
spec 14105 0 14192
spec 14063 1 14193
spec 14030 1 14194
spec 13998 51 14195
add0 5
law 14197
mp 13991 14196 14198
mp 843 14199 3093
mp 843 14200 3093
mp 301 14201 3093
* 7975 51
= 14203 1
= 14203 52
refl 13988
law 14206
subst 14205 52 1 7979 14207
subst 14204 52 1 7979 14208
mp 13989 14202 14209
mp 13987 3093 14210
intro 14211
gen 14212
mp 887 12331 14213
intro 14214
dne 14215
gen 14216
mp 1912 13953 14217
intro 14218
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 14223 14224
* 590 193
= 14226 14223
= 590 583
imp 14227 14228
* 761 193
= 14230 221
= 761 5
imp 14231 14232
all 14233
spec 229 583 3093
spec 14234 435 14235
spec 14229 1 14236
= 8018 8013
* 590 419
= 14239 1
* 435 69
= 127 1
* 69 435
* 419 583
= 14244 1
* 583 419
= 1 14246
= 14246 1
= 14246 8013
refl 14241
law 14250
subst 14249 69 7257 7277 14251
subst 14248 9816 9802 9985 14252
subst 14247 14241 9802 14253 14251
= 14244 7911
refl 14243
law 14256
subst 14255 69 7257 7277 14257
subst 14245 10073 9802 10119 14258
subst 14245 9802 14241 14254 14259
= 1 14244
imp 6893 10296
imp 3472 10332
imp 14263 89
imp 14264 89
imp 6647 14265
imp 14266 89
imp 14267 89
imp 6899 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 6898 14282
imp 14283 89
imp 14262 14284
imp 14285 89
imp 6730 10362
imp 5465 10398
imp 14288 89
imp 14289 89
imp 6760 14290
imp 14291 89
imp 14292 89
imp 6736 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 6735 14307
imp 14308 89
imp 14287 14309
imp 14310 89
* 324 583
= 14312 127
imp 9712 14313
imp 11099 14314
imp 11292 14315
imp 11268 14316
imp 14311 14317
imp 6800 10465
imp 5572 10512
imp 14320 89
imp 14321 89
imp 6830 14322
imp 14323 89
imp 14324 89
imp 6806 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 6805 14339
imp 14340 89
imp 14319 14341
imp 14342 89
= 5918 435
imp 5877 14344
imp 1194 14345
imp 11350 14346
imp 11326 14347
imp 14343 14348
all 14349
imp 6929 10578
imp 5681 10650
imp 14352 89
imp 14353 89
imp 6971 14354
imp 14355 89
imp 14356 89
imp 6935 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 6934 14371
imp 14372 89
imp 14351 14373
imp 14374 89
imp 2708 10677
imp 6553 14376
imp 11384 14377
imp 14375 14378
all 14379
all 14380
imp 7015 10689
imp 7083 10762
imp 14383 89
imp 14384 89
imp 7059 14385
imp 14386 89
imp 14387 89
imp 7023 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 7021 14402
imp 14403 89
imp 14382 14404
imp 14405 89
imp 3472 10787
imp 6647 14407
imp 6899 14408
imp 14406 14409
all 14410
all 14411
all 14412
spec 11499 435 11576
spec 14413 127 14414
spec 14381 112 14415
spec 14350 17 14416
spec 14318 5 14417
mp 14286 14418 3093
mp 11217 14419 3093
mp 11099 14420 3093
mp 1806 14421 3093
mp 975 14422 3093
subst 14261 14243 112 14423 14257
subst 14242 14243 14241 14260 14424
subst 11712 112 14241 14425 11586
= 1 9790
subst 14427 9787 11591 11719 11717
= 14239 8018
* 583 69
refl 14430
law 14431
subst 14429 69 7257 7277 14432
subst 14240 11756 11591 11889 14433
subst 14240 11591 9787 14428 14434
subst 14240 9787 14241 14426 14435
subst 14238 69 193 3093 14436
mp 14225 14237 14437
mp 14222 3093 14438
intro 14439
gen 14440
mp 9724 9759 14441
intro 14442
dne 14443
mp 14221 3093 14444
intro 14445
gen 14446
mp 5128 5129 14447
intro 14448
dne 14449
mp 14220 3093 14450
intro 14451
gen 14452
mp 9714 9715 14453
intro 14454
dne 14455
mp 13402 3093 14456
intro 14457
gen 14458
mp 9714 9715 14459
intro 14460
dne 14461
mp 37 3093 14462
intro 14463
gen 14464
mp 1779 9687 14465
intro 14466
dne 14467
mp 104 3093 14468
intro 14469
spec 11986 1 12022
mp 1775 14471 3093
mp 1879 14472 3093
subst 5916 1 0 14473 6027
subst 3096 0 1 14474 12025
mp 104 3093 14475
intro 14476
mp 9678 14470 14477
intro 14478
dne 14479
intro 14480
intro 14481
gen 14482
gen 14483
gen 14484
gen 14485
mp 1885 14219 14486
intro 14487
mp 1742 3093 3093
intro 14489
intro 14490
mp 1765 3093 14491
intro 14492
dne 14493
mp 1741 14494 3093
intro 14495
intro 14496
gen 14497
gen 14498
gen 14499
mp 1771 14488 14500
intro 14501
imp 1378 315
all 14503
imp 1736 14504
all 14505
imp 1351 315
all 14507
ind 1736
spec 1353 1 3093
mp 1351 14510 3093
subst 5916 1 51 14511 6027
spec 306 0 3093
subst 315 51 1 14512 14513
intro 14514
gen 14515
mp 14508 14509 14516
= 169 948
imp 14518 89
all 14519
imp 14520 89
imp 14521 286
all 14522
all 14523
* 1653 5
s 14525
= 736 14526
imp 14527 89
all 14528
imp 14529 89
* 1 14526
+ 14531 112
= 17 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14530 14537
imp 14538 89
imp 14539 89
imp 14524 14540
imp 14541 89
imp 14542 89
imp 247 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
= 5 374
imp 14552 89
imp 1009 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14551 14558
spec 1422 5 3093
spec 14559 1 14560
mp 1378 14561 3093
subst 5828 5 1413 3093 5913
= 302 369
imp 14564 89
all 14565
imp 14566 89
= 302 632
imp 14568 89
all 14569
imp 14570 89
= 302 639
imp 14572 89
all 14573
imp 14574 89
imp 315 14575
imp 14571 14576
spec 322 168 3093
spec 14577 1 14578
spec 306 17 3093
mp 14567 14579 14580
imp 1009 315
spec 14582 1 3093
mp 1412 14583 3093
mp 315 14581 14584
subst 315 1413 5 14563 14585
intro 14586
mp 1414 3093 3093
intro 14588
intro 14589
mp 1416 3093 14590
intro 14591
dne 14592
mp 1414 14587 14593
intro 14594
mp 1412 3093 3093
intro 14596
intro 14597
mp 1416 3093 14598
intro 14599
dne 14600
mp 1412 14595 14601
intro 14602
mp 1417 14603 3093
mp 311 3093 14604
intro 14605
gen 14606
mp 1419 14562 14607
intro 14608
dne 14609
intro 14610
gen 14611
intro 14612
gen 14613
mp 14506 14517 14614
mp 1737 14502 14615
intro 14616
imp 8949 8857
imp 9015 8864
imp 14619 89
imp 14620 89
imp 8991 14621
imp 14622 89
imp 14623 89
imp 8956 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 8954 14638
imp 14639 89
imp 14618 14640
imp 14641 89
imp 9071 4412
* 59 2661
= 14644 17
imp 14645 89
imp 1009 14646
imp 14647 89
imp 14648 89
imp 9126 14649
imp 14650 89
imp 14651 89
imp 9102 14652
imp 14653 89
imp 14654 89
imp 9078 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 9076 14669
imp 14670 89
imp 14643 14671
imp 14672 89
imp 13431 12695
* 59 2656
= 14675 17
imp 14676 89
imp 1009 14677
imp 14678 89
imp 14679 89
imp 7410 14680
imp 14681 89
imp 14682 89
imp 9222 14683
imp 14684 89
imp 14685 89
imp 13437 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 13436 14700
imp 14701 89
imp 14674 14702
imp 14703 89
* 634 1
* 983 14705
* 14706 902
= 14707 9796
s 9793
+ 14709 1
= 14710 13308
imp 14711 89
all 14712
imp 14713 89
+ 13313 9793
= 17 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14714 14720
imp 14721 89
imp 14722 89
imp 13306 14723
imp 14724 89
imp 14725 89
imp 247 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
s 9794
+ 14735 1
= 14736 1933
imp 14737 89
all 14738
imp 14739 89
+ 1938 9794
= 17 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 14747 89
imp 14748 89
imp 1930 14749
imp 14750 89
imp 14751 89
imp 247 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
+ 844 634
= 14761 948
+ 948 844
= 14763 913
= 736 1933
imp 14765 89
all 14766
imp 14767 89
+ 1938 112
= 17 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 14768 14774
imp 14775 89
imp 14776 89
imp 1930 14777
imp 14778 89
imp 14779 89
imp 247 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
* 9796 1
* 14789 1696
= 14790 9793
= 1696 0
imp 10295 14792
* 59 3612
= 14794 17
imp 14795 89
imp 1009 14796
imp 14797 89
imp 14798 89
imp 7502 14799
imp 14800 89
imp 14801 89
imp 10326 14802
imp 14803 89
imp 14804 89
imp 10302 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 10301 14819
imp 14820 89
imp 14793 14821
imp 14822 89
imp 14791 14823
imp 14788 14824
imp 10261 14825
imp 10288 14826
imp 14764 14827
+ 913 948
= 14829 1053
= 736 1599
imp 14831 89
all 14832
imp 14833 89
+ 1604 112
= 17 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14834 14840
imp 14841 89
imp 14842 89
imp 1596 14843
imp 14844 89
imp 14845 89
imp 247 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
= 8859 9794
= 2127 0
imp 10361 14856
* 59 3792
= 14858 17
imp 14859 89
imp 1009 14860
imp 14861 89
imp 14862 89
imp 7610 14863
imp 14864 89
imp 14865 89
imp 10392 14866
imp 14867 89
imp 14868 89
imp 10368 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 10367 14883
imp 14884 89
imp 14857 14885
imp 14886 89
imp 14855 14887
imp 14854 14888
imp 9015 14889
imp 10451 14890
imp 14830 14891
all 14892
+ 1053 913
= 14894 1521
= 736 1670
imp 14896 89
all 14897
imp 14898 89
+ 1675 112
= 17 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14899 14905
imp 14906 89
imp 14907 89
imp 1667 14908
imp 14909 89
imp 14910 89
imp 247 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
= 2661 0
imp 10464 14920
* 59 3936
= 14922 17
imp 14923 89
imp 1009 14924
imp 14925 89
imp 14926 89
imp 7720 14927
imp 14928 89
imp 14929 89
imp 10506 14930
imp 14931 89
imp 14932 89
imp 10471 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 10470 14947
imp 14948 89
imp 14921 14949
imp 14950 89
imp 14645 14951
imp 14919 14952
imp 9126 14953
imp 9102 14954
imp 14895 14955
all 14956
all 14957
= 2656 0
imp 10577 14959
* 59 3622
= 14961 17
imp 14962 89
imp 1009 14963
imp 14964 89
imp 14965 89
imp 10644 14966
imp 14967 89
imp 14968 89
imp 10620 14969
imp 14970 89
imp 14971 89
imp 10585 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 10583 14986
imp 14987 89
imp 14960 14988
imp 14989 89
imp 14676 14990
imp 1009 14991
imp 7410 14992
imp 9222 14993
imp 13437 14994
all 14995
all 14996
all 14997
imp 10688 1112
imp 10756 1200
imp 15000 89
imp 15001 89
imp 10732 15002
imp 15003 89
imp 15004 89
imp 10696 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 10694 15019
imp 15020 89
imp 14999 15021
imp 15022 89
imp 1106 15023
imp 1009 15024
imp 7502 15025
imp 10326 15026
imp 10302 15027
all 15028
all 15029
all 15030
all 15031
= 1043 1130
= 10795 583
imp 15034 89
all 15035
imp 15036 89
imp 15037 1112
= 1114 3445
imp 15039 89
all 15040
imp 15041 89
= 1119 5654
imp 10842 1203
imp 15044 89
imp 15045 89
imp 15043 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15042 15060
imp 15061 89
imp 15038 15062
imp 15063 89
imp 1106 15064
imp 1009 15065
imp 1104 15066
imp 10392 15067
imp 15033 15068
all 15069
all 15070
all 15071
all 15072
all 15073
spec 1235 948 3093
spec 15074 844 15075
spec 15032 902 15076
spec 14998 634 15077
spec 14958 9796 15078
spec 14893 983 15079
spec 14828 14705 15080
= 14763 1
s 2989
s 2984
= 15084 193
refl 15083
law 15086
subst 15085 2989 590 3093 15087
+ 435 583
+ 51 15089
+ 51 15090
= 1 15084
= 15084 1
+ 15090 51
+ 583 590
+ 51 15095
+ 15096 51
= 15097 1
+ 15089 51
+ 51 15099
+ 15095 51
+ 51 15101
= 15102 302
= 15101 1
+ 435 3024
+ 583 302
+ 51 1114
= 15106 15107
+ 590 8
+ 5 2678
= 15109 15110
all 15111
spec 34 435 3093
spec 15112 51 15113
spec 15108 583 15114
+ 435 2442
+ 583 2886
= 15117 1114
refl 15116
law 15119
subst 15118 2442 3024 7876 15120
+ 15095 1
+ 583 2678
= 15122 15123
+ 9993 1
= 15125 15109
all 15126
spec 23 435 3093
spec 15127 583 15128
spec 15124 51 15129
subst 15104 15116 15105 15121 15130
subst 15104 15105 15090 15115 15131
refl 15100
law 15133
subst 15103 15099 15090 15132 15134
+ 15096 1
+ 51 15122
= 15136 15137
spec 5028 15089 5029
spec 15138 51 15139
subst 15098 15100 15091 15135 15140
s 15090
= 1 15097
+ 15090 0
s 15144
+ 15096 0
s 15146
= 15147 193
add0 15090
law 15149
refl 15145
law 15151
subst 15148 15144 15090 15150 15152
addS 15090 0
law 15154
subst 15098 15145 15142 15153 15155
refl 15094
law 15157
subst 15143 15094 15142 15156 15158
= 2984 1
+ 3024 435
+ 3236 583
= 15162 1
+ 51 2127
+ 51 2661
= 15165 302
spec 7874 435 7875
refl 15164
law 15168
subst 15166 2127 15089 15167 15169
+ 51 2678
= 3242 15171
spec 5028 583 5029
spec 15172 435 15173
subst 15163 15164 15090 15170 15174
+ 1 583
= 2984 15176
refl 2989
law 15178
subst 15177 844 3024 7894 15179
subst 15160 15161 15090 15175 15180
subst 15085 2989 15090 15181 15087
subst 15093 15142 15094 15159 15182
subst 15093 15094 15091 15141 15183
subst 15092 15083 15091 15184 15087
+ 3024 3029
+ 3236 3024
= 15187 1
+ 583 3029
+ 51 15189
+ 590 3024
+ 51 15191
= 15192 302
= 15191 1
+ 590 302
= 15195 15171
+ 761 8
+ 5 3431
= 15197 15198
all 15199
spec 34 583 3093
spec 15200 51 15201
spec 15196 435 15202
subst 15194 15164 15090 15170 15203
refl 15190
law 15205
subst 15193 15189 15090 15204 15206
spec 15172 3029 15173
subst 15188 15190 15091 15207 15208
+ 3024 634
+ 3236 844
= 15211 3242
= 844 1
= 1114 15176
spec 15 435 3093
spec 15214 51 15215
= 1 2442
= 2442 1
+ 435 0
s 15219
= 7879 193
add0 435
law 15222
refl 15220
law 15224
subst 15221 15219 435 15223 15225
addS 435 0
law 15227
subst 15218 15220 634 15226 15228
refl 2920
law 15230
subst 15217 2920 634 15229 15231
subst 15213 2920 3029 15216 15232
refl 15210
law 15234
subst 15212 634 3029 15233 15235
+ 1 844
= 14763 15237
refl 14761
law 15239
subst 15238 844 3024 7894 15240
subst 15082 15210 15186 15236 15241
subst 15082 15186 15091 15209 15242
subst 15082 15091 15083 15185 15243
subst 15082 15083 948 15088 15244
mp 14762 15081 15245
mp 10261 15246 11210
spec 8598 5 8599
mp 1830 15248 3093
mp 14760 15247 15249
* 1053 112
s 15251
+ 15252 1
= 15253 1933
imp 15254 89
all 15255
imp 15256 89
+ 1938 15251
= 17 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15257 15263
imp 15264 89
imp 15265 89
imp 1930 15266
imp 15267 89
imp 15268 89
imp 247 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 5877 15277
spec 884 435 3093
spec 15278 1 15279
mp 9712 15280 3093
mp 14734 15250 15281
* 9796 983
* 15283 1696
= 15284 1
* 5 14705
* 15286 127
* 844 15287
* 983 1
* 15289 112
* 634 15290
+ 15288 15291
* 17 983
* 15293 435
* 948 15294
* 9797 127
* 844 15296
+ 15295 15297
= 15298 1
* 634 17
+ 6676 15300
* 844 112
+ 6678 15302
= 15303 8661
= 1 761
= 1 2984
subst 15306 2989 590 3093 15179
refl 590
law 15308
subst 15305 590 2989 15307 15309
= 15303 1
+ 6691 7907
+ 17 15312
+ 17 15313
* 15083 17
* 15084 112
= 1 15316
= 15316 1
* 15091 17
+ 51 15096
* 15320 112
= 15321 1
* 15090 17
+ 8057 15323
* 15096 112
+ 8060 15325
= 15326 1
+ 17 15323
+ 112 15325
= 15329 113
= 15325 1
* 15089 17
+ 8057 15332
* 15095 112
+ 8060 15334
= 15335 1
+ 17 15332
+ 112 15334
= 15338 113
= 15334 1
+ 7319 8058
+ 9850 8061
= 15342 1
+ 6691 8058
+ 9824 8061
+ 9824 1
= 15345 15346
refl 15344
law 15348
subst 15347 8058 7907 8067 15349
= 15342 8071
refl 15341
law 15352
subst 15351 7319 6691 9856 15353
subst 15343 15344 15312 15350 15354
* 15095 1
+ 8013 8018
= 15356 15357
spec 9997 583 9998
spec 15358 17 15359
subst 15340 15341 15312 15355 15360
refl 15337
law 15362
subst 15339 15332 15312 15361 15363
+ 1 15334
= 15335 15365
refl 15333
law 15367
subst 15366 8057 17 8073 15368
subst 15336 15337 15313 15364 15369
* 15096 1
+ 55 15356
= 15371 15372
spec 8084 15089 8085
spec 15373 17 15374
subst 15331 15333 15313 15370 15375
refl 15328
law 15377
subst 15330 15323 15313 15376 15378
+ 1 15325
= 15326 15380
refl 15324
law 15382
subst 15381 8057 17 8073 15383
subst 15327 15328 15314 15379 15384
* 15320 1
+ 55 15371
= 15386 15387
spec 8084 15090 8085
spec 15388 17 15389
subst 15322 15324 15314 15385 15390
= 15316 7274
refl 15315
law 15393
subst 15392 15083 15091 15184 15394
subst 15318 15319 15314 15391 15395
subst 15317 15315 15314 15396 15394
+ 17 6691
+ 7998 15398
+ 112 9824
+ 8001 15400
= 15401 1
+ 7907 15398
+ 17 15403
+ 8000 15400
+ 112 15405
= 15406 113
= 15405 1
+ 7907 6691
+ 17 15409
+ 8000 9824
+ 112 15411
= 15412 113
+ 8000 1
+ 1 8000
= 15414 15415
spec 15 7907 3093
spec 15416 6691 15417
refl 15410
law 15419
subst 15413 15409 15312 15418 15420
+ 8000 113
+ 112 15414
= 15422 15423
* 127 761
+ 15425 8
+ 15425 1
+ 5 15427
= 15426 15428
all 15429
spec 34 7907 3093
spec 15430 17 15431
spec 15424 6691 15432
subst 15408 15410 15313 15421 15433
refl 15404
law 15435
subst 15407 15403 15313 15434 15436
+ 8001 1
= 15438 15423
+ 4011 1
= 15440 8749
all 15441
spec 23 17 3093
spec 15442 7907 15443
spec 15439 15398 15444
subst 15402 15404 15314 15437 15445
+ 7998 15300
+ 8001 15302
= 15448 15438
= 15302 1
* 3029 17
* 3024 112
= 15452 1
+ 8057 7319
+ 8060 9850
= 15455 1
+ 17 7319
+ 112 9850
= 15458 113
refl 15457
law 15460
subst 15459 7319 6691 9856 15461
+ 1 9850
= 15455 15463
refl 15454
law 15465
subst 15464 8057 17 8073 15466
subst 15456 15457 15398 15462 15467
* 3024 1
+ 55 8013
= 15469 15470
spec 8084 435 8085
spec 15471 17 15472
subst 15453 15454 15398 15468 15473
= 15302 7274
refl 15300
law 15476
subst 15475 634 3029 15233 15477
subst 15450 15451 15398 15474 15478
refl 15447
law 15480
subst 15449 15300 15398 15479 15481
+ 1 15302
= 15303 15483
refl 15301
law 15485
subst 15484 6676 7998 8093 15486
subst 15311 15447 15399 15482 15487
subst 15311 15399 15314 15446 15488
subst 15311 15314 15315 15397 15489
subst 15304 2989 590 15310 15490
* 948 1
+ 15492 15297
= 15493 15303
= 1 15294
+ 583 634
= 15496 590
imp 6698 1112
imp 6553 14118
imp 15499 89
imp 15500 89
imp 6704 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 6703 15515
imp 15516 89
imp 15498 15517
imp 15518 89
+ 590 844
= 15520 761
* 70 435
= 15522 112
imp 14788 15523
imp 1806 15524
imp 11099 15525
imp 15521 15526
imp 14286 15527
+ 761 948
= 15529 794
= 2331 127
imp 14854 15531
imp 2178 15532
imp 11292 15533
imp 15530 15534
imp 14311 15535
all 15536
+ 794 913
= 15538 904
imp 14919 5919
imp 1194 15540
imp 1157 15541
imp 15539 15542
imp 14343 15543
all 15544
all 15545
imp 1009 1196
imp 2708 15547
imp 6553 15548
imp 6704 15549
imp 14375 15550
all 15551
all 15552
all 15553
imp 7015 1112
imp 7083 1200
imp 15556 89
imp 15557 89
imp 7059 15558
imp 15559 89
imp 15560 89
imp 7023 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 7021 15575
imp 15576 89
imp 15555 15577
imp 15578 89
imp 3472 1453
imp 6647 15580
imp 6899 15581
imp 15579 15582
all 15583
all 15584
all 15585
all 15586
imp 7128 1112
imp 7170 1203
imp 15589 89
imp 15590 89
imp 7134 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 7133 15605
imp 15606 89
imp 15588 15607
imp 15608 89
= 1043 1129
imp 6760 1454
imp 15610 15611
imp 15609 15612
all 15613
all 15614
all 15615
all 15616
all 15617
spec 1463 590 3093
spec 15618 583 15619
spec 15587 127 15620
spec 15554 634 15621
spec 15546 17 15622
spec 15537 5 15623
spec 15528 14705 15624
mp 15519 15625 3093
= 15520 1
subst 15306 2989 15090 15181 15179
= 15520 2678
refl 15496
law 15630
subst 15629 634 3029 15233 15631
subst 15627 15189 15090 15204 15632
subst 15627 15090 2989 15628 15633
subst 15627 2989 590 3093 15634
mp 15497 15626 15635
mp 1806 15636 3093
mp 1830 15637 3093
mp 14734 15638 15281
refl 15287
law 15640
subst 15495 15287 17 15639 15641
* 844 1
+ 6678 15643
= 15644 15303
= 1 15296
= 2989 590
imp 7368 3694
imp 7410 5923
imp 15649 89
imp 15650 89
imp 6553 15651
imp 15652 89
imp 15653 89
imp 7375 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 7373 15668
imp 15669 89
imp 15648 15670
imp 15671 89
imp 7460 1112
imp 7502 1200
imp 15674 89
imp 15675 89
imp 6647 15676
imp 15677 89
imp 15678 89
imp 7467 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 7465 15693
imp 15694 89
imp 15673 15695
imp 15696 89
= 2984 761
* 14789 127
= 15699 112
imp 5877 15700
imp 10261 15701
imp 11099 15702
imp 15698 15703
imp 15697 15704
imp 7568 10296
imp 7610 10332
imp 15707 89
imp 15708 89
imp 6760 15709
imp 15710 89
imp 15711 89
imp 7575 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 7573 15726
imp 15727 89
imp 15706 15728
imp 15729 89
= 4760 794
= 1549 127
imp 5903 15732
imp 9015 15733
imp 11292 15734
imp 15731 15735
imp 15730 15736
all 15737
imp 7678 10362
imp 7720 10398
imp 15740 89
imp 15741 89
imp 6830 15742
imp 15743 89
imp 15744 89
imp 7685 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 7683 15759
imp 15760 89
imp 15739 15761
imp 15762 89
= 4850 904
imp 11179 2332
imp 9126 15765
imp 1157 15766
imp 15764 15767
imp 15763 15768
all 15769
all 15770
= 6925 1486
imp 15772 89
all 15773
imp 15774 89
imp 15775 10465
= 6796 1166
imp 15777 89
all 15778
imp 15779 89
= 10584 1121
imp 10644 10512
imp 15782 89
imp 15783 89
imp 6971 15784
imp 15785 89
imp 15786 89
imp 15781 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15780 15801
imp 15802 89
imp 15776 15803
imp 15804 89
imp 1009 5919
imp 7410 15806
imp 6553 15807
imp 7375 15808
imp 15805 15809
all 15810
all 15811
all 15812
= 7011 1167
imp 15814 89
all 15815
imp 15816 89
imp 15817 1112
= 6925 1129
imp 15819 89
all 15820
imp 15821 89
= 10695 3333
imp 7059 15002
imp 15824 89
imp 15825 89
imp 15823 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15822 15840
imp 15841 89
imp 15818 15842
imp 15843 89
imp 7502 1453
imp 6647 15845
imp 7467 15846
imp 15844 15847
all 15848
all 15849
all 15850
all 15851
spec 15618 844 15619
spec 15852 112 15853
spec 15813 435 15854
spec 15771 17 15855
spec 15738 983 15856
spec 15705 1 15857
mp 15672 15858 3093
mp 15647 15859 3093
mp 1806 15860 3093
mp 14760 15861 15249
mp 9712 15862 3093
refl 15290
law 15864
subst 15646 15290 17 15863 15865
subst 15645 17 15290 15866 15486
subst 15494 17 15287 15642 15867
subst 15299 15301 9796 15491 15868
* 1 7924
* 112 435
* 5 15871
* 1 15872
* 435 583
* 112 15874
* 5 15875
* 1 15876
* 5 9824
* 1 15878
* 1 6686
* 127 435
* 5 15881
* 1 15882
* 127 15874
* 5 15884
* 1 15885
* 127 583
* 5 15887
* 1 15888
+ 15886 15889
+ 15883 15890
+ 15880 15891
+ 15879 15892
+ 15877 15893
+ 15873 15894
+ 15870 15895
= 1 15298
+ 15877 15879
+ 15873 15898
+ 15870 15899
+ 15892 15900
* 17 15874
* 5 15902
* 583 590
* 435 15904
* 17 15905
* 5 15906
+ 15907 9805
+ 15903 15908
+ 9802 15909
* 17 15887
* 5 15911
* 127 15904
* 17 15913
* 5 15914
* 127 590
* 17 15916
* 5 15917
+ 15915 15918
+ 15912 15919
+ 7254 15920
+ 15910 15921
= 15922 1
+ 15879 15891
+ 15877 15924
+ 15873 15925
+ 15870 15926
+ 15880 15927
+ 15918 15909
+ 15915 15929
+ 15912 15930
+ 7254 15931
+ 9802 15932
= 15933 1
+ 15880 15926
+ 15870 15935
+ 9802 15931
+ 7254 15937
+ 7254 1
= 15938 15939
= 15937 1
+ 15880 15925
+ 15873 15942
+ 9802 15930
+ 15912 15944
+ 15912 1
= 15945 15946
= 15944 1
+ 15880 15924
+ 15877 15949
+ 9802 15929
+ 15915 15951
+ 15915 1
= 15952 15953
+ 15918 1
+ 9802 15955
+ 9802 1
+ 15918 15957
= 15956 15958
+ 9825 8
+ 5 9827
= 15960 15961
all 15962
spec 34 15880 3093
spec 15963 15879 15964
spec 15959 15891 15965
refl 15950
law 15967
subst 15954 15949 15893 15966 15968
+ 9802 15953
+ 15915 15957
= 15970 15971
spec 15963 15877 15964
spec 15972 15924 15973
subst 15948 15950 15894 15969 15974
refl 15943
law 15976
subst 15947 15942 15894 15975 15977
+ 9802 15946
+ 15912 15957
= 15979 15980
spec 15963 15873 15964
spec 15981 15925 15982
subst 15941 15943 15895 15978 15983
refl 15936
law 15985
subst 15940 15935 15895 15984 15986
+ 9802 15939
+ 7254 15957
= 15988 15989
spec 15963 15870 15964
spec 15990 15926 15991
subst 15934 15936 15896 15987 15992
+ 15891 15900
+ 15880 15994
+ 15909 15921
+ 9802 15996
= 15997 15957
= 15996 1
+ 15879 15890
+ 15877 16000
+ 15873 16001
+ 15870 16002
+ 15883 16003
+ 15918 15908
+ 15915 16005
+ 15912 16006
+ 7254 16007
+ 15903 16008
= 16009 1
+ 15883 16002
+ 15870 16011
+ 15903 16007
+ 7254 16013
= 16014 15939
= 16013 1
+ 15883 16001
+ 15873 16017
+ 15903 16006
+ 15912 16019
= 16020 15946
= 16019 1
+ 15883 16000
+ 15877 16023
+ 15903 16005
+ 15915 16025
= 16026 15953
+ 15903 15955
+ 15903 1
+ 15918 16029
= 16028 16030
* 112 15904
* 17 16032
+ 16033 8
+ 16033 1
+ 5 16035
= 16034 16036
all 16037
spec 34 15883 3093
spec 16038 15879 16039
spec 16031 15890 16040
refl 16024
law 16042
subst 16027 16023 15924 16041 16043
+ 15903 15953
+ 15915 16029
= 16045 16046
spec 16038 15877 16039
spec 16047 16000 16048
subst 16022 16024 15925 16044 16049
refl 16018
law 16051
subst 16021 16017 15925 16050 16052
+ 15903 15946
+ 15912 16029
= 16054 16055
spec 16038 15873 16039
spec 16056 16001 16057
subst 16016 16018 15926 16053 16058
refl 16012
law 16060
subst 16015 16011 15926 16059 16061
+ 15903 15939
+ 7254 16029
= 16063 16064
spec 16038 15870 16039
spec 16065 16002 16066
subst 16010 16012 15927 16062 16067
+ 15890 15900
+ 15883 16069
+ 15908 15921
+ 15903 16071
= 16072 16029
= 16071 1
+ 15879 15889
+ 15877 16075
+ 15873 16076
+ 15870 16077
+ 15886 16078
+ 15918 9805
+ 15915 16080
+ 15912 16081
+ 7254 16082
+ 15907 16083
= 16084 1
+ 15886 16077
+ 15870 16086
+ 15907 16082
+ 7254 16088
= 16089 15939
= 16088 1
+ 15886 16076
+ 15873 16092
+ 15907 16081
+ 15912 16094
= 16095 15946
= 16094 1
+ 15886 16075
+ 15877 16098
+ 15907 16080
+ 15915 16100
= 16101 15953
+ 15907 15955
+ 15907 1
+ 15918 16104
= 16103 16105
* 590 761
* 583 16107
* 112 16108
* 17 16109
+ 16110 8
+ 16110 1
+ 5 16112
= 16111 16113
all 16114
spec 34 15886 3093
spec 16115 15879 16116
spec 16106 15889 16117
refl 16099
law 16119
subst 16102 16098 16000 16118 16120
+ 15907 15953
+ 15915 16104
= 16122 16123
spec 16115 15877 16116
spec 16124 16075 16125
subst 16097 16099 16001 16121 16126
refl 16093
law 16128
subst 16096 16092 16001 16127 16129
+ 15907 15946
+ 15912 16104
= 16131 16132
spec 16115 15873 16116
spec 16133 16076 16134
subst 16091 16093 16002 16130 16135
refl 16087
law 16137
subst 16090 16086 16002 16136 16138
+ 15907 15939
+ 7254 16104
= 16140 16141
spec 16115 15870 16116
spec 16142 16077 16143
subst 16085 16087 16003 16139 16144
+ 15889 15900
+ 15886 16146
+ 9805 15921
+ 15907 16148
= 16149 16104
= 16148 1
+ 15889 15899
+ 15870 16152
+ 9805 15920
+ 7254 16154
= 16155 15939
= 16154 1
+ 15889 15898
+ 15873 16158
+ 9805 15919
+ 15912 16160
= 16161 15946
= 16160 1
+ 15889 15879
+ 15877 16164
+ 9805 15918
+ 15915 16166
= 16167 15953
+ 9805 1
+ 1 9805
= 16169 16170
spec 15 15889 3093
spec 16171 15879 16172
refl 16165
law 16174
subst 16168 16164 16075 16173 16175
+ 9805 15953
+ 15915 16169
= 16177 16178
* 112 9812
* 17 16180
+ 16181 8
+ 16181 1
+ 5 16183
= 16182 16184
all 16185
spec 34 15889 3093
spec 16186 15877 16187
spec 16179 15879 16188
subst 16163 16165 16076 16176 16189
refl 16159
law 16191
subst 16162 16158 16076 16190 16192
+ 9805 15946
+ 15912 16169
= 16194 16195
spec 16186 15873 16187
spec 16196 15898 16197
subst 16157 16159 16077 16193 16198
refl 16153
law 16200
subst 16156 16152 16077 16199 16201
+ 9805 15939
+ 7254 16169
= 16203 16204
spec 16186 15870 16187
spec 16205 15899 16206
subst 16151 16153 16078 16202 16207
refl 16147
law 16209
subst 16150 16146 16078 16208 16210
+ 15908 1
+ 15907 16169
= 16212 16213
+ 16110 5
+ 16215 1
= 16216 16111
all 16217
spec 23 15886 3093
spec 16218 15889 16219
spec 16214 15900 16220
subst 16074 16147 16079 16211 16221
subst 16074 16079 16003 16145 16222
refl 16070
law 16224
subst 16073 16069 16003 16223 16225
+ 15909 1
+ 15903 16212
= 16227 16228
+ 16033 5
+ 16230 1
= 16231 16034
all 16232
spec 23 15883 3093
spec 16233 15890 16234
spec 16229 15900 16235
subst 15999 16070 16004 16226 16236
subst 15999 16004 15927 16068 16237
refl 15995
law 16239
subst 15998 15994 15927 16238 16240
+ 15910 1
+ 9802 16227
= 16242 16243
+ 9825 5
+ 16245 1
= 16246 15960
all 16247
spec 23 15880 3093
spec 16248 15891 16249
spec 16244 15900 16250
subst 15923 15995 15928 16241 16251
subst 15923 15928 15896 15993 16252
+ 15892 15291
+ 15910 15297
= 16255 16242
= 15297 1
+ 15870 15879
* 3029 16258
+ 7254 15918
* 3024 16260
= 16261 1
+ 15873 15877
+ 16258 16263
+ 15912 15915
+ 16260 16265
= 16266 1
+ 15879 16263
+ 15870 16268
+ 15918 16265
+ 7254 16270
= 16271 15939
= 16270 1
+ 15879 15877
+ 15873 16274
+ 15918 15915
+ 15912 16276
= 16277 15946
+ 1 15918
= 15955 16279
spec 15 15879 3093
spec 16280 15877 16281
refl 16275
law 16283
subst 16278 16274 15898 16282 16284
+ 15918 15946
+ 15912 15955
= 16286 16287
* 435 761
* 112 16289
* 17 16290
+ 16291 8
+ 16291 1
+ 5 16293
= 16292 16294
all 16295
spec 34 15879 3093
spec 16296 15873 16297
spec 16288 15877 16298
subst 16273 16275 15899 16285 16299
refl 16269
law 16301
subst 16272 16268 15899 16300 16302
+ 16260 1
+ 7254 15955
= 16304 16305
* 17 15871
+ 16307 5
+ 16308 1
+ 16307 8
= 16309 16310
all 16311
spec 23 15870 3093
spec 16312 15879 16313
spec 16306 16263 16314
subst 16267 16269 15900 16303 16315
* 51 16258
* 435 16258
+ 16317 16318
* 51 16260
* 583 16260
+ 16320 16321
= 16322 1
+ 16258 16318
+ 16260 16321
= 16325 16304
= 16321 1
* 435 15870
* 435 15879
+ 16328 16329
* 583 7254
* 583 15918
+ 16331 16332
= 16333 1
+ 15873 16329
+ 15912 16332
= 16336 15946
= 16332 1
* 435 15878
* 1 16339
* 583 15917
* 5 16341
= 16342 59
= 16341 1
* 435 9824
* 5 16345
* 583 15916
* 17 16347
= 16348 70
= 16347 1
* 15871 583
* 15887 1
* 127 8013
= 16352 16353
* 9882 1
* 435 59
= 16355 16356
all 16357
spec 86 112 3093
spec 16358 435 16359
spec 16354 583 16360
* 7303 583
* 583 127
* 16363 590
= 16364 7938
spec 9854 112 9855
refl 16362
law 16367
subst 16365 7303 15871 16366 16368
= 1 16364
* 16363 1
* 583 3920
= 16371 16372
spec 9867 112 9868
spec 16373 583 16374
subst 16370 16362 16345 16375 16368
subst 16350 16362 16351 16369 16376
subst 16350 16351 15875 16361 16377
refl 16346
law 16379
subst 16349 16345 15875 16378 16380
* 9877 9824
spec 9879 9824 9880
* 9882 9824
* 8058 15916
* 1 15916
= 16385 16386
refl 16384
law 16388
subst 16387 9882 9877 9887 16389
= 1 16385
spec 9894 9824 9895
subst 16391 16384 16339 16392 16389
subst 16344 16384 16382 16390 16393
subst 16344 16382 16346 16383 16394
subst 16344 16346 15876 16381 16395
refl 16340
law 16397
subst 16343 16339 15876 16396 16398
* 7272 15878
* 11803 1
* 5 8013
= 16401 16402
spec 85 435 7933
spec 16403 15878 16404
* 6690 15878
* 7330 15917
* 1 15917
= 16407 16408
spec 9854 1 9855
refl 16406
law 16411
subst 16409 6690 7272 16410 16412
= 1 16407
spec 9867 1 9868
spec 7333 15878 16415
subst 16414 16406 16329 16416 16412
subst 16338 16406 16400 16413 16417
subst 16338 16400 16340 16405 16418
subst 16338 16340 15877 16399 16419
refl 16335
law 16421
subst 16337 16329 15877 16420 16422
+ 1 16332
= 16333 16424
= 16331 1
* 435 7924
* 1 16427
* 583 7253
* 5 16429
= 16430 59
= 16429 1
* 5 7303
* 17 16363
= 16434 70
refl 16433
law 16436
subst 16435 7303 15871 16366 16437
* 9877 112
spec 9879 112 9880
* 9882 112
* 8058 127
= 16442 8768
refl 16441
law 16444
subst 16443 9882 9877 9887 16445
= 1 16442
spec 9894 112 9895
subst 16447 16441 16427 16448 16445
subst 16432 16441 16439 16446 16449
subst 16432 16439 16433 16440 16450
subst 16432 16433 15872 16438 16451
refl 16428
law 16453
subst 16431 16427 15872 16452 16454
* 7272 7924
spec 16403 7924 16404
* 6690 7924
* 7330 7253
* 1 7253
= 16459 16460
refl 16458
law 16462
subst 16461 6690 7272 16410 16463
= 1 16459
spec 7333 7924 16415
subst 16465 16458 16328 16466 16463
subst 16426 16458 16456 16464 16467
subst 16426 16456 16428 16457 16468
subst 16426 16428 15873 16455 16469
refl 16330
law 16471
subst 16425 16328 15873 16470 16472
subst 16334 16335 16263 16423 16473
* 583 15939
+ 16331 8013
= 16475 16476
spec 10030 15870 10031
spec 16477 15879 16478
subst 16327 16330 16263 16474 16479
refl 16324
law 16481
subst 16326 16318 16263 16480 16482
+ 1 16321
= 16322 16484
= 16320 1
* 51 15870
* 51 15879
+ 16487 16488
* 51 7254
* 51 15918
+ 16490 16491
= 16492 1
+ 15870 16488
+ 7254 16491
= 16495 15939
spec 56 15879 3093
refl 16494
law 16498
subst 16496 16488 15879 16497 16499
+ 1 16491
= 16492 16501
spec 56 15870 3093
refl 16489
law 16504
subst 16502 16487 15870 16503 16505
subst 16493 16494 16258 16500 16506
* 51 15939
+ 16490 55
= 16508 16509
* 51 8
+ 233 55
= 16511 16512
all 16513
spec 74 51 3093
spec 16514 15870 16515
spec 16510 15879 16516
subst 16486 16489 16258 16507 16517
refl 16319
law 16519
subst 16485 16317 16258 16518 16520
subst 16323 16324 16264 16483 16521
spec 15471 16258 15472
subst 16262 16319 16264 16522 16523
subst 16262 16264 15900 16316 16524
* 3029 15290
* 3024 15296
= 16527 15469
= 15296 1
* 1 11803
+ 64 16530
* 16531 112
* 10068 127
= 16533 1
* 64 112
* 16530 112
+ 16535 16536
* 9831 127
+ 7258 16538
= 16539 1
+ 15870 16536
+ 7254 16538
= 16542 15939
= 16538 1
* 11803 112
* 1 16545
* 9830 127
* 5 16547
= 16548 59
= 16547 1
* 5 9850
* 590 127
* 17 16552
= 16553 70
spec 8019 112 8020
refl 16551
law 16556
subst 16554 9850 9824 16555 16557
spec 11807 112 11808
subst 16550 16551 15878 16558 16559
refl 16546
law 16561
subst 16549 16545 15878 16560 16562
* 9831 1
* 5 11805
= 16564 16565
spec 85 11803 7933
spec 16566 112 16567
subst 16544 16546 15879 16563 16568
refl 16541
law 16570
subst 16543 16536 15879 16569 16571
+ 1 16538
= 16539 16573
* 7257 1
* 5 70
= 16575 16576
spec 85 5 7933
spec 16577 112 16578
refl 16537
law 16580
subst 16574 16535 15870 16579 16581
subst 16540 16541 16258 16572 16582
* 10068 1
+ 16575 16564
= 16584 16585
+ 7259 5
* 16587 1
+ 7260 59
= 16588 16589
all 16590
spec 80 64 3093
spec 16591 16530 16592
spec 16586 112 16593
subst 16534 16537 16258 16583 16594
= 15296 8768
= 9797 1
+ 5 11803
* 16598 1
= 10140 1
+ 59 16401
= 10145 1
+ 64 16401
+ 7257 1
= 10149 16604
= 10144 1
* 5 7911
= 10154 1
* 64 583
spec 16577 583 16578
= 10159 7938
= 70 7906
spec 66 5 3093
spec 16612 1 16613
refl 2331
law 16615
subst 16611 59 64 16614 16616
= 1 10159
spec 7266 1 7267
spec 84 583 16619
subst 16618 2331 16607 16620 16616
subst 16608 2331 16609 16617 16621
subst 16608 16609 16530 16610 16622
= 10170 70
refl 16402
law 16625
subst 16624 8013 7911 8021 16626
spec 11807 1 11808
subst 16606 16402 16607 16627 16628
subst 16606 16607 16530 16623 16629
refl 16603
law 16631
subst 16605 16401 16530 16630 16632
+ 1 10144
= 10145 16634
refl 16601
law 16636
subst 16635 59 64 16614 16637
subst 16602 16603 16531 16633 16638
* 10139 1
+ 70 11805
= 16640 16641
spec 9507 11803 9508
spec 16642 1 16643
subst 16600 16601 16531 16639 16644
= 9797 64
= 9796 1
* 3024 5
= 10196 1
+ 233 7330
= 10199 1
+ 5 7330
= 10202 25
refl 16652
law 16654
subst 16653 7330 11803 11814 16655
+ 1 9907
= 10199 16657
spec 56 5 3093
refl 16650
law 16660
subst 16658 233 5 16659 16661
subst 16651 16652 16598 16656 16662
spec 8080 5 8086
subst 16649 16650 16598 16663 16664
= 9796 7906
refl 983
law 16667
subst 16666 844 3024 7894 16668
subst 16647 16648 16598 16665 16669
refl 15289
law 16671
subst 16646 983 16598 16670 16672
subst 16597 16599 16531 16645 16673
subst 16596 15289 16531 16674 15865
subst 16529 16532 16258 16595 16675
refl 16526
law 16677
subst 16528 15290 16258 16676 16678
* 1 15296
= 15297 16680
refl 15291
law 16682
subst 16681 634 3029 15233 16683
subst 16257 16526 16259 16679 16684
subst 16257 16259 15900 16525 16685
refl 16254
law 16687
subst 16256 15291 15900 16686 16688
+ 1 15297
= 15298 16690
= 15295 1
+ 15880 15883
* 3024 16693
+ 9802 15903
* 3236 16695
= 16696 1
+ 16693 15890
+ 16695 1
+ 9802 16029
= 16699 16700
spec 16248 15883 16249
spec 16701 15890 16702
* 51 16693
* 583 16693
+ 16704 16705
* 51 16695
* 590 16695
+ 16707 16708
= 16709 1
+ 16693 16705
+ 16695 16708
= 16712 16699
= 16708 1
+ 15889 15886
spec 16171 15886 16172
* 583 15880
* 583 15883
+ 16717 16718
* 590 9802
* 590 15903
+ 16720 16721
= 16722 1
+ 15889 16718
+ 9805 16721
= 16725 16169
= 16721 1
* 583 15882
* 1 16728
* 590 15902
* 5 16730
= 16731 59
= 16730 1
* 583 15881
* 5 16734
* 590 15874
* 17 16736
= 16737 70
= 16736 1
* 583 435
* 127 16740
* 590 583
* 435 16742
= 16743 6690
spec 8019 435 8020
refl 16741
law 16746
subst 16744 16740 15874 16745 16747
* 15887 435
* 9803 1
* 435 8018
= 16750 16751
spec 7334 583 7335
spec 16752 435 16753
* 16363 435
* 10090 583
= 16756 7911
spec 8019 127 8020
refl 16755
law 16759
subst 16757 16363 15887 16758 16760
= 1 16756
* 10090 1
* 590 6690
= 16763 16764
spec 11793 127 11794
spec 16765 435 16766
subst 16762 16755 16734 16767 16760
subst 16739 16755 16749 16761 16768
subst 16739 16749 16741 16754 16769
subst 16739 16741 15884 16748 16770
refl 16735
law 16772
subst 16738 16734 15884 16771 16773
* 11803 15881
spec 11807 15881 11808
* 7330 15881
* 9907 15874
* 1 15874
= 16778 16779
refl 16777
law 16781
subst 16780 7330 11803 11814 16782
= 1 16778
spec 11821 15881 11822
subst 16784 16777 16728 16785 16782
subst 16733 16777 16775 16783 16786
subst 16733 16775 16735 16776 16787
subst 16733 16735 15885 16774 16788
refl 16729
law 16790
subst 16732 16728 15885 16789 16791
* 7911 15882
* 7914 1
* 5 8018
= 16794 16795
spec 85 583 7933
spec 16796 15882 16797
* 8013 15882
* 8015 15902
* 1 15902
= 16800 16801
refl 16799
law 16803
subst 16802 8013 7911 8021 16804
= 1 16800
spec 11793 1 11794
spec 9866 15882 16807
subst 16806 16799 16718 16808 16804
subst 16727 16799 16793 16805 16809
subst 16727 16793 16729 16798 16810
subst 16727 16729 15886 16792 16811
refl 16724
law 16813
subst 16726 16718 15886 16812 16814
+ 1 16721
= 16722 16816
= 16720 1
* 583 6686
* 1 16819
* 590 6691
* 5 16821
= 16822 59
= 16821 1
* 5 16363
= 10091 70
refl 16825
law 16827
subst 16826 16363 15887 16758 16828
* 11803 127
spec 11807 127 11808
* 7330 127
* 9907 435
= 16833 7272
refl 16832
law 16835
subst 16834 7330 11803 11814 16836
= 1 16833
spec 11821 127 11822
subst 16838 16832 16819 16839 16836
subst 16824 16832 16830 16837 16840
subst 16824 16830 16825 16831 16841
subst 16824 16825 15888 16829 16842
refl 16820
law 16844
subst 16823 16819 15888 16843 16845
* 7911 6686
spec 16796 6686 16797
* 8013 6686
* 8015 6691
* 1 6691
= 16850 16851
refl 16849
law 16853
subst 16852 8013 7911 8021 16854
= 1 16850
spec 9866 6686 16807
subst 16856 16849 16717 16857 16854
subst 16818 16849 16847 16855 16858
subst 16818 16847 16820 16848 16859
subst 16818 16820 15889 16846 16860
refl 16719
law 16862
subst 16817 16717 15889 16861 16863
subst 16723 16724 16715 16815 16864
* 590 15957
+ 16720 8018
= 16866 16867
* 761 8
+ 11673 9912
= 16869 16870
all 16871
spec 74 583 3093
spec 16872 15880 16873
spec 16868 15883 16874
subst 16714 16719 16715 16865 16875
subst 16714 16715 15890 16716 16876
refl 16711
law 16878
subst 16713 16705 15890 16877 16879
+ 1 16708
= 16709 16881
= 16707 1
* 51 15880
* 51 15883
+ 16884 16885
* 51 9802
* 51 15903
+ 16887 16888
= 16889 1
+ 15880 16885
+ 9802 16888
= 16892 15957
spec 56 15883 3093
refl 16891
law 16895
subst 16893 16885 15883 16894 16896
+ 1 16888
= 16889 16898
spec 56 15880 3093
refl 16886
law 16901
subst 16899 16884 15880 16900 16902
subst 16890 16891 16693 16897 16903
* 51 15957
+ 16887 55
= 16905 16906
spec 16514 15880 16515
spec 16907 15883 16908
subst 16883 16886 16693 16904 16909
refl 16706
law 16911
subst 16882 16704 16693 16910 16912
subst 16710 16711 16698 16880 16913
spec 8080 16693 8086
subst 16697 16706 16698 16914 16915
subst 16697 16698 15892 16703 16916
* 3024 15287
* 3236 15294
= 16919 8078
= 15294 1
* 1 9877
+ 64 16922
* 16923 127
+ 7257 11591
* 16925 435
= 16926 1
* 64 127
* 16922 127
+ 16928 16929
* 11591 435
+ 10073 16931
= 16932 1
+ 15880 16929
+ 9802 16931
= 16935 15957
= 16931 1
* 9877 127
* 1 16938
* 7907 435
* 5 16940
= 16941 59
= 16940 1
* 5 6688
* 17 16740
= 16945 70
spec 9854 127 9855
refl 16944
law 16948
subst 16946 6688 15881 16947 16949
spec 9879 127 9880
subst 16943 16944 15882 16950 16951
refl 16939
law 16953
subst 16942 16938 15882 16952 16954
* 11591 1
* 5 8004
= 16956 16957
spec 85 9877 7933
spec 16958 127 16959
subst 16937 16939 15883 16955 16960
refl 16934
law 16962
subst 16936 16929 15883 16961 16963
+ 1 16931
= 16932 16965
spec 16577 127 16578
refl 16930
law 16968
subst 16966 16928 15880 16967 16969
subst 16933 16934 16693 16964 16970
* 16925 1
+ 16575 16956
= 16972 16973
spec 16591 16922 16592
spec 16974 127 16975
subst 16927 16930 16693 16971 16976
= 15294 7272
= 15293 1
+ 1 7272
* 5 16980
* 17 16598
= 16982 1
* 5 7272
+ 59 16984
* 17 11803
+ 69 16986
= 16987 1
+ 64 16984
+ 7257 16986
= 16990 16604
= 16986 1
* 64 435
spec 16577 435 16578
= 9787 7911
refl 1549
law 16996
subst 16995 59 64 16614 16997
= 1 9787
spec 84 435 16619
subst 16999 1549 16984 17000 16997
subst 16992 1549 16993 16998 17001
subst 16992 16993 16922 16994 17002
refl 16989
law 17004
subst 16991 16984 16922 17003 17005
+ 1 16986
= 16987 17007
refl 16985
law 17009
subst 17008 59 64 16614 17010
subst 16988 16989 16923 17006 17011
spec 9492 1 9493
spec 72 7272 17013
subst 16983 16985 16923 17012 17014
= 15293 70
= 983 1
* 3029 1
= 16648 1
+ 55 6690
= 16650 1
+ 1 6690
= 16652 8
refl 17022
law 17024
subst 17023 6690 7272 16410 17025
+ 1 7330
= 16650 17027
spec 56 1 3093
refl 17020
law 17030
subst 17028 55 1 17029 17031
subst 17021 17022 16980 17026 17032
spec 15471 1 15472
subst 17019 17020 16980 17033 17034
= 983 64
refl 14705
law 17037
subst 17036 634 3029 15233 17038
subst 17017 17018 16980 17035 17039
refl 15286
law 17041
subst 17016 14705 16980 17040 17042
subst 16979 16981 16923 17015 17043
subst 16978 15286 16923 17044 15641
subst 16921 16924 16693 16977 17045
refl 16918
law 17047
subst 16920 15287 16693 17046 17048
* 1 15294
= 15295 17050
refl 15288
law 17052
subst 17051 844 3024 7894 17053
subst 16692 16918 16694 17049 17054
subst 16692 16694 15892 16917 17055
refl 15292
law 17057
subst 16691 15288 15892 17056 17058
subst 15299 16254 15901 16689 17059
subst 15299 15901 15896 16253 17060
subst 15897 15292 15896 17061 17058
* 5 15874
* 1 17063
+ 17064 16530
+ 16922 17065
+ 64 17066
* 17067 3867
* 17 15904
* 5 17069
+ 17070 9831
+ 11591 17071
+ 7257 17072
+ 127 435
* 17073 17074
= 17075 1
+ 15870 15880
+ 17077 15926
+ 7254 9802
+ 17079 15931
= 17080 1
+ 17079 1
= 17082 15989
spec 16312 15880 16313
spec 17083 15926 17084
subst 17081 15936 15896 15987 17085
* 64 3867
* 17066 3867
+ 17087 17088
* 7257 17074
* 17072 17074
+ 17090 17091
= 17092 1
+ 17077 17088
+ 17079 17091
= 17095 17082
= 17091 1
+ 15873 15883
+ 17098 16001
+ 15912 15903
+ 17100 16006
= 17101 1
+ 17100 1
= 17103 16055
* 112 9803
* 17 17105
+ 17106 5
+ 17107 1
+ 17106 8
= 17108 17109
all 17110
spec 23 15873 3093
spec 17111 15883 17112
spec 17104 16001 17113
subst 17102 16018 15926 16053 17114
* 16922 3867
* 17065 3867
+ 17116 17117
* 11591 17074
* 17071 17074
+ 17119 17120
= 17121 1
+ 17098 17117
+ 17100 17120
= 17124 17103
= 17120 1
+ 15877 15886
+ 17127 16075
+ 15915 15907
+ 17129 16080
= 17130 1
+ 17129 1
= 17132 16123
* 435 16107
* 112 17134
* 17 17135
+ 17136 5
+ 17137 1
+ 17136 8
= 17138 17139
all 17140
spec 23 15877 3093
spec 17141 15886 17142
spec 17133 16075 17143
subst 17131 16099 16001 16121 17144
* 17064 3867
* 16530 3867
+ 17146 17147
* 17070 17074
* 9831 17074
+ 17149 17150
= 17151 1
+ 17127 17147
+ 17129 17150
= 17154 17132
= 17150 1
* 16530 127
+ 16536 17157
+ 16538 10074
= 17159 1
+ 15879 17157
+ 15918 10074
= 17162 15955
= 10074 1
* 1 16830
= 10085 59
= 10084 1
subst 17167 16825 15888 16829 16831
refl 17165
law 17169
subst 17166 16830 15888 17168 17170
spec 16566 127 16567
subst 17164 17165 15889 17171 17172
refl 17161
law 17174
subst 17163 17157 15889 17173 17175
+ 1 10074
= 17159 17177
refl 17158
law 17179
subst 17178 16536 15879 16569 17180
subst 17160 17161 16075 17176 17181
* 9831 128
+ 16538 16564
= 17183 17184
* 9834 8
* 9834 5
+ 17187 10108
= 17186 17188
all 17189
spec 74 16530 3093
spec 17190 112 17191
spec 17185 127 17192
subst 17156 17158 16075 17182 17193
refl 17153
law 17195
subst 17155 17147 16075 17194 17196
+ 1 17150
= 17151 17198
= 17149 1
* 17064 112
* 17064 127
+ 17201 17202
* 17070 127
* 17070 435
+ 17204 17205
= 17206 1
+ 15877 17202
+ 15915 17205
= 17209 15953
= 17205 1
* 17063 127
* 1 17212
* 17069 435
* 5 17214
= 17215 59
= 17214 1
* 15874 127
* 5 17218
* 15904 435
* 17 17220
= 17221 70
= 17220 1
* 435 15887
* 583 9803
= 17225 1
* 15881 583
* 15874 1
* 435 8013
= 17228 17229
spec 7334 435 7335
spec 17230 583 17231
* 6688 583
* 16740 590
= 17234 7938
refl 17233
law 17236
subst 17235 6688 15881 16947 17237
= 1 17234
* 16740 1
* 583 6690
= 17240 17241
spec 9867 127 9868
spec 17242 583 17243
subst 17239 17233 17224 17244 17237
subst 17226 17233 17227 17238 17245
subst 17226 17227 15884 17232 17246
* 435 16363
* 583 10090
= 17249 8013
refl 17248
law 17251
subst 17250 16363 15887 16758 17252
* 15904 1
* 583 8018
= 17254 17255
spec 9867 583 9868
spec 17256 127 17257
subst 17223 17248 17224 17253 17258
subst 17223 17224 15884 17247 17259
refl 17219
law 17261
subst 17222 17218 15884 17260 17262
* 17069 1
* 17 17254
= 17264 17265
spec 7266 15874 7267
spec 17266 127 17267
subst 17217 17219 15885 17263 17268
refl 17213
law 17270
subst 17216 17212 15885 17269 17271
* 17070 1
* 5 17264
= 17273 17274
spec 85 17063 7933
spec 17275 127 17276
subst 17211 17213 15886 17272 17277
refl 17208
law 17279
subst 17210 17202 15886 17278 17280
+ 1 17205
= 17206 17282
= 17204 1
* 17063 112
* 1 17285
* 17069 127
* 5 17287
= 17288 59
= 17287 1
* 15874 112
* 5 17291
* 15904 127
* 17 17293
= 17294 70
= 17293 1
* 435 9850
* 583 16552
= 17298 8013
refl 17297
law 17300
subst 17299 9850 9824 16555 17301
spec 17256 112 17257
subst 17296 17297 16345 17302 17303
subst 17296 16345 15875 16378 17304
refl 17292
law 17306
subst 17295 17291 15875 17305 17307
spec 17266 112 17267
subst 17290 17292 15876 17308 17309
refl 17286
law 17311
subst 17289 17285 15876 17310 17312
spec 17275 112 17276
subst 17284 17286 15877 17313 17314
refl 17203
law 17316
subst 17283 17201 15877 17315 17317
subst 17207 17208 17127 17281 17318
* 17070 128
+ 17204 17273
= 17320 17321
* 112 16107
* 17 17323
* 17324 8
* 17324 5
* 17324 1
+ 17326 17327
= 17325 17328
all 17329
spec 74 17064 3093
spec 17330 112 17331
spec 17322 127 17332
subst 17200 17203 17127 17319 17333
refl 17148
law 17335
subst 17199 17146 17127 17334 17336
subst 17152 17153 17128 17197 17337
* 17071 1
+ 17273 16564
= 17339 17340
+ 17324 5
* 17342 1
+ 17327 59
= 17343 17344
all 17345
spec 80 17064 3093
spec 17346 16530 17347
spec 17341 3867 17348
subst 17126 17148 17128 17338 17349
subst 17126 17128 16001 17145 17350
refl 17123
law 17352
subst 17125 17117 16001 17351 17353
+ 1 17120
= 17121 17355
= 17119 1
* 16922 112
+ 17358 16929
* 11591 127
+ 17360 16931
= 17361 1
+ 15873 16929
+ 15912 16931
= 17364 15946
refl 17363
law 17366
subst 17365 16929 15883 16961 17367
= 17361 16965
= 17360 1
* 1 16439
* 7907 127
* 5 17372
= 17373 59
= 17372 1
subst 17375 16433 15872 16438 16440
refl 17371
law 17377
subst 17374 16439 15872 17376 17378
spec 16958 112 16959
subst 17370 17371 15873 17379 17380
refl 17359
law 17382
subst 17369 17358 15873 17381 17383
subst 17362 17363 17098 17368 17384
* 11591 128
+ 17360 16956
= 17386 17387
* 11598 8
* 11598 5
* 11598 1
+ 17390 17391
= 17389 17392
all 17393
spec 74 16922 3093
spec 17394 112 17395
spec 17388 127 17396
subst 17357 17359 17098 17385 17397
refl 17118
law 17399
subst 17356 17116 17098 17398 17400
subst 17122 17123 17099 17354 17401
* 17072 1
+ 16956 17339
= 17403 17404
+ 11598 5
* 17406 1
+ 17391 59
= 17407 17408
all 17409
spec 80 16922 3093
spec 17410 17065 17411
spec 17405 3867 17412
subst 17097 17118 17099 17402 17413
subst 17097 17099 15926 17115 17414
refl 17094
law 17416
subst 17096 17088 15926 17415 17417
+ 1 17091
= 17092 17419
= 17090 1
+ 16535 16928
+ 7258 10073
= 17423 1
+ 15870 16928
+ 7254 10073
= 17426 15939
refl 17425
law 17428
subst 17427 16928 15880 16967 17429
+ 1 10073
= 17423 17431
refl 17422
law 17433
subst 17432 16535 15870 16579 17434
subst 17424 17425 17077 17430 17435
* 7257 128
+ 7258 16575
= 17437 17438
* 7259 8
* 7259 5
+ 17441 7260
= 17440 17442
all 17443
spec 74 64 3093
spec 17444 112 17445
spec 17439 127 17446
subst 17421 17422 17077 17436 17447
refl 17089
law 17449
subst 17420 17087 17077 17448 17450
subst 17093 17094 17078 17418 17451
* 17073 1
+ 16575 17403
= 17453 17454
spec 16591 17066 16592
spec 17455 3867 17456
subst 17076 17089 17078 17452 17457
subst 17076 17078 15896 17086 17458
* 17067 902
* 17073 1696
= 17461 17453
= 2148 11067
spec 15 127 3093
spec 17463 112 17464
refl 17460
law 17466
subst 17462 902 3867 17465 17467
* 1 1696
= 15284 17469
= 15283 1
* 16598 16980
* 10139 16598
= 17473 1
+ 16923 17065
+ 16925 1
+ 11591 1
+ 7257 17477
= 17476 17478
+ 16587 1
+ 7259 8
= 17480 17481
all 17482
spec 23 64 3093
spec 17483 16922 17484
spec 17479 17065 17485
* 11803 16980
+ 16981 17487
* 9830 16598
+ 16982 17489
= 17490 1
+ 16923 17487
+ 16925 17489
= 17493 17476
= 17489 1
+ 16530 17064
+ 9831 1
+ 1 9831
= 17497 17498
spec 15 16530 3093
spec 17499 17064 17500
* 11803 7272
+ 16401 17502
* 9830 11803
+ 10144 17504
= 17505 1
+ 16530 17502
+ 9831 17504
= 17508 17497
= 17504 1
* 5 16779
* 5 15904
* 17 17512
= 17513 1
* 64 15874
spec 16577 15874 16578
* 59 15874
* 69 15904
* 1 15904
= 17518 17519
refl 17517
law 17521
subst 17520 59 64 16614 17522
= 1 17518
spec 84 15874 16619
subst 17524 17517 17511 17525 17522
subst 17514 17517 17515 17523 17526
subst 17514 17515 17064 17516 17527
* 583 7272
* 5 17529
* 590 11803
* 17 17531
= 17532 70
= 17531 1
* 1 16740
* 5 16742
= 17536 59
refl 17535
law 17538
subst 17537 16740 15874 16745 17539
* 7911 435
spec 16796 435 16797
* 8013 435
* 8015 583
= 17544 7911
refl 17543
law 17546
subst 17545 8013 7911 8021 17547
= 1 17544
spec 9866 435 16807
subst 17549 17543 17529 17550 17547
subst 17534 17543 17541 17548 17551
subst 17534 17541 17535 17542 17552
subst 17534 17535 16779 17540 17553
refl 17530
law 17555
subst 17533 17529 16779 17554 17556
spec 11807 7272 11808
subst 17510 17530 17511 17557 17558
subst 17510 17511 17064 17528 17559
refl 17507
law 17561
subst 17509 17502 17064 17560 17562
+ 1 17504
= 17505 17564
refl 17503
law 17566
subst 17565 16401 16530 16630 17567
subst 17506 17507 17496 17563 17568
* 9830 8
+ 10144 11805
= 17570 17571
* 9833 8
* 9833 5
+ 17574 10099
= 17573 17575
all 17576
spec 74 11803 3093
spec 17577 1 17578
spec 17572 7272 17579
subst 17495 17503 17496 17569 17580
subst 17495 17496 17065 17501 17581
refl 17492
law 17583
subst 17494 17487 17065 17582 17584
+ 1 17489
= 17490 17586
refl 17488
law 17588
subst 17587 16981 16923 17015 17589
subst 17491 17492 17475 17585 17590
spec 16642 16980 16643
subst 17474 17488 17475 17591 17592
subst 17474 17475 17067 17486 17593
* 16598 14705
* 10139 983
= 17596 16640
refl 17595
law 17598
subst 17597 14705 16980 17040 17599
* 1 983
= 15283 17601
refl 14706
law 17603
subst 17602 983 16598 16670 17604
subst 17471 17595 17472 17600 17605
subst 17471 17472 17067 17594 17606
refl 14707
law 17608
subst 17470 14706 17067 17607 17609
subst 15285 17460 17068 17468 17610
subst 15285 17068 15896 17459 17611
subst 15285 15896 15292 17062 17612
subst 15285 15292 9796 15869 17613
mp 14708 15282 17614
mp 14704 3093 17615
intro 17616
gen 17617
mp 9714 9715 17618
intro 17619
dne 17620
mp 14673 3093 17621
intro 17622
gen 17623
mp 9714 9715 17624
intro 17625
dne 17626
mp 14642 3093 17627
intro 17628
gen 17629
mp 9714 9715 17630
intro 17631
dne 17632
intro 17633
intro 17634
intro 17635
gen 17636
gen 17637
gen 17638
gen 17639
gen 17640
mp 1734 14617 17641
intro 17642
mp 1221 3093 3093
intro 17644
intro 17645
mp 1223 3093 17646
intro 17647
dne 17648
spec 1116 112 3093
mp 1044 17650 3093
intro 17651
mp 1118 17649 17652
= 14243 112
= 14244 127
* 5826 590
= 17656 435
* 6688 761
= 17658 583
* 16740 794
= 17660 1
= 1 590
= 6613 1132
imp 17663 89
all 17664
imp 17665 89
+ 1137 794
= 17 17667
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
imp 17666 17672
imp 17673 89
imp 17674 89
imp 1128 17675
imp 17676 89
imp 17677 89
imp 247 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
= 6726 3447
imp 17687 89
all 17688
imp 17689 89
+ 3452 904
= 17 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17690 17696
imp 17697 89
imp 17698 89
imp 3444 17699
imp 17700 89
imp 17701 89
imp 247 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
= 736 3447
imp 17711 89
all 17712
imp 17713 89
+ 3452 112
= 17 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
imp 17714 17720
imp 17721 89
imp 17722 89
imp 3444 17723
imp 17724 89
imp 17725 89
imp 247 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
= 590 1
imp 17734 17735
imp 17710 17736
= 736 5440
imp 17738 89
all 17739
imp 17740 89
+ 5445 112
= 17 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17741 17747
imp 17748 89
imp 17749 89
imp 5437 17750
imp 17751 89
imp 17752 89
imp 247 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 104
imp 5465 17762
all 17763
spec 1451 904 3093
spec 17764 583 17765
spec 17737 17 17766
mp 17686 17767 3093
mp 1157 17768 3093
refl 583
law 17770
subst 17662 583 17 17769 17771
* 7272 794
= 17773 112
= 1 583
= 6519 1169
imp 17776 89
all 17777
imp 17778 89
+ 1174 761
= 17 17780
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
imp 17779 17785
imp 17786 89
imp 17787 89
imp 1165 17788
imp 17789 89
imp 17790 89
imp 247 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
= 736 1132
imp 17800 89
all 17801
imp 17802 89
+ 1137 112
= 17 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 17803 17809
imp 17810 89
imp 17811 89
imp 1128 17812
imp 17813 89
imp 17814 89
imp 247 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 6675
imp 17686 17824
imp 17734 104
imp 3472 17826
all 17827
spec 1451 794 3093
spec 17828 435 17829
spec 17825 5 17830
mp 17799 17831 3093
mp 1194 17832 3093
refl 435
law 17834
subst 17775 435 5 17833 17835
* 70 794
= 17837 112
= 1107 1523
imp 17839 89
all 17840
imp 17841 89
+ 1528 590
= 17 17843
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17842 17848
imp 17849 89
imp 17850 89
imp 1520 17851
imp 17852 89
imp 17853 89
imp 247 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
= 6519 1488
imp 17863 89
all 17864
imp 17865 89
+ 1493 761
= 17 17867
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 17866 17872
imp 17873 89
imp 17874 89
imp 1485 17875
imp 17876 89
imp 17877 89
imp 247 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 11179 5825
imp 17886 17887
imp 11123 104
imp 1194 17889
all 17890
spec 1451 590 3093
spec 17891 127 17892
spec 17888 1 17893
mp 17862 17894 3093
= 633 8543
imp 17896 89
all 17897
imp 17898 89
+ 8548 127
= 17 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17899 17905
imp 17906 89
imp 17907 89
imp 8542 17908
imp 17909 89
imp 17910 89
imp 247 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
+ 794 590
= 1119 17920
= 4685 10037
= 127 761
imp 17922 17923
= 11067 13
= 435 5
imp 17925 17926
all 17927
spec 46 112 3093
spec 17928 590 17929
spec 17924 794 17930
= 5342 1
+ 904 761
= 1 17933
refl 17920
law 17935
subst 17934 17920 904 3093 17936
subst 17932 904 17920 17937 3093
mp 17921 17931 17938
subst 17919 112 590 17939 3093
mp 5903 17895 17940
subst 8664 127 1 17941 8690
subst 17838 1 127 17942 3093
subst 17774 5 435 17836 17943
subst 17661 17 583 17772 17944
intro 17945
mp 1196 3093 3093
intro 17947
intro 17948
mp 1198 3093 17949
intro 17950
dne 17951
mp 1196 17946 17952
intro 17953
mp 1009 3093 3093
intro 17955
intro 17956
mp 1198 3093 17957
intro 17958
dne 17959
mp 1009 17954 17960
intro 17961
mp 1199 3093 3093
intro 17963
intro 17964
mp 1201 3093 17965
intro 17966
dne 17967
mp 1199 17962 17968
intro 17969
mp 1194 3093 3093
intro 17971
intro 17972
mp 1201 3093 17973
intro 17974
dne 17975
mp 1194 17970 17976
intro 17977
mp 1202 3093 3093
intro 17979
intro 17980
mp 1204 3093 17981
intro 17982
dne 17983
mp 1202 17978 17984
intro 17985
mp 1157 3093 3093
intro 17987
intro 17988
mp 1204 3093 17989
intro 17990
dne 17991
mp 1157 17986 17992
intro 17993
mp 1205 3093 3093
intro 17995
intro 17996
mp 1207 3093 17997
intro 17998
dne 17999
mp 1205 17994 18000
intro 18001
mp 1120 3093 3093
intro 18003
intro 18004
mp 1207 3093 18005
intro 18006
dne 18007
mp 1120 18002 18008
intro 18009
mp 1208 18010 3093
mp 17659 3093 18011
intro 18012
gen 18013
mp 1210 3093 18014
intro 18015
dne 18016
mp 17657 3093 18017
intro 18018
gen 18019
mp 1213 3093 18020
intro 18021
dne 18022
mp 17655 3093 18023
intro 18024
gen 18025
mp 1216 3093 18026
intro 18027
dne 18028
mp 17654 3093 18029
intro 18030
gen 18031
mp 1219 17653 18032
intro 18033
dne 18034
intro 18035
intro 18036
intro 18037
intro 18038
intro 18039
gen 18040
gen 18041
gen 18042
gen 18043
gen 18044
gen 18045
gen 18046
mp 1464 17643 18047
intro 18048
= 633 14526
imp 18050 89
all 18051
imp 18052 89
+ 14531 127
= 17 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 18053 18059
imp 18060 89
imp 18061 89
imp 14524 18062
imp 18063 89
imp 18064 89
imp 247 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 14551 104
imp 18073 18074
all 18075
all 18076
imp 1451 18077
all 18078
imp 1351 104
imp 1292 18080
all 18081
all 18082
ind 1451
spec 1353 5 3093
mp 1292 18085 3093
subst 3096 51 1 14512 18086
intro 18087
intro 18088
gen 18089
gen 18090
mp 18083 18084 18091
= 17 374
imp 18093 89
imp 1009 18094
imp 18095 89
imp 18096 89
all 18097
= 169 913
imp 18099 89
all 18100
imp 18101 89
imp 18102 286
all 18103
all 18104
* 8944 5
s 18106
= 736 18107
imp 18108 89
all 18109
imp 18110 89
* 1 18107
+ 18112 112
= 17 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18111 18118
imp 18119 89
imp 18120 89
imp 18105 18121
imp 18122 89
imp 18123 89
imp 247 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
= 5 642
imp 18133 89
imp 6513 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18132 18139
spec 1422 17 3093
spec 18140 5 18141
mp 18073 18142 3093
= 17 642
imp 18144 89
imp 6513 18145
imp 18146 89
imp 18147 89
all 18148
= 633 18107
imp 18150 89
all 18151
imp 18152 89
+ 18112 127
= 17 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18153 18159
imp 18160 89
imp 18161 89
imp 18105 18162
imp 18163 89
imp 18164 89
imp 247 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
= 169 1053
imp 18174 89
all 18175
imp 18176 89
imp 18177 286
all 18178
all 18179
* 9066 5
s 18181
= 736 18182
imp 18183 89
all 18184
imp 18185 89
* 1 18182
+ 18187 112
= 17 18188
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 18186 18193
imp 18194 89
imp 18195 89
imp 18180 18196
imp 18197 89
imp 18198 89
imp 247 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
= 5 14705
imp 18208 89
imp 9712 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 18207 18214
spec 1422 112 3093
spec 18215 5 18216
mp 18173 18217 3093
= 15300 1
mp 18144 3093 3093
intro 18220
intro 18221
mp 18146 3093 18222
intro 18223
dne 18224
subst 9551 17 642 18225 9616
= 15300 14705
imp 9712 3096
imp 940 18228
imp 5877 104
imp 1830 18230
all 18231
spec 18232 5 3093
spec 18229 1 18233
= 112 639
imp 18235 89
imp 975 18236
intro 5254
intro 18238
mp 18237 3093 18239
intro 18240
dne 18241
mp 975 18234 18242
mp 6513 3093 3093
intro 18244
intro 18245
mp 18146 3093 18246
intro 18247
dne 18248
mp 6513 18243 18249
refl 639
law 18251
subst 18227 5 1 18250 18252
subst 18219 642 17 18226 18253
mp 18235 3093 3093
intro 18255
intro 18256
mp 18237 3093 18257
intro 18258
dne 18259
subst 14242 639 17 18254 18260
mp 13402 3093 18261
intro 18262
gen 18263
mp 18149 18218 18264
intro 18265
dne 18266
mp 37 3093 18267
intro 18268
gen 18269
mp 18098 18143 18270
intro 18271
dne 18272
intro 18273
intro 18274
gen 18275
gen 18276
intro 18277
gen 18278
mp 18079 18092 18279
mp 1452 18049 18280
intro 18281
imp 18098 89
= 112 642
imp 18284 89
imp 6513 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
s 15300
= 7 18291
imp 18292 89
all 18293
imp 18294 89
* 1 18291
+ 18296 5
= 112 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18295 18302
imp 18303 89
imp 18304 89
all 18305
= 435 259
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 257 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
all 18316
spec 406 5 3093
spec 18317 1 18318
spec 404 112 18319
= 127 14705
imp 18321 89
imp 9712 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
spec 18325 1 3093
= 127 240
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
imp 238 18333
imp 18334 89
= 583 259
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
imp 257 18340
imp 18341 89
= 583 278
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 276 18347
imp 18348 89
imp 18342 18349
imp 979 18350
all 18351
all 18352
= 169 984
imp 18354 89
all 18355
imp 18356 89
+ 989 17
= 127 18358
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 18357 18363
imp 18364 89
imp 18365 89
imp 18353 18366
imp 18367 89
imp 18368 89
imp 18335 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
spec 6511 17 3093
s 8057
= 232 18376
imp 18377 89
all 18378
imp 18379 89
* 1 18376
+ 18381 51
= 112 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18380 18387
imp 18388 89
* 270 127
s 18390
= 269 18391
imp 18392 89
all 18393
imp 18394 89
* 1 18391
+ 18396 267
= 435 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 18395 18402
imp 18403 89
imp 818 18404
imp 1382 18405
all 18406
all 18407
imp 18408 18305
imp 18409 89
imp 18410 89
imp 18389 18411
imp 18412 89
spec 18372 5 3093
mp 18389 3093 3093
= 7 455
imp 18416 89
all 18417
imp 18418 89
* 1 455
+ 18420 5
= 583 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
+ 8543 1
* 12572 435
s 18430
= 18429 18431
imp 18432 89
all 18433
imp 18434 89
* 1 18431
+ 18436 2320
= 583 18437
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 18435 18442
imp 18443 89
imp 18428 18444
imp 9197 18445
* 270 583
s 18447
= 269 18448
imp 18449 89
all 18450
imp 18451 89
* 1 18448
+ 18453 267
= 590 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18452 18459
imp 18460 89
imp 599 18461
imp 18177 18462
all 18463
spec 18464 5 3093
spec 18446 1 18465
= 2678 948
imp 18467 89
all 18468
imp 18469 89
= 736 5
imp 18471 89
all 18472
imp 18473 89
imp 3435 18474
imp 9387 18475
imp 108 13410
imp 12812 18477
all 18478
spec 125 6 3093
spec 18479 583 18480
spec 18476 844 18481
mp 1382 18482 3093
spec 102 583 3093
mp 18470 18483 18484
mp 14521 18466 18485
mp 818 18486 3093
intro 18487
intro 18488
gen 18489
gen 18490
mp 18408 3093 18491
mp 18304 18492 3093
intro 18493
mp 18410 18415 18494
intro 18495
mp 18413 18414 18496
intro 18497
mp 18374 18375 18498
intro 18499
mp 6513 3093 18500
+ 1387 1
* 1653 17
s 18503
= 18502 18504
imp 18505 89
all 18506
imp 18507 89
* 1 18504
+ 18509 1386
= 112 18510
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 18508 18515
imp 18516 89
= 633 18504
imp 18518 89
all 18519
imp 18520 89
+ 18509 127
= 112 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18521 18527
imp 18528 89
* 8944 112
s 18530
= 912 18531
imp 18532 89
all 18533
imp 18534 89
* 1 18531
+ 18536 435
= 127 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18535 18542
imp 18543 89
= 7 18531
imp 18545 89
all 18546
imp 18547 89
+ 18536 5
= 127 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18548 18554
imp 18555 89
imp 18556 14242
imp 18544 18557
* 9066 127
s 18559
= 169 18560
imp 18561 89
all 18562
imp 18563 89
* 1 18560
+ 18565 17
= 435 18566
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18564 18571
imp 18572 89
= 7 18560
imp 18574 89
all 18575
imp 18576 89
+ 18565 5
= 435 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18577 18583
imp 18584 89
imp 18585 104
imp 18573 18586
all 18587
= 169 455
imp 18589 89
all 18590
imp 18591 89
+ 18420 17
= 583 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18592 18598
imp 18599 89
imp 18428 104
imp 18600 18601
all 18602
all 18603
= 590 533
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 531 18609
imp 18610 89
= 590 688
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
imp 687 18616
imp 18617 89
imp 18618 104
imp 18611 18619
all 18620
all 18621
all 18622
spec 701 17 3093
spec 18623 5 18624
spec 18604 632 18625
spec 18588 112 18626
spec 18558 642 18627
mp 18529 18628 3093
= 912 634
imp 18630 89
all 18631
imp 18632 89
= 5829 844
imp 18634 89
all 18635
imp 18636 89
s 15302
= 7 18638
imp 18639 89
all 18640
imp 18641 89
* 1 18638
+ 18643 5
= 127 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18642 18649
imp 18650 89
+ 984 1
= 18652 18531
imp 18653 89
all 18654
imp 18655 89
+ 18536 983
= 127 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 18656 18662
imp 18663 89
imp 18651 18664
imp 18637 18665
imp 14521 18405
all 18667
spec 18668 127 3093
spec 18666 1 18669
spec 92 632 3093
mp 18633 18670 18671
mp 18304 18672 3093
mp 18517 18629 18673
mp 18284 18501 18674
intro 18675
mp 18287 18328 18676
intro 18677
mp 18327 3093 18678
intro 18679
gen 18680
mp 18306 18320 18681
intro 18682
dne 18683
intro 18684
mp 1366 3093 3093
intro 18686
intro 18687
mp 1368 3093 18688
intro 18689
dne 18690
mp 1366 18685 18691
intro 18692
mp 851 3093 3093
intro 18694
intro 18695
mp 1368 3093 18696
intro 18697
dne 18698
mp 851 18693 18699
intro 18700
mp 1369 3093 3093
intro 18702
intro 18703
mp 1371 3093 18704
intro 18705
dne 18706
mp 1369 18701 18707
intro 18708
mp 247 3093 3093
intro 18710
intro 18711
mp 1371 3093 18712
intro 18713
dne 18714
mp 247 18709 18715
intro 18716
mp 1372 18717 3093
mp 18290 3093 18718
intro 18719
gen 18720
mp 1374 3093 18721
intro 18722
dne 18723
mp 18283 3093 18724
intro 18725
gen 18726
mp 1377 3093 18727
intro 18728
dne 18729
intro 18730
gen 18731
gen 18732
mp 1423 18282 18733
intro 18734
= 5 51
= 17 51
= 633 18376
imp 18738 89
all 18739
imp 18740 89
+ 18381 127
= 112 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18741 18747
imp 18748 89
= 7 18376
imp 18750 89
all 18751
imp 18752 89
+ 18381 5
= 112 18754
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
imp 18753 18759
imp 18760 89
imp 18761 6138
imp 18749 18762
s 8060
= 169 18764
imp 18765 89
all 18766
imp 18767 89
* 1 18764
+ 18769 17
= 127 18770
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 18768 18775
imp 18776 89
= 7 18764
imp 18778 89
all 18779
imp 18780 89
+ 18769 5
= 127 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18781 18787
imp 18788 89
imp 18789 104
imp 18777 18790
all 18791
= 583 533
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 531 18797
imp 18798 89
= 583 688
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
imp 687 18804
imp 18805 89
imp 18806 104
imp 18799 18807
all 18808
all 18809
all 18810
spec 701 5 3093
spec 18811 1 18812
spec 699 0 18813
spec 18792 17 18814
spec 18763 51 18815
mp 1339 18816 3093
mp 247 18817 3093
intro 18818
mp 1339 3093 3093
intro 18820
intro 18821
mp 1341 3093 18822
intro 18823
dne 18824
mp 1339 18819 18825
intro 18826
mp 289 3093 3093
intro 18828
intro 18829
mp 1341 3093 18830
intro 18831
dne 18832
mp 289 18827 18833
intro 18834
mp 1342 3093 3093
intro 18836
intro 18837
mp 1344 3093 18838
intro 18839
dne 18840
mp 1342 18835 18841
intro 18842
mp 1344 3093 18712
intro 18844
dne 18845
mp 247 18843 18846
intro 18847
mp 1345 18848 3093
mp 18737 3093 18849
intro 18850
gen 18851
mp 1347 3093 18852
intro 18853
dne 18854
mp 18736 3093 18855
intro 18856
gen 18857
mp 1350 3093 18858
intro 18859
dne 18860
intro 18861
gen 18862
mp 1354 18735 18863
intro 18864
imp 204 89
spec 630 1 3093
spec 629 5 18867
mp 18866 18868 3093
mp 186 3093 18869
intro 18870
dne 18871
intro 18872
gen 18873
gen 18874
mp 1327 18865 18875
intro 18876
imp 251 1241
= 2 17
imp 18879 89
all 18880
imp 18881 89
= 1243 435
imp 940 1301
imp 18884 89
imp 18885 89
imp 18883 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18882 18900
imp 18901 89
imp 18878 18902
imp 18903 89
* 55 51
= 18905 1
+ 0 5
= 18907 5
+ 0 17
= 18909 17
= 18905 5
= 736 0
imp 18912 89
all 18913
imp 18914 89
imp 18915 1241
= 2 112
imp 18917 89
all 18918
imp 18919 89
= 1243 583
imp 1080 1301
imp 18922 89
imp 18923 89
imp 18921 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18920 18938
imp 18939 89
imp 18916 18940
imp 18941 89
imp 18911 18942
imp 1412 18943
imp 301 18944
imp 1447 18945
imp 18910 18946
= 1243 112
= 633 0
imp 18949 89
all 18950
imp 18951 89
imp 18952 1241
= 2 127
imp 18954 89
all 18955
imp 18956 89
= 1243 590
imp 1806 1301
imp 18959 89
imp 18960 89
imp 18958 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18957 18975
imp 18976 89
imp 18953 18977
imp 18978 89
imp 1294 18979
imp 1009 18980
imp 1292 18981
imp 12425 18982
imp 18948 18983
all 18984
= 3526 127
= 912 0
imp 18987 89
all 18988
imp 18989 89
imp 18990 1241
= 2 435
imp 18992 89
all 18993
imp 18994 89
= 1243 761
imp 1513 1301
imp 18997 89
imp 18998 89
imp 18996 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 18995 19013
imp 19014 89
imp 18991 19015
imp 19016 89
imp 1294 19017
imp 6513 19018
imp 1292 19019
imp 1268 19020
imp 18986 19021
all 19022
all 19023
= 5829 0
imp 19025 89
all 19026
imp 19027 89
imp 19028 1241
= 2 583
imp 19030 89
all 19031
imp 19032 89
= 1243 794
imp 8922 1301
imp 19035 89
imp 19036 89
imp 19034 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19033 19051
imp 19052 89
imp 19029 19053
imp 19054 89
imp 1294 19055
imp 1009 19056
imp 1292 19057
imp 940 19058
imp 18883 19059
all 19060
all 19061
all 19062
= 1107 0
imp 19064 89
all 19065
imp 19066 89
imp 19067 1112
= 2 590
imp 19069 89
all 19070
imp 19071 89
= 1243 904
imp 1292 1200
imp 19074 89
imp 19075 89
imp 1157 19076
imp 19077 89
imp 19078 89
imp 19073 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19072 19093
imp 19094 89
imp 19068 19095
imp 19096 89
imp 1106 19097
imp 1009 19098
imp 1292 19099
imp 1080 19100
imp 18921 19101
all 19102
all 19103
all 19104
all 19105
spec 14189 0 14190
spec 19106 51 19107
spec 19063 5 19108
spec 19024 1 19109
spec 18985 51 19110
spec 18947 1 19111
spec 3 5 3093
mp 18908 19112 19113
mp 843 19114 3093
mp 301 19115 3093
mp 843 19116 3093
* 233 51
= 19118 1
= 19118 52
refl 18905
law 19121
subst 19120 55 1 17029 19122
subst 19119 52 1 7979 19123
mp 18906 19117 19124
mp 18904 3093 19125
intro 19126
gen 19127
mp 887 12331 19128
intro 19129
dne 19130
gen 19131
mp 1323 18877 19132
intro 19133
spec 181 583 3093
= 6519 5
imp 19136 89
all 19137
imp 19138 89
imp 2682 19139
imp 6698 19140
imp 108 7839
imp 6617 19142
all 19143
spec 125 844 3093
spec 19144 435 19145
spec 19141 583 19146
mp 1111 19147 3093
mp 1118 19148 17652
mp 14109 19135 19149
intro 19150
dne 19151
intro 19152
mp 1113 3093 19153
+ 761 583
= 19155 794
imp 5877 5920
imp 19157 89
imp 19158 89
imp 2178 19159
imp 19160 89
imp 19161 89
imp 8922 19162
imp 19163 89
imp 19164 89
imp 19156 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
spec 1218 112 3093
+ 590 435
= 19178 761
= 1107 1488
imp 19180 89
all 19181
imp 19182 89
+ 1493 590
= 17 19184
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
imp 19183 19189
imp 19190 89
imp 19191 89
imp 1485 19192
imp 19193 89
imp 19194 89
imp 247 19195
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 15531 89
imp 9712 19204
imp 19205 89
imp 19206 89
imp 1548 19207
imp 19208 89
imp 19209 89
imp 19203 19210
imp 19211 89
imp 19212 89
imp 19179 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
spec 19174 17 3093
imp 15523 89
imp 6513 19223
imp 19224 89
imp 19225 89
imp 1080 19226
imp 19227 89
imp 19228 89
imp 6889 19229
imp 19230 89
imp 19231 89
imp 7355 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
spec 19219 5 3093
spec 19235 1 3093
mp 1044 3093 3093
mp 1080 3093 3093
mp 1106 17955 3093
intro 19242
mp 1627 6059 19243
intro 19244
mp 1744 19241 19245
intro 19246
mp 1747 19240 19247
intro 19248
mp 1750 19239 19249
intro 19250
mp 19237 19238 19251
intro 19252
mp 19221 19222 19253
intro 19254
mp 19176 19177 19255
intro 19256
intro 19257
mp 1221 19154 19258
intro 19259
intro 19260
intro 19261
intro 19262
intro 19263
intro 19264
gen 19265
gen 19266
gen 19267
gen 19268
gen 19269
gen 19270
gen 19271
mp 1236 19134 19272
intro 19273
intro 12728
mp 901 3093 19275
spec 181 5 3093
imp 108 18474
imp 1741 19278
spec 18479 1 18480
spec 19279 5 19280
mp 186 19281 3093
mp 204 19282 3093
mp 13957 19277 19283
intro 19284
dne 19285
intro 19286
mp 1036 19276 19287
intro 19288
intro 19289
gen 19290
gen 19291
mp 1042 19274 19292
intro 19293
imp 358 350
spec 206 5 3093
spec 19295 1 19296
mp 200 19297 3093
imp 5071 89
spec 5070 1 3093
intro 3093
mp 890 3093 19301
mp 117 3093 3093
intro 19303
dne 19304
intro 19305
mp 891 19302 19306
intro 19307
mp 894 19300 19308
intro 19309
mp 19299 3093 19310
intro 19311
gen 19312
mp 203 19298 19313
intro 19314
dne 19315
mp 897 3093 19316
intro 19317
+ 1 0
= 19319 5
imp 204 19320
imp 108 900
imp 19322 89
imp 19321 19323
imp 19324 89
spec 895 0 3093
= 13990 1
spec 214 1 3093
spec 213 5 19328
mp 204 19329 3093
mp 108 19330 3093
add0 1
law 19332
subst 19327 1 5 19331 19333
intro 19334
mp 19321 3093 19335
mp 19322 19336 19275
intro 19337
mp 19325 19326 19338
intro 19339
mp 897 3093 19340
intro 19341
mp 200 19318 19342
intro 19343
dne 19344
gen 19345
gen 19346
mp 899 19294 19347
intro 19348
imp 1378 89
all 19350
imp 19351 89
imp 888 19352
all 19353
imp 1351 89
all 19355
imp 19356 89
ind 888
spec 19355 51 3093
mp 301 19359 3093
intro 19360
mp 19357 19358 19361
imp 14551 89
all 19363
imp 19364 89
spec 19363 58 3093
s 8855
+ 19367 1
= 19368 14526
imp 19369 89
all 19370
imp 19371 89
+ 14531 8855
= 17 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 19372 19378
imp 19379 89
imp 19380 89
imp 14524 19381
imp 19382 89
imp 19383 89
imp 247 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 1412 19392
spec 884 5 3093
spec 19393 1 19394
mp 843 19395 3093
mp 882 19366 19396
intro 19397
mp 19365 3093 19398
intro 19399
gen 19400
mp 887 3093 19401
intro 19402
dne 19403
intro 19404
gen 19405
mp 19354 19362 19406
mp 889 19349 19407
intro 19408
* 634 127
s 19410
+ 19411 1
= 19412 14526
imp 19413 89
all 19414
imp 19415 89
+ 14531 19410
= 17 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19416 19422
imp 19423 89
imp 19424 89
imp 14524 19425
imp 19426 89
imp 19427 89
imp 247 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
* 844 435
s 19437
+ 19438 1
= 19439 18107
imp 19440 89
all 19441
imp 19442 89
+ 18112 19437
= 17 19444
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 19443 19449
imp 19450 89
imp 19451 89
imp 18105 19452
imp 19453 89
imp 19454 89
imp 247 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
= 7 452
imp 19464 89
all 19465
imp 19466 89
* 1 452
+ 19468 5
= 583 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19467 19474
imp 19475 89
imp 19476 266
imp 18102 19477
all 19478
all 19479
imp 19480 89
imp 19451 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 599 266
imp 18177 19489
all 19490
all 19491
imp 19492 89
imp 18195 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
* 369 17
= 794 763
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 760 19507
imp 19508 89
imp 19509 266
imp 754 19510
all 19511
all 19512
imp 19513 89
imp 750 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
all 19522
all 19523
spec 786 5 3093
spec 19524 1 19525
spec 784 369 19526
spec 19501 19502 19527
* 948 583
s 19529
+ 19530 1
= 19531 18182
imp 19532 89
all 19533
imp 19534 89
+ 18187 19529
= 17 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 19535 19541
imp 19542 89
imp 19543 89
imp 18180 19544
imp 19545 89
imp 19546 89
imp 247 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
* 913 590
s 19556
+ 19557 1
= 19558 13308
imp 19559 89
all 19560
imp 19561 89
+ 13313 19556
= 17 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
imp 19570 89
imp 13306 19571
imp 19572 89
imp 19573 89
imp 247 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
= 112 240
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 238 19587
imp 19588 89
= 435 278
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 276 19594
imp 19595 89
imp 18313 19596
imp 18177 19597
all 19598
all 19599
= 112 19536
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19535 19605
imp 19606 89
imp 19607 89
imp 19600 19608
imp 19609 89
imp 19610 89
imp 19589 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
spec 19580 5 3093
spec 19614 1 3093
= 232 18764
imp 19619 89
all 19620
imp 19621 89
+ 18769 51
= 127 19623
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
imp 19622 19628
imp 19629 89
= 302 844
imp 19631 89
all 19632
imp 19633 89
= 302 948
imp 19635 89
all 19636
imp 19637 89
* 51 127
s 19639
= 7 19640
imp 19641 89
all 19642
imp 19643 89
* 1 19640
+ 19645 5
= 435 19646
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
imp 19644 19651
imp 19652 89
imp 19653 18761
imp 19638 19654
spec 19479 0 3093
spec 19655 51 19656
spec 306 435 3093
mp 19634 19657 19658
mp 19630 19659 3093
mp 247 3093 19660
= 5 590
imp 19662 89
* 270 435
s 19664
= 269 19665
imp 19666 89
all 19667
imp 19668 89
* 1 19665
+ 19670 267
= 583 19671
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 19669 19676
imp 19677 89
= 13289 913
imp 19679 89
all 19680
imp 19681 89
= 12573 1053
imp 19683 89
all 19684
imp 19685 89
* 12572 583
s 19687
= 7 19688
imp 19689 89
all 19690
imp 19691 89
* 1 19688
+ 19693 5
= 590 19694
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
imp 19692 19699
imp 19700 89
* 12572 127
s 19702
= 7 19703
imp 19704 89
all 19705
imp 19706 89
* 1 19703
+ 19708 5
= 435 19709
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 19707 19714
imp 19715 89
imp 19701 19716
imp 19686 19717
imp 770 19476
imp 13303 19719
all 19720
spec 19721 6 3093
spec 19718 58 19722
= 12573 6
imp 19724 89
all 19725
imp 19726 89
imp 18474 19727
spec 175 6 3093
spec 19728 590 19729
mp 979 19730 3093
mp 19682 19723 19731
= 736 794
imp 19733 89
all 19734
imp 19735 89
* 369 583
s 19737
= 7 19738
imp 19739 89
all 19740
imp 19741 89
* 1 19738
+ 19743 5
= 590 19744
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 19742 19749
imp 19750 89
= 18429 19688
imp 19752 89
all 19753
imp 19754 89
+ 19693 2320
= 590 19756
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
imp 19755 19761
imp 19762 89
imp 19751 19763
imp 19736 19764
* 270 590
s 19766
= 269 19767
imp 19768 89
all 19769
imp 19770 89
* 1 19767
+ 19772 267
= 761 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19771 19778
imp 19779 89
imp 770 19780
imp 908 19781
all 19782
spec 19783 5 3093
spec 19765 1 19784
mp 979 19785 3093
all 19721
imp 1927 804
all 19788
all 19789
= 736 1053
imp 19791 89
all 19792
imp 19793 89
imp 695 19751
imp 19794 19795
imp 19790 19796
* 168 794
s 19798
= 7 19799
imp 19800 89
all 19801
imp 19802 89
* 1 19799
+ 19804 5
= 904 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19803 19810
imp 19811 89
imp 19812 770
imp 1593 19813
all 19814
all 19815
imp 19476 770
imp 13303 19817
imp 19816 19818
all 19819
* 168 904
s 19821
= 7 19822
imp 19823 89
all 19824
imp 19825 89
* 1 19822
+ 19827 5
= 1045 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 19826 19833
imp 19834 89
imp 19835 803
imp 582 19836
all 19837
all 19838
imp 599 803
imp 811 19840
imp 19839 19841
all 19842
all 19843
* 168 1045
s 19845
= 7 19846
imp 19847 89
all 19848
imp 19849 89
* 1 19846
+ 19851 5
= 1166 19852
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 19850 19857
imp 19858 89
= 904 592
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
imp 589 19864
imp 19865 89
imp 19859 19866
imp 582 19867
all 19868
all 19869
= 761 714
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 712 19875
imp 19876 89
imp 19877 19812
imp 811 19878
imp 19870 19879
all 19880
all 19881
all 19882
* 168 1166
s 19884
= 7 19885
imp 19886 89
all 19887
imp 19888 89
* 1 19885
+ 19890 5
= 1129 19891
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19889 19896
imp 19897 89
imp 19898 599
imp 582 19899
all 19900
all 19901
imp 818 19835
imp 811 19903
imp 19902 19904
all 19905
all 19906
all 19907
all 19908
= 1158 796
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
imp 793 19914
imp 19915 89
imp 19916 599
imp 582 19917
all 19918
all 19919
= 1166 592
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 589 19925
imp 19926 89
imp 818 19927
imp 811 19928
imp 19920 19929
all 19930
all 19931
all 19932
all 19933
all 19934
spec 827 435 3093
spec 19935 127 19936
spec 19909 112 19937
spec 19883 17 19938
spec 19844 948 19939
spec 19820 5 19940
spec 19797 1 19941
mp 19787 19942 3093
mp 18102 19943 3093
mp 266 19944 3093
mp 19476 19786 19945
mp 19678 19732 19946
intro 19947
imp 3096 89
imp 19949 18474
imp 121 19950
spec 210 5 3093
spec 19951 590 19952
= 736 6
imp 19954 89
all 19955
imp 19956 89
imp 19957 121
spec 338 5 3093
spec 19958 590 19959
mp 18102 19960 3093
mp 6528 19953 19961
mp 19663 19962 3093
mp 979 19948 19963
mp 285 3093 19964
intro 19965
* 6 17
s 19967
+ 19968 1
s 6
* 19970 127
s 19971
= 19969 19972
imp 19973 89
all 19974
imp 19975 89
* 1 19972
+ 19977 19967
= 435 19978
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 19976 19983
imp 19984 89
subst 5828 5 590 3093 5913
+ 1055 1
* 1931 127
s 19988
= 19987 19989
imp 19990 89
all 19991
imp 19992 89
* 1 19989
+ 19994 1054
= 435 19995
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
imp 19993 20000
imp 20001 89
= 7 14709
imp 20003 89
all 20004
imp 20005 89
* 1 14709
+ 20007 5
= 127 20008
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
imp 20006 20013
imp 20014 89
= 1107 14709
imp 20016 89
all 20017
imp 20018 89
+ 20007 590
= 127 20020
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
imp 20019 20025
imp 20026 89
= 6519 14735
imp 20028 89
all 20029
imp 20030 89
* 1 14735
+ 20032 761
= 435 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 20031 20038
imp 20039 89
= 7 14735
imp 20041 89
all 20042
imp 20043 89
+ 20032 5
= 435 20045
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 20044 20050
imp 20051 89
imp 20052 17735
imp 20040 20053
= 169 10236
imp 20055 89
all 20056
imp 20057 89
* 1 10236
+ 20059 17
= 583 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20058 20065
imp 20066 89
= 7 10236
imp 20068 89
all 20069
imp 20070 89
+ 20059 5
= 583 20072
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
imp 20071 20077
imp 20078 89
imp 20079 104
imp 20067 20080
all 20081
= 169 19738
imp 20083 89
all 20084
imp 20085 89
+ 19743 17
= 590 20087
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
imp 20086 20092
imp 20093 89
imp 19751 104
imp 20094 20095
all 20096
all 20097
= 761 533
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
imp 531 20103
imp 20104 89
= 761 688
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 687 20110
imp 20111 89
imp 20112 104
imp 20105 20113
all 20114
all 20115
all 20116
spec 701 112 3093
spec 20117 17 20118
spec 20098 590 20119
spec 20082 583 20120
spec 20054 1 20121
* 913 435
s 20123
= 1107 20124
imp 20125 89
all 20126
imp 20127 89
* 1 20124
+ 20129 590
= 583 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
imp 20128 20135
imp 20136 89
= 6519 913
imp 20138 89
all 20139
imp 20140 89
= 6613 1053
imp 20142 89
all 20143
imp 20144 89
* 1053 583
s 20146
= 7 20147
imp 20148 89
all 20149
imp 20150 89
* 1 20147
+ 20152 5
= 590 20153
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 20151 20158
imp 20159 89
imp 20160 20052
imp 20145 20161
spec 19721 590 3093
spec 20162 583 20163
spec 92 948 3093
mp 20141 20164 20165
mp 20137 20166 3093
mp 20027 20122 20167
= 169 496
imp 20169 89
all 20170
imp 20171 89
* 1 496
+ 20173 17
= 435 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20172 20179
imp 20180 89
subst 20181 5 590 3093 3093
mp 20015 20168 20182
subst 20002 583 1 20183 3093
subst 19985 590 5 19986 20184
mp 285 3093 20185
intro 20186
mp 19663 19966 20187
intro 20188
dne 20189
intro 20190
intro 20191
gen 20192
gen 20193
mp 18105 3093 20194
mp 19451 20195 3093
intro 20196
mp 19454 19661 20197
intro 20198
mp 19457 19618 20199
intro 20200
mp 19616 19617 20201
intro 20202
intro 20203
mp 19480 3093 3093
intro 20205
intro 20206
mp 19482 3093 20207
intro 20208
dne 20209
mp 19480 20204 20210
intro 20211
mp 19451 3093 3093
intro 20213
intro 20214
mp 19482 3093 20215
intro 20216
dne 20217
mp 19451 20212 20218
intro 20219
mp 19483 20220 3093
mp 19582 3093 20221
intro 20222
gen 20223
mp 19485 3093 20224
intro 20225
dne 20226
mp 19555 3093 20227
intro 20228
gen 20229
mp 19488 19528 20230
intro 20231
dne 20232
intro 20233
mp 750 3093 3093
intro 20235
intro 20236
mp 833 3093 20237
intro 20238
dne 20239
mp 750 20234 20240
intro 20241
mp 831 3093 3093
intro 20243
intro 20244
mp 833 3093 20245
intro 20246
dne 20247
mp 831 20242 20248
intro 20249
mp 834 3093 3093
intro 20251
intro 20252
mp 836 3093 20253
intro 20254
dne 20255
mp 834 20250 20256
intro 20257
mp 836 3093 18712
intro 20259
dne 20260
mp 247 20258 20261
intro 20262
mp 837 20263 3093
mp 19463 3093 20264
intro 20265
gen 20266
mp 839 3093 20267
intro 20268
dne 20269
mp 19436 3093 20270
intro 20271
gen 20272
mp 842 3093 20273
intro 20274
dne 20275
intro 20276
gen 20277
gen 20278
mp 885 19409 20279
intro 20280
* 369 590
s 20282
= 7 20283
imp 20284 89
all 20285
imp 20286 89
* 1 20283
+ 20288 5
= 761 20289
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20287 20294
imp 20295 89
imp 20296 89
all 20297
imp 803 89
all 20299
imp 20300 89
= 904 259
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
imp 257 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
all 20311
spec 406 583 3093
spec 20312 435 20313
spec 20301 5 20314
= 169 20283
imp 20316 89
all 20317
imp 20318 89
+ 20288 17
= 761 20320
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 20319 20325
imp 20326 89
* 632 761
s 20328
= 7 20329
imp 20330 89
all 20331
imp 20332 89
* 1 20329
+ 20334 5
= 794 20335
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
imp 20333 20340
imp 20341 89
* 632 583
s 20343
= 169 20344
imp 20345 89
all 20346
imp 20347 89
* 1 20344
+ 20349 17
= 590 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20348 20355
imp 20356 89
= 7 20344
imp 20358 89
all 20359
imp 20360 89
+ 20349 5
= 590 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 20361 20367
imp 20368 89
imp 20369 104
imp 20357 20370
* 634 590
s 20372
= 169 20373
imp 20374 89
all 20375
imp 20376 89
* 1 20373
+ 20378 17
= 761 20379
imp 20380 89
all 20381
imp 20382 89
imp 20383 89
imp 20377 20384
imp 20385 89
= 7 20373
imp 20387 89
all 20388
imp 20389 89
+ 20378 5
= 761 20391
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 20390 20396
imp 20397 89
imp 20398 104
imp 20386 20399
all 20400
* 369 761
s 20402
= 169 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 17
= 794 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
= 7 20403
imp 20417 89
all 20418
imp 20419 89
+ 20408 5
= 794 20421
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
imp 20420 20426
imp 20427 89
imp 20428 104
imp 20416 20429
all 20430
all 20431
= 904 533
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
imp 531 20437
imp 20438 89
= 904 688
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 687 20444
imp 20445 89
imp 20446 104
imp 20439 20447
all 20448
all 20449
all 20450
spec 701 435 3093
spec 20451 127 20452
spec 20432 17 20453
spec 20401 1 20454
spec 20371 5 20455
imp 20342 20369
imp 1587 20457
imp 754 19813
all 20459
spec 20460 17 3093
spec 20458 1 20461
mp 1921 20462 3093
mp 20296 20463 3093
mp 18428 20456 20464
mp 18600 20465 3093
subst 20342 1 5 20466 3093
mp 20327 3093 20467
intro 20468
gen 20469
mp 20298 20315 20470
intro 20471
dne 20472
intro 20473
intro 20474
intro 20475
gen 20476
gen 20477
gen 20478
gen 20479
gen 20480
gen 20481
gen 20482
mp 828 20281 20483
intro 20484
imp 434 354
imp 315 20486
all 20487
+ 12352 1
= 20489 5
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 20488 20494
imp 20495 89
imp 20496 89
imp 315 20497
imp 20498 89
imp 20499 89
all 20500
= 12355 5
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 357 20506
imp 20507 89
imp 20508 89
imp 315 20509
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
spec 367 113 3093
spec 20514 5 20515
imp 803 266
imp 1382 20517
all 20518
all 20519
imp 20520 89
imp 1435 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 770 721
imp 754 20530
all 20531
all 20532
imp 20533 89
all 20534
imp 6441 354
imp 315 20536
all 20537
imp 803 721
imp 1382 20539
all 20540
all 20541
imp 20542 89
all 20543
imp 20544 89
imp 2779 20545
imp 20538 20546
imp 315 20547
imp 19812 721
imp 582 20549
all 20550
all 20551
imp 20552 89
all 20553
imp 20554 89
imp 2682 20555
imp 357 20556
imp 315 20557
all 20558
= 1045 592
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
imp 589 20564
imp 20565 89
imp 20566 721
imp 582 20567
all 20568
all 20569
imp 20570 89
all 20571
imp 20572 89
imp 3435 20573
imp 357 20574
imp 315 20575
all 20576
all 20577
spec 734 127 3093
spec 20578 112 20579
spec 20559 17 20580
spec 20548 1 20581
mp 315 20582 3093
mp 20488 20583 3093
= 2148 12352
imp 20585 89
all 20586
imp 20587 89
= 1114 1781
imp 20589 89
all 20590
imp 20591 89
imp 20505 2779
imp 20592 20593
= 2678 17
imp 20595 89
all 20596
imp 20597 89
imp 108 2682
imp 20598 20599
all 20600
spec 125 127 3093
spec 20601 4011 20602
spec 20594 1 20603
= 4011 4011
spec 20586 5 3093
refl 4011
law 20607
mp 20605 20606 20608
intro 20609
mp 20588 20604 20610
mp 20493 20611 3093
mp 2152 20584 20612
imp 19812 266
imp 979 20614
all 20615
all 20616
imp 20617 89
imp 12413 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
= 633 19367
imp 20627 89
all 20628
imp 20629 89
* 1 19367
+ 20631 127
= 5 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20630 20637
imp 20638 89
= 127 19469
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
imp 19467 20644
imp 20645 89
= 112 19469
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 19467 20651
imp 20652 89
imp 20646 20653
imp 1382 20654
all 20655
all 20656
imp 20657 89
imp 20639 20658
imp 20659 89
imp 20660 89
all 20661
imp 6441 487
imp 315 20663
all 20664
imp 8680 568
imp 315 20666
all 20667
s 9717
= 169 20669
imp 20670 89
all 20671
imp 20672 89
* 1 20669
+ 20674 17
= 5 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 20673 20680
imp 20681 89
= 435 592
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 589 20687
imp 20688 89
imp 20689 606
imp 979 20690
all 20691
all 20692
imp 20693 89
imp 20682 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 350 20699
imp 20668 20700
imp 564 20701
imp 350 439
imp 315 20703
all 20704
= 5 18593
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 18592 20710
imp 20711 89
= 583 763
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 760 20717
imp 20718 89
= 112 763
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 760 20724
imp 20725 89
imp 20719 20726
imp 582 20727
all 20728
all 20729
imp 20730 89
imp 20712 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 434 20736
imp 20705 20737
imp 430 20738
all 20739
spec 622 1 3093
spec 621 5 20741
spec 20740 112 20742
spec 20702 17 20743
mp 311 20744 3093
mp 20665 20745 3093
= 12355 17
imp 20747 89
all 20748
imp 20749 89
= 113 1781
imp 20751 89
all 20752
imp 20753 89
= 128 9287
imp 20755 89
all 20756
imp 20757 89
+ 9287 1
= 20759 5
imp 20760 89
all 20761
imp 20762 89
imp 20763 706
imp 20758 20764
imp 108 2152
imp 5080 20766
all 20767
spec 125 17 3093
spec 20768 12352 20769
spec 20765 5 20770
+ 17 435
= 20772 12352
spec 20752 435 3093
spec 3564 435 3565
mp 20773 20774 20775
intro 20776
mp 20754 20771 20777
mp 20750 20778 3093
mp 117 20746 20779
= 5829 950
imp 20781 89
all 20782
imp 20783 89
+ 955 583
= 17 20785
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 20784 20790
imp 20791 89
imp 19835 266
imp 944 20793
all 20794
all 20795
imp 20796 89
imp 20792 20797
imp 20798 89
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
spec 20803 1 3093
imp 803 20653
imp 1382 20807
all 20808
all 20809
imp 20810 89
imp 20639 20811
imp 20812 89
spec 20621 17 3093
mp 20639 3093 3093
= 435 19744
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 19742 20820
imp 20821 89
= 127 19744
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 19742 20827
imp 20828 89
imp 20822 20829
imp 9387 20830
= 435 763
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 760 20836
imp 20837 89
imp 20719 20838
imp 944 20839
all 20840
spec 20841 5 3093
spec 20831 1 20842
mp 1382 20843 3093
* 369 794
s 20845
= 7 20846
imp 20847 89
all 20848
imp 20849 89
* 1 20846
+ 20851 5
= 904 20852
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
imp 20850 20857
imp 20858 89
imp 20859 20822
imp 9387 20860
imp 19835 20719
imp 944 20862
all 20863
spec 20864 5 3093
spec 20861 1 20865
mp 1382 20866 3093
mp 803 20867 3093
mp 20646 20844 20868
intro 20869
intro 20870
gen 20871
gen 20872
mp 20810 20815 20873
intro 20874
mp 20813 20814 20875
intro 20876
mp 20623 20806 20877
intro 20878
intro 20879
mp 20657 3093 3093
intro 20881
intro 20882
mp 20659 3093 20883
intro 20884
dne 20885
mp 20657 20880 20886
intro 20887
intro 20815
intro 20889
mp 20659 3093 20890
intro 20891
dne 20892
mp 20639 20888 20893
intro 20894
mp 20660 20895 3093
mp 20805 3093 20896
intro 20897
gen 20898
mp 20662 20780 20899
intro 20900
dne 20901
mp 20626 3093 20902
intro 20903
gen 20904
mp 20535 20613 20905
intro 20906
dne 20907
intro 20908
mp 20493 3093 3093
intro 20910
intro 20911
mp 20495 3093 20912
intro 20913
dne 20914
mp 20493 20909 20915
intro 20916
mp 20488 3093 3093
intro 20918
intro 20919
mp 20495 3093 20920
intro 20921
dne 20922
mp 20488 20917 20923
intro 20924
mp 20496 3093 3093
intro 20926
intro 20927
mp 20498 3093 20928
intro 20929
dne 20930
mp 20496 20925 20931
intro 20932
mp 315 3093 3093
intro 20934
intro 20935
mp 20498 3093 20936
intro 20937
dne 20938
mp 315 20933 20939
intro 20940
mp 20499 20941 3093
mp 20529 3093 20942
intro 20943
gen 20944
mp 20501 20516 20945
intro 20946
dne 20947
gen 20948
gen 20949
gen 20950
gen 20951
mp 787 20485 20952
intro 20953
imp 770 20653
imp 6302 20955
all 20956
all 20957
imp 20958 89
all 20959
imp 20960 89
imp 350 20961
all 20962
spec 20962 5 3093
spec 92 5 3093
mp 13962 20964 20965
intro 20966
= 169 632
imp 20968 89
all 20969
imp 20970 89
imp 20971 20955
all 20972
all 20973
imp 20974 89
all 20975
imp 20976 89
imp 494 20977
imp 20962 20978
all 20979
imp 251 722
all 20981
all 20982
imp 20983 89
all 20984
imp 20985 89
imp 18882 20986
ind 20962
= 0 259
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 257 20993
imp 20994 89
imp 19476 20995
imp 251 20996
all 20997
all 20998
spec 20984 0 3093
imp 97 18474
imp 18915 21001
spec 18479 0 18480
spec 21002 5 21003
mp 251 21004 3093
spec 97 5 3093
mp 18882 21005 21006
mp 13957 19277 21007
intro 21008
dne 21009
intro 21010
intro 21011
gen 21012
gen 21013
mp 20999 21000 21014
intro 21015
intro 21016
mp 20987 20988 21017
mp 350 3093 3093
= 169 634
imp 21020 89
all 21021
imp 21022 89
imp 803 606
imp 21023 21024
all 21025
all 21026
imp 21027 89
all 21028
imp 21029 89
imp 19751 89
all 21031
imp 770 89
all 21033
imp 21034 89
= 794 259
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 257 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
all 21045
spec 406 435 3093
spec 21046 127 21047
spec 21035 5 21048
imp 19812 20726
imp 848 21050
all 21051
all 21052
imp 21053 89
all 21054
imp 21055 89
* 632 435
s 21057
= 169 21058
imp 21059 89
all 21060
imp 21061 89
* 1 21058
+ 21063 17
= 5 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21062 21069
imp 21070 89
imp 20838 20726
imp 754 21072
all 21073
all 21074
imp 21075 89
imp 21071 21076
imp 21077 89
imp 21078 89
all 21079
= 302 435
imp 21081 89
all 21082
imp 21083 89
= 59 583
imp 21085 89
all 21086
imp 21087 89
imp 6441 21088
imp 315 21089
all 21090
* 634 583
s 21092
= 169 21093
imp 21094 89
all 21095
imp 21096 89
* 1 21093
+ 21098 17
= 5 21099
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 21097 21104
imp 21105 89
= 583 796
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
imp 793 21111
imp 21112 89
= 112 796
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
imp 793 21118
imp 21119 89
imp 21113 21120
imp 1382 21121
all 21122
all 21123
imp 21124 89
imp 21106 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 6441 21130
imp 21091 21131
imp 21084 21132
= 302 583
imp 21134 89
all 21135
imp 21136 89
= 59 590
imp 21138 89
all 21139
imp 21140 89
imp 350 21141
imp 315 21142
all 21143
= 5 20320
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
imp 20319 21149
imp 21150 89
= 590 19805
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 19803 21156
imp 21157 89
= 112 19805
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
imp 19803 21163
imp 21164 89
imp 21158 21165
imp 582 21166
all 21167
all 21168
imp 21169 89
imp 21151 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
imp 8680 21175
imp 21144 21176
imp 21137 21177
all 21178
= 761 592
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 589 21184
imp 21185 89
imp 21186 606
imp 582 21187
all 21188
all 21189
imp 21190 89
imp 578 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
imp 350 21196
imp 571 21197
imp 564 21198
all 21199
all 21200
spec 622 5 3093
spec 21201 112 21202
spec 21179 17 21203
spec 21133 1 21204
mp 430 21205 3093
= 8 590
imp 21207 89
all 21208
imp 21209 89
imp 21210 21088
imp 315 21211
spec 21212 1 3093
mp 315 21213 3093
imp 2152 108
imp 5075 21215
spec 125 1 3093
spec 124 112 21217
spec 21216 435 21218
mp 434 21219 3093
mp 13074 21220 3093
mp 8680 21214 21221
intro 21222
intro 21223
gen 21224
mp 442 21206 21225
= 2678 127
imp 21227 89
all 21228
imp 21229 89
imp 3435 108
imp 6528 21231
spec 124 583 21217
spec 21232 112 21233
* 632 590
s 21235
= 7 21236
imp 21237 89
all 21238
imp 21239 89
* 1 21236
+ 21241 5
= 761 21242
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 21240 21247
imp 21248 89
= 8 761
imp 21250 89
all 21251
imp 21252 89
imp 21249 21253
imp 803 7844
all 21255
= 8 904
imp 21257 89
all 21258
imp 21259 89
imp 20308 21260
all 21261
all 21262
spec 627 583 3093
spec 21263 435 21264
spec 21256 17 21265
spec 21254 1 21266
mp 19751 21267 3093
mp 21210 21234 21268
mp 21230 21269 3093
mp 434 21226 21270
imp 19835 21120
imp 14521 21272
all 21273
all 21274
imp 21275 89
all 21276
imp 21277 89
spec 21276 1 3093
= 5 435
imp 21280 89
= 583 20421
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 20420 21286
imp 21287 89
= 127 20421
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 20420 21293
imp 21294 89
imp 21288 21295
imp 4897 21296
= 435 19805
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
imp 19803 21302
imp 21303 89
imp 21158 21304
imp 979 21305
all 21306
spec 21307 5 3093
spec 21297 1 21308
mp 754 21309 3093
* 369 904
s 21311
= 7 21312
imp 21313 89
all 21314
imp 21315 89
* 1 21312
+ 21317 5
= 1045 21318
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
imp 21316 21323
imp 21324 89
imp 21325 21288
imp 4897 21326
imp 19859 21158
imp 979 21328
all 21329
spec 21330 5 3093
spec 21327 1 21331
mp 754 21332 3093
mp 19812 21333 3093
mp 20838 21310 21334
intro 21335
spec 19951 435 19952
spec 19958 435 19959
mp 848 21338 3093
mp 11995 21337 21339
mp 21281 21340 3093
mp 754 21336 21341
mp 20726 3093 21342
intro 21343
* 6 761
s 21345
= 169 21346
imp 21347 89
all 21348
imp 21349 89
* 1 21346
+ 21351 17
= 127 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 21350 21357
imp 21358 89
subst 5828 5 435 3093 5913
* 844 794
s 21361
= 7 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 5
= 904 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
* 948 761
s 21376
= 7 21377
imp 21378 89
all 21379
imp 21380 89
* 1 21377
+ 21382 5
= 127 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 21381 21388
imp 21389 89
= 633 21362
imp 21391 89
all 21392
imp 21393 89
+ 21367 127
= 904 21395
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
imp 21394 21400
imp 21401 89
* 948 904
s 21403
= 912 21404
imp 21405 89
all 21406
imp 21407 89
* 1 21404
+ 21409 435
= 1045 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21408 21415
imp 21416 89
= 7 21404
imp 21418 89
all 21419
imp 21420 89
+ 21409 5
= 1045 21422
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
imp 21421 21427
imp 21428 89
imp 21429 14242
imp 21417 21430
* 913 1045
s 21432
= 169 21433
imp 21434 89
all 21435
imp 21436 89
* 1 21433
+ 21438 17
= 1166 21439
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
imp 21437 21444
imp 21445 89
= 7 21433
imp 21447 89
all 21448
imp 21449 89
+ 21438 5
= 1166 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 21450 21456
imp 21457 89
imp 21458 104
imp 21446 21459
all 21460
* 369 1166
s 21462
= 169 21463
imp 21464 89
all 21465
imp 21466 89
* 1 21463
+ 21468 17
= 1129 21469
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
imp 21467 21474
imp 21475 89
= 7 21463
imp 21477 89
all 21478
imp 21479 89
+ 21468 5
= 1129 21481
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 21480 21486
imp 21487 89
imp 21488 104
imp 21476 21489
all 21490
all 21491
= 1158 533
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
imp 531 21497
imp 21498 89
= 1158 688
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 687 21504
imp 21505 89
imp 21506 104
imp 21499 21507
all 21508
all 21509
all 21510
spec 701 794 3093
spec 21511 761 21512
spec 21492 435 21513
spec 21461 112 21514
spec 21431 1 21515
mp 21402 21516 3093
mp 21375 21517 3093
subst 21390 112 1 21518 3093
intro 21519
* 6 904
s 21521
= 169 21522
imp 21523 89
all 21524
imp 21525 89
* 1 21522
+ 21527 17
= 1045 21528
imp 21529 89
all 21530
imp 21531 89
imp 21532 89
imp 21526 21533
imp 21534 89
subst 17775 435 5 21360 17835
subst 21535 5 435 21536 3093
mp 21375 21520 21537
subst 21359 435 5 21360 21538
mp 20726 3093 21539
intro 21540
mp 21281 21344 21541
intro 21542
dne 21543
intro 21544
intro 21545
gen 21546
gen 21547
mp 21053 21279 21548
intro 21549
intro 21550
mp 21075 3093 3093
intro 21552
intro 21553
mp 21077 3093 21554
intro 21555
dne 21556
mp 21075 21551 21557
intro 21558
mp 21071 3093 3093
intro 21560
intro 21561
mp 21077 3093 21562
intro 21563
dne 21564
mp 21071 21559 21565
intro 21566
mp 21078 21567 3093
mp 21278 3093 21568
intro 21569
gen 21570
mp 21080 21271 21571
intro 21572
dne 21573
mp 21056 3093 21574
intro 21575
gen 21576
mp 21032 21049 21577
intro 21578
dne 21579
mp 21030 3093 21580
intro 21581
gen 21582
mp 20960 21019 21583
intro 21584
dne 21585
intro 21586
= 25 168
imp 21588 89
all 21589
imp 21590 89
imp 186 108
imp 21591 21592
spec 124 193 21217
spec 21593 17 21594
spec 102 1 3093
mp 102 21595 21596
mp 494 21597 3093
mp 350 21587 21598
intro 21599
intro 21600
gen 21601
mp 20980 21018 21602
mp 20963 20967 21603
intro 21604
intro 21605
intro 21606
gen 21607
gen 21608
gen 21609
gen 21610
mp 735 20954 21611
intro 21612
+ 541 5
= 21614 435
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
imp 687 21619
imp 21620 89
+ 541 17
= 21622 435
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 531 21627
imp 21628 89
= 736 21058
imp 21630 89
all 21631
imp 21632 89
* 21058 1
+ 21634 112
= 21635 583
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
imp 21633 21640
imp 21641 89
= 7 21058
imp 21643 89
all 21644
imp 21645 89
+ 21634 5
= 21647 583
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 21646 21652
imp 21653 89
imp 21654 3096
imp 21642 21655
* 21093 1
+ 21657 17
= 21658 590
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
imp 21097 21663
imp 21664 89
= 7 21093
imp 21666 89
all 21667
imp 21668 89
+ 21657 5
= 21670 590
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
imp 21669 21675
imp 21676 89
imp 21677 104
imp 21665 21678
all 21679
= 658 761
imp 21681 89
all 21682
imp 21683 89
imp 21684 89
imp 657 21685
imp 21686 89
= 375 761
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
imp 373 21692
imp 21693 89
imp 21694 104
imp 21687 21695
all 21696
all 21697
spec 677 127 3093
spec 21698 252 21699
spec 21680 5 21700
spec 21656 1 21701
+ 21063 5
= 583 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21646 21708
imp 21709 89
imp 21710 21654
* 585 1
+ 21712 5
= 21713 590
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
imp 589 21718
imp 21719 89
imp 599 21720
all 21721
= 761 259
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
imp 257 21727
imp 21728 89
= 389 761
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 257 21734
imp 21735 89
imp 21729 21736
all 21737
all 21738
spec 682 127 3093
spec 21739 112 21740
spec 21722 17 21741
spec 21711 5 21742
mp 540 21743 3093
mp 21629 21702 21744
spec 21711 1 21742
mp 695 21746 3093
mp 21621 21745 21747
intro 21748
intro 21749
gen 21750
gen 21751
gen 21752
gen 21753
gen 21754
mp 702 21613 21755
intro 21756
mp 257 3093 3093
intro 21758
intro 21759
mp 265 3093 21760
intro 21761
dne 21762
mp 257 3093 21763
mp 263 3093 3093
intro 21765
intro 21766
mp 265 3093 21767
intro 21768
dne 21769
spec 21624 1 3093
* 499 5
+ 21772 17
= 21773 1
subst 8664 127 259 3093 8690
= 21773 42
= 541 532
spec 66 253 3093
spec 21777 1 21778
refl 389
law 21780
subst 21776 388 258 21779 21781
subst 21774 259 127 21775 21782
mp 390 21771 21783
intro 21784
mp 21626 3093 21785
intro 21786
gen 21787
mp 262 21770 21788
intro 21789
dne 21790
mp 393 21764 21791
intro 21792
intro 21793
gen 21794
gen 21795
gen 21796
gen 21797
mp 683 21757 21798
intro 21799
imp 644 89
all 21801
+ 639 17
= 640 21803
= 4685 3563
imp 21805 14220
spec 17928 17 17929
spec 21806 639 21807
+ 15300 127
= 21809 1
+ 14705 112
+ 15300 112
= 21811 21812
imp 350 3096
imp 121 21814
spec 214 5 3093
spec 21815 1 21816
= 736 634
imp 21818 89
all 21819
imp 21820 89
+ 1386 112
= 21822 583
+ 14705 127
= 21824 583
imp 21825 204
imp 21823 21826
imp 13132 21827
+ 983 127
= 21829 590
+ 15643 435
= 21831 590
imp 21832 204
imp 21830 21833
imp 13232 21834
all 21835
= 5829 913
imp 21837 89
all 21838
imp 21839 89
+ 949 435
= 21841 761
+ 15492 17
= 21843 761
imp 21844 204
imp 21842 21845
imp 21840 21846
all 21847
all 21848
+ 914 112
= 21850 794
* 913 1
+ 21852 17
= 21853 794
imp 21854 204
imp 21851 21855
imp 13538 21856
all 21857
all 21858
all 21859
= 640 904
= 643 904
imp 21862 204
imp 21861 21863
imp 638 21864
all 21865
all 21866
all 21867
all 21868
spec 652 435 3093
spec 21869 127 21870
spec 21860 17 21871
spec 21849 112 21872
spec 21836 1 21873
spec 21828 5 21874
mp 21821 21875 3093
mp 644 21876 3093
mp 641 21877 3093
mp 108 21817 21878
= 21809 583
= 21811 583
imp 21881 350
imp 21880 21882
imp 8954 21883
+ 983 435
= 21885 590
+ 15643 127
= 21887 590
imp 21888 204
imp 21886 21889
imp 9076 21890
all 21891
+ 949 583
= 21893 761
imp 21894 21845
imp 13436 21895
all 21896
all 21897
spec 21860 112 21871
spec 21898 17 21899
spec 21892 5 21900
spec 21884 1 21901
mp 638 21902 3093
mp 641 21903 3093
mp 644 21904 3093
mp 204 21879 21905
subst 5828 5 1 21906 5913
subst 5916 1 5 21907 6027
refl 21803
law 21909
subst 21813 5 1 21908 21910
= 1 21822
refl 643
law 21913
subst 21912 643 435 3093 21914
subst 6675 643 21803 21911 21915
subst 21810 435 21803 21916 3093
mp 21804 21808 21917
mp 13402 3093 21918
intro 21919
gen 21920
mp 21802 3093 21921
intro 21922
dne 21923
mp 37 3093 21924
intro 21925
gen 21926
mp 661 3093 21927
intro 21928
dne 21929
intro 21930
mp 669 3093 3093
intro 21932
intro 21933
mp 671 3093 21934
intro 21935
dne 21936
mp 669 21931 21937
intro 21938
mp 373 3093 3093
intro 21940
intro 21941
mp 671 3093 21942
intro 21943
dne 21944
mp 373 21939 21945
intro 21946
mp 672 21947 3093
intro 21948
mp 662 3093 3093
intro 21950
intro 21951
mp 664 3093 21952
intro 21953
dne 21954
mp 662 21949 21955
intro 21956
mp 657 3093 3093
intro 21958
intro 21959
mp 664 3093 21960
intro 21961
dne 21962
mp 657 21957 21963
intro 21964
mp 665 21965 3093
intro 21966
intro 21967
gen 21968
gen 21969
gen 21970
gen 21971
mp 678 21800 21972
intro 21973
s 21809
+ 21975 1
= 21976 21809
imp 21977 89
all 21978
imp 21979 89
spec 181 640 3093
+ 21822 1
= 21982 21809
imp 21983 89
all 21984
imp 21985 89
= 21976 21822
imp 21987 89
all 21988
imp 21989 89
+ 15302 435
s 21991
+ 21992 1
+ 6676 127
= 21993 21994
imp 21995 89
all 21996
imp 21997 89
+ 21994 1
= 21999 5
imp 22000 89
all 22001
imp 22002 89
= 21993 5
imp 22004 89
all 22005
imp 22006 89
imp 22003 22007
imp 21998 22008
* 948 127
+ 22010 583
s 22011
+ 22012 1
= 22013 17
imp 22014 89
all 22015
imp 22016 89
= 22013 5
imp 22018 89
all 22019
imp 22020 89
imp 108 22021
imp 22017 22022
all 22023
s 640
spec 125 22025 3093
spec 22024 643 22026
spec 22009 640 22027
+ 15300 634
+ 22029 1
= 22030 21822
imp 22031 89
all 22032
imp 22033 89
= 21976 22029
imp 22035 89
all 22036
imp 22037 89
+ 15302 844
= 21993 22039
imp 22040 89
all 22041
imp 22042 89
+ 22039 1
= 22044 5
imp 22045 89
all 22046
imp 22047 89
imp 22048 22007
imp 22043 22049
+ 639 632
spec 22024 22051 22026
spec 22050 643 22052
+ 15300 632
+ 22054 1
= 22055 22029
imp 22056 89
all 22057
imp 22058 89
= 21976 22054
imp 22060 89
all 22061
imp 22062 89
+ 15302 634
= 21993 22064
imp 22065 89
all 22066
imp 22067 89
+ 22064 1
= 22069 5
imp 22070 89
all 22071
imp 22072 89
imp 22073 22007
imp 22068 22074
+ 639 369
spec 22024 22076 22026
spec 22075 22051 22077
= 22025 22076
= 21975 1
imp 22080 22007
spec 110 22025 3093
spec 22081 22076 22082
= 1 22054
addS 639 112
law 22085
refl 22076
law 22087
subst 22084 22076 22025 22086 22088
mp 22079 22083 22089
mp 22063 22078 22090
+ 15300 1
= 22092 15300
imp 22093 89
all 22094
imp 22095 89
+ 15302 1
= 22097 15302
imp 22098 89
all 22099
imp 22100 89
+ 15302 5
= 22069 22102
imp 22103 89
all 22104
imp 22105 89
imp 9682 22106
imp 22101 22107
+ 22010 1
= 22109 22010
imp 22110 89
all 22111
imp 22112 89
+ 22010 17
+ 22114 1
+ 22010 5
= 22115 22116
imp 22117 89
all 22118
imp 22119 89
imp 108 22120
imp 22113 22121
all 22122
+ 20123 1
= 22124 112
imp 22125 89
all 22126
imp 22127 89
+ 20123 17
+ 22129 1
= 22130 135
imp 22131 89
all 22132
imp 22133 89
imp 108 22134
imp 22128 22135
all 22136
all 22137
spec 144 639 3093
spec 22138 639 22139
spec 22123 369 22140
spec 22108 632 22141
spec 92 639 3093
mp 22096 22142 22143
mp 638 22144 3093
mp 22059 22091 22145
mp 22038 22053 22146
+ 1386 1
= 22148 21822
imp 22149 89
all 22150
imp 22151 89
= 22030 1386
imp 22153 89
all 22154
imp 22155 89
= 22044 6676
imp 22157 89
all 22158
imp 22159 89
+ 6676 1
= 22161 5
imp 22162 89
all 22163
imp 22164 89
imp 22165 22048
imp 22160 22166
+ 22010 948
+ 22168 1
= 22169 17
imp 22170 89
all 22171
imp 22172 89
= 22169 5
imp 22174 89
all 22175
imp 22176 89
imp 108 22177
imp 22173 22178
all 22179
spec 125 22051 3093
spec 22180 642 22181
spec 22167 643 22182
* 634 168
+ 22184 1
= 22185 1386
imp 22186 89
all 22187
imp 22188 89
= 22030 22184
imp 22190 89
all 22191
imp 22192 89
* 844 369
= 22044 22194
imp 22195 89
all 22196
imp 22197 89
+ 22194 1
= 22199 5
imp 22200 89
all 22201
imp 22202 89
imp 22203 22048
imp 22198 22204
* 632 6
spec 22180 22206 22181
spec 22205 642 22207
= 22051 22206
= 22029 1
imp 22210 22048
spec 110 22051 3093
spec 22211 22206 22212
= 1 22184
mulS 632 5
law 22215
refl 22206
law 22217
subst 22214 22206 22051 22216 22218
mp 22209 22213 22219
mp 22193 22208 22220
= 22199 983
imp 22222 89
all 22223
imp 22224 89
imp 18474 22225
imp 18637 22226
= 1107 948
imp 22228 89
all 22229
imp 22230 89
+ 9796 1
= 22232 949
imp 22233 89
all 22234
imp 22235 89
imp 108 22236
imp 22231 22237
all 22238
* 913 17
+ 22240 1
= 22241 148
imp 22242 89
all 22243
imp 22244 89
imp 108 22245
imp 9159 22246
all 22247
all 22248
spec 157 632 3093
spec 22249 632 22250
spec 22239 6 22251
spec 22227 1 22252
mp 18633 22253 18671
mp 186 22254 3093
mp 22189 22221 22255
mp 22156 22183 22256
= 643 643
spec 22150 17 3093
mp 22258 22259 21914
intro 22260
mp 22152 22257 22261
mp 22034 22147 22262
mp 21990 22028 22263
= 643 640
= 21822 1
imp 22266 22003
spec 110 643 3093
spec 22267 640 22268
= 1 21809
refl 640
law 22271
subst 22270 640 435 3093 22272
subst 22266 435 640 22273 3093
mp 22265 22269 22274
mp 21986 22264 22275
mp 21980 21981 22276
intro 22277
mp 186 22278 18869
intro 22279
dne 22280
intro 22281
intro 22282
intro 22283
gen 22284
gen 22285
gen 22286
gen 22287
gen 22288
gen 22289
mp 653 21974 22290
intro 22291
imp 5916 89
spec 210 1 3093
spec 209 5 22294
mp 204 22295 19298
imp 3096 121
spec 110 5 3093
spec 22297 1 22298
subst 5916 1 5 3093 6027
mp 104 22299 22300
mp 108 3093 22301
intro 22302
mp 22293 22296 22303
intro 22304
gen 22305
gen 22306
mp 631 22292 22307
intro 22308
+ 5 258
= 22310 127
spec 5073 258 3093
* 5 499
+ 17 22313
= 22314 1
= 25 42
spec 15 5 3093
spec 22316 258 22317
subst 22315 259 127 21775 22318
mp 22311 22312 22319
intro 22320
mp 5075 3093 22321
intro 22322
gen 22323
mp 262 21770 22324
intro 22325
dne 22326
intro 22327
gen 22328
gen 22329
gen 22330
gen 22331
mp 628 22309 22332
intro 22333
* 6 435
s 22335
* 22336 1
* 21058 17
s 22338
= 22337 22339
imp 22340 89
all 22341
imp 22342 89
imp 2586 22343
all 22344
imp 22345 89
all 22346
imp 204 439
imp 315 22348
all 22349
* 6 583
s 22351
* 22352 1
* 19738 17
s 22354
= 22353 22355
imp 22356 89
all 22357
imp 22358 89
imp 494 22359
all 22360
imp 22361 89
all 22362
imp 22363 89
imp 22350 22364
imp 430 22365
spec 513 17 3093
spec 22366 5 22367
mp 564 22368 3093
mp 571 22369 3093
+ 21063 112
= 5 22371
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
imp 21633 22376
imp 22377 89
imp 770 20726
imp 754 22379
all 22380
all 22381
imp 22382 89
imp 22378 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
s 21772
* 498 435
+ 22390 17
* 22389 22391
+ 435 22392
= 22393 533
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 531 22398
imp 22399 89
* 21093 112
s 22401
* 21092 590
+ 22403 127
* 22402 22404
+ 590 22405
= 22406 592
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 589 22411
imp 22412 89
imp 599 22413
imp 582 22414
all 22415
all 22416
imp 22417 89
imp 22400 22418
imp 22419 89
s 388
* 252 127
+ 22422 5
* 22421 22423
+ 127 22424
spec 22386 22425 3093
= 25 498
imp 22427 89
all 22428
imp 22429 89
imp 121 19957
spec 175 5 3093
spec 22431 252 22432
= 128 498
imp 22434 89
all 22435
imp 22436 89
imp 2152 121
imp 13043 22438
imp 108 706
imp 6307 22440
all 22441
spec 125 5 3093
spec 22442 112 22443
spec 22439 252 22444
mp 12817 22445 3093
+ 19639 1
= 22447 498
imp 22448 89
all 22449
imp 22450 89
= 128 19639
imp 22452 89
all 22453
imp 22454 89
* 51 435
= 2148 22456
imp 22457 89
all 22458
imp 22459 89
+ 22456 1
= 22461 5
imp 22462 89
all 22463
imp 22464 89
imp 22465 2152
imp 22460 22466
= 1114 17
imp 22468 89
all 22469
imp 22470 89
imp 108 2779
imp 22471 22472
all 22473
spec 125 112 3093
spec 22474 8060 22475
spec 22467 252 22476
= 112 8060
imp 14242 2152
spec 110 112 3093
spec 22479 8060 22480
= 1 19639
spec 56 112 3093
refl 8060
law 22484
subst 22482 8060 112 22483 22485
mp 22478 22481 22486
mp 22455 22477 22487
= 22461 639
imp 22489 89
all 22490
imp 22491 89
imp 2152 22492
imp 14571 22493
= 302 634
imp 22495 89
all 22496
imp 22497 89
+ 8057 1
= 22499 1386
imp 22500 89
all 22501
imp 22502 89
imp 108 22503
imp 22498 22504
all 22505
= 22499 148
imp 22507 89
all 22508
imp 22509 89
imp 108 22510
imp 564 22511
all 22512
all 22513
spec 157 51 3093
spec 22514 168 22515
spec 22506 112 22516
spec 22494 112 22517
mp 14567 22518 14580
spec 92 112 3093
mp 13649 22519 22520
mp 22451 22488 22521
mp 22437 22446 22522
mp 22430 22433 22523
mp 531 3093 22524
* 1 22423
+ 22526 127
* 22527 253
+ 22528 5
= 22425 22529
spec 22395 22527 3093
s 541
* 22532 22391
+ 435 22533
* 1 22391
+ 22535 435
* 22536 499
+ 22537 17
= 22534 22538
s 21634
* 21057 583
+ 22541 5
* 22540 22542
+ 583 22543
* 1 22542
+ 22545 583
* 22546 21058
+ 22547 5
= 22544 22548
all 22549
s 21657
* 21092 17
+ 22552 5
* 22551 22553
+ 17 22554
* 1 22553
+ 22556 17
* 22557 21093
+ 22558 5
= 22555 22559
all 22560
all 22561
spec 526 252 3093
spec 22562 127 22563
spec 22550 5 22564
spec 22539 1 22565
mp 22530 22531 22566
intro 22567
mp 22397 22525 22568
intro 22569
mp 22400 3093 22570
= 21712 22405
imp 22572 89
all 22573
imp 22574 89
* 20283 1
= 22576 5
imp 22577 89
all 22578
imp 22579 89
= 11897 20320
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 20319 22585
imp 22586 89
imp 22580 22587
imp 20327 22588
+ 22541 112
* 22339 22590
= 169 20329
imp 22592 89
all 22593
imp 22594 89
+ 20334 17
= 794 22596
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
imp 22595 22601
imp 22602 89
* 20329 1
= 22604 5
imp 22605 89
all 22606
imp 22607 89
+ 794 5
= 22609 22596
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22595 22614
imp 22615 89
imp 22608 22616
imp 22603 22617
all 22618
= 169 20846
imp 22620 89
all 22621
imp 22622 89
+ 20851 17
= 904 22624
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
imp 22623 22629
imp 22630 89
* 20846 1
= 22632 5
imp 22633 89
all 22634
imp 22635 89
+ 904 5
= 22637 22624
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22623 22642
imp 22643 89
imp 22636 22644
imp 22631 22645
all 22646
all 22647
= 1045 533
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
imp 531 22653
imp 22654 89
+ 1045 5
= 22656 533
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 531 22661
imp 22662 89
imp 545 22663
imp 22655 22664
all 22665
all 22666
all 22667
spec 559 583 3093
spec 22668 435 22669
spec 22648 5 22670
spec 22619 1 22671
spec 22589 22591 22672
mp 599 22673 3093
= 21712 22402
imp 22675 89
all 22676
imp 22677 89
* 844 590
s 22679
* 22680 127
s 22681
= 22576 22682
imp 22683 89
all 22684
imp 22685 89
* 22682 5
= 22576 22687
imp 22688 89
all 22689
imp 22690 89
imp 22686 22691
= 22604 17
imp 22693 89
all 22694
imp 22695 89
= 22604 69
imp 22697 89
all 22698
imp 22699 89
imp 22696 22700
all 22701
spec 335 22336 3093
spec 22702 22339 22703
spec 22692 22590 22704
* 6 590
s 22706
* 22707 1
= 22708 22682
imp 22709 89
all 22710
imp 22711 89
imp 2774 22712
spec 22713 5 3093
mp 582 22714 3093
mp 22678 22705 22715
mp 22575 22674 22716
intro 22717
intro 22718
gen 22719
gen 22720
mp 22417 22571 22721
intro 22722
mp 22420 22426 22723
intro 22724
mp 22388 3093 22725
intro 22726
gen 22727
mp 22347 22370 22728
intro 22729
dne 22730
intro 22731
intro 22732
intro 22733
gen 22734
gen 22735
gen 22736
gen 22737
mp 623 22334 22738
intro 22739
mp 531 3093 3093
intro 22741
intro 22742
mp 539 3093 22743
intro 22744
dne 22745
mp 531 3093 22746
mp 537 3093 3093
intro 22748
intro 22749
mp 539 3093 22750
intro 22751
dne 22752
= 4634 22371
imp 22754 89
all 22755
imp 22756 89
= 21634 17
imp 22758 89
all 22759
+ 21098 127
= 1477 22761
imp 22762 89
all 22763
imp 22764 89
* 8 21058
+ 22766 112
= 4634 22767
spec 22763 8 3093
* 18 21093
+ 22770 127
= 3563 22771
* 5 21058
+ 22773 112
subst 17662 583 22774 3093 17771
* 17 21093
+ 22776 127
+ 22777 1
= 22778 22771
* 21093 5
= 1 22780
refl 21634
law 22782
subst 22781 21634 17 3093 22783
subst 9551 17 21634 22784 9616
+ 22777 22780
= 22786 1
* 1 15881
+ 9877 112
+ 15882 22789
+ 5 22790
+ 7272 22791
+ 22788 22792
+ 1 22793
= 1 22771
= 22771 1
+ 15882 9877
+ 5 22797
+ 7272 22798
+ 22788 22799
+ 1 22800
+ 22801 112
+ 15902 7907
+ 17 22803
+ 11803 22804
+ 17063 22805
+ 5 22806
+ 22807 127
= 22808 1
+ 22800 112
+ 1 22810
+ 22806 127
+ 5 22812
= 22813 8
= 22812 1
+ 22799 112
+ 22788 22816
+ 22805 127
+ 17063 22818
+ 17063 1
= 22819 22820
= 22818 1
+ 22798 112
+ 7272 22823
+ 22804 127
+ 11803 22825
+ 11803 1
= 22826 22827
= 22825 1
+ 22797 112
+ 5 22830
+ 22803 127
+ 17 22832
= 22833 25
+ 22803 1
+ 7907 1
+ 15902 22836
= 22835 22837
+ 16032 5
+ 22839 1
+ 16032 8
= 22840 22841
all 22842
spec 23 15882 3093
spec 22843 9877 22844
spec 22838 112 22845
refl 22831
law 22847
subst 22834 22830 22790 22846 22848
+ 22804 1
+ 17 22835
= 22850 22851
spec 9463 22797 9464
spec 22852 112 22853
subst 22829 22831 22791 22849 22854
refl 22824
law 22856
subst 22828 22823 22791 22855 22857
+ 22805 1
+ 11803 22850
= 22859 22860
+ 9830 5
+ 22862 1
+ 9830 8
= 22863 22864
all 22865
spec 23 7272 3093
spec 22866 22798 22867
spec 22861 112 22868
subst 22822 22824 22792 22858 22869
refl 22817
law 22871
subst 22821 22816 22792 22870 22872
+ 22806 1
+ 17063 22859
= 22874 22875
+ 17069 5
+ 22877 1
+ 17069 8
= 22878 22879
all 22880
spec 23 22788 3093
spec 22881 22799 22882
spec 22876 112 22883
subst 22815 22817 22793 22873 22884
refl 22811
law 22886
subst 22814 22810 22793 22885 22887
+ 22807 1
+ 5 22874
= 22889 22890
spec 22 22800 8818
spec 22891 112 22892
subst 22809 22811 22794 22888 22893
= 22771 4685
= 22770 1
+ 15881 435
+ 51 22897
* 13 22898
+ 15874 583
+ 51 22900
* 9450 22901
= 22902 1
+ 22788 7272
+ 1 22904
+ 22905 22798
+ 17063 11803
+ 5 22907
+ 22908 22804
= 22909 1
+ 22904 22798
+ 1 22911
+ 22907 22804
+ 5 22913
= 22914 8
+ 22907 1
+ 17063 22827
= 22916 22917
spec 22881 7272 22882
spec 22918 22798 22919
refl 22912
law 22921
subst 22915 22911 22800 22920 22922
+ 22908 1
+ 5 22916
= 22924 22925
spec 22 22904 8818
spec 22926 22798 22927
subst 22910 22912 22801 22923 22928
* 1 22898
* 5 22898
+ 22930 22931
* 5 22901
* 17 22901
+ 22933 22934
= 22935 1
+ 22905 22931
+ 22908 22934
= 22938 22924
= 22934 1
* 5 22897
+ 7975 22941
* 17 22900
+ 8706 22943
= 22944 1
+ 5 22941
+ 17 22943
= 22947 25
+ 15874 1
* 17 22949
+ 15902 70
= 22950 22951
spec 9492 15881 9493
spec 22952 435 22953
refl 22946
law 22955
subst 22948 22941 22797 22954 22956
+ 1 22943
= 22944 22958
refl 22942
law 22960
subst 22959 7975 5 9485 22961
subst 22945 22946 22798 22957 22962
spec 9491 22897 9494
subst 22940 22942 22798 22963 22964
refl 22937
law 22966
subst 22939 22931 22798 22965 22967
+ 1 22934
= 22935 22969
= 22933 1
* 1 22897
+ 52 22972
* 5 22900
+ 7975 22974
= 22975 1
+ 1 22972
+ 5 22974
= 22978 8
* 5 22949
+ 17063 59
= 22980 22981
spec 73 15881 7986
spec 22982 435 22983
refl 22977
law 22985
subst 22979 22972 22904 22984 22986
+ 1 22974
= 22975 22988
refl 22973
law 22990
subst 22989 52 1 7979 22991
subst 22976 22977 22905 22987 22992
spec 7985 22897 7987
subst 22971 22973 22905 22993 22994
refl 22932
law 22996
subst 22970 22930 22905 22995 22997
subst 22936 22937 22906 22968 22998
* 9450 1
+ 59 70
= 23000 23001
spec 79 5 8778
spec 23002 22898 23003
subst 22903 22932 22906 22999 23004
subst 22903 22906 22801 22929 23005
* 13 21058
* 9450 21093
= 23008 23000
= 21093 1
+ 22897 51
+ 22900 51
= 23012 1
+ 15881 3029
+ 15874 302
+ 51 22949
= 23015 23016
+ 15904 8
+ 15904 1
+ 5 23019
= 23018 23020
all 23021
spec 34 15881 3093
spec 23022 51 23023
spec 23017 435 23024
+ 15881 2920
+ 15874 2442
= 23027 22949
refl 23026
law 23029
subst 23028 2920 3029 15216 23030
+ 22900 1
+ 15874 1114
= 23032 23033
+ 15904 5
+ 23035 1
= 23036 23018
all 23037
spec 23 15881 3093
spec 23038 435 23039
spec 23034 51 23040
subst 23013 23026 23014 23031 23041
subst 23013 23014 22898 23025 23042
s 22897
= 1 23012
+ 22897 0
s 23046
+ 22900 0
s 23048
= 23049 193
add0 22897
law 23051
refl 23047
law 23053
subst 23050 23046 22897 23052 23054
addS 22897 0
law 23056
subst 23013 23047 23044 23055 23057
refl 23011
law 23059
subst 23045 23011 23044 23058 23060
= 21093 193
= 21092 1
* 3062 435
* 3029 583
= 23065 1
+ 435 15881
spec 15214 15881 15215
+ 22456 15881
+ 11917 15874
+ 1 15874
= 23070 23071
spec 56 435 3093
refl 23069
law 23074
subst 23072 22456 435 23073 23075
= 17018 17020
spec 8084 127 8085
spec 23077 435 23078
subst 23066 23069 23067 23076 23079
subst 23066 23067 22897 23068 23080
= 21092 7911
= 634 1
spec 17463 51 17464
= 1 2920
= 2920 1
= 15220 193
add0 127
law 23088
refl 5039
law 23090
subst 23087 5038 127 23089 23091
addS 127 0
law 23093
subst 23086 5039 632 23092 23094
refl 4448
law 23096
subst 23085 4448 632 23095 23097
subst 23083 4448 3062 23084 23098
refl 21057
law 23100
subst 23082 632 3062 23099 23101
subst 23063 23064 22897 23081 23102
refl 21058
law 23104
subst 23062 21057 22897 23103 23105
subst 23010 23044 23011 23061 23106
subst 23010 23011 22898 23043 23107
refl 23007
law 23109
subst 23009 21058 22898 23108 23110
= 22770 21098
spec 22316 1 22317
refl 22766
law 23114
subst 23112 8 13 23113 23115
subst 22896 23007 22899 23111 23116
subst 22896 22899 22801 23006 23117
refl 22767
law 23119
subst 22895 22766 22801 23118 23120
subst 22796 22802 22794 22894 23121
subst 22795 22767 22794 23122 23120
+ 22791 22905
+ 7907 127
+ 15902 23125
+ 17 23126
+ 23127 22908
= 23128 1
+ 7272 22790
+ 22788 23130
+ 1 23131
+ 5 23132
+ 11803 23126
+ 17063 23134
+ 5 23135
+ 17 23136
= 23137 1
+ 5 23131
+ 1 23139
+ 17 23135
+ 5 23141
= 23142 8
= 23141 1
+ 5 23130
+ 22788 23145
+ 17 23134
+ 17063 23147
= 23148 22820
+ 17 22827
+ 11803 25
= 23150 23151
+ 5 113
= 9461 23153
all 23154
spec 34 5 3093
spec 23155 7272 23156
spec 23152 22790 23157
refl 23146
law 23159
subst 23149 23145 22792 23158 23160
+ 17 22820
+ 17063 25
= 23162 23163
spec 23155 22788 23156
spec 23164 23130 23165
subst 23144 23146 22793 23161 23166
refl 23140
law 23168
subst 23143 23139 22793 23167 23169
spec 23155 1 23156
spec 32 23131 23171
subst 23138 23140 22794 23170 23172
+ 22790 22905
+ 5 23174
+ 23126 22908
+ 17 23176
= 23177 25
= 23176 1
+ 7272 22789
+ 22788 23180
+ 1 23181
+ 15882 23182
+ 11803 23125
+ 17063 23184
+ 5 23185
+ 15902 23186
= 23187 1
+ 15882 23181
+ 1 23189
+ 15902 23185
+ 5 23191
= 23192 8
= 23191 1
+ 15882 23180
+ 22788 23195
+ 15902 23184
+ 17063 23197
= 23198 22820
+ 15902 22827
+ 15902 1
+ 11803 23201
= 23200 23202
+ 16032 1
+ 5 23204
= 22841 23205
all 23206
spec 34 15882 3093
spec 23207 7272 23208
spec 23203 22789 23209
refl 23196
law 23211
subst 23199 23195 23130 23210 23212
+ 15902 22820
+ 17063 23201
= 23214 23215
spec 23207 22788 23208
spec 23216 23180 23217
subst 23194 23196 23131 23213 23218
refl 23190
law 23220
subst 23193 23189 23131 23219 23221
+ 15902 8
+ 5 23201
= 23223 23224
spec 23207 1 23208
spec 23225 23181 23226
subst 23188 23190 23132 23222 23227
+ 22789 22905
+ 15882 23229
+ 23125 22908
+ 15902 23231
= 23232 23201
= 23231 1
+ 7272 112
+ 22788 23235
+ 1 23236
+ 9877 23237
+ 11803 127
+ 17063 23239
+ 5 23240
+ 7907 23241
= 23242 1
+ 9877 23236
+ 1 23244
+ 7907 23240
+ 5 23246
= 23247 8
= 23246 1
+ 9877 23235
+ 22788 23250
+ 7907 23239
+ 17063 23252
= 23253 22820
+ 7907 22827
+ 11803 22836
= 23255 23256
+ 8000 8
+ 5 15414
= 23258 23259
all 23260
spec 34 9877 3093
spec 23261 7272 23262
spec 23257 112 23263
refl 23251
law 23265
subst 23254 23250 23180 23264 23266
+ 7907 22820
+ 17063 22836
= 23268 23269
spec 23261 22788 23262
spec 23270 23235 23271
subst 23249 23251 23181 23267 23272
refl 23245
law 23274
subst 23248 23244 23181 23273 23275
+ 7907 8
+ 5 22836
= 23277 23278
spec 23261 1 23262
spec 23279 23236 23280
subst 23243 23245 23182 23276 23281
+ 112 22905
+ 9877 23283
+ 127 22908
+ 7907 23285
= 23286 22836
= 23285 1
+ 112 22904
+ 1 23289
+ 127 22907
+ 5 23291
= 23292 8
= 23291 1
+ 112 7272
+ 22788 23295
+ 127 11803
+ 17063 23297
= 23298 22820
spec 4686 7272 4687
refl 23296
law 23301
subst 23299 23295 23235 23300 23302
+ 127 22820
+ 17063 128
= 23304 23305
spec 4698 22788 4699
spec 23306 7272 23307
subst 23294 23296 23236 23303 23308
refl 23290
law 23310
subst 23293 23289 23236 23309 23311
spec 4698 1 4699
spec 8751 22904 23313
subst 23288 23290 23237 23312 23314
refl 23284
law 23316
subst 23287 23283 23237 23315 23317
+ 23125 1
+ 7907 128
= 23319 23320
+ 8000 5
+ 23322 1
= 23323 23258
all 23324
spec 23 9877 3093
spec 23325 112 23326
spec 23321 22905 23327
subst 23234 23284 23238 23318 23328
subst 23234 23238 23182 23282 23329
refl 23230
law 23331
subst 23233 23229 23182 23330 23332
+ 23126 1
+ 15902 23319
= 23334 23335
spec 22843 22789 22844
spec 23336 22905 23337
subst 23179 23230 23183 23333 23338
subst 23179 23183 23132 23228 23339
refl 23175
law 23341
subst 23178 23174 23132 23340 23342
+ 23127 1
+ 17 23334
= 23344 23345
spec 9463 22790 9464
spec 23346 22905 23347
subst 23129 23175 23133 23343 23348
subst 23129 23133 22794 23173 23349
+ 22791 21634
+ 23127 22780
= 23352 23344
= 22780 1
* 22898 1
* 22901 5
= 23356 1
* 22897 1
+ 55 23358
* 22900 5
+ 233 23360
= 23361 1
+ 1 23358
+ 5 23360
= 23364 8
= 23360 1
* 15881 1
+ 23367 6690
* 15874 5
+ 23369 7330
= 23370 1
+ 22788 6690
+ 17063 7330
= 23373 22820
refl 23372
law 23375
subst 23374 6690 7272 16410 23376
= 23370 17027
= 23369 1
* 127 7272
* 435 11803
= 23381 1
* 8768 435
* 9877 1
* 5 6690
= 23384 23385
spec 85 127 7933
spec 23386 435 23387
* 3920 435
* 9882 583
= 23390 7911
spec 7306 1 7307
refl 23389
law 23393
subst 23391 3920 8768 23392 23394
= 1 23390
spec 7334 1 7335
spec 16357 435 23397
subst 23396 23389 23380 23398 23394
subst 23382 23389 23383 23395 23399
subst 23382 23383 22788 23388 23400
* 127 6690
* 435 7330
= 23403 6690
refl 23402
law 23405
subst 23404 6690 7272 16410 23406
spec 17230 1 17231
subst 23379 23402 23380 23407 23408
subst 23379 23380 22788 23401 23409
refl 23368
law 23411
subst 23378 23367 22788 23410 23412
subst 23371 23372 22904 23377 23413
* 22900 1
+ 17228 8013
= 23415 23416
* 23035 1
+ 17254 59
= 23418 23419
all 23420
spec 80 15881 3093
spec 23421 435 23422
spec 23417 1 23423
subst 23366 23368 22904 23414 23424
refl 23363
law 23426
subst 23365 23358 22904 23425 23427
+ 1 23360
= 23361 23429
refl 23359
law 23431
subst 23430 55 1 17029 23432
subst 23362 23363 22905 23428 23433
* 22901 1
+ 55 23415
= 23435 23436
spec 8084 22897 8085
spec 23437 1 23438
subst 23357 23359 22905 23434 23439
= 22780 64
subst 23441 21058 22898 23108 22783
subst 23354 23355 22905 23440 23442
refl 23351
law 23444
subst 23353 21634 22905 23443 23445
+ 1 22780
= 22786 23447
= 22777 1
= 22777 4685
= 22776 1
= 22776 70
refl 22773
law 23453
subst 23452 21058 22898 23108 23454
subst 23451 22931 22798 22965 23455
refl 22774
law 23457
subst 23450 22773 22798 23456 23458
subst 23449 22823 22791 22855 23459
+ 22774 21634
refl 23461
law 23462
subst 23448 22774 22791 23460 23463
subst 22787 23351 23124 23446 23464
subst 22787 23124 22794 23350 23465
subst 22787 22794 22767 23123 23466
subst 22779 21634 17 22785 23467
subst 22772 22774 583 22775 23468
mp 22768 22769 23469
intro 23470
mp 22765 3093 23471
intro 23472
gen 23473
mp 22760 3093 23474
intro 23475
dne 23476
mp 22757 3093 23477
intro 23478
gen 23479
mp 536 22753 23480
intro 23481
dne 23482
mp 550 22747 23483
intro 23484
intro 23485
intro 23486
gen 23487
gen 23488
gen 23489
gen 23490
gen 23491
mp 560 22740 23492
intro 23493
+ 5826 17
* 737 23495
+ 112 23496
= 23497 1
* 1 7259
* 112 112
* 17 23500
* 1 23501
+ 5 8695
+ 23502 23503
+ 23499 23504
+ 15870 23505
+ 64 23506
* 5 23495
+ 23508 112
* 23509 632
+ 23510 17
= 1 23511
= 23511 1
+ 23502 8695
+ 23499 23514
+ 15870 23515
+ 64 23516
+ 23517 5
* 5 8709
* 127 127
* 112 23520
* 5 23521
+ 112 8709
+ 23522 23523
+ 23519 23524
+ 7254 23525
+ 7257 23526
+ 23527 17
= 23528 1
+ 23516 5
+ 64 23530
+ 23526 17
+ 7257 23532
= 23533 16604
= 23532 1
+ 23515 5
+ 15870 23536
+ 23525 17
+ 7254 23538
= 23539 15939
= 23538 1
+ 23514 5
+ 23499 23542
+ 23524 17
+ 23519 23544
+ 23519 1
= 23545 23546
= 23544 1
+ 8695 5
+ 23502 23549
+ 23523 17
+ 23522 23551
+ 23522 1
= 23552 23553
= 23551 1
+ 5 7259
+ 17 23556
+ 112 25
+ 17 113
= 23558 23559
spec 8752 5 8753
spec 23560 7259 23561
+ 17 16587
+ 8709 17
+ 112 23564
= 23565 113
+ 8709 1
= 23567 8711
spec 15 7259 3093
spec 23568 5 23569
refl 23563
law 23571
subst 23566 16587 23556 23570 23572
+ 23523 1
+ 112 23567
= 23574 23575
spec 15442 7259 15443
spec 23576 5 23577
subst 23555 23563 23557 23573 23578
subst 23555 23557 23503 23562 23579
refl 23550
law 23581
subst 23554 23549 23503 23580 23582
+ 23524 1
+ 23522 23574
= 23584 23585
* 435 435
* 127 23587
* 17 23588
+ 23589 5
+ 23590 1
+ 23589 8
= 23591 23592
all 23593
spec 23 23502 3093
spec 23594 8695 23595
spec 23586 5 23596
subst 23548 23550 23504 23583 23597
refl 23543
law 23599
subst 23547 23542 23504 23598 23600
+ 23525 1
+ 23519 23584
= 23602 23603
* 17 15881
+ 23605 5
+ 23606 1
+ 23605 8
= 23607 23608
all 23609
spec 23 23499 3093
spec 23610 23514 23611
spec 23604 5 23612
subst 23541 23543 23505 23601 23613
refl 23537
law 23615
subst 23540 23536 23505 23614 23616
+ 23526 1
+ 7254 23602
= 23618 23619
spec 16312 23515 16313
spec 23620 5 23621
subst 23535 23537 23506 23617 23622
refl 23531
law 23624
subst 23534 23530 23506 23623 23625
+ 23527 1
+ 7257 23618
= 23627 23628
spec 17483 23516 17484
spec 23629 5 23630
subst 23529 23531 23507 23626 23631
= 23511 42
= 23510 1
+ 23499 17
+ 64 23635
* 23636 4681
+ 23519 112
+ 7257 23638
* 23639 3062
= 23640 1
+ 64 15870
+ 23642 23515
+ 7257 7254
+ 23644 1
+ 7257 15939
= 23645 23646
spec 17483 15870 17484
spec 23647 23515 23648
* 64 4681
* 23635 4681
+ 23650 23651
* 7257 3062
* 23638 3062
+ 23653 23654
= 23655 1
+ 23642 23651
+ 23644 23654
= 23658 23645
= 23654 1
+ 23499 23502
+ 23661 8695
+ 23519 23522
+ 23663 1
+ 23519 23553
= 23664 23665
spec 23610 23502 23611
spec 23666 8695 23667
* 23499 4681
+ 23669 8703
* 23519 3062
+ 23671 8704
= 23672 1
+ 23661 8703
+ 23663 8704
= 23675 23664
refl 23674
law 23677
subst 23676 8703 8695 8722 23678
= 23672 9478
= 23671 1
* 23499 51
* 23499 112
+ 23682 23683
* 23519 51
* 23519 127
+ 23685 23686
= 23687 1
+ 23499 23683
+ 23519 23686
= 23690 23546
= 23686 1
* 7259 112
* 1 23693
* 8709 127
* 5 23695
= 23696 59
* 112 3920
= 10129 23698
spec 7289 112 7290
spec 23699 112 23700
refl 23694
law 23702
subst 23697 23693 23501 23701 23703
* 23519 1
* 5 10129
= 23705 23706
spec 85 7259 7933
spec 23707 112 23708
subst 23692 23694 23502 23704 23709
refl 23689
law 23711
subst 23691 23683 23502 23710 23712
+ 1 23686
= 23687 23714
spec 53 23499 3093
refl 23684
law 23717
subst 23715 23682 23499 23716 23718
subst 23688 23689 23661 23713 23719
* 23519 302
+ 23685 23705
= 23721 23722
* 23605 8
* 23605 5
* 23605 1
+ 23725 23726
= 23724 23727
all 23728
spec 74 23499 3093
spec 23729 51 23730
spec 23723 112 23731
subst 23681 23684 23661 23720 23732
refl 23670
law 23734
subst 23680 23669 23661 23733 23735
subst 23673 23674 23662 23679 23736
* 23638 1
+ 23705 324
= 23738 23739
* 23606 1
+ 23726 59
= 23741 23742
all 23743
spec 80 23499 3093
spec 23744 17 23745
spec 23740 4681 23746
subst 23660 23670 23662 23737 23747
subst 23660 23662 23515 23668 23748
refl 23657
law 23750
subst 23659 23651 23515 23749 23751
+ 1 23654
= 23655 23753
= 23653 1
* 64 51
+ 23756 16535
* 7257 51
+ 23758 7258
= 23759 1
+ 64 16535
+ 7257 7258
= 23762 16604
refl 23761
law 23764
subst 23763 16535 15870 16579 23765
+ 1 7258
= 23759 23767
spec 53 64 3093
refl 23757
law 23770
subst 23768 23756 64 23769 23771
subst 23760 23761 23642 23766 23772
* 7257 302
+ 23758 16575
= 23774 23775
spec 17444 51 17445
spec 23776 112 23777
subst 23755 23757 23642 23773 23778
refl 23652
law 23780
subst 23754 23650 23642 23779 23781
subst 23656 23657 23643 23752 23782
* 23639 1
+ 16575 23738
= 23784 23785
spec 16591 23635 16592
spec 23786 4681 23787
subst 23641 23652 23643 23783 23788
subst 23641 23643 23517 23649 23789
* 23636 369
* 23639 632
= 23792 23784
refl 23791
law 23794
subst 23793 369 4681 5052 23795
= 23510 9040
= 23509 1
+ 64 23499
+ 23799 17
+ 7257 23519
+ 23801 1
+ 7257 23546
= 23802 23803
spec 17483 23499 17484
spec 23804 17 23805
= 23509 3563
= 23508 1
* 1 23556
* 5 25
+ 7257 59
= 23810 23811
spec 73 5 7986
spec 23812 7259 23813
= 23508 59
= 23495 1
= 23495 42
refl 516
law 23818
subst 23817 419 7259 8771 23819
subst 23816 16587 23556 23570 23820
refl 519
law 23822
subst 23815 516 23556 23821 23823
subst 23808 23809 23799 23814 23824
refl 520
law 23826
subst 23807 519 23799 23825 23827
subst 23798 23800 23636 23806 23828
refl 521
law 23830
subst 23797 520 23636 23829 23831
subst 23634 23791 23637 23796 23832
subst 23634 23637 23517 23790 23833
refl 522
law 23835
subst 23633 521 23517 23834 23836
subst 23513 23518 23507 23632 23837
subst 23512 522 23507 23838 23836
+ 23502 23556
+ 23499 23840
+ 15870 23841
+ 64 23842
+ 17 23843
+ 17 8709
+ 23522 23845
+ 23519 23846
+ 7254 23847
+ 7257 23848
+ 112 23849
= 23850 1
+ 17 23842
+ 64 23852
+ 112 23848
+ 7257 23854
= 23855 16604
= 23854 1
+ 17 23841
+ 15870 23858
+ 112 23847
+ 7254 23860
= 23861 15939
= 23860 1
+ 17 23840
+ 23499 23864
+ 112 23846
+ 23519 23866
= 23867 23546
= 23866 1
+ 23502 23557
+ 112 23845
+ 23522 23871
= 23872 23553
refl 23870
law 23874
subst 23873 23557 23503 23562 23875
+ 112 23553
+ 23522 113
= 23877 23878
spec 8752 23502 8753
spec 23879 23556 23880
subst 23869 23870 23504 23876 23881
refl 23865
law 23883
subst 23868 23864 23504 23882 23884
+ 112 23546
+ 23519 113
= 23886 23887
spec 8752 23499 8753
spec 23888 23840 23889
subst 23863 23865 23505 23885 23890
refl 23859
law 23892
subst 23862 23858 23505 23891 23893
+ 112 15939
+ 7254 113
= 23895 23896
spec 8752 15870 8753
spec 23897 23841 23898
subst 23857 23859 23506 23894 23899
refl 23853
law 23901
subst 23856 23852 23506 23900 23902
+ 112 16604
+ 7257 113
= 23904 23905
spec 8752 64 8753
spec 23906 23842 23907
subst 23851 23853 23507 23903 23908
= 23497 113
= 23496 1
+ 1 7274
+ 51 23912
* 23913 23556
+ 5 6686
+ 51 23915
* 23916 23845
= 23917 1
+ 15870 23661
+ 64 23919
+ 23556 23920
+ 7254 23663
+ 7257 23922
+ 23845 23923
= 23924 1
+ 23502 7259
+ 23499 23926
+ 15870 23927
+ 64 23928
+ 5 23929
+ 23522 8709
+ 23519 23931
+ 7254 23932
+ 7257 23933
+ 17 23934
= 23935 1
+ 5 23928
+ 64 23937
+ 17 23933
+ 7257 23939
= 23940 16604
= 23939 1
+ 5 23927
+ 15870 23943
+ 17 23932
+ 7254 23945
= 23946 15939
= 23945 1
+ 5 23926
+ 23499 23949
+ 17 23931
+ 23519 23951
= 23952 23546
+ 17 23553
+ 23522 25
= 23954 23955
spec 23155 23502 23156
spec 23956 7259 23957
refl 23950
law 23959
subst 23953 23949 23840 23958 23960
+ 17 23546
+ 23519 25
= 23962 23963
spec 23155 23499 23156
spec 23964 23926 23965
subst 23948 23950 23841 23961 23966
refl 23944
law 23968
subst 23947 23943 23841 23967 23969
+ 17 15939
+ 7254 25
= 23971 23972
spec 23155 15870 23156
spec 23973 23927 23974
subst 23942 23944 23842 23970 23975
refl 23938
law 23977
subst 23941 23937 23842 23976 23978
+ 17 16604
+ 7257 25
= 23980 23981
spec 23155 64 23156
spec 23982 23928 23983
subst 23936 23938 23843 23979 23984
+ 7259 23920
+ 5 23986
+ 8709 23923
+ 17 23988
= 23989 25
= 23988 1
+ 7259 23919
+ 64 23992
+ 8709 23922
+ 7257 23994
= 23995 16604
= 23994 1
+ 7259 23661
+ 15870 23998
+ 8709 23663
+ 7254 24000
= 24001 15939
= 24000 1
+ 7259 23502
+ 23499 24004
+ 8709 23522
+ 23519 24006
= 24007 23546
spec 23568 23502 23569
refl 24005
law 24010
subst 24008 24004 23926 24009 24011
+ 8709 23546
+ 23519 23567
= 24013 24014
+ 15881 8
+ 15881 1
+ 5 24017
= 24016 24018
all 24019
spec 34 7259 3093
spec 24020 23499 24021
spec 24015 23502 24022
subst 24003 24005 23927 24012 24023
refl 23999
law 24025
subst 24002 23998 23927 24024 24026
+ 8709 15939
+ 7254 23567
= 24028 24029
spec 24020 15870 24021
spec 24030 23661 24031
subst 23997 23999 23928 24027 24032
refl 23993
law 24034
subst 23996 23992 23928 24033 24035
+ 8709 16604
+ 7257 23567
= 24037 24038
spec 24020 64 24021
spec 24039 23919 24040
subst 23991 23993 23929 24036 24041
refl 23987
law 24043
subst 23990 23986 23929 24042 24044
+ 23845 1
+ 17 23567
= 24046 24047
spec 9463 7259 9464
spec 24048 23920 24049
subst 23925 23987 23930 24045 24050
subst 23925 23930 23843 23985 24051
* 51 23556
* 23912 23556
+ 24053 24054
* 51 23845
* 23915 23845
+ 24056 24057
= 24058 1
+ 23556 24054
+ 23845 24057
= 24061 24046
= 24057 1
+ 15870 23502
+ 23799 24064
+ 7254 23522
+ 23801 24066
= 24067 1
+ 23499 24064
+ 64 24069
+ 23519 24066
+ 7257 24071
= 24072 16604
+ 23519 15939
+ 7254 23546
= 24074 24075
+ 23605 1
+ 5 24077
= 23608 24078
all 24079
spec 34 23499 3093
spec 24080 15870 24081
spec 24076 23502 24082
refl 24070
law 24084
subst 24073 24069 23919 24083 24085
spec 23804 24064 23805
subst 24068 24070 23920 24086 24087
* 7274 23556
+ 23809 24089
* 5 23845
* 6686 23845
+ 24091 24092
= 24093 1
+ 23799 24089
+ 23801 24092
= 24096 23802
= 24092 1
* 7274 5
* 7274 7259
+ 24099 24100
* 6686 8709
+ 7312 24102
= 24103 1
+ 15870 24100
+ 7254 24102
= 24106 15939
= 24102 1
* 112 7259
* 1 24109
* 127 8709
* 5 24111
= 24112 59
= 24111 1
* 419 112
* 5826 127
= 24116 8768
refl 24115
law 24118
subst 24117 419 7259 8771 24119
= 1 24116
* 5826 1
* 127 324
= 24122 24123
spec 16358 17 16359
spec 24124 112 24125
subst 24121 24115 24109 24126 24119
subst 24114 24115 23693 24120 24127
subst 24114 23693 23501 23701 24128
refl 24110
law 24130
subst 24113 24109 23501 24129 24131
* 6686 1
* 5 3920
= 24133 24134
spec 85 112 7933
spec 24135 7259 24136
subst 24108 24110 23502 24132 24137
refl 24105
law 24139
subst 24107 24100 23502 24138 24140
+ 1 24102
= 24103 24142
= 7312 1
* 1 148
= 7302 59
spec 8769 5 8770
refl 24145
law 24148
subst 24146 148 7924 24147 24149
spec 24135 5 24136
subst 24144 24145 15870 24150 24151
refl 24101
law 24153
subst 24143 24099 15870 24152 24154
subst 24104 24105 24064 24141 24155
* 6686 25
+ 7312 24133
= 24157 24158
* 6691 8
* 6691 5
+ 24161 7313
= 24160 24162
all 24163
spec 74 7274 3093
spec 24164 5 24165
spec 24159 7259 24166
subst 24098 24101 24064 24156 24167
refl 24095
law 24169
subst 24097 24089 24064 24168 24170
+ 1 24092
= 24093 24172
refl 24090
law 24174
subst 24173 23809 23799 23814 24175
subst 24094 24095 24065 24171 24176
* 23915 1
+ 59 24133
= 24178 24179
spec 79 7274 8778
spec 24180 23556 24181
subst 24063 24090 24065 24177 24182
subst 24063 24065 23920 24088 24183
refl 24060
law 24185
subst 24062 24054 23920 24184 24186
+ 1 24057
= 24058 24188
= 24056 1
* 51 7259
+ 233 24191
* 51 8709
+ 8057 24193
= 24194 1
+ 5 24191
+ 17 24193
= 24197 25
spec 56 7259 3093
refl 24196
law 24200
subst 24198 24191 7259 24199 24201
+ 1 24193
= 24194 24203
refl 24192
law 24205
subst 24204 233 5 16659 24206
subst 24195 24196 23556 24202 24207
* 51 25
+ 8057 55
= 24209 24210
spec 16514 5 16515
spec 24211 7259 24212
subst 24190 24192 23556 24208 24213
refl 24055
law 24215
subst 24189 24053 23556 24214 24216
subst 24059 24060 23921 24187 24217
* 23916 1
+ 55 24178
= 24219 24220
spec 8084 23912 8085
spec 24221 23556 24222
subst 23918 24055 23921 24218 24223
subst 23918 23921 23843 24052 24224
* 23913 516
* 23916 23495
= 24227 24219
refl 24226
law 24229
subst 24228 516 23556 23821 24230
* 1 23495
= 23496 24232
= 737 1
+ 23912 51
+ 23915 51
= 24236 1
+ 51 7274
+ 1 24238
spec 8806 7274 8808
+ 7274 51
+ 1 24241
+ 6686 51
+ 5 24243
= 24244 8
+ 6686 1
+ 1 6686
= 24246 24247
spec 15 7274 3093
spec 24248 51 24249
refl 24242
law 24251
subst 24245 24241 24238 24250 24252
+ 23915 1
+ 5 24246
= 24254 24255
spec 22 7274 8818
spec 24256 51 24257
subst 24237 24242 24239 24253 24258
subst 24237 24239 23913 24240 24259
s 23912
= 1 24236
+ 23912 0
s 24263
+ 23915 0
s 24265
= 24266 193
add0 23912
law 24268
refl 24264
law 24270
subst 24267 24263 23912 24269 24271
addS 23912 0
law 24273
subst 24237 24264 24261 24272 24274
refl 24235
law 24276
subst 24262 24235 24261 24275 24277
= 737 193
= 639 1
* 4681 1
* 3062 5
= 24282 1
+ 55 324
+ 233 7285
= 24285 1
+ 1 324
+ 5 7285
= 24288 8
spec 8769 1 8770
refl 24287
law 24291
subst 24289 324 7274 24290 24292
+ 1 7285
= 24285 24294
refl 24284
law 24296
subst 24295 55 1 17029 24297
subst 24286 24287 23912 24293 24298
* 3062 1
+ 55 3920
= 24300 24301
spec 8084 112 8085
spec 24302 1 24303
subst 24283 24284 23912 24299 24304
= 639 64
refl 374
law 24307
subst 24306 369 4681 5052 24308
subst 24280 24281 23912 24305 24309
refl 515
law 24311
subst 24279 374 23912 24310 24312
subst 24234 24261 24235 24278 24313
subst 24234 24235 23913 24260 24314
refl 517
law 24316
subst 24233 515 23913 24315 24317
subst 23911 24226 23914 24231 24318
subst 23911 23914 23843 24225 24319
refl 518
law 24321
subst 23910 517 23843 24320 24322
subst 23498 23844 23507 23909 24323
subst 23498 23507 522 23839 24324
gen 24325
gen 24326
gen 24327
gen 24328
mp 527 23494 24329
intro 24330
imp 494 22343
all 24332
imp 24333 89
all 24334
imp 24335 89
imp 204 24336
all 24337
spec 24337 1 3093
spec 92 1 3093
mp 92 24339 24340
intro 24341
imp 373 22343
all 24343
imp 24344 89
all 24345
imp 24346 89
imp 450 24347
imp 24337 24348
all 24349
imp 1240 505
all 24351
imp 24352 89
all 24353
imp 24354 89
imp 97 24355
ind 24337
* 6 112
s 24358
* 24359 1
* 253 0
s 24361
= 24360 24362
imp 24363 89
all 24364
imp 24365 89
imp 1240 24366
all 24367
spec 24353 0 3093
spec 181 1 3093
imp 97 186
imp 251 24371
all 19279
spec 125 193 3093
spec 24373 0 24374
spec 24372 1 24375
mp 1240 24376 3093
mp 97 24377 12725
mp 180 24370 24378
intro 24379
dne 24380
intro 24381
gen 24382
mp 24368 24369 24383
intro 24384
intro 24385
mp 24356 24357 24386
spec 21593 5 21594
mp 102 24388 21596
mp 450 24389 3093
mp 204 3093 24390
* 21093 17
s 24392
= 22353 24393
imp 24394 89
all 24395
imp 24396 89
imp 13826 24397
all 24398
imp 24399 89
all 24400
imp 24401 89
* 455 5
= 24403 22540
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
* 585 5
= 24410 22551
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
imp 2586 24417
imp 13649 24418
imp 21091 24419
imp 21084 24420
imp 8680 21141
imp 315 24422
all 24423
* 756 5
s 22576
= 24425 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 450 24433
imp 5075 24434
imp 24424 24435
imp 21137 24436
all 24437
= 302 590
imp 24439 89
all 24440
imp 24441 89
= 59 761
imp 24443 89
all 24444
imp 24445 89
imp 434 24446
imp 315 24447
all 24448
* 789 5
* 20403 1
s 24451
= 24450 24452
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
imp 450 24459
imp 446 24460
imp 24449 24461
imp 24442 24462
all 24463
all 24464
spec 471 112 3093
spec 24465 17 24466
spec 24438 17 24467
spec 24421 5 24468
mp 430 24469 3093
mp 442 24470 3093
spec 92 17 3093
mp 13593 24471 24472
mp 811 24473 3093
= 7 634
imp 24475 89
all 24476
imp 24477 89
* 22680 17
s 24479
= 22708 24480
imp 24481 89
all 24482
imp 24483 89
imp 24478 24484
all 24485
imp 24486 89
all 24487
imp 24488 89
= 7 844
imp 24490 89
all 24491
imp 24492 89
* 21346 1
* 21377 17
s 24495
= 24494 24496
imp 24497 89
all 24498
imp 24499 89
imp 24493 24500
all 24501
imp 24502 89
all 24503
imp 24504 89
* 127 24480
+ 24506 17
* 22680 24507
s 24508
= 22708 24509
imp 24510 89
all 24511
imp 24512 89
imp 24478 24513
all 24514
* 17 22540
+ 24516 1
spec 24503 24517 3093
* 789 1
= 24519 5
imp 24520 89
all 24521
imp 24522 89
s 22780
* 22402 24524
* 112 24524
+ 24526 5
* 21093 24527
s 24528
= 1 24509
* 22680 1
s 24531
* 127 24532
+ 24533 1
* 22680 24534
s 24535
* 22682 24532
= 24536 24537
* 21377 1
s 24539
* 5 24540
+ 24541 1
* 21377 24542
s 24543
* 21377 5
s 24545
* 24546 24540
= 24544 24547
all 24548
spec 482 21093 3093
spec 24549 112 24550
spec 24538 5 24551
refl 24529
law 24553
subst 24530 24529 24525 24552 24554
imp 6694 89
* 22682 24480
= 22708 24557
imp 24558 89
all 24559
imp 24560 89
* 21377 435
s 24562
= 24519 24563
imp 24564 89
all 24565
imp 24566 89
* 24563 5
= 24519 24568
imp 24569 89
all 24570
imp 24571 89
imp 24567 24572
= 22632 17
imp 24574 89
all 24575
imp 24576 89
= 22632 69
imp 24578 89
all 24579
imp 24580 89
imp 24577 24581
all 24582
* 193 583
s 24584
spec 335 24585 3093
spec 24583 22402 24586
spec 24573 24524 24587
= 24494 24563
imp 24589 89
all 24590
imp 24591 89
imp 2774 24592
spec 24593 1 3093
spec 209 127 22294
spec 338 1 3093
spec 337 127 24596
mp 24478 24597 3093
mp 6441 24595 24598
mp 24556 24599 3093
mp 2146 24594 24600
mp 22712 24588 24601
mp 24561 3093 24602
intro 24603
* 21377 112
s 24605
* 24563 24606
= 24494 24607
imp 24608 89
all 24609
imp 24610 89
subst 5916 1 127 3093 6027
* 844 761
s 24613
* 24614 1
= 24615 5
imp 24616 89
all 24617
imp 24618 89
* 24524 22402
= 1 24557
* 22682 1
* 1 22682
= 24622 24623
spec 66 22402 3093
spec 24624 24524 24625
refl 24525
law 24627
subst 24621 24525 24620 24626 24628
* 20373 1
= 24630 24480
imp 24631 89
all 24632
imp 24633 89
= 24615 24606
imp 24635 89
all 24636
imp 24637 89
* 24606 5
= 24615 24639
imp 24640 89
all 24641
imp 24642 89
imp 24638 24643
* 948 794
s 24645
* 24646 1
= 24647 17
imp 24648 89
all 24649
imp 24650 89
= 24647 69
imp 24652 89
all 24653
imp 24654 89
imp 24651 24655
all 24656
spec 335 20344 3093
spec 24657 24524 24658
spec 24644 22402 24659
* 20344 17
= 24661 24524
spec 24632 17 3093
mp 24662 24663 3093
intro 24664
mp 24634 24660 24665
subst 24619 24620 24525 24629 24666
subst 24611 127 1 24612 24667
mp 24561 3093 24668
intro 24669
mp 24556 24604 24670
intro 24671
dne 24672
subst 24523 24525 24529 24555 24673
intro 24674
gen 24675
mp 24515 24518 24676
intro 24677
mp 24505 3093 24678
intro 24679
gen 24680
mp 24406 3093 24681
intro 24682
dne 24683
mp 24489 3093 24684
intro 24685
gen 24686
mp 24409 24474 24687
intro 24688
dne 24689
mp 24402 3093 24690
intro 24691
gen 24692
mp 24335 24391 24693
intro 24694
dne 24695
intro 24696
intro 24697
gen 24698
mp 24350 24387 24699
mp 24338 24342 24700
intro 24701
intro 24702
gen 24703
gen 24704
mp 514 24331 24705
intro 24706
s 148
* 17 24708
+ 24709 5
* 112 24710
s 24711
= 24712 1
* 17 17
* 5 24714
* 1 24715
+ 7906 7257
+ 24716 24717
+ 51 24718
s 419
* 24720 24708
= 1 24721
= 24721 1
+ 51 7257
+ 51 7906
* 24724 24725
+ 51 7259
+ 51 7924
* 24727 24728
= 24729 1
+ 24716 7257
+ 24725 24731
* 5 23501
+ 24733 7259
+ 24728 24734
= 24735 1
+ 7906 24731
+ 51 24737
+ 7924 24734
+ 51 24739
= 24740 302
+ 24733 1
+ 7924 24742
+ 24733 7926
= 24743 24744
+ 7253 8
+ 5 9458
= 24746 24747
all 24748
spec 34 7906 3093
spec 24749 24716 24750
spec 24745 7257 24751
refl 24738
law 24753
subst 24741 24737 24718 24752 24754
+ 24728 1
+ 51 7926
= 24756 24757
spec 5028 7906 5029
spec 24758 24731 24759
subst 24736 24738 24719 24755 24760
* 51 24725
* 7257 24725
+ 24762 24763
* 51 24728
* 7259 24728
+ 24765 24766
= 24767 1
+ 24725 24763
+ 24728 24766
= 24770 24756
= 24766 1
+ 7257 24716
+ 1 7259
= 10151 24774
spec 15 7257 3093
spec 24775 24716 24776
* 7257 7906
+ 23758 24778
* 7259 51
* 7259 7924
+ 24780 24781
= 24782 1
+ 7257 24778
+ 7259 24781
= 24785 10151
= 24781 1
* 1 24714
* 5 24788
* 5 23500
* 17 24790
= 24791 1
* 64 24714
spec 16577 24714 16578
* 59 24714
* 69 23500
* 1 23500
= 24796 24797
refl 24795
law 24799
subst 24798 59 64 16614 24800
= 1 24796
spec 84 24714 16619
subst 24802 24795 24789 24803 24800
subst 24792 24795 24793 24801 24804
subst 24792 24793 24716 24794 24805
* 17 7906
* 5 24807
* 112 7924
* 17 24809
= 24810 70
= 24809 1
* 7906 17
spec 7932 17 7934
* 70 17
* 148 112
= 24816 7274
refl 24815
law 24818
subst 24817 70 7906 7940 24819
= 1 24816
spec 7265 17 7945
subst 24821 24815 24807 24822 24819
subst 24812 24815 24813 24820 24823
subst 24812 24813 24788 24814 24824
refl 24808
law 24826
subst 24811 24807 24788 24825 24827
spec 7262 7906 7268
subst 24787 24808 24789 24828 24829
subst 24787 24789 24716 24806 24830
refl 24784
law 24832
subst 24786 24778 24716 24831 24833
+ 1 24781
= 24782 24835
spec 53 7257 3093
refl 24779
law 24838
subst 24836 23758 7257 24837 24839
subst 24783 24784 24773 24834 24840
* 7259 302
+ 24780 7260
= 24842 24843
* 8709 8
* 8709 5
+ 24846 10129
= 24845 24847
all 24848
spec 74 7257 3093
spec 24849 51 24850
spec 24844 7906 24851
subst 24772 24779 24773 24841 24852
subst 24772 24773 24731 24777 24853
refl 24769
law 24855
subst 24771 24763 24731 24854 24856
+ 1 24766
= 24767 24858
= 24765 1
* 51 51
* 51 7906
+ 24861 24862
* 51 7924
+ 24861 24864
= 24865 1
+ 51 24862
+ 51 24864
= 24868 302
spec 56 7906 3093
refl 24867
law 24871
subst 24869 24862 7906 24870 24872
+ 1 24864
= 24865 24874
spec 56 51 3093
refl 24863
law 24877
subst 24875 24861 51 24876 24878
subst 24866 24867 24725 24873 24879
* 51 302
+ 24861 55
= 24881 24882
spec 16514 51 16515
spec 24883 7906 24884
subst 24860 24863 24725 24880 24885
refl 24764
law 24887
subst 24859 24762 24725 24886 24888
subst 24768 24769 24732 24857 24889
* 24727 1
+ 55 7260
= 24891 24892
spec 8084 7257 8085
spec 24893 24725 24894
subst 24730 24764 24732 24890 24895
subst 24730 24732 24719 24761 24896
* 24724 473
* 24727 24708
= 24899 24891
= 24708 1
+ 7906 51
+ 1 7924
= 7926 24903
spec 15 7906 3093
spec 24904 51 24905
s 7906
+ 7924 51
= 1 24908
= 24908 1
+ 7906 0
s 24911
+ 7924 0
s 24913
= 24914 193
add0 7906
law 24916
refl 24912
law 24918
subst 24915 24911 7906 24917 24919
addS 7906 0
law 24921
subst 24910 24912 24907 24920 24922
refl 24902
law 24924
subst 24909 24902 24907 24923 24925
= 24708 193
refl 473
law 24928
subst 24927 70 7906 7940 24929
subst 24901 24907 24902 24926 24930
subst 24901 24902 24725 24906 24931
refl 24898
law 24933
subst 24900 473 24725 24932 24934
* 1 24708
= 24721 24936
= 24720 1
+ 7257 51
spec 24775 51 24776
s 7257
+ 7259 51
= 1 24942
= 24942 1
+ 7257 0
s 24945
+ 7259 0
s 24947
= 24948 193
add0 7257
law 24950
refl 24946
law 24952
subst 24949 24945 7257 24951 24953
addS 7257 0
law 24955
subst 24944 24946 24941 24954 24956
refl 24939
law 24958
subst 24943 24939 24941 24957 24959
= 24720 193
refl 478
law 24962
subst 24961 69 7257 7277 24963
subst 24938 24941 24939 24960 24964
subst 24938 24939 24724 24940 24965
refl 479
law 24967
subst 24937 478 24724 24966 24968
subst 24723 24898 24726 24935 24969
subst 24723 24726 24719 24897 24970
subst 24722 479 24719 24971 24968
+ 24718 51
+ 7924 7259
+ 24733 24974
+ 24975 51
= 24976 1
+ 51 24717
+ 24716 24978
+ 24733 302
+ 51 24742
= 24980 24981
* 17 23521
+ 24983 8
+ 24983 1
+ 5 24985
= 24984 24986
all 24987
spec 34 24716 3093
spec 24988 51 24989
spec 24982 24717 24990
+ 24717 51
+ 24716 24992
+ 24974 51
+ 24733 24994
= 24995 24742
= 24994 1
+ 7906 24724
+ 7924 302
= 24999 24757
spec 24749 51 24750
spec 25000 7257 25001
+ 7906 24939
+ 7924 24942
= 25004 7926
refl 25003
law 25006
subst 25005 24939 24724 24940 25007
+ 24974 1
+ 7924 10151
= 25009 25010
+ 7253 5
+ 25012 1
= 25013 24746
all 25014
spec 23 7906 3093
spec 25015 7257 25016
spec 25011 51 25017
subst 24997 25003 24998 25008 25018
subst 24997 24998 24978 25002 25019
refl 24993
law 25021
subst 24996 24992 24978 25020 25022
+ 24975 1
+ 24733 25009
= 25024 25025
+ 24983 5
+ 25027 1
= 25028 24984
all 25029
spec 23 24716 3093
spec 25030 24717 25031
spec 25026 51 25032
subst 24977 24993 24979 25023 25033
subst 24977 24979 24719 24991 25034
s 24718
= 1 24976
+ 24718 0
s 25038
+ 24975 0
s 25040
= 25041 193
add0 24718
law 25043
refl 25039
law 25045
subst 25042 25038 24718 25044 25046
addS 24718 0
law 25048
subst 24977 25039 25036 25047 25049
refl 24973
law 25051
subst 25037 24973 25036 25050 25052
= 24712 193
= 24711 1
* 1 7257
+ 25056 5
+ 1 25057
* 17 25058
* 5 7259
+ 25060 17
+ 5 25061
* 112 25062
= 25063 1
* 17 25057
+ 70 25065
* 112 25061
+ 148 25067
= 25068 1
+ 7906 25065
+ 7924 25067
= 25071 7926
= 25067 1
* 17 25056
+ 25074 69
* 112 25060
+ 25076 419
= 25077 1
+ 24716 69
+ 24733 419
= 25080 24742
refl 25079
law 25082
subst 25081 69 7257 7277 25083
+ 1 419
= 25077 25085
= 25076 1
* 17 7257
* 1 25088
* 5 24109
= 25090 59
= 24109 1
* 7257 17
spec 7262 17 7268
* 69 17
= 24115 7274
refl 25095
law 25097
subst 25096 69 7257 7277 25098
= 1 24115
spec 7284 17 7291
subst 25100 25095 25088 25101 25098
subst 25092 25095 25093 25099 25102
subst 25092 25093 24715 25094 25103
refl 25089
law 25105
subst 25091 25088 24715 25104 25106
* 7906 7257
spec 7932 7257 7934
* 70 7257
* 148 7259
= 25111 23499
refl 25110
law 25113
subst 25112 70 7906 7940 25114
= 1 25111
spec 7265 7257 7945
subst 25116 25110 25074 25117 25114
subst 25087 25110 25108 25115 25118
subst 25087 25108 25089 25109 25119
subst 25087 25089 24716 25107 25120
refl 25075
law 25122
subst 25086 25074 24716 25121 25123
subst 25078 25079 24731 25084 25124
+ 25060 1
* 112 25126
+ 25076 324
= 25127 25128
spec 7965 25056 7966
spec 25129 5 25130
subst 25073 25075 24731 25125 25131
refl 25070
law 25133
subst 25072 25065 24731 25132 25134
+ 1 25067
= 25068 25136
refl 25066
law 25138
subst 25137 70 7906 7940 25139
subst 25069 25070 24737 25135 25140
spec 7961 25057 7967
subst 25064 25066 24737 25141 25142
subst 25064 24737 24718 24752 25143
= 24711 324
= 24710 1
+ 25057 1
+ 25061 5
= 25148 1
+ 25056 13
+ 25060 8
+ 5 25126
= 25151 25152
* 17 8709
+ 25154 8
+ 25154 1
+ 5 25156
= 25155 25157
all 25158
spec 34 25056 3093
spec 25159 1 25160
spec 25153 5 25161
+ 25056 8
+ 25060 18
= 25164 25126
refl 25163
law 25166
subst 25165 8 13 23113 25167
+ 25061 1
+ 25060 25
= 25169 25170
+ 25154 5
+ 25172 1
= 25173 25155
all 25174
spec 23 25056 3093
spec 25175 5 25176
spec 25171 1 25177
subst 25149 25163 25150 25168 25178
subst 25149 25150 25058 25162 25179
= 24710 13
= 24709 1
* 5 24725
* 17 24728
= 25184 1
+ 5 25056
spec 22316 25056 22317
* 5 7906
+ 7975 25188
* 17 7924
+ 8706 25190
= 25191 1
+ 5 25188
+ 17 25190
= 25194 25
= 25190 1
* 64 17
spec 16577 17 16578
* 59 17
* 69 112
= 25200 7274
refl 25199
law 25202
subst 25201 59 64 16614 25203
= 1 25200
spec 84 17 16619
subst 25205 25199 25188 25206 25203
subst 25196 25199 25197 25204 25207
subst 25196 25197 25056 25198 25208
refl 25193
law 25210
subst 25195 25188 25056 25209 25211
+ 1 25190
= 25191 25213
refl 25189
law 25215
subst 25214 7975 5 9485 25216
subst 25192 25193 25186 25212 25217
spec 9491 7906 9494
subst 25185 25189 25186 25218 25219
subst 25185 25186 25057 25187 25220
= 24709 70
refl 474
law 25223
subst 25222 473 24725 24932 25224
subst 25182 25183 25057 25221 25225
refl 475
law 25227
subst 25181 474 25057 25226 25228
subst 25146 25147 25058 25180 25229
refl 476
law 25231
subst 25145 475 25058 25230 25232
subst 25055 25059 24718 25144 25233
refl 477
law 25235
subst 25054 476 24718 25234 25236
subst 24713 25036 24973 25053 25237
subst 24713 24973 24719 25035 25238
subst 24713 24719 479 24972 25239
gen 25240
gen 25241
gen 25242
mp 483 24707 25243
intro 25244
* 19738 5
* 20344 1
s 25247
= 25246 25248
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
all 25253
imp 25254 89
= 58 435
imp 25256 89
all 25257
spec 21090 193 3093
spec 306 1 3093
mp 306 25259 25260
imp 706 186
imp 6302 25262
spec 24373 17 24374
spec 25263 112 25264
+ 193 5
= 25266 17
spec 492 5 3093
+ 6 17
= 25269 1
+ 51 13
+ 168 5
= 1 25272
= 25272 1
+ 3560 5
= 25275 1
+ 51 18
= 25277 302
refl 5026
law 25279
subst 25278 8 13 23113 25280
+ 3560 1
+ 51 25
= 25282 25283
spec 5028 5 5029
spec 25284 1 25285
subst 25276 5026 25271 25281 25286
= 25272 13
= 168 1
+ 5 51
spec 22316 51 22317
= 1 3558
= 3558 1
s 13990
= 3572 193
refl 25294
law 25296
subst 25295 13990 5 14198 25297
addS 5 0
law 25299
subst 25293 25294 6 25298 25300
refl 25290
law 25302
subst 25292 25290 6 25301 25303
subst 25289 25290 5024 25291 25304
refl 7
law 25306
subst 25288 6 5024 25305 25307
subst 25274 5025 25271 25287 25308
subst 25273 7 25271 25309 25307
+ 302 5
spec 5028 1 5029
spec 5027 5 25312
= 25269 42
= 6 1
+ 1 51
spec 15 1 3093
spec 14 51 25317
= 1 25290
= 25290 1
s 19319
= 25294 193
refl 25321
law 25323
subst 25322 19319 1 19333 25324
addS 1 0
law 25326
subst 25320 25321 193 25325 25327
refl 25316
law 25329
subst 25319 25316 193 25328 25330
subst 25315 25316 302 25318 25331
refl 25266
law 25333
subst 25314 193 302 25332 25334
subst 25270 25311 25271 25313 25335
subst 25270 25271 7 25310 25336
subst 25270 7 17 3093 25337
mp 25267 25268 25338
intro 25339
mp 494 25265 25340
mp 1780 25341 3093
mp 2586 25261 25342
* 21236 5
s 24630
= 25344 25345
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
* 19738 1
* 19737 19737
* 19737 25354
s 25355
= 25353 25356
imp 25357 89
all 25358
= 302 19737
imp 25360 89
all 25361
imp 25362 89
spec 417 451 3093
spec 14577 435 14578
mp 14567 25365 14580
mp 21137 25366 3093
mp 25363 25364 25367
* 634 761
s 25369
* 25370 5
s 24615
= 25371 25372
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
* 632 21235
* 8660 25380
+ 25381 5
* 21236 25382
= 25383 25345
imp 25384 89
all 25385
imp 25386 89
* 369 19737
* 2320 25388
+ 25389 1
spec 25377 25390 3093
* 19738 25390
* 20344 25389
s 25393
= 25392 25394
spec 25385 25389 3093
= 25383 1
* 19738 25389
+ 25398 25353
* 21236 25381
+ 25400 25344
= 25401 1
+ 25398 25356
* 21235 21235
* 21235 25404
s 25405
+ 25400 25406
= 25407 1
* 584 25389
s 25409
+ 25398 25410
* 20282 25381
s 25412
+ 25400 25413
= 25414 1
+ 19738 584
* 25416 25389
s 25417
+ 21236 20282
* 25419 25381
s 25420
* 1 25381
s 25422
= 25421 25423
= 1 20373
= 20373 1
+ 369 168
* 25427 583
s 25428
+ 632 369
* 25430 590
s 25431
= 25432 1
+ 19737 584
s 25434
= 1 25419
+ 21236 1
+ 21235 1
s 25438
= 25437 25439
spec 11 19737 3093
spec 25440 584 25441
refl 25416
law 25443
subst 25436 25416 25435 25442 25444
= 25432 193
* 25430 1
+ 642 374
= 25447 25448
+ 634 5
* 25450 1
+ 14705 59
= 25451 25452
all 25453
spec 80 369 3093
spec 25454 168 25455
spec 25449 583 25456
refl 25429
law 25458
subst 25446 25428 25434 25457 25459
subst 25433 25435 25416 25445 25460
s 7938
= 20373 25462
s 1465
= 1 25430
addS 369 17
law 25466
refl 25427
law 25468
subst 25465 25427 25464 25467 25469
= 634 193
subst 5017 1465 127 3093 5054
refl 632
law 25473
subst 25471 127 1465 25472 25474
subst 23083 25464 25427 25470 25475
refl 20344
law 25477
subst 25463 632 25427 25476 25478
subst 25426 25429 25416 25461 25479
subst 25425 20344 25416 25480 25478
refl 25418
law 25482
subst 25424 25416 20344 25481 25483
+ 25398 25409
s 25485
+ 25400 25412
s 25487
= 25488 193
= 1 25420
* 25419 1
* 21236 1
* 20282 1
+ 25492 25493
= 25491 25494
+ 25370 5
* 25496 1
* 25370 1
+ 25498 59
= 25497 25499
all 25500
spec 80 19738 3093
spec 25501 584 25502
spec 25495 25389 25503
refl 25417
law 25505
subst 25490 25417 25485 25504 25506
refl 25486
law 25508
subst 25489 25485 25417 25507 25509
addS 25398 25409
law 25511
subst 25415 25486 25418 25510 25512
subst 25415 25418 25394 25484 25513
+ 25400 193
= 25407 25515
= 1 25412
= 25412 1
* 168 2320
* 583 25388
* 25519 25520
* 590 25380
* 1 25522
= 25523 25405
* 369 8660
= 1 25525
= 25525 1
* 369 267
* 632 19502
= 25529 642
refl 25528
law 25531
subst 25530 267 583 3093 25532
+ 25060 7924
+ 7257 25534
+ 5 25535
= 1 25529
= 25529 1
+ 5 7257
* 4681 25539
* 3062 8695
= 25541 1
+ 25539 25534
+ 8695 1
+ 17 10151
= 25544 25545
spec 9463 7257 9464
spec 25546 25534 25547
* 51 25539
* 112 25539
+ 25549 25550
* 51 8695
* 127 8695
+ 25552 25553
= 25554 1
+ 25539 25550
+ 8695 25553
= 25557 25544
= 25553 1
+ 7924 25060
= 9458 9483
spec 15 7924 3093
spec 25561 25060 25562
* 112 7257
+ 148 25564
* 127 7259
+ 146 25566
= 25567 1
+ 7924 25564
+ 7253 25566
= 25570 9458
= 25566 1
* 5 419
* 17 5826
= 25574 70
refl 25573
law 25576
subst 25575 419 7259 8771 25577
* 7924 17
* 7253 1
* 17 3920
= 25580 25581
spec 7266 112 7267
spec 25582 17 25583
* 148 17
* 146 112
= 25586 7274
refl 25585
law 25588
subst 25587 148 7924 24147 25589
= 1 25586
* 146 1
* 127 70
= 25592 25593
spec 16358 5 16359
spec 25594 17 25595
subst 25591 25585 25564 25596 25589
subst 25572 25585 25579 25590 25597
subst 25572 25579 25573 25584 25598
subst 25572 25573 25060 25578 25599
refl 25569
law 25601
subst 25571 25564 25060 25600 25602
+ 1 25566
= 25567 25604
refl 25565
law 25606
subst 25605 148 7924 24147 25607
subst 25568 25569 25560 25603 25608
* 127 25
+ 146 3920
= 25610 25611
* 435 8
+ 9882 6690
= 25613 25614
all 25615
spec 74 112 3093
spec 25616 5 25617
spec 25612 7257 25618
subst 25559 25565 25560 25609 25619
subst 25559 25560 25534 25563 25620
refl 25556
law 25622
subst 25558 25550 25534 25621 25623
+ 1 25553
= 25554 25625
= 25552 1
* 51 7257
+ 233 25628
+ 8057 24191
= 25630 1
+ 5 25628
+ 17 24191
= 25633 25
spec 56 7257 3093
refl 25632
law 25636
subst 25634 25628 7257 25635 25637
+ 1 24191
= 25630 25639
refl 25629
law 25641
subst 25640 233 5 16659 25642
subst 25631 25632 25539 25638 25643
spec 24211 7257 24212
subst 25627 25629 25539 25644 25645
refl 25551
law 25647
subst 25626 25549 25539 25646 25648
subst 25555 25556 25543 25624 25649
spec 24302 25539 24303
subst 25542 25551 25543 25650 25651
subst 25542 25543 25536 25548 25652
* 4681 267
* 3062 19502
= 25655 24300
= 19502 1
* 3560 5
* 4681 17
= 25659 1
+ 233 69
+ 8057 419
= 25662 1
+ 5 69
+ 17 419
= 25665 25
refl 25664
law 25667
subst 25666 69 7257 7277 25668
= 25662 25085
refl 25661
law 25671
subst 25670 233 5 16659 25672
subst 25663 25664 25539 25669 25673
= 24281 24284
spec 8084 17 8085
spec 25675 5 25676
subst 25660 25661 25539 25674 25677
= 19502 7906
refl 267
law 25680
subst 25679 168 3560 3585 25681
subst 25657 25658 25539 25678 25682
refl 25654
law 25684
subst 25656 267 25539 25683 25685
* 1 19502
= 25529 25687
subst 25688 369 4681 5052 25532
subst 25538 25654 25540 25686 25689
subst 25538 25540 25536 25653 25690
subst 25537 25528 25536 25691 25532
* 3560 9454
* 4681 9456
= 25694 1
+ 7257 25060
+ 9454 25696
+ 7259 25154
+ 9456 25698
= 25699 1
+ 7924 25696
+ 5 25701
+ 7253 25698
+ 17 25703
= 25704 25
= 25703 1
+ 7257 25560
+ 7253 25154
+ 7259 25708
= 25709 10151
refl 25707
law 25711
subst 25710 25560 25534 25563 25712
+ 7253 10151
+ 7259 9458
= 25714 25715
+ 15871 8
+ 15871 1
+ 5 25718
= 25717 25719
all 25720
spec 34 7924 3093
spec 25721 7257 25722
spec 25716 25060 25723
subst 25706 25707 25535 25713 25724
refl 25702
law 25726
subst 25705 25701 25535 25725 25727
spec 9460 25696 9465
subst 25700 25702 25536 25728 25729
* 51 9454
* 17 9454
+ 25731 25732
* 51 9456
* 112 9456
+ 25734 25735
= 25736 1
+ 9454 25732
+ 9456 25735
= 25739 9457
= 25735 1
+ 69 25190
* 112 7253
+ 419 25743
= 25744 1
+ 7257 25190
+ 7259 25743
= 25747 10151
= 25743 1
* 7257 112
spec 7262 112 7268
* 419 127
= 25752 8768
refl 25200
law 25754
subst 25753 69 7257 7277 25755
= 1 25752
spec 7284 112 7291
subst 25757 25200 25190 25758 25755
subst 25749 25200 25750 25756 25759
subst 25749 25750 25060 25751 25760
refl 25746
law 25762
subst 25748 25190 25060 25761 25763
+ 1 25743
= 25744 25765
refl 25742
law 25767
subst 25766 69 7257 7277 25768
subst 25745 25746 25696 25764 25769
* 112 25
+ 419 324
= 25771 25772
spec 7965 5 7966
spec 25773 7924 25774
subst 25741 25742 25696 25770 25775
refl 25738
law 25777
subst 25740 25732 25696 25776 25778
+ 1 25735
= 25736 25780
= 25734 1
+ 233 24864
* 51 7253
+ 8057 25784
= 25785 1
+ 5 24864
+ 17 25784
= 25788 25
spec 56 7924 3093
refl 25787
law 25791
subst 25789 24864 7924 25790 25792
+ 1 25784
= 25785 25794
refl 25783
law 25796
subst 25795 233 5 16659 25797
subst 25786 25787 9454 25793 25798
spec 24211 7924 24212
subst 25782 25783 9454 25799 25800
refl 25733
law 25802
subst 25781 25731 9454 25801 25803
subst 25737 25738 25697 25779 25804
spec 25675 9454 25676
subst 25695 25733 25697 25805 25806
subst 25695 25697 25536 25730 25807
* 3560 2320
* 4681 8660
= 25810 24281
= 8660 1
* 4681 5
* 3062 17
= 25814 1
+ 233 148
+ 8057 146
= 25817 1
+ 5 148
+ 17 146
= 25820 25
refl 25819
law 25822
subst 25821 148 7924 24147 25823
+ 1 146
= 25817 25825
refl 25816
law 25827
subst 25826 233 5 16659 25828
subst 25818 25819 9454 25824 25829
spec 24302 5 24303
subst 25815 25816 9454 25830 25831
= 8660 7906
refl 2320
law 25834
subst 25833 369 4681 5052 25835
subst 25812 25813 9454 25832 25836
refl 25809
law 25838
subst 25811 2320 9454 25837 25839
* 1 8660
= 25525 25841
refl 25519
law 25843
subst 25842 168 3560 3585 25844
subst 25527 25809 25693 25840 25845
subst 25527 25693 25536 25808 25846
subst 25527 25536 25528 25692 25847
subst 25527 25528 19737 25533 25848
subst 25526 25519 19737 25849 25844
* 21235 1
= 25851 25405
= 1 25522
= 25522 1
* 583 369
* 25855 19737
* 590 632
* 25857 21235
* 1 21235
= 25858 25859
spec 8019 369 8020
refl 25856
law 25862
subst 25860 25855 19737 25861 25863
= 1 25858
* 25857 1
* 590 642
= 25866 25867
spec 11793 369 11794
spec 25868 19737 25869
subst 25865 25856 25520 25870 25863
subst 25854 25856 25354 25864 25871
refl 25520
law 25873
subst 25853 25520 25354 25872 25874
refl 25355
law 25876
subst 25852 25354 25520 25875 25877
subst 25524 19737 25519 25850 25878
* 8660 1
* 20282 25880
* 25525 8018
= 25881 25882
* 20328 59
* 639 9912
= 25884 25885
all 25886
* 15300 59
* 1386 70
= 25888 25889
all 25890
all 25891
spec 425 168 3093
spec 25892 583 25893
spec 25887 2320 25894
spec 25883 25388 25895
subst 25518 25521 25355 25879 25896
refl 25409
law 25898
subst 25517 25409 25355 25897 25899
refl 25403
law 25901
subst 25516 25355 25409 25900 25902
subst 25408 25411 25394 25514 25903
+ 25400 1
= 25401 25905
refl 25399
law 25907
subst 25906 25353 25356 3093 25908
subst 25402 25403 25394 25904 25909
+ 25381 1
* 21236 25911
+ 25400 25492
= 25912 25913
* 25370 8
+ 25371 25498
= 25915 25916
all 25917
spec 74 19738 3093
spec 25918 25389 25919
spec 25914 1 25920
subst 25397 25399 25394 25910 25921
mp 25395 25396 25922
intro 25923
mp 25387 25391 25924
intro 25925
mp 25379 3093 25926
intro 25927
gen 25928
mp 25359 25368 25929
intro 25930
dne 25931
mp 25352 3093 25932
intro 25933
gen 25934
mp 25258 25343 25935
intro 25936
dne 25937
mp 25255 3093 25938
intro 25939
gen 25940
mp 449 3093 25941
intro 25942
dne 25943
intro 25944
intro 25945
intro 25946
intro 25947
gen 25948
gen 25949
gen 25950
gen 25951
mp 472 25245 25952
intro 25953
* 5826 69
= 25955 1
* 112 83
* 112 69
* 127 25958
= 25959 1
* 112 16576
* 146 148
= 1 25962
spec 25594 70 25595
refl 421
law 25965
subst 25963 421 25961 25964 25966
= 25959 3920
= 25958 1
* 17 148
= 1 25970
= 25970 1
= 25970 70
refl 16576
law 25974
subst 25973 70 7906 7940 25975
subst 25972 25188 25056 25209 25976
subst 25971 16576 25056 25977 25975
* 17 64
= 25564 1
* 1 69
= 25573 59
refl 25981
law 25983
subst 25982 69 7257 7277 25984
* 7906 5
spec 7932 5 7934
* 70 5
= 25585 7906
refl 25988
law 25990
subst 25989 70 7906 7940 25991
= 1 25585
spec 7265 5 7945
subst 25993 25988 25979 25994 25991
subst 25980 25988 25986 25992 25995
subst 25980 25986 25981 25987 25996
subst 25980 25981 25056 25985 25997
= 25958 324
refl 83
law 26000
subst 25999 59 64 16614 26001
subst 25969 25979 25056 25998 26002
subst 25969 25056 16576 25978 26003
refl 25957
law 26005
subst 25968 83 16576 26004 26006
subst 25960 25961 421 25967 26007
spec 24124 59 24125
subst 25956 25957 421 26008 26009
gen 26010
gen 26011
gen 26012
gen 26013
mp 426 25954 26014
intro 26015
spec 408 1 3093
mp 315 26017 3093
* 17 24714
s 26019
= 1413 26020
imp 26021 89
all 26022
imp 26023 89
s 59
* 6 26025
= 26026 412
spec 26022 26025 3093
s 64
* 193 26029
* 1 1
* 1 26031
s 26032
= 26030 26033
subst 5828 5 193 3093 5913
* 6 5
s 26036
* 19970 26037
= 26038 1
+ 26031 26032
+ 26031 26040
+ 26031 26041
+ 1 26042
+ 1 26043
+ 1 26044
+ 51 26045
+ 51 26046
* 193 193
* 193 26048
s 26049
* 6 6
* 6 26051
s 26052
= 1 26053
= 26053 1
+ 26046 51
+ 410 411
+ 410 26057
+ 410 26058
+ 5 26059
+ 5 26060
+ 5 26061
+ 51 26062
+ 26063 51
= 26064 1
+ 26045 51
+ 51 26066
+ 26062 51
+ 51 26068
= 26069 302
= 26068 1
+ 51 26044
+ 1 26072
spec 8806 26044 8808
+ 26044 51
+ 1 26075
+ 26061 51
+ 5 26077
= 26078 8
= 26077 1
+ 51 26043
+ 1 26081
spec 8806 26043 8808
+ 26043 51
+ 1 26084
+ 26060 51
+ 5 26086
= 26087 8
= 26086 1
+ 51 26042
+ 1 26090
spec 8806 26042 8808
+ 26042 51
+ 1 26093
+ 26059 51
+ 5 26095
= 26096 8
= 26095 1
+ 51 26041
+ 26031 26099
+ 410 302
+ 410 1
+ 51 26102
= 26101 26103
+ 24714 8
+ 24714 1
+ 5 26106
= 26105 26107
all 26108
spec 34 26031 3093
spec 26109 51 26110
spec 26104 26041 26111
+ 26041 51
+ 26031 26113
+ 26058 51
+ 410 26115
= 26116 26102
= 26115 1
+ 51 26040
+ 26031 26119
spec 26104 26040 26111
+ 26040 51
+ 26031 26122
+ 26057 51
+ 410 26124
= 26125 26102
= 26124 1
+ 51 26032
+ 26031 26128
spec 26104 26032 26111
+ 26032 51
+ 26031 26131
+ 411 51
+ 410 26133
= 26134 26102
+ 411 1
+ 1 411
= 26136 26137
spec 15 26032 3093
spec 26138 51 26139
refl 26132
law 26141
subst 26135 26131 26128 26140 26142
+ 26057 1
+ 410 26136
= 26144 26145
+ 24714 5
+ 26147 1
= 26148 26105
all 26149
spec 23 26031 3093
spec 26150 26032 26151
spec 26146 51 26152
subst 26127 26132 26129 26143 26153
subst 26127 26129 26119 26130 26154
refl 26123
law 26156
subst 26126 26122 26119 26155 26157
+ 26058 1
+ 410 26144
= 26159 26160
spec 26150 26040 26151
spec 26161 51 26162
subst 26118 26123 26120 26158 26163
subst 26118 26120 26099 26121 26164
refl 26114
law 26166
subst 26117 26113 26099 26165 26167
+ 26059 1
+ 410 26159
= 26169 26170
spec 26150 26041 26151
spec 26171 51 26172
subst 26098 26114 26100 26168 26173
subst 26098 26100 26090 26112 26174
refl 26094
law 26176
subst 26097 26093 26090 26175 26177
+ 26060 1
+ 5 26169
= 26179 26180
spec 22 26042 8818
spec 26181 51 26182
subst 26089 26094 26091 26178 26183
subst 26089 26091 26081 26092 26184
refl 26085
law 26186
subst 26088 26084 26081 26185 26187
+ 26061 1
+ 5 26179
= 26189 26190
spec 22 26043 8818
spec 26191 51 26192
subst 26080 26085 26082 26188 26193
subst 26080 26082 26072 26083 26194
refl 26076
law 26196
subst 26079 26075 26072 26195 26197
+ 26062 1
+ 5 26189
= 26199 26200
spec 22 26044 8818
spec 26201 51 26202
subst 26071 26076 26073 26198 26203
subst 26071 26073 26046 26074 26204
refl 26067
law 26206
subst 26070 26066 26046 26205 26207
+ 26063 1
+ 51 26199
= 26209 26210
spec 5028 26045 5029
spec 26211 51 26212
subst 26065 26067 26047 26208 26213
s 26046
= 1 26064
+ 26046 0
s 26217
+ 26063 0
s 26219
= 26220 193
add0 26046
law 26222
refl 26218
law 26224
subst 26221 26217 26046 26223 26225
addS 26046 0
law 26227
subst 26065 26218 26215 26226 26228
refl 26056
law 26230
subst 26216 26056 26215 26229 26231
= 26053 193
= 26052 1
+ 1 26031
+ 1 26235
+ 51 26236
* 302 26237
+ 5 410
+ 5 26239
+ 51 26240
* 5024 26241
= 26242 1
+ 1 26041
+ 26237 26244
+ 5 26058
+ 26241 26246
= 26247 1
+ 26236 26244
+ 51 26249
+ 26240 26246
+ 51 26251
= 26252 302
= 26251 1
+ 26235 26244
+ 1 26255
+ 26239 26246
+ 5 26257
= 26258 8
= 26257 1
+ 26031 26244
+ 1 26261
+ 410 26246
+ 5 26263
= 26264 8
+ 410 8
+ 5 26102
= 26266 26267
spec 26109 1 26110
spec 26268 26041 26269
refl 26262
law 26271
subst 26265 26261 26043 26270 26272
+ 26239 1
= 26274 26267
spec 22 26031 8818
spec 26275 26244 26276
subst 26260 26262 26044 26273 26277
refl 26256
law 26279
subst 26259 26255 26044 26278 26280
+ 26240 1
+ 5 26274
= 26282 26283
spec 22 26235 8818
spec 26284 26244 26285
subst 26254 26256 26045 26281 26286
refl 26250
law 26288
subst 26253 26249 26045 26287 26289
+ 26241 1
+ 51 26282
= 26291 26292
spec 5028 26236 5029
spec 26293 26244 26294
subst 26248 26250 26046 26290 26295
* 51 26237
* 1 26237
+ 26297 26298
* 51 26241
* 5 26241
+ 26300 26301
= 26302 1
+ 26237 26298
+ 26241 26301
= 26305 26291
= 26301 1
* 1 26236
+ 52 26308
* 5 26240
+ 7975 26310
= 26311 1
+ 1 26308
+ 5 26310
= 26314 8
= 26310 1
* 1 26235
+ 26031 26317
* 5 26239
+ 410 26319
= 26320 26102
* 5 8
+ 410 59
= 26322 26323
spec 73 1 7986
spec 26324 26031 26325
refl 26318
law 26327
subst 26321 26317 26040 26326 26328
spec 26324 26235 26325
subst 26316 26318 26041 26329 26330
refl 26313
law 26332
subst 26315 26308 26041 26331 26333
+ 1 26310
= 26311 26335
refl 26309
law 26337
subst 26336 52 1 7979 26338
subst 26312 26313 26244 26334 26339
spec 7985 26236 7987
subst 26307 26309 26244 26340 26341
refl 26304
law 26343
subst 26306 26298 26244 26342 26344
+ 1 26301
= 26302 26346
= 26300 1
* 51 26236
+ 24861 26349
* 51 26240
+ 24861 26351
= 26352 1
+ 51 26349
+ 51 26351
= 26355 302
= 26351 1
* 51 26235
+ 55 26358
* 51 26239
+ 233 26360
= 26361 1
+ 1 26358
+ 5 26360
= 26364 8
= 26360 1
* 51 26031
+ 55 26367
* 51 410
+ 233 26369
= 26370 1
+ 1 26367
+ 5 26369
= 26373 8
spec 56 26031 3093
refl 26372
law 26376
subst 26374 26367 26031 26375 26377
+ 1 26369
= 26370 26379
refl 26368
law 26381
subst 26380 55 1 17029 26382
subst 26371 26372 26235 26378 26383
spec 16514 1 16515
spec 16513 26031 26385
subst 26366 26368 26235 26384 26386
refl 26363
law 26388
subst 26365 26358 26235 26387 26389
+ 1 26360
= 26361 26391
refl 26359
law 26393
subst 26392 55 1 17029 26394
subst 26362 26363 26236 26390 26395
spec 16513 26235 26385
subst 26357 26359 26236 26396 26397
refl 26354
law 26399
subst 26356 26349 26236 26398 26400
+ 1 26351
= 26352 26402
refl 26350
law 26404
subst 26403 24861 51 24876 26405
subst 26353 26354 26237 26401 26406
spec 24883 26236 24884
subst 26348 26350 26237 26407 26408
refl 26299
law 26410
subst 26347 26297 26237 26409 26411
subst 26303 26304 26245 26345 26412
spec 8084 1 8085
spec 8083 26237 26414
subst 26243 26299 26245 26413 26415
subst 26243 26245 26046 26296 26416
* 302 26048
* 5024 26051
= 26419 8081
= 26051 1
* 302 302
* 5024 5024
= 26423 1
+ 302 26235
spec 5027 26235 25312
* 1 302
+ 24881 26427
* 51 5024
* 5 5024
+ 26429 26430
= 26431 1
+ 302 26427
+ 5024 26430
= 26434 5025
= 26430 1
+ 52 26031
+ 7975 410
+ 1 410
= 26438 26439
refl 26437
law 26441
subst 26440 52 1 7979 26442
spec 7985 1 7987
subst 26436 26437 26235 26443 26444
refl 26433
law 26446
subst 26435 26427 26235 26445 26447
+ 1 26430
= 26431 26449
= 26429 1
+ 24861 233
= 26452 1
+ 51 55
+ 51 233
= 26455 302
refl 26454
law 26457
subst 26456 55 1 17029 26458
+ 1 233
= 26452 26460
refl 24882
law 26462
subst 26461 24861 51 24876 26463
subst 26453 26454 302 26459 26464
spec 24883 1 24884
subst 26451 24882 302 26465 26466
refl 26428
law 26468
subst 26450 24881 302 26467 26469
subst 26432 26433 26425 26448 26470
spec 8083 302 26414
subst 26424 26428 26425 26471 26472
subst 26424 26425 26237 26426 26473
* 302 193
* 5024 6
= 26476 8081
refl 26475
law 26478
subst 26477 193 302 25332 26479
* 1 6
= 26051 26481
refl 26048
law 26483
subst 26482 193 302 25332 26484
subst 26421 26475 26422 26480 26485
subst 26421 26422 26237 26474 26486
refl 26418
law 26488
subst 26420 26048 26237 26487 26489
* 1 26051
= 26052 26491
refl 26049
law 26493
subst 26492 193 302 25332 26494
subst 26234 26418 26238 26490 26495
subst 26234 26238 26046 26417 26496
refl 26050
law 26498
subst 26233 26049 26046 26497 26499
subst 26055 26215 26056 26232 26500
subst 26055 26056 26047 26214 26501
subst 26054 26050 26047 26502 26499
+ 51 302
+ 51 26235
* 26504 26505
+ 51 5024
+ 51 26239
* 26507 26508
= 26509 1
+ 1 26244
+ 51 26511
+ 26505 26512
+ 5 26246
+ 51 26514
+ 26508 26515
= 26516 1
+ 26235 26512
+ 51 26518
+ 26239 26515
+ 51 26520
= 26521 302
= 26520 1
+ 26031 26512
+ 1 26524
+ 410 26515
+ 5 26526
= 26527 8
= 26526 1
+ 26031 26511
+ 51 26530
+ 410 26514
+ 51 26532
= 26533 302
= 26532 1
spec 26268 26244 26269
subst 26535 26262 26044 26273 26536
refl 26531
law 26538
subst 26534 26530 26044 26537 26539
spec 26104 26511 26111
subst 26529 26531 26072 26540 26541
refl 26525
law 26543
subst 26528 26524 26072 26542 26544
spec 26275 26512 26276
subst 26523 26525 26073 26545 26546
subst 26523 26073 26046 26074 26547
refl 26519
law 26549
subst 26522 26518 26046 26548 26550
+ 26508 1
+ 51 26274
= 26552 26553
spec 5028 26235 5029
spec 26554 26512 26555
subst 26517 26519 26047 26551 26556
* 51 26505
* 302 26505
+ 26558 26559
* 51 26508
* 5024 26508
+ 26561 26562
= 26563 1
+ 26505 26559
+ 26508 26562
= 26566 26552
= 26562 1
+ 1 26040
+ 26505 26569
+ 5 26057
+ 26508 26571
= 26572 1
+ 26235 26569
+ 51 26574
+ 26239 26571
+ 51 26576
= 26577 302
= 26576 1
+ 26031 26569
+ 1 26580
+ 410 26571
+ 5 26582
= 26583 8
spec 26268 26040 26269
refl 26581
law 26586
subst 26584 26580 26244 26585 26587
spec 26275 26569 26276
subst 26579 26581 26511 26588 26589
refl 26575
law 26591
subst 26578 26574 26511 26590 26592
spec 26554 26569 26555
subst 26573 26575 26512 26593 26594
* 1 26505
+ 26558 26596
* 5 26508
+ 26561 26598
= 26599 1
+ 26505 26596
+ 26508 26598
= 26602 26552
= 26598 1
+ 52 26317
+ 7975 26319
= 26606 1
+ 1 26317
+ 5 26319
= 26609 8
refl 26608
law 26611
subst 26610 26317 26040 26326 26612
+ 1 26319
= 26606 26614
refl 26605
law 26616
subst 26615 52 1 7979 26617
subst 26607 26608 26569 26613 26618
spec 7985 26235 7987
subst 26604 26605 26569 26619 26620
refl 26601
law 26622
subst 26603 26596 26569 26621 26623
+ 1 26598
= 26599 26625
= 26561 1
+ 24861 26358
+ 24861 26360
= 26629 1
+ 51 26358
+ 51 26360
= 26632 302
refl 26631
law 26634
subst 26633 26358 26235 26387 26635
= 26629 26391
refl 26628
law 26638
subst 26637 24861 51 24876 26639
subst 26630 26631 26505 26636 26640
spec 24883 26235 24884
subst 26627 26628 26505 26641 26642
refl 26597
law 26644
subst 26626 26558 26505 26643 26645
subst 26600 26601 26570 26624 26646
spec 8083 26505 26414
subst 26568 26597 26570 26647 26648
subst 26568 26570 26512 26595 26649
refl 26565
law 26651
subst 26567 26559 26512 26650 26652
+ 1 26562
= 26563 26654
refl 26560
law 26656
subst 26655 26558 26505 26643 26657
subst 26564 26565 26513 26653 26658
* 26507 1
+ 55 8081
= 26660 26661
spec 8084 302 8085
spec 26662 26505 26663
subst 26510 26560 26513 26659 26664
subst 26510 26513 26047 26557 26665
* 193 1
s 26667
* 26504 26668
* 26507 26037
= 26670 26660
= 26037 1
+ 26235 51
+ 26239 51
= 26674 1
+ 51 26031
+ 1 26676
spec 8806 26031 8808
+ 26031 51
+ 1 26679
+ 410 51
+ 5 26681
= 26682 8
= 26102 26439
spec 15 26031 3093
spec 26684 51 26685
refl 26680
law 26687
subst 26683 26679 26676 26686 26688
spec 26275 51 26276
subst 26675 26680 26677 26689 26690
subst 26675 26677 26505 26678 26691
s 26235
= 1 26674
+ 26235 0
s 26695
+ 26239 0
s 26697
= 26698 193
add0 26235
law 26700
refl 26696
law 26702
subst 26699 26695 26235 26701 26703
addS 26235 0
law 26705
subst 26675 26696 26693 26704 26706
refl 26673
law 26708
subst 26694 26673 26693 26707 26709
= 26037 193
= 26036 1
* 302 1
* 5024 5
= 26714 1
+ 55 26031
+ 233 410
= 26717 26439
refl 26716
law 26719
subst 26718 55 1 17029 26720
spec 8083 1 26414
subst 26715 26716 26235 26721 26722
= 26036 64
refl 26667
law 26725
subst 26724 193 302 25332 26726
subst 26712 26713 26235 26723 26727
refl 26668
law 26729
subst 26711 26667 26235 26728 26730
subst 26672 26693 26673 26710 26731
subst 26672 26673 26505 26692 26732
refl 26669
law 26734
subst 26671 26668 26505 26733 26735
* 1 26037
= 26038 26737
s 193
= 19970 1
+ 302 51
+ 5024 51
= 26742 1
+ 51 25316
+ 51 25290
= 26745 302
refl 26744
law 26747
subst 26746 25316 302 25318 26748
spec 5027 51 25312
subst 26743 26744 26504 26749 26750
s 302
= 1 26742
+ 302 0
s 26754
+ 5024 0
s 26756
= 26757 193
add0 302
law 26759
refl 26755
law 26761
subst 26758 26754 302 26760 26762
addS 302 0
law 26764
subst 26743 26755 26752 26763 26765
refl 26741
law 26767
subst 26753 26741 26752 26766 26768
= 19970 193
refl 26739
law 26771
subst 26770 193 302 25332 26772
subst 26740 26752 26741 26769 26773
subst 26740 26741 26504 26751 26774
* 26739 26668
refl 26776
law 26777
subst 26738 26739 26504 26775 26778
subst 26039 26669 26506 26736 26779
subst 26039 26506 26047 26666 26780
subst 26039 26047 26050 26503 26781
subst 26034 193 5 26035 26782
mp 26027 26028 26783
intro 26784
mp 26024 3093 26785
intro 26786
gen 26787
mp 196 26018 26788
intro 26789
dne 26790
intro 26791
gen 26792
mp 418 26016 26793
intro 26794
spec 9731 1 9732
mp 315 26796 3093
mp 9729 26797 12761
intro 26798
mp 192 12773 26799
intro 26800
gen 26801
mp 409 26795 26802
intro 26803
imp 396 89
all 26805
= 21614 17
imp 26807 89
all 26808
imp 26809 89
imp 26810 89
imp 687 26811
imp 26812 89
imp 26813 89
all 26814
imp 26815 89
* 193 5
spec 386 26817 3093
spec 26816 17 26818
imp 695 89
all 26820
imp 26821 89
spec 26820 1 3093
imp 21621 695
* 452 1
+ 26825 5
= 26826 583
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 19467 26831
imp 26832 89
imp 26833 19476
all 26834
= 389 590
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 257 26840
imp 26841 89
= 590 259
imp 26843 89
all 26844
imp 26845 89
imp 26846 89
imp 257 26847
imp 26848 89
imp 26842 26849
all 26850
all 26851
spec 400 112 3093
spec 26852 17 26853
spec 26835 5 26854
spec 26824 1 26855
mp 396 26856 3093
mp 266 26823 26857
intro 26858
mp 26822 3093 26859
intro 26860
gen 26861
mp 26806 26819 26862
intro 26863
dne 26864
gen 26865
gen 26866
gen 26867
mp 407 26804 26868
intro 26869
mp 395 3093 21760
intro 26871
dne 26872
mp 257 3093 26873
mp 393 3093 3093
intro 26875
intro 26876
mp 395 3093 26877
intro 26878
dne 26879
spec 535 1 3093
= 1 21773
subst 26882 389 127 3093 21781
subst 5825 389 259 21782 26883
mp 260 26881 26884
intro 26885
mp 537 3093 26886
intro 26887
gen 26888
mp 392 26880 26889
intro 26890
dne 26891
mp 263 26874 26892
intro 26893
intro 26894
gen 26895
gen 26896
gen 26897
gen 26898
mp 401 26870 26899
intro 26900
= 375 168
imp 26902 89
all 26903
imp 26904 89
imp 26905 89
imp 373 26906
imp 26907 89
imp 26908 89
all 26909
imp 26910 89
imp 385 26911
all 26912
= 7 168
imp 26914 89
all 26915
imp 26916 89
+ 1413 5
= 26918 0
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26917 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
ind 385
+ 58 0
= 26930 0
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
imp 306 26935
imp 26936 89
spec 26926 0 3093
mp 306 3093 25260
* 193 0
+ 26940 0
= 26941 0
spec 26932 0 3093
* 6 0
+ 26944 0
= 26945 1
mul0 193
law 26947
add0 26940
law 26949
subst 26946 26940 0 26948 26950
mp 26942 26943 26951
intro 26952
mp 26934 26939 26953
intro 26954
mp 26937 26938 26955
intro 26956
mp 26928 26929 26957
+ 642 5
= 26959 369
imp 26960 89
all 26961
imp 26962 89
imp 26963 89
imp 13826 26964
imp 26965 89
imp 26966 89
all 26967
imp 26968 89
mp 379 3093 3093
intro 26970
intro 26971
mp 381 3093 26972
intro 26973
dne 26974
+ 14705 5
= 26976 632
imp 26977 89
all 26978
imp 26979 89
imp 26980 89
imp 24478 26981
imp 26982 89
imp 26983 89
all 26984
imp 26985 89
= 6 369
imp 26987 89
= 13289 632
imp 26989 89
all 26990
imp 26991 89
+ 642 168
= 26993 369
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
imp 26992 26998
imp 26999 89
spec 26984 6 3093
imp 25289 89
imp 27002 13359
imp 18474 27003
spec 210 6 3093
spec 27004 369 27005
mp 20971 27006 3093
mp 26988 27007 3093
mp 26992 3093 27008
+ 374 6
= 27010 168
spec 26995 1 3093
+ 639 168
= 27013 1
s 375
s 21803
= 27016 193
refl 27015
law 27018
subst 27017 375 17 3093 27019
addS 374 5
law 27021
subst 27014 27015 168 27020 27022
mp 27011 27012 27023
intro 27024
mp 26997 27009 27025
intro 27026
mp 27000 27001 27027
intro 27028
mp 26986 3093 27029
intro 27030
+ 642 0
= 27032 369
imp 27033 89
all 27034
imp 27035 89
imp 27036 89
imp 14571 27037
imp 27038 89
spec 26984 0 3093
spec 306 112 3093
mp 14571 3093 27041
* 369 193
+ 27043 0
= 27044 168
spec 27034 193 3093
+ 22206 0
= 27047 1
+ 374 369
= 22051 1
+ 64 1
+ 64 168
= 27051 27052
= 1 632
= 1 168
refl 6
law 27056
subst 27055 6 369 3093 27057
refl 369
law 27059
subst 27054 369 6 27058 27060
+ 58 6
refl 27062
law 27063
subst 27053 6 369 27061 27064
subst 27050 27010 168 27023 27065
mulS 369 1
law 27067
add0 27043
law 27069
subst 27048 27043 27049 27068 27070
subst 27048 27049 168 27066 27071
mp 27045 27046 27072
intro 27073
mp 27036 27042 27074
intro 27075
mp 27039 27040 27076
intro 27077
mp 26986 3093 27078
intro 27079
mp 26988 27031 27080
intro 27081
dne 27082
mp 26986 3093 27083
intro 27084
gen 27085
mp 378 26975 27086
intro 27087
dne 27088
intro 27089
mp 381 3093 21942
intro 27091
dne 27092
mp 373 27090 27093
mp 26969 3093 27094
intro 27095
gen 27096
mp 384 3093 27097
intro 27098
dne 27099
intro 27100
gen 27101
mp 26913 26958 27102
gen 27103
mp 387 26901 27104
intro 27105
imp 13364 354
imp 315 27107
all 27108
imp 27109 358
imp 27110 89
imp 27111 89
imp 315 27112
imp 27113 89
imp 27114 89
all 27115
imp 27116 89
imp 366 27117
all 27118
imp 12694 354
imp 315 27120
all 27121
imp 27122 200
imp 27123 89
imp 27124 89
imp 315 27125
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
ind 366
= 59 168
imp 27132 89
all 27133
imp 27134 89
imp 12694 27135
imp 315 27136
all 27137
imp 102 89
imp 27138 27139
imp 27140 89
imp 27141 89
imp 306 27142
imp 27143 89
spec 27128 193 3093
= 302 0
imp 27146 89
all 27147
imp 27148 89
spec 181 0 3093
imp 108 315
imp 311 27151
all 27152
spec 125 51 3093
spec 27153 1 27154
spec 27152 0 27155
mp 315 27156 3093
mp 12694 27157 3093
mp 27149 27150 27158
intro 27159
dne 27160
intro 27161
intro 27162
gen 27163
mp 27138 3093 27164
mp 102 27165 21596
intro 27166
mp 27141 26939 27167
intro 27168
mp 27144 27145 27169
intro 27170
mp 27130 27131 27171
= 8 632
imp 27173 89
all 27174
imp 27175 89
imp 27176 354
imp 315 27177
all 27178
imp 706 89
imp 27179 27180
imp 27181 89
imp 27182 89
imp 315 27183
imp 27184 89
imp 27185 89
all 27186
imp 27187 89
* 5 168
= 302 27189
imp 27190 89
all 27191
imp 27192 89
= 59 8635
imp 27194 89
all 27195
imp 27196 89
imp 13364 27197
imp 315 27198
all 27199
= 113 27189
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
imp 27200 27205
imp 27206 89
imp 27207 89
imp 27193 27208
imp 27209 89
spec 27186 26481 3093
= 302 168
imp 27212 89
all 27213
imp 27214 89
spec 322 1 3093
spec 321 6 27216
mp 315 27217 3093
spec 306 5 3093
mp 27215 27218 27219
mp 27193 3093 27220
imp 27055 89
= 70 112
imp 27223 89
all 27224
imp 27225 89
= 70 148
imp 27227 89
all 27228
imp 27229 89
imp 27226 27230
spec 335 1 3093
spec 334 5 27232
spec 27231 168 27233
imp 434 487
imp 315 27235
spec 27236 1 3093
mp 315 27237 3093
spec 337 17 24596
spec 209 168 22294
mp 13364 27240 3093
mp 27222 27241 3093
mp 373 27239 27242
mp 350 27238 27243
mp 354 27234 27244
mp 27197 3093 27245
intro 27246
= 64 27189
spec 27195 5 3093
= 7906 8635
subst 5916 1 168 3093 6027
= 374 12028
spec 66 168 3093
spec 27252 5 27253
subst 27250 168 1 27251 27254
mp 27248 27249 27255
intro 27256
mp 27197 3093 27257
intro 27258
mp 27222 27247 27259
intro 27260
dne 27261
intro 27262
intro 27263
gen 27264
mp 27200 3093 27265
= 8 27189
imp 27267 89
all 27268
imp 27269 89
spec 20768 1 20769
spec 22441 26481 27271
mp 121 27272 3093
spec 345 1 3093
spec 344 6 27274
mp 27215 27275 27219
mp 27270 27273 27276
mp 27204 27266 27277
intro 27278
mp 27207 27221 27279
intro 27280
mp 27210 27211 27281
intro 27282
intro 27283
mp 121 3093 3093
intro 27285
intro 27286
mp 359 3093 27287
intro 27288
dne 27289
mp 121 27284 27290
intro 27291
mp 357 3093 3093
intro 27293
intro 27294
mp 359 3093 27295
intro 27296
dne 27297
mp 357 27292 27298
intro 27299
mp 360 3093 3093
intro 27301
intro 27302
mp 362 3093 27303
intro 27304
dne 27305
mp 360 27300 27306
intro 27307
mp 362 3093 20936
intro 27309
dne 27310
mp 315 27308 27311
intro 27312
mp 363 27313 3093
mp 27188 3093 27314
intro 27315
gen 27316
mp 365 3093 27317
intro 27318
dne 27319
intro 27320
gen 27321
mp 27119 27172 27322
gen 27323
mp 368 27106 27324
intro 27325
+ 8706 1
= 27327 69
imp 27328 89
all 27329
imp 27330 89
= 25 8706
imp 27332 89
all 27333
imp 27334 89
= 113 8708
imp 27336 89
all 27337
imp 27338 89
+ 8708 1
= 27340 5
imp 27341 89
all 27342
imp 27343 89
imp 27344 121
imp 27339 27345
spec 22442 7975 22443
spec 27346 59 27347
= 5 7975
spec 22297 7975 22298
= 1 8706
refl 7975
law 27352
subst 27351 7975 5 9485 27353
mp 27349 27350 27354
mp 27335 27348 27355
= 27340 148
imp 27357 89
all 27358
imp 27359 89
imp 315 27360
imp 13593 27361
= 147 7285
imp 27363 89
all 27364
imp 27365 89
imp 108 27366
imp 13649 27367
all 27368
+ 7319 1
= 27370 148
imp 27371 89
all 27372
imp 27373 89
imp 108 27374
imp 2832 27375
all 27376
all 27377
spec 157 5 3093
spec 27378 5 27379
spec 27369 51 27380
spec 27362 1 27381
mp 13962 27382 20965
mp 315 27383 3093
mp 27331 27356 27384
intro 27385
gen 27386
gen 27387
mp 346 27326 27388
intro 27389
+ 3558 1
= 27391 25290
imp 27392 89
all 27393
imp 27394 89
= 15440 18
imp 27396 89
all 27397
imp 27398 89
imp 27399 6307
all 27400
spec 166 5 3093
spec 27401 1 27402
spec 164 51 27403
= 169 25290
imp 27405 89
all 27406
imp 27407 89
= 27391 168
imp 27409 89
all 27410
imp 27411 89
+ 3561 1
= 27413 369
imp 27414 89
all 27415
imp 27416 89
= 27413 5
imp 27418 89
all 27419
imp 27420 89
imp 18474 27421
imp 27417 27422
+ 4448 1
= 27424 17
imp 27425 89
all 27426
imp 27427 89
= 27424 5
imp 27429 89
all 27430
imp 27431 89
imp 108 27432
imp 27428 27433
all 27434
spec 125 25290 3093
spec 27435 6 27436
spec 27423 25316 27437
= 25290 6
imp 25293 27421
spec 110 25290 3093
spec 27440 6 27441
subst 27055 6 5024 25305 27057
subst 25293 5024 6 27443 25291
mp 27439 27442 27444
mp 27412 27438 27445
= 7 25290
imp 27447 89
all 27448
imp 27449 89
= 736 168
imp 27451 89
all 27452
imp 27453 89
imp 186 18474
imp 27454 27455
spec 18479 193 18480
spec 27456 25316 27457
mp 173 27458 3093
= 193 25316
imp 25315 186
spec 110 193 3093
spec 27461 25316 27462
subst 25319 25316 302 25318 25330
subst 25315 302 25316 27464 25332
mp 27460 27463 27465
mp 27450 27459 27466
mp 27408 27446 27467
mp 27395 27404 27468
intro 27469
gen 27470
gen 27471
mp 339 27390 27472
intro 27473
= 3920 419
imp 27475 89
all 27476
imp 27477 89
* 112 64
= 27479 69
spec 27476 64 3093
= 7299 1
* 324 5
= 7318 7906
refl 27483
law 27485
subst 27484 324 17 3093 27486
= 1 7318
spec 16358 1 16359
spec 7288 5 27489
subst 27488 27483 27479 27490 27486
subst 27482 27483 69 27487 27491
mp 27480 27481 27492
intro 27493
mp 27478 3093 27494
intro 27495
gen 27496
mp 327 3093 27497
intro 27498
dne 27499
intro 27500
gen 27501
gen 27502
gen 27503
mp 336 27474 27504
intro 27505
+ 24861 1
= 27507 69
imp 27508 89
all 27509
imp 27510 89
= 302 24861
imp 27512 89
all 27513
imp 27514 89
= 27507 5
imp 27516 89
all 27517
imp 27518 89
imp 27519 315
imp 27515 27520
spec 27153 24861 27154
spec 27521 59 27522
= 51 24861
= 51 1
imp 27525 315
spec 110 51 3093
spec 27526 24861 27527
= 1 24861
refl 24861
law 27530
subst 27529 24861 51 24876 27531
mp 27524 27528 27532
mp 27515 27523 27533
= 27507 148
imp 27535 89
all 27536
imp 27537 89
imp 315 27538
imp 564 27539
= 22499 7285
imp 27541 89
all 27542
imp 27543 89
imp 108 27544
imp 430 27545
all 27546
spec 22514 5 22515
spec 27547 51 27548
spec 27540 1 27549
mp 311 27550 3093
mp 315 27551 3093
mp 27511 27534 27552
intro 27553
intro 27554
gen 27555
gen 27556
mp 323 27506 27557
intro 27558
imp 97 306
spec 175 0 3093
spec 27560 1 27561
mp 97 27562 12725
gen 27563
mp 307 27559 27564
intro 27565
= 51 240
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
imp 238 27571
imp 27572 89
= 51 259
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
imp 257 27578
imp 27579 89
= 51 278
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
imp 276 27585
imp 27586 89
imp 27580 27587
imp 251 27588
all 27589
all 27590
imp 27573 89
imp 27591 27592
imp 27593 89
imp 27594 89
imp 27573 27595
imp 27596 89
imp 27597 89
all 27598
imp 27599 89
spec 299 51 3093
s 24861
= 232 27602
imp 27603 89
all 27604
imp 27605 89
* 1 27602
+ 27607 51
= 51 27608
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
imp 27606 27613
imp 27614 89
* 168 51
s 27616
= 7 27617
imp 27618 89
all 27619
imp 27620 89
* 1 27617
+ 27622 5
= 51 27623
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
imp 27621 27628
imp 27629 89
* 270 51
s 27631
= 269 27632
imp 27633 89
all 27634
imp 27635 89
* 1 27632
+ 27637 267
= 51 27638
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
imp 27636 27643
imp 27644 89
imp 27630 27645
imp 251 27646
all 27647
all 27648
imp 27615 89
imp 27649 27650
imp 27651 89
imp 27652 89
imp 27615 27653
imp 27654 89
spec 27598 51 3093
+ 231 0
= 27657 27602
spec 27604 0 3093
= 27657 1
+ 51 51
= 1 27602
= 27602 1
= 1 27661
= 27661 1
+ 51 0
s 27666
= 27667 193
refl 27667
law 27669
subst 27668 27666 51 13834 27670
addS 51 0
law 27672
subst 27665 27667 231 27671 27673
refl 27661
law 27675
subst 27664 27661 231 27674 27676
= 27602 193
refl 27602
law 27679
subst 27678 24861 51 24876 27680
subst 27663 231 27661 27677 27681
subst 27662 27602 27661 27682 27680
+ 27661 0
add0 27661
law 27685
= 27657 19319
refl 27657
law 27688
subst 27687 231 27661 27677 27689
subst 27660 27684 27661 27686 27690
subst 27660 27661 27602 27683 27691
mp 27658 27659 27692
intro 27693
mp 27606 3093 27694
* 0 27602
+ 27696 51
= 51 27697
spec 27610 0 3093
= 1 27697
= 27697 1
+ 0 51
spec 3 51 3093
= 27697 25316
= 27696 1
* 0 27661
spec 49 27661 3093
= 27696 48
refl 27696
law 27709
subst 27708 27602 27661 27682 27710
subst 27705 27706 0 27707 27711
refl 27697
law 27713
subst 27704 27696 0 27712 27714
subst 27701 27702 51 27703 27715
subst 27700 27697 51 27716 27714
mp 27698 27699 27717
intro 27718
mp 27612 27695 27719
intro 27720
mp 27615 3093 27721
mp 27649 3093 21014
mp 27615 27723 27721
intro 27724
mp 27652 27722 27725
intro 27726
mp 27655 27656 27727
intro 27728
mp 27600 27601 27729
intro 27730
mp 301 27566 27731
intro 27732
imp 117 89
= 221 220
* 112 193
= 220 27736
imp 27737 13404
imp 1780 27738
= 27736 221
imp 27740 6429
imp 6307 27741
all 27742
spec 226 5 3093
spec 27743 17 27744
spec 27739 1 27745
imp 27180 434
spec 206 17 3093
spec 27747 5 27748
mp 27734 27749 3093
mp 446 27746 27750
* 112 6
= 1 27752
refl 220
law 27754
subst 27753 220 221 3093 27755
mp 27735 27751 27756
subst 5828 5 17 27757 5913
mp 37 3093 27758
intro 27759
= 27736 220
imp 27761 13402
imp 132 27762
* 127 193
= 27764 221
= 127 5
imp 27765 27766
imp 5080 27767
all 27768
spec 226 17 3093
spec 27769 5 27770
spec 27763 1 27771
mp 117 27772 3093
mp 222 27773 3093
mp 37 3093 27774
intro 27775
mp 27734 27760 27776
intro 27777
dne 27778
intro 27779
gen 27780
gen 27781
gen 27782
mp 230 27733 27783
intro 27784
= 26481 0
= 127 128
= 1 5038
refl 3573
law 27789
subst 27788 3573 112 5042 27790
subst 27787 0 1 12761 27791
subst 14242 113 17 3093 27792
intro 27793
= 27051 0
= 16604 0
imp 27796 191
spec 218 64 3093
spec 27797 1 27798
+ 7257 5
= 27800 1
= 1 27189
mulS 1 5
law 27803
refl 26481
law 27805
subst 27802 26481 27051 27804 27806
subst 27801 26481 0 3093 27807
mp 27795 27799 27808
mp 191 27794 27809
intro 27810
+ 27752 26481
+ 27752 0
= 27812 27813
+ 1 27189
= 27815 19319
= 27189 0
imp 27816 27817
+ 1 8635
= 27819 13
= 8635 5
imp 27820 27821
all 27822
spec 46 26481 3093
spec 27823 0 27824
spec 27818 27752 27825
* 127 168
+ 27827 27189
= 27828 1
* 113 6
* 4011 168
= 27831 1
* 17 6
* 112 168
= 27834 1
+ 27827 0
= 1 27836
add0 27752
law 27838
refl 27813
law 27840
subst 27837 27813 27752 27839 27841
= 1 27827
refl 27752
law 27844
subst 27843 27752 27833 3093 27845
subst 27835 27752 27813 27842 27846
= 27831 2321
refl 27830
law 27849
subst 27848 113 17 3093 27850
subst 27832 27833 27813 27847 27851
+ 7924 112
+ 64 27853
+ 1 27854
= 1 27831
* 3563 5024
* 8740 3560
= 27858 1
+ 1 64
+ 27860 27853
+ 25539 1
+ 5 16604
= 27862 27863
spec 22 64 8818
spec 27864 27853 27865
* 1 5024
* 112 5024
+ 27867 27868
* 5 3560
* 127 3560
+ 27870 27871
= 27872 1
+ 27860 27868
+ 25539 27871
= 27875 27862
= 27871 1
+ 112 7924
spec 4686 7924 4687
+ 8708 148
* 127 51
+ 27881 146
= 27882 1
+ 112 148
+ 127 146
= 27885 128
refl 27884
law 27887
subst 27886 148 7924 24147 27888
= 27882 25825
spec 53 112 3093
refl 27880
law 27892
subst 27890 8708 112 27891 27893
subst 27883 27884 27878 27889 27894
* 127 302
+ 27881 3920
= 27896 27897
spec 25616 51 25617
spec 27898 5 27899
subst 27877 27880 27878 27895 27900
subst 27877 27878 27853 27879 27901
refl 27874
law 27903
subst 27876 27868 27853 27902 27904
+ 1 27871
= 27872 27906
= 27870 1
+ 52 64
+ 7975 7257
+ 1 7257
= 27910 27911
refl 27909
law 27913
subst 27912 52 1 7979 27914
spec 7985 5 7987
subst 27908 27909 27860 27915 27916
refl 27869
law 27918
subst 27907 27867 27860 27917 27919
subst 27873 27874 27861 27905 27920
spec 8777 5024 8779
subst 27859 27869 27861 27921 27922
subst 27859 27861 27855 27866 27923
* 3563 6
* 8740 168
= 27926 8775
refl 27925
law 27928
subst 27927 6 5024 25305 27929
subst 27848 113 3563 8842 27850
subst 27832 27925 27857 27930 27931
subst 27832 27857 27855 27924 27932
subst 27856 27830 27855 27933 27850
+ 27853 27860
+ 7253 127
+ 27936 25539
= 27937 1
+ 64 112
+ 1 27939
+ 7924 27940
+ 7257 127
+ 5 27942
+ 7253 27943
= 27944 1
+ 7924 27939
+ 1 27946
+ 7253 27942
+ 5 27948
= 27949 8
+ 7253 16604
+ 7257 9458
= 27951 27952
spec 25721 64 25722
spec 27953 112 27954
refl 27947
law 27956
subst 27950 27946 27854 27955 27957
spec 25721 1 25722
spec 24748 27939 27959
subst 27945 27947 27855 27958 27960
+ 112 27860
+ 7924 27962
+ 127 25539
+ 7253 27964
= 27965 9458
= 27964 1
+ 112 64
+ 1 27968
+ 127 7257
+ 5 27970
= 27971 8
spec 4686 64 4687
refl 27969
law 27974
subst 27972 27968 27939 27973 27975
spec 8751 64 23313
subst 27967 27969 27940 27976 27977
refl 27963
law 27979
subst 27966 27962 27940 27978 27980
+ 27936 1
+ 7253 128
= 27982 27983
+ 15871 5
+ 27985 1
= 27986 25717
all 27987
spec 23 7924 3093
spec 27988 112 27989
spec 27984 27860 27990
subst 27938 27963 27941 27981 27991
subst 27938 27941 27855 27961 27992
+ 27853 26481
+ 27936 27189
= 27995 27982
= 27189 1
= 27189 59
subst 27998 6 5024 25305 27806
subst 27997 27867 27860 27917 27999
refl 27994
law 28001
subst 27996 26481 27860 28000 28002
= 27828 27815
= 27827 1
= 27827 3920
subst 28006 6 5024 25305 27845
subst 28005 27868 27853 27902 28007
refl 27812
law 28009
subst 28004 27752 27853 28008 28010
subst 27829 27994 27935 28003 28011
subst 27829 27935 27855 27993 28012
subst 27829 27855 27830 27934 28013
subst 27829 27830 27813 27852 28014
mp 27814 27826 28015
mp 27786 27811 28016
mp 13402 3093 28017
intro 28018
gen 28019
mp 116 3093 28020
intro 28021
dne 28022
intro 28023
intro 28024
gen 28025
gen 28026
gen 28027
mp 227 27785 28028
intro 28029
+ 5 193
= 28031 0
= 193 0
imp 28032 28033
imp 217 28034
all 28035
= 19319 0
imp 28037 900
ind 217
mp 28038 28039 19275
= 9 0
nz 8
law 28042
s 18
= 28044 1
+ 17 6
= 1 28046
addS 5 1
law 28048
refl 28031
law 28050
subst 28047 28031 9 28049 28051
subst 28045 28031 0 3093 28052
mp 28041 28043 28053
intro 28054
dne 28055
intro 28056
intro 28057
gen 28058
mp 28036 28040 28059
gen 28060
mp 219 28030 28061
intro 28062
spec 19951 1 19952
mp 108 28064 3093
mp 187 28065 3093
mp 186 19281 28066
mp 204 28067 3093
mp 13957 19277 28068
intro 28069
dne 28070
intro 28071
intro 28072
gen 28073
gen 28074
mp 215 28063 28075
intro 28076
spec 1773 1 3093
= 13420 1
= 1 133
refl 135
law 28081
subst 28080 135 17 3093 28082
subst 9551 17 135 28083 9616
= 13420 128
+ 112 193
+ 127 6
= 1 28087
= 28087 1
+ 112 302
+ 127 5024
= 28091 1
+ 51 113
+ 51 4011
= 28094 302
refl 28093
law 28096
subst 28095 113 3563 8842 28097
spec 4694 1 4700
subst 28092 28093 8738 28098 28099
= 28087 128
refl 28086
law 28102
subst 28101 193 302 25332 28103
subst 28089 28090 8738 28100 28104
subst 28088 28086 8738 28105 28103
+ 4681 1
+ 3062 5
= 28108 1
spec 5023 1 5030
subst 28109 28093 8738 28098 28110
= 13420 13
refl 736
law 28113
subst 28112 369 4681 5052 28114
subst 28079 28107 8738 28111 28115
subst 28079 8738 28086 28106 28116
subst 28085 193 5 26035 28117
subst 28079 135 17 28084 28118
mp 1738 28078 28119
intro 28120
mp 1775 3093 28121
intro 28122
gen 28123
mp 196 12774 28124
intro 28125
dne 28126
mp 1741 3093 28127
intro 28128
= 112 113
= 1 3573
refl 3571
law 28132
subst 28131 3571 17 3577 28133
subst 28130 0 1 12761 28134
subst 6138 25 5 3093 28135
mp 37 3093 28136
intro 28137
dne 28138
mp 1741 3093 28139
intro 28140
mp 192 28129 28141
intro 28142
dne 28143
mp 1741 3093 28144
intro 28145
gen 28146
mp 107 3093 28147
intro 28148
dne 28149
intro 28150
intro 28151
gen 28152
gen 28153
mp 211 28077 28154
intro 28155
imp 1324 13298
all 28157
imp 206 28158
all 28159
imp 97 89
imp 28161 12694
all 28162
ind 206
mp 97 3093 12725
intro 28165
dne 28166
intro 28167
gen 28168
mp 28163 28164 28169
spec 175 1 3093
spec 174 17 28171
spec 27747 1 3093
= 633 6
imp 28174 89
all 28175
imp 28176 89
imp 706 28177
spec 175 17 3093
spec 28178 1 28179
mp 121 28180 3093
subst 13410 193 5 26035 28181
mp 1741 3093 28182
intro 28183
mp 358 28173 28184
mp 350 28172 28185
subst 27176 193 5 26035 28186
mp 12582 3093 28187
intro 28188
gen 28189
mp 196 12774 28190
intro 28191
dne 28192
mp 13298 3093 28193
intro 28194
spec 97 6 3093
subst 13364 0 1 12761 28196
mp 13298 3093 28197
intro 28198
mp 192 28195 28199
intro 28200
dne 28201
intro 28202
gen 28203
intro 28204
gen 28205
mp 28160 28170 28206
mp 207 28156 28207
intro 28208
imp 28033 89
= 6 193
imp 28211 89
all 28212
imp 28213 89
imp 28210 28214
imp 198 28215
all 28216
imp 900 89
= 0 193
imp 28219 89
all 28220
imp 28221 89
imp 28218 28222
ind 198
mp 900 3093 12728
intro 28225
dne 28226
intro 28227
mp 28223 28224 28228
= 193 193
spec 28212 1 3093
refl 193
law 28232
mp 28230 28231 28233
intro 28234
intro 28235
intro 28236
gen 28237
mp 28217 28229 28238
mp 199 28209 28239
intro 28240
spec 110 1 3093
spec 109 5 28242
subst 5828 5 1 3093 5913
mp 5916 28243 28244
mp 204 19282 28245
mp 13957 19277 28246
intro 28247
intro 28248
gen 28249
gen 28250
mp 190 28241 28251
intro 28252
nz 1
law 28254
= 28031 13990
+ 1 6
= 28257 19319
= 6 0
imp 28258 28259
+ 1 168
= 28261 13
= 168 5
imp 28262 28263
all 28264
spec 46 193 3093
spec 28265 0 28266
spec 28260 5 28267
= 28046 1
= 1 3571
refl 13990
law 28271
subst 28270 13990 5 14198 28272
subst 25274 5 13990 28273 3093
+ 17 5024
= 28275 1
+ 17 302
= 28277 25283
spec 23155 51 23156
spec 28278 1 28279
subst 28276 5026 25271 25281 28280
= 28046 25
subst 28282 193 302 25332 28051
subst 28269 8805 25271 28281 28283
subst 28269 25271 7 25310 28284
subst 28269 7 13990 28274 28285
mp 28256 28268 28286
mp 28033 28255 28287
mp 89 3093 28288
intro 28289
gen 28290
mp 179 3093 28291
intro 28292
dne 28293
intro 28294
gen 28295
mp 182 28253 28296
intro 28297
spec 27452 1 3093
+ 369 5
= 28300 193
subst 6436 25 5 3093 6448
subst 5828 5 25 28302 5913
= 28300 1
+ 51 42
s 25
s 135
= 1 28307
= 28307 1
+ 42 51
+ 5 112
+ 28311 51
= 28312 1
+ 1 3560
spec 8806 17 8808
+ 1 3558
+ 5 3561
= 28317 8
refl 28316
law 28319
subst 28318 3558 3560 3566 28320
+ 28311 1
= 28322 23153
spec 22 17 8818
spec 28323 51 28324
subst 28313 28316 28314 28321 28325
subst 28313 28314 28305 28315 28326
s 42
= 1 28312
+ 42 0
s 28330
+ 28311 0
s 28332
= 28333 193
add0 42
law 28335
refl 28331
law 28337
subst 28334 28330 42 28336 28338
addS 42 0
law 28340
subst 28313 28331 28328 28339 28341
refl 28310
law 28343
subst 28329 28310 28328 28342 28344
= 28307 193
spec 3564 1 3565
refl 28306
law 28348
subst 28346 25 42 28347 28349
subst 28309 28328 28310 28345 28350
subst 28309 28310 28305 28327 28351
subst 28308 28306 28305 28352 28349
+ 4681 5
= 28354 1
+ 51 135
= 28356 302
refl 25283
law 28358
subst 28357 25 42 28347 28359
= 28107 28093
spec 5028 17 5029
spec 28361 1 28362
subst 28355 25283 28305 28360 28363
= 28300 13
refl 169
law 28366
subst 28365 168 3560 3585 28367
subst 28304 25282 28305 28364 28368
subst 28304 28305 28306 28353 28369
subst 28301 25 5 28303 28370
mp 170 28299 28371
intro 28372
mp 27454 3093 28373
intro 28374
gen 28375
mp 107 3093 28376
intro 28377
dne 28378
intro 28379
gen 28380
gen 28381
mp 176 28298 28382
intro 28383
spec 130 1 3093
+ 113 5
= 28386 18
= 15440 113
= 4011 112
imp 28388 28389
= 20489 8
= 12352 5
imp 28391 28392
all 28393
spec 40 113 3093
spec 28394 17 28395
spec 28390 5 28396
+ 4011 17
= 28398 1
+ 1 28311
+ 133 5
= 1 28401
= 28401 1
+ 17 127
+ 28404 5
= 28405 1
+ 5 3563
spec 32 112 23171
+ 17 4011
= 28409 25
refl 23153
law 28411
subst 28410 113 3563 8842 28412
+ 28404 1
+ 17 128
= 28414 28415
spec 9463 112 9464
spec 28416 1 28417
subst 28406 23153 28407 28413 28418
subst 28406 28407 28400 28408 28419
= 28401 13
spec 4686 5 4687
refl 159
law 28423
subst 28421 135 28311 28422 28424
subst 28403 28322 28400 28420 28425
subst 28402 159 28400 28426 28424
+ 3563 5
+ 8740 17
= 28429 1
+ 1 135
+ 5 133
= 28432 8
refl 28431
law 28434
subst 28433 135 28311 28422 28435
spec 8817 5 8819
subst 28430 28431 28400 28436 28437
= 28398 42
refl 28386
law 28440
subst 28439 113 3563 8842 28441
subst 28399 28428 28400 28438 28442
subst 28399 28400 159 28427 28443
subst 28399 159 18 3093 28444
mp 28387 28397 28445
mp 114 28385 28446
intro 28447
mp 132 3093 28448
intro 28449
gen 28450
mp 162 3093 28451
intro 28452
dne 28453
intro 28454
gen 28455
gen 28456
gen 28457
mp 167 28384 28458
intro 28459
+ 7303 1
= 28461 146
imp 28462 89
all 28463
imp 28464 89
+ 16363 1
= 28466 7303
imp 28467 89
all 28468
imp 28469 89
+ 7924 3920
+ 7303 28471
= 28472 146
spec 28468 28471 3093
+ 7253 64
+ 16363 28475
= 28476 7274
= 1 4634
refl 546
law 28479
subst 28478 546 127 3093 28480
subst 8664 127 546 28481 8690
* 4634 5
+ 7253 28483
+ 16363 28484
* 4634 1
= 28485 28486
subst 8665 113 17 3093 8687
subst 9551 17 113 28488 9616
= 28485 1
+ 7924 15871
+ 7272 28491
+ 64 28492
* 546 113
* 4634 4011
= 1 28495
= 28495 1
+ 5 435
* 28498 3563
+ 17 583
* 28500 8740
= 28501 1
+ 64 7924
+ 7272 15871
+ 28503 28504
+ 7257 7253
+ 11803 15887
+ 28506 28507
= 28508 1
+ 7924 28504
+ 64 28510
+ 7253 28507
+ 7257 28512
= 28513 16604
+ 7253 22827
+ 11803 9458
= 28515 28516
spec 25721 7272 25722
spec 28517 15871 28518
refl 28511
law 28520
subst 28514 28510 28492 28519 28521
+ 28506 1
= 28523 27952
spec 17483 7924 17484
spec 28524 28504 28525
subst 28509 28511 28493 28522 28526
* 5 3563
* 435 3563
+ 28528 28529
* 17 8740
* 583 8740
+ 28531 28532
= 28533 1
+ 28503 28529
+ 28506 28532
= 28536 28523
= 28532 1
+ 6690 7303
+ 7330 16363
= 28540 1
+ 7272 7303
+ 11803 16363
= 28543 22827
refl 28542
law 28545
subst 28544 7303 15871 16366 28546
+ 1 16363
= 28540 28548
refl 28539
law 28550
subst 28549 6690 7272 16410 28551
subst 28541 28542 28504 28547 28552
* 583 8
+ 7330 8013
= 28554 28555
spec 10030 1 10031
spec 28556 112 28557
subst 28538 28539 28504 28553 28558
refl 28535
law 28560
subst 28537 28529 28504 28559 28561
+ 1 28532
= 28533 28563
= 28531 1
+ 59 7924
+ 69 7253
= 28567 9483
refl 28566
law 28569
subst 28568 59 64 16614 28570
spec 72 112 17013
subst 28565 28566 28503 28571 28572
refl 28530
law 28574
subst 28564 28528 28503 28573 28575
subst 28534 28535 28505 28562 28576
* 28500 1
+ 70 8013
= 28578 28579
spec 9507 435 9508
spec 28580 3563 28581
subst 28502 28530 28505 28577 28582
subst 28502 28505 28493 28527 28583
* 28498 113
* 28500 4011
= 28586 28578
refl 28585
law 28588
subst 28587 113 3563 8842 28589
* 1 4011
= 28495 28591
spec 15214 5 15215
refl 28494
law 28594
subst 28592 546 28498 28593 28595
subst 28497 28585 28499 28590 28596
subst 28497 28499 28493 28584 28597
subst 28496 28494 28493 28598 28595
+ 7272 7924
+ 64 28600
+ 15871 28601
+ 11803 7253
+ 7257 28603
+ 15887 28604
= 28605 1
+ 15871 28600
+ 64 28607
+ 15887 28603
+ 7257 28609
= 28610 16604
= 28609 1
+ 15871 7924
+ 7272 28613
+ 15887 7253
+ 11803 28615
= 28616 22827
+ 15887 1
+ 1 15887
= 28618 28619
spec 15 15871 3093
spec 28620 7924 28621
refl 28614
law 28623
subst 28617 28613 28491 28622 28624
+ 15887 22827
+ 11803 28618
= 28626 28627
+ 9803 8
+ 9803 1
+ 5 28630
= 28629 28631
all 28632
spec 34 15871 3093
spec 28633 7272 28634
spec 28628 7924 28635
subst 28612 28614 28492 28625 28636
refl 28608
law 28638
subst 28611 28607 28492 28637 28639
+ 15887 16604
+ 7257 28618
= 28641 28642
spec 28633 64 28634
spec 28643 28600 28644
subst 28606 28608 28493 28640 28645
* 546 1
+ 7924 28647
+ 15871 28648
+ 15887 28484
= 28650 28618
= 28484 1
+ 64 7272
+ 7924 28653
+ 7257 11803
+ 7253 28655
= 28656 1
+ 7924 7272
+ 64 28658
+ 7253 11803
+ 7257 28660
= 28661 16604
spec 25561 7272 25562
refl 28659
law 28664
subst 28662 28658 28600 28663 28665
spec 27953 7272 27954
subst 28657 28659 28601 28666 28667
= 28484 9458
= 28483 1
* 28498 1
* 28500 5
= 28672 1
+ 59 6690
+ 69 7330
= 28675 1
+ 64 6690
+ 7257 7330
= 28678 16604
refl 28677
law 28680
subst 28679 6690 7272 16410 28681
= 28675 17027
refl 28674
law 28684
subst 28683 59 64 16614 28685
subst 28676 28677 28653 28682 28686
spec 28580 1 28581
subst 28673 28674 28653 28687 28688
= 28483 64
refl 28647
law 28691
subst 28690 546 28498 28593 28692
subst 28670 28671 28653 28689 28693
refl 28648
law 28695
subst 28669 28647 28653 28694 28696
subst 28652 28654 28601 28668 28697
refl 28649
law 28699
subst 28651 28648 28601 28698 28700
+ 1 28484
= 28485 28702
+ 7303 28648
refl 28704
law 28705
subst 28703 7303 15871 16366 28706
subst 28490 28649 28602 28701 28707
subst 28490 28602 28493 28646 28708
subst 28490 28493 28494 28599 28709
subst 28487 113 17 28489 28710
subst 28477 546 127 28482 28711
mp 28473 28474 28712
intro 28713
mp 28470 3093 28714
intro 28715
gen 28716
mp 116 3093 28717
intro 28718
dne 28719
mp 28465 3093 28720
intro 28721
gen 28722
mp 131 3093 28723
intro 28724
dne 28725
intro 28726
intro 28727
gen 28728
gen 28729
gen 28730
gen 28731
mp 158 28460 28732
intro 28733
+ 1043 1
= 28735 133
imp 28736 89
all 28737
imp 28738 89
+ 7354 1
= 28740 1043
imp 28741 89
all 28742
imp 28743 89
+ 1043 8
= 28745 133
spec 28742 8 3093
+ 7354 18
= 28748 3563
+ 4634 1
= 28748 28750
= 28748 1
+ 112 435
+ 5 28753
+ 1 28754
+ 546 113
+ 4634 4011
= 1 28757
= 28757 1
+ 28498 3563
+ 28500 8740
= 28761 1
+ 1 28753
+ 5 28763
spec 32 28753 23171
+ 435 3563
+ 5 28766
+ 583 8740
+ 17 28768
= 28769 25
= 28768 1
+ 1 1043
+ 5 7354
= 28773 8
spec 15214 112 15215
refl 28772
law 28776
subst 28774 1043 28753 28775 28777
spec 15112 1 15113
spec 11007 112 28779
subst 28771 28772 28763 28778 28780
refl 28767
law 28782
subst 28770 28766 28763 28781 28783
+ 28500 1
+ 17 1114
= 28785 28786
spec 9463 435 9464
spec 28787 3563 28788
subst 28762 28767 28764 28784 28789
subst 28762 28764 28755 28765 28790
+ 28498 113
+ 28500 4011
= 28793 28785
refl 28792
law 28795
subst 28794 113 3563 8842 28796
+ 1 4011
= 28757 28798
refl 28756
law 28800
subst 28799 546 28498 28593 28801
subst 28759 28792 28760 28797 28802
subst 28759 28760 28755 28791 28803
subst 28758 28756 28755 28804 28801
+ 28753 13
+ 127 583
+ 28807 9450
= 28808 1
+ 1 28498
+ 112 28810
+ 5 28500
+ 127 28812
= 28813 1
+ 112 28498
+ 1 28815
+ 127 28500
+ 5 28817
= 28818 8
+ 127 25
= 28820 28415
spec 4698 5 4699
spec 28821 435 28822
refl 28816
law 28824
subst 28819 28815 28754 28823 28825
spec 8751 28498 23313
subst 28814 28816 28755 28826 28827
+ 435 13
+ 112 28829
+ 583 9450
+ 127 28831
= 28832 128
= 28831 1
+ 1 546
+ 5 4634
= 28836 8
refl 28835
law 28838
subst 28837 546 28498 28593 28839
spec 11007 5 28779
subst 28834 28835 28810 28840 28841
refl 28830
law 28843
subst 28833 28829 28810 28842 28844
+ 28807 1
+ 127 1114
= 28846 28847
+ 546 1
= 28849 4695
all 28850
spec 23 112 3093
spec 28851 435 28852
spec 28848 13 28853
subst 28809 28830 28811 28845 28854
subst 28809 28811 28755 28828 28855
+ 28753 8
+ 28807 18
= 28858 28846
refl 28857
law 28860
subst 28859 8 13 23113 28861
+ 1 18
= 28748 28863
refl 28745
law 28865
subst 28864 1043 28753 28775 28866
subst 28752 28857 28806 28862 28867
subst 28752 28806 28755 28856 28868
subst 28752 28755 28756 28805 28869
subst 28751 113 17 28489 28870
subst 28749 546 127 28482 28871
mp 28746 28747 28872
intro 28873
mp 28744 3093 28874
intro 28875
gen 28876
mp 116 3093 28877
intro 28878
dne 28879
mp 28739 3093 28880
intro 28881
gen 28882
mp 131 3093 28883
intro 28884
dne 28885
intro 28886
intro 28887
gen 28888
gen 28889
gen 28890
gen 28891
mp 145 28734 28892
intro 28893
= 8749 17
spec 2830 8 3093
+ 435 18
= 28897 1
= 28897 13
= 1 12352
subst 28900 4011 112 3093 20608
subst 6694 112 4011 28901 7249
+ 1 8740
+ 12352 5
= 1 28904
= 28904 1
+ 20772 5
= 28907 1
+ 5 4685
spec 32 127 23171
+ 17 546
= 28911 25
spec 17463 1 17464
refl 8750
law 28914
subst 28912 128 4685 28913 28915
+ 20772 1
+ 17 2148
= 28917 28918
spec 9463 127 9464
spec 28919 1 28920
subst 28908 8750 28909 28916 28921
subst 28908 28909 28903 28910 28922
= 28904 13
spec 17463 5 17464
refl 15440
law 28926
subst 28924 4011 8740 28925 28927
subst 28906 8816 28903 28923 28928
subst 28905 15440 28903 28929 28927
+ 127 13
+ 435 9450
= 28932 1
+ 5 12352
= 28934 8
refl 28798
law 28936
subst 28935 4011 8740 28925 28937
spec 11008 1 11009
spec 4697 5 28939
subst 28933 28798 28903 28938 28940
= 28897 2148
refl 8749
law 28943
subst 28942 8 13 23113 28944
subst 28898 28931 28903 28941 28945
subst 28898 28903 15440 28930 28946
subst 28899 4011 112 28902 28947
subst 28898 113 17 28489 28948
mp 28895 28896 28949
intro 28950
mp 2832 3093 28951
intro 28952
gen 28953
mp 116 3093 28954
intro 28955
dne 28956
mp 6307 3093 28957
intro 28958
gen 28959
mp 116 3093 28960
intro 28961
dne 28962
intro 28963
intro 28964
gen 28965
gen 28966
gen 28967
mp 126 28894 28968
intro 28969
spec 106 0 3093
= 3571 1
subst 28972 5 1 3093 14198
mp 19327 28971 28973
intro 28974
intro 28975
gen 28976
gen 28977
mp 111 28970 28978
intro 28979
= 25316 193
spec 100 51 3093
= 1 6
subst 28983 193 302 25332 28233
subst 25320 302 193 28984 25318
mp 28981 28982 28985
intro 28986
gen 28987
mp 103 28980 28988
intro 28989
spec 95 1 3093
spec 3 1 3093
mp 3 28991 28992
intro 28993
gen 28994
mp 98 28990 28995
intro 28996
= 19319 1
spec 90 0 3093
mp 28998 28999 19333
intro 29000
gen 29001
mp 93 28997 29002
intro 29003
* 69 193
* 17 221
= 29005 29006
imp 84 29007
all 29008
* 5 12117
= 1010 29010
ind 84
* 69 0
= 29013 1
* 5 0
* 17 0
= 29016 70
= 1 29015
mul0 1
law 29019
refl 12117
law 29021
subst 29018 12117 0 29020 29022
refl 29015
law 29024
subst 29017 0 12117 29023 29025
= 1 29016
mul0 5
law 29028
subst 29027 29015 0 29029 29025
subst 9729 29015 29010 29026 29030
mul0 59
law 29032
subst 29014 0 29010 29031 29033
mp 29011 29012 29034
* 419 6
= 29036 1
+ 82 69
* 419 5
+ 29039 419
= 29040 1
+ 83 69
+ 25958 419
= 29043 1
+ 59 5
* 17 29045
+ 69 17
* 112 29047
= 29048 324
= 1 27833
mulS 5 1
law 29051
refl 221
law 29053
subst 29050 221 29045 29052 29054
refl 29046
law 29056
subst 29049 29045 221 29055 29057
= 1 29048
+ 69 1
* 112 29060
+ 25958 324
= 29061 29062
spec 7965 59 7966
spec 29063 5 29064
subst 29059 29046 29042 29065 29057
subst 29044 29046 29006 29058 29066
= 29040 25085
refl 29038
law 29069
subst 29068 82 83 3093 29070
subst 29041 29042 29006 29067 29071
mulS 69 1
law 29073
subst 29037 29038 29006 29072 29074
intro 29075
gen 29076
mp 29009 29035 29077
gen 29078
gen 29079
mp 87 29004 29080
intro 29081
* 2057 5
= 29083 1
* 1 18
* 5 2057
= 29086 1
+ 7906 64
+ 7924 7257
= 29089 1
+ 70 64
+ 148 7257
= 29092 8641
spec 66 1 3093
spec 65 5 29094
refl 29091
law 29096
subst 29093 64 59 29095 29097
= 29089 27911
spec 65 17 29094
refl 29088
law 29101
subst 29099 7906 70 29100 29102
subst 29090 29091 77 29098 29103
* 5 113
+ 7924 59
= 29105 29106
spec 73 17 7986
spec 29107 5 29108
subst 29087 29088 77 29104 29109
* 2057 1
* 1 2057
= 29111 29112
spec 66 18 3093
spec 29113 1 29114
subst 29084 29085 77 29110 29115
gen 29116
gen 29117
gen 29118
mp 81 29082 29119
intro 29120
* 17 28031
+ 69 220
= 29122 29123
imp 72 29124
all 29125
* 5 19319
+ 59 29015
= 29127 29128
ind 72
* 17 13990
= 29131 1
= 69 1
+ 59 0
+ 69 0
= 29135 29060
refl 29134
law 29137
subst 29136 0 29015 29030 29138
= 1 29135
add0 59
law 29141
subst 29140 29134 59 29142 29138
subst 29133 29134 29128 29139 29143
= 29131 70
refl 29127
law 29146
subst 29145 19319 1 19333 29147
subst 29132 59 29128 29144 29148
mp 29129 29130 29149
* 112 28046
= 29151 1
* 17 9
* 112 28044
= 29154 1
+ 68 17
* 112 18
+ 29157 112
= 29158 1
+ 71 17
+ 419 148
+ 29161 112
= 29162 1
+ 70 17
+ 69 29164
+ 148 112
+ 419 29166
+ 419 1
= 29167 29168
mulS 17 1
law 29170
subst 27753 220 29164 29171 27755
refl 29165
law 29173
subst 29169 29164 220 29172 29174
+ 29161 1
+ 419 8641
= 29176 29177
+ 5826 5
+ 29179 1
+ 5826 8
= 29180 29181
all 29182
spec 23 69 3093
spec 29183 70 29184
spec 29178 17 29185
subst 29163 29165 29123 29175 29186
= 29158 3563
refl 29156
law 29189
subst 29188 68 71 3093 29190
subst 29159 29160 29123 29187 29191
mulS 17 8
law 29193
subst 29155 29156 29123 29192 29194
= 29151 324
refl 29122
law 29197
subst 29196 28031 9 28049 29198
subst 29152 29153 29123 29195 29199
intro 29200
gen 29201
mp 29126 29150 29202
gen 29203
gen 29204
mp 75 29121 29205
intro 29206
= 221 26817
imp 65 29208
all 29209
= 12117 48
ind 65
= 29015 1
subst 29213 0 48 9651 29020
mp 29211 29212 29214
= 27833 1
= 29047 1
+ 64 5
= 1 19967
spec 62 1 3093
spec 61 5 29220
refl 26817
law 29222
subst 29219 26817 29218 29221 29223
= 29047 42
refl 29045
law 29226
subst 29225 59 64 3093 29227
subst 29217 29218 26817 29224 29228
subst 29216 29045 26817 29229 29052
intro 29230
gen 29231
mp 29210 29215 29232
gen 29233
mp 67 29207 29234
intro 29235
* 6 193
+ 221 193
= 29237 29238
imp 61 29239
all 29240
+ 12117 0
= 26940 29242
ind 61
= 26944 1
+ 29015 0
= 1 29246
add0 12117
law 29248
refl 29242
law 29250
subst 29247 29242 12117 29249 29251
subst 9729 12117 29242 29252 29023
subst 29245 0 29242 29253 26948
mp 29243 29244 29254
* 168 6
= 29256 1
+ 267 168
= 29258 1
+ 60 6
+ 69 5
+ 29261 168
= 29262 1
+ 60 5
s 29264
+ 29261 17
s 29266
= 29267 1
+ 29045 1
s 29269
+ 29047 5
s 29271
= 29272 1
+ 29045 193
+ 29047 6
= 29275 28257
refl 29274
law 29277
subst 29276 29045 221 29055 29278
= 1 29275
addS 29045 1
law 29281
subst 29280 29274 29270 29282 29278
subst 29273 29274 29238 29279 29283
= 29267 193
+ 29261 1
+ 29060 5
= 29286 29287
+ 516 1
+ 29168 5
= 29289 29290
all 29291
spec 29 59 3093
spec 29292 1 29293
spec 29288 5 29294
refl 29265
law 29296
subst 29285 29264 29269 29295 29297
subst 29268 29270 29238 29284 29298
addS 60 5
law 29300
subst 29263 29265 29238 29299 29301
= 29258 28261
subst 29303 58 60 3093 27064
subst 29259 29260 29238 29302 29304
mulS 6 1
law 29306
subst 29257 27062 29238 29305 29307
intro 29308
gen 29309
mp 29241 29255 29310
gen 29311
mp 63 29236 29312
intro 29313
* 51 193
= 29315 193
imp 56 29316
all 29317
* 51 0
= 29319 0
ind 56
mul0 51
law 29322
mp 29320 29321 29323
* 51 6
= 29325 1
+ 55 51
+ 233 51
= 29328 1
+ 55 0
s 29330
+ 233 0
s 29332
= 29333 1
s 55
= 234 193
refl 29335
law 29337
subst 29336 55 1 3093 29338
= 29333 193
add0 55
law 29341
refl 29331
law 29343
subst 29340 29330 55 29342 29344
subst 29334 29335 193 29339 29345
addS 55 0
law 29347
subst 29329 29331 193 29346 29348
mulS 51 1
law 29350
subst 29326 29327 193 29349 29351
intro 29352
gen 29353
mp 29318 29324 29354
mp 57 29314 29355
intro 29356
= 7975 1
+ 12117 1
+ 29015 5
= 29360 1
= 29360 13
refl 29359
law 29363
subst 29362 12117 0 29020 29364
subst 29361 2 1 28992 29365
mulS 1 0
law 29367
subst 29358 29359 1 29366 29368
gen 29369
mp 54 29357 29370
intro 29371
* 0 193
= 29373 0
imp 49 29374
all 29375
* 0 0
= 29377 0
ind 49
mul0 0
law 29380
mp 29378 29379 29381
* 0 6
= 29383 1
+ 48 0
+ 9618 0
= 29386 1
add0 48
law 29388
subst 29387 48 0 3093 29389
mulS 0 1
law 29391
subst 29384 29385 0 29390 29392
intro 29393
gen 29394
mp 29376 29382 29395
mp 50 29372 29396
intro 29397
= 113 25
imp 29399 13402
= 128 8
imp 29401 27766
all 29402
spec 40 17 3093
spec 29403 5 29404
spec 29400 1 29405
= 28311 1
spec 14 5 25317
subst 29407 13 8 29408 3093
subst 5097 42 8 29409 28347
mp 36 29406 29410
intro 29411
gen 29412
gen 29413
gen 29414
mp 47 29398 29415
intro 29416
+ 17 193
= 29418 28031
imp 29419 37
imp 38 29420
all 29421
= 13990 19319
imp 29423 104
ind 38
subst 28972 19319 1 19333 3093
subst 3096 13990 1 29426 28273
intro 29427
mp 29424 29425 29428
= 28306 9
inj 25 8
law 29431
+ 112 6
= 29433 1
subst 29434 28031 9 28049 3093
= 1 29433
addS 17 1
law 29437
refl 29418
law 29439
subst 29436 29418 28306 29438 29440
subst 28309 29418 9 29435 29441
mp 29430 29432 29442
mp 36 3093 29443
intro 29444
intro 29445
gen 29446
mp 29422 29429 29447
gen 29448
gen 29449
mp 41 29417 29450
intro 29451
+ 112 18
= 29453 1
+ 2057 5
= 29455 1
+ 9450 1
+ 3687 1
= 29458 23559
spec 9463 17 9464
spec 29459 1 29460
= 29455 13
refl 19
law 29463
subst 29462 18 9450 9520 29464
subst 29456 29457 31 29461 29465
= 1 29455
= 12478 23558
spec 15442 5 15443
spec 29468 1 29469
subst 29467 19 20 29470 29464
subst 29454 19 31 29466 29471
gen 29472
gen 29473
gen 29474
mp 35 29452 29475
intro 29476
+ 17 13
+ 135 17
= 1 29479
spec 15442 1 15443
spec 9462 5 29481
refl 26
law 29483
subst 29480 26 29478 29482 29484
= 29453 113
refl 20
law 29487
subst 29486 8 13 23113 29488
subst 29454 29478 26 29485 29489
subst 29456 20 26 29490 29470
gen 29491
gen 29492
gen 29493
mp 30 29477 29494
intro 29495
+ 18 193
+ 17 28031
= 29497 29498
imp 21 29499
all 29500
+ 8 0
+ 5 19319
= 29502 29503
ind 21
+ 18 0
= 29506 1
= 1 13990
refl 19319
law 29509
subst 29508 19319 1 19333 29510
subst 6427 1 19319 29511 13838
add0 8
law 29513
subst 29507 8 29503 29512 29514
mp 29504 29505 29515
+ 2057 6
= 29517 1
s 19
s 29455
= 29520 1
s 20
s 29453
= 29523 1
+ 17 9
+ 112 28044
= 29526 113
refl 29525
law 29528
subst 29527 9 28031 28052 29529
= 1 29526
addS 17 8
law 29532
subst 29531 29525 29522 29533 29529
subst 29524 29525 29498 29530 29534
= 29520 193
refl 29519
law 29537
subst 29536 19 20 3093 29538
subst 29521 29522 29498 29535 29539
addS 18 1
law 29541
subst 29518 29519 29498 29540 29542
intro 29543
gen 29544
mp 29501 29516 29545
gen 29546
gen 29547
mp 24 29496 29548
intro 29549
= 28031 25266
imp 14 29551
all 29552
= 19319 2
ind 14
= 1 18907
refl 2
law 29557
subst 29556 2 1 28992 29558
subst 19327 1 2 29559 19333
mp 29554 29555 29560
s 13
= 1 25269
spec 11 1 3093
spec 10 5 29564
subst 29563 25266 29562 29565 25334
= 28044 193
refl 9
law 29568
subst 29567 8 13 3093 29569
subst 28045 29562 25266 29566 29570
subst 28269 9 25266 29571 28049
intro 29572
gen 29573
mp 29553 29561 29574
gen 29575
mp 16 29550 29576
intro 29577
+ 6 193
s 28031
= 29579 29580
imp 10 29581
all 29582
+ 193 0
= 29584 25321
ind 10
+ 6 0
= 29587 1
subst 28211 1 19319 29511 28233
add0 193
law 29590
subst 29588 193 25321 29589 29591
mp 29585 29586 29592
+ 168 6
= 29594 1
s 7
s 25272
= 29597 1
s 9
s 28044
= 29600 193
refl 29599
law 29602
subst 29601 9 28031 28052 29603
= 29597 193
refl 29596
law 29606
subst 29605 7 9 3093 29607
subst 29598 29599 29580 29604 29608
addS 6 1
law 29610
subst 29595 29596 29580 29609 29611
intro 29612
gen 29613
mp 29583 29593 29614
gen 29615
mp 12 29578 29616
intro 29617
+ 0 193
= 29619 193
imp 3 29620
all 29621
+ 0 0
= 29623 0
ind 3
mp 29624 29625 13901
+ 0 6
= 29627 1
s 2
s 18907
= 29630 193
refl 29629
law 29632
subst 29631 2 1 3093 29633
addS 0 1
law 29635
subst 29628 29629 193 29634 29636
intro 29637
gen 29638
mp 29622 29626 29639
mp 4 29618 29640"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (0 + (Nat.succ n0))) → False)) → False) → (((Nat.succ 0) + n4) = (0 + (Nat.succ n0)))) → ((((∀ n5 : Nat, ((((0 + (Nat.succ n0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n0) + n5) = n4) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (0 + (Nat.succ n0)))) → (((Nat.succ 0) + n4) = (0 + (Nat.succ n0)))) ∧ ((∃ n5 : Nat, (((0 + (Nat.succ n0)) + n5) = (Nat.succ 0))) → (n4 = 0))) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n0) + n5) = n4) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))))) ∧ (n1 = (n2 * n3)))))) → (n1 = 0)))) :=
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
