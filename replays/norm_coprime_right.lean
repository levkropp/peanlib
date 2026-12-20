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
  peanis_table% "v n3
v n1
* 0 1
v n2
v n0
* 3 4
z
s 6
+ 5 7
= 2 8
* 1 4
v n5
= 10 11
bot
imp 12 13
all 14
imp 15 13
v n4
= 10 17
imp 18 13
all 19
imp 20 13
v n6
= 10 22
imp 23 13
all 24
imp 25 13
= 10 3
imp 27 13
all 28
imp 29 13
imp 16 30
imp 26 31
all 32
imp 33 13
imp 21 34
imp 35 13
imp 36 13
imp 16 37
imp 38 13
= 4 7
imp 39 40
all 41
imp 9 42
all 43
all 44
all 45
all 46"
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
= 55 5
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
* 132 17
+ 138 1
* 117 5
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
+ 117 5
+ 151 1
= 152 18
imp 153 89
all 154
imp 155 89
imp 156 122
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 89
all 164
imp 165 89
imp 113 166
all 167
all 168
= 7 5
imp 170 89
all 171
imp 172 89
imp 173 89
all 174
= 1 0
imp 176 89
s 1
= 5 178
imp 179 89
all 180
imp 181 89
imp 177 182
all 183
imp 113 89
= 8 17
imp 186 89
all 187
imp 188 89
imp 185 189
all 190
all 191
imp 109 89
= 162 5
imp 194 89
all 195
imp 196 89
imp 193 197
imp 113 198
all 199
all 200
imp 189 109
imp 113 202
all 203
all 204
+ 51 1
= 206 5
imp 207 89
all 208
imp 209 89
= 25 69
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
= 70 5
imp 218 89
all 219
imp 220 89
imp 177 113
imp 221 222
all 223
all 224
= 48 5
imp 226 89
all 227
imp 228 89
imp 229 176
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 109
imp 221 236
all 237
all 238
= 70 132
imp 240 89
all 241
imp 242 89
= 70 117
imp 244 89
all 245
imp 246 89
v n5
= 59 248
imp 249 89
all 250
imp 251 89
= 59 132
imp 253 89
all 254
imp 255 89
= 59 117
imp 257 89
all 258
imp 259 89
imp 256 260
imp 252 261
all 262
imp 263 89
imp 247 264
imp 265 89
imp 266 89
imp 243 267
imp 268 89
imp 256 235
imp 252 270
all 271
imp 272 89
imp 260 273
imp 274 89
imp 275 89
imp 256 276
imp 277 89
imp 278 109
imp 269 279
all 280
all 281
all 282
all 283
imp 260 235
imp 256 285
all 286
imp 287 89
imp 235 288
imp 289 89
imp 290 89
imp 260 291
imp 292 89
imp 260 270
all 294
imp 295 89
imp 260 296
imp 297 89
imp 298 89
imp 235 299
imp 300 89
imp 293 301
all 302
all 303
all 304
= 8 0
imp 306 89
all 307
imp 308 89
imp 309 176
all 310
* 117 1
= 312 17
imp 313 89
all 314
imp 315 89
= 312 18
imp 317 89
all 318
imp 319 89
= 312 5
imp 321 89
all 322
imp 323 89
imp 320 324
imp 316 325
all 326
all 327
all 328
= 312 69
imp 330 89
all 331
imp 332 89
imp 316 333
all 334
all 335
all 336
* 248 1
= 338 132
imp 339 89
all 340
imp 341 89
= 338 117
imp 343 89
all 344
imp 345 89
+ 140 132
= 70 347
v n6
= 59 349
imp 350 89
all 351
imp 352 89
imp 256 353
imp 252 354
all 355
imp 356 89
imp 346 357
imp 358 89
imp 359 89
imp 342 360
imp 361 89
imp 348 362
imp 346 363
imp 342 364
all 365
all 366
all 367
all 368
all 369
= 55 248
imp 371 89
all 372
imp 373 89
= 55 132
imp 375 89
all 376
imp 377 89
= 59 51
imp 379 89
all 380
imp 381 89
imp 252 382
imp 353 383
all 384
imp 385 89
imp 378 386
imp 387 89
imp 388 89
imp 374 389
imp 390 89
imp 252 235
imp 353 392
all 393
imp 394 89
imp 256 395
imp 396 89
imp 397 89
imp 252 398
imp 399 89
= 70 349
imp 401 89
all 402
imp 403 89
= 70 248
imp 405 89
all 406
imp 407 89
v n7
= 59 409
imp 410 89
all 411
imp 412 89
imp 353 260
imp 413 414
all 415
imp 416 89
imp 408 417
imp 418 89
imp 419 89
imp 404 420
imp 421 89
imp 353 235
imp 413 423
all 424
imp 425 89
imp 252 426
imp 427 89
imp 428 89
imp 353 429
imp 430 89
imp 431 109
imp 422 432
= 70 409
imp 434 89
all 435
imp 436 89
v n8
= 59 438
imp 439 89
all 440
imp 441 89
imp 413 260
imp 442 443
all 444
imp 445 89
imp 404 446
imp 447 89
imp 448 89
imp 437 449
imp 450 89
imp 413 235
imp 442 452
all 453
imp 454 89
imp 353 455
imp 456 89
imp 457 89
imp 413 458
imp 459 89
imp 460 109
imp 451 461
all 462
= 70 438
imp 464 89
all 465
imp 466 89
v n9
= 59 468
imp 469 89
all 470
imp 471 89
imp 472 261
all 473
imp 474 89
imp 247 475
imp 476 89
imp 477 89
imp 467 478
imp 479 89
imp 472 270
all 481
imp 482 89
imp 260 483
imp 484 89
imp 485 89
imp 442 486
imp 487 89
imp 488 109
imp 480 489
all 490
all 491
hyp
spec 283 132 493
spec 492 117 494
spec 463 1 495
spec 433 51 496
mp 400 497 493
imp 353 382
imp 252 499
all 500
imp 501 89
imp 374 502
imp 503 89
imp 504 89
imp 378 505
imp 506 89
imp 353 452
all 508
imp 509 89
imp 353 510
imp 511 89
imp 512 89
imp 252 513
imp 514 89
imp 515 431
imp 413 285
all 517
imp 518 89
imp 235 519
imp 520 89
imp 521 89
imp 353 522
imp 523 89
imp 260 452
all 525
imp 526 89
imp 353 527
imp 528 89
imp 529 89
imp 235 530
imp 531 89
imp 524 532
all 533
spec 304 117 493
spec 534 132 535
spec 516 51 536
+ 140 51
= 138 538
= 55 349
imp 540 89
all 541
imp 542 89
+ 138 51
= 338 544
imp 413 382
imp 353 546
all 547
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 374 552
imp 553 89
imp 545 554
imp 543 555
imp 374 556
= 55 409
imp 558 89
all 559
imp 560 89
* 349 1
* 248 5
+ 563 51
= 562 564
imp 442 382
imp 413 566
all 567
imp 568 89
imp 561 569
imp 570 89
imp 571 89
imp 543 572
imp 573 89
imp 565 574
imp 561 575
imp 543 576
all 577
= 55 117
imp 579 89
all 580
imp 581 89
* 349 5
+ 583 51
= 70 584
imp 256 382
imp 442 586
all 587
imp 588 89
imp 582 589
imp 590 89
imp 591 89
imp 561 592
imp 593 89
imp 585 594
imp 582 595
imp 561 596
all 597
all 598
= 70 538
imp 252 586
all 601
imp 602 89
imp 582 603
imp 604 89
imp 605 89
imp 378 606
imp 607 89
imp 600 608
imp 582 609
imp 378 610
all 611
all 612
all 613
spec 369 51 493
spec 614 117 615
spec 599 132 616
spec 578 5 617
spec 557 17 618
spec 92 117 493
mp 378 619 620
spec 92 132 493
mp 374 621 622
mp 539 623 493
mp 507 537 624
mp 391 498 625
intro 626
gen 627
intro 628
gen 629
gen 630
gen 631
gen 632
intro 633
mp 342 493 493
mp 346 493 493
* 248 117
+ 637 349
= 59 638
imp 639 89
all 640
imp 641 89
= 59 637
imp 643 89
all 644
imp 645 89
* 349 132
= 70 647
imp 648 89
all 649
imp 650 89
+ 647 5
= 70 652
imp 653 89
all 654
imp 655 89
imp 656 221
imp 651 657
spec 328 1 493
spec 327 138 659
spec 658 248 660
= 70 583
imp 662 89
all 663
imp 664 89
imp 404 665
spec 336 1 493
spec 335 132 667
spec 666 17 668
mp 252 669 493
mp 646 661 670
+ 138 248
= 70 563
imp 673 89
all 674
imp 675 89
imp 408 676
spec 335 117 667
spec 677 5 678
mp 256 679 493
subst 221 140 672 493 680
mp 642 671 681
intro 682
intro 683
gen 684
mp 356 636 685
intro 686
mp 359 635 687
intro 688
intro 689
intro 690
intro 691
gen 692
gen 693
gen 694
gen 695
gen 696
mp 370 634 697
intro 698
* 132 1
* 117 17
= 700 701
imp 702 89
all 703
imp 704 89
* 117 64
= 706 69
spec 703 64 493
* 5 17
* 132 709
= 710 1
* 312 5
* 132 5
* 713 17
* 1 17
= 714 715
refl 712
law 717
subst 716 312 17 493 718
= 1 714
* 713 1
* 132 59
= 721 722
* 563 1
* 248 59
= 724 725
all 726
spec 86 117 493
spec 727 1 728
spec 723 5 729
subst 720 712 706 730 718
subst 711 712 69 719 731
mp 707 708 732
intro 733
mp 705 493 734
intro 735
gen 736
mp 315 493 737
intro 738
dne 739
intro 740
gen 741
gen 742
gen 743
mp 337 699 744
intro 745
= 700 17
imp 747 89
all 748
imp 749 89
+ 117 17
= 700 751
imp 752 89
all 753
+ 132 117
+ 755 1
= 756 132
imp 757 89
all 758
imp 759 89
= 17 0
= 562 5
imp 762 89
all 763
imp 764 89
= 1 117
refl 17
law 767
subst 766 17 0 493 768
spec 97 132 493
subst 765 0 17 769 770
intro 771
= 118 0
imp 773 89
all 774
imp 775 89
spec 310 17 493
+ 117 132
+ 778 1
+ 0 132
= 779 780
imp 781 89
all 782
imp 783 89
+ 132 5
+ 785 1
+ 0 5
= 786 787
imp 788 89
all 789
imp 790 89
= 133 0
imp 792 89
all 793
imp 794 89
imp 791 795
+ 248 5
+ 797 1
= 798 18
imp 799 89
all 800
imp 801 89
+ 248 1
= 803 17
imp 804 89
all 805
imp 806 89
imp 802 807
all 808
spec 159 17 493
spec 809 0 810
spec 796 117 811
= 756 780
imp 813 89
all 814
imp 815 89
= 779 755
imp 817 89
all 818
imp 819 89
+ 132 248
+ 821 1
+ 248 132
= 822 823
imp 824 89
all 825
imp 826 89
+ 823 1
= 828 5
imp 829 89
all 830
imp 831 89
= 822 5
imp 833 89
all 834
imp 835 89
imp 832 836
imp 827 837
+ 0 117
+ 248 349
+ 840 1
= 841 17
imp 842 89
all 843
imp 844 89
= 841 5
imp 846 89
all 847
imp 848 89
imp 113 849
imp 845 850
all 851
+ 17 117
spec 130 853 493
spec 852 751 854
spec 838 839 855
= 853 751
= 778 1
imp 858 836
spec 115 853 493
spec 859 751 860
= 1 755
+ 1 132
= 133 863
spec 15 117 493
spec 864 17 865
refl 751
law 867
subst 862 751 853 866 868
mp 857 861 869
mp 820 856 870
= 133 780
imp 872 89
all 873
imp 874 89
= 828 248
imp 876 89
all 877
imp 878 89
= 803 5
imp 880 89
all 881
imp 882 89
imp 883 832
imp 879 884
+ 349 248
+ 886 1
= 887 17
imp 888 89
all 889
imp 890 89
= 887 5
imp 892 89
all 893
imp 894 89
imp 113 895
imp 891 896
all 897
spec 130 751 493
spec 898 117 899
spec 885 839 900
mp 760 901 493
= 117 839
= 132 1
imp 904 883
spec 115 117 493
spec 905 839 906
= 1 780
spec 3 117 493
refl 839
law 910
subst 908 839 117 909 911
mp 903 907 912
mp 875 902 913
mp 816 871 914
mp 784 812 915
mp 776 777 916
mp 761 772 917
intro 918
+ 563 1
= 920 132
imp 921 89
all 922
imp 923 89
= 756 563
imp 925 89
all 926
imp 927 89
* 349 17
= 828 929
imp 930 89
all 931
imp 932 89
+ 929 1
= 934 5
imp 935 89
all 936
imp 937 89
imp 938 832
imp 933 939
spec 898 700 899
spec 940 117 941
= 751 700
= 755 1
imp 944 832
spec 115 751 493
spec 945 700 946
= 1 563
refl 700
law 949
subst 948 700 751 493 950
mp 943 947 951
mp 928 942 952
* 248 17
+ 954 1
= 955 132
imp 956 89
all 957
imp 958 89
= 920 954
imp 960 89
all 961
imp 962 89
* 349 117
= 934 964
imp 965 89
all 966
imp 967 89
+ 964 1
= 969 5
imp 970 89
all 971
imp 972 89
imp 973 938
imp 968 974
* 409 117
+ 976 1
= 977 17
imp 978 89
all 979
imp 980 89
= 977 5
imp 982 89
all 983
imp 984 89
imp 113 985
imp 981 986
all 987
spec 130 700 493
spec 988 713 989
spec 975 117 990
= 803 248
imp 992 89
all 993
imp 994 89
+ 349 1
= 996 349
imp 997 89
all 998
imp 999 89
= 934 583
imp 1001 89
all 1002
imp 1003 89
imp 113 1004
imp 1000 1005
+ 409 1
= 1007 409
imp 1008 89
all 1009
imp 1010 89
* 409 17
+ 1012 1
* 409 5
= 1013 1014
imp 1015 89
all 1016
imp 1017 89
imp 113 1018
imp 1011 1019
all 1020
+ 438 1
= 1022 117
imp 1023 89
all 1024
imp 1025 89
* 438 17
+ 1027 1
= 1028 140
imp 1029 89
all 1030
imp 1031 89
imp 113 1032
imp 1026 1033
all 1034
all 1035
spec 149 132 493
spec 1036 132 1037
spec 1021 1 1038
spec 1006 5 1039
spec 102 132 493
mp 995 1040 1041
imp 126 89
= 8 117
imp 1044 89
all 1045
imp 1046 89
imp 1043 1047
spec 191 5 493
spec 1048 1 1049
mp 185 1050 493
mp 189 1042 1051
mp 963 991 1052
= 713 117
= 954 1
imp 1055 973
spec 115 713 493
spec 1056 117 1057
mp 1054 1058 493
mp 959 1053 1059
mp 924 953 1060
mp 760 919 1061
mp 346 493 1062
intro 1063
= 562 132
imp 1065 89
all 1066
imp 1067 89
spec 1066 1 493
+ 132 338
= 1070 755
+ 1 583
= 1072 863
= 583 132
imp 1073 1074
+ 1 1012
= 1076 13
= 1012 5
imp 1077 1078
all 1079
spec 46 338 493
spec 1080 117 1081
spec 1075 132 1082
+ 248 583
= 1084 1
+ 954 338
+ 964 583
= 1087 1
* 248 25
* 349 151
= 1090 1
= 1090 562
refl 1089
law 1093
subst 1092 25 5 493 1094
subst 1091 563 755 493 1095
= 1 1090
* 349 118
+ 964 562
= 1098 1099
* 409 8
* 409 1
+ 1014 1102
= 1101 1103
all 1104
spec 74 248 493
spec 1105 17 1106
spec 1100 1 1107
subst 1097 1089 1086 1108 1094
subst 1088 1089 755 1096 1109
= 1084 1072
= 1 964
refl 954
law 1113
subst 1112 954 132 493 1114
refl 1070
law 1116
subst 1111 132 954 1115 1117
subst 1085 1086 755 1110 1118
mp 1071 1083 1119
mp 343 1069 1120
intro 1121
mp 1068 493 1122
intro 1123
gen 1124
mp 112 493 1125
intro 1126
dne 1127
mp 346 493 1128
intro 1129
mp 185 1064 1130
intro 1131
dne 1132
mp 346 493 1133
intro 1134
gen 1135
mp 754 493 1136
intro 1137
dne 1138
mp 750 493 1139
intro 1140
gen 1141
mp 315 493 1142
intro 1143
dne 1144
intro 1145
intro 1146
gen 1147
gen 1148
gen 1149
mp 329 746 1150
intro 1151
spec 204 1 493
spec 203 0 1153
mp 309 1154 493
spec 107 1 493
mp 107 1155 1156
intro 1157
gen 1158
mp 311 1152 1159
intro 1160
mp 290 493 493
intro 1162
intro 1163
mp 292 493 1164
intro 1165
dne 1166
mp 235 493 493
intro 1168
intro 1169
mp 289 1167 1170
intro 1171
dne 1172
mp 235 493 1173
mp 260 493 493
intro 1175
intro 1176
mp 292 493 1177
intro 1178
dne 1179
mp 260 493 1180
mp 266 493 493
intro 1182
intro 1183
mp 268 493 1184
intro 1185
dne 1186
mp 263 493 493
intro 1188
intro 1189
mp 265 1187 1190
intro 1191
dne 1192
spec 262 1 1193
mp 256 1194 493
mp 260 1195 493
intro 1196
intro 1197
gen 1198
mp 295 1181 1199
intro 1200
mp 298 1174 1201
intro 1202
intro 1203
gen 1204
gen 1205
gen 1206
mp 305 1161 1207
intro 1208
= 17 1
imp 260 1210
imp 324 1211
spec 238 5 493
spec 1212 1 1213
mp 275 493 493
intro 1215
intro 1216
mp 277 493 1217
intro 1218
dne 1219
mp 272 493 493
intro 1221
intro 1222
mp 274 1220 1223
intro 1224
dne 1225
spec 271 5 1226
mp 243 493 493
intro 1228
intro 1229
mp 268 493 1230
intro 1231
dne 1232
mp 243 1227 1233
mp 247 493 493
intro 1235
intro 1236
mp 265 1187 1237
intro 1238
dne 1239
mp 247 1234 1240
mp 221 1214 1241
mp 256 493 493
intro 1243
intro 1244
mp 277 493 1245
intro 1246
dne 1247
mp 256 1194 1248
mp 274 1220 1177
intro 1250
dne 1251
mp 260 1249 1252
mp 235 1242 1253
intro 1254
intro 1255
gen 1256
gen 1257
gen 1258
gen 1259
mp 284 1209 1260
intro 1261
= 5 0
imp 1263 89
imp 1047 1210
imp 126 1265
spec 204 5 493
spec 1266 1 1267
imp 177 126
imp 324 1269
spec 224 5 493
spec 1270 1 1271
mp 221 1272 493
mp 177 1273 493
mp 113 1268 1274
spec 224 1 493
spec 223 5 1276
mp 235 1277 493
mp 1264 1278 493
mp 189 1275 1279
mp 109 493 1280
intro 1281
= 1 5
= 1 17
refl 5
law 1285
subst 1284 5 0 493 1286
subst 109 0 5 1287 493
intro 1288
= 48 17
imp 1290 89
all 1291
imp 1292 89
spec 230 5 493
subst 260 1 0 493 493
mp 1293 1294 1295
mp 1263 1289 1296
refl 1
law 1298
subst 1283 1 5 1297 1299
mp 109 493 1300
intro 1301
mp 177 1282 1302
intro 1303
dne 1304
mp 109 493 1305
intro 1306
subst 1283 1 0 493 1299
subst 1210 0 1 1308 493
intro 1309
spec 230 1 493
subst 235 5 0 493 493
mp 229 1311 1312
mp 176 1310 1313
mp 109 493 1314
intro 1315
mp 1264 1307 1316
intro 1317
dne 1318
intro 1319
intro 1320
gen 1321
gen 1322
mp 239 1262 1323
intro 1324
spec 49 1 493
* 0 5
= 1 1327
refl 48
law 1329
subst 1328 48 5 493 1330
subst 1210 48 0 1326 1331
mp 1263 493 1332
intro 1333
gen 1334
mp 228 493 1335
intro 1336
dne 1337
intro 1338
gen 1339
mp 231 1325 1340
intro 1341
+ 140 1
= 1343 17
imp 1344 89
all 1345
imp 1346 89
= 118 140
imp 1348 89
all 1349
imp 1350 89
= 133 138
imp 1352 89
all 1353
imp 1354 89
= 139 5
imp 1356 89
all 1357
imp 1358 89
= 133 5
imp 1360 89
all 1361
imp 1362 89
imp 1359 1363
imp 1355 1364
imp 113 883
imp 807 1366
all 1367
spec 130 17 493
spec 1368 70 1369
spec 1365 5 1370
= 133 713
imp 1372 89
all 1373
imp 1374 89
imp 210 1375
spec 216 17 493
spec 1376 1 1377
= 0 1
imp 1379 89
imp 1380 210
imp 107 1381
spec 200 0 493
spec 1382 1 1383
mp 107 1384 1156
refl 0
law 1386
subst 176 0 1 493 1387
mp 176 493 1388
intro 1389
mp 1380 1385 1390
mp 210 1378 1391
mp 1351 1371 1392
= 140 1
imp 1394 1359
spec 115 70 493
spec 1395 5 1396
mp 218 1397 493
mp 1347 1393 1398
intro 1399
* 17 0
mul0 17
law 1402
= 140 312
refl 70
law 1405
subst 1404 1 0 493 1406
subst 1394 1401 0 1403 1407
= 1 140
subst 1409 70 5 493 1406
subst 1210 70 0 1408 1410
mp 1263 493 1411
intro 1412
mp 177 1400 1413
mp 122 493 1414
intro 1415
gen 1416
mp 220 493 1417
intro 1418
dne 1419
intro 1420
intro 1421
gen 1422
gen 1423
mp 225 1342 1424
intro 1425
* 17 51
+ 1427 1
= 1428 69
imp 1429 89
all 1430
imp 1431 89
= 25 1427
imp 1433 89
all 1434
imp 1435 89
* 117 51
= 118 1437
imp 1438 89
all 1439
imp 1440 89
+ 1437 1
= 1442 5
imp 1443 89
all 1444
imp 1445 89
imp 1446 126
imp 1441 1447
= 133 17
imp 1449 89
all 1450
imp 1451 89
imp 113 1363
imp 1452 1453
all 1454
* 5 51
spec 130 5 493
spec 1455 1456 1457
spec 1448 59 1458
= 5 1456
imp 1210 126
spec 115 5 493
spec 1461 1456 1462
= 1 1427
spec 53 5 493
refl 1456
law 1466
subst 1464 1456 5 1465 1467
mp 1460 1463 1468
mp 1436 1459 1469
= 25 17
imp 1471 89
all 1472
imp 1473 89
= 118 117
imp 1475 89
all 1476
imp 1477 89
= 1442 140
imp 1479 89
all 1480
imp 1481 89
imp 210 1482
imp 1478 1483
= 133 132
imp 1485 89
all 1486
imp 1487 89
= 139 713
imp 1489 89
all 1490
imp 1491 89
imp 113 1492
imp 1488 1493
all 1494
= 803 117
imp 1496 89
all 1497
imp 1498 89
= 955 140
imp 1500 89
all 1501
imp 1502 89
imp 113 1503
imp 1499 1504
all 1505
all 1506
spec 149 5 493
spec 1507 5 1508
spec 1495 51 1509
spec 1484 1 1510
spec 102 5 493
mp 1474 1511 1512
mp 210 1513 493
mp 1432 1470 1514
intro 1515
gen 1516
gen 1517
mp 217 1426 1518
intro 1519
= 162 17
imp 1521 89
all 1522
imp 1523 89
spec 174 5 493
s 117
+ 1526 1
= 1527 17
imp 1528 89
all 1529
imp 1530 89
= 1527 5
imp 1532 89
all 1533
imp 1534 89
imp 113 1535
imp 1531 1536
s 132
+ 1538 1
= 1539 17
imp 1540 89
all 1541
imp 1542 89
= 1539 5
imp 1544 89
all 1545
imp 1546 89
imp 113 1547
imp 1543 1548
all 1549
spec 130 6 493
spec 1550 1 1551
spec 1537 5 1552
imp 1210 89
imp 1554 1535
imp 126 1555
spec 200 5 493
spec 1556 1 1557
mp 113 1558 493
mp 193 1559 493
mp 197 1553 1560
mp 189 1561 493
mp 1524 1525 1562
intro 1563
dne 1564
intro 1565
intro 1566
gen 1567
gen 1568
mp 205 1520 1569
intro 1570
spec 183 1 493
mp 177 1572 493
= 1539 117
imp 1574 89
all 1575
imp 1576 89
spec 1575 1 493
+ 1538 5
= 1579 1
+ 132 17
= 1 1581
refl 151
law 1583
subst 1582 151 17 493 1584
subst 766 17 151 1585 768
= 1579 133
subst 1284 5 178 493 1286
+ 1 117
+ 51 1589
+ 117 178
+ 132 6
= 1 1592
= 1592 1
+ 117 206
+ 51 5
+ 132 1596
= 1597 1
+ 51 118
+ 51 785
= 1600 206
spec 864 1 865
refl 1599
law 1603
subst 1601 118 1589 1602 1604
+ 132 206
+ 51 133
= 1606 1607
+ 248 8
+ 5 803
= 1609 1610
all 1611
spec 34 117 493
spec 1612 51 1613
spec 1608 1 1614
subst 1598 1599 1590 1605 1615
= 1592 133
= 6 1
+ 1 51
spec 15 1 493
spec 14 51 1620
+ 5 51
= 1 1622
= 1622 1
+ 1 0
s 1625
+ 5 0
s 1627
= 1628 178
add0 1
law 1630
refl 1626
law 1632
subst 1629 1625 1 1631 1633
addS 1 0
law 1635
subst 1624 1626 178 1634 1636
refl 1619
law 1638
subst 1623 1619 178 1637 1639
subst 1618 1619 206 1621 1640
refl 1591
law 1642
subst 1617 178 206 1641 1643
subst 1594 1595 1590 1616 1644
subst 1593 1591 1590 1645 1643
+ 51 117
+ 1647 1
+ 51 132
+ 1649 5
= 1650 1
+ 1649 1
= 1652 1607
+ 1596 1
+ 51 8
= 1654 1655
all 1656
spec 23 51 493
spec 1657 117 1658
spec 1653 1 1659
subst 1651 1599 1590 1605 1660
= 1579 13
= 1538 1
+ 117 51
spec 864 51 865
+ 132 51
= 1 1666
= 1666 1
+ 117 0
s 1669
+ 132 0
s 1671
= 1672 178
add0 117
law 1674
refl 1670
law 1676
subst 1673 1669 117 1675 1677
addS 117 0
law 1679
subst 1668 1670 1526 1678 1680
refl 1664
law 1682
subst 1667 1664 1526 1681 1683
subst 1663 1664 1647 1665 1684
refl 1527
law 1686
subst 1662 1526 1647 1685 1687
subst 1580 1648 1590 1661 1688
subst 1580 1590 1591 1646 1689
subst 1587 178 5 1588 1690
subst 1580 151 17 1586 1691
mp 1528 1578 1692
intro 1693
mp 1577 493 1694
intro 1695
gen 1696
mp 181 1573 1697
intro 1698
dne 1699
mp 1531 493 1700
intro 1701
= 117 1
= 117 118
= 1 1669
+ 17 0
add0 17
law 1707
refl 1706
law 1709
subst 1705 1706 17 1708 1710
subst 1704 0 1 1308 1711
subst 1703 25 5 493 1712
mp 37 493 1713
intro 1714
dne 1715
mp 1531 493 1716
intro 1717
mp 177 1702 1718
intro 1719
dne 1720
mp 1531 493 1721
intro 1722
gen 1723
mp 112 493 1724
intro 1725
dne 1726
intro 1727
intro 1728
gen 1729
gen 1730
mp 201 1571 1731
intro 1732
imp 197 89
= 8 161
imp 1735 89
all 1736
imp 1737 89
imp 1734 1738
all 1739
imp 191 1740
all 1741
imp 107 89
imp 1743 309
all 1744
ind 191
mp 107 493 1156
intro 1747
dne 1748
intro 1749
gen 1750
mp 1745 1746 1751
= 25 1526
imp 1753 89
all 1754
imp 1755 89
= 8 1538
imp 1757 89
all 1758
imp 1759 89
spec 168 1 493
spec 167 17 1761
imp 1363 89
= 8 132
imp 1764 89
all 1765
imp 1766 89
imp 1763 1767
spec 1768 1 493
= 1539 6
imp 1770 89
all 1771
imp 1772 89
imp 1363 1773
spec 168 17 493
spec 1774 1 1775
mp 126 1776 493
subst 1547 178 5 1588 1777
mp 1531 493 1778
intro 1779
mp 1043 1769 1780
mp 1047 1762 1781
subst 1760 178 5 1588 1782
mp 1756 493 1783
intro 1784
gen 1785
mp 181 1573 1786
intro 1787
dne 1788
mp 1738 493 1789
intro 1790
= 8 1526
imp 1792 89
all 1793
imp 1794 89
spec 107 6 493
subst 1795 0 1 1308 1796
mp 1738 493 1797
intro 1798
mp 177 1791 1799
intro 1800
dne 1801
intro 1802
gen 1803
intro 1804
gen 1805
mp 1742 1752 1806
mp 192 1733 1807
intro 1808
= 178 0
imp 1810 89
= 6 178
imp 1812 89
all 1813
imp 1814 89
imp 1811 1815
imp 183 1816
all 1817
= 0 0
imp 1819 89
= 0 178
imp 1821 89
all 1822
imp 1823 89
imp 1820 1824
ind 183
mp 1819 493 1387
intro 1827
dne 1828
intro 1829
mp 1825 1826 1830
= 178 178
spec 1813 1 493
refl 178
law 1834
mp 1832 1833 1835
intro 1836
intro 1837
intro 1838
gen 1839
mp 1818 1831 1840
mp 184 1809 1841
intro 1842
nz 1
law 1844
+ 5 178
= 1846 1627
+ 1 6
= 1848 1625
= 6 0
imp 1849 1850
+ 1 161
= 1852 13
= 161 5
imp 1853 1854
all 1855
spec 46 178 493
spec 1856 0 1857
spec 1851 5 1858
+ 17 6
= 1860 1
+ 161 5
= 1862 1
= 1 1706
add0 5
law 1865
refl 1627
law 1867
subst 1864 1627 5 1866 1868
subst 1863 5 1627 1869 493
+ 51 13
= 1 1862
+ 51 17
+ 1873 5
= 1874 1
+ 51 18
= 1876 206
= 25 42
spec 15 5 493
spec 1878 1 1879
refl 1655
law 1881
subst 1877 8 13 1880 1882
+ 1873 1
+ 51 25
= 1884 1885
spec 1657 5 1658
spec 1886 1 1887
subst 1875 1655 1871 1883 1888
= 1862 13
= 161 1
spec 1878 51 1879
+ 17 51
= 1 1893
= 1893 1
s 1706
= 1896 178
refl 1628
law 1898
subst 1897 1627 5 1866 1899
addS 5 0
law 1901
subst 1895 1628 6 1900 1902
refl 1622
law 1904
subst 1894 1622 6 1903 1905
subst 1891 1622 1596 1892 1906
refl 7
law 1908
subst 1890 6 1596 1907 1909
subst 1863 1654 1871 1889 1910
subst 1872 7 1871 1911 1909
+ 5 206
+ 17 1596
= 1914 1
+ 17 206
= 1916 1885
+ 117 8
+ 5 118
= 1918 1919
all 1920
spec 34 5 493
spec 1921 51 1922
spec 1917 1 1923
subst 1915 1655 1871 1883 1924
= 1860 25
refl 1846
law 1927
subst 1926 178 206 1641 1928
subst 1861 1913 1871 1925 1929
subst 1861 1871 7 1912 1930
subst 1861 7 1627 1870 1931
mp 1847 1859 1932
mp 1810 1845 1933
mp 89 493 1934
intro 1935
gen 1936
mp 172 493 1937
intro 1938
dne 1939
intro 1940
gen 1941
mp 175 1843 1942
intro 1943
= 1527 161
imp 1945 89
all 1946
imp 1947 89
spec 1946 1 493
+ 1526 5
= 1950 178
= 1 151
refl 25
law 1953
subst 1952 25 5 493 1954
subst 1284 5 25 1955 1286
= 1950 1
+ 51 42
s 25
s 151
= 1 1960
= 1960 1
+ 42 51
+ 5 117
+ 1964 51
= 1965 1
+ 1 1873
= 1913 1655
spec 34 1 493
spec 33 51 1969
spec 1968 17 1970
+ 1 1893
+ 5 1664
= 1973 8
= 118 1589
spec 15 17 493
spec 1975 51 1976
refl 1972
law 1978
subst 1974 1893 1873 1977 1979
+ 1964 1
= 1981 1919
spec 23 1 493
spec 22 17 1983
spec 1982 51 1984
subst 1966 1972 1967 1980 1985
subst 1966 1967 1958 1971 1986
s 42
= 1 1965
+ 42 0
s 1990
+ 1964 0
s 1992
= 1993 178
add0 42
law 1995
refl 1991
law 1997
subst 1994 1990 42 1996 1998
addS 42 0
law 2000
subst 1966 1991 1988 1999 2001
refl 1963
law 2003
subst 1989 1963 1988 2002 2004
= 1960 178
spec 1975 1 1976
refl 1959
law 2008
subst 2006 25 42 2007 2009
subst 1962 1988 1963 2005 2010
subst 1962 1963 1958 1987 2011
subst 1961 1959 1958 2012 2009
+ 1647 5
= 2014 1
+ 51 151
= 2016 206
refl 1885
law 2018
subst 2017 25 42 2007 2019
= 1648 1599
spec 1657 17 1658
spec 2021 1 2022
subst 2015 1885 1958 2020 2023
= 1950 13
= 1526 1
= 1 1664
= 1664 1
= 1670 178
refl 1896
law 2030
subst 2029 1706 17 1708 2031
addS 17 0
law 2033
subst 2028 1896 161 2032 2034
refl 1893
law 2036
subst 2027 1893 161 2035 2037
subst 2026 1893 1873 1977 2038
refl 162
law 2040
subst 2025 161 1873 2039 2041
subst 1957 1884 1958 2024 2042
subst 1957 1958 1959 2013 2043
subst 1951 25 5 1956 2044
mp 163 1949 2045
intro 2046
mp 1948 493 2047
intro 2048
gen 2049
mp 112 493 2050
intro 2051
dne 2052
intro 2053
gen 2054
gen 2055
mp 169 1944 2056
intro 2057
spec 135 1 493
+ 118 5
= 2060 18
= 786 118
= 785 117
imp 2062 2063
+ 248 17
+ 2065 1
= 2066 8
= 2065 5
imp 2067 2068
all 2069
spec 40 118 493
spec 2070 17 2071
spec 2064 5 2072
+ 785 17
= 2074 1
+ 1 1964
+ 1581 5
= 1 2077
= 2077 1
+ 17 132
+ 2080 5
= 2081 1
+ 5 1589
spec 1921 1 1922
spec 32 117 2084
+ 17 785
= 2086 25
refl 1919
law 2088
subst 2087 118 1589 1602 2089
+ 2080 1
+ 17 133
= 2091 2092
= 152 1918
all 2094
spec 23 5 493
spec 2095 117 2096
spec 2093 1 2097
subst 2082 1919 2083 2090 2098
subst 2082 2083 2076 2085 2099
= 2077 13
spec 864 5 865
refl 152
law 2103
subst 2101 151 1964 2102 2104
subst 2079 1981 2076 2100 2105
subst 2078 152 2076 2106 2104
+ 1589 5
+ 5 132
+ 2109 17
= 2110 1
+ 1 151
+ 5 1581
= 2113 8
refl 2112
law 2115
subst 2114 151 1964 2102 2116
+ 2109 1
+ 5 133
= 2118 2119
spec 22 117 1983
spec 2120 5 2121
subst 2111 2112 2076 2117 2122
= 2074 42
refl 2060
law 2125
subst 2124 118 1589 1602 2126
subst 2075 2108 2076 2123 2127
subst 2075 2076 152 2107 2128
subst 2075 152 18 493 2129
mp 2061 2073 2130
mp 119 2059 2131
intro 2132
mp 137 493 2133
intro 2134
gen 2135
mp 155 493 2136
intro 2137
dne 2138
intro 2139
gen 2140
gen 2141
gen 2142
mp 160 2058 2143
intro 2144
+ 637 1
= 2146 138
imp 2147 89
all 2148
imp 2149 89
+ 647 1
= 2151 637
imp 2152 89
all 2153
imp 2154 89
* 5 117
+ 2156 700
+ 637 2157
= 2158 138
spec 2153 2157 493
* 17 132
+ 2161 64
+ 647 2162
* 1 117
= 2163 2164
= 1 248
+ 349 17
= 1 2167
refl 797
law 2169
subst 2168 797 132 493 2170
refl 132
law 2172
subst 2166 132 797 2171 2173
* 2167 5
+ 2161 2175
+ 647 2176
* 2167 1
= 2177 2178
= 1 785
refl 118
law 2181
subst 2180 118 17 493 2182
subst 766 17 118 2183 768
= 2177 1
* 1 248
* 117 248
+ 2156 2187
+ 2186 2188
+ 64 2189
* 797 118
* 2167 785
= 1 2192
= 2192 1
+ 5 248
* 2195 1589
+ 17 349
* 2197 2109
= 2198 1
+ 64 2156
+ 2186 2187
+ 2200 2201
+ 709 2161
* 5 349
* 132 349
+ 2204 2205
+ 2203 2206
= 2207 1
+ 2156 2201
+ 64 2209
+ 2161 2206
+ 709 2211
+ 709 1
= 2212 2213
+ 2204 1
+ 2161 2215
+ 2161 1
+ 2204 2217
= 2216 2218
+ 2187 8
+ 2187 1
+ 5 2221
= 2220 2222
all 2223
spec 34 2156 493
spec 2224 2186 2225
spec 2219 2187 2226
refl 2210
law 2228
subst 2214 2209 2189 2227 2229
+ 2203 1
+ 709 2217
= 2231 2232
* 17 117
+ 2234 5
+ 2235 1
+ 2234 8
= 2236 2237
all 2238
spec 23 64 493
spec 2239 2156 2240
spec 2233 2201 2241
subst 2208 2210 2190 2230 2242
* 5 1589
* 248 1589
+ 2244 2245
* 17 2109
* 349 2109
+ 2247 2248
= 2249 1
+ 2200 2245
+ 2203 2248
= 2252 2231
= 2248 1
+ 338 637
+ 583 647
= 2256 1
+ 2186 637
+ 2204 647
= 2259 2215
* 1 349
= 562 2261
spec 66 248 493
spec 2262 117 2263
refl 2258
law 2265
subst 2260 637 2187 2264 2266
+ 1 647
= 2256 2268
spec 2262 1 2263
refl 2255
law 2271
subst 2269 338 2186 2270 2272
subst 2257 2258 2201 2267 2273
* 349 8
+ 583 562
= 2275 2276
spec 1105 1 1106
spec 2277 117 2278
subst 2254 2255 2201 2274 2279
refl 2251
law 2281
subst 2253 2245 2201 2280 2282
+ 1 2248
= 2249 2284
= 2247 1
+ 59 2156
+ 69 2161
+ 1 2161
= 2288 2289
= 70 715
spec 66 5 493
spec 2291 1 2292
refl 2287
law 2294
subst 2290 59 64 2293 2295
* 117 8
+ 140 312
= 2297 2298
all 2299
spec 74 5 493
spec 2300 1 2301
spec 72 117 2302
subst 2286 2287 2200 2296 2303
refl 2246
law 2305
subst 2285 2244 2200 2304 2306
subst 2250 2251 2202 2283 2307
* 2197 1
+ 70 562
= 2309 2310
* 151 1
+ 312 59
= 2312 2313
all 2314
spec 80 5 493
spec 2315 248 2316
spec 2311 1589 2317
subst 2199 2246 2202 2308 2318
subst 2199 2202 2190 2243 2319
* 2195 118
* 2197 785
= 2322 2309
refl 2321
law 2324
subst 2323 118 1589 1602 2325
* 1 785
= 2192 2327
+ 1 349
= 996 2329
spec 15 248 493
spec 2330 5 2331
refl 2191
law 2333
subst 2328 797 2195 2332 2334
subst 2194 2321 2196 2326 2335
subst 2194 2196 2190 2320 2336
subst 2193 2191 2190 2337 2334
+ 2186 2156
+ 64 2339
+ 2187 2340
+ 2204 2161
+ 709 2342
+ 2205 2343
= 2344 1
+ 2187 2339
+ 64 2346
+ 2205 2342
+ 709 2348
= 2349 2213
= 2348 1
+ 2187 2156
+ 2186 2352
+ 2205 2161
+ 2204 2354
= 2355 2215
+ 2205 1
+ 1 2205
= 2357 2358
spec 15 2187 493
spec 2359 2156 2360
refl 2353
law 2362
subst 2356 2352 2188 2361 2363
+ 2205 2215
+ 2204 2357
= 2365 2366
* 248 409
+ 2368 8
+ 2368 1
+ 5 2370
= 2369 2371
all 2372
spec 34 2187 493
spec 2373 2186 2374
spec 2367 2156 2375
subst 2351 2353 2189 2364 2376
refl 2347
law 2378
subst 2350 2346 2189 2377 2379
+ 2205 2213
+ 709 2357
= 2381 2382
spec 2373 64 2374
spec 2383 2339 2384
subst 2345 2347 2190 2380 2385
* 797 1
+ 2156 2387
+ 2187 2388
+ 2205 2176
= 2390 2357
= 2176 1
+ 64 2186
+ 2156 2393
+ 709 2204
+ 2161 2395
= 2396 1
+ 2156 2186
+ 64 2398
+ 2161 2204
+ 709 2400
= 2401 2213
= 2217 2289
spec 15 2156 493
spec 2403 2186 2404
refl 2399
law 2406
subst 2402 2398 2339 2405 2407
+ 2161 2213
= 2409 2232
spec 2224 64 2225
spec 2410 2186 2411
subst 2397 2399 2340 2408 2412
= 2176 2217
= 2175 1
* 2195 1
* 2197 5
= 2417 1
+ 59 338
+ 69 583
= 2420 1
+ 64 338
+ 709 583
= 2423 2213
refl 2422
law 2425
subst 2424 338 2186 2270 2426
= 2420 1072
refl 2419
law 2429
subst 2428 59 64 2293 2430
subst 2421 2422 2393 2427 2431
spec 2311 1 2317
subst 2418 2419 2393 2432 2433
= 2175 64
refl 2387
law 2436
subst 2435 797 2195 2332 2437
subst 2415 2416 2393 2434 2438
refl 2388
law 2440
subst 2414 2387 2393 2439 2441
subst 2392 2394 2340 2413 2442
refl 2389
law 2444
subst 2391 2388 2340 2443 2445
+ 1 2176
= 2177 2447
+ 637 2388
refl 2449
law 2450
subst 2448 637 2187 2264 2451
subst 2185 2389 2341 2446 2452
subst 2185 2341 2190 2386 2453
subst 2185 2190 2191 2338 2454
subst 2179 118 17 2184 2455
subst 2165 797 132 2174 2456
mp 2159 2160 2457
intro 2458
mp 2155 493 2459
intro 2460
gen 2461
mp 121 493 2462
intro 2463
dne 2464
mp 2150 493 2465
intro 2466
gen 2467
mp 136 493 2468
intro 2469
dne 2470
intro 2471
intro 2472
gen 2473
gen 2474
gen 2475
gen 2476
mp 150 2145 2477
intro 2478
+ 132 8
= 2480 17
spec 1497 8 493
+ 248 18
= 2483 1
= 2483 13
= 1 132
= 1 2065
refl 785
law 2488
subst 2487 785 117 493 2489
refl 117
law 2491
subst 2486 117 785 2490 2492
+ 1 2109
+ 2065 5
= 1 2495
= 2495 1
+ 17 248
+ 2498 5
= 2499 1
+ 5 863
spec 32 132 2084
+ 17 797
= 2503 25
+ 1 248
= 803 2505
spec 15 132 493
spec 2506 1 2507
refl 2119
law 2509
subst 2504 133 863 2508 2510
+ 2498 1
+ 17 803
= 2512 2513
spec 2095 132 2096
spec 2514 1 2515
subst 2500 2119 2501 2511 2516
subst 2500 2501 2494 2502 2517
= 2495 13
spec 2506 5 2507
refl 786
law 2521
subst 2519 785 2109 2520 2522
subst 2497 2118 2494 2518 2523
subst 2496 786 2494 2524 2522
+ 132 13
+ 5 17
+ 248 2527
= 2528 1
+ 1 785
+ 5 2065
= 2531 8
refl 2530
law 2533
subst 2532 785 2109 2520 2534
+ 349 8
+ 5 996
= 2536 2537
all 2538
spec 34 132 493
spec 2539 1 2540
spec 1611 5 2541
subst 2529 2530 2494 2535 2542
= 2483 803
refl 2480
law 2545
subst 2544 8 13 1880 2546
subst 2484 2526 2494 2543 2547
subst 2484 2494 786 2525 2548
subst 2485 785 117 2493 2549
subst 2484 118 17 2184 2550
mp 2481 2482 2551
intro 2552
mp 1499 493 2553
intro 2554
gen 2555
mp 121 493 2556
intro 2557
dne 2558
mp 1452 493 2559
intro 2560
gen 2561
mp 121 493 2562
intro 2563
dne 2564
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
mp 131 2479 2570
intro 2571
= 1627 1
spec 111 0 493
= 1706 1
subst 2575 5 1 493 1866
mp 2573 2574 2576
intro 2577
intro 2578
gen 2579
gen 2580
mp 116 2572 2581
intro 2582
spec 105 1 493
spec 3 1 493
mp 3 2584 2585
intro 2586
gen 2587
mp 108 2583 2588
intro 2589
= 1625 1
spec 100 0 493
mp 2591 2592 1631
intro 2593
gen 2594
mp 103 2590 2595
intro 2596
* 1 0
= 2598 0
spec 95 0 493
mul0 1
law 2601
mp 2599 2600 2602
intro 2603
gen 2604
mp 98 2597 2605
intro 2606
spec 90 1 493
spec 56 1 493
mp 56 2608 2609
intro 2610
gen 2611
mp 93 2607 2612
intro 2613
* 69 178
* 5 178
* 17 2616
= 2615 2617
imp 84 2618
all 2619
* 59 0
* 5 2598
= 2621 2622
ind 84
* 69 0
= 2625 1
* 5 0
= 1401 70
= 1 2627
refl 2598
law 2630
subst 2629 2598 0 2602 2631
refl 2627
law 2633
subst 2628 0 2598 2632 2634
= 1 1401
mul0 5
law 2637
subst 2636 2627 0 2638 2634
subst 1379 2627 2622 2635 2639
mul0 59
law 2641
subst 2626 0 2622 2640 2642
mp 2623 2624 2643
* 701 6
= 2645 1
+ 82 69
* 701 5
+ 2648 701
= 2649 1
+ 83 69
* 117 69
+ 2652 701
= 2653 1
+ 59 5
* 17 2655
+ 69 17
* 117 2657
= 2658 312
* 17 6
= 1 2660
mulS 5 1
law 2662
refl 2616
law 2664
subst 2661 2616 2655 2663 2665
refl 2656
law 2667
subst 2659 2655 2616 2666 2668
= 1 2658
+ 69 1
* 117 2671
+ 2652 312
= 2672 2673
* 132 8
+ 713 700
= 2675 2676
all 2677
spec 74 17 493
spec 2678 59 2679
spec 2674 5 2680
subst 2670 2656 2651 2681 2668
subst 2654 2656 2617 2669 2682
+ 1 701
= 2649 2684
refl 2647
law 2686
subst 2685 82 83 493 2687
subst 2650 2651 2617 2683 2688
mulS 69 1
law 2690
subst 2646 2647 2617 2689 2691
intro 2692
gen 2693
mp 2620 2644 2694
gen 2695
gen 2696
mp 87 2614 2697
intro 2698
* 751 5
= 2700 1
* 1 18
* 5 751
= 2703 1
+ 715 64
+ 2156 709
= 2706 1
+ 70 64
+ 140 709
= 2709 1343
spec 66 1 493
spec 65 5 2711
refl 2708
law 2713
subst 2710 64 59 2712 2714
+ 1 709
= 2706 2716
spec 65 17 2711
refl 2705
law 2719
subst 2717 715 70 2718 2720
subst 2707 2708 77 2715 2721
* 5 118
+ 2156 59
= 2723 2724
spec 74 1 493
spec 73 17 2726
spec 2725 5 2727
subst 2704 2705 77 2722 2728
* 751 1
* 1 751
= 2730 2731
spec 66 18 493
spec 2732 1 2733
subst 2701 2702 77 2729 2734
gen 2735
gen 2736
gen 2737
mp 81 2699 2738
intro 2739
* 17 1846
* 17 178
+ 69 2742
= 2741 2743
imp 72 2744
all 2745
* 5 1625
+ 59 2627
= 2747 2748
ind 72
* 17 1627
= 2751 1
= 69 1
+ 59 0
+ 69 0
= 2755 2671
refl 2754
law 2757
subst 2756 0 2627 2639 2758
= 1 2755
add0 59
law 2761
subst 2760 2754 59 2762 2758
subst 2753 2754 2748 2759 2763
= 2751 70
refl 2747
law 2766
subst 2765 1625 1 1631 2767
subst 2752 59 2748 2764 2768
mp 2749 2750 2769
* 117 1860
= 2771 1
* 17 9
s 18
* 117 2774
= 2775 1
+ 68 17
* 117 18
+ 2778 117
= 2779 1
+ 71 17
+ 701 140
+ 2782 117
= 2783 1
+ 70 17
+ 69 2785
+ 140 117
+ 701 2787
+ 701 1
= 2788 2789
* 117 6
= 1 2791
mulS 17 1
law 2793
refl 2742
law 2795
subst 2792 2742 2785 2794 2796
refl 2786
law 2798
subst 2790 2785 2742 2797 2799
+ 2782 1
+ 701 1343
= 2801 2802
* 132 117
+ 2804 5
+ 2805 1
+ 2804 8
= 2806 2807
all 2808
spec 23 69 493
spec 2809 70 2810
spec 2803 17 2811
subst 2784 2786 2743 2800 2812
= 2779 1589
refl 2777
law 2815
subst 2814 68 71 493 2816
subst 2780 2781 2743 2813 2817
mulS 17 8
law 2819
subst 2776 2777 2743 2818 2820
= 2771 312
addS 5 1
law 2823
refl 2741
law 2825
subst 2822 1846 9 2824 2826
subst 2772 2773 2743 2821 2827
intro 2828
gen 2829
mp 2746 2770 2830
gen 2831
gen 2832
mp 75 2740 2833
intro 2834
* 178 5
= 2616 2836
imp 65 2837
all 2838
= 2598 48
ind 65
= 2627 1
subst 1328 48 0 1326 1330
subst 2842 0 48 2843 2602
mp 2840 2841 2844
= 2660 1
= 2657 1
+ 64 5
* 6 17
= 1 2849
spec 62 1 493
spec 61 5 2851
refl 2836
law 2853
subst 2850 2836 2848 2852 2854
= 2657 42
refl 2655
law 2857
subst 2856 59 64 493 2858
subst 2847 2848 2836 2855 2859
subst 2846 2655 2836 2860 2663
intro 2861
gen 2862
mp 2839 2845 2863
gen 2864
mp 67 2835 2865
intro 2866
* 6 178
+ 2616 178
= 2868 2869
imp 61 2870
all 2871
* 178 0
+ 2598 0
= 2873 2874
ind 61
* 6 0
= 2877 1
+ 2627 0
= 1 2879
add0 2598
law 2881
refl 2874
law 2883
subst 2880 2874 2598 2882 2884
subst 1379 2598 2874 2885 2632
mul0 178
law 2887
subst 2878 0 2874 2886 2888
mp 2875 2876 2889
* 161 6
= 2891 1
+ 58 6
* 161 5
+ 2894 161
= 2895 1
+ 60 6
+ 69 5
+ 2898 161
= 2899 1
+ 60 5
s 2901
+ 2898 17
s 2903
= 2904 1
+ 2655 1
s 2906
+ 2657 5
s 2908
= 2909 1
+ 2655 178
+ 2657 6
= 2912 1848
refl 2911
law 2914
subst 2913 2655 2616 2666 2915
= 1 2912
addS 2655 1
law 2918
subst 2917 2911 2907 2919 2915
subst 2910 2911 2869 2916 2920
= 2904 178
+ 2898 1
+ 2671 5
= 2923 2924
+ 701 5
+ 2926 1
+ 2789 5
= 2927 2928
all 2929
spec 29 59 493
spec 2930 1 2931
spec 2925 5 2932
refl 2902
law 2934
subst 2922 2901 2906 2933 2935
subst 2905 2907 2869 2921 2936
addS 60 5
law 2938
subst 2900 2902 2869 2937 2939
= 2895 1852
refl 2893
law 2942
subst 2941 58 60 493 2943
subst 2896 2897 2869 2940 2944
mulS 6 1
law 2946
subst 2892 2893 2869 2945 2947
intro 2948
gen 2949
mp 2872 2890 2950
gen 2951
mp 63 2867 2952
intro 2953
* 51 178
= 2955 178
imp 56 2956
all 2957
* 51 0
= 2959 0
ind 56
mul0 51
law 2962
mp 2960 2961 2963
* 51 6
= 2965 1
+ 55 51
* 51 5
+ 2968 51
= 2969 1
+ 55 0
s 2971
+ 2968 0
s 2973
= 2974 1
s 55
s 2968
= 2977 178
refl 2976
law 2979
subst 2978 55 1 493 2980
= 2974 178
add0 55
law 2983
refl 2972
law 2985
subst 2982 2971 55 2984 2986
subst 2975 2976 178 2981 2987
addS 55 0
law 2989
subst 2970 2972 178 2988 2990
mulS 51 1
law 2992
subst 2966 2967 178 2991 2993
intro 2994
gen 2995
mp 2958 2964 2996
mp 57 2954 2997
intro 2998
= 1456 1
+ 2598 1
+ 2627 5
= 3002 1
= 3002 13
refl 3001
law 3005
subst 3004 2598 0 2602 3006
subst 3003 2 1 2585 3007
mulS 1 0
law 3009
subst 3000 3001 1 3008 3010
gen 3011
mp 54 2999 3012
intro 3013
* 0 178
= 3015 0
imp 49 3016
all 3017
* 0 0
= 3019 0
ind 49
mul0 0
law 3022
mp 3020 3021 3023
* 0 6
= 3025 1
+ 48 0
+ 1327 0
= 3028 1
add0 48
law 3030
subst 3029 48 0 493 3031
mulS 0 1
law 3033
subst 3026 3027 0 3032 3034
intro 3035
gen 3036
mp 3018 3024 3037
mp 50 3014 3038
intro 3039
= 118 25
= 117 17
imp 3041 3042
= 133 8
= 132 5
imp 3044 3045
all 3046
spec 40 17 493
spec 3047 5 3048
spec 3043 1 3049
= 151 1
= 1964 1
spec 14 5 1620
subst 3052 13 8 3053 493
subst 3051 42 8 3054 2007
mp 36 3050 3055
intro 3056
gen 3057
gen 3058
gen 3059
mp 47 3040 3060
intro 3061
+ 17 178
= 3063 1846
imp 3064 37
imp 38 3065
all 3066
= 1627 1625
imp 3068 109
ind 38
subst 2575 1625 1 1631 493
subst 1210 1627 1 3071 1869
intro 3072
mp 3069 3070 3073
= 1959 9
inj 25 8
law 3076
+ 117 6
= 3078 1
subst 3079 1846 9 2824 493
= 1 3078
addS 17 1
law 3082
refl 3063
law 3084
subst 3081 3063 1959 3083 3085
subst 1962 3063 9 3080 3086
mp 3075 3077 3087
mp 36 493 3088
intro 3089
intro 3090
gen 3091
mp 3067 3074 3092
gen 3093
gen 3094
mp 41 3062 3095
intro 3096
+ 117 18
= 3098 1
+ 751 5
= 3100 1
+ 2527 1
+ 853 1
+ 17 118
= 3103 3104
spec 2095 17 2096
spec 3105 1 3106
= 3100 13
spec 1975 5 1976
refl 19
law 3110
subst 3108 18 2527 3109 3111
subst 3101 3102 31 3107 3112
= 1 3100
+ 751 1
+ 117 25
= 3115 3116
= 786 2480
all 3118
spec 23 17 493
spec 3119 5 3120
spec 3117 1 3121
subst 3114 19 20 3122 3111
subst 3099 19 31 3113 3123
gen 3124
gen 3125
gen 3126
mp 35 3097 3127
intro 3128
+ 17 13
+ 151 17
= 1 3131
spec 3119 1 3120
spec 2094 5 3133
refl 26
law 3135
subst 3132 26 3130 3134 3136
= 3098 118
refl 20
law 3139
subst 3138 8 13 1880 3140
subst 3099 3130 26 3137 3141
subst 3101 20 26 3142 3122
gen 3143
gen 3144
gen 3145
mp 30 3129 3146
intro 3147
+ 18 178
+ 17 1846
= 3149 3150
imp 21 3151
all 3152
+ 8 0
+ 5 1625
= 3154 3155
ind 21
+ 18 0
= 3158 1
= 18 25
= 1 1627
refl 1625
law 3162
subst 3161 1625 1 1631 3163
refl 8
law 3165
subst 3160 1 1625 3164 3166
add0 8
law 3168
subst 3159 8 3155 3167 3169
mp 3156 3157 3170
+ 751 6
= 3172 1
s 19
s 3100
= 3175 1
s 20
s 3098
= 3178 1
+ 17 9
+ 117 2774
= 3181 118
= 1 1860
subst 3183 1846 9 2824 1928
refl 3180
law 3185
subst 3182 9 1846 3184 3186
= 1 3181
addS 17 8
law 3189
subst 3188 3180 3177 3190 3186
subst 3179 3180 3150 3187 3191
= 3175 178
refl 3174
law 3194
subst 3193 19 20 493 3195
subst 3176 3177 3150 3192 3196
addS 18 1
law 3198
subst 3173 3174 3150 3197 3199
intro 3200
gen 3201
mp 3153 3171 3202
gen 3203
gen 3204
mp 24 3148 3205
intro 3206
+ 178 5
= 1846 3208
imp 14 3209
all 3210
= 1625 2
ind 14
= 1 787
refl 2
law 3215
subst 3214 2 1 2585 3216
subst 2573 1 2 3217 1631
mp 3212 3213 3218
= 2774 1
s 13
+ 6 17
= 1 3222
spec 11 1 493
spec 10 5 3224
refl 3208
law 3226
subst 3223 3208 3221 3225 3227
= 2774 178
refl 9
law 3230
subst 3229 8 13 493 3231
subst 3220 3221 3208 3228 3232
subst 1861 9 3208 3233 2824
intro 3234
gen 3235
mp 3211 3219 3236
gen 3237
mp 16 3207 3238
intro 3239
+ 6 178
s 1846
= 3241 3242
imp 10 3243
all 3244
+ 178 0
= 3246 1626
ind 10
+ 6 0
= 3249 1
subst 1812 1 1625 3164 1835
add0 178
law 3252
subst 3250 178 1626 3251 3253
mp 3247 3248 3254
+ 161 6
= 3256 1
s 7
s 1862
= 3259 1
s 9
s 2774
= 3262 178
refl 3261
law 3264
subst 3263 9 1846 3184 3265
= 3259 178
refl 3258
law 3268
subst 3267 7 9 493 3269
subst 3260 3261 3242 3266 3270
addS 6 1
law 3272
subst 3257 3258 3242 3271 3273
intro 3274
gen 3275
mp 3245 3255 3276
gen 3277
mp 12 3240 3278
intro 3279
+ 0 178
= 3281 178
imp 3 3282
all 3283
+ 0 0
= 3285 0
ind 3
add0 0
law 3288
mp 3286 3287 3289
+ 0 6
= 3291 1
s 2
s 787
= 3294 178
refl 3293
law 3296
subst 3295 2 1 493 3297
addS 0 1
law 3299
subst 3292 3293 178 3298 3300
intro 3301
gen 3302
mp 3284 3290 3303
mp 4 3280 3304"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n2) = ((n1 * n3) + (Nat.succ 0))) → (∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n2) = ((n1 * n3) + (Nat.succ 0))) → (∀ n4 : Nat, (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n4 = (Nat.succ 0))))))))) :=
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
