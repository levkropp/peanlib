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
  peanis_table% "v n5
z
= 0 1
v n0
v n4
= 3 4
imp 2 5
s 1
+ 7 3
v n6
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 3
= 17 9
imp 18 11
all 19
imp 20 11
* 9 3
+ 22 15
= 23 0
imp 24 11
all 25
imp 26 11
imp 27 11
imp 21 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
= 3 1
imp 34 35
all 36
v n3
= 3 38
imp 2 39
= 23 4
imp 41 11
all 42
imp 43 11
imp 44 11
imp 21 45
imp 46 11
imp 14 47
imp 48 11
imp 40 49
imp 50 11
imp 51 35
all 52
v n2
* 54 3
* 38 15
+ 56 4
= 55 57
* 15 3
= 59 0
imp 60 11
all 61
imp 62 11
= 59 4
imp 64 11
all 65
imp 66 11
= 59 9
imp 68 11
all 69
imp 70 11
= 59 54
imp 72 11
all 73
imp 74 11
imp 63 75
imp 71 76
all 77
imp 78 11
imp 67 79
imp 80 11
imp 81 11
imp 63 82
imp 83 11
= 3 0
imp 84 85
all 86
imp 58 87
imp 53 88
imp 37 89
all 90
all 91
all 92
all 93
all 94"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 8 6
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 51 1
= 218 5
imp 219 86
all 220
imp 221 86
= 25 66
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 67 5
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 48 5
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
= 56 17
imp 244 86
all 245
imp 246 86
imp 247 106
imp 233 248
all 249
all 250
= 67 129
imp 252 86
all 253
imp 254 86
= 67 114
imp 256 86
all 257
imp 258 86
v n5
= 56 260
imp 261 86
all 262
imp 263 86
= 56 129
imp 265 86
all 266
imp 267 86
= 56 114
imp 269 86
all 270
imp 271 86
imp 268 272
imp 264 273
all 274
imp 275 86
imp 259 276
imp 277 86
imp 278 86
imp 255 279
imp 280 86
imp 268 247
imp 264 282
all 283
imp 284 86
imp 272 285
imp 286 86
imp 287 86
imp 268 288
imp 289 86
imp 290 106
imp 281 291
all 292
all 293
all 294
all 295
= 8 0
imp 297 86
all 298
imp 299 86
imp 300 193
all 301
* 114 1
= 303 17
imp 304 86
all 305
imp 306 86
= 303 18
imp 308 86
all 309
imp 310 86
= 303 5
imp 312 86
all 313
imp 314 86
imp 311 315
imp 307 316
all 317
all 318
all 319
= 303 66
imp 321 86
all 322
imp 323 86
imp 307 324
all 325
all 326
all 327
* 260 1
= 329 129
imp 330 86
all 331
imp 332 86
= 329 114
imp 334 86
all 335
imp 336 86
+ 150 129
= 67 338
v n6
= 56 340
imp 341 86
all 342
imp 343 86
imp 268 344
imp 264 345
all 346
imp 347 86
imp 337 348
imp 349 86
imp 350 86
imp 333 351
imp 352 86
imp 339 353
imp 337 354
imp 333 355
all 356
all 357
all 358
all 359
all 360
imp 222 199
all 362
= 218 6
imp 364 86
all 365
imp 366 86
all 367
s 114
= 7 369
imp 370 86
all 371
imp 372 86
* 369 1
+ 374 5
= 375 17
imp 376 86
all 377
imp 378 86
imp 379 86
imp 373 380
imp 381 86
imp 382 86
all 383
imp 384 86
all 385
all 386
= 7 114
imp 388 86
all 389
imp 390 86
+ 66 1
= 392 114
imp 393 86
imp 391 394
imp 395 86
imp 396 86
all 397
imp 398 86
imp 399 86
all 400
imp 401 86
imp 222 402
all 403
all 404
= 17 0
= 1 114
imp 406 407
= 218 114
imp 409 86
all 410
imp 411 86
+ 303 5
= 413 129
imp 414 86
all 415
imp 416 86
imp 417 86
imp 391 418
imp 419 86
imp 412 420
imp 421 86
imp 408 422
imp 423 86
imp 396 424
all 425
all 426
all 427
all 428
= 5 0
= 1 17
imp 430 431
= 218 17
imp 433 86
all 434
imp 435 86
= 7 17
imp 437 86
all 438
imp 439 86
+ 67 5
= 441 114
imp 442 86
all 443
imp 444 86
imp 445 86
imp 440 446
imp 447 86
imp 436 448
imp 449 86
imp 432 450
imp 451 86
imp 452 86
all 453
imp 454 86
all 455
all 456
imp 311 307
imp 315 458
all 459
all 460
all 461
+ 17 150
+ 0 303
= 463 464
imp 465 86
all 466
imp 467 86
imp 468 86
all 469
imp 470 86
imp 471 233
all 472
all 473
* 129 5
+ 114 475
* 129 1
+ 17 477
= 476 478
imp 479 86
all 480
imp 481 86
imp 482 86
all 483
imp 484 86
+ 17 475
+ 114 477
= 486 487
imp 488 86
all 489
imp 490 86
imp 491 86
all 492
imp 493 86
imp 485 494
all 495
all 496
all 497
imp 406 430
= 7 129
imp 500 86
all 501
imp 502 86
* 114 17
+ 504 1
= 505 129
imp 506 86
imp 503 507
imp 508 86
imp 509 86
all 510
imp 511 86
imp 412 512
imp 513 86
imp 499 514
imp 515 86
imp 396 516
all 517
all 518
all 519
all 520
imp 430 193
imp 436 399
imp 523 86
imp 522 524
imp 525 86
imp 526 86
all 527
imp 528 86
all 529
all 530
imp 202 440
all 532
all 533
s 129
+ 535 1
s 260
= 536 537
imp 538 86
all 539
imp 540 86
* 535 5
+ 542 114
= 543 260
* 535 1
+ 545 17
= 546 260
imp 547 206
imp 544 548
imp 541 549
all 550
all 551
all 552
all 553
all 554
all 555
+ 369 1
= 557 260
imp 558 86
all 559
imp 560 86
* 129 114
+ 562 17
= 563 260
imp 564 86
imp 561 565
imp 566 86
= 7 260
imp 568 86
all 569
imp 570 86
+ 475 1
= 572 260
imp 573 86
imp 571 574
imp 575 86
= 114 5
= 17 1
imp 578 86
imp 577 579
imp 580 86
imp 576 581
imp 567 582
all 583
all 584
all 585
all 586
all 587
all 588
imp 424 396
imp 516 590
imp 412 591
all 592
all 593
all 594
all 595
imp 424 393
imp 516 597
all 598
all 599
all 600
all 601
+ 129 303
= 463 603
imp 604 86
all 605
imp 606 86
imp 607 86
all 608
imp 609 86
imp 452 610
all 611
all 612
all 613
+ 17 129
* 260 5
+ 615 616
+ 17 114
+ 618 329
= 617 619
imp 620 86
all 621
imp 622 86
imp 623 86
all 624
imp 625 86
+ 129 616
+ 114 329
= 627 628
imp 629 86
all 630
imp 631 86
imp 632 86
all 633
imp 634 86
imp 626 635
all 636
all 637
all 638
all 639
imp 635 626
all 641
all 642
all 643
all 644
imp 233 471
all 646
all 647
+ 114 17
+ 649 477
= 476 650
imp 651 86
all 652
imp 653 86
imp 654 86
all 655
imp 656 86
imp 657 315
imp 315 657
imp 659 86
imp 658 660
imp 661 86
all 662
all 663
all 664
+ 618 1
= 666 5
imp 667 86
all 668
imp 669 86
imp 188 670
imp 485 671
all 672
all 673
all 674
+ 5 114
= 171 676
imp 677 86
all 678
imp 679 86
imp 680 110
imp 485 681
all 682
all 683
all 684
= 171 114
imp 686 86
all 687
imp 688 86
imp 391 106
imp 689 690
imp 485 691
all 692
all 693
all 694
+ 114 616
+ 17 329
= 696 697
imp 698 86
all 699
imp 700 86
imp 701 86
all 702
imp 703 86
= 627 697
imp 705 86
all 706
imp 707 86
imp 708 86
all 709
imp 710 86
imp 704 711
imp 635 712
all 713
all 714
all 715
all 716
+ 17 303
= 463 718
imp 719 86
all 720
imp 721 86
imp 722 86
all 723
imp 724 86
all 725
all 726
* 0 5
+ 114 728
+ 17 48
= 729 730
imp 731 86
all 732
imp 733 86
imp 734 86
all 735
imp 736 86
imp 737 106
imp 106 737
imp 739 86
imp 738 740
imp 741 86
all 742
all 743
= 129 0
= 5 114
imp 745 746
= 218 260
imp 748 86
all 749
imp 750 86
= 171 260
imp 752 86
all 753
imp 754 86
+ 329 17
= 756 129
imp 757 86
all 758
imp 759 86
imp 760 86
imp 755 761
imp 762 86
imp 751 763
imp 764 86
imp 747 765
imp 766 86
imp 745 431
+ 329 5
= 769 114
imp 770 86
all 771
imp 772 86
imp 773 86
imp 571 774
imp 775 86
imp 751 776
imp 777 86
imp 768 778
imp 779 86
* 340 5
+ 260 781
* 340 1
+ 129 783
= 782 784
imp 785 86
all 786
imp 787 86
imp 788 86
all 789
imp 790 86
imp 791 106
imp 106 791
imp 793 86
imp 792 794
imp 795 86
imp 780 796
imp 767 797
all 798
all 799
all 800
all 801
all 802
imp 406 746
+ 303 17
= 805 129
imp 806 86
all 807
imp 808 86
imp 809 86
imp 689 810
imp 811 86
imp 412 812
imp 813 86
imp 804 814
imp 815 86
imp 424 106
imp 816 817
all 818
all 819
all 820
all 821
= 441 0
imp 823 86
all 824
imp 825 86
imp 826 86
imp 440 827
imp 828 86
imp 436 829
imp 830 86
imp 522 831
imp 832 86
imp 833 193
all 834
all 835
imp 193 259
imp 259 193
imp 838 86
imp 837 839
imp 840 86
imp 452 841
all 842
all 843
all 844
= 1 5
imp 406 846
= 413 17
imp 848 86
all 849
imp 850 86
imp 851 86
imp 391 852
imp 853 86
imp 412 854
imp 855 86
imp 847 856
imp 857 86
imp 858 193
all 859
imp 860 233
all 861
all 862
= 783 260
imp 864 86
all 865
imp 866 86
= 783 129
imp 868 86
all 869
imp 870 86
v n7
= 56 872
imp 873 86
all 874
imp 875 86
imp 264 876
imp 344 877
all 878
imp 879 86
imp 871 880
imp 881 86
imp 882 86
imp 867 883
imp 884 86
imp 264 247
imp 344 886
all 887
imp 888 86
imp 268 889
imp 890 86
imp 891 86
imp 264 892
imp 893 86
= 67 340
imp 895 86
all 896
imp 897 86
= 67 260
imp 899 86
all 900
imp 901 86
imp 344 272
imp 876 903
all 904
imp 905 86
imp 902 906
imp 907 86
imp 908 86
imp 898 909
imp 910 86
imp 344 247
imp 876 912
all 913
imp 914 86
imp 264 915
imp 916 86
imp 917 86
imp 344 918
imp 919 86
imp 920 106
imp 911 921
= 67 872
imp 923 86
all 924
imp 925 86
v n8
= 56 927
imp 928 86
all 929
imp 930 86
imp 876 272
imp 931 932
all 933
imp 934 86
imp 898 935
imp 936 86
imp 937 86
imp 926 938
imp 939 86
imp 876 247
imp 931 941
all 942
imp 943 86
imp 344 944
imp 945 86
imp 946 86
imp 876 947
imp 948 86
imp 949 106
imp 940 950
all 951
= 67 927
imp 953 86
all 954
imp 955 86
v n9
= 56 957
imp 958 86
all 959
imp 960 86
imp 961 273
all 962
imp 963 86
imp 259 964
imp 965 86
imp 966 86
imp 956 967
imp 968 86
imp 961 282
all 970
imp 971 86
imp 272 972
imp 973 86
imp 974 86
imp 931 975
imp 976 86
imp 977 106
imp 969 978
all 979
all 980
hyp
spec 295 129 982
spec 981 114 983
spec 952 1 984
spec 922 260 985
mp 894 986 982
+ 148 260
= 150 988
* 872 1
= 990 340
imp 991 86
all 992
imp 993 86
= 990 260
imp 995 86
all 996
imp 997 86
* 260 114
+ 999 340
= 477 1000
imp 344 931
imp 876 1002
all 1003
imp 1004 86
imp 998 1005
imp 1006 86
imp 1007 86
imp 994 1008
imp 1009 86
imp 1001 1010
imp 998 1011
imp 994 1012
* 927 1
= 1014 872
imp 1015 86
all 1016
imp 1017 86
= 1014 340
imp 1019 86
all 1020
imp 1021 86
+ 781 872
= 329 1023
imp 876 961
imp 931 1025
all 1026
imp 1027 86
imp 1022 1028
imp 1029 86
imp 1030 86
imp 1018 1031
imp 1032 86
imp 1024 1033
imp 1022 1034
imp 1018 1035
all 1036
* 957 1
= 1038 927
imp 1039 86
all 1040
imp 1041 86
= 1038 114
imp 1043 86
all 1044
imp 1045 86
* 872 5
+ 1047 927
= 67 1048
v n10
= 56 1050
imp 1051 86
all 1052
imp 1053 86
imp 268 1054
imp 961 1055
all 1056
imp 1057 86
imp 1046 1058
imp 1059 86
imp 1060 86
imp 1042 1061
imp 1062 86
imp 1049 1063
imp 1046 1064
imp 1042 1065
all 1066
all 1067
* 1050 1
= 1069 129
imp 1070 86
all 1071
imp 1072 86
= 1069 114
imp 1074 86
all 1075
imp 1076 86
+ 150 957
= 67 1078
v n11
= 56 1080
imp 1081 86
all 1082
imp 1083 86
imp 268 1084
imp 264 1085
all 1086
imp 1087 86
imp 1077 1088
imp 1089 86
imp 1090 86
imp 1073 1091
imp 1092 86
imp 1079 1093
imp 1077 1094
imp 1073 1095
all 1096
all 1097
all 1098
spec 360 260 982
spec 1099 129 1100
spec 1068 114 1101
spec 1037 17 1102
spec 1013 5 1103
= 340 0
= 1 260
imp 1105 1106
= 218 872
imp 1108 86
all 1109
imp 1110 86
= 7 872
imp 1112 86
all 1113
imp 1114 86
+ 990 5
= 1116 340
imp 1117 86
all 1118
imp 1119 86
imp 1120 86
imp 1115 1121
imp 1122 86
imp 1111 1123
imp 1124 86
imp 1107 1125
imp 1126 86
imp 1127 193
all 1128
= 872 0
imp 1130 846
= 218 927
imp 1132 86
all 1133
imp 1134 86
= 7 927
imp 1136 86
all 1137
imp 1138 86
+ 1014 5
= 1140 17
imp 1141 86
all 1142
imp 1143 86
imp 1144 86
imp 1139 1145
imp 1146 86
imp 1135 1147
imp 1148 86
imp 1131 1149
imp 1150 86
imp 1151 193
all 1152
= 990 5
imp 1154 86
all 1155
imp 1156 86
imp 1153 1157
spec 862 260 982
spec 1158 129 1159
mp 1129 1160 982
mp 867 1104 1161
= 1 129
imp 1105 1163
= 1116 260
imp 1165 86
all 1166
imp 1167 86
imp 1168 86
imp 1115 1169
imp 1170 86
imp 1111 1171
imp 1172 86
imp 1164 1173
imp 1174 86
imp 1175 193
all 1176
spec 1158 114 1159
mp 1177 1178 982
mp 871 1162 1179
mp 989 1180 982
mp 885 987 1181
intro 1182
gen 1183
intro 1184
intro 1185
intro 1186
gen 1187
gen 1188
gen 1189
gen 1190
gen 1191
intro 1192
imp 858 86
all 1194
spec 456 1 982
spec 455 5 1196
imp 193 307
imp 307 193
imp 1199 86
imp 1198 1200
= 114 0
imp 1202 431
= 218 129
imp 1204 86
all 1205
imp 1206 86
+ 477 5
= 1208 114
imp 1209 86
all 1210
imp 1211 86
imp 1212 86
imp 503 1213
imp 1214 86
imp 1207 1215
imp 1216 86
imp 1203 1217
imp 1218 86
= 477 114
imp 1220 86
all 1221
imp 1222 86
imp 193 1223
imp 1223 193
imp 1225 86
imp 1224 1226
imp 1227 86
imp 1219 1228
imp 430 407
= 441 129
imp 1231 86
all 1232
imp 1233 86
imp 1234 86
imp 440 1235
imp 1236 86
imp 436 1237
imp 1238 86
imp 1230 1239
imp 1240 86
imp 193 255
imp 255 193
imp 1243 86
imp 1242 1244
imp 1245 86
imp 1241 1246
all 1247
spec 844 5 982
spec 1248 17 1249
spec 1229 1 1250
mp 858 1251 982
mp 1198 982 982
intro 1253
intro 1254
mp 1201 1252 1255
intro 1256
dne 1257
imp 1219 193
spec 1259 1 982
mp 858 1260 982
mp 193 1258 1261
mp 307 982 1262
intro 1263
gen 1264
mp 1195 1197 1265
intro 1266
dne 1267
intro 1268
gen 1269
gen 1270
mp 863 1193 1271
intro 1272
+ 129 150
= 1274 464
imp 1275 86
all 1276
imp 1277 86
imp 1278 86
all 1279
imp 1280 86
+ 0 477
= 486 1282
imp 1283 86
all 1284
imp 1285 86
imp 1286 86
all 1287
imp 1288 86
imp 1289 315
spec 473 5 982
spec 1290 17 1291
+ 260 475
= 1293 478
imp 1294 86
all 1295
imp 1296 86
imp 1297 86
all 1298
imp 1299 86
+ 17 616
= 1301 628
imp 1302 86
all 1303
imp 1304 86
imp 1305 86
all 1306
imp 1307 86
imp 704 1308
all 1309
spec 497 5 982
spec 1310 1 1311
spec 495 17 1312
+ 260 477
= 486 1314
imp 1315 86
all 1316
imp 1317 86
imp 1318 86
all 1319
imp 1320 86
imp 424 1321
imp 430 1163
= 441 260
imp 1324 86
all 1325
imp 1326 86
imp 1327 86
imp 440 1328
imp 1329 86
imp 436 1330
imp 1331 86
imp 1323 1332
imp 1333 86
+ 340 303
= 463 1335
imp 1336 86
all 1337
imp 1338 86
imp 1339 86
all 1340
imp 1341 86
imp 1334 1342
all 1343
spec 613 17 982
spec 1344 5 1345
spec 1322 1 1346
mp 452 1347 982
mp 610 1313 1348
subst 1300 1 0 982 1349
mp 1281 1292 1350
intro 1351
mp 837 982 1352
imp 406 193
= 413 0
imp 1355 86
all 1356
imp 1357 86
imp 1358 86
imp 391 1359
imp 1360 86
imp 412 1361
imp 1362 86
imp 1354 1363
imp 1364 86
imp 1365 86
all 1366
imp 833 86
all 1368
imp 1369 86
spec 456 0 982
spec 1370 5 1371
imp 1202 193
= 1208 0
imp 1374 86
all 1375
imp 1376 86
imp 1377 86
imp 503 1378
imp 1379 86
imp 1207 1380
imp 1381 86
imp 1373 1382
imp 1383 86
imp 1384 193
spec 835 17 982
spec 1385 1 1386
mp 1365 1387 982
= 1293 1282
imp 1389 86
all 1390
imp 1391 86
imp 1392 86
all 1393
imp 1394 86
imp 1395 106
imp 106 1395
imp 1397 86
imp 1396 1398
= 17 129
imp 1202 1400
= 557 129
imp 1402 86
all 1403
imp 1404 86
+ 477 114
= 1406 260
imp 1407 86
all 1408
imp 1409 86
imp 1410 86
imp 1405 1411
imp 1412 86
imp 1207 1413
imp 1414 86
imp 1401 1415
imp 1416 86
+ 340 616
+ 0 329
= 1418 1419
imp 1420 86
all 1421
imp 1422 86
imp 1423 86
all 1424
imp 1425 86
imp 1426 578
imp 578 1426
imp 1428 86
imp 1427 1429
imp 1430 86
imp 1384 1431
imp 1417 1432
= 5 260
imp 745 1434
= 756 340
imp 1436 86
all 1437
imp 1438 86
imp 1439 86
imp 755 1440
imp 1441 86
imp 751 1442
imp 1443 86
imp 1435 1444
imp 1445 86
imp 745 193
= 769 0
imp 1448 86
all 1449
imp 1450 86
imp 1451 86
imp 571 1452
imp 1453 86
imp 751 1454
imp 1455 86
imp 1447 1456
imp 1457 86
+ 872 781
+ 0 783
= 1459 1460
imp 1461 86
all 1462
imp 1463 86
imp 1464 86
all 1465
imp 1466 86
imp 1467 106
imp 106 1467
imp 1469 86
imp 1468 1470
imp 1471 86
imp 1458 1472
imp 1446 1473
all 1474
= 260 0
= 5 340
imp 1476 1477
= 218 340
imp 1479 86
all 1480
imp 1481 86
= 171 340
imp 1483 86
all 1484
imp 1485 86
+ 783 17
= 1487 872
imp 1488 86
all 1489
imp 1490 86
imp 1491 86
imp 1486 1492
imp 1493 86
imp 1482 1494
imp 1495 86
imp 1478 1496
imp 1497 86
imp 1476 431
= 7 340
imp 1500 86
all 1501
imp 1502 86
+ 783 5
= 1504 114
imp 1505 86
all 1506
imp 1507 86
imp 1508 86
imp 1503 1509
imp 1510 86
imp 1482 1511
imp 1512 86
imp 1499 1513
imp 1514 86
+ 927 1047
+ 129 990
= 1516 1517
imp 1518 86
all 1519
imp 1520 86
imp 1521 86
all 1522
imp 1523 86
imp 1524 106
imp 106 1524
imp 1526 86
imp 1525 1527
imp 1528 86
imp 1515 1529
imp 1498 1530
all 1531
all 1532
imp 1105 746
= 171 872
imp 1535 86
all 1536
imp 1537 86
+ 990 17
= 1539 129
imp 1540 86
all 1541
imp 1542 86
imp 1543 86
imp 1538 1544
imp 1545 86
imp 1111 1546
imp 1547 86
imp 1534 1548
imp 1549 86
imp 1105 431
= 1116 114
imp 1552 86
all 1553
imp 1554 86
imp 1555 86
imp 1115 1556
imp 1557 86
imp 1111 1558
imp 1559 86
imp 1551 1560
imp 1561 86
* 927 5
+ 260 1563
+ 129 1014
= 1564 1565
imp 1566 86
all 1567
imp 1568 86
imp 1569 86
all 1570
imp 1571 86
imp 1572 106
imp 106 1572
imp 1574 86
imp 1573 1575
imp 1576 86
imp 1562 1577
imp 1550 1578
all 1579
all 1580
all 1581
spec 802 17 982
spec 1582 114 1583
spec 1533 0 1584
spec 1475 5 1585
spec 1433 1 1586
mp 816 1587 982
mp 1365 1588 982
mp 1396 982 982
intro 1590
intro 1591
mp 1399 1589 1592
intro 1593
dne 1594
= 303 129
imp 1596 86
all 1597
imp 1598 86
= 477 5
imp 1600 86
all 1601
imp 1602 86
= 1301 1419
imp 1604 86
all 1605
imp 1606 86
imp 1607 86
all 1608
imp 1609 86
imp 1603 1610
spec 647 17 982
spec 1611 114 1612
mp 1599 1613 982
mp 1395 1595 1614
subst 578 1 0 1388 1615
mp 430 982 1616
intro 1617
gen 1618
mp 1367 1372 1619
intro 1620
dne 1621
intro 1622
mp 838 1353 1623
intro 1624
intro 1625
gen 1626
gen 1627
gen 1628
mp 845 1273 1629
intro 1630
= 0 0
imp 430 1632
+ 67 0
= 1634 0
imp 1635 86
all 1636
imp 1637 86
imp 1638 86
imp 436 1639
imp 1640 86
imp 436 1641
imp 1642 86
imp 1633 1643
imp 1644 86
= 805 0
imp 1646 86
all 1647
imp 1648 86
imp 1649 86
imp 689 1650
imp 1651 86
imp 412 1652
imp 1653 86
imp 499 1654
imp 1655 86
imp 1365 106
imp 1656 1657
imp 1202 430
= 171 129
imp 1660 86
all 1661
imp 1662 86
+ 477 17
= 1664 0
imp 1665 86
all 1666
imp 1667 86
imp 1668 86
imp 1663 1669
imp 1670 86
imp 1207 1671
imp 1672 86
imp 1659 1673
imp 1674 86
imp 1384 106
imp 1675 1676
all 1677
all 1658
all 1679
spec 821 0 982
spec 1680 5 1681
spec 1678 1 1682
spec 1658 0 1683
mp 833 1684 982
refl 0
law 1686
intro 1687
mp 1633 982 1688
mp 436 982 982
* 5 0
+ 1691 0
= 1692 0
spec 1636 0 982
* 17 0
+ 1695 0
= 1696 1
+ 0 0
add0 0
law 1699
+ 1 0
= 1696 1701
mul0 5
law 1703
refl 1692
law 1705
subst 1702 1691 0 1704 1706
subst 1697 1698 0 1700 1707
mp 1693 1694 1708
intro 1709
mp 1638 1690 1710
intro 1711
intro 1712
mp 1642 1689 1713
intro 1714
mp 1645 1685 1715
intro 1716
gen 1717
gen 1718
mp 836 1631 1719
intro 1720
imp 406 86
imp 1405 807
imp 1723 86
= 1664 260
imp 1725 86
all 1726
imp 1727 86
imp 1728 86
imp 1663 1729
imp 1730 86
= 114 17
imp 561 1726
imp 1733 86
imp 1732 86
imp 106 1735
= 536 260
imp 1737 86
all 1738
imp 1739 86
+ 475 114
= 1741 260
imp 1742 86
imp 1740 1743
imp 1744 86
+ 537 1
= 1746 340
imp 1747 86
all 1748
imp 1749 86
* 260 17
+ 1751 129
= 1752 340
imp 1753 86
imp 1750 1754
imp 1755 86
+ 616 1
= 1757 340
imp 1758 86
imp 1503 1759
imp 1760 86
= 129 1
imp 1762 86
imp 37 1763
imp 1764 86
imp 1761 1765
imp 1756 1766
s 340
+ 1768 1
= 1769 872
imp 1770 86
all 1771
imp 1772 86
* 340 114
+ 1774 260
= 1775 872
imp 1776 86
imp 1773 1777
imp 1778 86
+ 781 1
= 1780 872
imp 1781 86
imp 1115 1782
imp 1783 86
= 260 1
imp 1785 86
imp 577 1786
imp 1787 86
imp 1784 1788
imp 1779 1789
all 1790
= 557 927
imp 1792 86
all 1793
imp 1794 86
* 872 129
+ 1796 17
= 1797 927
imp 1798 86
imp 1795 1799
imp 1800 86
+ 1047 1
= 1802 927
imp 1803 86
imp 1139 1804
imp 1805 86
= 129 5
imp 1807 579
imp 1808 86
imp 1806 1809
imp 1801 1810
all 1811
all 1812
= 557 957
imp 1814 86
all 1815
imp 1816 86
* 927 114
+ 1818 17
= 1819 957
imp 1820 86
imp 1817 1821
imp 1822 86
= 7 957
imp 1824 86
all 1825
imp 1826 86
+ 1563 1
= 1828 957
imp 1829 86
imp 1827 1830
imp 1831 86
imp 1832 581
imp 1823 1833
all 1834
all 1835
all 1836
= 563 1050
imp 1838 86
imp 561 1839
imp 1840 86
= 572 1050
imp 1842 86
imp 571 1843
imp 1844 86
imp 1845 581
imp 1841 1846
all 1847
all 1848
all 1849
all 1850
spec 588 260 982
spec 1851 129 1852
spec 1837 5 1853
spec 1813 114 1854
spec 1791 1 1855
spec 1767 17 1856
mp 1745 1857 982
mp 1734 1858 982
mp 1732 982 982
intro 1860
intro 1861
mp 1736 1859 1862
intro 1863
dne 1864
intro 1865
mp 561 982 982
mp 1725 1867 982
intro 1868
mp 1734 1866 1869
mp 1732 982 1870
intro 1871
gen 1872
mp 1727 982 1873
intro 1874
dne 1875
intro 1876
mp 1728 982 982
intro 1878
intro 1879
mp 1730 982 1880
intro 1881
dne 1882
mp 1728 1877 1883
intro 1884
mp 1663 982 982
intro 1886
intro 1887
mp 1730 982 1888
intro 1889
dne 1890
mp 1663 1885 1891
intro 1892
= 5 129
imp 1202 1894
imp 1207 1731
imp 1896 86
imp 1895 1897
mp 1896 982 982
intro 1899
intro 1900
mp 1898 982 1901
intro 1902
dne 1903
= 0 114
imp 1905 86
= 2 129
imp 1907 86
all 1908
imp 1909 86
= 0 1
imp 1911 86
imp 1912 222
imp 99 1913
spec 212 0 982
spec 1914 114 1915
spec 99 114 982
mp 1910 1916 1917
subst 193 0 114 982 1687
mp 1202 982 1919
intro 1920
mp 1906 1918 1921
mp 1207 1904 1922
mp 1731 1893 1923
intro 1924
mp 1405 982 982
mp 806 1926 982
intro 1927
mp 1724 1925 1928
mp 37 982 1929
intro 1930
gen 1931
mp 808 982 1932
intro 1933
dne 1934
intro 1935
mp 809 982 982
intro 1937
intro 1938
mp 811 982 1939
intro 1940
dne 1941
mp 809 1936 1942
intro 1943
mp 689 982 982
intro 1945
intro 1946
mp 811 982 1947
intro 1948
dne 1949
mp 689 1944 1950
intro 1951
mp 813 982 982
intro 1953
intro 1954
mp 815 982 1955
intro 1956
dne 1957
= 0 17
imp 1959 86
= 2 114
imp 1961 86
all 1962
imp 1963 86
spec 1914 17 1915
spec 99 17 982
mp 1964 1965 1966
subst 193 0 17 982 1687
mp 406 982 1968
intro 1969
mp 1960 1967 1970
mp 412 1958 1971
mp 812 1952 1972
mp 106 982 1973
intro 1974
mp 408 982 982
intro 1976
intro 1977
mp 423 982 1978
intro 1979
dne 1980
mp 406 1981 982
refl 1
law 1983
subst 846 1 114 1982 1984
mp 804 982 982
intro 1986
intro 1987
mp 815 982 1988
intro 1989
dne 1990
mp 406 1991 982
subst 578 114 1 1985 1992
mp 106 982 1993
intro 1994
mp 1722 1975 1995
intro 1996
dne 1997
intro 1998
intro 1999
gen 2000
gen 2001
gen 2002
gen 2003
mp 822 1721 2004
intro 2005
imp 745 86
+ 114 781
+ 17 783
= 2008 2009
imp 2010 86
all 2011
imp 2012 86
imp 2013 86
all 2014
imp 2015 86
+ 129 1047
+ 17 990
= 2017 2018
imp 2019 86
all 2020
imp 2021 86
imp 2022 86
all 2023
imp 2024 86
= 557 340
imp 2026 86
all 2027
imp 2028 86
imp 1503 578
imp 2029 2030
imp 2025 2031
+ 114 1563
+ 17 1014
= 2033 2034
imp 2035 86
all 2036
imp 2037 86
imp 2038 86
all 2039
imp 2040 86
imp 1115 106
imp 1538 2042
imp 2041 2043
all 2044
spec 694 129 982
spec 2045 5 2046
spec 2032 1 2047
= 782 2009
imp 2049 86
all 2050
imp 2051 86
imp 2052 86
all 2053
imp 2054 86
+ 260 783
= 2008 2056
imp 2057 86
all 2058
imp 2059 86
imp 2060 86
all 2061
imp 2062 86
+ 340 990
= 2017 2064
imp 2065 86
all 2066
imp 2067 86
imp 2068 86
all 2069
imp 2070 86
+ 340 1047
= 2072 2018
imp 2073 86
all 2074
imp 2075 86
imp 2076 86
all 2077
imp 2078 86
imp 2079 2025
imp 2071 2080
+ 114 1014
= 1564 2082
imp 2083 86
all 2084
imp 2085 86
imp 2086 86
all 2087
imp 2088 86
= 1564 2034
imp 2090 86
all 2091
imp 2092 86
imp 2093 86
all 2094
imp 2095 86
imp 2041 2096
imp 2089 2097
all 2098
* 957 5
+ 129 2100
+ 114 1038
= 2101 2102
imp 2103 86
all 2104
imp 2105 86
imp 2106 86
all 2107
imp 2108 86
+ 114 2100
+ 17 1038
= 2110 2111
imp 2112 86
all 2113
imp 2114 86
imp 2115 86
all 2116
imp 2117 86
= 2101 2111
imp 2119 86
all 2120
imp 2121 86
imp 2122 86
all 2123
imp 2124 86
imp 2118 2125
imp 2109 2126
all 2127
all 2128
spec 716 129 982
spec 2129 5 2130
spec 2099 114 2131
spec 2081 1 2132
imp 1476 1163
= 1504 260
imp 2135 86
all 2136
imp 2137 86
imp 2138 86
imp 1503 2139
imp 2140 86
imp 1482 2141
imp 2142 86
imp 2134 2143
imp 2144 86
+ 17 1047
= 2146 2064
imp 2147 86
all 2148
imp 2149 86
imp 2150 86
all 2151
imp 2152 86
imp 2145 2153
imp 430 1106
= 441 340
imp 2156 86
all 2157
imp 2158 86
imp 2159 86
imp 440 2160
imp 2161 86
imp 436 2162
imp 2163 86
imp 2155 2164
imp 2165 86
+ 872 303
= 463 2167
imp 2168 86
all 2169
imp 2170 86
imp 2171 86
all 2172
imp 2173 86
imp 2166 2174
all 2175
spec 613 114 982
spec 2176 129 2177
spec 2154 5 2178
mp 767 2179 982
mp 2063 2133 2180
+ 129 781
= 2182 2009
imp 2183 86
all 2184
imp 2185 86
imp 2186 86
all 2187
imp 2188 86
+ 260 990
= 2072 2190
imp 2191 86
all 2192
imp 2193 86
imp 2194 86
all 2195
imp 2196 86
+ 260 1047
= 2198 2018
imp 2199 86
all 2200
imp 2201 86
imp 2202 86
all 2203
imp 2204 86
imp 2205 2079
imp 2197 2206
+ 872 1563
= 2208 2082
imp 2209 86
all 2210
imp 2211 86
imp 2212 86
all 2213
imp 2214 86
= 2208 2034
imp 2216 86
all 2217
imp 2218 86
imp 2219 86
all 2220
imp 2221 86
imp 2041 2222
imp 2215 2223
all 2224
spec 2129 114 2130
spec 2225 17 2226
spec 2207 1 2227
mp 791 2228 982
+ 17 781
= 2230 784
imp 2231 86
all 2232
imp 2233 86
imp 2234 86
all 2235
imp 2236 86
+ 114 1047
= 2238 2018
imp 2239 86
all 2240
imp 2241 86
imp 2242 86
all 2243
imp 2244 86
+ 114 990
= 2146 2246
imp 2247 86
all 2248
imp 2249 86
imp 2250 86
all 2251
imp 2252 86
imp 2245 2253
+ 17 1563
= 2255 2082
imp 2256 86
all 2257
imp 2258 86
imp 2259 86
all 2260
imp 2261 86
imp 2041 2262
all 2263
spec 497 129 982
spec 2264 1 2265
spec 2254 17 2266
imp 1476 407
= 1504 129
imp 2269 86
all 2270
imp 2271 86
imp 2272 86
imp 1503 2273
imp 2274 86
imp 1482 2275
imp 2276 86
imp 2268 2277
imp 2278 86
= 2146 2190
imp 2280 86
all 2281
imp 2282 86
imp 2283 86
all 2284
imp 2285 86
imp 2279 2286
spec 1344 129 1345
spec 2287 1 2288
mp 780 2289 982
mp 2237 2267 2290
mp 2189 2229 2291
mp 2055 2181 2292
mp 2016 2048 2293
mp 764 982 982
intro 2295
intro 2296
mp 766 982 2297
intro 2298
dne 2299
= 0 129
imp 2301 86
= 2 260
imp 2303 86
all 2304
imp 2305 86
spec 1914 129 1915
spec 99 129 982
mp 2306 2307 2308
subst 193 0 129 982 1687
mp 745 982 2310
intro 2311
mp 2302 2309 2312
mp 751 2300 2313
mp 755 982 982
intro 2315
intro 2316
mp 762 2314 2317
intro 2318
dne 2319
mp 755 2294 2320
mp 777 982 982
intro 2322
intro 2323
mp 779 982 2324
intro 2325
dne 2326
mp 751 2327 2313
mp 571 982 982
intro 2329
intro 2330
mp 775 2328 2331
intro 2332
dne 2333
mp 571 2321 2334
mp 106 982 2335
intro 2336
mp 768 982 982
intro 2338
intro 2339
mp 779 982 2340
intro 2341
dne 2342
mp 745 2343 982
subst 846 1 17 2344 1984
+ 260 728
+ 129 48
= 2346 2347
imp 2348 86
all 2349
imp 2350 86
imp 2351 86
all 2352
imp 2353 86
imp 2354 1732
imp 1732 2354
imp 2356 86
imp 2355 2357
+ 340 728
= 2359 730
imp 2360 86
all 2361
imp 2362 86
imp 2363 86
all 2364
imp 2365 86
imp 2366 1762
imp 1762 2366
imp 2368 86
imp 2367 2369
imp 2370 86
spec 743 114 982
spec 2371 17 2372
mp 2355 982 982
intro 2374
intro 2375
mp 2358 2373 2376
intro 2377
dne 2378
+ 340 66
+ 260 67
= 2380 2381
imp 2382 86
all 2383
imp 2384 86
imp 2385 86
all 2386
imp 2387 86
subst 2388 129 0 982 982
mp 2354 2379 2389
subst 1762 17 1 2345 2390
mp 747 982 982
intro 2392
intro 2393
mp 766 982 2394
intro 2395
dne 2396
mp 745 2397 982
subst 578 114 1 2391 2398
mp 106 982 2399
intro 2400
mp 2007 2337 2401
intro 2402
dne 2403
intro 2404
mp 792 982 2405
= 2008 784
imp 2407 86
all 2408
imp 2409 86
imp 2410 86
all 2411
imp 2412 86
+ 114 783
= 782 2414
imp 2415 86
all 2416
imp 2417 86
imp 2418 86
all 2419
imp 2420 86
= 2072 1517
imp 2422 86
all 2423
imp 2424 86
imp 2425 86
all 2426
imp 2427 86
imp 2025 2079
imp 2428 2429
spec 2225 5 2226
spec 2430 17 2431
= 2146 1517
imp 2433 86
all 2434
imp 2435 86
imp 2436 86
all 2437
imp 2438 86
imp 2025 2439
spec 2264 5 2265
spec 2440 114 2441
mp 2063 2442 2180
mp 2421 2432 2443
refl 5
law 2445
subst 431 5 1 982 2446
subst 2286 1 5 2447 2290
mp 2413 2444 2448
intro 2449
mp 793 2406 2450
intro 2451
intro 2452
intro 2453
gen 2454
gen 2455
gen 2456
gen 2457
gen 2458
mp 803 2006 2459
intro 2460
* 0 17
+ 129 2462
= 2463 1
= 729 1
+ 17 0
add0 17
law 2467
= 729 115
spec 49 1 982
refl 730
law 2471
subst 2469 48 0 2470 2472
subst 2465 2466 17 2468 2473
subst 2464 730 17 2474 982
= 1 2463
+ 114 0
add0 114
law 2478
= 2463 130
spec 49 5 982
refl 729
law 2482
subst 2480 728 0 2481 2483
subst 2464 2477 114 2479 2484
subst 2476 729 114 2485 2483
subst 1762 729 17 2475 2486
mp 1732 982 2487
intro 2488
gen 2489
mp 733 982 2490
intro 2491
dne 2492
mp 37 982 2493
intro 2494
gen 2495
mp 736 982 2496
intro 2497
dne 2498
intro 2499
mp 738 982 2500
+ 129 728
= 2502 730
imp 2503 86
all 2504
imp 2505 86
imp 2506 86
all 2507
imp 2508 86
+ 17 728
= 2510 730
imp 2511 86
all 2512
imp 2513 86
imp 2514 86
all 2515
imp 2516 86
spec 726 0 982
spec 2517 5 2518
subst 2509 5 1 982 2519
intro 2520
mp 739 2501 2521
intro 2522
gen 2523
gen 2524
mp 744 2461 2525
intro 2526
+ 5 1695
+ 5 67
= 2528 2529
imp 2530 86
all 2531
imp 2532 86
spec 723 0 982
+ 1 1691
= 2535 2535
spec 2531 0 982
refl 2535
law 2538
mp 2536 2537 2539
intro 2540
mp 2533 2534 2541
intro 2542
gen 2543
gen 2544
mp 727 2527 2545
intro 2546
= 2198 1517
imp 2548 86
all 2549
imp 2550 86
imp 2551 86
all 2552
+ 260 1014
= 2208 2554
imp 2555 86
all 2556
imp 2557 86
imp 2558 86
all 2559
imp 2560 86
+ 927 2100
+ 340 1038
= 2562 2563
imp 2564 86
all 2565
imp 2566 86
imp 2567 86
all 2568
imp 2569 86
* 927 135
+ 872 2571
= 2572 2554
imp 2573 86
all 2574
imp 2575 86
spec 2568 137 982
* 872 137
+ 340 2578
* 872 25
+ 129 2580
= 2579 2581
spec 2574 25 982
= 2572 1
* 872 114
+ 340 2585
+ 2586 1047
* 927 129
+ 872 2588
* 927 17
+ 2589 2590
= 2591 1
* 872 17
+ 260 2593
+ 2594 1047
+ 340 1818
+ 2596 2590
= 2597 1
+ 2198 2593
+ 340 2590
+ 2600 1818
= 2601 1
+ 1517 2593
+ 1564 1818
= 2604 1
* 1 872
* 17 872
+ 2607 129
+ 2606 2608
* 927 137
+ 260 2610
= 1 2611
= 2611 1
+ 2606 2607
+ 129 2614
* 5 927
* 114 927
+ 2616 2617
+ 260 2618
= 2619 1
+ 129 2607
+ 2606 2621
+ 260 2617
+ 2616 2623
+ 2616 1
= 2624 2625
+ 260 1
+ 1 260
= 2627 2628
spec 15 129 982
spec 2629 2607 2630
refl 2622
law 2632
subst 2626 2621 2608 2631 2633
+ 260 2625
+ 2616 2627
= 2635 2636
+ 340 8
+ 340 1
+ 5 2639
= 2638 2640
all 2641
spec 34 129 982
spec 2642 2606 2643
spec 2637 2607 2644
subst 2620 2622 2609 2634 2645
= 2611 2627
= 2610 1
* 872 42
* 927 676
= 2650 1
+ 990 2593
+ 1563 1818
= 2653 1
+ 2606 2593
+ 2616 1818
= 2656 2625
* 1 927
= 1014 2658
spec 63 872 982
spec 2659 17 2660
refl 2655
law 2662
subst 2657 2593 2607 2661 2663
+ 1 1818
= 2653 2665
spec 2659 1 2660
refl 2652
law 2668
subst 2666 990 2606 2667 2669
subst 2654 2655 2614 2664 2670
* 927 8
+ 1563 1014
= 2672 2673
* 957 8
+ 2100 1038
= 2675 2676
all 2677
spec 71 872 982
spec 2678 1 2679
spec 2674 17 2680
subst 2651 2652 2614 2671 2681
= 2610 1014
+ 1 114
= 115 2684
spec 15 17 982
spec 2685 1 2686
refl 2580
law 2688
subst 2683 25 42 2687 2689
subst 2648 2649 2614 2682 2690
refl 2581
law 2692
subst 2647 2580 2614 2691 2693
subst 2613 2615 2609 2646 2694
subst 2612 2581 2609 2695 2693
+ 2606 129
+ 2697 2607
+ 2616 260
+ 2699 2617
= 2700 1
+ 2699 1
= 2702 2636
* 17 957
+ 2704 5
+ 2705 1
+ 2704 8
= 2706 2707
all 2708
spec 23 2606 982
spec 2709 129 2710
spec 2703 2607 2711
subst 2701 2622 2609 2634 2712
+ 2697 2593
+ 2699 1818
= 2715 2702
refl 2714
law 2717
subst 2716 2593 2607 2661 2718
= 2604 2665
= 1564 1
+ 129 2606
spec 2629 2606 2630
= 1564 2627
refl 1517
law 2725
subst 2724 990 2606 2667 2726
subst 2721 2722 2697 2723 2727
refl 2603
law 2729
subst 2720 1517 2697 2728 2730
subst 2605 2714 2698 2719 2731
subst 2605 2698 2609 2713 2732
subst 2605 2609 2581 2696 2733
= 2601 2665
refl 2599
law 2736
subst 2735 2198 1517 982 2737
subst 2602 2603 2581 2734 2738
* 5 872
+ 2607 260
+ 2740 2741
= 1 2601
+ 2740 260
+ 2744 2607
* 17 927
+ 2746 340
+ 2747 2617
= 2748 1
+ 260 2607
+ 2740 2750
+ 340 2617
+ 2746 2752
+ 2746 1
= 2753 2754
+ 1 340
= 2639 2756
spec 15 260 982
spec 2757 2607 2758
refl 2751
law 2760
subst 2755 2750 2741 2759 2761
+ 2747 1
+ 2746 2639
= 2763 2764
* 114 957
+ 2766 5
+ 2767 1
+ 2766 8
= 2768 2769
all 2770
spec 23 2740 982
spec 2771 260 2772
spec 2765 2607 2773
subst 2749 2751 2742 2762 2774
+ 2744 2593
+ 2747 1818
= 2777 2763
refl 2776
law 2779
subst 2778 2593 2607 2661 2780
= 2600 1
+ 260 2740
spec 2757 2740 2758
= 2600 2639
spec 2659 5 2660
refl 2198
law 2787
subst 2785 1047 2740 2786 2788
subst 2782 2783 2744 2784 2789
subst 2735 2198 2744 2790 2737
subst 2602 2776 2745 2781 2791
subst 2602 2745 2742 2775 2792
subst 2743 2599 2742 2793 2737
+ 2741 2740
+ 2617 340
+ 2796 2746
= 2797 1
+ 2607 2744
+ 2617 2754
+ 2617 1
+ 2746 2801
= 2800 2802
* 129 957
+ 2804 8
+ 2804 1
+ 5 2806
= 2805 2807
all 2808
spec 34 2607 982
spec 2809 2740 2810
spec 2803 260 2811
+ 2607 2783
+ 340 2746
+ 2617 2814
= 2815 2801
refl 2813
law 2817
subst 2816 2783 2744 2784 2818
+ 2796 1
+ 2617 2639
= 2820 2821
+ 2804 5
+ 2823 1
= 2824 2805
all 2825
spec 23 2607 982
spec 2826 260 2827
spec 2822 2740 2828
subst 2798 2813 2799 2819 2829
subst 2798 2799 2742 2812 2830
+ 2741 1047
+ 2796 2590
= 2833 2820
refl 2832
law 2835
subst 2834 1047 2740 2786 2836
+ 1 2590
= 2597 2838
= 2596 1
= 2596 2639
refl 2594
law 2842
subst 2841 2593 2607 2661 2843
subst 2840 2750 2741 2759 2844
refl 2595
law 2846
subst 2839 2594 2741 2845 2847
subst 2598 2832 2795 2837 2848
subst 2598 2795 2742 2831 2849
subst 2598 2742 2599 2794 2850
subst 2598 2599 2581 2739 2851
= 2591 2838
refl 2587
law 2854
subst 2853 2586 2594 982 2855
subst 2592 2595 2581 2852 2856
* 114 872
+ 2858 340
+ 2740 2859
= 1 2591
+ 2859 2740
* 129 927
+ 2863 872
+ 2864 2746
= 2865 1
+ 2740 340
+ 2858 2867
+ 2863 2754
+ 2863 1
+ 2746 2870
= 2869 2871
* 260 957
+ 2873 8
+ 2873 1
+ 5 2875
= 2874 2876
all 2877
spec 34 2858 982
spec 2878 2740 2879
spec 2872 340 2880
+ 340 2740
+ 2858 2882
+ 872 2746
+ 2863 2884
= 2885 2870
+ 872 1
+ 1 872
= 2887 2888
spec 15 340 982
spec 2889 2740 2890
refl 2883
law 2892
subst 2886 2882 2867 2891 2893
+ 2864 1
+ 2863 2887
= 2895 2896
+ 2873 5
+ 2898 1
= 2899 2874
all 2900
spec 23 2858 982
spec 2901 340 2902
spec 2897 2740 2903
subst 2866 2883 2868 2894 2904
subst 2866 2868 2860 2881 2905
+ 2859 1047
+ 2864 2590
= 2908 2895
refl 2907
law 2910
subst 2909 1047 2740 2786 2911
= 2589 1
+ 340 2858
spec 2889 2858 2890
= 2589 2887
spec 2659 114 2660
refl 2586
law 2918
subst 2916 2585 2858 2917 2919
subst 2913 2914 2859 2915 2920
subst 2853 2586 2859 2921 2855
subst 2592 2907 2862 2912 2922
subst 2592 2862 2860 2906 2923
subst 2861 2587 2860 2924 2855
+ 2740 2858
+ 340 2926
+ 2746 2863
+ 872 2928
= 2929 1
+ 2740 2914
+ 872 2863
+ 2746 2932
= 2933 2754
refl 2931
law 2935
subst 2934 2914 2859 2915 2936
+ 872 2754
+ 2746 2887
= 2938 2939
+ 927 8
+ 927 1
+ 5 2942
= 2941 2943
all 2944
spec 34 340 982
spec 2945 2740 2946
spec 2940 2858 2947
subst 2930 2931 2860 2937 2948
= 2572 2887
= 2571 1
* 872 676
* 927 615
= 2953 1
+ 1047 2585
+ 2590 2588
= 2956 1
+ 2740 2585
+ 2746 2588
= 2959 2754
refl 2958
law 2961
subst 2960 2585 2858 2917 2962
+ 1 2588
= 2956 2964
refl 2955
law 2966
subst 2965 1047 2740 2786 2967
subst 2957 2958 2926 2963 2968
* 927 25
+ 2590 1014
= 2970 2971
spec 2678 5 2679
spec 2972 114 2973
subst 2954 2955 2926 2969 2974
= 2571 1014
+ 1 129
= 130 2977
spec 15 114 982
spec 2978 5 2979
refl 2578
law 2981
subst 2976 137 676 2980 2982
subst 2951 2952 2926 2975 2983
refl 2579
law 2985
subst 2950 2578 2926 2984 2986
subst 2584 2927 2860 2949 2987
subst 2584 2860 2587 2925 2988
subst 2584 2587 2581 2857 2989
mp 2582 2583 2990
intro 2991
mp 2576 2577 2992
intro 2993
mp 2570 982 2994
intro 2995
gen 2996
mp 2550 982 2997
intro 2998
dne 2999
mp 2561 982 3000
intro 3001
gen 3002
mp 2553 982 3003
intro 3004
dne 3005
mp 2428 982 3006
intro 3007
gen 3008
mp 631 982 3009
intro 3010
dne 3011
mp 2421 982 3012
intro 3013
gen 3014
mp 634 982 3015
intro 3016
dne 3017
intro 3018
intro 3019
gen 3020
gen 3021
gen 3022
gen 3023
mp 717 2547 3024
intro 3025
= 8 114
imp 3027 86
all 3028
imp 3029 86
imp 3030 578
imp 123 3031
spec 216 5 982
spec 3032 1 3033
+ 5 129
= 557 3035
imp 3036 86
all 3037
imp 3038 86
imp 3039 123
imp 711 3040
+ 5 260
= 171 3042
imp 3043 86
all 3044
imp 3045 86
imp 3046 110
imp 2016 3047
all 3048
spec 684 17 982
spec 3049 5 3050
spec 3041 1 3051
mp 485 3052 982
= 115 676
imp 3054 86
all 3055
imp 3056 86
= 130 5
imp 3058 86
all 3059
imp 3060 86
= 557 5
imp 3062 86
all 3063
imp 3064 86
imp 3061 3065
imp 1405 3066
= 536 17
imp 3068 86
all 3069
imp 3070 86
= 536 5
imp 3072 86
all 3073
imp 3074 86
imp 110 3075
imp 3071 3076
all 3077
spec 127 6 982
spec 3078 17 3079
spec 3067 42 3080
mp 689 3081 982
= 25 42
spec 3055 1 982
mp 3083 3084 2687
intro 3085
mp 3057 3082 3086
mp 680 3053 3087
mp 110 3034 3088
= 7 618
imp 3090 86
all 3091
imp 3092 86
= 171 3035
imp 3094 86
all 3095
imp 3096 86
imp 3097 110
imp 704 3098
spec 3049 1 3050
spec 3099 5 3100
+ 129 329
= 1301 3102
imp 3103 86
all 3104
imp 3105 86
imp 3106 86
all 3107
imp 3108 86
imp 711 3109
= 2230 2414
imp 3111 86
all 3112
imp 3113 86
imp 3114 86
all 3115
imp 3116 86
imp 2016 3117
all 3118
spec 497 17 982
spec 3119 5 3120
spec 3110 1 3121
mp 485 3122 982
mp 494 3101 3123
= 115 618
imp 3125 86
all 3126
imp 3127 86
imp 3061 188
imp 1663 3129
+ 5 17
= 557 17
imp 3132 86
all 3133
imp 3134 86
imp 110 3065
imp 3135 3136
all 3137
spec 127 195 982
spec 3138 17 3139
spec 3130 3131 3140
mp 391 3141 982
= 18 3131
spec 3126 5 982
spec 2685 5 2686
mp 3143 3144 3145
intro 3146
mp 3128 3142 3147
mp 3093 3124 3148
mp 206 3089 3149
intro 3150
intro 3151
intro 3152
gen 3153
gen 3154
gen 3155
mp 695 3026 3156
intro 3157
= 171 17
imp 3159 86
all 3160
imp 3161 86
spec 183 5 982
+ 676 1
= 3164 17
imp 3165 86
all 3166
imp 3167 86
= 557 615
imp 3169 86
all 3170
imp 3171 86
+ 615 1
= 3173 5
imp 3174 86
all 3175
imp 3176 86
imp 3177 3065
imp 3172 3178
spec 3078 42 3079
spec 3179 5 3180
mp 680 3181 982
imp 188 3177
imp 704 3183
+ 17 260
+ 3185 1
= 3186 5
imp 3187 86
all 3188
imp 3189 86
imp 188 3190
imp 2016 3191
all 3192
spec 674 17 982
spec 3193 1 3194
spec 3184 5 3195
mp 494 3196 3123
imp 123 86
imp 3198 391
spec 533 5 982
spec 3199 1 3200
mp 202 3201 982
mp 440 3197 3202
mp 3168 3182 3203
mp 3162 3163 3204
intro 3205
dne 3206
intro 3207
intro 3208
gen 3209
gen 3210
gen 3211
mp 685 3158 3212
intro 3213
= 25 170
imp 3215 86
all 3216
imp 3217 86
= 115 369
imp 3219 86
all 3220
imp 3221 86
imp 3065 123
imp 3222 3223
= 130 17
imp 3225 86
all 3226
imp 3227 86
imp 110 3061
imp 3228 3229
all 3230
spec 127 5 982
spec 3231 6 3232
spec 3224 1 3233
spec 104 5 982
mp 3218 3234 3235
mp 188 3236 982
+ 114 129
+ 3238 1
= 3239 17
imp 3240 86
all 3241
imp 3242 86
= 161 17
imp 3244 86
all 3245
imp 3246 86
= 3239 137
imp 3248 86
all 3249
imp 3250 86
+ 129 260
+ 3252 1
= 3253 135
imp 3254 86
all 3255
imp 3256 86
= 136 5
imp 3258 86
all 3259
imp 3260 86
= 3253 5
imp 3262 86
all 3263
imp 3264 86
imp 3261 3265
imp 3257 3266
+ 260 340
+ 3268 1
= 3269 17
imp 3270 86
all 3271
imp 3272 86
= 3269 5
imp 3274 86
all 3275
imp 3276 86
imp 110 3277
imp 3273 3278
all 3279
spec 127 618 982
spec 3280 25 3281
spec 3267 5 3282
= 115 114
imp 3284 86
all 3285
imp 3286 86
= 130 129
imp 3288 86
all 3289
imp 3290 86
= 2627 5
imp 3292 86
all 3293
imp 3294 86
+ 129 5
= 3253 3296
imp 3297 86
all 3298
imp 3299 86
imp 3295 3300
imp 3291 3301
= 2627 260
imp 3303 86
all 3304
imp 3305 86
+ 260 17
+ 3307 1
+ 260 5
= 3308 3309
imp 3310 86
all 3311
imp 3312 86
imp 110 3313
imp 3306 3314
all 3315
= 2639 114
imp 3317 86
all 3318
imp 3319 86
+ 340 17
+ 3321 1
= 3322 137
imp 3323 86
all 3324
imp 3325 86
imp 110 3326
imp 3320 3327
all 3328
all 3329
spec 146 17 982
spec 3330 17 3331
spec 3316 114 3332
spec 3302 1 3333
spec 94 17 982
mp 3287 3334 3335
= 329 5
imp 3337 86
all 3338
imp 3339 86
imp 194 3295
imp 3340 3341
spec 236 114 982
spec 3342 1 3343
+ 135 329
= 627 3345
imp 3346 86
all 3347
imp 3348 86
imp 3349 86
all 3350
imp 3351 86
imp 3352 1603
imp 1603 3352
imp 3354 86
imp 3353 3355
+ 3307 783
= 782 3357
imp 3358 86
all 3359
imp 3360 86
imp 3361 86
all 3362
imp 3363 86
imp 3364 3340
imp 3340 3364
imp 3366 86
imp 3365 3367
imp 3368 86
+ 649 990
= 2238 3370
imp 3371 86
all 3372
imp 3373 86
imp 3374 86
all 3375
imp 3376 86
= 783 5
imp 3378 86
all 3379
imp 3380 86
imp 3377 3381
imp 3381 3377
imp 3383 86
imp 3382 3384
imp 3385 86
all 3386
spec 664 114 982
spec 3387 17 3388
spec 3369 1 3389
mp 3353 982 982
intro 3391
intro 3392
mp 3356 3390 3393
intro 3394
dne 3395
= 1 137
refl 25
law 3398
subst 3397 25 5 982 3399
subst 2055 5 25 3400 982
mp 3352 3396 3401
mp 1603 3344 3402
mp 194 3403 982
mp 3061 3336 3404
mp 3251 3283 3405
= 137 1
imp 3407 3261
spec 112 25 982
spec 3408 5 3409
mp 107 3410 982
mp 3247 3406 3411
intro 3412
= 114 1
imp 3414 86
imp 3075 3415
spec 191 17 982
spec 3416 5 3417
mp 3135 3418 982
= 2477 1
= 2477 115
subst 846 1 0 982 1984
refl 2466
law 3423
subst 3421 0 1 3422 3424
subst 3420 25 5 982 3425
= 1 2477
subst 3427 2466 17 2468 3424
subst 3414 2466 5 3426 3428
mp 37 3419 3429
intro 3430
mp 194 3413 3431
mp 3243 982 3432
intro 3433
gen 3434
mp 109 3237 3435
intro 3436
dne 3437
intro 3438
intro 3439
gen 3440
gen 3441
gen 3442
mp 675 3214 3443
intro 3444
imp 1610 1603
spec 473 17 982
spec 3446 1 3447
+ 649 475
+ 2477 477
= 3449 3450
imp 3451 86
all 3452
imp 3453 86
imp 3454 86
all 3455
imp 3456 86
+ 618 616
+ 2466 329
= 3458 3459
imp 3460 86
all 3461
imp 3462 86
imp 3463 86
all 3464
imp 3465 86
= 696 1419
imp 3467 86
all 3468
imp 3469 86
imp 3470 86
all 3471
imp 3472 86
imp 3466 3473
+ 615 781
+ 618 783
= 3475 3476
imp 3477 86
all 3478
imp 3479 86
imp 3480 86
all 3481
imp 3482 86
= 2182 2414
imp 3484 86
all 3485
imp 3486 86
imp 3487 86
all 3488
imp 3489 86
imp 3483 3490
all 3491
+ 615 1047
+ 618 990
= 3493 3494
imp 3495 86
all 3496
imp 3497 86
imp 3498 86
all 3499
imp 3500 86
= 2017 2246
imp 3502 86
all 3503
imp 3504 86
imp 3505 86
all 3506
imp 3507 86
imp 3501 3508
all 3509
all 3510
spec 639 17 982
spec 3511 1 3512
spec 3492 0 3513
spec 3474 5 3514
+ 129 114
+ 3516 616
= 3517 697
imp 3518 86
all 3519
imp 3520 86
imp 3521 86
all 3522
imp 3523 86
+ 5 0
= 1 2466
add0 5
law 3527
refl 3525
law 3529
subst 3526 3525 5 3528 3530
refl 8
law 3532
spec 3110 8 3121
mp 657 3534 982
subst 3109 8 8 3533 3535
subst 3524 5 3525 3531 3536
mp 3457 3515 3537
mp 1289 3448 3538
intro 3539
mp 658 982 3540
= 3449 487
imp 3542 86
all 3543
imp 3544 86
imp 3545 86
all 3546
imp 3547 86
+ 3516 329
= 1301 3549
imp 3550 86
all 3551
imp 3552 86
imp 3553 86
all 3554
imp 3555 86
imp 3524 3556
spec 3119 8 3120
spec 3557 5 3558
+ 129 0
+ 3560 329
= 1301 3561
imp 3562 86
all 3563
imp 3564 86
imp 3565 86
all 3566
imp 3567 86
imp 3473 3466
imp 3490 3483
all 3570
imp 3508 3501
all 3572
all 3573
spec 644 17 982
spec 3574 1 3575
spec 3571 0 3576
spec 3569 5 3577
spec 1611 1 1612
mp 315 3579 982
mp 1289 3578 3580
subst 3568 8 8 3533 3581
subst 3524 3525 5 3528 3582
mp 3548 3559 3583
intro 3584
mp 659 3541 3585
intro 3586
gen 3587
gen 3588
gen 3589
mp 665 3445 3590
intro 3591
= 476 1282
imp 3593 86
all 3594
imp 3595 86
imp 3596 86
all 3597
imp 3598 86
* 114 0
+ 17 3600
= 3601 464
imp 3602 86
all 3603
imp 3604 86
spec 3597 0 982
+ 0 67
= 2528 3607
spec 3603 1 982
= 3601 1
= 150 1
* 1 17
+ 0 150
= 1 3613
= 3613 1
+ 0 3612
spec 3 3612 982
= 3613 2
* 1 114
= 303 3619
spec 63 17 982
spec 3620 1 3621
refl 3607
law 3623
subst 3618 67 3612 3622 3624
subst 3615 3616 3612 3617 3625
subst 3614 3607 3612 3626 3624
subst 3611 3612 3607 3627 3622
= 1 150
refl 67
law 3630
subst 3629 67 5 982 3631
subst 578 67 3607 3628 3632
= 3601 25
mul0 17
law 3635
refl 2528
law 3637
subst 3634 1695 0 3636 3638
subst 3610 3525 5 3528 3639
subst 3610 5 3607 3633 3640
mp 3608 3609 3641
intro 3642
mp 3605 3606 3643
intro 3644
mp 3599 982 3645
intro 3646
gen 3647
mp 232 982 3648
intro 3649
dne 3650
intro 3651
gen 3652
gen 3653
mp 648 3592 3654
intro 3655
+ 114 260
+ 3657 781
+ 3238 783
= 3658 3659
imp 3660 86
all 3661
imp 3662 86
imp 3663 86
all 3664
imp 3665 86
+ 129 340
+ 3667 1047
+ 3252 990
= 3668 3669
imp 3670 86
all 3671
imp 3672 86
imp 3673 86
all 3674
imp 3675 86
* 340 17
+ 3657 3677
= 3678 3659
imp 3679 86
all 3680
imp 3681 86
spec 3674 5 982
spec 3680 1 982
= 3678 1
+ 17 627
+ 260 3677
+ 114 3687
= 3688 1
+ 17 628
+ 114 2182
= 3691 1
* 1 260
+ 3693 618
+ 3238 781
= 1 3695
= 3695 1
+ 618 3693
* 5 340
+ 3238 3699
= 3700 1
+ 3693 114
+ 17 3702
+ 3699 1
+ 114 3704
+ 3699 115
= 3705 3706
+ 129 8
+ 5 130
= 3708 3709
all 3710
spec 34 17 982
spec 3711 3693 3712
spec 3707 114 3713
+ 114 3693
+ 17 3715
+ 129 3699
+ 114 3717
= 3718 115
spec 2978 3693 2979
refl 3716
law 3721
subst 3719 3715 3702 3720 3722
+ 114 130
= 3239 3724
+ 3296 1
= 3726 3708
all 3727
spec 23 17 982
spec 3728 114 3729
spec 3725 3693 3730
subst 3701 3716 3703 3723 3731
subst 3701 3703 3694 3714 3732
= 3695 3239
* 1 340
= 783 3735
spec 63 260 982
spec 3736 1 3737
refl 619
law 3739
subst 3734 329 3693 3738 3740
subst 3697 3698 3694 3733 3741
subst 3696 619 3694 3742 3740
= 3691 115
= 2182 1
= 2182 130
refl 628
law 3747
subst 3746 329 3693 3738 3748
subst 3745 3715 3702 3720 3749
refl 3690
law 3751
subst 3744 628 3702 3750 3752
subst 3692 3703 3694 3714 3753
subst 3692 3694 619 3743 3754
= 3688 115
refl 3686
law 3757
subst 3756 627 628 982 3758
subst 3689 3690 619 3755 3759
* 5 260
+ 3761 615
= 1 3688
+ 3761 129
+ 17 3764
* 17 340
+ 3766 1
+ 114 3767
+ 3766 115
= 3768 3769
spec 3711 3761 3712
spec 3770 129 3771
= 3687 1
+ 129 3761
spec 2629 3761 2630
= 3687 2627
spec 3736 5 3737
refl 627
law 3778
subst 3776 616 3761 3777 3779
subst 3773 3774 3764 3775 3780
subst 3756 627 3764 3781 3758
subst 3689 3765 3762 3772 3782
subst 3763 3686 3762 3783 3758
+ 615 3761
+ 3657 3766
= 3786 1
+ 17 3774
+ 260 3766
+ 114 3789
= 3790 115
refl 3788
law 3792
subst 3791 3774 3764 3775 3793
+ 3657 1
+ 114 2627
= 3795 3796
spec 3728 129 3729
spec 3797 3761 3798
subst 3787 3788 3765 3794 3799
subst 3787 3765 3762 3772 3800
= 3678 3795
refl 617
law 3803
subst 3802 616 3761 3777 3804
subst 3685 3785 3762 3801 3805
subst 3685 3762 3686 3784 3806
subst 3685 3686 619 3760 3807
mp 620 3684 3808
intro 3809
mp 3682 3683 3810
intro 3811
mp 3676 982 3812
intro 3813
gen 3814
mp 631 982 3815
intro 3816
dne 3817
mp 3666 982 3818
intro 3819
gen 3820
mp 634 982 3821
intro 3822
dne 3823
intro 3824
gen 3825
gen 3826
gen 3827
gen 3828
mp 645 3656 3829
intro 3830
= 3687 784
imp 3832 86
all 3833
imp 3834 86
spec 2195 5 982
spec 3833 1 982
= 3686 3690
+ 1 3687
+ 1 2182
= 3839 3840
= 3687 2182
imp 3841 3842
+ 1 2586
= 3844 13
= 2586 5
imp 3845 3846
all 3847
spec 46 627 982
spec 3848 628 3849
spec 3843 17 3850
= 1 3691
subst 3852 3690 3694 3754 3752
subst 3697 3694 3690 3853 3742
subst 3685 619 3690 3854 982
= 1 3678
subst 3856 617 3762 3806 3804
subst 3689 3762 617 3857 3783
subst 3689 617 3690 3855 3858
mp 3838 3851 3859
mp 629 3837 3860
intro 3861
mp 3835 3836 3862
intro 3863
mp 2197 982 3864
intro 3865
gen 3866
mp 622 982 3867
intro 3868
dne 3869
mp 791 982 3870
intro 3871
gen 3872
mp 625 982 3873
intro 3874
dne 3875
intro 3876
gen 3877
gen 3878
gen 3879
gen 3880
mp 640 3831 3881
intro 3882
+ 150 1
= 3884 129
imp 3885 86
imp 503 3886
imp 3887 86
imp 3888 86
all 3889
imp 3890 86
imp 412 3891
imp 3892 86
imp 1354 3893
imp 3894 86
imp 3895 86
all 3896
= 392 260
imp 3898 86
imp 391 3899
imp 3900 86
imp 3901 86
all 3902
imp 3903 86
imp 436 3904
imp 3905 86
imp 522 3906
imp 3907 86
imp 3908 86
all 3909
imp 3910 86
spec 530 17 982
spec 3911 5 3912
= 476 1314
imp 3914 86
all 3915
imp 3916 86
imp 3917 86
all 3918
imp 3919 86
spec 3918 1 982
+ 114 1695
= 2529 3922
spec 605 0 982
= 463 1
+ 150 17
= 3926 1
+ 129 3600
= 1 3928
= 3928 1
= 3928 130
refl 3922
law 3932
subst 3931 1695 0 3636 3933
subst 3930 2477 114 2479 3934
subst 3929 3922 114 3935 3933
= 149 260
imp 3937 86
imp 571 3938
imp 3939 86
imp 3940 86
all 3941
imp 3942 86
imp 1207 3943
imp 3944 86
imp 1659 3945
imp 3946 86
imp 1202 1163
= 1208 260
imp 3949 86
all 3950
imp 3951 86
imp 3952 86
imp 503 3953
imp 3954 86
imp 1207 3955
imp 3956 86
imp 3948 3957
imp 3958 86
imp 3959 3885
imp 3947 3960
imp 745 430
+ 1751 1
= 3963 340
imp 3964 86
imp 1503 3965
imp 3966 86
imp 3967 86
all 3968
imp 3969 86
imp 751 3970
imp 3971 86
imp 3962 3972
imp 3973 86
imp 745 1106
= 769 340
imp 3976 86
all 3977
imp 3978 86
imp 3979 86
imp 571 3980
imp 3981 86
imp 751 3982
imp 3983 86
imp 3975 3984
imp 3985 86
imp 3986 573
imp 3974 3987
all 3988
= 505 872
imp 3990 86
imp 503 3991
imp 3992 86
imp 3993 86
all 3994
imp 3995 86
imp 412 3996
imp 3997 86
imp 499 3998
imp 3999 86
= 1 340
imp 406 4001
= 413 872
imp 4003 86
all 4004
imp 4005 86
imp 4006 86
imp 391 4007
imp 4008 86
imp 412 4009
imp 4010 86
imp 4002 4011
imp 4012 86
= 392 340
imp 4013 4014
imp 4000 4015
all 4016
all 4017
spec 601 114 982
spec 4018 17 4019
spec 3989 1 4020
spec 3961 5 4021
mp 3895 4022 982
mp 816 4023 982
subst 3927 114 3922 3936 4024
+ 3612 5
= 1 3926
= 3926 42
refl 441
law 4029
subst 4028 67 3612 3622 4030
subst 4027 441 4026 4031 4030
+ 5 3612
spec 15 5 982
spec 3083 3612 4034
= 463 25
refl 2529
law 4037
subst 4036 67 3612 3622 4038
subst 3925 4033 4026 4035 4039
subst 3925 4026 441 4032 4040
subst 3925 441 3922 4025 4041
mp 3923 3924 4042
intro 4043
mp 607 3921 4044
intro 4045
mp 3920 982 4046
intro 4047
gen 4048
mp 3897 3913 4049
intro 4050
dne 4051
intro 4052
gen 4053
gen 4054
gen 4055
mp 614 3883 4056
intro 4057
imp 1202 406
+ 562 1
= 4060 260
imp 4061 86
imp 571 4062
imp 4063 86
imp 4064 86
all 4065
imp 4066 86
imp 1207 4067
imp 4068 86
imp 4059 4069
imp 4070 86
imp 3959 509
imp 4071 4072
imp 1207 4073
imp 3986 576
imp 3974 4075
imp 751 4076
all 4077
imp 4014 86
imp 391 4079
imp 4080 86
imp 4013 4081
imp 4000 4082
imp 412 4083
all 4084
all 4085
spec 595 114 982
spec 4086 17 4087
spec 4078 5 4088
spec 4074 1 4089
mp 412 4090 1971
mp 516 4091 982
mp 424 4092 982
mp 393 982 982
intro 4094
intro 4095
mp 395 4093 4096
intro 4097
dne 4098
mp 393 982 4099
intro 4100
+ 504 5
= 4102 1
spec 3 1 982
= 4102 13
= 504 1
= 504 3612
refl 66
law 4108
subst 4107 17 0 982 4109
subst 4106 728 0 2481 4110
refl 392
law 4112
subst 4105 66 0 4111 4113
subst 4103 2 1 4104 4114
subst 4103 1 114 1982 4115
mp 393 982 4116
intro 4117
mp 1722 4101 4118
intro 4119
dne 4120
intro 4121
intro 4122
gen 4123
gen 4124
gen 4125
gen 4126
mp 602 4058 4127
intro 4128
mp 513 982 982
intro 4130
intro 4131
mp 515 982 4132
intro 4133
dne 4134
mp 412 4135 982
= 4102 129
imp 4137 86
imp 1663 4138
imp 4139 86
* 260 129
+ 4141 1
= 4142 340
imp 4143 86
imp 1503 4144
imp 4145 86
= 5 17
imp 4147 86
imp 3414 4148
+ 562 5
= 4150 260
imp 4151 86
imp 755 4152
imp 4153 86
+ 4141 17
= 4155 340
imp 4156 86
imp 2029 4157
imp 4158 86
imp 1761 1809
imp 4159 4160
= 536 872
imp 4162 86
all 4163
imp 4164 86
* 340 260
+ 4166 114
= 4167 872
imp 4168 86
imp 4165 4169
imp 4170 86
= 260 5
imp 4172 3415
imp 4173 86
imp 1784 4174
imp 4171 4175
all 4176
* 872 340
+ 4178 17
= 4179 927
imp 4180 86
imp 1795 4181
imp 4182 86
= 340 5
imp 4184 579
imp 4185 86
imp 1806 4186
imp 4183 4187
all 4188
all 4189
spec 1837 114 1853
spec 4190 5 4191
spec 4177 1 4192
spec 4161 17 4193
mp 4154 4194 982
mp 1734 4195 982
mp 4147 982 982
intro 4197
intro 4198
mp 4149 4196 4199
intro 4200
dne 4201
subst 4146 5 17 4202 982
intro 4203
mp 1734 4204 1869
mp 567 982 4205
intro 4206
gen 4207
mp 1727 982 4208
intro 4209
dne 4210
intro 4211
mp 1728 4212 1883
intro 4213
mp 1663 4214 1891
intro 4215
mp 1207 1904 982
mp 1731 4216 4217
intro 4218
mp 506 982 982
intro 4220
intro 4221
mp 508 982 4222
intro 4223
dne 4224
mp 506 4219 4225
intro 4226
mp 503 982 982
intro 4228
intro 4229
mp 508 982 4230
intro 4231
dne 4232
mp 503 4227 4233
intro 4234
mp 509 4235 982
mp 4140 982 4236
intro 4237
gen 4238
mp 511 4136 4239
intro 4240
dne 4241
intro 4242
intro 4243
intro 4244
gen 4245
gen 4246
gen 4247
gen 4248
mp 596 4129 4249
intro 4250
= 260 195
imp 4252 86
all 4253
spec 362 129 982
= 218 369
imp 4256 86
all 4257
imp 4258 86
= 218 535
imp 4260 86
all 4261
imp 4262 86
imp 3075 222
imp 4263 4264
imp 110 222
imp 436 4266
all 4267
spec 127 51 982
spec 4268 170 4269
spec 4265 129 4270
imp 99 367
spec 177 0 982
spec 4272 17 4273
mp 1964 4274 1966
mp 4259 4271 4275
intro 1867
intro 4277
mp 566 982 4278
intro 4279
dne 4280
mp 561 4276 4281
mp 751 4255 4282
= 129 17
imp 577 86
imp 4284 4285
imp 4286 86
= 536 6
imp 4288 86
all 4289
imp 4290 86
* 195 129
+ 4292 114
= 4293 340
imp 4294 86
imp 4291 4295
imp 4296 86
* 195 17
+ 4298 5
= 4299 340
imp 4300 86
imp 175 4301
imp 4302 86
= 115 260
imp 4304 86
all 4305
imp 4306 86
= 2627 114
imp 4308 86
all 4309
imp 4310 86
= 2639 5
imp 4312 86
all 4313
imp 4314 86
= 8 340
imp 4316 86
all 4317
imp 4318 86
imp 4319 1785
imp 4315 4320
spec 216 129 982
spec 4321 17 4322
= 557 170
imp 4324 86
all 4325
imp 4326 86
* 6 114
+ 4328 17
= 4329 872
+ 55 129
= 4331 872
= 8 129
imp 4333 86
all 4334
imp 4335 86
imp 4332 4336
imp 4330 4337
imp 4327 4338
= 536 369
imp 4340 86
all 4341
imp 4342 86
* 170 5
+ 4344 114
= 4345 927
* 170 1
+ 4347 260
= 4348 927
imp 4349 206
imp 4346 4350
imp 4343 4351
all 4352
= 1746 535
imp 4354 86
all 4355
imp 4356 86
* 369 5
+ 4358 129
= 4359 957
+ 374 17
= 4361 957
imp 4362 206
imp 4360 4363
imp 4357 4364
all 4365
all 4366
= 543 1050
= 546 1050
imp 4369 206
imp 4368 4370
imp 541 4371
all 4372
all 4373
all 4374
= 543 1080
= 546 1080
imp 4377 206
imp 4376 4378
imp 541 4379
all 4380
all 4381
all 4382
all 4383
spec 555 340 982
spec 4384 1 4385
spec 4375 5 4386
spec 4367 114 4387
spec 4353 17 4388
spec 4339 129 4389
mp 175 4390 982
mp 4300 4391 982
mp 4294 4392 982
mp 4311 4323 4393
= 1746 170
imp 4395 86
all 4396
imp 4397 86
* 6 260
+ 4399 129
= 4400 872
+ 55 17
= 4402 872
imp 4403 4319
imp 4401 4404
imp 4398 4405
= 1769 369
imp 4407 86
all 4408
imp 4409 86
+ 4344 260
= 4411 927
+ 4347 114
= 4413 927
imp 4414 206
imp 4412 4415
imp 4410 4416
all 4417
s 872
+ 4419 1
= 4420 535
imp 4421 86
all 4422
imp 4423 86
+ 4358 340
= 4425 957
imp 4426 4363
imp 4424 4427
all 4428
all 4429
spec 4375 114 4386
spec 4430 5 4431
spec 4418 129 4432
spec 4406 17 4433
mp 4291 4434 982
mp 4294 4435 982
mp 4300 4436 982
mp 4307 4394 4437
mp 4284 982 4438
+ 4292 5
= 4293 4440
= 2977 42
imp 4442 4284
= 2628 13
imp 4444 4172
all 4445
spec 46 114 982
spec 4446 5 4447
spec 4443 4292 4448
= 4400 1
= 872 1
= 4329 4402
refl 129
law 4453
subst 1106 129 17 4438 4454
refl 4299
law 4456
subst 4452 17 129 4455 4457
= 1 4329
subst 4459 4299 340 982 4457
subst 4451 4299 4440 4458 4460
subst 4450 340 4440 4461 982
mp 4441 4449 4462
mp 577 4439 4463
intro 4464
intro 4465
mp 4300 982 982
intro 4467
intro 4468
mp 4302 982 4469
intro 4470
dne 4471
mp 4300 4466 4472
intro 4473
mp 175 982 982
intro 4475
intro 4476
mp 4302 982 4477
intro 4478
dne 4479
mp 175 4474 4480
intro 4481
+ 3619 17
= 4483 872
imp 4484 86
imp 3065 4485
imp 4486 86
subst 4487 260 195 982 982
mp 4303 4482 4488
intro 4489
mp 4294 982 982
intro 4491
intro 4492
mp 4296 982 4493
intro 4494
dne 4495
mp 4294 4490 4496
intro 4497
mp 4291 982 982
intro 4499
intro 4500
mp 4296 982 4501
intro 4502
dne 4503
mp 4291 4498 4504
intro 4505
= 1746 5
imp 4507 86
all 4508
imp 4509 86
+ 3693 129
= 4511 872
imp 4512 86
imp 4510 4513
imp 4514 86
subst 4515 260 195 982 982
mp 4297 4506 4516
mp 4287 982 4517
intro 4518
gen 4519
mp 4254 4283 4520
intro 4521
dne 4522
intro 4523
intro 4524
gen 4525
gen 4526
gen 4527
gen 4528
gen 4529
gen 4530
mp 589 4251 4531
intro 4532
* 537 17
+ 4534 129
s 4535
+ 4536 1
= 4537 4535
imp 4538 86
all 4539
imp 4540 86
spec 183 543 982
* 537 5
+ 4543 114
+ 4544 1
= 4545 4535
imp 4546 86
all 4547
imp 4548 86
= 4537 4544
imp 4550 86
all 4551
imp 4552 86
* 1768 114
+ 4554 260
s 4555
+ 4556 1
* 1768 17
+ 4558 129
= 4557 4559
imp 4560 86
all 4561
imp 4562 86
+ 4559 1
= 4564 5
imp 4565 86
all 4566
imp 4567 86
= 4557 5
imp 4569 86
all 4570
imp 4571 86
imp 4568 4572
imp 4563 4573
* 4419 129
+ 4575 340
s 4576
+ 4577 1
= 4578 17
imp 4579 86
all 4580
imp 4581 86
= 4578 5
imp 4583 86
all 4584
imp 4585 86
imp 110 4586
imp 4582 4587
all 4588
s 543
spec 127 4590 982
spec 4589 546 4591
spec 4574 543 4592
+ 4534 537
+ 4594 1
= 4595 4544
imp 4596 86
all 4597
imp 4598 86
= 4537 4594
imp 4600 86
all 4601
imp 4602 86
+ 4554 1768
= 4557 4604
imp 4605 86
all 4606
imp 4607 86
+ 4604 1
= 4609 5
imp 4610 86
all 4611
imp 4612 86
imp 4613 4572
imp 4608 4614
+ 542 535
spec 4589 4616 4591
spec 4615 546 4617
+ 4534 535
+ 4619 1
= 4620 4594
imp 4621 86
all 4622
imp 4623 86
= 4537 4619
imp 4625 86
all 4626
imp 4627 86
+ 4554 537
= 4557 4629
imp 4630 86
all 4631
imp 4632 86
+ 4629 1
= 4634 5
imp 4635 86
all 4636
imp 4637 86
imp 4638 4572
imp 4633 4639
+ 542 369
spec 4589 4641 4591
spec 4640 4616 4642
= 4590 4641
= 4536 1
imp 4645 4572
spec 112 4590 982
spec 4646 4641 4647
= 1 4619
addS 542 114
law 4650
refl 4641
law 4652
subst 4649 4641 4590 4651 4653
mp 4644 4648 4654
mp 4628 4643 4655
+ 4534 1
= 4657 4534
imp 4658 86
all 4659
imp 4660 86
+ 4554 1
= 4662 4554
imp 4663 86
all 4664
imp 4665 86
+ 4554 5
= 4634 4667
imp 4668 86
all 4669
imp 4670 86
imp 4510 4671
imp 4666 4672
+ 4575 1
= 4674 4575
imp 4675 86
all 4676
imp 4677 86
+ 4575 17
+ 4679 1
+ 4575 5
= 4680 4681
imp 4682 86
all 4683
imp 4684 86
imp 110 4685
imp 4678 4686
all 4687
s 927
* 4689 260
+ 4690 1
= 4691 114
imp 4692 86
all 4693
imp 4694 86
+ 4690 17
+ 4696 1
= 4697 137
imp 4698 86
all 4699
imp 4700 86
imp 110 4701
imp 4695 4702
all 4703
all 4704
spec 146 542 982
spec 4705 542 4706
spec 4688 369 4707
spec 4673 535 4708
spec 94 542 982
mp 4661 4709 4710
mp 541 4711 982
mp 4624 4656 4712
mp 4603 4618 4713
+ 4543 1
= 4715 4544
imp 4716 86
all 4717
imp 4718 86
= 4595 4543
imp 4720 86
all 4721
imp 4722 86
= 4609 4558
imp 4724 86
all 4725
imp 4726 86
+ 4558 1
= 4728 5
imp 4729 86
all 4730
imp 4731 86
imp 4732 4613
imp 4727 4733
+ 4575 4419
+ 4735 1
= 4736 17
imp 4737 86
all 4738
imp 4739 86
= 4736 5
imp 4741 86
all 4742
imp 4743 86
imp 110 4744
imp 4740 4745
all 4746
spec 127 4616 982
spec 4747 545 4748
spec 4734 546 4749
* 537 170
+ 4751 1
= 4752 4543
imp 4753 86
all 4754
imp 4755 86
= 4595 4751
imp 4757 86
all 4758
imp 4759 86
* 1768 369
= 4609 4761
imp 4762 86
all 4763
imp 4764 86
+ 4761 1
= 4766 5
imp 4767 86
all 4768
imp 4769 86
imp 4770 4613
imp 4765 4771
* 535 6
spec 4747 4773 4748
spec 4772 545 4774
= 4616 4773
= 4594 1
imp 4777 4613
spec 112 4616 982
spec 4778 4773 4779
= 1 4751
mulS 535 5
law 4782
refl 4773
law 4784
subst 4781 4773 4616 4783 4785
mp 4776 4780 4786
mp 4760 4775 4787
= 1746 537
imp 4789 86
all 4790
imp 4791 86
= 1769 1768
imp 4793 86
all 4794
imp 4795 86
* 1768 5
= 4766 4797
imp 4798 86
all 4799
imp 4800 86
imp 3065 4801
imp 4796 4802
= 4420 4419
imp 4804 86
all 4805
imp 4806 86
* 4419 17
+ 4808 1
* 4419 5
= 4809 4810
imp 4811 86
all 4812
imp 4813 86
imp 110 4814
imp 4807 4815
all 4816
+ 4689 1
= 4818 114
imp 4819 86
all 4820
imp 4821 86
* 4689 17
+ 4823 1
= 4824 150
imp 4825 86
all 4826
imp 4827 86
imp 110 4828
imp 4822 4829
all 4830
all 4831
spec 159 535 982
spec 4832 535 4833
spec 4817 6 4834
spec 4803 1 4835
spec 94 535 982
mp 4792 4836 4837
mp 188 4838 982
mp 4756 4788 4839
mp 4723 4750 4840
= 546 546
spec 4717 17 982
refl 546
law 4844
mp 4842 4843 4845
intro 4846
mp 4719 4841 4847
mp 4599 4714 4848
mp 4553 4593 4849
= 546 543
= 4544 1
imp 4852 4568
spec 112 546 982
spec 4853 543 4854
= 1 4535
refl 543
law 4857
subst 4856 543 260 982 4858
subst 4852 260 543 4859 982
mp 4851 4855 4860
mp 4549 4850 4861
mp 4541 4542 4862
intro 4863
imp 206 86
spec 533 1 982
spec 532 5 4866
mp 4865 4867 982
mp 188 4864 4868
intro 4869
dne 4870
intro 4871
intro 4872
intro 4873
gen 4874
gen 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 556 4533 4880
intro 4881
imp 846 86
spec 212 1 982
spec 211 5 4884
imp 3198 3030
spec 208 5 982
spec 4886 1 4887
mp 202 4888 982
mp 206 4885 4889
imp 578 123
spec 112 5 982
spec 4891 1 4892
subst 846 1 5 982 1984
mp 106 4893 4894
mp 110 982 4895
intro 4896
mp 4883 4890 4897
intro 4898
gen 4899
gen 4900
mp 534 4882 4901
intro 4902
= 392 129
imp 4904 86
imp 391 4905
imp 4906 86
imp 4907 86
all 4908
imp 4909 86
imp 4910 86
all 4911
imp 4912 86
imp 222 4913
spec 404 5 982
spec 4914 1 4915
spec 1914 1 1915
spec 99 1 982
mp 99 4917 4918
subst 193 0 1 982 1687
mp 193 982 4920
intro 4921
mp 1912 4919 4922
mp 222 4916 4923
imp 3897 86
imp 576 86
all 4926
imp 4927 86
imp 1207 4928
imp 4929 86
imp 1373 4930
imp 4931 86
imp 4932 86
all 4933
imp 4934 86
spec 4933 5 982
imp 509 4071
imp 576 3974
all 4938
imp 4081 4000
all 4940
all 4941
spec 520 114 982
spec 4942 17 4943
spec 4939 5 4944
spec 4937 1 4945
mp 396 4946 982
mp 516 4936 4947
intro 4948
mp 4935 982 4949
intro 4950
gen 4951
mp 398 982 4952
intro 4953
dne 4954
mp 4925 982 4955
intro 4956
gen 4957
mp 401 4924 4958
intro 4959
dne 4960
mp 529 982 4961
intro 4962
imp 193 1632
+ 1691 1
= 4965 17
imp 4966 86
imp 440 4967
imp 4968 86
imp 4969 86
all 4970
imp 4971 86
imp 222 4972
imp 4973 86
imp 4964 4974
imp 4975 86
spec 527 0 982
mp 4964 982 1688
imp 222 1912
spec 191 0 982
spec 4979 1 4980
mp 222 4981 982
mp 1911 4982 3422
intro 4983
dne 4984
intro 4985
mp 4973 4978 4986
intro 4987
mp 4976 4977 4988
intro 4989
mp 529 982 4990
intro 4991
mp 194 4963 4992
intro 4993
dne 4994
gen 4995
gen 4996
mp 531 4903 4997
intro 4998
spec 4979 17 4980
= 218 170
imp 5001 86
all 5002
imp 5003 86
imp 188 222
imp 5004 5005
spec 4268 195 4269
spec 5006 17 5007
spec 4272 1 4273
mp 99 5009 4918
mp 367 5008 5010
mp 391 982 982
intro 5012
intro 5013
mp 395 982 5014
intro 5015
dne 5016
mp 391 5011 5017
mp 412 5000 5018
refl 17
law 5020
subst 407 17 0 982 5021
mp 1959 5019 5022
intro 5023
dne 5024
intro 5025
mp 499 982 5026
spec 510 1 982
mp 396 5028 982
intro 5029
intro 5030
mp 513 5027 5031
intro 5032
intro 5033
gen 5034
gen 5035
gen 5036
gen 5037
mp 521 4999 5038
intro 5039
= 696 3102
imp 5041 86
all 5042
imp 5043 86
imp 5044 86
all 5045
imp 5046 86
= 2182 2056
imp 5048 86
all 5049
imp 5050 86
imp 5051 86
all 5052
imp 5053 86
spec 5052 1 982
= 478 476
spec 5042 5 982
+ 129 1751
= 1 5058
refl 476
law 5060
subst 5059 476 478 982 5061
mp 5056 5057 5062
intro 5063
mp 5044 5055 5064
intro 5065
mp 5054 982 5066
intro 5067
gen 5068
mp 481 982 5069
intro 5070
dne 5071
mp 5047 982 5072
intro 5073
gen 5074
mp 484 982 5075
intro 5076
dne 5077
intro 5078
gen 5079
gen 5080
gen 5081
mp 498 5040 5082
intro 5083
+ 114 148
= 477 5085
imp 5086 86
all 5087
imp 5088 86
= 477 148
imp 5090 86
all 5091
imp 5092 86
= 329 3296
imp 5094 86
all 5095
imp 5096 86
imp 5097 333
imp 3340 5098
= 783 18
imp 5100 86
all 5101
imp 5102 86
= 783 17
imp 5104 86
all 5105
imp 5106 86
imp 5103 5107
imp 3381 5108
all 5109
spec 461 114 982
spec 5110 17 5111
spec 5099 150 5112
= 150 150
spec 5091 5 982
refl 150
law 5116
mp 5114 5115 5117
intro 5118
mp 5093 5113 5119
= 303 463
spec 5087 1 982
= 475 1
= 1 5085
refl 463
law 5125
subst 5124 463 464 982 5126
+ 0 475
= 1 5128
= 5128 1
+ 0 3619
spec 3 3619 982
= 5128 2
* 1 129
= 477 5134
spec 63 114 982
spec 5135 1 5136
refl 464
law 5138
subst 5133 303 3619 5137 5139
subst 5130 5131 3619 5132 5140
subst 5129 464 3619 5141 5139
subst 5123 3619 464 5142 5137
subst 5123 464 463 5127 5143
mp 5121 5122 5144
intro 5145
mp 5089 5120 5146
mp 1223 982 5147
intro 5148
gen 5149
mp 467 982 5150
intro 5151
dne 5152
mp 307 982 5153
intro 5154
gen 5155
mp 470 982 5156
intro 5157
dne 5158
intro 5159
gen 5160
gen 5161
mp 474 5084 5162
intro 5163
= 303 3131
imp 5165 86
all 5166
imp 5167 86
= 477 17
imp 5169 86
all 5170
imp 5171 86
= 477 18
imp 5173 86
all 5174
imp 5175 86
imp 5176 1603
imp 5172 5177
= 329 17
imp 5179 86
all 5180
imp 5181 86
= 329 18
imp 5183 86
all 5184
imp 5185 86
imp 5186 3340
imp 5182 5187
all 5188
spec 319 17 982
spec 5189 1 5190
spec 5178 5 5191
mp 315 5192 982
spec 3083 1 4034
subst 1603 8 13 5194 982
mp 5168 5193 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
mp 462 5164 5201
intro 5202
imp 424 86
all 5204
imp 5205 86
imp 3959 86
all 5207
imp 5208 86
spec 5207 1 982
imp 509 3959
imp 576 3986
all 5212
imp 4081 4013
all 5214
all 5215
spec 428 114 982
spec 5216 17 5217
spec 5213 5 5218
spec 5211 1 5219
mp 396 5220 982
mp 424 5210 5221
intro 5222
mp 5209 982 5223
intro 5224
gen 5225
mp 398 982 5226
intro 5227
dne 5228
mp 5206 982 5229
intro 5230
gen 5231
mp 401 4924 5232
intro 5233
dne 5234
mp 455 982 5235
intro 5236
= 5 5
imp 193 5238
+ 56 17
= 5240 17
imp 5241 86
all 5242
imp 5243 86
imp 5244 86
imp 188 5245
imp 5246 86
imp 222 5247
imp 5248 86
imp 5239 5249
imp 5250 86
spec 453 5 982
intro 2446
mp 5239 982 5253
mp 5248 5254 4986
intro 5255
mp 5251 5252 5256
intro 5257
mp 455 982 5258
intro 5259
mp 194 5237 5260
intro 5261
dne 5262
gen 5263
gen 5264
mp 457 5203 5265
intro 5266
mp 408 982 5026
mp 391 982 5017
spec 415 5 982
mp 395 982 4096
intro 5271
dne 5272
mp 393 5270 5273
intro 5274
mp 417 5269 5275
intro 5276
intro 5277
mp 421 5268 5278
intro 5279
intro 5280
gen 5281
gen 5282
gen 5283
gen 5284
mp 429 5267 5285
intro 5286
spec 362 1 982
mp 222 5288 982
imp 3891 86
all 5290
imp 5291 86
imp 3904 86
all 5293
imp 5294 86
subst 431 5 195 982 2446
= 7 170
imp 5297 86
all 5298
imp 5299 86
+ 4347 5
= 5301 129
imp 5302 86
all 5303
imp 5304 86
imp 5305 86
imp 5300 5306
imp 5307 86
imp 5308 86
all 5309
spec 386 1 982
spec 385 17 5311
= 7 535
imp 5313 86
all 5314
imp 5315 86
+ 4358 1
= 5317 260
imp 5318 86
imp 5316 5319
imp 5320 86
imp 5321 86
all 5322
imp 5323 86
imp 5324 86
all 5325
imp 5326 86
= 7 537
imp 5328 86
all 5329
imp 5330 86
+ 542 1
= 5332 340
imp 5333 86
imp 5331 5334
imp 5335 86
imp 5336 86
all 5337
imp 5338 86
imp 5339 86
all 5340
imp 5341 86
spec 5340 1 982
= 171 369
imp 5344 86
all 5345
imp 5346 86
imp 5347 5303
imp 5348 86
spec 5322 5 982
mp 5347 982 982
mp 5302 5351 982
intro 5352
mp 5349 5350 5353
intro 5354
mp 5324 5343 5355
intro 5356
mp 5342 982 5357
intro 5358
gen 5359
mp 5304 982 5360
intro 5361
dne 5362
intro 5363
mp 5305 982 982
intro 5365
intro 5366
mp 5307 982 5367
intro 5368
dne 5369
mp 5305 5364 5370
intro 5371
mp 5300 982 982
intro 5373
intro 5374
mp 5307 982 5375
intro 5376
dne 5377
mp 5300 5372 5378
intro 5379
mp 5308 5380 982
mp 5327 982 5381
intro 5382
gen 5383
mp 5310 5312 5384
intro 5385
dne 5386
subst 5295 195 5 5296 5387
mp 5292 982 5388
intro 5389
gen 5390
mp 198 5289 5391
intro 5392
dne 5393
intro 5394
gen 5395
gen 5396
mp 405 5287 5397
intro 5398
= 375 170
imp 5400 86
all 5401
imp 5402 86
imp 5403 86
imp 373 5404
imp 5405 86
imp 5406 86
all 5407
imp 5408 86
imp 385 5409
all 5410
= 5301 0
imp 5412 86
all 5413
imp 5414 86
imp 5415 86
imp 5300 5416
imp 5417 86
imp 5418 86
all 5419
imp 5420 86
ind 385
+ 55 0
= 5423 0
imp 5424 86
all 5425
imp 5426 86
imp 5427 86
imp 367 5428
imp 5429 86
spec 5419 0 982
spec 367 1 982
mp 367 982 5432
* 195 0
+ 5434 0
= 5435 0
spec 5425 0 982
* 6 0
+ 5438 0
= 5439 1
mul0 195
law 5441
add0 5434
law 5443
subst 5440 5434 0 5442 5444
mp 5436 5437 5445
intro 5446
mp 5427 5433 5447
intro 5448
mp 5430 5431 5449
intro 5450
mp 5421 5422 5451
+ 545 5
= 5453 369
imp 5454 86
all 5455
imp 5456 86
imp 5457 86
imp 5316 5458
imp 5459 86
imp 5460 86
all 5461
imp 5462 86
mp 379 982 982
intro 5464
intro 5465
mp 381 982 5466
intro 5467
dne 5468
* 537 1
+ 5470 5
= 5471 535
imp 5472 86
all 5473
imp 5474 86
imp 5475 86
imp 5331 5476
imp 5477 86
imp 5478 86
all 5479
imp 5480 86
= 6 369
imp 5482 86
s 170
+ 5484 1
= 5485 535
imp 5486 86
all 5487
imp 5488 86
+ 545 170
= 5490 369
imp 5491 86
all 5492
imp 5493 86
imp 5494 86
imp 5489 5495
imp 5496 86
spec 5479 6 982
= 171 535
imp 5499 86
all 5500
imp 5501 86
= 170 1
imp 5503 86
s 369
+ 5505 1
= 5506 5
imp 5507 86
all 5508
imp 5509 86
imp 5504 5510
imp 3065 5511
spec 212 6 982
spec 5512 369 5513
mp 5502 5514 982
mp 5483 5515 982
mp 5489 982 5516
+ 374 6
= 5518 170
spec 5492 1 982
+ 542 170
= 5521 1
s 375
+ 542 17
s 5524
= 5525 195
refl 5523
law 5527
subst 5526 375 17 982 5528
addS 374 5
law 5530
subst 5522 5523 170 5529 5531
mp 5519 5520 5532
intro 5533
mp 5494 5517 5534
intro 5535
mp 5497 5498 5536
intro 5537
mp 5481 982 5538
intro 5539
+ 545 0
= 5541 369
imp 5542 86
all 5543
imp 5544 86
imp 5545 86
imp 4263 5546
imp 5547 86
spec 5479 0 982
spec 367 114 982
mp 4263 982 5550
* 369 195
+ 5552 0
= 5553 170
spec 5543 195 982
+ 4773 0
= 5556 1
+ 374 369
= 4616 1
+ 61 1
+ 61 170
= 5560 5561
= 1 535
= 1 170
refl 6
law 5565
subst 5564 6 369 982 5566
refl 369
law 5568
subst 5563 369 6 5567 5569
+ 55 6
refl 5571
law 5572
subst 5562 6 369 5570 5573
subst 5559 5518 170 5532 5574
mulS 369 1
law 5576
add0 5552
law 5578
subst 5557 5552 5558 5577 5579
subst 5557 5558 170 5575 5580
mp 5554 5555 5581
intro 5582
mp 5545 5551 5583
intro 5584
mp 5548 5549 5585
intro 5586
mp 5481 982 5587
intro 5588
mp 5483 5540 5589
intro 5590
dne 5591
mp 5481 982 5592
intro 5593
gen 5594
mp 378 5469 5595
intro 5596
dne 5597
intro 5598
mp 373 982 982
intro 5600
intro 5601
mp 381 982 5602
intro 5603
dne 5604
mp 373 5599 5605
mp 5463 982 5606
intro 5607
gen 5608
mp 384 982 5609
intro 5610
dne 5611
intro 5612
gen 5613
mp 5411 5452 5614
gen 5615
mp 387 5399 5616
intro 5617
gen 5010
mp 368 5618 5619
intro 5620
spec 200 1 982
mp 194 5622 4984
intro 5623
gen 5624
mp 363 5621 5625
intro 5626
mp 333 982 982
mp 337 982 982
= 56 1000
imp 5630 86
all 5631
imp 5632 86
= 56 999
imp 5634 86
all 5635
imp 5636 86
* 340 129
= 67 5638
imp 5639 86
all 5640
imp 5641 86
+ 5638 5
= 67 5643
imp 5644 86
all 5645
imp 5646 86
imp 5647 233
imp 5642 5648
spec 319 1 982
spec 318 148 5650
spec 5649 260 5651
= 67 781
imp 5653 86
all 5654
imp 5655 86
imp 898 5656
spec 327 1 982
spec 326 129 5658
spec 5657 17 5659
mp 264 5660 982
mp 5637 5652 5661
= 67 616
imp 5663 86
all 5664
imp 5665 86
imp 902 5666
spec 326 114 5658
spec 5667 5 5668
mp 268 5669 982
subst 233 150 988 982 5670
mp 5633 5662 5671
intro 5672
intro 5673
gen 5674
mp 347 5629 5675
intro 5676
mp 350 5628 5677
intro 5678
intro 5679
intro 5680
intro 5681
gen 5682
gen 5683
gen 5684
gen 5685
gen 5686
mp 361 5627 5687
intro 5688
= 477 504
imp 5690 86
all 5691
imp 5692 86
* 114 61
= 5694 66
spec 5691 61 982
* 5 17
* 129 5697
= 5698 1
* 303 5
* 475 17
= 5701 3612
refl 5700
law 5703
subst 5702 303 17 982 5704
= 1 5701
* 475 1
* 129 56
= 5707 5708
* 616 1
* 260 56
= 5710 5711
all 5712
spec 83 114 982
spec 5713 1 5714
spec 5709 5 5715
subst 5706 5700 5694 5716 5704
subst 5699 5700 66 5705 5717
mp 5695 5696 5718
intro 5719
mp 5693 982 5720
intro 5721
gen 5722
mp 306 982 5723
intro 5724
dne 5725
intro 5726
gen 5727
gen 5728
gen 5729
mp 328 5689 5730
intro 5731
= 477 649
imp 5733 86
all 5734
+ 3516 1
= 5736 129
imp 5737 86
all 5738
imp 5739 86
spec 89 129 982
subst 3381 0 17 5022 5741
intro 5742
= 115 0
imp 5744 86
all 5745
imp 5746 86
spec 301 17 982
+ 0 129
= 3239 5749
imp 5750 86
all 5751
imp 5752 86
+ 0 5
= 3726 5754
imp 5755 86
all 5756
imp 5757 86
= 130 0
imp 5759 86
all 5760
imp 5761 86
imp 5758 5762
+ 3309 1
= 5764 18
imp 5765 86
all 5766
imp 5767 86
= 2627 17
imp 5769 86
all 5770
imp 5771 86
imp 5768 5772
all 5773
spec 168 17 982
spec 5774 0 5775
spec 5763 114 5776
= 5736 5749
imp 5778 86
all 5779
imp 5780 86
= 3239 3516
imp 5782 86
all 5783
imp 5784 86
+ 260 129
= 3253 5786
imp 5787 86
all 5788
imp 5789 86
+ 5786 1
= 5791 5
imp 5792 86
all 5793
imp 5794 86
imp 5795 3265
imp 5790 5796
+ 0 114
spec 3280 649 3281
spec 5797 5798 5799
= 618 649
= 3238 1
imp 5802 3265
spec 112 618 982
spec 5803 649 5804
= 1 3516
spec 2978 17 2979
refl 649
law 5808
subst 5806 649 618 5807 5809
mp 5801 5805 5810
mp 5785 5800 5811
= 130 5749
imp 5813 86
all 5814
imp 5815 86
= 5791 260
imp 5817 86
all 5818
imp 5819 86
imp 3295 5795
imp 5820 5821
+ 340 260
+ 5823 1
= 5824 17
imp 5825 86
all 5826
imp 5827 86
= 5824 5
imp 5829 86
all 5830
imp 5831 86
imp 110 5832
imp 5828 5833
all 5834
spec 127 649 982
spec 5835 114 5836
spec 5822 5798 5837
mp 5740 5838 982
= 114 5798
imp 1762 3295
spec 112 114 982
spec 5841 5798 5842
= 1 5749
spec 3 114 982
refl 5798
law 5846
subst 5844 5798 114 5845 5847
mp 5840 5843 5848
mp 5816 5839 5849
mp 5781 5812 5850
mp 5753 5777 5851
mp 5747 5748 5852
mp 406 5743 5853
intro 5854
= 1757 129
imp 5856 86
all 5857
imp 5858 86
= 5736 616
imp 5860 86
all 5861
imp 5862 86
= 5791 3677
imp 5864 86
all 5865
imp 5866 86
+ 3677 1
= 5868 5
imp 5869 86
all 5870
imp 5871 86
imp 5872 5795
imp 5867 5873
spec 5835 477 5836
spec 5874 114 5875
= 649 477
= 3516 1
imp 5878 5795
spec 112 649 982
spec 5879 477 5880
= 1 616
refl 477
law 5883
subst 5882 477 649 982 5884
mp 5877 5881 5885
mp 5863 5876 5886
= 3963 129
imp 5888 86
all 5889
imp 5890 86
= 1757 1751
imp 5892 86
all 5893
imp 5894 86
= 5868 1774
imp 5896 86
all 5897
imp 5898 86
+ 1774 1
= 5900 5
imp 5901 86
all 5902
imp 5903 86
imp 5904 5872
imp 5899 5905
+ 2585 1
= 5907 17
imp 5908 86
all 5909
imp 5910 86
= 5907 5
imp 5912 86
all 5913
imp 5914 86
imp 110 5915
imp 5911 5916
all 5917
spec 127 477 982
spec 5918 475 5919
spec 5906 114 5920
= 2639 340
imp 5922 86
all 5923
imp 5924 86
= 5868 781
imp 5926 86
all 5927
imp 5928 86
imp 110 5929
imp 5925 5930
= 2887 872
imp 5932 86
all 5933
imp 5934 86
+ 2593 1
= 5936 1047
imp 5937 86
all 5938
imp 5939 86
imp 110 5940
imp 5935 5941
all 5942
= 2942 114
imp 5944 86
all 5945
imp 5946 86
+ 2590 1
= 5948 150
imp 5949 86
all 5950
imp 5951 86
imp 110 5952
imp 5947 5953
all 5954
all 5955
spec 159 129 982
spec 5956 129 5957
spec 5943 1 5958
spec 5931 5 5959
spec 94 129 982
mp 3306 5960 5961
mp 206 5962 4889
mp 5895 5921 5963
= 475 114
= 1751 1
imp 5966 5904
spec 112 475 982
spec 5967 114 5968
mp 5965 5969 982
mp 5891 5964 5970
mp 5859 5887 5971
mp 5740 5855 5972
mp 337 982 5973
intro 5974
spec 869 1 982
= 3102 3516
+ 1 781
= 5978 2977
= 781 129
imp 5979 5980
+ 1 2593
= 5982 13
= 2593 5
imp 5983 5984
all 5985
spec 46 329 982
spec 5986 114 5987
spec 5981 129 5988
= 782 1
+ 1751 329
+ 1774 781
= 5992 1
* 260 25
* 340 137
= 5995 1
= 5995 783
refl 5994
law 5998
subst 5997 25 5 982 5999
subst 5996 616 3516 982 6000
= 1 5995
* 340 115
+ 1774 783
= 6003 6004
* 872 8
+ 1047 990
= 6006 6007
all 6008
spec 71 260 982
spec 6009 17 6010
spec 6005 1 6011
subst 6002 5994 5991 6012 5999
subst 5993 5994 3516 6001 6013
= 782 5978
= 1 1774
refl 1751
law 6017
subst 6016 1751 129 982 6018
refl 3102
law 6020
subst 6015 129 1751 6019 6021
subst 5990 5991 3516 6014 6022
mp 5977 5989 6023
mp 334 5976 6024
intro 6025
mp 871 982 6026
intro 6027
gen 6028
mp 109 982 6029
intro 6030
dne 6031
mp 337 982 6032
intro 6033
mp 202 5975 6034
intro 6035
dne 6036
mp 337 982 6037
intro 6038
gen 6039
mp 5735 982 6040
intro 6041
dne 6042
mp 5172 982 6043
intro 6044
gen 6045
mp 306 982 6046
intro 6047
dne 6048
intro 6049
intro 6050
gen 6051
gen 6052
gen 6053
mp 320 5732 6054
intro 6055
spec 216 1 982
spec 215 0 6057
mp 300 6058 982
mp 99 6059 4918
intro 6060
gen 6061
mp 302 6056 6062
intro 6063
imp 272 578
imp 315 6065
spec 250 5 982
spec 6066 1 6067
mp 287 982 982
intro 6069
intro 6070
mp 289 982 6071
intro 6072
dne 6073
mp 284 982 982
intro 6075
intro 6076
mp 286 6074 6077
intro 6078
dne 6079
spec 283 5 6080
mp 255 982 982
intro 6082
intro 6083
mp 280 982 6084
intro 6085
dne 6086
mp 255 6081 6087
mp 278 982 982
intro 6089
intro 6090
mp 280 982 6091
intro 6092
dne 6093
mp 259 982 982
intro 6095
intro 6096
mp 277 6094 6097
intro 6098
dne 6099
mp 259 6088 6100
mp 233 6068 6101
mp 275 982 982
intro 6103
intro 6104
mp 277 6094 6105
intro 6106
dne 6107
spec 274 1 6108
mp 268 982 982
intro 6110
intro 6111
mp 289 982 6112
intro 6113
dne 6114
mp 268 6109 6115
mp 272 982 982
intro 6117
intro 6118
mp 286 6074 6119
intro 6120
dne 6121
mp 272 6116 6122
mp 247 6102 6123
intro 6124
intro 6125
gen 6126
gen 6127
gen 6128
gen 6129
mp 296 6064 6130
intro 6131
imp 430 86
imp 194 123
imp 315 6134
spec 236 5 982
spec 6135 1 6136
mp 233 6137 982
mp 194 6138 982
mp 110 3034 6139
spec 236 1 982
spec 235 5 6141
mp 247 6142 982
mp 6133 6143 982
mp 206 6140 6144
mp 106 982 6145
intro 6146
subst 431 5 0 982 2446
subst 106 0 5 6148 982
intro 6149
= 48 17
imp 6151 86
all 6152
imp 6153 86
spec 242 5 982
subst 272 1 0 982 982
mp 6154 6155 6156
mp 430 6150 6157
subst 846 1 5 6158 1984
mp 106 982 6159
intro 6160
mp 194 6147 6161
intro 6162
dne 6163
mp 106 982 6164
intro 6165
subst 578 0 1 3422 982
intro 6167
spec 242 1 982
subst 247 5 0 982 982
mp 241 6169 6170
mp 193 6168 6171
mp 106 982 6172
intro 6173
mp 6133 6166 6174
intro 6175
dne 6176
intro 6177
intro 6178
gen 6179
gen 6180
mp 251 6132 6181
intro 6182
= 1 728
refl 48
law 6185
subst 6184 48 5 982 6186
subst 578 48 0 2470 6187
mp 430 982 6188
intro 6189
gen 6190
mp 240 982 6191
intro 6192
dne 6193
intro 6194
gen 6195
mp 243 6183 6196
intro 6197
= 3884 17
imp 6199 86
all 6200
imp 6201 86
= 115 150
imp 6203 86
all 6204
imp 6205 86
= 130 148
imp 6207 86
all 6208
imp 6209 86
= 149 5
imp 6211 86
all 6212
imp 6213 86
imp 6214 3061
imp 6210 6215
imp 110 3295
imp 5772 6217
all 6218
spec 127 17 982
spec 6219 67 6220
spec 6216 5 6221
= 130 475
imp 6223 86
all 6224
imp 6225 86
imp 222 6226
spec 228 17 982
spec 6227 1 6228
mp 222 6229 4923
mp 6206 6222 6230
imp 3611 6214
spec 112 67 982
spec 6232 5 6233
mp 230 6234 982
mp 6202 6231 6235
intro 6236
= 150 303
subst 6238 1 0 982 3631
subst 3611 1695 0 3636 6239
subst 578 67 0 6240 3632
mp 430 982 6241
intro 6242
mp 194 6237 6243
mp 119 982 6244
intro 6245
gen 6246
mp 232 982 6247
intro 6248
dne 6249
intro 6250
intro 6251
gen 6252
gen 6253
mp 237 6198 6254
intro 6255
* 17 51
+ 6257 1
= 6258 66
imp 6259 86
all 6260
imp 6261 86
= 25 6257
imp 6263 86
all 6264
imp 6265 86
* 114 51
= 115 6267
imp 6268 86
all 6269
imp 6270 86
+ 6267 1
= 6272 5
imp 6273 86
all 6274
imp 6275 86
imp 6276 123
imp 6271 6277
* 5 51
spec 3231 6279 3232
spec 6278 56 6280
= 5 6279
spec 4891 6279 4892
= 1 6257
spec 53 5 982
refl 6279
law 6286
subst 6284 6279 5 6285 6287
mp 6282 6283 6288
mp 6266 6281 6289
= 25 17
imp 6291 86
all 6292
imp 6293 86
= 6272 150
imp 6295 86
all 6296
imp 6297 86
imp 222 6298
imp 3287 6299
= 149 475
imp 6301 86
all 6302
imp 6303 86
imp 110 6304
imp 3291 6305
all 6306
= 3963 150
imp 6308 86
all 6309
imp 6310 86
imp 110 6311
imp 4311 6312
all 6313
all 6314
spec 159 5 982
spec 6315 5 6316
spec 6307 51 6317
spec 6300 1 6318
spec 94 5 982
mp 6294 6319 6320
mp 222 6321 982
mp 6262 6290 6322
intro 6323
gen 6324
gen 6325
mp 229 6256 6326
intro 6327
spec 3078 1 3079
spec 3137 5 6329
imp 579 3065
imp 123 6331
spec 212 5 982
spec 6332 1 6333
mp 110 6334 982
mp 189 6335 982
mp 188 6330 6336
mp 206 6337 982
mp 3162 3163 6338
intro 6339
dne 6340
intro 6341
intro 6342
gen 6343
gen 6344
mp 217 6328 6345
intro 6346
mp 194 5622 982
= 536 114
imp 6349 86
all 6350
imp 6351 86
spec 6350 1 982
+ 535 5
= 6354 1
= 1 135
refl 137
law 6357
subst 6356 137 17 982 6358
subst 407 17 137 6359 5021
= 6354 130
+ 51 2684
+ 114 195
+ 129 6
= 1 6364
= 6364 1
+ 114 218
+ 51 5
+ 129 6368
= 6369 1
+ 51 115
+ 51 3296
= 6372 218
spec 2978 1 2979
refl 6371
law 6375
subst 6373 115 2684 6374 6376
+ 129 218
+ 51 130
= 6378 6379
+ 260 8
+ 5 2627
= 6381 6382
all 6383
spec 34 114 982
spec 6384 51 6385
spec 6380 1 6386
subst 6370 6371 6362 6377 6387
= 6364 130
= 6 1
+ 1 51
spec 15 1 982
spec 14 51 6392
+ 5 51
= 1 6394
= 6394 1
s 1701
s 3525
= 6398 195
add0 1
law 6400
refl 6397
law 6402
subst 6399 1701 1 6401 6403
addS 1 0
law 6405
subst 6396 6397 195 6404 6406
refl 6391
law 6408
subst 6395 6391 195 6407 6409
subst 6390 6391 218 6393 6410
refl 6363
law 6412
subst 6389 195 218 6411 6413
subst 6366 6367 6362 6388 6414
subst 6365 6363 6362 6415 6413
+ 51 114
+ 6417 1
+ 51 129
+ 6419 5
= 6420 1
+ 6419 1
= 6422 6379
+ 6368 1
+ 51 8
= 6424 6425
all 6426
spec 23 51 982
spec 6427 114 6428
spec 6423 1 6429
subst 6421 6371 6362 6377 6430
= 6354 13
= 535 1
+ 114 51
spec 2978 51 2979
+ 129 51
= 1 6436
= 6436 1
s 2477
s 3560
= 6440 195
refl 6439
law 6442
subst 6441 2477 114 2479 6443
addS 114 0
law 6445
subst 6438 6439 369 6444 6446
refl 6434
law 6448
subst 6437 6434 369 6447 6449
subst 6433 6434 6417 6435 6450
refl 557
law 6452
subst 6432 369 6417 6451 6453
subst 6355 6418 6362 6431 6454
subst 6355 6362 6363 6416 6455
subst 6361 195 5 5296 6456
subst 6355 137 17 6360 6457
mp 3132 6353 6458
intro 6459
mp 6352 982 6460
intro 6461
gen 6462
mp 198 6348 6463
intro 6464
dne 6465
mp 3135 982 6466
intro 6467
= 114 115
subst 6469 0 1 3422 3428
subst 3414 25 5 982 6470
mp 37 982 6471
intro 6472
dne 6473
mp 3135 982 6474
intro 6475
mp 194 6468 6476
intro 6477
dne 6478
mp 3135 982 6479
intro 6480
gen 6481
mp 109 982 6482
intro 6483
dne 6484
intro 6485
intro 6486
gen 6487
gen 6488
mp 213 6347 6489
intro 6490
imp 188 86
= 8 170
imp 6493 86
all 6494
imp 6495 86
imp 6492 6496
all 6497
imp 208 6498
all 6499
imp 99 86
imp 6501 300
all 6502
ind 208
mp 99 982 4918
intro 6505
dne 6506
intro 6507
gen 6508
mp 6503 6504 6509
= 25 369
imp 6511 86
all 6512
imp 6513 86
= 8 535
imp 6515 86
all 6516
imp 6517 86
spec 177 1 982
spec 176 17 6519
imp 3061 86
imp 6521 4336
spec 6522 1 982
imp 3061 4291
spec 177 17 982
spec 6524 1 6525
mp 123 6526 982
subst 3075 195 5 5296 6527
mp 3135 982 6528
intro 6529
mp 3198 6523 6530
mp 3030 6520 6531
subst 6518 195 5 5296 6532
mp 6514 982 6533
intro 6534
gen 6535
mp 198 6348 6536
intro 6537
dne 6538
mp 6496 982 6539
intro 6540
= 8 369
imp 6542 86
all 6543
imp 6544 86
spec 99 6 982
subst 6545 0 1 3422 6546
mp 6496 982 6547
intro 6548
mp 194 6541 6549
intro 6550
dne 6551
intro 6552
gen 6553
intro 6554
gen 6555
mp 6500 6510 6556
mp 209 6491 6557
intro 6558
= 195 0
imp 6560 86
= 6 195
imp 6562 86
all 6563
imp 6564 86
imp 6561 6565
imp 200 6566
all 6567
imp 1632 86
= 0 195
imp 6570 86
all 6571
imp 6572 86
imp 6569 6573
ind 200
mp 1632 982 1687
intro 6576
dne 6577
intro 6578
mp 6574 6575 6579
= 195 195
spec 6563 1 982
refl 195
law 6583
mp 6581 6582 6584
intro 6585
intro 6586
intro 6587
gen 6588
mp 6568 6580 6589
mp 201 6559 6590
intro 6591
mp 188 6330 982
spec 112 1 982
spec 111 5 6594
mp 846 6595 2447
mp 206 6593 6596
mp 3162 3163 6597
intro 6598
intro 6599
gen 6600
gen 6601
mp 192 6592 6602
intro 6603
nz 1
law 6605
+ 5 195
= 6607 3525
+ 1 6
= 6609 1701
= 6 0
imp 6610 6611
+ 1 170
= 6613 13
= 170 5
imp 6614 6615
all 6616
spec 46 195 982
spec 6617 0 6618
spec 6612 5 6619
+ 17 6
= 6621 1
+ 170 5
= 6623 1
subst 6624 5 3525 3531 982
+ 51 13
= 1 6623
+ 51 17
+ 6628 5
= 6629 1
+ 51 18
= 6631 218
refl 6425
law 6633
subst 6632 8 13 5194 6634
+ 6628 1
+ 51 25
= 6636 6637
spec 6427 5 6428
spec 6638 1 6639
subst 6630 6425 6626 6635 6640
= 6623 13
spec 3083 51 4034
+ 17 51
= 1 6644
= 6644 1
s 2466
= 6647 195
refl 6398
law 6649
subst 6648 3525 5 3528 6650
addS 5 0
law 6652
subst 6646 6398 6 6651 6653
refl 6394
law 6655
subst 6645 6394 6 6654 6656
subst 5503 6394 6368 6643 6657
refl 7
law 6659
subst 6642 6 6368 6658 6660
subst 6624 6424 6626 6641 6661
subst 6627 7 6626 6662 6660
+ 5 218
+ 17 6368
= 6665 1
+ 17 218
= 6667 6637
+ 114 8
+ 5 115
= 6669 6670
all 6671
spec 34 5 982
spec 6672 51 6673
spec 6668 1 6674
subst 6666 6425 6626 6635 6675
= 6621 25
refl 6607
law 6678
subst 6677 195 218 6411 6679
subst 6622 6664 6626 6676 6680
subst 6622 6626 7 6663 6681
subst 6622 7 3525 6625 6682
mp 6608 6620 6683
mp 6560 6606 6684
mp 86 982 6685
intro 6686
gen 6687
mp 181 982 6688
intro 6689
dne 6690
intro 6691
gen 6692
mp 184 6604 6693
intro 6694
spec 4325 1 982
+ 369 5
= 6697 195
subst 431 5 25 3400 2446
= 6697 1
+ 51 42
s 25
s 137
= 1 6703
= 6703 1
+ 42 51
+ 676 51
= 6707 1
+ 1 6628
= 6664 6425
spec 34 1 982
spec 33 51 6711
spec 6710 17 6712
+ 1 6644
+ 5 6434
= 6715 8
spec 2685 51 2686
refl 6714
law 6718
subst 6716 6644 6628 6717 6719
= 3164 6670
spec 23 1 982
spec 22 17 6722
spec 6721 51 6723
subst 6708 6714 6709 6720 6724
subst 6708 6709 6701 6713 6725
s 42
= 1 6707
+ 42 0
s 6729
+ 676 0
s 6731
= 6732 195
add0 42
law 6734
refl 6730
law 6736
subst 6733 6729 42 6735 6737
addS 42 0
law 6739
subst 6708 6730 6727 6738 6740
refl 6706
law 6742
subst 6728 6706 6727 6741 6743
= 6703 195
refl 6702
law 6746
subst 6745 25 42 2687 6747
subst 6705 6727 6706 6744 6748
subst 6705 6706 6701 6726 6749
subst 6704 6702 6701 6750 6747
+ 6417 5
= 6752 1
+ 51 137
= 6754 218
refl 6637
law 6756
subst 6755 25 42 2687 6757
= 6418 6371
spec 6427 17 6428
spec 6759 1 6760
subst 6753 6637 6701 6758 6761
= 6697 13
= 369 1
= 1 6434
= 6434 1
= 6439 195
refl 6647
law 6768
subst 6767 2466 17 2468 6769
addS 17 0
law 6771
subst 6766 6647 170 6770 6772
refl 6644
law 6774
subst 6765 6644 170 6773 6775
subst 6764 6644 6628 6717 6776
refl 171
law 6778
subst 6763 170 6628 6777 6779
subst 6700 6636 6701 6762 6780
subst 6700 6701 6702 6751 6781
subst 6698 25 5 6699 6782
mp 172 6696 6783
intro 6784
mp 4327 982 6785
intro 6786
gen 6787
mp 109 982 6788
intro 6789
dne 6790
intro 6791
gen 6792
gen 6793
mp 178 6695 6794
intro 6795
spec 132 1 982
+ 115 5
= 6798 18
= 3726 115
= 3296 114
imp 6800 6801
= 3308 8
= 3307 5
imp 6803 6804
all 6805
spec 40 115 982
spec 6806 17 6807
spec 6802 5 6808
+ 3296 17
= 6810 1
+ 1 676
+ 135 5
= 1 6813
= 6813 1
+ 615 5
= 6816 1
+ 5 2684
spec 6672 1 6673
spec 32 114 6819
+ 17 3296
= 6821 25
refl 6670
law 6823
subst 6822 115 2684 6374 6824
+ 17 130
= 3173 6826
= 161 6669
all 6828
spec 23 5 982
spec 6829 114 6830
spec 6827 1 6831
subst 6817 6670 6818 6825 6832
subst 6817 6818 6812 6820 6833
= 6813 13
refl 161
law 6836
subst 6835 137 676 2980 6837
subst 6815 3164 6812 6834 6838
subst 6814 161 6812 6839 6837
+ 2684 5
+ 3035 17
= 6842 1
+ 1 137
+ 5 135
= 6845 8
refl 6844
law 6847
subst 6846 137 676 2980 6848
+ 3035 1
= 6850 3709
spec 22 114 6722
spec 6851 5 6852
subst 6843 6844 6812 6849 6853
= 6810 42
refl 6798
law 6856
subst 6855 115 2684 6374 6857
subst 6811 6841 6812 6854 6858
subst 6811 6812 161 6840 6859
subst 6811 161 18 982 6860
mp 6799 6809 6861
mp 116 6797 6862
intro 6863
mp 134 982 6864
intro 6865
gen 6866
mp 164 982 6867
intro 6868
dne 6869
intro 6870
gen 6871
gen 6872
gen 6873
mp 169 6796 6874
intro 6875
+ 999 1
= 6877 148
imp 6878 86
all 6879
imp 6880 86
+ 5638 1
= 6882 999
imp 6883 86
all 6884
imp 6885 86
* 5 114
+ 6887 477
+ 999 6888
= 6889 148
spec 6884 6888 982
* 17 129
+ 6892 61
+ 5638 6893
= 6894 3619
= 1 3321
refl 3309
law 6897
subst 6896 3309 129 982 6898
subst 1106 129 3309 6899 4454
* 3321 5
+ 6892 6901
+ 5638 6902
* 3321 1
= 6903 6904
= 1 3296
refl 115
law 6907
subst 6906 115 17 982 6908
subst 407 17 115 6909 5021
= 6903 1
* 114 260
+ 6887 6912
+ 3693 6913
+ 61 6914
* 3309 115
* 3321 3296
= 1 6917
= 6917 1
* 3042 2684
+ 17 340
* 6921 3035
= 6922 1
+ 61 6887
+ 3693 6912
+ 6924 6925
+ 5697 6892
* 129 340
+ 3699 6928
+ 6927 6929
= 6930 1
+ 6887 6925
+ 61 6932
+ 6892 6929
+ 5697 6934
+ 5697 1
= 6935 6936
+ 6892 3704
+ 6892 1
+ 3699 6939
= 6938 6940
+ 6912 8
+ 6912 1
+ 5 6943
= 6942 6944
all 6945
spec 34 6887 982
spec 6946 3693 6947
spec 6941 6912 6948
refl 6933
law 6950
subst 6937 6932 6914 6949 6951
+ 6927 1
+ 5697 6939
= 6953 6954
* 17 114
+ 6956 5
+ 6957 1
+ 6956 8
= 6958 6959
all 6960
spec 23 61 982
spec 6961 6887 6962
spec 6955 6925 6963
subst 6931 6933 6915 6952 6964
* 5 2684
* 260 2684
+ 6966 6967
* 17 3035
* 340 3035
+ 6969 6970
= 6971 1
+ 6924 6967
+ 6927 6970
= 6974 6953
= 6970 1
+ 329 999
+ 781 5638
= 6978 1
+ 3693 999
+ 3699 5638
= 6981 3704
spec 3736 114 3737
refl 6980
law 6984
subst 6982 999 6912 6983 6985
+ 1 5638
= 6978 6987
refl 6977
law 6989
subst 6988 329 3693 3738 6990
subst 6979 6980 6925 6986 6991
* 340 8
+ 781 783
= 6993 6994
spec 6009 1 6010
spec 6995 114 6996
subst 6976 6977 6925 6992 6997
refl 6973
law 6999
subst 6975 6967 6925 6998 7000
+ 1 6970
= 6971 7002
= 6969 1
+ 56 6887
+ 66 6892
+ 1 6892
= 7006 7007
= 67 3612
spec 63 5 982
spec 7009 1 7010
refl 7005
law 7012
subst 7008 56 61 7011 7013
* 114 8
+ 150 303
= 7015 7016
all 7017
spec 71 5 982
spec 7018 1 7019
spec 69 114 7020
subst 7004 7005 6924 7014 7021
refl 6968
law 7023
subst 7003 6966 6924 7022 7024
subst 6972 6973 6926 7001 7025
* 6921 1
+ 67 783
= 7027 7028
* 137 1
+ 303 56
= 7030 7031
all 7032
spec 77 5 982
spec 7033 260 7034
spec 7029 2684 7035
subst 6923 6968 6926 7026 7036
subst 6923 6926 6915 6965 7037
* 3042 115
* 6921 3296
= 7040 7027
refl 7039
law 7042
subst 7041 115 2684 6374 7043
* 1 3296
= 6917 7045
spec 2757 5 2758
refl 6916
law 7048
subst 7046 3309 3042 7047 7049
subst 6919 7039 6920 7044 7050
subst 6919 6920 6915 7038 7051
subst 6918 6916 6915 7052 7049
+ 3693 6887
+ 61 7054
+ 6912 7055
+ 3699 6892
+ 5697 7057
+ 6928 7058
= 7059 1
+ 6912 7054
+ 61 7061
+ 6928 7057
+ 5697 7063
= 7064 6936
= 7063 1
+ 6912 6887
+ 3693 7067
+ 6928 6892
+ 3699 7069
= 7070 3704
+ 6928 1
+ 1 6928
= 7072 7073
spec 15 6912 982
spec 7074 6887 7075
refl 7068
law 7077
subst 7071 7067 6913 7076 7078
+ 6928 3704
+ 3699 7072
= 7080 7081
* 260 872
+ 7083 8
+ 7083 1
+ 5 7085
= 7084 7086
all 7087
spec 34 6912 982
spec 7088 3693 7089
spec 7082 6887 7090
subst 7066 7068 6914 7079 7091
refl 7062
law 7093
subst 7065 7061 6914 7092 7094
+ 6928 6936
+ 5697 7072
= 7096 7097
spec 7088 61 7089
spec 7098 7054 7099
subst 7060 7062 6915 7095 7100
* 3309 1
+ 6887 7102
+ 6912 7103
+ 6928 6902
= 7105 7072
= 6902 1
+ 61 3693
+ 6887 7108
+ 5697 3699
+ 6892 7110
= 7111 1
+ 6887 3693
+ 61 7113
+ 6892 3699
+ 5697 7115
= 7116 6936
= 6939 7007
spec 15 6887 982
spec 7118 3693 7119
refl 7114
law 7121
subst 7117 7113 7054 7120 7122
+ 6892 6936
= 7124 6954
spec 6946 61 6947
spec 7125 3693 7126
subst 7112 7114 7055 7123 7127
= 6902 6939
= 6901 1
* 3042 1
* 6921 5
= 7132 1
+ 56 329
+ 66 781
= 7135 1
+ 61 329
+ 5697 781
= 7138 6936
refl 7137
law 7140
subst 7139 329 3693 3738 7141
= 7135 5978
refl 7134
law 7144
subst 7143 56 61 7011 7145
subst 7136 7137 7108 7142 7146
spec 7029 1 7035
subst 7133 7134 7108 7147 7148
= 6901 61
refl 7102
law 7151
subst 7150 3309 3042 7047 7152
subst 7130 7131 7108 7149 7153
refl 7103
law 7155
subst 7129 7102 7108 7154 7156
subst 7107 7109 7055 7128 7157
refl 7104
law 7159
subst 7106 7103 7055 7158 7160
+ 1 6902
= 6903 7162
+ 999 7103
refl 7164
law 7165
subst 7163 999 6912 6983 7166
subst 6911 7104 7056 7161 7167
subst 6911 7056 6915 7101 7168
subst 6911 6915 6916 7053 7169
subst 6905 115 17 6910 7170
subst 6895 3309 129 6900 7171
mp 6890 6891 7172
intro 7173
mp 6886 982 7174
intro 7175
gen 7176
mp 118 982 7177
intro 7178
dne 7179
mp 6881 982 7180
intro 7181
gen 7182
mp 133 982 7183
intro 7184
dne 7185
intro 7186
intro 7187
gen 7188
gen 7189
gen 7190
gen 7191
mp 160 6876 7192
intro 7193
+ 260 114
+ 7195 1
= 7196 135
imp 7197 86
all 7198
imp 7199 86
+ 340 129
+ 7201 1
= 7202 7195
imp 7203 86
all 7204
imp 7205 86
+ 7195 8
= 7207 135
spec 7204 8 982
+ 7201 18
= 7210 2684
= 7210 3322
= 7210 1
+ 5 3657
+ 1 7214
+ 3309 115
+ 3321 3296
= 1 7217
= 7217 1
+ 3042 2684
+ 6921 3035
= 7221 1
+ 1 3657
+ 5 7223
spec 32 3657 6819
+ 260 2684
+ 5 7226
+ 340 3035
+ 17 7228
= 7229 25
= 7228 1
+ 1 7195
+ 5 7201
= 7233 8
spec 2757 114 2758
refl 7232
law 7236
subst 7234 7195 3657 7235 7237
+ 872 8
+ 5 2887
= 7239 7240
all 7241
spec 34 260 982
spec 7242 1 7243
spec 2641 114 7244
subst 7231 7232 7223 7238 7245
refl 7227
law 7247
subst 7230 7226 7223 7246 7248
+ 6921 1
+ 17 2639
= 7250 7251
spec 6829 260 6830
spec 7252 2684 7253
subst 7222 7227 7224 7249 7254
subst 7222 7224 7215 7225 7255
+ 3042 115
+ 6921 3296
= 7258 7250
refl 7257
law 7260
subst 7259 115 2684 6374 7261
+ 1 3296
= 7217 7263
refl 7216
law 7265
subst 7264 3309 3042 7047 7266
subst 7219 7257 7220 7262 7267
subst 7219 7220 7215 7256 7268
subst 7218 7216 7215 7269 7266
+ 3657 13
+ 3667 3131
= 7272 1
+ 1 3042
+ 114 7274
+ 5 6921
+ 129 7276
= 7277 1
+ 114 3042
+ 1 7279
+ 129 6921
+ 5 7281
= 7282 8
+ 129 25
= 7284 6826
spec 6384 5 6385
spec 7285 260 7286
refl 7280
law 7288
subst 7283 7279 7214 7287 7289
spec 6384 1 6385
spec 3710 3042 7291
subst 7278 7280 7215 7290 7292
+ 260 13
+ 114 7294
+ 340 3131
+ 129 7296
= 7297 130
= 7296 1
+ 1 3309
+ 5 3321
= 7301 8
refl 7300
law 7303
subst 7302 3309 3042 7047 7304
spec 2641 5 7244
subst 7299 7300 7274 7305 7306
refl 7295
law 7308
subst 7298 7294 7274 7307 7309
+ 3667 1
+ 129 2639
= 7311 7312
= 5764 6381
all 7314
spec 23 114 982
spec 7315 260 7316
spec 7313 13 7317
subst 7273 7295 7275 7310 7318
subst 7273 7275 7215 7293 7319
+ 3657 8
+ 3667 18
= 7322 7311
refl 7321
law 7324
subst 7323 8 13 5194 7325
+ 1 18
= 7210 7327
refl 7207
law 7329
subst 7328 7195 3657 7235 7330
subst 7213 7321 7271 7326 7331
subst 7213 7271 7215 7320 7332
subst 7213 7215 7216 7270 7333
subst 7212 115 17 6910 7334
subst 7211 3309 129 6900 7335
mp 7208 7209 7336
intro 7337
mp 7206 982 7338
intro 7339
gen 7340
mp 118 982 7341
intro 7342
dne 7343
mp 7200 982 7344
intro 7345
gen 7346
mp 133 982 7347
intro 7348
dne 7349
intro 7350
intro 7351
gen 7352
gen 7353
gen 7354
gen 7355
mp 147 7194 7356
intro 7357
= 3708 17
spec 4309 8 982
+ 260 18
= 7361 1
= 7361 13
= 1 3307
refl 3296
law 7365
subst 7364 3296 114 982 7366
refl 114
law 7368
subst 1163 114 3296 7367 7369
+ 1 3035
+ 3307 5
= 1 7372
= 7372 1
+ 3185 5
= 7375 1
+ 5 2977
spec 32 129 6819
+ 17 3309
= 7379 25
spec 2629 1 2630
refl 3709
law 7382
subst 7380 130 2977 7381 7383
+ 17 2627
= 3186 7385
spec 6829 129 6830
spec 7386 1 7387
subst 7376 3709 7377 7384 7388
subst 7376 7377 7371 7378 7389
= 7372 13
spec 2629 5 2630
refl 3726
law 7393
subst 7391 3296 3035 7392 7394
subst 7374 6850 7371 7390 7395
subst 7373 3726 7371 7396 7394
+ 129 13
+ 260 3131
= 7399 1
+ 5 3307
= 7401 8
refl 7263
law 7403
subst 7402 3296 3035 7392 7404
spec 2642 1 2643
spec 6383 5 7406
subst 7400 7263 7371 7405 7407
= 7361 2627
refl 3708
law 7410
subst 7409 8 13 5194 7411
subst 7362 7398 7371 7408 7412
subst 7362 7371 3726 7397 7413
subst 7363 3296 114 7370 7414
subst 7362 115 17 6910 7415
mp 7359 7360 7416
intro 7417
mp 4311 982 7418
intro 7419
gen 7420
mp 118 982 7421
intro 7422
dne 7423
mp 3228 982 7424
intro 7425
gen 7426
mp 118 982 7427
intro 7428
dne 7429
intro 7430
intro 7431
gen 7432
gen 7433
gen 7434
mp 128 7358 7435
intro 7436
= 3525 1
spec 108 0 982
= 2466 1
subst 7440 5 1 982 3528
mp 7438 7439 7441
intro 7442
intro 7443
gen 7444
gen 7445
mp 113 7437 7446
intro 7447
= 6391 195
spec 102 51 982
= 1 6
subst 7451 195 218 6411 6584
subst 6396 218 195 7452 6393
mp 7449 7450 7453
intro 7454
gen 7455
mp 105 7448 7456
intro 7457
spec 97 1 982
mp 3 7459 4104
intro 7460
gen 7461
mp 100 7458 7462
intro 7463
= 1701 1
spec 92 0 982
mp 7465 7466 6401
intro 7467
gen 7468
mp 95 7464 7469
intro 7470
* 1 0
= 7472 0
spec 87 0 982
mul0 1
law 7475
mp 7473 7474 7476
intro 7477
gen 7478
mp 90 7471 7479
intro 7480
* 66 195
* 5 195
* 17 7483
= 7482 7484
imp 81 7485
all 7486
* 56 0
* 5 7472
= 7488 7489
ind 81
* 66 0
= 7492 1
= 1695 67
= 1 1691
refl 7472
law 7496
subst 7495 7472 0 7476 7497
refl 1691
law 7499
subst 7494 0 7472 7498 7500
= 1 1695
subst 7502 1691 0 1704 7500
subst 1911 1691 7489 7501 7503
mul0 56
law 7505
subst 7493 0 7489 7504 7506
mp 7490 7491 7507
* 504 6
= 7509 1
+ 79 66
* 504 5
+ 7512 504
= 7513 1
+ 80 66
* 114 66
+ 7516 504
= 7517 1
+ 56 5
* 17 7519
+ 66 17
* 114 7521
= 7522 303
* 17 6
= 1 7524
mulS 5 1
law 7526
refl 7483
law 7528
subst 7525 7483 7519 7527 7529
refl 7520
law 7531
subst 7523 7519 7483 7530 7532
= 1 7522
* 114 392
+ 7516 303
= 7535 7536
* 129 8
+ 475 477
= 7538 7539
all 7540
spec 71 17 982
spec 7541 56 7542
spec 7537 5 7543
subst 7534 7520 7515 7544 7532
subst 7518 7520 7484 7533 7545
+ 1 504
= 7513 7547
refl 7511
law 7549
subst 7548 79 80 982 7550
subst 7514 7515 7484 7546 7551
mulS 66 1
law 7553
subst 7510 7511 7484 7552 7554
intro 7555
gen 7556
mp 7487 7508 7557
gen 7558
gen 7559
mp 84 7481 7560
intro 7561
* 649 5
= 7563 1
* 1 18
* 5 649
= 7566 1
+ 3612 61
+ 6887 5697
= 7569 1
+ 67 61
+ 150 5697
= 7572 3884
spec 63 1 982
spec 62 5 7574
refl 7571
law 7576
subst 7573 61 56 7575 7577
+ 1 5697
= 7569 7579
spec 62 17 7574
refl 7568
law 7582
subst 7580 3612 67 7581 7583
subst 7570 7571 74 7578 7584
* 5 115
+ 6887 56
= 7586 7587
spec 71 1 982
spec 70 17 7589
spec 7588 5 7590
subst 7567 7568 74 7585 7591
* 649 1
* 1 649
= 7593 7594
spec 63 18 982
spec 7595 1 7596
subst 7564 7565 74 7592 7597
gen 7598
gen 7599
gen 7600
mp 78 7562 7601
intro 7602
* 17 6607
* 17 195
+ 66 7605
= 7604 7606
imp 69 7607
all 7608
* 5 1701
+ 56 1691
= 7610 7611
ind 69
* 17 3525
= 7614 1
= 66 1
+ 56 0
+ 66 0
= 7618 392
refl 7617
law 7620
subst 7619 0 1691 7503 7621
= 1 7618
add0 56
law 7624
subst 7623 7617 56 7625 7621
subst 7616 7617 7611 7622 7626
= 7614 67
refl 7610
law 7629
subst 7628 1701 1 6401 7630
subst 7615 56 7611 7627 7631
mp 7612 7613 7632
* 114 6621
= 7634 1
* 17 9
s 18
* 114 7637
= 7638 1
+ 65 17
* 114 18
+ 7641 114
= 7642 1
+ 68 17
+ 504 150
+ 7645 114
= 7646 1
+ 67 17
+ 66 7648
+ 150 114
+ 504 7650
= 7651 505
* 114 6
= 1 7653
mulS 17 1
law 7655
refl 7605
law 7657
subst 7654 7605 7648 7656 7658
refl 7649
law 7660
subst 7652 7648 7605 7659 7661
+ 7645 1
+ 504 3884
= 7663 7664
+ 4150 1
+ 562 8
= 7666 7667
all 7668
spec 23 66 982
spec 7669 67 7670
spec 7665 17 7671
subst 7647 7649 7606 7662 7672
= 7642 2684
refl 7640
law 7675
subst 7674 65 68 982 7676
subst 7643 7644 7606 7673 7677
mulS 17 8
law 7679
subst 7639 7640 7606 7678 7680
= 7634 303
addS 5 1
law 7683
refl 7604
law 7685
subst 7682 6607 9 7684 7686
subst 7635 7636 7606 7681 7687
intro 7688
gen 7689
mp 7609 7633 7690
gen 7691
gen 7692
mp 72 7603 7693
intro 7694
* 195 5
= 7483 7696
imp 62 7697
all 7698
= 7472 48
ind 62
= 1691 1
subst 6184 48 0 2470 6186
subst 7702 0 48 7703 7476
mp 7700 7701 7704
= 7524 1
= 7521 1
+ 61 5
* 6 17
= 1 7709
spec 59 1 982
spec 58 5 7711
refl 7696
law 7713
subst 7710 7696 7708 7712 7714
= 7521 42
refl 7519
law 7717
subst 7716 56 61 982 7718
subst 7707 7708 7696 7715 7719
subst 7706 7519 7696 7720 7527
intro 7721
gen 7722
mp 7699 7705 7723
gen 7724
mp 64 7695 7725
intro 7726
* 6 195
+ 7483 195
= 7728 7729
imp 58 7730
all 7731
+ 7472 0
= 5434 7733
ind 58
= 5438 1
= 1 1692
add0 7472
law 7738
refl 7733
law 7740
subst 7737 7733 7472 7739 7741
subst 1911 7472 7733 7742 7498
subst 7736 0 7733 7743 5442
mp 7734 7735 7744
* 170 6
= 7746 1
+ 4344 170
= 7748 1
+ 57 6
+ 66 5
+ 7751 170
= 7752 1
+ 57 5
s 7754
+ 7751 17
s 7756
= 7757 1
+ 7519 1
s 7759
+ 7521 5
s 7761
= 7762 1
+ 7519 195
+ 7521 6
= 7765 6609
refl 7764
law 7767
subst 7766 7519 7483 7530 7768
= 1 7765
addS 7519 1
law 7771
subst 7770 7764 7760 7772 7768
subst 7763 7764 7729 7769 7773
= 7757 195
+ 7751 1
+ 392 5
= 7776 7777
+ 4102 1
+ 505 5
= 7779 7780
all 7781
spec 29 56 982
spec 7782 1 7783
spec 7778 5 7784
refl 7755
law 7786
subst 7775 7754 7759 7785 7787
subst 7758 7760 7729 7774 7788
addS 57 5
law 7790
subst 7753 7755 7729 7789 7791
= 7748 6613
subst 7793 55 57 982 5573
subst 7749 7750 7729 7792 7794
mulS 6 1
law 7796
subst 7747 5571 7729 7795 7797
intro 7798
gen 7799
mp 7732 7745 7800
gen 7801
mp 60 7727 7802
intro 7803
= 6279 1
+ 7472 1
+ 1691 5
= 7807 1
= 7807 13
refl 7806
law 7810
subst 7809 7472 0 7476 7811
subst 7808 2 1 4104 7812
mulS 1 0
law 7814
subst 7805 7806 1 7813 7815
gen 7816
mp 54 7804 7817
intro 7818
* 0 195
= 7820 0
imp 49 7821
all 7822
* 0 0
= 7824 0
ind 49
mul0 0
law 7827
mp 7825 7826 7828
* 0 6
= 7830 1
+ 48 0
+ 728 0
= 7833 1
add0 48
law 7835
subst 7834 48 0 982 7836
mulS 0 1
law 7838
subst 7831 7832 0 7837 7839
intro 7840
gen 7841
mp 7823 7829 7842
mp 50 7819 7843
intro 7844
= 115 25
imp 7846 1732
= 130 8
imp 7848 1807
all 7849
spec 40 17 982
spec 7850 5 7851
spec 7847 1 7852
= 676 1
spec 14 5 6392
subst 7854 13 8 7855 982
subst 3407 42 8 7856 2687
mp 36 7853 7857
intro 7858
gen 7859
gen 7860
gen 7861
mp 47 7845 7862
intro 7863
+ 17 195
= 7865 6607
imp 7866 37
imp 38 7867
all 7868
= 3525 1701
imp 7870 106
ind 38
subst 7440 1701 1 6401 982
subst 578 3525 1 7873 3531
intro 7874
mp 7871 7872 7875
= 6702 9
inj 25 8
law 7878
+ 114 6
= 7880 1
subst 7881 6607 9 7684 982
= 1 7880
addS 17 1
law 7884
refl 7865
law 7886
subst 7883 7865 6702 7885 7887
subst 6705 7865 9 7882 7888
mp 7877 7879 7889
mp 36 982 7890
intro 7891
intro 7892
gen 7893
mp 7869 7876 7894
gen 7895
gen 7896
mp 41 7864 7897
intro 7898
+ 114 18
= 7900 1
+ 649 5
= 7902 1
+ 3131 1
+ 17 115
= 666 7905
spec 6829 17 6830
spec 7906 1 7907
= 7902 13
refl 19
law 7910
subst 7909 18 3131 3145 7911
subst 7903 7904 31 7908 7912
= 1 7902
+ 649 1
+ 114 25
= 7915 7916
spec 3728 5 3729
spec 7917 1 7918
subst 7914 19 20 7919 7911
subst 7901 19 31 7913 7920
gen 7921
gen 7922
gen 7923
mp 35 7899 7924
intro 7925
+ 17 13
+ 137 17
= 1 7928
spec 3728 1 3729
spec 6828 5 7930
refl 26
law 7932
subst 7929 26 7927 7931 7933
= 7900 115
refl 20
law 7936
subst 7935 8 13 5194 7937
subst 7901 7927 26 7934 7938
subst 7903 20 26 7939 7919
gen 7940
gen 7941
gen 7942
mp 30 7926 7943
intro 7944
+ 18 195
+ 17 6607
= 7946 7947
imp 21 7948
all 7949
+ 8 0
+ 5 1701
= 7951 7952
ind 21
+ 18 0
= 7955 1
= 18 25
= 1 3525
refl 1701
law 7959
subst 7958 1701 1 6401 7960
subst 7957 1 1701 7961 3533
add0 8
law 7963
subst 7956 8 7952 7962 7964
mp 7953 7954 7965
+ 649 6
= 7967 1
s 19
s 7902
= 7970 1
s 20
s 7900
= 7973 1
+ 17 9
+ 114 7637
= 7976 115
= 1 6621
subst 7978 6607 9 7684 6679
refl 7975
law 7980
subst 7977 9 6607 7979 7981
= 1 7976
addS 17 8
law 7984
subst 7983 7975 7972 7985 7981
subst 7974 7975 7947 7982 7986
= 7970 195
refl 7969
law 7989
subst 7988 19 20 982 7990
subst 7971 7972 7947 7987 7991
addS 18 1
law 7993
subst 7968 7969 7947 7992 7994
intro 7995
gen 7996
mp 7950 7966 7997
gen 7998
gen 7999
mp 24 7945 8000
intro 8001
+ 195 5
= 6607 8003
imp 14 8004
all 8005
= 1701 2
ind 14
= 1 5754
refl 2
law 8010
subst 8009 2 1 4104 8011
subst 7438 1 2 8012 6401
mp 8007 8008 8013
= 7637 1
s 13
+ 6 17
= 1 8017
spec 11 1 982
spec 10 5 8019
refl 8003
law 8021
subst 8018 8003 8016 8020 8022
= 7637 195
refl 9
law 8025
subst 8024 8 13 982 8026
subst 8015 8016 8003 8023 8027
subst 6622 9 8003 8028 7684
intro 8029
gen 8030
mp 8006 8014 8031
gen 8032
mp 16 8002 8033
intro 8034
+ 6 195
s 6607
= 8036 8037
imp 10 8038
all 8039
+ 195 0
= 8041 6397
ind 10
+ 6 0
= 8044 1
subst 6562 1 1701 7961 6584
add0 195
law 8047
subst 8045 195 6397 8046 8048
mp 8042 8043 8049
+ 170 6
= 8051 1
s 7
s 6623
= 8054 1
s 9
s 7637
= 8057 195
refl 8056
law 8059
subst 8058 9 6607 7979 8060
= 8054 195
refl 8053
law 8063
subst 8062 7 9 982 8064
subst 8055 8056 8037 8061 8065
addS 6 1
law 8067
subst 8052 8053 8037 8066 8068
intro 8069
gen 8070
mp 8040 8050 8071
gen 8072
mp 12 8035 8073
intro 8074
+ 0 195
= 8076 195
imp 3 8077
all 8078
= 1698 0
ind 3
mp 8080 8081 1700
+ 0 6
= 8083 1
s 2
s 5754
= 8086 195
refl 8085
law 8088
subst 8087 2 1 982 8089
addS 0 1
law 8091
subst 8084 8085 195 8090 8092
intro 8093
gen 8094
mp 8079 8082 8095
mp 4 8075 8096"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 5 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((((n0 = 0) → (n5 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))) → ((∀ n5 : Nat, (((((n0 = 0) → (n5 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))) → (((n2 * n4) = ((n1 * n3) + n0)) → (∀ n5 : Nat, (((((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (n5 = n0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((((n0 = 0) → (n5 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n1))))) → (n5 = 0))) → ((∀ n5 : Nat, ((((n0 = 0) → (n5 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n2))))) → (n5 = 0))) → (((n2 * n4) = ((n1 * n3) + n0)) → (∀ n5 : Nat, (((∃ n6 : Nat, ((n5 * n6) = n1)) ∧ ((∃ n6 : Nat, ((n5 * n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → ((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 * n7) = n5))))))) → (n5 = n0))))))))))) :=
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
