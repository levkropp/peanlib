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
= 24 1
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
v n6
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
s 31
+ 72 3
* 2 5
s 74
= 73 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 31
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 71 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
= 3 5
imp 100 101
all 102
all 103"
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
imp 1055 382
all 1087
all 1088
= 224 1060
imp 1090 89
all 1091
imp 1092 89
+ 1065 127
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 1089 1102
imp 1103 89
imp 1104 89
imp 357 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1089 1074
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
imp 1055 465
all 1125
all 1126
imp 1127 1102
imp 1128 89
imp 1129 89
imp 357 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1127 1074
imp 1139 89
imp 1140 89
imp 357 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 104
imp 1138 1150
imp 1055 517
all 1152
all 1153
imp 1154 1102
imp 1155 89
imp 1156 89
imp 357 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1154 1074
imp 1166 89
imp 1167 89
imp 357 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 104
imp 1165 1177
all 1178
* 5 939
s 1180
+ 1181 1
= 1182 368
imp 1183 89
all 1184
imp 1185 89
+ 373 1180
= 127 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 292 1194
imp 500 1195
all 1196
all 1197
imp 1198 572
imp 1199 89
imp 1200 89
imp 357 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1198 536
imp 1210 89
imp 1211 89
imp 357 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 104
imp 1209 1221
all 1222
all 1223
hyp
spec 588 5 1225
spec 1224 51 1226
spec 1179 1 1227
spec 1151 5 1228
mp 1124 1229 1225
spec 1085 5 1225
mp 1113 1230 1231
intro 1232
gen 1233
gen 1234
intro 1235
spec 56 1 1225
* 112 127
s 1238
+ 1239 1
= 1240 1060
imp 1241 89
all 1242
imp 1243 89
+ 1065 1238
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 89
imp 1089 1253
imp 1254 89
imp 1255 89
imp 357 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 410 1264
spec 1018 1 1225
spec 1017 0 1266
spec 1265 51 1267
spec 1050 1 1225
mp 1050 1268 1269
subst 1124 55 1 1237 1270
gen 1271
mp 1086 1236 1272
intro 1273
= 51 350
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 348 1279
imp 1280 89
= 51 285
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 283 1286
imp 1287 89
* 5 127
s 1289
+ 1290 1
= 1291 368
imp 1292 89
all 1293
imp 1294 89
+ 373 1289
= 51 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1288 1303
imp 361 1304
all 1305
all 1306
imp 1281 89
imp 1307 1308
imp 1309 89
imp 1310 89
imp 1281 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
spec 1048 51 1225
* 51 51
s 1318
= 342 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 51
= 51 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
* 168 51
s 1333
= 7 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 5
= 51 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
* 5 112
s 1348
+ 1349 1
* 366 51
s 1351
= 1350 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 1348
= 51 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1347 1365
imp 361 1366
all 1367
all 1368
imp 1332 89
imp 1369 1370
imp 1371 89
imp 1372 89
imp 1332 1373
imp 1374 89
spec 1314 51 1225
+ 341 0
= 1377 1319
spec 1321 0 1225
= 1377 1
+ 51 51
= 1 1319
= 1319 1
= 1 1381
= 1381 1
+ 51 0
s 1386
= 1387 193
add0 51
law 1389
refl 1387
law 1391
subst 1388 1386 51 1390 1392
addS 51 0
law 1394
subst 1385 1387 341 1393 1395
refl 1381
law 1397
subst 1384 1381 341 1396 1398
= 1319 193
spec 56 51 1225
refl 1319
law 1402
subst 1400 1318 51 1401 1403
subst 1383 341 1381 1399 1404
subst 1382 1319 1381 1405 1403
+ 1381 0
add0 1381
law 1408
+ 1 0
= 1377 1410
refl 1377
law 1412
subst 1411 341 1381 1399 1413
subst 1380 1407 1381 1409 1414
subst 1380 1381 1319 1406 1415
mp 1378 1379 1416
intro 1417
mp 1323 1225 1418
* 0 1319
+ 1420 51
= 51 1421
spec 1327 0 1225
= 1 1421
= 1421 1
+ 0 51
spec 3 51 1225
+ 1 51
= 1421 1428
= 1420 1
* 0 1381
spec 49 1381 1225
= 1420 48
refl 1420
law 1434
subst 1433 1319 1381 1405 1435
subst 1430 1431 0 1432 1436
refl 1421
law 1438
subst 1429 1420 0 1437 1439
subst 1425 1426 51 1427 1440
subst 1424 1421 51 1441 1439
mp 1422 1423 1442
intro 1443
mp 1329 1419 1444
intro 1445
mp 1332 1225 1446
= 169 17
imp 1448 89
all 1449
imp 1450 89
spec 181 5 1225
= 2 17
imp 1453 89
all 1454
imp 1455 89
= 386 0
imp 1457 89
all 1458
imp 1459 89
= 386 5
imp 1461 89
all 1462
imp 1463 89
imp 97 1464
imp 1460 1465
= 224 17
imp 1467 89
all 1468
imp 1469 89
= 224 5
imp 1471 89
all 1472
imp 1473 89
imp 108 1474
imp 1470 1475
all 1476
spec 125 6 1225
spec 1477 0 1478
spec 1466 5 1479
mp 361 1480 1225
spec 97 5 1225
mp 1456 1481 1482
mp 1451 1452 1483
intro 1484
dne 1485
intro 1486
intro 1487
gen 1488
gen 1489
mp 1369 1225 1490
mp 1332 1491 1446
intro 1492
mp 1372 1447 1493
intro 1494
mp 1375 1376 1495
intro 1496
mp 1316 1317 1497
intro 1498
gen 1499
mp 1051 1274 1500
intro 1501
s 449
= 169 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 517
all 1508
all 1509
* 127 362
s 1511
+ 1512 1
s 226
* 1514 5
s 1515
= 1513 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 1511
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1510 1530
imp 1531 89
imp 1532 89
imp 357 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
s 501
= 169 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 1195
all 1547
all 1548
* 225 449
s 1550
+ 1551 1
s 444
* 1553 5
s 1554
= 1552 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 1550
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
imp 1568 89
imp 1549 1569
imp 1570 89
imp 1571 89
imp 357 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 7 690
imp 1581 89
all 1582
imp 1583 89
* 1 690
+ 1585 5
= 362 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 292
imp 1546 1594
all 1595
all 1596
imp 1597 89
imp 1568 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
s 1503
* 1606 5
s 1607
= 386 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 112
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
s 939
= 169 1622
imp 1623 89
all 1624
imp 1625 89
imp 820 292
imp 1626 1627
all 1628
all 1629
imp 1630 89
imp 1621 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
* 17 127
= 939 908
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 906 1645
imp 1646 89
imp 1647 292
imp 900 1648
all 1649
all 1650
imp 1651 89
imp 896 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
all 1661
spec 931 5 1225
spec 1662 1 1663
spec 929 246 1664
spec 1639 1640 1665
v n10
* 5 1667
s 1668
+ 1669 1
= 1670 368
imp 1671 89
all 1672
imp 1673 89
+ 373 1668
= 127 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 292 1682
imp 1626 1683
all 1684
all 1685
* 362 501
s 1687
+ 1688 1
= 1689 1608
imp 1690 89
all 1691
imp 1692 89
+ 1613 1687
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 1686 1702
imp 1703 89
imp 1704 89
imp 357 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
s 1667
= 169 1714
imp 1715 89
all 1716
imp 1717 89
v n11
* 5 1719
s 1720
+ 1721 1
= 1722 368
imp 1723 89
all 1724
imp 1725 89
+ 373 1720
= 127 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 292 1734
imp 1718 1735
all 1736
all 1737
* 449 939
s 1739
+ 1740 1
s 1542
* 1742 5
s 1743
= 1741 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 1739
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1738 1758
imp 1759 89
imp 1760 89
imp 357 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
= 112 350
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 348 1774
imp 1775 89
= 225 285
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 283 1781
imp 1782 89
= 225 1675
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1674 1788
imp 1789 89
imp 1783 1790
imp 1626 1791
all 1792
all 1793
= 112 1694
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1693 1799
imp 1800 89
imp 1801 89
imp 1794 1802
imp 1803 89
imp 1804 89
imp 1776 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
spec 1767 5 1225
spec 1808 1 1225
* 51 112
s 1813
= 342 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 51
= 127 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
= 415 444
imp 1828 89
all 1829
imp 1830 89
= 415 1503
imp 1832 89
all 1833
imp 1834 89
* 51 127
s 1836
= 7 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 5
= 225 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
* 51 17
s 1851
= 7 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 5
= 112 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1850 1865
imp 1835 1866
spec 1596 0 1225
spec 1867 51 1868
spec 419 225 1225
mp 1831 1869 1870
mp 1827 1871 1225
mp 357 1225 1872
= 5 449
imp 1874 89
= 169 501
imp 1876 89
all 1877
imp 1878 89
* 366 225
s 1880
= 1182 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 1180
= 362 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
+ 366 1
= 1895 1542
imp 1896 89
all 1897
imp 1898 89
s 246
+ 1900 1
= 1901 1622
imp 1902 89
all 1903
imp 1904 89
* 1900 362
s 1906
= 7 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 5
= 449 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
* 1900 127
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 225 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1920 1935
imp 1905 1936
* 1 501
imp 915 1593
imp 1718 1939
all 1940
spec 1941 6 1225
spec 1937 1938 1942
= 1901 6
imp 1944 89
all 1945
imp 1946 89
imp 1464 1947
spec 175 6 1225
spec 1948 449 1949
mp 1879 1950 1225
mp 1899 1943 1951
= 386 939
imp 1953 89
all 1954
imp 1955 89
* 246 362
s 1957
= 7 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 5
= 449 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
= 1670 1907
imp 1972 89
all 1973
imp 1974 89
+ 1912 1668
= 449 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1971 1983
imp 1956 1984
= 169 1667
imp 1986 89
all 1987
imp 1988 89
* 366 449
s 1990
= 1722 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 1720
= 501 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 915 2004
imp 1989 2005
all 2006
spec 2007 5 1225
spec 1985 1 2008
mp 1879 2009 1225
all 1941
s 1719
= 169 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 949
all 2017
all 2018
= 386 1622
imp 2020 89
all 2021
imp 2022 89
imp 333 1971
imp 2023 2024
imp 2019 2025
v n12
s 2027
= 169 2028
imp 2029 89
all 2030
imp 2031 89
* 168 939
s 2033
= 7 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 5
= 1667 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 915
imp 2032 2048
all 2049
all 2050
imp 1593 915
imp 1718 2052
imp 2051 2053
all 2054
* 168 1667
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 1719 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 948
imp 805 2071
all 2072
all 2073
imp 820 948
imp 956 2075
imp 2074 2076
all 2077
all 2078
* 168 1719
s 2080
= 7 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 5
= 2027 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
= 1667 813
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 811 2099
imp 2100 89
imp 2094 2101
imp 805 2102
all 2103
all 2104
= 501 861
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 859 2110
imp 2111 89
imp 2112 2047
imp 956 2113
imp 2105 2114
all 2115
all 2116
all 2117
* 168 2027
s 2119
= 7 2120
imp 2121 89
all 2122
imp 2123 89
v n13
* 1 2120
+ 2126 5
= 2125 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2124 2132
imp 2133 89
imp 2134 820
imp 805 2135
all 2136
all 2137
imp 963 2070
imp 956 2139
imp 2138 2140
all 2141
all 2142
all 2143
all 2144
v n14
= 2146 941
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 938 2151
imp 2152 89
imp 2153 820
imp 805 2154
all 2155
all 2156
= 2027 813
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 811 2162
imp 2163 89
imp 963 2164
imp 956 2165
imp 2157 2166
all 2167
all 2168
all 2169
all 2170
all 2171
spec 972 225 1225
spec 2172 127 2173
spec 2145 112 2174
spec 2118 17 2175
spec 2079 1503 2176
spec 2055 5 2177
spec 2026 1 2178
mp 2011 2179 1225
mp 1546 2180 1225
mp 292 2181 1225
mp 1593 2010 2182
mp 1894 1952 2183
intro 2184
= 25 501
imp 2186 89
all 2187
imp 2188 89
= 17 1
imp 2190 89
imp 2191 1464
imp 121 2192
spec 210 5 1225
spec 2193 449 2194
= 386 6
imp 2196 89
all 2197
imp 2198 89
imp 2199 121
spec 620 5 1225
spec 2200 449 2201
mp 1546 2202 1225
mp 2189 2195 2203
mp 1875 2204 1225
mp 1879 2185 2205
mp 1194 1225 2206
intro 2207
* 17 1667
s 2209
+ 2210 1
s 6
* 2212 127
s 2213
= 2211 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 2209
= 225 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
= 1 17
refl 5
law 2229
subst 2228 5 449 1225 2230
s 1622
* 2232 127
s 2233
= 1670 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 1668
= 225 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
* 1542 112
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 127 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
+ 1503 1
= 2263 2249
imp 2264 89
all 2265
imp 2266 89
+ 2254 449
= 127 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
+ 1542 1
* 1622 127
s 2277
= 2276 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 501
= 225 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
= 7 2278
imp 2292 89
all 2293
imp 2294 89
+ 2283 5
= 225 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
= 449 1
imp 2303 2304
imp 2291 2305
* 1714 225
s 2307
= 169 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 17
= 362 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
= 7 2308
imp 2322 89
all 2323
imp 2324 89
+ 2313 5
= 362 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
imp 2333 104
imp 2321 2334
all 2335
= 169 1958
imp 2337 89
all 2338
imp 2339 89
+ 1963 17
= 449 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 1971 104
imp 2348 2349
all 2350
all 2351
= 501 314
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 312 2357
imp 2358 89
= 501 326
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 325 2364
imp 2365 89
imp 2366 104
imp 2359 2367
all 2368
all 2369
all 2370
spec 339 112 1225
spec 2371 17 2372
spec 2352 449 2373
spec 2336 362 2374
spec 2306 1 2375
* 1542 225
s 2377
= 2263 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 449
= 362 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
= 2276 1542
imp 2392 89
all 2393
imp 2394 89
+ 1622 1
= 2396 1622
imp 2397 89
all 2398
imp 2399 89
* 1622 362
s 2401
= 7 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 5
= 449 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
imp 2415 2303
imp 2400 2416
spec 1941 449 1225
spec 2417 362 2418
spec 92 1503 1225
mp 2395 2419 2420
mp 2391 2421 1225
mp 2275 2376 2422
= 169 734
imp 2424 89
all 2425
imp 2426 89
* 1 734
+ 2428 17
= 225 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
subst 2436 5 449 1225 1225
mp 2262 2423 2437
subst 2247 362 1 2438 1225
subst 2227 449 5 2231 2439
mp 1194 1225 2440
intro 2441
mp 1875 2208 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
mp 1549 1225 2449
mp 1568 2450 1225
intro 2451
mp 1571 1873 2452
intro 2453
mp 1574 1812 2454
intro 2455
mp 1810 1811 2456
intro 2457
intro 2458
mp 1597 1225 1225
intro 2460
intro 2461
mp 1599 1225 2462
intro 2463
dne 2464
mp 1597 2459 2465
intro 2466
mp 1568 1225 1225
intro 2468
intro 2469
mp 1599 1225 2470
intro 2471
dne 2472
mp 1568 2467 2473
intro 2474
mp 1600 2475 1225
mp 1769 1225 2476
intro 2477
gen 2478
mp 1602 1225 2479
intro 2480
dne 2481
mp 1713 1225 2482
intro 2483
gen 2484
mp 1605 1666 2485
intro 2486
dne 2487
intro 2488
mp 896 1225 1225
intro 2490
intro 2491
mp 978 1225 2492
intro 2493
dne 2494
mp 896 2489 2495
intro 2496
mp 976 1225 1225
intro 2498
intro 2499
mp 978 1225 2500
intro 2501
dne 2502
mp 976 2497 2503
intro 2504
mp 979 1225 1225
intro 2506
intro 2507
mp 981 1225 2508
intro 2509
dne 2510
mp 979 2505 2511
intro 2512
mp 357 1225 1225
intro 2514
intro 2515
mp 981 1225 2516
intro 2517
dne 2518
mp 357 2513 2519
intro 2520
mp 982 2521 1225
mp 1580 1225 2522
intro 2523
gen 2524
mp 984 1225 2525
intro 2526
dne 2527
mp 1541 1225 2528
intro 2529
gen 2530
mp 987 1225 2531
intro 2532
dne 2533
intro 2534
gen 2535
gen 2536
gen 2537
mp 1019 1502 2538
intro 2539
* 246 449
s 2541
= 7 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 5
= 501 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
all 2556
imp 948 89
all 2558
imp 2559 89
= 1667 285
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 283 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
all 2570
spec 442 362 1225
spec 2571 225 2572
spec 2560 5 2573
= 169 2542
imp 2575 89
all 2576
imp 2577 89
+ 2547 17
= 501 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
* 223 501
s 2587
= 7 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 5
= 939 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
= 169 693
imp 2602 89
all 2603
imp 2604 89
* 1 693
+ 2606 17
= 362 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 7 693
imp 2615 89
all 2616
imp 2617 89
+ 2606 5
= 362 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
* 223 362
s 2627
= 169 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 17
= 449 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
= 7 2628
imp 2642 89
all 2643
imp 2644 89
+ 2633 5
= 449 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 104
imp 2641 2654
* 226 449
s 2656
= 169 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 17
= 501 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
= 7 2657
imp 2671 89
all 2672
imp 2673 89
+ 2662 5
= 501 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 104
imp 2670 2683
all 2684
* 246 501
s 2686
= 169 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 17
= 939 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
= 7 2687
imp 2701 89
all 2702
imp 2703 89
+ 2692 5
= 939 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 104
imp 2700 2713
all 2714
all 2715
= 1667 314
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 312 2721
imp 2722 89
= 1667 326
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 325 2728
imp 2729 89
imp 2730 104
imp 2723 2731
all 2732
all 2733
all 2734
spec 339 225 1225
spec 2735 127 2736
spec 2716 17 2737
spec 2685 1 2738
spec 2655 5 2739
= 386 127
imp 2741 89
all 2742
imp 2743 89
= 224 225
imp 2745 89
all 2746
imp 2747 89
imp 2601 2653
imp 2748 2749
imp 900 2048
all 2751
spec 2752 17 1225
spec 2750 1 2753
mp 2744 2754 1225
mp 2555 2755 1225
mp 2626 2740 2756
mp 2614 2757 1225
subst 2601 1 5 2758 1225
mp 2586 1225 2759
intro 2760
gen 2761
mp 2557 2574 2762
intro 2763
dne 2764
intro 2765
intro 2766
intro 2767
gen 2768
gen 2769
gen 2770
gen 2771
gen 2772
gen 2773
gen 2774
mp 973 2540 2775
intro 2776
imp 677 636
imp 597 2778
all 2779
+ 225 17
+ 2781 1
= 2782 5
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 597 2790
imp 2791 89
imp 2792 89
all 2793
+ 362 112
+ 2795 1
= 2796 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 639 2801
imp 2802 89
imp 2803 89
imp 597 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
spec 649 113 1225
spec 2809 5 2810
imp 948 292
imp 500 2812
all 2813
all 2814
imp 2815 89
imp 571 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 915 868
imp 900 2825
all 2826
all 2827
imp 2828 89
all 2829
+ 225 1
= 2831 5
imp 2832 89
all 2833
imp 2834 89
= 8 225
imp 2836 89
all 2837
imp 2838 89
imp 2839 636
imp 597 2840
all 2841
+ 362 1
= 2843 5
imp 2844 89
all 2845
imp 2846 89
imp 948 868
imp 500 2848
all 2849
all 2850
imp 2851 89
all 2852
imp 2853 89
imp 2847 2854
imp 2842 2855
imp 597 2856
+ 449 1
= 2858 5
imp 2859 89
all 2860
imp 2861 89
imp 2047 868
imp 805 2863
all 2864
all 2865
imp 2866 89
all 2867
imp 2868 89
imp 2862 2869
imp 639 2870
imp 597 2871
all 2872
+ 501 1
= 2874 5
imp 2875 89
all 2876
imp 2877 89
= 1719 813
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 811 2883
imp 2884 89
imp 2885 868
imp 805 2886
all 2887
all 2888
imp 2889 89
all 2890
imp 2891 89
imp 2878 2892
imp 639 2893
imp 597 2894
all 2895
all 2896
spec 881 127 1225
spec 2897 112 2898
spec 2873 17 2899
spec 2857 1 2900
mp 597 2901 1225
mp 2780 2902 1225
= 2831 2781
imp 2904 89
all 2905
imp 2906 89
= 2843 2795
imp 2908 89
all 2909
imp 2910 89
imp 2800 2847
imp 2911 2912
= 2858 17
imp 2914 89
all 2915
imp 2916 89
imp 108 2862
imp 2917 2918
all 2919
+ 127 5
spec 125 127 1225
spec 2920 2921 2922
spec 2913 1 2923
= 2921 2921
spec 2905 5 1225
refl 2921
law 2927
mp 2925 2926 2928
intro 2929
mp 2907 2924 2930
mp 2786 2931 1225
mp 2835 2903 2932
+ 226 1
* 444 5
s 2935
= 2934 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 225
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2047 292
imp 1879 2950
all 2951
all 2952
imp 2953 89
imp 2949 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
* 226 112
s 2963
= 224 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 127
= 5 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
= 127 1586
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 1584 2982
imp 2983 89
= 112 1586
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 1584 2989
imp 2990 89
imp 2984 2991
imp 500 2992
all 2993
all 2994
imp 2995 89
imp 2977 2996
imp 2997 89
imp 2998 89
all 2999
imp 2839 725
imp 597 3001
all 3002
= 8 362
imp 3004 89
all 3005
imp 3006 89
imp 3007 791
imp 597 3008
all 3009
* 444 127
s 3011
= 169 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 17
= 5 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 225 813
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 811 3030
imp 3031 89
imp 3032 827
imp 1879 3033
all 3034
all 3035
imp 3036 89
imp 3025 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 632 3042
imp 3010 3043
imp 787 3044
imp 632 681
imp 597 3046
all 3047
= 5 2607
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 2605 3053
imp 3054 89
= 362 908
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 906 3060
imp 3061 89
= 112 908
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 906 3067
imp 3068 89
imp 3062 3069
imp 805 3070
all 3071
all 3072
imp 3073 89
imp 3055 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 677 3079
imp 3048 3080
imp 673 3081
all 3082
spec 843 1 1225
spec 842 5 3084
spec 3083 112 3085
spec 3045 17 3086
mp 593 3087 1225
mp 3003 3088 1225
= 2796 17
imp 3090 89
all 3091
imp 3092 89
= 113 2795
imp 3094 89
all 3095
imp 3096 89
+ 449 127
= 128 3098
imp 3099 89
all 3100
imp 3101 89
+ 3098 1
= 3103 5
imp 3104 89
all 3105
imp 3106 89
imp 3107 853
imp 3102 3108
= 2831 17
imp 3110 89
all 3111
imp 3112 89
imp 108 2835
imp 3113 3114
all 3115
spec 125 17 1225
spec 3116 2781 3117
spec 3109 5 3118
+ 17 225
= 3120 2781
spec 3095 225 1225
+ 1 112
= 113 3123
spec 15 17 1225
spec 3124 225 3125
mp 3121 3122 3126
intro 3127
mp 3097 3119 3128
mp 3093 3129 1225
mp 117 3089 3130
+ 444 1
* 1503 5
s 3133
= 3132 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 362
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
= 169 939
imp 3148 89
all 3149
imp 3150 89
imp 2070 292
imp 3151 3152
all 3153
all 3154
imp 3155 89
imp 3147 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
spec 3162 1 1225
imp 948 2991
imp 500 3166
all 3167
all 3168
imp 3169 89
imp 2977 3170
imp 3171 89
spec 2957 17 1225
mp 2977 1225 1225
= 386 501
imp 3175 89
all 3176
imp 3177 89
= 225 1964
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 1962 3183
imp 3184 89
= 127 1964
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 1962 3190
imp 3191 89
imp 3185 3192
imp 3178 3193
= 225 908
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 906 3199
imp 3200 89
imp 3062 3201
imp 3151 3202
all 3203
spec 3204 5 1225
spec 3194 1 3205
mp 500 3206 1225
* 246 939
s 3208
= 7 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 5
= 1667 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
imp 3222 3185
imp 3178 3223
imp 2070 3062
imp 3151 3225
all 3226
spec 3227 5 1225
spec 3224 1 3228
mp 500 3229 1225
mp 948 3230 1225
mp 2984 3207 3231
intro 3232
intro 3233
gen 3234
gen 3235
mp 3169 3174 3236
intro 3237
mp 3172 3173 3238
intro 3239
mp 2959 3165 3240
intro 3241
intro 3242
mp 2995 1225 1225
intro 3244
intro 3245
mp 2997 1225 3246
intro 3247
dne 3248
mp 2995 3243 3249
intro 3250
intro 3174
intro 3252
mp 2997 1225 3253
intro 3254
dne 3255
mp 2977 3251 3256
intro 3257
mp 2998 3258 1225
mp 3164 1225 3259
intro 3260
gen 3261
mp 3000 3131 3262
intro 3263
dne 3264
mp 2962 1225 3265
intro 3266
gen 3267
mp 2830 2933 3268
intro 3269
dne 3270
intro 3271
mp 2786 1225 1225
intro 3273
intro 3274
mp 2788 1225 3275
intro 3276
dne 3277
mp 2786 3272 3278
intro 3279
mp 2780 1225 1225
intro 3281
intro 3282
mp 2788 1225 3283
intro 3284
dne 3285
mp 2780 3280 3286
intro 3287
mp 2789 1225 1225
intro 3289
intro 3290
mp 2791 1225 3291
intro 3292
dne 3293
mp 2789 3288 3294
intro 3295
mp 597 1225 1225
intro 3297
intro 3298
mp 2791 1225 3299
intro 3300
dne 3301
mp 597 3296 3302
intro 3303
mp 2792 3304 1225
mp 2824 1225 3305
intro 3306
gen 3307
mp 2794 2811 3308
intro 3309
dne 3310
gen 3311
gen 3312
gen 3313
gen 3314
mp 932 2777 3315
intro 3316
= 169 127
imp 3318 89
all 3319
imp 3320 89
imp 915 2991
imp 3321 3322
all 3323
all 3324
imp 3325 89
all 3326
imp 3327 89
imp 632 3328
all 3329
= 25 17
imp 3331 89
all 3332
imp 3333 89
spec 3329 5 1225
spec 92 5 1225
mp 3334 3335 3336
intro 3337
= 169 223
imp 3339 89
all 3340
imp 3341 89
imp 3342 3322
all 3343
all 3344
imp 3345 89
all 3346
imp 3347 89
imp 732 3348
imp 3329 3349
all 3350
imp 361 869
all 3352
all 3353
imp 3354 89
all 3355
imp 3356 89
imp 1456 3357
ind 3329
= 0 285
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 283 3364
imp 3365 89
imp 1593 3366
imp 361 3367
all 3368
all 3369
spec 3355 0 1225
mp 3370 3371 1490
intro 3372
intro 3373
mp 3358 3359 3374
mp 632 1225 1225
= 169 226
imp 3377 89
all 3378
imp 3379 89
imp 948 827
imp 3380 3381
all 3382
all 3383
imp 3384 89
all 3385
imp 3386 89
imp 1971 89
all 3388
imp 915 89
all 3390
imp 3391 89
= 939 285
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 283 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
all 3402
spec 442 225 1225
spec 3403 127 3404
spec 3392 5 3405
imp 2047 3069
imp 448 3407
all 3408
all 3409
imp 3410 89
all 3411
imp 3412 89
* 223 225
s 3414
= 169 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 17
= 5 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3201 3069
imp 900 3429
all 3430
all 3431
imp 3432 89
imp 3428 3433
imp 3434 89
imp 3435 89
all 3436
= 415 225
imp 3438 89
all 3439
imp 3440 89
= 59 362
imp 3442 89
all 3443
imp 3444 89
imp 2839 3445
imp 597 3446
all 3447
* 226 362
s 3449
= 169 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 17
= 5 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
= 362 941
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 938 3468
imp 3469 89
= 112 941
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 938 3475
imp 3476 89
imp 3470 3477
imp 500 3478
all 3479
all 3480
imp 3481 89
imp 3463 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2839 3487
imp 3448 3488
imp 3441 3489
= 415 362
imp 3491 89
all 3492
imp 3493 89
= 59 449
imp 3495 89
all 3496
imp 3497 89
imp 632 3498
imp 597 3499
all 3500
= 5 2579
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 2578 3506
imp 3507 89
= 449 2040
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 2038 3513
imp 3514 89
= 112 2040
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 2038 3520
imp 3521 89
imp 3515 3522
imp 805 3523
all 3524
all 3525
imp 3526 89
imp 3508 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3007 3532
imp 3501 3533
imp 3494 3534
all 3535
= 501 813
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 811 3541
imp 3542 89
imp 3543 827
imp 805 3544
all 3545
all 3546
imp 3547 89
imp 801 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 632 3553
imp 794 3554
imp 787 3555
all 3556
all 3557
spec 843 5 1225
spec 3558 112 3559
spec 3536 17 3560
spec 3490 1 3561
mp 673 3562 1225
= 8 449
imp 3564 89
all 3565
imp 3566 89
imp 3567 3445
imp 597 3568
spec 3569 1 1225
mp 597 3570 1225
= 128 362
imp 3572 89
all 3573
imp 3574 89
= 25 225
imp 3576 89
all 3577
imp 3578 89
imp 2835 108
imp 3579 3580
spec 125 1 1225
spec 124 112 3582
spec 3581 225 3583
mp 677 3584 1225
mp 3575 3585 1225
mp 3007 3571 3586
intro 3587
intro 3588
gen 3589
mp 684 3563 3590
= 2858 127
imp 3592 89
all 3593
imp 3594 89
imp 2878 108
imp 2189 3596
spec 124 362 3582
spec 3597 112 3598
* 223 449
s 3600
= 7 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 5
= 501 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
= 8 501
imp 3615 89
all 3616
imp 3617 89
imp 3614 3618
= 8 939
imp 3620 89
all 3621
imp 3622 89
imp 948 3623
all 3624
= 8 1667
imp 3626 89
all 3627
imp 3628 89
imp 2567 3629
all 3630
all 3631
spec 848 362 1225
spec 3632 225 3633
spec 3625 17 3634
spec 3619 1 3635
mp 1971 3636 1225
mp 3567 3599 3637
mp 3595 3638 1225
mp 677 3591 3639
imp 2070 3477
imp 1507 3641
all 3642
all 3643
imp 3644 89
all 3645
imp 3646 89
spec 3645 1 1225
= 5 225
imp 3649 89
= 386 449
imp 3651 89
all 3652
imp 3653 89
= 362 2705
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 2704 3659
imp 3660 89
= 127 2705
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 2704 3666
imp 3667 89
imp 3661 3668
imp 3654 3669
= 225 2040
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 2038 3675
imp 3676 89
imp 3515 3677
imp 1879 3678
all 3679
spec 3680 5 1225
spec 3670 1 3681
mp 900 3682 1225
* 246 1667
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 1719 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 3661
imp 3654 3699
imp 2094 3515
imp 1879 3701
all 3702
spec 3703 5 1225
spec 3700 1 3704
mp 900 3705 1225
mp 2047 3706 1225
mp 3201 3683 3707
intro 3708
= 25 362
imp 3710 89
all 3711
imp 3712 89
spec 2193 225 2194
spec 2200 225 2201
mp 448 3715 1225
mp 3713 3714 3716
mp 3650 3717 1225
mp 900 3709 3718
mp 3069 1225 3719
intro 3720
* 6 501
s 3722
= 169 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 17
= 127 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
subst 2228 5 225 1225 2230
* 444 939
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 1667 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
* 1503 501
s 3753
= 7 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 5
= 127 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
= 224 3739
imp 3768 89
all 3769
imp 3770 89
+ 3744 127
= 1667 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
* 1503 1667
s 3780
= 2934 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 225
= 1719 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
= 7 3781
imp 3795 89
all 3796
imp 3797 89
+ 3786 5
= 1719 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
= 127 1
imp 3806 3807
imp 3794 3808
* 1542 1719
s 3810
= 169 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 17
= 2027 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 7 3811
imp 3825 89
all 3826
imp 3827 89
+ 3816 5
= 2027 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 104
imp 3824 3837
all 3838
* 246 2027
s 3840
= 169 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 17
= 2125 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
= 7 3841
imp 3855 89
all 3856
imp 3857 89
+ 3846 5
= 2125 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
imp 3866 104
imp 3854 3867
all 3868
all 3869
= 2146 314
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 312 3875
imp 3876 89
= 2146 326
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 325 3882
imp 3883 89
imp 3884 104
imp 3877 3885
all 3886
all 3887
all 3888
spec 339 939 1225
spec 3889 501 3890
spec 3870 225 3891
spec 3839 112 3892
spec 3809 1 3893
mp 3779 3894 1225
mp 3752 3895 1225
subst 3767 112 1 3896 1225
intro 3897
* 6 1667
s 3899
= 169 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 17
= 1719 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
= 1 362
refl 225
law 3915
subst 3914 225 5 3737 3916
subst 3913 5 225 3917 1225
mp 3752 3898 3918
subst 3736 225 5 3737 3919
mp 3069 1225 3920
intro 3921
mp 3650 3721 3922
intro 3923
dne 3924
intro 3925
intro 3926
gen 3927
gen 3928
mp 3410 3648 3929
intro 3930
intro 3931
mp 3432 1225 1225
intro 3933
intro 3934
mp 3434 1225 3935
intro 3936
dne 3937
mp 3432 3932 3938
intro 3939
mp 3428 1225 1225
intro 3941
intro 3942
mp 3434 1225 3943
intro 3944
dne 3945
mp 3428 3940 3946
intro 3947
mp 3435 3948 1225
mp 3647 1225 3949
intro 3950
gen 3951
mp 3437 3640 3952
intro 3953
dne 3954
mp 3413 1225 3955
intro 3956
gen 3957
mp 3389 3406 3958
intro 3959
dne 3960
mp 3387 1225 3961
intro 3962
gen 3963
mp 3327 3376 3964
intro 3965
dne 3966
intro 3967
= 25 168
imp 3969 89
all 3970
imp 3971 89
imp 186 108
imp 3972 3973
spec 124 193 3582
spec 3974 17 3975
spec 102 1 1225
mp 102 3976 3977
mp 732 3978 1225
mp 632 3968 3979
intro 3980
intro 3981
gen 3982
mp 3351 3375 3983
mp 3330 3338 3984
intro 3985
intro 3986
intro 3987
gen 3988
gen 3989
gen 3990
gen 3991
mp 882 3317 3992
intro 3993
mp 289 1225 1225
intro 3995
intro 3996
mp 291 1225 3997
intro 3998
dne 3999
+ 5 284
= 4001 127
spec 3577 284 1225
* 5 308
+ 17 4004
= 4005 1
= 1 225
refl 127
law 4008
subst 4007 127 285 1225 4009
= 25 42
spec 15 5 1225
spec 4011 284 4012
subst 4006 285 127 4010 4013
mp 4002 4003 4014
intro 4015
mp 3579 1225 4016
intro 4017
gen 4018
mp 288 4000 4019
intro 4020
dne 4021
intro 4022
gen 4023
gen 4024
gen 4025
gen 4026
mp 849 3994 4027
intro 4028
= 7 127
imp 4030 89
all 4031
imp 4032 89
* 6 225
s 4034
* 4035 1
* 3415 17
s 4037
= 4036 4038
imp 4039 89
all 4040
imp 4041 89
imp 4033 4042
all 4043
imp 4044 89
all 4045
imp 204 681
imp 597 4047
all 4048
* 6 362
s 4050
* 4051 1
* 1958 17
s 4053
= 4052 4054
imp 4055 89
all 4056
imp 4057 89
imp 732 4058
all 4059
imp 4060 89
all 4061
imp 4062 89
imp 4049 4063
imp 673 4064
spec 749 17 1225
spec 4065 5 4066
mp 787 4067 1225
mp 794 4068 1225
= 386 3415
imp 4070 89
all 4071
imp 4072 89
+ 3420 112
= 5 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 915 3069
imp 900 4082
all 4083
all 4084
imp 4085 89
imp 4081 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
* 308 5
s 4092
* 307 225
+ 4094 17
* 4093 4095
+ 225 4096
= 4097 314
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 312 4102
imp 4103 89
* 3450 112
s 4105
* 3449 449
+ 4107 127
* 4106 4108
+ 449 4109
= 4110 813
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 811 4115
imp 4116 89
imp 820 4117
imp 805 4118
all 4119
all 4120
imp 4121 89
imp 4104 4122
imp 4123 89
s 293
* 278 127
+ 4126 5
* 4125 4127
+ 127 4128
spec 4089 4129 1225
= 25 307
imp 4131 89
all 4132
imp 4133 89
imp 121 2199
spec 175 5 1225
spec 4135 278 4136
= 128 307
imp 4138 89
all 4139
imp 4140 89
= 25 127
imp 4142 89
all 4143
imp 4144 89
= 113 225
imp 4146 89
all 4147
imp 4148 89
imp 2835 121
imp 4149 4150
= 128 17
imp 4152 89
all 4153
imp 4154 89
imp 108 853
imp 4155 4156
all 4157
spec 125 5 1225
spec 4158 112 4159
spec 4151 278 4160
mp 4145 4161 1225
+ 1836 1
= 4163 307
imp 4164 89
all 4165
imp 4166 89
= 128 1836
imp 4168 89
all 4169
imp 4170 89
* 51 225
= 2831 4172
imp 4173 89
all 4174
imp 4175 89
+ 4172 1
= 4177 5
imp 4178 89
all 4179
imp 4180 89
imp 4181 2835
imp 4176 4182
= 2843 17
imp 4184 89
all 4185
imp 4186 89
imp 108 2847
imp 4187 4188
all 4189
spec 125 112 1225
spec 4190 1813 4191
spec 4183 278 4192
= 112 1813
imp 3807 2835
spec 110 112 1225
spec 4195 1813 4196
= 1 1836
spec 56 112 1225
refl 1813
law 4200
subst 4198 1813 112 4199 4201
mp 4194 4197 4202
mp 4171 4193 4203
= 128 127
imp 4205 89
all 4206
imp 4207 89
= 415 246
imp 4209 89
all 4210
imp 4211 89
= 415 223
imp 4213 89
all 4214
imp 4215 89
= 4177 231
imp 4217 89
all 4218
imp 4219 89
imp 2835 4220
imp 4216 4221
= 415 226
imp 4223 89
all 4224
imp 4225 89
+ 1851 1
= 4227 521
imp 4228 89
all 4229
imp 4230 89
imp 108 4231
imp 4226 4232
all 4233
= 4227 148
imp 4235 89
all 4236
imp 4237 89
imp 108 4238
imp 787 4239
all 4240
all 4241
spec 157 51 1225
spec 4242 168 4243
spec 4234 112 4244
spec 4222 112 4245
spec 419 17 1225
mp 4212 4246 4247
spec 92 112 1225
mp 4208 4248 4249
mp 4167 4204 4250
mp 4141 4162 4251
mp 4134 4137 4252
mp 312 1225 4253
* 1 4127
+ 4255 127
* 4256 279
+ 4257 5
= 4129 4258
spec 4099 4256 1225
s 764
* 4261 4095
+ 225 4262
* 1 4095
+ 4264 225
* 4265 308
+ 4266 17
= 4263 4267
* 3415 1
s 4269
* 3414 362
+ 4271 5
* 4270 4272
+ 362 4273
* 1 4272
+ 4275 362
* 4276 3415
+ 4277 5
= 4274 4278
all 4279
* 3450 1
s 4281
* 3449 17
+ 4283 5
* 4282 4284
+ 17 4285
* 1 4284
+ 4287 17
* 4288 3450
+ 4289 5
= 4286 4290
all 4291
all 4292
spec 762 278 1225
spec 4293 127 4294
spec 4280 5 4295
spec 4268 1 4296
mp 4259 4260 4297
intro 4298
mp 4101 4254 4299
intro 4300
mp 4104 1225 4301
* 807 1
= 4303 4109
imp 4304 89
all 4305
imp 4306 89
* 2542 1
= 4308 5
imp 4309 89
all 4310
imp 4311 89
+ 501 5
= 4313 2579
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 2578 4318
imp 4319 89
imp 4312 4320
imp 2586 4321
+ 4271 112
* 4038 4323
= 169 2588
imp 4325 89
all 4326
imp 4327 89
+ 2593 17
= 939 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
* 2588 1
= 4337 5
imp 4338 89
all 4339
imp 4340 89
+ 939 5
= 4342 4329
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4328 4347
imp 4348 89
imp 4341 4349
imp 4336 4350
all 4351
= 169 3209
imp 4353 89
all 4354
imp 4355 89
+ 3214 17
= 1667 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
* 3209 1
= 4365 5
imp 4366 89
all 4367
imp 4368 89
+ 1667 5
= 4370 4357
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4356 4375
imp 4376 89
imp 4369 4377
imp 4364 4378
all 4379
all 4380
= 1719 314
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 312 4386
imp 4387 89
+ 1719 5
= 4389 314
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 312 4394
imp 4395 89
imp 768 4396
imp 4388 4397
all 4398
all 4399
all 4400
spec 782 362 1225
spec 4401 225 4402
spec 4381 5 4403
spec 4352 1 4404
spec 4322 4324 4405
mp 820 4406 1225
= 4303 4106
imp 4408 89
all 4409
imp 4410 89
* 444 449
s 4412
* 4413 127
s 4414
= 4308 4415
imp 4416 89
all 4417
imp 4418 89
* 4415 5
= 4308 4420
imp 4421 89
all 4422
imp 4423 89
imp 4419 4424
= 4337 17
imp 4426 89
all 4427
imp 4428 89
= 4337 69
imp 4430 89
all 4431
imp 4432 89
imp 4429 4433
all 4434
spec 617 4035 1225
spec 4435 4038 4436
spec 4425 4323 4437
= 7 362
imp 4439 89
all 4440
imp 4441 89
* 6 449
s 4443
* 4444 1
= 4445 4415
imp 4446 89
all 4447
imp 4448 89
imp 4442 4449
spec 4450 5 1225
mp 805 4451 1225
mp 4411 4438 4452
mp 4307 4407 4453
intro 4454
intro 4455
gen 4456
gen 4457
mp 4121 4302 4458
intro 4459
mp 4124 4130 4460
intro 4461
mp 4091 1225 4462
intro 4463
gen 4464
mp 4046 4069 4465
intro 4466
dne 4467
intro 4468
intro 4469
intro 4470
gen 4471
gen 4472
gen 4473
gen 4474
mp 844 4029 4475
intro 4476
mp 312 1225 1225
intro 4478
intro 4479
mp 320 1225 4480
intro 4481
dne 4482
mp 312 1225 4483
mp 318 1225 1225
intro 4485
intro 4486
mp 320 1225 4487
intro 4488
dne 4489
+ 362 17
= 4491 4074
imp 4492 89
all 4493
imp 4494 89
= 4269 17
imp 4496 89
all 4497
+ 449 112
+ 3455 127
= 4499 4500
imp 4501 89
all 4502
imp 4503 89
* 8 3415
+ 4505 112
= 4491 4506
spec 4502 8 1225
* 18 3450
+ 4509 127
= 3123 4510
* 5 3415
+ 4512 112
= 1 449
refl 362
law 4515
subst 4514 362 4513 1225 4516
* 17 3450
+ 4518 127
+ 4519 1
= 4520 4510
= 1 112
* 3450 5
= 1 4523
refl 4269
law 4525
subst 4524 4269 17 1225 4526
refl 17
law 4528
subst 4522 17 4269 4527 4529
+ 4519 4523
= 4531 1
* 127 225
* 1 4533
* 1 225
* 5 4533
+ 1020 112
+ 4536 4537
+ 5 4538
+ 4535 4539
+ 4534 4540
+ 1 4541
= 1 4510
= 4510 1
+ 4536 1020
+ 5 4545
+ 4535 4546
+ 4534 4547
+ 1 4548
+ 4549 112
* 225 362
* 5 4551
* 17 4551
* 17 362
+ 4553 4554
+ 17 4555
+ 363 4556
+ 4552 4557
+ 5 4558
+ 4559 127
= 4560 1
+ 4548 112
+ 1 4562
+ 4558 127
+ 5 4564
= 4565 8
= 4564 1
+ 4547 112
+ 4534 4568
+ 4557 127
+ 4552 4570
+ 4552 1
= 4571 4572
= 4570 1
+ 4546 112
+ 4535 4575
+ 4556 127
+ 363 4577
+ 363 1
= 4578 4579
= 4577 1
+ 4545 112
+ 5 4582
+ 4555 127
+ 17 4584
= 4585 25
+ 4555 1
+ 4554 1
+ 4553 4588
= 4587 4589
* 362 449
* 112 4591
+ 4592 5
+ 4593 1
+ 4592 8
= 4594 4595
all 4596
spec 23 4536 1225
spec 4597 1020 4598
spec 4590 112 4599
refl 4583
law 4601
subst 4586 4582 4538 4600 4602
+ 4556 1
+ 17 4587
= 4604 4605
+ 112 8
= 159 4607
all 4608
spec 23 5 1225
spec 4609 4545 4610
spec 4606 112 4611
subst 4581 4583 4539 4603 4612
refl 4576
law 4614
subst 4580 4575 4539 4613 4615
+ 4557 1
+ 363 4604
= 4617 4618
* 17 449
+ 4620 5
+ 4621 1
+ 4620 8
= 4622 4623
all 4624
spec 23 4535 1225
spec 4625 4546 4626
spec 4619 112 4627
subst 4574 4576 4540 4616 4628
refl 4569
law 4630
subst 4573 4568 4540 4629 4631
+ 4558 1
+ 4552 4617
= 4633 4634
* 17 4591
+ 4636 5
+ 4637 1
+ 4636 8
= 4638 4639
all 4640
spec 23 4534 1225
spec 4641 4547 4642
spec 4635 112 4643
subst 4567 4569 4541 4632 4644
refl 4563
law 4646
subst 4566 4562 4541 4645 4647
+ 4559 1
+ 5 4633
= 4649 4650
spec 23 1 1225
spec 22 4548 4652
spec 4651 112 4653
subst 4561 4563 4542 4648 4654
+ 1 127
= 4510 4656
= 4509 1
+ 4533 225
+ 51 4659
* 13 4660
+ 5 17
+ 4551 362
+ 51 4663
* 4662 4664
= 4665 1
+ 4534 4535
+ 1 4667
+ 4668 4546
+ 4552 363
+ 5 4670
+ 4671 4556
= 4672 1
+ 4667 4546
+ 1 4674
+ 4670 4556
+ 5 4676
= 4677 8
+ 4670 1
+ 4552 4579
= 4679 4680
spec 4641 4535 4642
spec 4681 4546 4682
refl 4675
law 4684
subst 4678 4674 4548 4683 4685
+ 4671 1
+ 5 4679
= 4687 4688
spec 22 4667 4652
spec 4689 4546 4690
subst 4673 4675 4549 4686 4691
* 1 4660
* 5 4660
+ 4693 4694
* 5 4664
* 17 4664
+ 4696 4697
= 4698 1
+ 4668 4694
+ 4671 4697
= 4701 4687
= 4697 1
* 5 51
* 5 4659
+ 4704 4705
* 17 51
* 17 4663
+ 4707 4708
= 4709 1
+ 5 4705
+ 17 4708
= 4712 25
+ 4551 1
* 17 4714
+ 4553 70
= 4715 4716
* 112 8
+ 148 606
= 4718 4719
all 4720
spec 74 5 1225
spec 4721 4533 4722
spec 4717 225 4723
refl 4711
law 4725
subst 4713 4705 4545 4724 4726
+ 1 4708
= 4709 4728
spec 53 5 1225
refl 4706
law 4731
subst 4729 4704 5 4730 4732
subst 4710 4711 4546 4727 4733
* 17 415
+ 4707 70
= 4735 4736
spec 4721 51 4722
spec 4737 4659 4738
subst 4703 4706 4546 4734 4739
refl 4700
law 4741
subst 4702 4694 4546 4740 4742
+ 1 4697
= 4698 4744
= 4696 1
* 1 4659
+ 52 4747
* 5 4663
+ 4704 4749
= 4750 1
+ 1 4747
+ 5 4749
= 4753 8
* 5 4714
+ 4552 59
= 4755 4756
spec 74 1 1225
spec 73 4533 4758
spec 4757 225 4759
refl 4752
law 4761
subst 4754 4747 4667 4760 4762
+ 1 4749
= 4750 4764
spec 53 1 1225
refl 4748
law 4767
subst 4765 52 1 4766 4768
subst 4751 4752 4668 4763 4769
* 5 415
+ 4704 59
= 4771 4772
spec 73 51 4758
spec 4773 4659 4774
subst 4746 4748 4668 4770 4775
refl 4695
law 4777
subst 4745 4693 4668 4776 4778
subst 4699 4700 4669 4743 4779
* 4662 1
+ 59 70
= 4781 4782
spec 80 1 1225
spec 79 5 4784
spec 4783 4660 4785
subst 4666 4695 4669 4780 4786
subst 4666 4669 4549 4692 4787
* 13 3415
* 4662 3450
= 4790 4781
= 3450 1
+ 4659 51
+ 4663 51
= 4794 1
+ 51 225
+ 4533 4796
+ 4551 415
+ 51 4714
= 4798 4799
+ 4591 8
+ 4591 1
+ 5 4802
= 4801 4803
all 4804
spec 34 4533 1225
spec 4805 51 4806
spec 4800 225 4807
+ 225 51
+ 4533 4809
+ 362 51
+ 4551 4811
= 4812 4714
+ 1 362
= 2843 4814
spec 15 225 1225
spec 4815 51 4816
refl 4810
law 4818
subst 4813 4809 4796 4817 4819
+ 4663 1
+ 4551 2843
= 4821 4822
+ 4591 5
+ 4824 1
= 4825 4801
all 4826
spec 23 4533 1225
spec 4827 225 4828
spec 4823 51 4829
subst 4795 4810 4797 4820 4830
subst 4795 4797 4660 4808 4831
s 4659
= 1 4794
+ 4659 0
s 4835
+ 4663 0
s 4837
= 4838 193
add0 4659
law 4840
refl 4836
law 4842
subst 4839 4835 4659 4841 4843
addS 4659 0
law 4845
subst 4795 4836 4833 4844 4846
refl 4793
law 4848
subst 4834 4793 4833 4847 4849
= 3450 193
= 3449 1
+ 51 127
* 4853 225
* 4796 362
= 4855 1
+ 225 4533
spec 4815 4533 4816
+ 4172 4533
* 51 362
+ 4860 4551
+ 1 4551
= 4861 4862
spec 56 225 1225
refl 4859
law 4865
subst 4863 4172 225 4864 4866
* 4796 1
* 225 1
+ 55 4869
= 4868 4870
+ 51 5
* 4872 1
+ 55 59
= 4873 4874
all 4875
spec 80 51 1225
spec 4876 127 4877
spec 4871 225 4878
subst 4856 4859 4857 4867 4879
subst 4856 4857 4659 4858 4880
* 1 362
= 3449 4882
= 226 1
+ 127 51
+ 1 225
= 2831 4886
spec 15 127 1225
spec 4887 51 4888
= 1 4809
= 4809 1
+ 127 0
s 4892
+ 225 0
s 4894
= 4895 193
add0 127
law 4897
refl 4893
law 4899
subst 4896 4892 127 4898 4900
addS 127 0
law 4902
subst 4891 4893 223 4901 4903
refl 4885
law 4905
subst 4890 4885 223 4904 4906
subst 4884 4885 4853 4889 4907
refl 3414
law 4909
subst 4883 223 4853 4908 4910
subst 4852 4854 4659 4881 4911
refl 3415
law 4913
subst 4851 3414 4659 4912 4914
subst 4792 4833 4793 4850 4915
subst 4792 4793 4660 4832 4916
refl 4789
law 4918
subst 4791 3415 4660 4917 4919
= 4509 3455
spec 4011 1 4012
refl 4505
law 4923
subst 4921 8 13 4922 4924
subst 4658 4789 4661 4920 4925
subst 4658 4661 4549 4788 4926
refl 4506
law 4928
subst 4657 4505 4549 4927 4929
subst 4544 4550 4542 4655 4930
subst 4543 4506 4542 4931 4929
+ 4539 4668
+ 4554 127
+ 4553 4934
+ 17 4935
+ 4936 4671
= 4937 1
+ 4535 4538
+ 4534 4939
+ 1 4940
+ 5 4941
+ 363 4935
+ 4552 4943
+ 5 4944
+ 17 4945
= 4946 1
+ 5 4940
+ 1 4948
+ 17 4944
+ 5 4950
= 4951 8
= 4950 1
+ 5 4939
+ 4534 4954
+ 17 4943
+ 4552 4956
= 4957 4572
+ 17 4579
+ 363 25
= 4959 4960
+ 5 113
= 4607 4962
all 4963
spec 34 5 1225
spec 4964 4535 4965
spec 4961 4538 4966
refl 4955
law 4968
subst 4958 4954 4540 4967 4969
+ 17 4572
+ 4552 25
= 4971 4972
spec 4964 4534 4965
spec 4973 4939 4974
subst 4953 4955 4541 4970 4975
refl 4949
law 4977
subst 4952 4948 4541 4976 4978
spec 4964 1 4965
spec 32 4940 4980
subst 4947 4949 4542 4979 4981
+ 4538 4668
+ 5 4983
+ 4935 4671
+ 17 4985
= 4986 25
= 4985 1
+ 4535 4537
+ 4534 4989
+ 1 4990
+ 4536 4991
+ 363 4934
+ 4552 4993
+ 5 4994
+ 4553 4995
= 4996 1
+ 4536 4990
+ 1 4998
+ 4553 4994
+ 5 5000
= 5001 8
= 5000 1
+ 4536 4989
+ 4534 5004
+ 4553 4993
+ 4552 5006
= 5007 4572
+ 4553 4579
+ 4553 1
+ 363 5010
= 5009 5011
+ 4592 1
+ 5 5013
= 4595 5014
all 5015
spec 34 4536 1225
spec 5016 4535 5017
spec 5012 4537 5018
refl 5005
law 5020
subst 5008 5004 4939 5019 5021
+ 4553 4572
+ 4552 5010
= 5023 5024
spec 5016 4534 5017
spec 5025 4989 5026
subst 5003 5005 4940 5022 5027
refl 4999
law 5029
subst 5002 4998 4940 5028 5030
+ 4553 8
+ 5 5010
= 5032 5033
spec 5016 1 5017
spec 5034 4990 5035
subst 4997 4999 4941 5031 5036
+ 4537 4668
+ 4536 5038
+ 4934 4671
+ 4553 5040
= 5041 5010
= 5040 1
+ 4535 112
+ 4534 5044
+ 1 5045
+ 1020 5046
+ 363 127
+ 4552 5048
+ 5 5049
+ 4554 5050
= 5051 1
+ 1020 5045
+ 1 5053
+ 4554 5049
+ 5 5055
= 5056 8
= 5055 1
+ 1020 5044
+ 4534 5059
+ 4554 5048
+ 4552 5061
= 5062 4572
+ 4554 4579
+ 363 4588
= 5064 5065
* 112 449
+ 5067 8
+ 5067 1
+ 5 5069
= 5068 5070
all 5071
spec 34 1020 1225
spec 5072 4535 5073
spec 5066 112 5074
refl 5060
law 5076
subst 5063 5059 4989 5075 5077
+ 4554 4572
+ 4552 4588
= 5079 5080
spec 5072 4534 5073
spec 5081 5044 5082
subst 5058 5060 4990 5078 5083
refl 5054
law 5085
subst 5057 5053 4990 5084 5086
+ 4554 8
+ 5 4588
= 5088 5089
spec 5072 1 5073
spec 5090 5045 5091
subst 5052 5054 4991 5087 5092
+ 112 4668
+ 1020 5094
+ 127 4671
+ 4554 5096
= 5097 4588
= 5096 1
+ 112 4667
+ 1 5100
+ 127 4670
+ 5 5102
= 5103 8
= 5102 1
+ 112 4535
+ 4534 5106
+ 127 363
+ 4552 5108
= 5109 4572
= 128 4656
spec 15 112 1225
spec 5111 4535 5112
refl 5107
law 5114
subst 5110 5106 5044 5113 5115
+ 127 4572
+ 4552 128
= 5117 5118
+ 225 8
+ 5 2831
= 5120 5121
all 5122
spec 34 112 1225
spec 5123 4534 5124
spec 5119 4535 5125
subst 5105 5107 5045 5116 5126
refl 5101
law 5128
subst 5104 5100 5045 5127 5129
+ 127 8
+ 5 128
= 5131 5132
spec 5123 1 5124
spec 5133 4667 5134
subst 5099 5101 5046 5130 5135
refl 5095
law 5137
subst 5098 5094 5046 5136 5138
+ 4934 1
+ 4554 128
= 5140 5141
+ 5067 5
+ 5143 1
= 5144 5068
all 5145
spec 23 1020 1225
spec 5146 112 5147
spec 5142 4668 5148
subst 5043 5095 5047 5139 5149
subst 5043 5047 4991 5093 5150
refl 5039
law 5152
subst 5042 5038 4991 5151 5153
+ 4935 1
+ 4553 5140
= 5155 5156
spec 4597 4537 4598
spec 5157 4668 5158
subst 4988 5039 4992 5154 5159
subst 4988 4992 4941 5037 5160
refl 4984
law 5162
subst 4987 4983 4941 5161 5163
+ 4936 1
+ 17 5155
= 5165 5166
spec 4609 4538 4610
spec 5167 4668 5168
subst 4938 4984 4942 5164 5169
subst 4938 4942 4542 4982 5170
+ 4539 4269
+ 4936 4523
= 5173 5165
= 4523 1
* 4660 1
* 4664 5
= 5177 1
* 4659 1
+ 55 5179
* 4663 5
+ 343 5181
= 5182 1
+ 1 5179
+ 5 5181
= 5185 8
= 5181 1
* 4533 1
+ 5188 4869
* 4551 5
* 362 5
+ 5190 5191
= 5192 1
+ 4534 4869
+ 4552 5191
= 5195 4572
* 362 1
= 5197 4882
spec 66 225 1225
spec 5198 1 5199
refl 5194
law 5201
subst 5196 4869 4535 5200 5202
+ 1 5191
= 5192 5204
= 5190 1
* 127 4535
* 225 363
= 5208 1
* 1 127
* 5210 225
* 1020 1
* 5 4869
= 5212 5213
spec 86 1 1225
spec 85 127 5215
spec 5214 225 5216
* 127 1
* 5218 225
* 225 5
* 5220 362
= 5221 4882
= 4869 4535
spec 66 127 1225
spec 5223 1 5224
refl 5219
law 5226
subst 5222 5218 5210 5225 5227
= 1 5221
* 5220 1
* 225 59
= 5230 5231
* 5191 1
* 362 59
= 5233 5234
all 5235
spec 86 127 1225
spec 5236 1 5237
spec 5232 225 5238
subst 5229 5219 5207 5239 5227
subst 5209 5219 5211 5228 5240
subst 5209 5211 4534 5217 5241
* 127 4869
* 225 5191
= 5244 4869
refl 5243
law 5246
subst 5245 4869 4535 5200 5247
* 4551 1
* 225 5197
= 5249 5250
spec 5236 225 5237
spec 5251 1 5252
subst 5206 5243 5207 5248 5253
subst 5206 5207 4534 5242 5254
refl 5189
law 5256
subst 5205 5188 4534 5255 5257
subst 5193 5194 4667 5203 5258
* 4663 1
+ 5249 5197
= 5260 5261
* 4824 1
* 4591 1
+ 5264 59
= 5263 5265
all 5266
spec 80 4533 1225
spec 5267 225 5268
spec 5262 1 5269
subst 5187 5189 4667 5259 5270
refl 5184
law 5272
subst 5186 5179 4667 5271 5273
+ 1 5181
= 5182 5275
refl 5180
law 5277
subst 5276 55 1 1237 5278
subst 5183 5184 4668 5274 5279
* 4664 1
+ 55 5260
= 5281 5282
spec 4876 4659 4877
spec 5283 1 5284
subst 5178 5180 4668 5280 5285
= 4523 64
subst 5287 3415 4660 4917 4526
subst 5175 5176 4668 5286 5288
refl 5172
law 5290
subst 5174 4269 4668 5289 5291
+ 1 4523
= 4531 5293
= 4519 1
= 4519 4656
= 4518 1
= 4518 70
refl 4512
law 5299
subst 5298 3415 4660 4917 5300
subst 5297 4694 4546 4740 5301
refl 4513
law 5303
subst 5296 4512 4546 5302 5304
subst 5295 4575 4539 4613 5305
+ 4513 4269
refl 5307
law 5308
subst 5294 4513 4539 5306 5309
subst 4532 5172 4933 5292 5310
subst 4532 4933 4542 5171 5311
subst 4532 4542 4506 4932 5312
subst 4521 4269 17 4530 5313
subst 4511 4513 362 4517 5314
mp 4507 4508 5315
intro 5316
mp 4504 1225 5317
intro 5318
gen 5319
mp 4498 1225 5320
intro 5321
dne 5322
mp 4495 1225 5323
intro 5324
gen 5325
mp 317 4490 5326
intro 5327
dne 5328
mp 773 4484 5329
intro 5330
intro 5331
intro 5332
gen 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 783 4477 5338
intro 5339
* 127 112
+ 5341 17
* 883 5342
+ 112 5343
= 5344 1
* 1 1348
* 17 112
* 1 5347
* 112 112
* 17 5349
* 1 5350
+ 17 5347
+ 5 5352
+ 5351 5353
+ 5348 5354
+ 5346 5355
+ 64 5356
* 5 5342
+ 5358 112
* 5359 223
+ 5360 17
= 1 5361
= 5361 1
+ 5351 5352
+ 5348 5364
+ 5346 5365
+ 64 5366
+ 5367 5
* 5 17
* 5 1640
* 5 1238
* 127 127
* 112 5372
* 5 5373
+ 112 1238
+ 5374 5375
+ 5371 5376
+ 5370 5377
+ 5369 5378
+ 5379 17
= 5380 1
+ 5366 5
+ 64 5382
+ 5378 17
+ 5369 5384
+ 5369 1
= 5385 5386
= 5384 1
+ 5365 5
+ 5346 5389
+ 5377 17
+ 5370 5391
+ 5370 1
= 5392 5393
= 5391 1
+ 5364 5
+ 5348 5396
+ 5376 17
+ 5371 5398
+ 5371 1
= 5399 5400
= 5398 1
+ 5352 5
+ 5351 5403
+ 5375 17
+ 5374 5405
+ 5374 1
= 5406 5407
= 5405 1
+ 5 5347
+ 17 5410
+ 112 25
+ 17 113
= 5412 5413
all 5133
spec 34 17 1225
spec 5415 5 5416
spec 5414 5347 5417
+ 5347 5
+ 17 5419
+ 1238 17
+ 112 5421
= 5422 113
+ 1238 1
+ 1 1238
= 5424 5425
spec 15 5347 1225
spec 5426 5 5427
refl 5420
law 5429
subst 5423 5419 5410 5428 5430
+ 5375 1
+ 112 5424
= 5432 5433
+ 2921 1
= 5435 5131
all 5436
spec 23 17 1225
spec 5437 5347 5438
spec 5434 5 5439
subst 5409 5420 5411 5431 5440
subst 5409 5411 5353 5418 5441
refl 5404
law 5443
subst 5408 5403 5353 5442 5444
+ 5376 1
+ 5374 5432
= 5446 5447
* 225 225
* 127 5449
* 17 5450
+ 5451 5
+ 5452 1
+ 5451 8
= 5453 5454
all 5455
spec 23 5351 1225
spec 5456 5352 5457
spec 5448 5 5458
subst 5402 5404 5354 5445 5459
refl 5397
law 5461
subst 5401 5396 5354 5460 5462
+ 5377 1
+ 5371 5446
= 5464 5465
* 17 4533
+ 5467 5
+ 5468 1
+ 5467 8
= 5469 5470
all 5471
spec 23 5348 1225
spec 5472 5364 5473
spec 5466 5 5474
subst 5395 5397 5355 5463 5475
refl 5390
law 5477
subst 5394 5389 5355 5476 5478
+ 5378 1
+ 5370 5464
= 5480 5481
* 17 989
+ 5483 5
+ 5484 1
+ 5483 8
= 5485 5486
all 5487
spec 23 5346 1225
spec 5488 5365 5489
spec 5482 5 5490
subst 5388 5390 5356 5479 5491
refl 5383
law 5493
subst 5387 5382 5356 5492 5494
+ 5379 1
+ 5369 5480
= 5496 5497
+ 5419 1
+ 5347 8
= 5499 5500
all 5501
spec 23 64 1225
spec 5502 5366 5503
spec 5498 5 5504
subst 5381 5383 5357 5495 5505
= 5361 42
= 5360 1
+ 5348 17
+ 64 5509
+ 51 112
* 5510 5511
+ 5371 112
+ 5369 5513
* 5514 4853
= 5515 1
+ 64 5346
+ 5517 5365
+ 5369 5370
+ 5519 1
+ 5369 5393
= 5520 5521
spec 5502 5346 5503
spec 5522 5365 5523
* 64 5511
* 5509 5511
+ 5525 5526
* 5369 4853
* 5513 4853
+ 5528 5529
= 5530 1
+ 5517 5526
+ 5519 5529
= 5533 5520
= 5529 1
+ 5348 5351
+ 5536 5352
+ 5371 5374
+ 5538 1
+ 5371 5407
= 5539 5540
spec 5472 5351 5473
spec 5541 5352 5542
* 5348 5511
* 17 5511
+ 5544 5545
* 5371 4853
* 112 4853
+ 5547 5548
= 5549 1
+ 5536 5545
+ 5538 5548
= 5552 5539
= 5548 1
+ 4707 5347
* 112 51
+ 5556 1238
= 5557 5425
spec 53 17 1225
refl 5555
law 5560
subst 5558 4707 17 5559 5561
* 112 415
+ 5556 606
= 5563 5564
* 127 8
* 127 5
+ 5567 5218
= 5566 5568
all 5569
spec 74 17 1225
spec 5570 51 5571
spec 5565 112 5572
subst 5554 5555 5352 5562 5573
refl 5551
law 5575
subst 5553 5545 5352 5574 5576
+ 1 5548
= 5549 5578
= 5547 1
* 5348 51
* 5348 112
+ 5581 5582
* 5371 51
* 5371 127
+ 5584 5585
= 5586 1
+ 5348 5582
+ 5371 5585
= 5589 5400
= 5585 1
* 5347 112
* 1 5592
* 1238 127
* 5 5594
= 5595 59
* 1238 1
* 112 5218
= 5597 5598
* 5567 1
* 127 59
= 5600 5601
all 5602
spec 86 17 1225
spec 5603 112 5604
spec 5599 112 5605
refl 5593
law 5607
subst 5596 5592 5350 5606 5608
* 5371 1
* 5 5597
= 5610 5611
spec 85 5347 5215
spec 5612 112 5613
subst 5591 5593 5351 5609 5614
refl 5588
law 5616
subst 5590 5582 5351 5615 5617
+ 1 5585
= 5586 5619
spec 53 5348 1225
refl 5583
law 5622
subst 5620 5581 5348 5621 5623
subst 5587 5588 5536 5618 5624
* 5371 415
+ 5584 5610
= 5626 5627
* 5467 8
* 5467 5
* 5467 1
+ 5630 5631
= 5629 5632
all 5633
spec 74 5348 1225
spec 5634 51 5635
spec 5628 112 5636
subst 5580 5583 5536 5625 5637
refl 5546
law 5639
subst 5579 5544 5536 5638 5640
subst 5550 5551 5537 5577 5641
* 5513 1
+ 5610 606
= 5643 5644
* 5468 1
+ 5631 59
= 5646 5647
all 5648
spec 80 5348 1225
spec 5649 17 5650
spec 5645 5511 5651
subst 5535 5546 5537 5642 5652
subst 5535 5537 5365 5543 5653
refl 5532
law 5655
subst 5534 5526 5365 5654 5656
+ 1 5529
= 5530 5658
= 5528 1
* 64 51
* 64 112
+ 5661 5662
* 5369 51
* 5369 127
+ 5664 5665
= 5666 1
+ 64 5662
+ 5369 5665
= 5669 5386
* 5369 1
* 5 70
= 5671 5672
spec 85 5 5215
spec 5673 112 5674
refl 5668
law 5676
subst 5670 5662 5346 5675 5677
+ 1 5665
= 5666 5679
spec 53 64 1225
refl 5663
law 5682
subst 5680 5661 64 5681 5683
subst 5667 5668 5517 5678 5684
* 5369 415
+ 5664 5671
= 5686 5687
* 5347 8
* 5347 5
* 5347 1
+ 5690 5691
= 5689 5692
all 5693
spec 74 64 1225
spec 5694 51 5695
spec 5688 112 5696
subst 5660 5663 5517 5685 5697
refl 5527
law 5699
subst 5659 5525 5517 5698 5700
subst 5531 5532 5518 5657 5701
* 5514 1
+ 5671 5643
= 5703 5704
* 5419 1
+ 5691 59
= 5706 5707
all 5708
spec 80 64 1225
spec 5709 5509 5710
spec 5705 5511 5711
subst 5516 5527 5518 5702 5712
subst 5516 5518 5367 5524 5713
* 5510 246
* 5514 223
= 5716 5703
= 223 1
+ 112 51
spec 5111 51 5112
= 1 4885
= 4885 1
+ 112 0
s 5723
= 4893 193
add0 112
law 5726
refl 5724
law 5728
subst 5725 5723 112 5727 5729
addS 112 0
law 5731
subst 5722 5724 246 5730 5732
refl 5719
law 5734
subst 5721 5719 246 5733 5735
subst 5718 5719 5511 5720 5736
refl 5715
law 5738
subst 5717 246 5511 5737 5739
* 1 223
= 5360 5741
= 5359 1
+ 64 5348
+ 5744 17
+ 5369 5371
+ 5746 1
+ 5369 5400
= 5747 5748
spec 5502 5348 5503
spec 5749 17 5750
= 5359 3123
= 5358 1
* 1 5410
* 5 25
+ 5369 59
= 5755 5756
spec 73 5 4758
spec 5757 5347 5758
= 5358 59
= 5342 1
= 5342 42
= 5218 5210
spec 66 112 1225
spec 5763 17 5764
refl 752
law 5766
subst 5762 662 5347 5765 5767
subst 5761 5419 5410 5428 5768
refl 755
law 5770
subst 5760 752 5410 5769 5771
subst 5753 5754 5744 5759 5772
refl 756
law 5774
subst 5752 755 5744 5773 5775
subst 5743 5745 5510 5751 5776
refl 757
law 5778
subst 5742 756 5510 5777 5779
subst 5508 5715 5512 5740 5780
subst 5508 5512 5367 5714 5781
refl 758
law 5783
subst 5507 757 5367 5782 5784
subst 5363 5368 5357 5506 5785
subst 5362 758 5357 5786 5784
+ 5351 5410
+ 5348 5788
+ 5346 5789
+ 64 5790
+ 17 5791
+ 17 1238
+ 5374 5793
+ 5371 5794
+ 5370 5795
+ 5369 5796
+ 112 5797
= 5798 1
+ 17 5790
+ 64 5800
+ 112 5796
+ 5369 5802
= 5803 5386
= 5802 1
+ 17 5789
+ 5346 5806
+ 112 5795
+ 5370 5808
= 5809 5393
= 5808 1
+ 17 5788
+ 5348 5812
+ 112 5794
+ 5371 5814
= 5815 5400
= 5814 1
+ 5351 5411
+ 112 5793
+ 5374 5819
= 5820 5407
refl 5818
law 5822
subst 5821 5411 5353 5418 5823
+ 112 5407
+ 5374 113
= 5825 5826
spec 5415 5351 5416
spec 5827 5410 5828
subst 5817 5818 5354 5824 5829
refl 5813
law 5831
subst 5816 5812 5354 5830 5832
+ 112 5400
+ 5371 113
= 5834 5835
spec 5415 5348 5416
spec 5836 5788 5837
subst 5811 5813 5355 5833 5838
refl 5807
law 5840
subst 5810 5806 5355 5839 5841
+ 112 5393
+ 5370 113
= 5843 5844
spec 5415 5346 5416
spec 5845 5789 5846
subst 5805 5807 5356 5842 5847
refl 5801
law 5849
subst 5804 5800 5356 5848 5850
+ 112 5386
+ 5369 113
= 5852 5853
spec 5415 64 5416
spec 5854 5790 5855
subst 5799 5801 5357 5851 5856
= 5344 113
= 5343 1
+ 1 548
+ 51 5860
* 5861 5410
+ 5 1289
+ 51 5863
* 5864 5793
= 5865 1
+ 5346 5536
+ 64 5867
+ 5410 5868
+ 5370 5538
+ 5369 5870
+ 5793 5871
= 5872 1
+ 5351 5347
+ 5348 5874
+ 5346 5875
+ 64 5876
+ 5 5877
+ 5374 1238
+ 5371 5879
+ 5370 5880
+ 5369 5881
+ 17 5882
= 5883 1
+ 5 5876
+ 64 5885
+ 17 5881
+ 5369 5887
= 5888 5386
= 5887 1
+ 5 5875
+ 5346 5891
+ 17 5880
+ 5370 5893
= 5894 5393
= 5893 1
+ 5 5874
+ 5348 5897
+ 17 5879
+ 5371 5899
= 5900 5400
+ 17 5407
+ 5374 25
= 5902 5903
spec 4964 5351 4965
spec 5904 5347 5905
refl 5898
law 5907
subst 5901 5897 5788 5906 5908
+ 17 5400
+ 5371 25
= 5910 5911
spec 4964 5348 4965
spec 5912 5874 5913
subst 5896 5898 5789 5909 5914
refl 5892
law 5916
subst 5895 5891 5789 5915 5917
+ 17 5393
+ 5370 25
= 5919 5920
spec 4964 5346 4965
spec 5921 5875 5922
subst 5890 5892 5790 5918 5923
refl 5886
law 5925
subst 5889 5885 5790 5924 5926
+ 17 5386
+ 5369 25
= 5928 5929
spec 4964 64 4965
spec 5930 5876 5931
subst 5884 5886 5791 5927 5932
+ 5347 5868
+ 5 5934
+ 1238 5871
+ 17 5936
= 5937 25
= 5936 1
+ 5347 5867
+ 64 5940
+ 1238 5870
+ 5369 5942
= 5943 5386
= 5942 1
+ 5347 5536
+ 5346 5946
+ 1238 5538
+ 5370 5948
= 5949 5393
= 5948 1
+ 5347 5351
+ 5348 5952
+ 1238 5374
+ 5371 5954
= 5955 5400
spec 5426 5351 5427
refl 5953
law 5958
subst 5956 5952 5874 5957 5959
+ 1238 5400
+ 5371 5424
= 5961 5962
+ 4533 8
+ 4533 1
+ 5 5965
= 5964 5966
all 5967
spec 34 5347 1225
spec 5968 5348 5969
spec 5963 5351 5970
subst 5951 5953 5875 5960 5971
refl 5947
law 5973
subst 5950 5946 5875 5972 5974
+ 1238 5393
+ 5370 5424
= 5976 5977
spec 5968 5346 5969
spec 5978 5536 5979
subst 5945 5947 5876 5975 5980
refl 5941
law 5982
subst 5944 5940 5876 5981 5983
+ 1238 5386
+ 5369 5424
= 5985 5986
spec 5968 64 5969
spec 5987 5867 5988
subst 5939 5941 5877 5984 5989
refl 5935
law 5991
subst 5938 5934 5877 5990 5992
+ 5793 1
+ 17 5424
= 5994 5995
spec 4609 5347 4610
spec 5996 5868 5997
subst 5873 5935 5878 5993 5998
subst 5873 5878 5791 5933 5999
* 51 5410
* 5860 5410
+ 6001 6002
* 51 5793
* 5863 5793
+ 6004 6005
= 6006 1
+ 5410 6002
+ 5793 6005
= 6009 5994
= 6005 1
+ 5346 5351
+ 5744 6012
+ 5370 5374
+ 5746 6014
= 6015 1
+ 5348 6012
+ 64 6017
+ 5371 6014
+ 5369 6019
= 6020 5386
+ 5371 5393
+ 5370 5400
= 6022 6023
+ 5467 1
+ 5 6025
= 5470 6026
all 6027
spec 34 5348 1225
spec 6028 5346 6029
spec 6024 5351 6030
refl 6018
law 6032
subst 6021 6017 5867 6031 6033
spec 5749 6012 5750
subst 6016 6018 5868 6034 6035
* 548 5410
+ 5754 6037
* 5 5793
* 1289 5793
+ 6039 6040
= 6041 1
+ 5744 6037
+ 5746 6040
= 6044 5747
= 6040 1
* 548 5
* 548 5347
+ 6047 6048
* 1289 17
* 1289 1238
+ 6050 6051
= 6052 1
+ 5346 6048
+ 5370 6051
= 6055 5393
= 6051 1
* 112 5347
* 1 6058
* 127 1238
* 5 6060
= 6061 59
= 6060 1
* 662 112
* 5341 127
= 6065 5210
refl 6064
law 6067
subst 6066 662 5347 5765 6068
= 1 6065
* 5341 1
* 127 606
= 6071 6072
all 5232
spec 86 112 1225
spec 6074 17 6075
spec 6073 112 6076
subst 6070 6064 6058 6077 6068
subst 6063 6064 5592 6069 6078
subst 6063 5592 5350 5606 6079
refl 6059
law 6081
subst 6062 6058 5350 6080 6082
* 1289 1
* 5 5218
= 6084 6085
spec 85 112 5215
spec 6086 5347 6087
subst 6057 6059 5351 6083 6088
refl 6054
law 6090
subst 6056 6048 5351 6089 6091
+ 1 6051
= 6052 6093
= 6050 1
* 1 148
* 5 146
= 6097 59
spec 5763 5 5764
refl 6096
law 6100
subst 6098 148 1348 6099 6101
spec 6086 5 6087
subst 6095 6096 5346 6102 6103
refl 6049
law 6105
subst 6094 6047 5346 6104 6106
subst 6053 6054 6012 6092 6107
* 1289 25
+ 6050 6084
= 6109 6110
* 17 225
* 6112 8
* 6112 5
* 6112 1
+ 6114 6115
= 6113 6116
all 6117
spec 74 548 1225
spec 6118 5 6119
spec 6111 5347 6120
subst 6046 6049 6012 6108 6121
refl 6043
law 6123
subst 6045 6037 6012 6122 6124
+ 1 6040
= 6041 6126
refl 6038
law 6128
subst 6127 5754 5744 5759 6129
subst 6042 6043 6013 6125 6130
* 5863 1
+ 59 6084
= 6132 6133
spec 79 548 4784
spec 6134 5410 6135
subst 6011 6038 6013 6131 6136
subst 6011 6013 5868 6036 6137
refl 6008
law 6139
subst 6010 6002 5868 6138 6140
+ 1 6005
= 6006 6142
= 6004 1
* 51 5347
+ 343 6145
* 51 1238
+ 1851 6147
= 6148 1
+ 5 6145
+ 17 6147
= 6151 25
spec 56 5347 1225
refl 6150
law 6154
subst 6152 6145 5347 6153 6155
+ 1 6147
= 6148 6157
spec 56 5 1225
refl 6146
law 6160
subst 6158 343 5 6159 6161
subst 6149 6150 5410 6156 6162
* 51 25
+ 1851 55
= 6164 6165
* 51 8
+ 343 55
= 6167 6168
all 6169
spec 74 51 1225
spec 6170 5 6171
spec 6166 5347 6172
subst 6144 6146 5410 6163 6173
refl 6003
law 6175
subst 6143 6001 5410 6174 6176
subst 6007 6008 5869 6141 6177
* 5864 1
+ 55 6132
= 6179 6180
spec 4876 5860 4877
spec 6181 5410 6182
subst 5866 6003 5869 6178 6183
subst 5866 5869 5791 6000 6184
* 5861 752
* 5864 5342
= 6187 6179
refl 6186
law 6189
subst 6188 752 5410 5769 6190
* 1 5342
= 5343 6192
= 883 1
+ 5860 51
+ 5863 51
= 6196 1
+ 51 548
+ 1 6198
+ 5 415
+ 51 8
= 6200 6201
spec 34 1 1225
spec 33 51 6203
spec 6202 548 6204
+ 548 51
+ 1 6206
+ 1289 51
+ 5 6208
= 6209 8
+ 1289 1
+ 1 1289
= 6211 6212
spec 15 548 1225
spec 6213 51 6214
refl 6207
law 6216
subst 6210 6206 6198 6215 6217
+ 5863 1
+ 5 6211
= 6219 6220
spec 22 548 4652
spec 6221 51 6222
subst 6197 6207 6199 6218 6223
subst 6197 6199 5861 6205 6224
s 5860
= 1 6196
+ 5860 0
s 6228
+ 5863 0
s 6230
= 6231 193
add0 5860
law 6233
refl 6229
law 6235
subst 6232 6228 5860 6234 6236
addS 5860 0
law 6238
subst 6197 6229 6226 6237 6239
refl 6195
law 6241
subst 6227 6195 6226 6240 6242
= 883 193
= 231 1
* 5511 1
* 4853 5
= 6247 1
+ 55 606
+ 343 5567
= 6250 1
+ 1 606
+ 5 5567
= 6253 8
spec 5763 1 5764
refl 6252
law 6256
subst 6254 606 548 6255 6257
+ 1 5567
= 6250 6259
refl 6249
law 6261
subst 6260 55 1 1237 6262
subst 6251 6252 5860 6258 6263
* 4853 1
+ 55 5218
= 6265 6266
spec 4876 112 4877
spec 6267 1 6268
subst 6248 6249 5860 6264 6269
= 231 64
refl 251
law 6272
subst 6271 246 5511 5737 6273
subst 6245 6246 5860 6270 6274
refl 751
law 6276
subst 6244 251 5860 6275 6277
subst 6194 6226 6195 6243 6278
subst 6194 6195 5861 6225 6279
refl 753
law 6281
subst 6193 751 5861 6280 6282
subst 5859 6186 5862 6191 6283
subst 5859 5862 5791 6185 6284
refl 754
law 6286
subst 5858 753 5791 6285 6287
subst 5345 5792 5357 5857 6288
subst 5345 5357 758 5787 6289
gen 6290
gen 6291
gen 6292
gen 6293
mp 763 5340 6294
intro 6295
imp 732 4042
all 6297
imp 6298 89
all 6299
imp 6300 89
imp 204 6301
all 6302
spec 6302 1 1225
spec 92 1 1225
mp 92 6304 6305
intro 6306
imp 263 4042
all 6308
imp 6309 89
all 6310
imp 6311 89
imp 219 6312
imp 6302 6313
all 6314
= 7 0
imp 6316 89
all 6317
imp 6318 89
imp 6319 741
all 6320
imp 6321 89
all 6322
imp 6323 89
imp 97 6324
ind 6302
* 6 112
s 6327
* 6328 1
* 279 0
s 6330
= 6329 6331
imp 6332 89
all 6333
imp 6334 89
imp 6319 6335
all 6336
spec 6322 0 1225
spec 181 1 1225
imp 97 186
imp 361 6340
= 386 17
imp 6342 89
all 6343
imp 6344 89
imp 108 1464
imp 6345 6346
all 6347
spec 125 193 1225
spec 6348 0 6349
spec 6341 1 6350
mp 6319 6351 1225
spec 97 1 1225
mp 97 6352 6353
mp 180 6339 6354
intro 6355
dne 6356
intro 6357
gen 6358
mp 6337 6338 6359
intro 6360
intro 6361
mp 6325 6326 6362
spec 3974 5 3975
mp 102 6364 3977
mp 219 6365 1225
mp 204 1225 6366
= 7 223
imp 6368 89
all 6369
imp 6370 89
* 3450 17
s 6372
= 4052 6373
imp 6374 89
all 6375
imp 6376 89
imp 6371 6377
all 6378
imp 6379 89
all 6380
imp 6381 89
* 693 5
= 6383 4270
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
= 113 112
imp 6390 89
all 6391
imp 6392 89
* 807 5
= 6394 4282
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 4033 6401
imp 4208 6402
imp 3448 6403
imp 3441 6404
imp 3007 3498
imp 597 6406
all 6407
* 902 5
s 4308
= 6409 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 219 6417
imp 3579 6418
imp 6408 6419
imp 3494 6420
all 6421
= 415 449
imp 6423 89
all 6424
imp 6425 89
= 59 501
imp 6427 89
all 6428
imp 6429 89
imp 677 6430
imp 597 6431
all 6432
* 934 5
* 2687 1
s 6435
= 6434 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 219 6443
imp 688 6444
imp 6433 6445
imp 6426 6446
all 6447
all 6448
spec 709 112 1225
spec 6449 17 6450
spec 6422 17 6451
spec 6405 5 6452
mp 673 6453 1225
mp 684 6454 1225
spec 92 17 1225
mp 6393 6455 6456
mp 956 6457 1225
= 7 226
imp 6459 89
all 6460
imp 6461 89
* 4413 17
s 6463
= 4445 6464
imp 6465 89
all 6466
imp 6467 89
imp 6462 6468
all 6469
imp 6470 89
all 6471
imp 6472 89
= 7 444
imp 6474 89
all 6475
imp 6476 89
* 3723 1
* 3754 17
s 6479
= 6478 6480
imp 6481 89
all 6482
imp 6483 89
imp 6477 6484
all 6485
imp 6486 89
all 6487
imp 6488 89
* 127 6464
+ 6490 17
* 4413 6491
s 6492
= 4445 6493
imp 6494 89
all 6495
imp 6496 89
imp 6462 6497
all 6498
* 17 4270
+ 6500 1
spec 6487 6501 1225
* 934 1
= 6503 5
imp 6504 89
all 6505
imp 6506 89
s 4523
* 4106 6508
* 112 6508
+ 6510 5
* 3450 6511
s 6512
= 1 6493
* 4413 1
s 6515
* 127 6516
+ 6517 1
* 4413 6518
s 6519
* 4415 6516
= 6520 6521
* 3754 1
s 6523
* 5 6524
+ 6525 1
* 3754 6526
s 6527
* 3754 5
s 6529
* 6530 6524
= 6528 6531
all 6532
spec 720 3450 1225
spec 6533 112 6534
spec 6522 5 6535
refl 6513
law 6537
subst 6514 6513 6509 6536 6538
= 1 127
imp 6540 89
* 4415 6464
= 4445 6542
imp 6543 89
all 6544
imp 6545 89
* 3754 225
s 6547
= 6503 6548
imp 6549 89
all 6550
imp 6551 89
* 6548 5
= 6503 6553
imp 6554 89
all 6555
imp 6556 89
imp 6552 6557
= 4365 17
imp 6559 89
all 6560
imp 6561 89
= 4365 69
imp 6563 89
all 6564
imp 6565 89
imp 6562 6566
all 6567
* 193 362
s 6569
spec 617 6570 1225
spec 6568 4106 6571
spec 6558 6508 6572
= 7 225
imp 6574 89
all 6575
imp 6576 89
= 6478 6548
imp 6578 89
all 6579
imp 6580 89
imp 4442 6581
spec 6582 1 1225
spec 210 1 1225
spec 209 127 6584
spec 620 1 1225
spec 619 127 6586
mp 6462 6587 1225
mp 2839 6585 6588
mp 6541 6589 1225
mp 6577 6583 6590
mp 4449 6573 6591
mp 6546 1225 6592
intro 6593
* 3754 112
s 6595
* 6548 6596
= 6478 6597
imp 6598 89
all 6599
imp 6600 89
= 1 5
refl 1
law 6603
subst 6602 1 127 1225 6604
* 444 501
s 6606
* 6607 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
* 6508 4106
= 1 6542
* 4415 1
* 1 4415
= 6615 6616
spec 66 4106 1225
spec 6617 6508 6618
refl 6509
law 6620
subst 6614 6509 6613 6619 6621
* 2657 1
= 6623 6464
imp 6624 89
all 6625
imp 6626 89
= 6608 6596
imp 6628 89
all 6629
imp 6630 89
* 6596 5
= 6608 6632
imp 6633 89
all 6634
imp 6635 89
imp 6631 6636
* 1503 939
s 6638
* 6639 1
= 6640 17
imp 6641 89
all 6642
imp 6643 89
= 6640 69
imp 6645 89
all 6646
imp 6647 89
imp 6644 6648
all 6649
spec 617 2628 1225
spec 6650 6508 6651
spec 6637 4106 6652
* 2628 17
= 6654 6508
spec 6625 17 1225
mp 6655 6656 1225
intro 6657
mp 6627 6653 6658
subst 6612 6613 6509 6622 6659
subst 6601 127 1 6605 6660
mp 6546 1225 6661
intro 6662
mp 6541 6594 6663
intro 6664
dne 6665
subst 6507 6509 6513 6539 6666
intro 6667
gen 6668
mp 6499 6502 6669
intro 6670
mp 6489 1225 6671
intro 6672
gen 6673
mp 6386 1225 6674
intro 6675
dne 6676
mp 6473 1225 6677
intro 6678
gen 6679
mp 6389 6458 6680
intro 6681
dne 6682
mp 6382 1225 6683
intro 6684
gen 6685
mp 6300 6367 6686
intro 6687
dne 6688
intro 6689
intro 6690
gen 6691
mp 6315 6363 6692
mp 6303 6307 6693
intro 6694
intro 6695
gen 6696
gen 6697
mp 750 6296 6698
intro 6699
s 148
* 17 6701
+ 6702 5
* 112 6703
s 6704
= 6705 1
* 17 17
* 5 6707
* 1 6708
* 1 17
+ 6710 5369
+ 6709 6711
+ 51 6712
s 662
* 6714 6701
= 1 6715
= 6715 1
+ 51 5369
+ 51 6710
* 6718 6719
+ 51 5347
+ 51 1348
* 6721 6722
= 6723 1
+ 6709 5369
+ 6719 6725
* 5 5350
+ 6727 5347
+ 6722 6728
= 6729 1
+ 6710 6725
+ 51 6731
+ 1348 6728
+ 51 6733
= 6734 415
+ 6727 1
+ 1348 6736
+ 1348 1
+ 6727 6738
= 6737 6739
+ 1640 8
+ 1640 1
+ 5 6742
= 6741 6743
all 6744
spec 34 6710 1225
spec 6745 6709 6746
spec 6740 5369 6747
refl 6732
law 6749
subst 6735 6731 6712 6748 6750
+ 6722 1
+ 51 6738
= 6752 6753
+ 4872 1
= 6755 6201
all 6756
spec 23 51 1225
spec 6757 6710 6758
spec 6754 6725 6759
subst 6730 6732 6713 6751 6760
* 51 6719
* 5369 6719
+ 6762 6763
* 51 6722
* 5347 6722
+ 6765 6766
= 6767 1
+ 6719 6763
+ 6722 6766
= 6770 6752
= 6766 1
+ 5369 6709
+ 5347 1
+ 1 5347
= 6774 6775
spec 15 5369 1225
spec 6776 6709 6777
* 5369 6710
+ 5664 6779
* 5347 51
* 5347 1348
+ 6781 6782
= 6783 1
+ 5369 6779
+ 5347 6782
= 6786 6774
= 6782 1
* 1 6707
* 5 6789
* 5 5349
* 17 6791
= 6792 1
* 64 6707
spec 5673 6707 5674
* 59 6707
* 69 5349
* 1 5349
= 6797 6798
= 70 6710
spec 66 5 1225
spec 6800 1 6801
refl 6796
law 6803
subst 6799 59 64 6802 6804
= 1 6797
* 148 1
* 112 59
= 6807 6808
all 6809
spec 86 5 1225
spec 6810 1 6811
spec 84 6707 6812
subst 6806 6796 6790 6813 6804
subst 6793 6796 6794 6805 6814
subst 6793 6794 6709 6795 6815
* 17 6710
* 5 6817
* 112 1348
* 17 6819
= 6820 70
= 6819 1
* 6710 17
* 1348 1
* 5 606
= 6824 6825
spec 85 17 5215
spec 6826 17 6827
* 70 17
* 148 112
= 6830 548
= 606 548
spec 66 17 1225
spec 6832 1 6833
refl 6829
law 6835
subst 6831 70 6710 6834 6836
= 1 6830
spec 5603 1 5604
spec 6809 17 6839
subst 6838 6829 6817 6840 6836
subst 6822 6829 6823 6837 6841
subst 6822 6823 6789 6828 6842
refl 6818
law 6844
subst 6821 6817 6789 6843 6845
* 17 606
= 5691 6847
spec 6810 17 6811
spec 6848 6710 6849
subst 6788 6818 6790 6846 6850
subst 6788 6790 6709 6816 6851
refl 6785
law 6853
subst 6787 6779 6709 6852 6854
+ 1 6782
= 6783 6856
spec 53 5369 1225
refl 6780
law 6859
subst 6857 5664 5369 6858 6860
subst 6784 6785 6773 6855 6861
* 5347 415
+ 6781 5691
= 6863 6864
* 1238 8
* 1238 5
+ 6867 5597
= 6866 6868
all 6869
spec 74 5369 1225
spec 6870 51 6871
spec 6865 6710 6872
subst 6772 6780 6773 6862 6873
subst 6772 6773 6725 6778 6874
refl 6769
law 6876
subst 6771 6763 6725 6875 6877
+ 1 6766
= 6767 6879
= 6765 1
* 51 6710
+ 1318 6882
* 51 1348
+ 1318 6884
= 6885 1
+ 51 6882
+ 51 6884
= 6888 415
spec 56 6710 1225
refl 6887
law 6891
subst 6889 6882 6710 6890 6892
+ 1 6884
= 6885 6894
refl 6883
law 6896
subst 6895 1318 51 1401 6897
subst 6886 6887 6719 6893 6898
* 51 415
+ 1318 55
= 6900 6901
spec 6170 51 6171
spec 6902 6710 6903
subst 6881 6883 6719 6899 6904
refl 6764
law 6906
subst 6880 6762 6719 6905 6907
subst 6768 6769 6726 6878 6908
* 6721 1
+ 55 5691
= 6910 6911
spec 4876 5369 4877
spec 6912 6719 6913
subst 6724 6764 6726 6909 6914
subst 6724 6726 6713 6761 6915
* 6718 711
* 6721 6701
= 6918 6910
= 6701 1
+ 6710 51
+ 1 1348
= 6738 6922
spec 15 6710 1225
spec 6923 51 6924
s 6710
+ 1348 51
= 1 6927
= 6927 1
+ 6710 0
s 6930
+ 1348 0
s 6932
= 6933 193
add0 6710
law 6935
refl 6931
law 6937
subst 6934 6930 6710 6936 6938
addS 6710 0
law 6940
subst 6929 6931 6926 6939 6941
refl 6921
law 6943
subst 6928 6921 6926 6942 6944
= 6701 193
refl 711
law 6947
subst 6946 70 6710 6834 6948
subst 6920 6926 6921 6945 6949
subst 6920 6921 6719 6925 6950
refl 6917
law 6952
subst 6919 711 6719 6951 6953
* 1 6701
= 6715 6955
= 6714 1
+ 5369 51
spec 6776 51 6777
s 5369
+ 5347 51
= 1 6961
= 6961 1
+ 5369 0
s 6964
+ 5347 0
s 6966
= 6967 193
add0 5369
law 6969
refl 6965
law 6971
subst 6968 6964 5369 6970 6972
addS 5369 0
law 6974
subst 6963 6965 6960 6973 6975
refl 6958
law 6977
subst 6962 6958 6960 6976 6978
= 6714 193
spec 6832 5 6833
refl 716
law 6982
subst 6980 69 5369 6981 6983
subst 6957 6960 6958 6979 6984
subst 6957 6958 6718 6959 6985
refl 717
law 6987
subst 6956 716 6718 6986 6988
subst 6717 6917 6720 6954 6989
subst 6717 6720 6713 6916 6990
subst 6716 717 6713 6991 6988
+ 6712 51
+ 1348 5347
+ 6727 6994
+ 6995 51
= 6996 1
+ 51 6711
+ 6709 6998
+ 6727 415
+ 51 6736
= 7000 7001
* 17 5373
+ 7003 8
+ 7003 1
+ 5 7005
= 7004 7006
all 7007
spec 34 6709 1225
spec 7008 51 7009
spec 7002 6711 7010
+ 6711 51
+ 6709 7012
+ 6994 51
+ 6727 7014
= 7015 6736
= 7014 1
+ 6710 6718
+ 1348 415
= 7019 6753
spec 6745 51 6746
spec 7020 5369 7021
+ 6710 6958
+ 1348 6961
= 7024 6738
refl 7023
law 7026
subst 7025 6958 6718 6959 7027
+ 6994 1
+ 1348 6774
= 7029 7030
+ 1640 5
+ 7032 1
= 7033 6741
all 7034
spec 23 6710 1225
spec 7035 5369 7036
spec 7031 51 7037
subst 7017 7023 7018 7028 7038
subst 7017 7018 6998 7022 7039
refl 7013
law 7041
subst 7016 7012 6998 7040 7042
+ 6995 1
+ 6727 7029
= 7044 7045
+ 7003 5
+ 7047 1
= 7048 7004
all 7049
spec 23 6709 1225
spec 7050 6711 7051
spec 7046 51 7052
subst 6997 7013 6999 7043 7053
subst 6997 6999 6713 7011 7054
s 6712
= 1 6996
+ 6712 0
s 7058
+ 6995 0
s 7060
= 7061 193
add0 6712
law 7063
refl 7059
law 7065
subst 7062 7058 6712 7064 7066
addS 6712 0
law 7068
subst 6997 7059 7056 7067 7069
refl 6993
law 7071
subst 7057 6993 7056 7070 7072
= 6705 193
= 6704 1
* 1 5369
+ 7076 5
+ 1 7077
* 17 7078
* 5 5347
+ 7080 17
+ 5 7081
* 112 7082
= 7083 1
* 17 7077
+ 70 7085
* 112 7081
+ 148 7087
= 7088 1
+ 6710 7085
+ 1348 7087
= 7091 6738
= 7087 1
* 17 7076
+ 7094 69
* 112 7080
+ 7096 662
= 7097 1
+ 6709 69
+ 6727 662
= 7100 6736
refl 7099
law 7102
subst 7101 69 5369 6981 7103
+ 1 662
= 7097 7105
= 7096 1
* 17 5369
* 1 7108
* 5 6058
= 7110 59
= 6058 1
* 5369 17
spec 6848 17 6849
* 69 17
= 6064 548
refl 7115
law 7117
subst 7116 69 5369 6981 7118
= 1 6064
* 662 1
* 112 70
= 7121 7122
spec 5603 5 5604
spec 7123 17 7124
subst 7120 7115 7108 7125 7118
subst 7112 7115 7113 7119 7126
subst 7112 7113 6708 7114 7127
refl 7109
law 7129
subst 7111 7108 6708 7128 7130
* 6710 5369
spec 6826 5369 6827
* 70 5369
* 148 5347
= 7135 5348
refl 7134
law 7137
subst 7136 70 6710 6834 7138
= 1 7135
spec 6809 5369 6839
subst 7140 7134 7094 7141 7138
subst 7107 7134 7132 7139 7142
subst 7107 7132 7109 7133 7143
subst 7107 7109 6709 7131 7144
refl 7095
law 7146
subst 7106 7094 6709 7145 7147
subst 7098 7099 6725 7104 7148
+ 7080 1
* 112 7150
+ 7096 606
= 7151 7152
spec 5570 7076 5571
spec 7153 5 7154
subst 7093 7095 6725 7149 7155
refl 7090
law 7157
subst 7092 7085 6725 7156 7158
+ 1 7087
= 7088 7160
refl 7086
law 7162
subst 7161 70 6710 6834 7163
subst 7089 7090 6731 7159 7164
spec 5570 1 5571
spec 4720 7077 7166
subst 7084 7086 6731 7165 7167
subst 7084 6731 6712 6748 7168
= 6704 606
= 6703 1
+ 7077 1
+ 7081 5
= 7173 1
+ 7076 13
+ 7080 8
+ 5 7150
= 7176 7177
* 17 1238
+ 7179 8
+ 7179 1
+ 5 7181
= 7180 7182
all 7183
spec 34 7076 1225
spec 7184 1 7185
spec 7178 5 7186
+ 7076 8
+ 7080 18
= 7189 7150
refl 7188
law 7191
subst 7190 8 13 4922 7192
+ 7081 1
+ 7080 25
= 7194 7195
+ 7179 5
+ 7197 1
= 7198 7180
all 7199
spec 23 7076 1225
spec 7200 5 7201
spec 7196 1 7202
subst 7174 7188 7175 7193 7203
subst 7174 7175 7078 7187 7204
= 6703 13
= 6702 1
* 5 6719
* 17 6722
= 7209 1
+ 5 7076
spec 4011 7076 4012
* 5 6710
+ 4704 7213
* 17 1348
+ 4707 7215
= 7216 1
+ 5 7213
+ 17 7215
= 7219 25
= 7215 1
* 64 17
spec 5673 17 5674
* 59 17
* 69 112
= 7225 548
refl 7224
law 7227
subst 7226 59 64 6802 7228
= 1 7225
spec 84 17 6812
subst 7230 7224 7213 7231 7228
subst 7221 7224 7222 7229 7232
subst 7221 7222 7076 7223 7233
refl 7218
law 7235
subst 7220 7213 7076 7234 7236
+ 1 7215
= 7216 7238
refl 7214
law 7240
subst 7239 4704 5 4730 7241
subst 7217 7218 7211 7237 7242
spec 4737 6710 4738
subst 7210 7214 7211 7243 7244
subst 7210 7211 7077 7212 7245
= 6702 70
refl 712
law 7248
subst 7247 711 6719 6951 7249
subst 7207 7208 7077 7246 7250
refl 713
law 7252
subst 7206 712 7077 7251 7253
subst 7171 7172 7078 7205 7254
refl 714
law 7256
subst 7170 713 7078 7255 7257
subst 7075 7079 6712 7169 7258
refl 715
law 7260
subst 7074 714 6712 7259 7261
subst 6706 7056 6993 7073 7262
subst 6706 6993 6713 7055 7263
subst 6706 6713 717 6992 7264
gen 7265
gen 7266
gen 7267
mp 721 6700 7268
intro 7269
* 1958 5
* 2628 1
s 7272
= 7271 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
= 58 225
imp 7281 89
all 7282
spec 3447 193 1225
spec 419 1 1225
mp 419 7284 7285
= 113 127
imp 7287 89
all 7288
imp 7289 89
imp 853 186
imp 3321 7291
spec 6348 17 6349
spec 7292 112 7293
+ 193 5
= 7295 17
spec 730 5 1225
+ 6 17
= 7298 1
+ 51 13
+ 168 5
= 1 7301
= 7301 1
+ 51 17
+ 7304 5
= 7305 1
+ 51 18
= 7307 415
refl 6201
law 7309
subst 7308 8 13 4922 7310
+ 7304 1
+ 51 25
= 7312 7313
spec 6757 5 6758
spec 7314 1 7315
subst 7306 6201 7300 7311 7316
= 7301 13
= 168 1
+ 5 51
spec 4011 51 4012
+ 17 51
= 1 7322
= 7322 1
+ 5 0
s 7325
+ 17 0
s 7327
= 7328 193
add0 5
law 7330
refl 7326
law 7332
subst 7329 7325 5 7331 7333
addS 5 0
law 7335
subst 7324 7326 6 7334 7336
refl 7320
law 7338
subst 7323 7320 6 7337 7339
subst 7319 7320 4872 7321 7340
refl 7
law 7342
subst 7318 6 4872 7341 7343
subst 7303 6755 7300 7317 7344
subst 7302 7 7300 7345 7343
+ 415 5
spec 6757 1 6758
spec 6756 5 7348
= 7298 42
= 6 1
spec 15 1 1225
spec 14 51 7352
= 1 7320
= 7320 1
s 1410
= 7326 193
add0 1
law 7358
refl 7356
law 7360
subst 7357 1410 1 7359 7361
addS 1 0
law 7363
subst 7355 7356 193 7362 7364
refl 1428
law 7366
subst 7354 1428 193 7365 7367
subst 7351 1428 415 7353 7368
refl 7295
law 7370
subst 7350 193 415 7369 7371
subst 7299 7347 7300 7349 7372
subst 7299 7300 7 7346 7373
subst 7299 7 17 1225 7374
mp 7296 7297 7375
intro 7376
mp 732 7294 7377
mp 7290 7378 1225
mp 4033 7286 7379
* 3601 5
s 6623
= 7381 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
* 1958 1
* 1957 1957
* 1957 7391
s 7392
= 7390 7393
imp 7394 89
all 7395
= 415 1957
imp 7397 89
all 7398
imp 7399 89
spec 660 689 1225
= 415 231
imp 7402 89
all 7403
imp 7404 89
imp 597 7405
imp 4216 7406
spec 604 168 1225
spec 7407 225 7408
mp 4212 7409 4247
mp 3494 7410 1225
mp 7400 7401 7411
* 226 501
s 7413
* 7414 5
s 6608
= 7415 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
* 223 17
* 223 3600
* 7424 7425
+ 7426 5
* 3601 7427
= 7428 7382
imp 7429 89
all 7430
imp 7431 89
* 246 5
* 246 1957
* 7433 7434
+ 7435 1
spec 7421 7436 1225
* 1958 7436
* 2628 7435
s 7439
= 7438 7440
spec 7430 7435 1225
= 7428 1
* 1958 7435
+ 7444 7390
* 3601 7426
+ 7446 7381
= 7447 1
+ 7444 7393
* 3600 3600
* 3600 7450
s 7451
+ 7446 7452
= 7453 1
* 806 7435
s 7455
+ 7444 7456
* 2541 7426
s 7458
+ 7446 7459
= 7460 1
+ 1958 806
* 7462 7435
s 7463
+ 3601 2541
* 7465 7426
s 7466
* 1 7426
s 7468
= 7467 7469
= 1 2657
= 2657 1
+ 246 168
* 7473 362
s 7474
+ 223 246
* 7476 449
s 7477
= 7478 1
+ 1957 806
s 7480
= 1 7465
+ 3601 1
+ 3600 1
s 7484
= 7483 7485
spec 11 1957 1225
spec 7486 806 7487
refl 7462
law 7489
subst 7482 7462 7481 7488 7490
= 7478 193
* 7476 1
+ 234 251
= 7493 7494
+ 226 5
* 7496 1
* 226 1
+ 7498 59
= 7497 7499
all 7500
spec 80 246 1225
spec 7501 168 7502
spec 7495 362 7503
refl 7475
law 7505
subst 7492 7474 7480 7504 7506
subst 7479 7481 7462 7491 7507
* 1 449
s 7509
= 2657 7510
+ 246 17
s 7512
= 1 7476
addS 246 17
law 7515
refl 7473
law 7517
subst 7514 7473 7513 7516 7518
= 226 193
+ 223 112
= 1 7521
refl 7512
law 7523
subst 7522 7512 127 1225 7524
refl 223
law 7526
subst 7520 127 7512 7525 7527
subst 4884 7513 7473 7519 7528
refl 2628
law 7530
subst 7511 223 7473 7529 7531
subst 7472 7475 7462 7508 7532
subst 7471 2628 7462 7533 7531
refl 7464
law 7535
subst 7470 7462 2628 7534 7536
+ 7444 7455
s 7538
+ 7446 7458
s 7540
= 7541 193
= 1 7466
* 7465 1
* 3601 1
* 2541 1
+ 7545 7546
= 7544 7547
+ 7414 5
* 7549 1
* 7414 1
+ 7551 59
= 7550 7552
all 7553
spec 80 1958 1225
spec 7554 806 7555
spec 7548 7435 7556
refl 7463
law 7558
subst 7543 7463 7538 7557 7559
refl 7539
law 7561
subst 7542 7538 7463 7560 7562
addS 7444 7455
law 7564
subst 7461 7539 7464 7563 7565
subst 7461 7464 7440 7537 7566
+ 7446 193
= 7453 7568
= 1 7458
= 7458 1
* 168 7433
* 362 7434
* 7572 7573
* 449 7425
* 1 7575
= 7576 7451
* 246 7424
= 1 7578
= 7578 1
* 168 5
* 246 7581
* 246 17
* 223 7583
= 7584 234
refl 7582
law 7586
subst 7585 7581 362 1225 7587
+ 7080 1348
+ 5369 7589
+ 5 7590
= 1 7584
= 7584 1
+ 5 5369
* 5511 7594
* 4853 5352
= 7596 1
+ 7594 7589
+ 5352 1
+ 17 6774
= 7599 7600
spec 4609 5369 4610
spec 7601 7589 7602
* 51 7594
* 112 7594
+ 7604 7605
* 51 5352
* 127 5352
+ 7607 7608
= 7609 1
+ 7594 7605
+ 5352 7608
= 7612 7599
= 7608 1
+ 1348 7080
+ 1 1640
= 6742 7616
spec 15 1348 1225
spec 7617 7080 7618
* 112 5369
+ 148 7620
* 127 5347
+ 146 7622
= 7623 1
+ 1348 7620
+ 1640 7622
= 7626 6742
= 7622 1
* 5 662
* 17 5341
= 7630 70
refl 7629
law 7632
subst 7631 662 5347 5765 7633
* 1348 17
* 1640 1
* 17 5218
= 7636 7637
spec 6810 112 6811
spec 7638 17 7639
* 148 17
* 146 112
= 7642 548
refl 7641
law 7644
subst 7643 148 1348 6099 7645
= 1 7642
* 146 1
* 127 70
= 7648 7649
spec 6074 5 6075
spec 7650 17 7651
subst 7647 7641 7620 7652 7645
subst 7628 7641 7635 7646 7653
subst 7628 7635 7629 7640 7654
subst 7628 7629 7080 7634 7655
refl 7625
law 7657
subst 7627 7620 7080 7656 7658
+ 1 7622
= 7623 7660
refl 7621
law 7662
subst 7661 148 1348 6099 7663
subst 7624 7625 7615 7659 7664
* 127 25
+ 146 5218
= 7666 7667
* 225 8
+ 5220 4869
= 7669 7670
all 7671
spec 74 112 1225
spec 7672 5 7673
spec 7668 5369 7674
subst 7614 7621 7615 7665 7675
subst 7614 7615 7589 7619 7676
refl 7611
law 7678
subst 7613 7605 7589 7677 7679
+ 1 7608
= 7609 7681
= 7607 1
* 51 5369
+ 343 7684
+ 1851 6145
= 7686 1
+ 5 7684
+ 17 6145
= 7689 25
spec 56 5369 1225
refl 7688
law 7692
subst 7690 7684 5369 7691 7693
+ 1 6145
= 7686 7695
refl 7685
law 7697
subst 7696 343 5 6159 7698
subst 7687 7688 7594 7694 7699
spec 6166 5369 6172
subst 7683 7685 7594 7700 7701
refl 7606
law 7703
subst 7682 7604 7594 7702 7704
subst 7610 7611 7598 7680 7705
spec 6267 7594 6268
subst 7597 7606 7598 7706 7707
subst 7597 7598 7591 7603 7708
* 5511 7581
* 4853 7583
= 7711 6265
= 7583 1
* 7304 5
* 5511 17
= 7715 1
+ 343 69
+ 1851 662
= 7718 1
+ 5 69
+ 17 662
= 7721 25
refl 7720
law 7723
subst 7722 69 5369 6981 7724
= 7718 7105
refl 7717
law 7727
subst 7726 343 5 6159 7728
subst 7719 7720 7594 7725 7729
= 6246 6249
spec 4876 17 4877
spec 7731 5 7732
subst 7716 7717 7594 7730 7733
= 7583 6710
= 246 1
spec 3124 51 3125
= 1 5719
= 5719 1
= 5724 193
add0 17
law 7741
refl 7328
law 7743
subst 7740 7327 17 7742 7744
addS 17 0
law 7746
subst 7739 7328 168 7745 7747
refl 7322
law 7749
subst 7738 7322 168 7748 7750
subst 7736 7322 7304 7737 7751
refl 7581
law 7753
subst 7735 168 7304 7752 7754
subst 7713 7714 7594 7734 7755
refl 7710
law 7757
subst 7712 7581 7594 7756 7758
* 1 7583
= 7584 7760
subst 7761 246 5511 5737 7587
subst 7593 7710 7595 7759 7762
subst 7593 7595 7591 7709 7763
subst 7592 7582 7591 7764 7587
+ 5 1348
* 7304 7766
+ 17 1640
* 5511 7768
= 7769 1
+ 5369 7080
+ 7766 7771
+ 5347 7179
+ 7768 7773
= 7774 1
+ 1348 7771
+ 5 7776
+ 1640 7773
+ 17 7778
= 7779 25
= 7778 1
+ 5369 7615
+ 1640 7179
+ 5347 7783
= 7784 6774
refl 7782
law 7786
subst 7785 7615 7589 7619 7787
+ 1640 6774
+ 5347 6742
= 7789 7790
+ 989 8
+ 989 1
+ 5 7793
= 7792 7794
all 7795
spec 34 1348 1225
spec 7796 5369 7797
spec 7791 7080 7798
subst 7781 7782 7590 7788 7799
refl 7777
law 7801
subst 7780 7776 7590 7800 7802
+ 7768 1
+ 17 6742
= 7804 7805
spec 4609 1348 4610
spec 7806 7771 7807
subst 7775 7777 7591 7803 7808
* 51 7766
* 17 7766
+ 7810 7811
* 51 7768
* 112 7768
+ 7813 7814
= 7815 1
+ 7766 7811
+ 7768 7814
= 7818 7804
= 7814 1
+ 69 7215
* 112 1640
+ 662 7822
= 7823 1
+ 5369 7215
+ 5347 7822
= 7826 6774
= 7822 1
* 5369 112
spec 6848 112 6849
* 662 127
= 7831 5210
refl 7225
law 7833
subst 7832 69 5369 6981 7834
= 1 7831
spec 7123 112 7124
subst 7836 7225 7215 7837 7834
subst 7828 7225 7829 7835 7838
subst 7828 7829 7080 7830 7839
refl 7825
law 7841
subst 7827 7215 7080 7840 7842
+ 1 7822
= 7823 7844
refl 7821
law 7846
subst 7845 69 5369 6981 7847
subst 7824 7825 7771 7843 7848
* 112 25
+ 662 606
= 7850 7851
spec 5570 5 5571
spec 7852 1348 7853
subst 7820 7821 7771 7849 7854
refl 7817
law 7856
subst 7819 7811 7771 7855 7857
+ 1 7814
= 7815 7859
= 7813 1
+ 343 6884
* 51 1640
+ 1851 7863
= 7864 1
+ 5 6884
+ 17 7863
= 7867 25
spec 56 1348 1225
refl 7866
law 7870
subst 7868 6884 1348 7869 7871
+ 1 7863
= 7864 7873
refl 7862
law 7875
subst 7874 343 5 6159 7876
subst 7865 7866 7766 7872 7877
spec 6166 1348 6172
subst 7861 7862 7766 7878 7879
refl 7812
law 7881
subst 7860 7810 7766 7880 7882
subst 7816 7817 7772 7858 7883
spec 7731 7766 7732
subst 7770 7812 7772 7884 7885
subst 7770 7772 7591 7809 7886
* 7304 7433
* 5511 7424
= 7889 6246
= 7424 1
* 5511 5
* 4853 17
= 7893 1
+ 343 148
+ 1851 146
= 7896 1
+ 5 148
+ 17 146
= 7899 25
refl 7898
law 7901
subst 7900 148 1348 6099 7902
+ 1 146
= 7896 7904
refl 7895
law 7906
subst 7905 343 5 6159 7907
subst 7897 7898 7766 7903 7908
spec 6267 5 6268
subst 7894 7895 7766 7909 7910
= 7424 6710
refl 7433
law 7913
subst 7912 246 5511 5737 7914
subst 7891 7892 7766 7911 7915
refl 7888
law 7917
subst 7890 7433 7766 7916 7918
* 1 7424
= 7578 7920
refl 7572
law 7922
subst 7921 168 7304 7752 7923
subst 7580 7888 7767 7919 7924
subst 7580 7767 7591 7887 7925
subst 7580 7591 7582 7765 7926
subst 7580 7582 1957 7588 7927
subst 7579 7572 1957 7928 7923
* 3600 1
= 7930 7451
= 1 7575
= 7575 1
* 362 246
* 7934 1957
* 449 223
* 7936 3600
* 1 3600
= 7937 7938
* 449 1
= 7940 7509
spec 66 362 1225
spec 7941 246 7942
refl 7935
law 7944
subst 7939 7934 1957 7943 7945
= 1 7937
* 7936 1
* 449 234
= 7948 7949
* 501 5
* 7951 1
* 501 59
= 7952 7953
all 7954
spec 86 362 1225
spec 7955 246 7956
spec 7950 1957 7957
subst 7947 7935 7573 7958 7945
subst 7933 7935 7391 7946 7959
refl 7573
law 7961
subst 7932 7573 7391 7960 7962
refl 7392
law 7964
subst 7931 7391 7573 7963 7965
subst 7577 1957 7572 7929 7966
* 7424 1
* 2541 7968
* 7578 7940
= 7969 7970
* 2587 59
* 501 1
* 231 7973
= 7972 7974
all 7975
* 226 17
* 7977 59
* 521 70
= 7978 7979
all 7980
all 7981
spec 668 168 1225
spec 7982 362 7983
spec 7976 7433 7984
spec 7971 7434 7985
subst 7571 7574 7392 7967 7986
refl 7455
law 7988
subst 7570 7455 7392 7987 7989
refl 7449
law 7991
subst 7569 7392 7455 7990 7992
subst 7454 7457 7440 7567 7993
+ 7446 1
= 7447 7995
refl 7445
law 7997
subst 7996 7390 7393 1225 7998
subst 7448 7449 7440 7994 7999
+ 7426 1
* 3601 8001
+ 7446 7545
= 8002 8003
* 7414 8
+ 7415 7551
= 8005 8006
all 8007
spec 74 1958 1225
spec 8008 7435 8009
spec 8004 1 8010
subst 7443 7445 7440 8000 8011
mp 7441 7442 8012
intro 8013
mp 7432 7437 8014
intro 8015
mp 7423 1225 8016
intro 8017
gen 8018
mp 7396 7412 8019
intro 8020
dne 8021
mp 7389 1225 8022
intro 8023
gen 8024
mp 7283 7380 8025
intro 8026
dne 8027
mp 7280 1225 8028
intro 8029
gen 8030
mp 218 1225 8031
intro 8032
dne 8033
intro 8034
intro 8035
intro 8036
intro 8037
gen 8038
gen 8039
gen 8040
gen 8041
mp 710 7270 8042
intro 8043
* 5341 69
= 8045 1
* 112 83
* 112 69
* 127 8048
= 8049 1
* 112 5672
* 146 148
= 1 8052
spec 7650 70 7651
refl 664
law 8055
subst 8053 664 8051 8054 8056
= 8049 5218
= 8048 1
* 17 148
= 1 8060
= 8060 1
= 8060 70
refl 5672
law 8064
subst 8063 70 6710 6834 8065
subst 8062 7213 7076 7234 8066
subst 8061 5672 7076 8067 8065
* 17 64
= 7620 1
* 1 69
= 7629 59
refl 8071
law 8073
subst 8072 69 5369 6981 8074
* 6710 5
spec 6826 5 6827
* 70 5
= 7641 6710
refl 8078
law 8080
subst 8079 70 6710 6834 8081
= 1 7641
spec 6809 5 6839
subst 8083 8078 8069 8084 8081
subst 8070 8078 8076 8082 8085
subst 8070 8076 8071 8077 8086
subst 8070 8071 7076 8075 8087
= 8048 606
refl 83
law 8090
subst 8089 59 64 6802 8091
subst 8059 8069 7076 8088 8092
subst 8059 7076 5672 8068 8093
refl 8047
law 8095
subst 8058 83 5672 8094 8096
subst 8050 8051 664 8057 8097
spec 6073 59 6076
subst 8046 8047 664 8098 8099
gen 8100
gen 8101
gen 8102
gen 8103
mp 669 8044 8104
intro 8105
spec 651 1 1225
mp 597 8107 1225
* 168 1
* 17 6707
s 8110
= 8109 8111
imp 8112 89
all 8113
imp 8114 89
s 59
* 6 8116
= 8117 655
spec 8113 8116 1225
s 64
* 193 8120
* 1 1
* 1 8122
s 8123
= 8121 8124
subst 2228 5 193 1225 2230
* 6 5
s 8127
* 2212 8128
= 8129 1
+ 8122 8123
+ 8122 8131
+ 8122 8132
+ 1 8133
+ 1 8134
+ 1 8135
+ 51 8136
+ 51 8137
* 193 193
* 193 8139
s 8140
* 6 6
* 6 8142
s 8143
= 1 8144
= 8144 1
+ 8137 51
+ 653 654
+ 653 8148
+ 653 8149
+ 5 8150
+ 5 8151
+ 5 8152
+ 51 8153
+ 8154 51
= 8155 1
+ 8136 51
+ 51 8157
+ 8153 51
+ 51 8159
= 8160 415
= 8159 1
+ 51 8135
+ 1 8163
spec 6202 8135 6204
+ 8135 51
+ 1 8166
+ 8152 51
+ 5 8168
= 8169 8
= 8168 1
+ 51 8134
+ 1 8172
spec 6202 8134 6204
+ 8134 51
+ 1 8175
+ 8151 51
+ 5 8177
= 8178 8
= 8177 1
+ 51 8133
+ 1 8181
spec 6202 8133 6204
+ 8133 51
+ 1 8184
+ 8150 51
+ 5 8186
= 8187 8
= 8186 1
+ 51 8132
+ 8122 8190
+ 653 415
+ 653 1
+ 51 8193
= 8192 8194
+ 6707 8
+ 6707 1
+ 5 8197
= 8196 8198
all 8199
spec 34 8122 1225
spec 8200 51 8201
spec 8195 8132 8202
+ 8132 51
+ 8122 8204
+ 8149 51
+ 653 8206
= 8207 8193
= 8206 1
+ 51 8131
+ 8122 8210
spec 8195 8131 8202
+ 8131 51
+ 8122 8213
+ 8148 51
+ 653 8215
= 8216 8193
= 8215 1
+ 51 8123
+ 8122 8219
spec 8195 8123 8202
+ 8123 51
+ 8122 8222
+ 654 51
+ 653 8224
= 8225 8193
+ 654 1
+ 1 654
= 8227 8228
spec 15 8123 1225
spec 8229 51 8230
refl 8223
law 8232
subst 8226 8222 8219 8231 8233
+ 8148 1
+ 653 8227
= 8235 8236
+ 6707 5
+ 8238 1
= 8239 8196
all 8240
spec 23 8122 1225
spec 8241 8123 8242
spec 8237 51 8243
subst 8218 8223 8220 8234 8244
subst 8218 8220 8210 8221 8245
refl 8214
law 8247
subst 8217 8213 8210 8246 8248
+ 8149 1
+ 653 8235
= 8250 8251
spec 8241 8131 8242
spec 8252 51 8253
subst 8209 8214 8211 8249 8254
subst 8209 8211 8190 8212 8255
refl 8205
law 8257
subst 8208 8204 8190 8256 8258
+ 8150 1
+ 653 8250
= 8260 8261
spec 8241 8132 8242
spec 8262 51 8263
subst 8189 8205 8191 8259 8264
subst 8189 8191 8181 8203 8265
refl 8185
law 8267
subst 8188 8184 8181 8266 8268
+ 8151 1
+ 5 8260
= 8270 8271
spec 22 8133 4652
spec 8272 51 8273
subst 8180 8185 8182 8269 8274
subst 8180 8182 8172 8183 8275
refl 8176
law 8277
subst 8179 8175 8172 8276 8278
+ 8152 1
+ 5 8270
= 8280 8281
spec 22 8134 4652
spec 8282 51 8283
subst 8171 8176 8173 8279 8284
subst 8171 8173 8163 8174 8285
refl 8167
law 8287
subst 8170 8166 8163 8286 8288
+ 8153 1
+ 5 8280
= 8290 8291
spec 22 8135 4652
spec 8292 51 8293
subst 8162 8167 8164 8289 8294
subst 8162 8164 8137 8165 8295
refl 8158
law 8297
subst 8161 8157 8137 8296 8298
+ 8154 1
+ 51 8290
= 8300 8301
spec 6757 8136 6758
spec 8302 51 8303
subst 8156 8158 8138 8299 8304
s 8137
= 1 8155
+ 8137 0
s 8308
+ 8154 0
s 8310
= 8311 193
add0 8137
law 8313
refl 8309
law 8315
subst 8312 8308 8137 8314 8316
addS 8137 0
law 8318
subst 8156 8309 8306 8317 8319
refl 8147
law 8321
subst 8307 8147 8306 8320 8322
= 8144 193
= 8143 1
+ 1 8122
+ 1 8326
+ 51 8327
* 415 8328
+ 5 653
+ 5 8330
+ 51 8331
* 4872 8332
= 8333 1
+ 1 8132
+ 8328 8335
+ 5 8149
+ 8332 8337
= 8338 1
+ 8327 8335
+ 51 8340
+ 8331 8337
+ 51 8342
= 8343 415
= 8342 1
+ 8326 8335
+ 1 8346
+ 8330 8337
+ 5 8348
= 8349 8
= 8348 1
+ 8122 8335
+ 1 8352
+ 653 8337
+ 5 8354
= 8355 8
+ 653 8
+ 5 8193
= 8357 8358
spec 8200 1 8201
spec 8359 8132 8360
refl 8353
law 8362
subst 8356 8352 8134 8361 8363
+ 8330 1
= 8365 8358
spec 22 8122 4652
spec 8366 8335 8367
subst 8351 8353 8135 8364 8368
refl 8347
law 8370
subst 8350 8346 8135 8369 8371
+ 8331 1
+ 5 8365
= 8373 8374
spec 22 8326 4652
spec 8375 8335 8376
subst 8345 8347 8136 8372 8377
refl 8341
law 8379
subst 8344 8340 8136 8378 8380
+ 8332 1
+ 51 8373
= 8382 8383
spec 6757 8327 6758
spec 8384 8335 8385
subst 8339 8341 8137 8381 8386
* 51 8328
* 1 8328
+ 8388 8389
* 51 8332
* 5 8332
+ 8391 8392
= 8393 1
+ 8328 8389
+ 8332 8392
= 8396 8382
= 8392 1
* 1 8327
+ 52 8399
* 5 8331
+ 4704 8401
= 8402 1
+ 1 8399
+ 5 8401
= 8405 8
= 8401 1
* 1 8326
+ 8122 8408
* 5 8330
+ 653 8410
= 8411 8193
* 5 8
+ 653 59
= 8413 8414
spec 73 1 4758
spec 8415 8122 8416
refl 8409
law 8418
subst 8412 8408 8131 8417 8419
spec 8415 8326 8416
subst 8407 8409 8132 8420 8421
refl 8404
law 8423
subst 8406 8399 8132 8422 8424
+ 1 8401
= 8402 8426
refl 8400
law 8428
subst 8427 52 1 4766 8429
subst 8403 8404 8335 8425 8430
spec 4773 8327 4774
subst 8398 8400 8335 8431 8432
refl 8395
law 8434
subst 8397 8389 8335 8433 8435
+ 1 8392
= 8393 8437
= 8391 1
* 51 8327
+ 1318 8440
* 51 8331
+ 1318 8442
= 8443 1
+ 51 8440
+ 51 8442
= 8446 415
= 8442 1
* 51 8326
+ 55 8449
* 51 8330
+ 343 8451
= 8452 1
+ 1 8449
+ 5 8451
= 8455 8
= 8451 1
* 51 8122
+ 55 8458
* 51 653
+ 343 8460
= 8461 1
+ 1 8458
+ 5 8460
= 8464 8
spec 56 8122 1225
refl 8463
law 8467
subst 8465 8458 8122 8466 8468
+ 1 8460
= 8461 8470
refl 8459
law 8472
subst 8471 55 1 1237 8473
subst 8462 8463 8326 8469 8474
spec 6170 1 6171
spec 6169 8122 8476
subst 8457 8459 8326 8475 8477
refl 8454
law 8479
subst 8456 8449 8326 8478 8480
+ 1 8451
= 8452 8482
refl 8450
law 8484
subst 8483 55 1 1237 8485
subst 8453 8454 8327 8481 8486
spec 6169 8326 8476
subst 8448 8450 8327 8487 8488
refl 8445
law 8490
subst 8447 8440 8327 8489 8491
+ 1 8442
= 8443 8493
refl 8441
law 8495
subst 8494 1318 51 1401 8496
subst 8444 8445 8328 8492 8497
spec 6902 8327 6903
subst 8439 8441 8328 8498 8499
refl 8390
law 8501
subst 8438 8388 8328 8500 8502
subst 8394 8395 8336 8436 8503
spec 4876 1 4877
spec 4875 8328 8505
subst 8334 8390 8336 8504 8506
subst 8334 8336 8137 8387 8507
* 415 8139
* 4872 8142
= 8510 4873
= 8142 1
* 415 415
* 4872 4872
= 8514 1
+ 415 8326
spec 6756 8326 7348
* 1 415
+ 6900 8518
* 51 4872
* 5 4872
+ 8520 8521
= 8522 1
+ 415 8518
+ 4872 8521
= 8525 6755
= 8521 1
+ 52 8122
+ 4704 653
+ 1 653
= 8529 8530
refl 8528
law 8532
subst 8531 52 1 4766 8533
spec 4773 1 4774
subst 8527 8528 8326 8534 8535
refl 8524
law 8537
subst 8526 8518 8326 8536 8538
+ 1 8521
= 8522 8540
= 8520 1
+ 1318 343
= 8543 1
+ 51 55
+ 51 343
= 8546 415
refl 8545
law 8548
subst 8547 55 1 1237 8549
+ 1 343
= 8543 8551
refl 6901
law 8553
subst 8552 1318 51 1401 8554
subst 8544 8545 415 8550 8555
spec 6902 1 6903
subst 8542 6901 415 8556 8557
refl 8519
law 8559
subst 8541 6900 415 8558 8560
subst 8523 8524 8516 8539 8561
spec 4875 415 8505
subst 8515 8519 8516 8562 8563
subst 8515 8516 8328 8517 8564
* 415 193
* 4872 6
= 8567 4873
refl 8566
law 8569
subst 8568 193 415 7369 8570
* 1 6
= 8142 8572
refl 8139
law 8574
subst 8573 193 415 7369 8575
subst 8512 8566 8513 8571 8576
subst 8512 8513 8328 8565 8577
refl 8509
law 8579
subst 8511 8139 8328 8578 8580
* 1 8142
= 8143 8582
refl 8140
law 8584
subst 8583 193 415 7369 8585
subst 8325 8509 8329 8581 8586
subst 8325 8329 8137 8508 8587
refl 8141
law 8589
subst 8324 8140 8137 8588 8590
subst 8146 8306 8147 8323 8591
subst 8146 8147 8138 8305 8592
subst 8145 8141 8138 8593 8590
+ 51 415
+ 51 8326
* 8595 8596
+ 51 4872
+ 51 8330
* 8598 8599
= 8600 1
+ 1 8335
+ 51 8602
+ 8596 8603
+ 5 8337
+ 51 8605
+ 8599 8606
= 8607 1
+ 8326 8603
+ 51 8609
+ 8330 8606
+ 51 8611
= 8612 415
= 8611 1
+ 8122 8603
+ 1 8615
+ 653 8606
+ 5 8617
= 8618 8
= 8617 1
+ 8122 8602
+ 51 8621
+ 653 8605
+ 51 8623
= 8624 415
= 8623 1
spec 8359 8335 8360
subst 8626 8353 8135 8364 8627
refl 8622
law 8629
subst 8625 8621 8135 8628 8630
spec 8195 8602 8202
subst 8620 8622 8163 8631 8632
refl 8616
law 8634
subst 8619 8615 8163 8633 8635
spec 8366 8603 8367
subst 8614 8616 8164 8636 8637
subst 8614 8164 8137 8165 8638
refl 8610
law 8640
subst 8613 8609 8137 8639 8641
+ 8599 1
+ 51 8365
= 8643 8644
spec 6757 8326 6758
spec 8645 8603 8646
subst 8608 8610 8138 8642 8647
* 51 8596
* 415 8596
+ 8649 8650
* 51 8599
* 4872 8599
+ 8652 8653
= 8654 1
+ 8596 8650
+ 8599 8653
= 8657 8643
= 8653 1
+ 1 8131
+ 8596 8660
+ 5 8148
+ 8599 8662
= 8663 1
+ 8326 8660
+ 51 8665
+ 8330 8662
+ 51 8667
= 8668 415
= 8667 1
+ 8122 8660
+ 1 8671
+ 653 8662
+ 5 8673
= 8674 8
spec 8359 8131 8360
refl 8672
law 8677
subst 8675 8671 8335 8676 8678
spec 8366 8660 8367
subst 8670 8672 8602 8679 8680
refl 8666
law 8682
subst 8669 8665 8602 8681 8683
spec 8645 8660 8646
subst 8664 8666 8603 8684 8685
* 1 8596
+ 8649 8687
* 5 8599
+ 8652 8689
= 8690 1
+ 8596 8687
+ 8599 8689
= 8693 8643
= 8689 1
+ 52 8408
+ 4704 8410
= 8697 1
+ 1 8408
+ 5 8410
= 8700 8
refl 8699
law 8702
subst 8701 8408 8131 8417 8703
+ 1 8410
= 8697 8705
refl 8696
law 8707
subst 8706 52 1 4766 8708
subst 8698 8699 8660 8704 8709
spec 4773 8326 4774
subst 8695 8696 8660 8710 8711
refl 8692
law 8713
subst 8694 8687 8660 8712 8714
+ 1 8689
= 8690 8716
= 8652 1
+ 1318 8449
+ 1318 8451
= 8720 1
+ 51 8449
+ 51 8451
= 8723 415
refl 8722
law 8725
subst 8724 8449 8326 8478 8726
= 8720 8482
refl 8719
law 8729
subst 8728 1318 51 1401 8730
subst 8721 8722 8596 8727 8731
spec 6902 8326 6903
subst 8718 8719 8596 8732 8733
refl 8688
law 8735
subst 8717 8649 8596 8734 8736
subst 8691 8692 8661 8715 8737
spec 4875 8596 8505
subst 8659 8688 8661 8738 8739
subst 8659 8661 8603 8686 8740
refl 8656
law 8742
subst 8658 8650 8603 8741 8743
+ 1 8653
= 8654 8745
refl 8651
law 8747
subst 8746 8649 8596 8734 8748
subst 8655 8656 8604 8744 8749
* 8598 1
+ 55 4873
= 8751 8752
spec 4876 415 4877
spec 8753 8596 8754
subst 8601 8651 8604 8750 8755
subst 8601 8604 8138 8648 8756
* 193 1
s 8758
* 8595 8759
* 8598 8128
= 8761 8751
= 8128 1
+ 8326 51
+ 8330 51
= 8765 1
+ 51 8122
+ 1 8767
spec 6202 8122 6204
+ 8122 51
+ 1 8770
+ 653 51
+ 5 8772
= 8773 8
= 8193 8530
spec 15 8122 1225
spec 8775 51 8776
refl 8771
law 8778
subst 8774 8770 8767 8777 8779
spec 8366 51 8367
subst 8766 8771 8768 8780 8781
subst 8766 8768 8596 8769 8782
s 8326
= 1 8765
+ 8326 0
s 8786
+ 8330 0
s 8788
= 8789 193
add0 8326
law 8791
refl 8787
law 8793
subst 8790 8786 8326 8792 8794
addS 8326 0
law 8796
subst 8766 8787 8784 8795 8797
refl 8764
law 8799
subst 8785 8764 8784 8798 8800
= 8128 193
= 8127 1
* 415 1
* 4872 5
= 8805 1
+ 55 8122
+ 343 653
= 8808 8530
refl 8807
law 8810
subst 8809 55 1 1237 8811
spec 4875 1 8505
subst 8806 8807 8326 8812 8813
= 8127 64
refl 8758
law 8816
subst 8815 193 415 7369 8817
subst 8803 8804 8326 8814 8818
refl 8759
law 8820
subst 8802 8758 8326 8819 8821
subst 8763 8784 8764 8801 8822
subst 8763 8764 8596 8783 8823
refl 8760
law 8825
subst 8762 8759 8596 8824 8826
* 1 8128
= 8129 8828
s 193
= 2212 1
+ 415 51
+ 4872 51
= 8833 1
+ 51 1428
+ 51 7320
= 8836 415
refl 8835
law 8838
subst 8837 1428 415 7353 8839
spec 6756 51 7348
subst 8834 8835 8595 8840 8841
s 415
= 1 8833
+ 415 0
s 8845
+ 4872 0
s 8847
= 8848 193
add0 415
law 8850
refl 8846
law 8852
subst 8849 8845 415 8851 8853
addS 415 0
law 8855
subst 8834 8846 8843 8854 8856
refl 8832
law 8858
subst 8844 8832 8843 8857 8859
= 2212 193
refl 8830
law 8862
subst 8861 193 415 7369 8863
subst 8831 8843 8832 8860 8864
subst 8831 8832 8595 8842 8865
* 8830 8759
refl 8867
law 8868
subst 8829 8830 8595 8866 8869
subst 8130 8760 8597 8827 8870
subst 8130 8597 8138 8757 8871
subst 8130 8138 8141 8594 8872
subst 8125 193 5 8126 8873
mp 8118 8119 8874
intro 8875
mp 8115 1225 8876
intro 8877
gen 8878
mp 196 8108 8879
intro 8880
dne 8881
intro 8882
gen 8883
mp 661 8106 8884
intro 8885
spec 198 1 1225
= 0 1
imp 8888 89
imp 597 8889
spec 189 0 1225
spec 8890 1 8891
mp 597 8892 1225
subst 6602 1 0 1225 6604
mp 8888 8893 8894
intro 8895
mp 192 8887 8896
intro 8897
gen 8898
mp 652 8886 8899
intro 8900
= 8 246
imp 8902 89
all 8903
imp 8904 89
imp 8905 636
imp 597 8906
all 8907
imp 8908 640
imp 8909 89
imp 8910 89
imp 597 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 648 8916
all 8917
= 8 0
imp 8919 89
all 8920
imp 8921 89
imp 8922 636
imp 597 8923
all 8924
imp 8925 200
imp 8926 89
imp 8927 89
imp 597 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
ind 648
= 59 168
imp 8935 89
all 8936
imp 8937 89
imp 8922 8938
imp 597 8939
all 8940
imp 102 89
imp 8941 8942
imp 8943 89
imp 8944 89
imp 419 8945
imp 8946 89
spec 8931 193 1225
mp 419 1225 7285
= 415 0
imp 8950 89
all 8951
imp 8952 89
spec 181 0 1225
imp 108 597
imp 593 8955
all 8956
spec 125 51 1225
spec 8957 1 8958
spec 8956 0 8959
mp 597 8960 1225
mp 8922 8961 1225
mp 8953 8954 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
mp 8941 1225 8968
mp 102 8969 3977
intro 8970
mp 8944 8949 8971
intro 8972
mp 8947 8948 8973
intro 8974
mp 8933 8934 8975
= 8 223
imp 8977 89
all 8978
imp 8979 89
imp 8980 636
imp 597 8981
all 8982
imp 853 89
imp 8983 8984
imp 8985 89
imp 8986 89
imp 597 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 5 168
= 415 8993
imp 8994 89
all 8995
imp 8996 89
* 17 246
= 59 8998
imp 8999 89
all 9000
imp 9001 89
imp 8905 9002
imp 597 9003
all 9004
= 113 8993
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9005 9010
imp 9011 89
imp 9012 89
imp 8997 9013
imp 9014 89
spec 8990 8572 1225
= 415 168
imp 9017 89
all 9018
imp 9019 89
spec 604 1 1225
spec 603 6 9021
mp 597 9022 1225
spec 419 5 1225
mp 9020 9023 9024
mp 8997 1225 9025
= 1 168
imp 9027 89
= 70 112
imp 9029 89
all 9030
imp 9031 89
= 70 148
imp 9033 89
all 9034
imp 9035 89
imp 9032 9036
spec 617 1 1225
spec 616 5 9038
spec 9037 168 9039
imp 677 725
imp 597 9041
spec 9042 1 1225
mp 597 9043 1225
spec 619 17 6586
spec 209 168 6584
mp 8905 9046 1225
mp 9028 9047 1225
mp 263 9045 9048
mp 632 9044 9049
mp 636 9040 9050
mp 9002 1225 9051
intro 9052
= 64 8993
spec 9000 5 1225
= 6710 8998
subst 6602 1 168 1225 6604
* 1 246
= 251 9058
spec 66 168 1225
spec 9059 5 9060
subst 9056 168 1 9057 9061
mp 9054 9055 9062
intro 9063
mp 9002 1225 9064
intro 9065
mp 9028 9053 9066
intro 9067
dne 9068
intro 9069
intro 9070
gen 9071
mp 9005 1225 9072
= 8 8993
imp 9074 89
all 9075
imp 9076 89
spec 3116 1 3117
spec 4157 8572 9078
mp 121 9079 1225
spec 627 1 1225
spec 626 6 9081
mp 9020 9082 9024
mp 9077 9080 9083
mp 9009 9073 9084
intro 9085
mp 9012 9026 9086
intro 9087
mp 9015 9016 9088
intro 9089
intro 9090
mp 121 1225 1225
intro 9092
intro 9093
mp 641 1225 9094
intro 9095
dne 9096
mp 121 9091 9097
intro 9098
mp 639 1225 1225
intro 9100
intro 9101
mp 641 1225 9102
intro 9103
dne 9104
mp 639 9099 9105
intro 9106
mp 642 1225 1225
intro 9108
intro 9109
mp 644 1225 9110
intro 9111
dne 9112
mp 642 9107 9113
intro 9114
mp 644 1225 3299
intro 9116
dne 9117
mp 597 9115 9118
intro 9119
mp 645 9120 1225
mp 8992 1225 9121
intro 9122
gen 9123
mp 647 1225 9124
intro 9125
dne 9126
intro 9127
gen 9128
mp 8918 8976 9129
gen 9130
mp 650 8901 9131
intro 9132
+ 4707 1
= 9134 69
imp 9135 89
all 9136
imp 9137 89
= 25 4707
imp 9139 89
all 9140
imp 9141 89
= 113 5556
imp 9143 89
all 9144
imp 9145 89
+ 5556 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
imp 9151 121
imp 9146 9152
spec 4158 4704 4159
spec 9153 59 9154
= 5 4704
imp 2190 121
spec 110 5 1225
spec 9157 4704 9158
= 1 4707
refl 4704
law 9161
subst 9160 4704 5 4730 9162
mp 9156 9159 9163
mp 9142 9155 9164
= 9147 148
imp 9166 89
all 9167
imp 9168 89
imp 597 9169
imp 6393 9170
= 147 5567
imp 9172 89
all 9173
imp 9174 89
imp 108 9175
imp 4208 9176
all 9177
= 2831 112
imp 9179 89
all 9180
imp 9181 89
* 225 17
+ 9183 1
= 9184 148
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 9182 9189
all 9190
all 9191
spec 157 5 1225
spec 9192 5 9193
spec 9178 51 9194
spec 9171 1 9195
mp 3334 9196 3336
mp 597 9197 1225
mp 9138 9165 9198
intro 9199
gen 9200
gen 9201
mp 628 9133 9202
intro 9203
+ 7322 1
= 9205 7320
imp 9206 89
all 9207
imp 9208 89
= 5435 18
imp 9210 89
all 9211
imp 9212 89
imp 9213 4155
all 9214
spec 166 5 1225
spec 9215 1 9216
spec 164 51 9217
= 169 7320
imp 9219 89
all 9220
imp 9221 89
= 9205 168
imp 9223 89
all 9224
imp 9225 89
+ 5719 1
= 9227 246
imp 9228 89
all 9229
imp 9230 89
= 9227 5
imp 9232 89
all 9233
imp 9234 89
imp 1464 9235
imp 9231 9236
+ 4885 1
= 9238 17
imp 9239 89
all 9240
imp 9241 89
= 9238 5
imp 9243 89
all 9244
imp 9245 89
imp 108 9246
imp 9242 9247
all 9248
spec 125 7320 1225
spec 9249 6 9250
spec 9237 1428 9251
= 7320 6
imp 7324 9235
spec 110 7320 1225
spec 9254 6 9255
refl 6
law 9257
subst 9027 6 4872 7341 9258
subst 7324 4872 6 9259 7321
mp 9253 9256 9260
mp 9226 9252 9261
= 7 7320
imp 9263 89
all 9264
imp 9265 89
= 386 168
imp 9267 89
all 9268
imp 9269 89
imp 186 1464
imp 9270 9271
spec 1477 193 1478
spec 9272 1428 9273
mp 173 9274 1225
= 193 1428
imp 7351 186
spec 110 193 1225
spec 9277 1428 9278
subst 7354 1428 415 7353 7367
subst 7351 415 1428 9280 7369
mp 9276 9279 9281
mp 9266 9275 9282
mp 9222 9262 9283
mp 9209 9218 9284
intro 9285
gen 9286
gen 9287
mp 621 9204 9288
intro 9289
= 5218 662
imp 9291 89
all 9292
imp 9293 89
* 112 64
= 9295 69
spec 9292 64 1225
* 127 5369
= 9298 1
* 606 5
* 5567 17
= 9301 6710
refl 9300
law 9303
subst 9302 606 17 1225 9304
= 1 9301
spec 6074 1 6075
spec 5602 5 9307
subst 9306 9300 9295 9308 9304
subst 9299 9300 69 9305 9309
mp 9296 9297 9310
intro 9311
mp 9294 1225 9312
intro 9313
gen 9314
mp 609 1225 9315
intro 9316
dne 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 618 9290 9322
intro 9323
+ 1318 1
= 9325 69
imp 9326 89
all 9327
imp 9328 89
= 415 1318
imp 9330 89
all 9331
imp 9332 89
= 9325 5
imp 9334 89
all 9335
imp 9336 89
imp 9337 597
imp 9333 9338
spec 8957 1318 8958
spec 9339 59 9340
= 51 1318
= 51 1
imp 9343 597
spec 110 51 1225
spec 9344 1318 9345
= 1 1318
refl 1318
law 9348
subst 9347 1318 51 1401 9349
mp 9342 9346 9350
mp 9333 9341 9351
= 9325 148
imp 9353 89
all 9354
imp 9355 89
imp 597 9356
imp 787 9357
= 4227 5567
imp 9359 89
all 9360
imp 9361 89
imp 108 9362
imp 673 9363
all 9364
spec 4242 5 4243
spec 9365 51 9366
spec 9358 1 9367
mp 593 9368 1225
mp 597 9369 1225
mp 9329 9352 9370
intro 9371
intro 9372
gen 9373
gen 9374
mp 605 9324 9375
intro 9376
= 224 1516
imp 9378 89
all 9379
imp 9380 89
+ 1521 127
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9389 89
imp 1510 9390
imp 9391 89
imp 9392 89
imp 357 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
= 386 1516
imp 9402 89
all 9403
imp 9404 89
+ 1521 112
= 17 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 9413 89
imp 1510 9414
imp 9415 89
imp 9416 89
imp 357 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 104
imp 9401 9426
all 9427
all 9428
imp 587 9429
all 9430
imp 361 465
all 9432
all 9433
= 224 344
imp 9435 89
all 9436
imp 9437 89
+ 349 127
= 17 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9438 9444
imp 9445 89
imp 9446 89
imp 9434 9447
imp 9448 89
imp 9449 89
imp 357 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9434 399
imp 9459 89
imp 9460 89
imp 357 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 104
imp 9458 9470
all 9471
all 9472
ind 587
imp 361 517
all 9475
all 9476
imp 9477 399
imp 9478 89
imp 9479 89
imp 357 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 411
spec 413 17 1225
spec 9489 1 9490
mp 9469 9491 1225
subst 6602 1 51 9492 6604
spec 9489 5 9490
mp 9458 9494 1225
subst 2190 51 1 9493 9495
intro 9496
intro 9497
gen 9498
gen 9499
mp 9473 9474 9500
imp 1879 1195
all 9502
all 9503
= 386 2936
imp 9505 89
all 9506
imp 9507 89
+ 2941 112
= 17 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
imp 9516 89
imp 9504 9517
imp 9518 89
imp 9519 89
imp 357 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
= 17 5210
imp 9529 89
imp 9528 9530
imp 9531 89
imp 9532 89
all 9533
= 386 1555
imp 9535 89
all 9536
imp 9537 89
+ 1560 112
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 1549 9547
imp 9548 89
imp 9549 89
imp 357 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 3151 1683
all 9559
all 9560
= 386 3134
imp 9562 89
all 9563
imp 9564 89
+ 3139 112
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 9561 9574
imp 9575 89
imp 9576 89
imp 357 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 5 4535
imp 9586 89
imp 9585 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9558 9592
imp 448 1683
all 9594
all 9595
imp 9596 485
imp 9597 89
imp 9598 89
imp 357 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 500 1735
all 9608
all 9609
imp 9610 536
imp 9611 89
imp 9612 89
imp 357 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
= 5 4882
imp 9622 89
imp 9621 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9607 9628
all 9629
spec 558 112 1225
spec 9630 17 9631
spec 9593 5 9632
mp 9401 9633 1225
= 17 4535
imp 9635 89
imp 9585 9636
imp 9637 89
imp 9638 89
all 9639
= 224 1555
imp 9641 89
all 9642
imp 9643 89
+ 1560 127
= 17 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9644 9650
imp 9651 89
imp 9652 89
imp 1549 9653
imp 9654 89
imp 9655 89
imp 357 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 1621 89
imp 1686 9665
imp 9666 89
imp 9667 89
imp 357 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 1989 1735
all 9677
all 9678
* 1542 5
s 9680
= 386 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 112
= 17 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
imp 9694 89
imp 9679 9695
imp 9696 89
imp 9697 89
imp 357 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 9623
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9676 9711
imp 448 1735
all 9713
all 9714
imp 9715 485
imp 9716 89
imp 9717 89
imp 357 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
* 5 2027
s 9727
+ 9728 1
= 9729 368
imp 9730 89
all 9731
imp 9732 89
+ 373 9727
= 127 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 292 9741
imp 500 9742
all 9743
all 9744
imp 9745 536
imp 9746 89
imp 9747 89
imp 357 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
= 5 7509
imp 9757 89
imp 9756 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9726 9763
all 9764
spec 558 127 1225
spec 9765 112 9766
spec 9712 5 9767
mp 9664 9768 1225
= 112 17
= 4554 1
mp 9635 1225 1225
intro 9772
intro 9773
mp 9637 1225 9774
intro 9775
dne 9776
subst 4522 17 4535 9777 4529
= 4554 4882
= 224 3134
imp 9780 89
all 9781
imp 9782 89
+ 3139 127
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 89
imp 9561 9792
imp 9793 89
imp 9794 89
imp 357 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
= 2934 9681
imp 9804 89
all 9805
imp 9806 89
+ 9686 225
= 17 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
imp 9679 9816
imp 9817 89
imp 9818 89
imp 357 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9706 2190
imp 9827 9828
= 169 1719
imp 9830 89
all 9831
imp 9832 89
imp 9833 9742
all 9834
all 9835
* 1622 5
s 9837
= 224 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 127
= 17 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
imp 9851 89
imp 9836 9852
imp 9853 89
imp 9854 89
imp 357 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
= 386 9838
imp 9864 89
all 9865
imp 9866 89
+ 9843 112
= 17 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9867 9873
imp 9874 89
imp 9875 89
imp 9836 9876
imp 9877 89
imp 9878 89
imp 357 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 104
imp 9863 9888
all 9889
spec 9890 5 1225
spec 9829 1 9891
= 112 1020
imp 9893 89
imp 9803 9894
mp 9803 1225 1225
intro 9896
intro 9897
mp 9895 1225 9898
intro 9899
dne 9900
mp 9803 9892 9901
mp 9585 1225 1225
intro 9903
intro 9904
mp 9637 1225 9905
intro 9906
dne 9907
mp 9585 9902 9908
refl 1020
law 9910
subst 9779 5 1 9909 9911
subst 9771 4535 17 9778 9912
mp 9893 1225 1225
intro 9914
intro 9915
mp 9895 1225 9916
intro 9917
dne 9918
subst 3807 1020 17 9913 9919
mp 9770 1225 9920
intro 9921
gen 9922
mp 9640 9769 9923
intro 9924
dne 9925
mp 37 1225 9926
intro 9927
gen 9928
mp 9534 9634 9929
intro 9930
dne 9931
intro 9932
intro 9933
gen 9934
gen 9935
intro 9936
gen 9937
mp 9431 9501 9938
gen 9939
mp 589 9377 9940
intro 9941
imp 9534 89
= 112 4535
imp 9944 89
imp 9585 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
s 7977
= 7 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 5
= 112 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9964 89
all 9965
imp 1783 89
all 9967
imp 9968 89
all 9969
spec 442 5 1225
spec 9970 1 9971
spec 440 112 9972
= 127 4882
imp 9974 89
imp 9706 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
spec 9978 1 1225
= 127 350
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 348 9986
imp 9987 89
= 362 285
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 283 9993
imp 9994 89
= 362 1187
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 1186 10000
imp 10001 89
imp 9995 10002
imp 1879 10003
all 10004
all 10005
= 169 2936
imp 10007 89
all 10008
imp 10009 89
+ 2941 17
= 127 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 10006 10019
imp 10020 89
imp 10021 89
imp 9988 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
spec 9583 17 1225
= 342 1852
imp 10029 89
all 10030
imp 10031 89
+ 1857 51
= 112 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10032 10038
imp 10039 89
* 366 127
s 10041
= 504 10042
imp 10043 89
all 10044
imp 10045 89
* 1 10042
+ 10047 502
= 225 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10046 10053
imp 10054 89
imp 963 10055
imp 500 10056
all 10057
all 10058
imp 10059 9965
imp 10060 89
imp 10061 89
imp 10040 10062
imp 10063 89
spec 10025 5 1225
mp 10040 1225 1225
= 386 1542
imp 10067 89
all 10068
imp 10069 89
* 1900 225
s 10071
= 1182 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 1180
= 362 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
imp 2626 10085
imp 10070 10086
* 366 362
s 10088
= 1670 10089
imp 10090 89
all 10091
imp 10092 89
* 1 10089
+ 10094 1668
= 449 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10093 10100
imp 10101 89
imp 820 10102
imp 1626 10103
all 10104
spec 10105 5 1225
spec 10087 1 10106
= 2858 1503
imp 10108 89
all 10109
imp 10110 89
imp 2878 1464
imp 3178 10112
spec 1477 362 1478
spec 10113 444 10114
mp 500 10115 1225
spec 102 362 1225
mp 10111 10116 10117
mp 1507 10107 10118
mp 963 10119 1225
intro 10120
intro 10121
gen 10122
gen 10123
mp 10059 1225 10124
mp 9964 10125 1225
intro 10126
mp 10061 10066 10127
intro 10128
mp 10064 10065 10129
intro 10130
mp 10027 10028 10131
intro 10132
mp 9585 1225 10133
* 1514 17
s 10135
= 365 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 363
= 112 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
= 224 10136
imp 10150 89
all 10151
imp 10152 89
+ 10141 127
= 112 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10153 10159
imp 10160 89
* 1553 112
s 10162
= 2934 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 225
= 127 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
= 7 10163
imp 10177 89
all 10178
imp 10179 89
+ 10168 5
= 127 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10180 10186
imp 10187 89
imp 10188 3807
imp 10176 10189
* 1606 127
s 10191
= 169 10192
imp 10193 89
all 10194
imp 10195 89
* 1 10192
+ 10197 17
= 225 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10196 10203
imp 10204 89
= 7 10192
imp 10206 89
all 10207
imp 10208 89
+ 10197 5
= 225 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 104
imp 10205 10218
all 10219
imp 2626 104
imp 2614 10221
all 10222
all 10223
= 449 314
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 312 10229
imp 10230 89
= 449 326
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 325 10236
imp 10237 89
imp 10238 104
imp 10231 10239
all 10240
all 10241
all 10242
spec 339 17 1225
spec 10243 5 10244
spec 10224 223 10245
spec 10220 112 10246
spec 10190 4535 10247
mp 10161 10248 1225
= 2934 226
imp 10250 89
all 10251
imp 10252 89
= 3132 444
imp 10254 89
all 10255
imp 10256 89
* 444 112
s 10258
= 7 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 5
= 127 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
= 452 10163
imp 10273 89
all 10274
imp 10275 89
+ 10168 450
= 127 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10276 10282
imp 10283 89
imp 10272 10284
imp 10257 10285
imp 1507 10056
all 10287
spec 10288 127 1225
spec 10286 1 10289
spec 92 223 1225
mp 10253 10290 10291
mp 9964 10292 1225
mp 10149 10249 10293
mp 9944 10134 10294
intro 10295
mp 9947 9981 10296
intro 10297
mp 9980 1225 10298
intro 10299
gen 10300
mp 9966 9973 10301
intro 10302
dne 10303
intro 10304
mp 484 1225 1225
intro 10306
intro 10307
mp 486 1225 10308
intro 10309
dne 10310
mp 484 10305 10311
intro 10312
mp 468 1225 1225
intro 10314
intro 10315
mp 486 1225 10316
intro 10317
dne 10318
mp 468 10313 10319
intro 10320
mp 487 1225 1225
intro 10322
intro 10323
mp 489 1225 10324
intro 10325
dne 10326
mp 487 10321 10327
intro 10328
mp 489 1225 2516
intro 10330
dne 10331
mp 357 10329 10332
intro 10333
mp 490 10334 1225
mp 9950 1225 10335
intro 10336
gen 10337
mp 492 1225 10338
intro 10339
dne 10340
mp 9943 1225 10341
intro 10342
gen 10343
mp 495 1225 10344
intro 10345
dne 10346
intro 10347
gen 10348
gen 10349
gen 10350
mp 559 9942 10351
intro 10352
imp 301 89
all 10354
+ 764 5
= 10356 17
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 325 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
* 193 5
spec 431 10367 1225
spec 10366 17 10368
imp 333 89
all 10370
imp 10371 89
spec 10370 1 1225
= 10356 225
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 325 10378
imp 10379 89
imp 10380 333
* 690 1
+ 10382 5
= 10383 362
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 1584 10388
imp 10389 89
imp 10390 1593
all 10391
= 294 449
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 283 10397
imp 10398 89
= 449 285
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 283 10404
imp 10405 89
imp 10399 10406
all 10407
all 10408
spec 436 112 1225
spec 10409 17 10410
spec 10392 5 10411
spec 10381 1 10412
mp 301 10413 1225
mp 292 10373 10414
intro 10415
mp 10372 1225 10416
intro 10417
gen 10418
mp 10355 10369 10419
intro 10420
dne 10421
gen 10422
gen 10423
gen 10424
mp 443 10353 10425
intro 10426
mp 283 1225 1225
intro 10428
intro 10429
mp 300 1225 10430
intro 10431
dne 10432
mp 283 1225 10433
mp 298 1225 1225
intro 10435
intro 10436
mp 300 1225 10437
intro 10438
dne 10439
spec 316 1 1225
= 225 1
+ 4092 17
= 10443 42
= 764 313
spec 66 279 1225
spec 10445 1 10446
refl 294
law 10448
subst 10444 293 284 10447 10449
= 1 10443
subst 10451 294 127 1225 10449
subst 10442 294 285 10450 10452
mp 286 10441 10453
intro 10454
mp 318 1225 10455
intro 10456
gen 10457
mp 297 10440 10458
intro 10459
dne 10460
mp 289 10434 10461
intro 10462
intro 10463
gen 10464
gen 10465
gen 10466
gen 10467
mp 437 10427 10468
intro 10469
= 264 168
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 263 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 430 10480
all 10481
= 7 168
imp 10483 89
all 10484
imp 10485 89
+ 8109 5
= 10487 0
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
ind 430
+ 58 0
= 10499 0
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 419 10504
imp 10505 89
spec 10495 0 1225
* 193 0
+ 10508 0
= 10509 0
spec 10501 0 1225
* 6 0
+ 10512 0
= 10513 1
mul0 193
law 10515
add0 10508
law 10517
subst 10514 10508 0 10516 10518
mp 10510 10511 10519
intro 10520
mp 10503 8949 10521
intro 10522
mp 10506 10507 10523
intro 10524
mp 10497 10498 10525
+ 234 5
= 10527 246
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 6371 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
mp 424 1225 1225
intro 10538
intro 10539
mp 426 1225 10540
intro 10541
dne 10542
+ 7498 5
= 10544 223
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 6462 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
= 6 246
imp 10555 89
= 1895 223
imp 10557 89
all 10558
imp 10559 89
+ 234 168
= 10561 246
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
spec 10552 6 1225
imp 7319 89
= 1901 5
imp 10571 89
all 10572
imp 10573 89
imp 10570 10574
imp 1464 10575
spec 210 6 1225
spec 10576 246 10577
mp 3342 10578 1225
mp 10556 10579 1225
mp 10560 1225 10580
+ 251 6
= 10582 168
spec 10563 1 1225
+ 231 168
= 10585 1
s 264
+ 231 17
s 10588
= 10589 193
refl 10587
law 10591
subst 10590 264 17 1225 10592
addS 251 5
law 10594
subst 10586 10587 168 10593 10595
mp 10583 10584 10596
intro 10597
mp 10565 10581 10598
intro 10599
mp 10568 10569 10600
intro 10601
mp 10554 1225 10602
intro 10603
+ 234 0
= 10605 246
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 4216 10610
imp 10611 89
spec 10552 0 1225
spec 419 112 1225
mp 4216 1225 10614
* 246 193
+ 10616 0
= 10617 168
spec 10607 193 1225
* 223 6
+ 10620 0
= 10621 1
+ 251 246
+ 231 223
= 10624 1
+ 64 1
+ 64 168
= 10626 10627
= 1 223
subst 9027 6 246 1225 9258
refl 246
law 10631
subst 10629 246 6 10630 10632
+ 58 6
refl 10634
law 10635
subst 10628 6 246 10633 10636
subst 10625 10582 168 10596 10637
mulS 246 1
law 10639
add0 10616
law 10641
subst 10622 10616 10623 10640 10642
subst 10622 10623 168 10638 10643
mp 10618 10619 10644
intro 10645
mp 10609 10615 10646
intro 10647
mp 10612 10613 10648
intro 10649
mp 10554 1225 10650
intro 10651
mp 10556 10604 10652
intro 10653
dne 10654
mp 10554 1225 10655
intro 10656
gen 10657
mp 423 10543 10658
intro 10659
dne 10660
intro 10661
mp 263 1225 1225
intro 10663
intro 10664
mp 426 1225 10665
intro 10666
dne 10667
mp 263 10662 10668
mp 10537 1225 10669
intro 10670
gen 10671
mp 429 1225 10672
intro 10673
dne 10674
intro 10675
gen 10676
mp 10482 10526 10677
gen 10678
mp 432 10470 10679
intro 10680
imp 97 419
spec 175 0 1225
spec 10682 1 10683
mp 97 10684 6353
gen 10685
mp 420 10681 10686
intro 10687
= 5 51
= 17 51
= 224 1852
imp 10691 89
all 10692
imp 10693 89
+ 1857 127
= 112 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10694 10700
imp 10701 89
= 112 1
imp 1865 10703
imp 10702 10704
= 169 1814
imp 10706 89
all 10707
imp 10708 89
+ 1819 17
= 127 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
= 7 1814
imp 10718 89
all 10719
imp 10720 89
+ 1819 5
= 127 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 104
imp 10717 10730
all 10731
= 362 314
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 312 10737
imp 10738 89
= 362 326
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 325 10744
imp 10745 89
imp 10746 104
imp 10739 10747
all 10748
all 10749
all 10750
spec 339 5 1225
spec 10751 1 10752
spec 337 0 10753
spec 10732 17 10754
spec 10705 51 10755
mp 398 10756 1225
mp 357 10757 1225
intro 10758
mp 398 1225 1225
intro 10760
intro 10761
mp 400 1225 10762
intro 10763
dne 10764
mp 398 10759 10765
intro 10766
mp 385 1225 1225
intro 10768
intro 10769
mp 400 1225 10770
intro 10771
dne 10772
mp 385 10767 10773
intro 10774
mp 401 1225 1225
intro 10776
intro 10777
mp 403 1225 10778
intro 10779
dne 10780
mp 401 10775 10781
intro 10782
mp 403 1225 2516
intro 10784
dne 10785
mp 357 10783 10786
intro 10787
mp 404 10788 1225
mp 10690 1225 10789
intro 10790
gen 10791
mp 406 1225 10792
intro 10793
dne 10794
mp 10689 1225 10795
intro 10796
gen 10797
mp 409 1225 10798
intro 10799
dne 10800
intro 10801
gen 10802
gen 10803
mp 414 10688 10804
intro 10805
+ 764 17
= 10807 225
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 312 10812
imp 10813 89
+ 4269 112
= 10815 362
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 4073 10820
imp 10821 89
= 7 3415
imp 10823 89
all 10824
imp 10825 89
+ 4269 5
= 10827 362
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
imp 10834 2190
imp 10822 10835
+ 4281 17
= 10837 449
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 3454 10842
imp 10843 89
= 7 3450
imp 10845 89
all 10846
imp 10847 89
+ 4281 5
= 10849 449
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 10856 104
imp 10844 10857
all 10858
= 252 501
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 250 10864
imp 10865 89
= 264 501
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 263 10871
imp 10872 89
imp 10873 104
imp 10866 10874
all 10875
all 10876
spec 276 127 1225
spec 10877 278 10878
spec 10859 5 10879
spec 10836 1 10880
+ 3420 5
= 362 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10826 10887
imp 10888 89
imp 10889 10834
+ 4303 5
= 10891 449
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 811 10896
imp 10897 89
imp 820 10898
all 10899
= 501 285
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 283 10905
imp 10906 89
= 294 501
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 283 10912
imp 10913 89
imp 10907 10914
all 10915
all 10916
spec 305 127 1225
spec 10917 112 10918
spec 10900 17 10919
spec 10890 5 10920
mp 321 10921 1225
mp 10814 10881 10922
spec 10890 1 10920
mp 333 10924 1225
mp 10380 10923 10925
intro 10926
intro 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
mp 340 10806 10933
intro 10934
mp 291 1225 10430
intro 10936
dne 10937
mp 283 1225 10938
spec 10809 1 1225
= 10443 1
subst 10941 285 127 4010 10450
mp 295 10940 10942
intro 10943
mp 10811 1225 10944
intro 10945
gen 10946
mp 288 4000 10947
intro 10948
dne 10949
mp 298 10939 10950
intro 10951
intro 10952
gen 10953
gen 10954
gen 10955
gen 10956
mp 306 10935 10957
intro 10958
imp 236 89
all 10960
= 232 10588
= 4656 3123
= 127 112
imp 10963 10964
= 4886 13
= 225 5
imp 10966 10967
all 10968
spec 46 112 1225
spec 10969 17 10970
spec 10965 231 10971
+ 7977 127
= 10973 1
= 362 1
+ 7498 112
+ 7977 112
= 10976 10977
imp 632 2190
imp 121 10979
spec 214 5 1225
spec 10980 1 10981
= 386 226
imp 10983 89
all 10984
imp 10985 89
= 224 444
imp 10987 89
all 10988
imp 10989 89
+ 521 112
= 10991 362
+ 7498 127
= 10993 362
imp 10994 204
imp 10992 10995
imp 10990 10996
= 2934 1503
imp 10998 89
all 10999
imp 11000 89
+ 2935 127
= 11002 449
* 444 1
+ 11004 225
= 11005 449
imp 11006 204
imp 11003 11007
imp 11001 11008
all 11009
= 3132 1542
imp 11011 89
all 11012
imp 11013 89
+ 3133 225
= 11015 501
* 1503 1
+ 11017 17
= 11018 501
imp 11019 204
imp 11016 11020
imp 11014 11021
all 11022
all 11023
= 224 1622
imp 11025 89
all 11026
imp 11027 89
+ 9680 112
= 11029 939
* 1542 1
+ 11031 17
= 11032 939
imp 11033 204
imp 11030 11034
imp 11028 11035
all 11036
all 11037
all 11038
= 232 1667
= 235 1667
imp 11041 204
imp 11040 11042
imp 230 11043
all 11044
all 11045
all 11046
all 11047
spec 244 225 1225
spec 11048 127 11049
spec 11039 17 11050
spec 11024 112 11051
spec 11010 1 11052
spec 10997 5 11053
mp 10986 11054 1225
mp 236 11055 1225
mp 233 11056 1225
mp 108 10982 11057
= 2934 444
imp 11059 89
all 11060
imp 11061 89
= 10973 362
= 10976 362
imp 11064 632
imp 11063 11065
imp 11062 11066
= 3132 1503
imp 11068 89
all 11069
imp 11070 89
+ 2935 225
= 11072 449
+ 11004 127
= 11074 449
imp 11075 204
imp 11073 11076
imp 11071 11077
all 11078
= 2263 1542
imp 11080 89
all 11081
imp 11082 89
+ 3133 362
= 11084 501
imp 11085 11020
imp 11083 11086
all 11087
all 11088
spec 11039 112 11050
spec 11089 17 11090
spec 11079 5 11091
spec 11067 1 11092
mp 230 11093 1225
mp 233 11094 1225
mp 236 11095 1225
mp 204 11058 11096
subst 2228 5 1 11097 2230
subst 6602 1 5 11098 6604
refl 10588
law 11100
subst 10978 5 1 11099 11101
= 1 10991
refl 235
law 11104
subst 11103 235 225 1225 11105
subst 10975 235 10588 11102 11106
subst 10974 225 10588 11107 1225
mp 10962 10972 11108
mp 9770 1225 11109
intro 11110
gen 11111
mp 10961 1225 11112
intro 11113
dne 11114
mp 37 1225 11115
intro 11116
gen 11117
mp 255 1225 11118
intro 11119
dne 11120
intro 11121
mp 268 1225 1225
intro 11123
intro 11124
mp 270 1225 11125
intro 11126
dne 11127
mp 268 11122 11128
intro 11129
mp 270 1225 10665
intro 11131
dne 11132
mp 263 11130 11133
intro 11134
mp 271 11135 1225
intro 11136
mp 256 1225 1225
intro 11138
intro 11139
mp 258 1225 11140
intro 11141
dne 11142
mp 256 11137 11143
intro 11144
mp 250 1225 1225
intro 11146
intro 11147
mp 258 1225 11148
intro 11149
dne 11150
mp 250 11145 11151
intro 11152
mp 259 11153 1225
intro 11154
intro 11155
gen 11156
gen 11157
gen 11158
gen 11159
mp 277 10959 11160
intro 11161
s 10973
+ 11163 1
= 11164 10973
imp 11165 89
all 11166
imp 11167 89
spec 181 232 1225
+ 10991 1
= 11170 10973
imp 11171 89
all 11172
imp 11173 89
= 11164 10991
imp 11175 89
all 11176
imp 11177 89
+ 10258 225
s 11179
+ 11180 1
* 444 17
+ 11182 127
= 11181 11183
imp 11184 89
all 11185
imp 11186 89
+ 11183 1
= 11188 5
imp 11189 89
all 11190
imp 11191 89
= 11181 5
imp 11193 89
all 11194
imp 11195 89
imp 11192 11196
imp 11187 11197
* 1503 127
+ 11199 362
s 11200
+ 11201 1
= 11202 17
imp 11203 89
all 11204
imp 11205 89
= 11202 5
imp 11207 89
all 11208
imp 11209 89
imp 108 11210
imp 11206 11211
all 11212
s 232
spec 125 11214 1225
spec 11213 235 11215
spec 11198 232 11216
+ 7977 226
+ 11218 1
= 11219 10991
imp 11220 89
all 11221
imp 11222 89
= 11164 11218
imp 11224 89
all 11225
imp 11226 89
+ 10258 444
= 11181 11228
imp 11229 89
all 11230
imp 11231 89
+ 11228 1
= 11233 5
imp 11234 89
all 11235
imp 11236 89
imp 11237 11196
imp 11232 11238
spec 11213 10624 11215
spec 11239 235 11240
+ 7977 223
+ 11242 1
= 11243 11218
imp 11244 89
all 11245
imp 11246 89
= 11164 11242
imp 11248 89
all 11249
imp 11250 89
+ 10258 226
= 11181 11252
imp 11253 89
all 11254
imp 11255 89
+ 11252 1
= 11257 5
imp 11258 89
all 11259
imp 11260 89
imp 11261 11196
imp 11256 11262
+ 231 246
spec 11213 11264 11215
spec 11263 10624 11265
= 11214 11264
= 11163 1
imp 11268 11196
spec 110 11214 1225
spec 11269 11264 11270
= 1 11242
addS 231 112
law 11273
refl 11264
law 11275
subst 11272 11264 11214 11274 11276
mp 11267 11271 11277
mp 11251 11266 11278
+ 7977 1
= 11280 7977
imp 11281 89
all 11282
imp 11283 89
+ 10258 1
= 11285 10258
imp 11286 89
all 11287
imp 11288 89
= 2934 5
imp 11290 89
all 11291
imp 11292 89
+ 10258 5
= 11257 11294
imp 11295 89
all 11296
imp 11297 89
imp 11293 11298
imp 11289 11299
+ 11199 1
= 11301 11199
imp 11302 89
all 11303
imp 11304 89
+ 11199 17
+ 11306 1
+ 11199 5
= 11307 11308
imp 11309 89
all 11310
imp 11311 89
imp 108 11312
imp 11305 11313
all 11314
+ 2377 1
= 11316 112
imp 11317 89
all 11318
imp 11319 89
+ 2377 17
+ 11321 1
= 11322 135
imp 11323 89
all 11324
imp 11325 89
imp 108 11326
imp 11320 11327
all 11328
all 11329
spec 144 231 1225
spec 11330 231 11331
spec 11315 246 11332
spec 11300 223 11333
spec 92 231 1225
mp 11284 11334 11335
mp 230 11336 1225
mp 11247 11279 11337
mp 11227 11241 11338
+ 521 1
= 11340 10991
imp 11341 89
all 11342
imp 11343 89
= 11219 521
imp 11345 89
all 11346
imp 11347 89
= 11233 11182
imp 11349 89
all 11350
imp 11351 89
+ 11182 1
= 11353 5
imp 11354 89
all 11355
imp 11356 89
imp 11357 11237
imp 11352 11358
+ 11199 1503
+ 11360 1
= 11361 17
imp 11362 89
all 11363
imp 11364 89
= 11361 5
imp 11366 89
all 11367
imp 11368 89
imp 108 11369
imp 11365 11370
all 11371
spec 125 10624 1225
spec 11372 234 11373
spec 11359 235 11374
* 226 168
+ 11376 1
= 11377 521
imp 11378 89
all 11379
imp 11380 89
= 11219 11376
imp 11382 89
all 11383
imp 11384 89
* 444 246
= 11233 11386
imp 11387 89
all 11388
imp 11389 89
+ 11386 1
= 11391 5
imp 11392 89
all 11393
imp 11394 89
imp 11395 11237
imp 11390 11396
spec 11372 10620 11373
spec 11397 234 11398
= 10624 10620
= 11218 1
imp 11401 11237
spec 110 10624 1225
spec 11402 10620 11403
= 1 11376
mulS 223 5
law 11406
refl 10620
law 11408
subst 11405 10620 10624 11407 11409
mp 11400 11404 11410
mp 11385 11399 11411
= 11391 2935
imp 11413 89
all 11414
imp 11415 89
imp 1464 11416
imp 10257 11417
= 2263 1503
imp 11419 89
all 11420
imp 11421 89
* 1503 17
+ 11423 1
= 11424 3133
imp 11425 89
all 11426
imp 11427 89
imp 108 11428
imp 11422 11429
all 11430
= 2276 112
imp 11432 89
all 11433
imp 11434 89
* 1542 17
+ 11436 1
= 11437 148
imp 11438 89
all 11439
imp 11440 89
imp 108 11441
imp 11435 11442
all 11443
all 11444
spec 157 223 1225
spec 11445 223 11446
spec 11431 6 11447
spec 11418 1 11448
mp 10253 11449 10291
mp 186 11450 1225
mp 11381 11412 11451
mp 11348 11375 11452
= 235 235
spec 11342 17 1225
mp 11454 11455 11105
intro 11456
mp 11344 11453 11457
mp 11223 11339 11458
mp 11178 11217 11459
= 235 232
= 10991 1
imp 11462 11192
spec 110 235 1225
spec 11463 232 11464
= 1 10973
refl 232
law 11467
subst 11466 232 225 1225 11468
subst 11462 225 232 11469 1225
mp 11461 11465 11470
mp 11174 11460 11471
mp 11168 11169 11472
intro 11473
imp 204 89
spec 221 1 1225
spec 220 5 11476
mp 11475 11477 1225
mp 186 11474 11478
intro 11479
dne 11480
intro 11481
intro 11482
intro 11483
gen 11484
gen 11485
gen 11486
gen 11487
gen 11488
gen 11489
mp 245 11162 11490
intro 11491
imp 6602 89
spec 209 5 6584
imp 640 632
spec 206 5 1225
spec 11495 1 11496
mp 200 11497 1225
mp 204 11494 11498
spec 9157 1 9158
subst 6602 1 5 1225 6604
mp 104 11500 11501
mp 108 1225 11502
intro 11503
mp 11493 11499 11504
intro 11505
gen 11506
gen 11507
mp 222 11492 11508
intro 11509
spec 1477 1 1478
spec 6347 5 11511
spec 2193 1 2194
mp 108 11513 1225
mp 187 11514 1225
mp 186 11512 11515
mp 204 11516 1225
mp 1451 1452 11517
intro 11518
dne 11519
intro 11520
intro 11521
gen 11522
gen 11523
mp 215 11510 11524
intro 11525
mp 192 8887 1225
= 224 112
imp 11528 89
all 11529
imp 11530 89
spec 11529 1 1225
+ 223 5
= 11533 1
= 1 133
refl 135
law 11536
subst 11535 135 17 1225 11537
subst 4522 17 135 11538 4529
= 11533 128
+ 51 3123
+ 112 193
+ 127 6
= 1 11543
= 11543 1
+ 112 415
+ 127 4872
= 11547 1
+ 51 113
+ 51 2921
= 11550 415
spec 5111 1 5112
refl 11549
law 11553
subst 11551 113 3123 11552 11554
+ 127 415
+ 51 128
= 11556 11557
spec 5123 51 5124
spec 11558 1 11559
subst 11548 11549 11541 11555 11560
= 11543 128
refl 11542
law 11563
subst 11562 193 415 7369 11564
subst 11545 11546 11541 11561 11565
subst 11544 11542 11541 11566 11564
+ 5511 1
+ 4853 5
= 11569 1
+ 4853 1
= 11571 11557
spec 6757 112 6758
spec 11572 1 11573
subst 11570 11549 11541 11555 11574
= 11533 13
refl 386
law 11577
subst 11576 246 5511 5737 11578
subst 11534 11568 11541 11575 11579
subst 11534 11541 11542 11567 11580
subst 11540 193 5 8126 11581
subst 11534 135 17 11539 11582
mp 6342 11532 11583
intro 11584
mp 11531 1225 11585
intro 11586
gen 11587
mp 196 11527 11588
intro 11589
dne 11590
mp 6345 1225 11591
intro 11592
= 112 113
= 1 5723
refl 7327
law 11596
subst 11595 7327 17 7742 11597
subst 11594 0 1 8894 11598
subst 10703 25 5 1225 11599
mp 37 1225 11600
intro 11601
dne 11602
mp 6345 1225 11603
intro 11604
mp 192 11593 11605
intro 11606
dne 11607
mp 6345 1225 11608
intro 11609
gen 11610
mp 107 1225 11611
intro 11612
dne 11613
intro 11614
intro 11615
gen 11616
gen 11617
mp 211 11526 11618
intro 11619
imp 186 89
= 8 168
imp 11622 89
all 11623
imp 11624 89
imp 11621 11625
all 11626
imp 206 11627
all 11628
imp 97 89
imp 11630 8922
all 11631
ind 206
mp 97 1225 6353
intro 11634
dne 11635
intro 11636
gen 11637
mp 11632 11633 11638
= 25 246
imp 11640 89
all 11641
imp 11642 89
spec 175 1 1225
spec 174 17 11644
imp 8984 677
spec 11646 1 1225
= 224 6
imp 11648 89
all 11649
imp 11650 89
imp 853 11651
spec 175 17 1225
spec 11652 1 11653
mp 121 11654 1225
subst 1474 193 5 8126 11655
mp 6345 1225 11656
intro 11657
mp 640 11647 11658
mp 632 11645 11659
subst 8980 193 5 8126 11660
mp 11643 1225 11661
intro 11662
gen 11663
mp 196 11527 11664
intro 11665
dne 11666
mp 11625 1225 11667
intro 11668
spec 97 6 1225
subst 8905 0 1 8894 11670
mp 11625 1225 11671
intro 11672
mp 192 11669 11673
intro 11674
dne 11675
intro 11676
gen 11677
intro 11678
gen 11679
mp 11629 11639 11680
mp 207 11620 11681
intro 11682
= 193 0
imp 11684 89
= 6 193
imp 11686 89
all 11687
imp 11688 89
imp 11685 11689
imp 198 11690
all 11691
= 0 0
imp 11693 89
= 0 193
imp 11695 89
all 11696
imp 11697 89
imp 11694 11698
ind 198
refl 0
law 11701
mp 11693 1225 11702
intro 11703
dne 11704
intro 11705
mp 11699 11700 11706
= 193 193
spec 11687 1 1225
refl 193
law 11710
mp 11708 11709 11711
intro 11712
intro 11713
intro 11714
gen 11715
mp 11692 11707 11716
mp 199 11683 11717
intro 11718
mp 186 11512 1225
spec 110 1 1225
spec 109 5 11721
subst 2228 5 1 1225 2230
mp 6602 11722 11723
mp 204 11720 11724
mp 1451 1452 11725
intro 11726
intro 11727
gen 11728
gen 11729
mp 190 11719 11730
intro 11731
nz 1
law 11733
+ 5 193
= 11735 7325
+ 1 6
= 11737 1410
= 6 0
imp 11738 11739
+ 1 168
= 11741 13
= 168 5
imp 11742 11743
all 11744
spec 46 193 1225
spec 11745 0 11746
spec 11740 5 11747
+ 17 6
= 11749 1
= 1 7327
refl 7325
law 11752
subst 11751 7325 5 7331 11753
subst 7303 5 7325 11754 1225
+ 17 4872
= 11756 1
+ 17 415
= 11758 7313
spec 4964 51 4965
spec 11759 1 11760
subst 11757 6201 7300 7311 11761
= 11749 25
refl 11735
law 11764
subst 11763 193 415 7369 11765
subst 11750 6200 7300 11762 11766
subst 11750 7300 7 7346 11767
subst 11750 7 7325 11755 11768
mp 11736 11748 11769
mp 11684 11734 11770
mp 89 1225 11771
intro 11772
gen 11773
mp 179 1225 11774
intro 11775
dne 11776
intro 11777
gen 11778
mp 182 11732 11779
intro 11780
spec 9268 1 1225
+ 246 5
= 11783 193
= 1 135
refl 25
law 11786
subst 11785 25 5 1225 11787
subst 2228 5 25 11788 2230
= 11783 1
+ 51 42
s 25
s 135
= 1 11793
= 11793 1
+ 42 51
+ 5 112
+ 11797 51
= 11798 1
+ 1 7304
spec 6202 17 6204
+ 1 7322
+ 5 5719
= 11803 8
refl 11802
law 11805
subst 11804 7322 7304 7737 11806
+ 11797 1
= 11808 4962
spec 22 17 4652
spec 11809 51 11810
subst 11799 11802 11800 11807 11811
subst 11799 11800 11791 11801 11812
s 42
= 1 11798
+ 42 0
s 11816
+ 11797 0
s 11818
= 11819 193
add0 42
law 11821
refl 11817
law 11823
subst 11820 11816 42 11822 11824
addS 42 0
law 11826
subst 11799 11817 11814 11825 11827
refl 11796
law 11829
subst 11815 11796 11814 11828 11830
= 11793 193
spec 3124 1 3125
refl 11792
law 11834
subst 11832 25 42 11833 11835
subst 11795 11814 11796 11831 11836
subst 11795 11796 11791 11813 11837
subst 11794 11792 11791 11838 11835
+ 5511 5
= 11840 1
+ 51 135
= 11842 415
refl 7313
law 11844
subst 11843 25 42 11833 11845
= 11568 11549
spec 6757 17 6758
spec 11847 1 11848
subst 11841 7313 11791 11846 11849
= 11783 13
refl 169
law 11852
subst 11851 168 7304 7752 11853
subst 11790 7312 11791 11850 11854
subst 11790 11791 11792 11839 11855
subst 11784 25 5 11789 11856
mp 170 11782 11857
intro 11858
mp 9270 1225 11859
intro 11860
gen 11861
mp 107 1225 11862
intro 11863
dne 11864
intro 11865
gen 11866
gen 11867
mp 176 11781 11868
intro 11869
spec 130 1 1225
+ 113 5
= 11872 18
= 5435 113
= 2921 112
imp 11874 11875
= 2782 8
= 2781 5
imp 11877 11878
all 11879
spec 40 113 1225
spec 11880 17 11881
spec 11876 5 11882
+ 2921 17
= 11884 1
+ 1 11797
+ 133 5
= 1 11887
= 11887 1
+ 17 127
+ 11890 5
= 11891 1
+ 5 3123
spec 32 112 4980
+ 17 2921
= 11895 25
refl 4962
law 11897
subst 11896 113 3123 11552 11898
+ 11890 1
+ 17 128
= 11900 11901
spec 4609 112 4610
spec 11902 1 11903
subst 11892 4962 11893 11899 11904
subst 11892 11893 11886 11894 11905
= 11887 13
spec 5111 5 5112
refl 159
law 11909
subst 11907 135 11797 11908 11910
subst 11889 11808 11886 11906 11911
subst 11888 159 11886 11912 11910
+ 3123 5
+ 5 127
+ 11915 17
= 11916 1
+ 1 135
+ 5 133
= 11919 8
refl 11918
law 11921
subst 11920 135 11797 11908 11922
+ 11915 1
= 11924 5132
spec 22 112 4652
spec 11925 5 11926
subst 11917 11918 11886 11923 11927
= 11884 42
refl 11872
law 11930
subst 11929 113 3123 11552 11931
subst 11885 11914 11886 11928 11932
subst 11885 11886 159 11913 11933
subst 11885 159 18 1225 11934
mp 11873 11883 11935
mp 114 11871 11936
intro 11937
mp 132 1225 11938
intro 11939
gen 11940
mp 162 1225 11941
intro 11942
dne 11943
intro 11944
gen 11945
gen 11946
gen 11947
mp 167 11870 11948
intro 11949
* 225 112
+ 11951 1
= 11952 146
imp 11953 89
all 11954
imp 11955 89
* 362 127
+ 11957 1
= 11958 11951
imp 11959 89
all 11960
imp 11961 89
+ 1348 5218
+ 11951 11963
= 11964 146
spec 11960 11963 1225
+ 1640 64
+ 11957 11967
= 11968 548
= 1 4491
refl 769
law 11971
subst 11970 769 127 1225 11972
subst 4007 127 769 11973 4009
* 4491 5
+ 1640 11975
+ 11957 11976
* 4491 1
= 11977 11978
= 1 2921
refl 113
law 11981
subst 11980 113 17 1225 11982
subst 4522 17 113 11983 4529
= 11977 1
+ 1348 989
+ 4535 11986
+ 64 11987
* 769 113
* 4491 2921
= 1 11990
= 11990 1
+ 5 225
* 11993 3123
+ 17 362
* 11995 11915
= 11996 1
+ 64 1348
+ 4535 989
+ 11998 11999
+ 5369 1640
+ 363 1511
+ 12001 12002
= 12003 1
+ 1348 11999
+ 64 12005
+ 1640 12002
+ 5369 12007
= 12008 5386
+ 1640 4579
+ 363 6742
= 12010 12011
spec 7796 4535 7797
spec 12012 989 12013
refl 12006
law 12015
subst 12009 12005 11987 12014 12016
+ 12001 1
+ 5369 6742
= 12018 12019
spec 5502 1348 5503
spec 12020 11999 12021
subst 12004 12006 11988 12017 12022
* 5 3123
* 225 3123
+ 12024 12025
* 17 11915
* 362 11915
+ 12027 12028
= 12029 1
+ 11998 12025
+ 12001 12028
= 12032 12018
= 12028 1
+ 4869 11951
+ 5191 11957
= 12036 1
+ 4535 11951
+ 363 11957
= 12039 4579
spec 5198 112 5199
refl 12038
law 12042
subst 12040 11951 989 12041 12043
+ 1 11957
= 12036 12045
refl 12035
law 12047
subst 12046 4869 4535 5200 12048
subst 12037 12038 11999 12044 12049
* 362 8
+ 5191 5197
= 12051 12052
* 449 8
* 449 5
+ 12055 7940
= 12054 12056
all 12057
spec 74 225 1225
spec 12058 1 12059
spec 12053 112 12060
subst 12034 12035 11999 12050 12061
refl 12031
law 12063
subst 12033 12025 11999 12062 12064
+ 1 12028
= 12029 12066
= 12027 1
+ 59 1348
+ 69 1640
= 12070 7616
refl 12069
law 12072
subst 12071 59 64 6802 12073
spec 4721 1 4722
spec 72 112 12075
subst 12068 12069 11998 12074 12076
refl 12026
law 12078
subst 12067 12024 11998 12077 12079
subst 12030 12031 12000 12065 12080
* 11995 1
+ 70 5197
= 12082 12083
* 135 1
+ 606 59
= 12085 12086
all 12087
spec 80 5 1225
spec 12088 225 12089
spec 12084 3123 12090
subst 11997 12026 12000 12081 12091
subst 11997 12000 11988 12023 12092
* 11993 113
* 11995 2921
= 12095 12082
refl 12094
law 12097
subst 12096 113 3123 11552 12098
* 1 2921
= 11990 12100
spec 4815 5 4816
refl 11989
law 12103
subst 12101 769 11993 12102 12104
subst 11992 12094 11994 12099 12105
subst 11992 11994 11988 12093 12106
subst 11991 11989 11988 12107 12104
+ 4535 1348
+ 64 12109
+ 989 12110
+ 363 1640
+ 5369 12112
+ 1511 12113
= 12114 1
+ 989 12109
+ 64 12116
+ 1511 12112
+ 5369 12118
= 12119 5386
= 12118 1
+ 989 1348
+ 4535 12122
+ 1511 1640
+ 363 12124
= 12125 4579
+ 1511 1
+ 1 1511
= 12127 12128
spec 15 989 1225
spec 12129 1348 12130
refl 12123
law 12132
subst 12126 12122 11986 12131 12133
+ 1511 4579
+ 363 12127
= 12135 12136
+ 1550 8
+ 1550 1
+ 5 12139
= 12138 12140
all 12141
spec 34 989 1225
spec 12142 4535 12143
spec 12137 1348 12144
subst 12121 12123 11987 12134 12145
refl 12117
law 12147
subst 12120 12116 11987 12146 12148
+ 1511 5386
+ 5369 12127
= 12150 12151
spec 12142 64 12143
spec 12152 12109 12153
subst 12115 12117 11988 12149 12154
* 769 1
+ 1348 12156
+ 989 12157
+ 1511 11976
= 12159 12127
= 11976 1
+ 64 4535
+ 1348 12162
+ 5369 363
+ 1640 12164
= 12165 1
+ 1348 4535
+ 64 12167
+ 1640 363
+ 5369 12169
= 12170 5386
spec 7617 4535 7618
refl 12168
law 12173
subst 12171 12167 12109 12172 12174
+ 1640 5386
= 12176 12019
spec 7796 64 7797
spec 12177 4535 12178
subst 12166 12168 12110 12175 12179
= 11976 6742
= 11975 1
* 11993 1
* 11995 5
= 12184 1
+ 59 4869
+ 69 5191
= 12187 1
+ 64 4869
+ 5369 5191
= 12190 5386
refl 12189
law 12192
subst 12191 4869 4535 5200 12193
= 12187 5204
refl 12186
law 12196
subst 12195 59 64 6802 12197
subst 12188 12189 12162 12194 12198
spec 12084 1 12090
subst 12185 12186 12162 12199 12200
= 11975 64
refl 12156
law 12203
subst 12202 769 11993 12102 12204
subst 12182 12183 12162 12201 12205
refl 12157
law 12207
subst 12181 12156 12162 12206 12208
subst 12161 12163 12110 12180 12209
refl 12158
law 12211
subst 12160 12157 12110 12210 12212
+ 1 11976
= 11977 12214
+ 11951 12157
refl 12216
law 12217
subst 12215 11951 989 12041 12218
subst 11985 12158 12111 12213 12219
subst 11985 12111 11988 12155 12220
subst 11985 11988 11989 12108 12221
subst 11979 113 17 11984 12222
subst 11969 769 127 11974 12223
mp 11965 11966 12224
intro 12225
mp 11962 1225 12226
intro 12227
gen 12228
mp 116 1225 12229
intro 12230
dne 12231
mp 11956 1225 12232
intro 12233
gen 12234
mp 131 1225 12235
intro 12236
dne 12237
intro 12238
intro 12239
gen 12240
gen 12241
gen 12242
gen 12243
mp 158 11950 12244
intro 12245
+ 225 112
+ 12247 1
= 12248 133
imp 12249 89
all 12250
imp 12251 89
+ 362 127
+ 12253 1
= 12254 12247
imp 12255 89
all 12256
imp 12257 89
+ 12247 8
= 12259 133
spec 12256 8 1225
+ 12253 18
= 12262 3123
+ 4491 1
= 12262 12264
= 12262 1
+ 112 225
+ 5 12267
+ 1 12268
+ 769 113
+ 4491 2921
= 1 12271
= 12271 1
+ 11993 3123
+ 11995 11915
= 12275 1
+ 1 12267
+ 5 12277
spec 32 12267 4980
+ 225 3123
+ 5 12280
+ 362 11915
+ 17 12282
= 12283 25
= 12282 1
+ 1 12247
+ 5 12253
= 12287 8
spec 4815 112 4816
refl 12286
law 12290
subst 12288 12247 12267 12289 12291
+ 362 8
+ 5 2843
= 12293 12294
+ 449 8
+ 5 2858
= 12296 12297
all 12298
spec 34 225 1225
spec 12299 1 12300
spec 12295 112 12301
subst 12285 12286 12277 12292 12302
refl 12281
law 12304
subst 12284 12280 12277 12303 12305
+ 11995 1
+ 17 2843
= 12307 12308
spec 4609 225 4610
spec 12309 3123 12310
subst 12276 12281 12278 12306 12311
subst 12276 12278 12269 12279 12312
+ 11993 113
+ 11995 2921
= 12315 12307
refl 12314
law 12317
subst 12316 113 3123 11552 12318
+ 1 2921
= 12271 12320
refl 12270
law 12322
subst 12321 769 11993 12102 12323
subst 12273 12314 12274 12319 12324
subst 12273 12274 12269 12313 12325
subst 12272 12270 12269 12326 12323
+ 12267 13
+ 127 362
+ 12329 4662
= 12330 1
+ 1 11993
+ 112 12332
+ 5 11995
+ 127 12334
= 12335 1
+ 112 11993
+ 1 12337
+ 127 11995
+ 5 12339
= 12340 8
+ 127 25
= 12342 11901
spec 5123 5 5124
spec 12343 225 12344
refl 12338
law 12346
subst 12341 12337 12268 12345 12347
spec 5133 11993 5134
subst 12336 12338 12269 12348 12349
+ 225 13
+ 112 12351
+ 362 4662
+ 127 12353
= 12354 128
= 12353 1
+ 1 769
+ 5 4491
= 12358 8
refl 12357
law 12360
subst 12359 769 11993 12102 12361
spec 12295 5 12301
subst 12356 12357 12332 12362 12363
refl 12352
law 12365
subst 12355 12351 12332 12364 12366
+ 12329 1
+ 127 2843
= 12368 12369
+ 769 1
= 12371 5120
all 12372
spec 23 112 1225
spec 12373 225 12374
spec 12370 13 12375
subst 12331 12352 12333 12367 12376
subst 12331 12333 12269 12350 12377
+ 12267 8
+ 12329 18
= 12380 12368
refl 12379
law 12382
subst 12381 8 13 4922 12383
+ 1 18
= 12262 12385
refl 12259
law 12387
subst 12386 12247 12267 12289 12388
subst 12266 12379 12328 12384 12389
subst 12266 12328 12269 12378 12390
subst 12266 12269 12270 12327 12391
subst 12265 113 17 11984 12392
subst 12263 769 127 11974 12393
mp 12260 12261 12394
intro 12395
mp 12258 1225 12396
intro 12397
gen 12398
mp 116 1225 12399
intro 12400
dne 12401
mp 12252 1225 12402
intro 12403
gen 12404
mp 131 1225 12405
intro 12406
dne 12407
intro 12408
intro 12409
gen 12410
gen 12411
gen 12412
gen 12413
mp 145 12246 12414
intro 12415
= 5131 17
spec 9180 8 1225
+ 225 18
= 12419 1
= 12419 13
= 1 2781
subst 12422 2921 112 1225 2928
refl 112
law 12424
subst 6540 112 2921 12423 12425
+ 1 11915
+ 2781 5
= 1 12428
= 12428 1
+ 3120 5
= 12431 1
+ 5 4656
spec 32 127 4980
+ 17 769
= 12435 25
spec 4887 1 4888
refl 5132
law 12438
subst 12436 128 4656 12437 12439
+ 3120 1
+ 17 2831
= 12441 12442
spec 4609 127 4610
spec 12443 1 12444
subst 12432 5132 12433 12440 12445
subst 12432 12433 12427 12434 12446
= 12428 13
spec 4887 5 4888
refl 5435
law 12450
subst 12448 2921 11915 12449 12451
subst 12430 11924 12427 12447 12452
subst 12429 5435 12427 12453 12451
+ 127 13
+ 225 4662
= 12456 1
+ 5 2781
= 12458 8
refl 12320
law 12460
subst 12459 2921 11915 12449 12461
all 12295
spec 34 127 1225
spec 12463 1 12464
spec 5122 5 12465
subst 12457 12320 12427 12462 12466
= 12419 2831
refl 5131
law 12469
subst 12468 8 13 4922 12470
subst 12420 12455 12427 12467 12471
subst 12420 12427 5435 12454 12472
subst 12421 2921 112 12426 12473
subst 12420 113 17 11984 12474
mp 12417 12418 12475
intro 12476
mp 9182 1225 12477
intro 12478
gen 12479
mp 116 1225 12480
intro 12481
dne 12482
mp 4155 1225 12483
intro 12484
gen 12485
mp 116 1225 12486
intro 12487
dne 12488
intro 12489
intro 12490
gen 12491
gen 12492
gen 12493
mp 126 12416 12494
intro 12495
= 7325 1
spec 106 0 1225
= 7327 1
subst 12499 5 1 1225 7331
mp 12497 12498 12500
intro 12501
intro 12502
gen 12503
gen 12504
mp 111 12496 12505
intro 12506
= 1428 193
spec 100 51 1225
= 1 6
subst 12510 193 415 7369 11711
subst 7355 415 193 12511 7353
mp 12508 12509 12512
intro 12513
gen 12514
mp 103 12507 12515
intro 12516
spec 95 1 1225
spec 3 1 1225
mp 3 12518 12519
intro 12520
gen 12521
mp 98 12517 12522
intro 12523
= 1410 1
spec 90 0 1225
mp 12525 12526 7359
intro 12527
gen 12528
mp 93 12524 12529
intro 12530
* 69 193
* 5 193
* 17 12533
= 12532 12534
imp 84 12535
all 12536
* 59 0
* 1 0
* 5 12539
= 12538 12540
ind 84
* 69 0
= 12543 1
* 5 0
* 17 0
= 12546 70
= 1 12545
mul0 1
law 12549
refl 12539
law 12551
subst 12548 12539 0 12550 12552
refl 12545
law 12554
subst 12547 0 12539 12553 12555
= 1 12546
mul0 5
law 12558
subst 12557 12545 0 12559 12555
subst 8888 12545 12540 12556 12560
mul0 59
law 12562
subst 12544 0 12540 12561 12563
mp 12541 12542 12564
* 662 6
= 12566 1
+ 82 69
* 662 5
+ 12569 662
= 12570 1
+ 83 69
+ 8048 662
= 12573 1
+ 59 5
* 17 12575
+ 69 17
* 112 12577
= 12578 606
* 17 6
= 1 12580
mulS 5 1
law 12582
refl 12533
law 12584
subst 12581 12533 12575 12583 12585
refl 12576
law 12587
subst 12579 12575 12533 12586 12588
= 1 12578
+ 69 1
* 112 12591
+ 8048 606
= 12592 12593
spec 5570 59 5571
spec 12594 5 12595
subst 12590 12576 12572 12596 12588
subst 12574 12576 12534 12589 12597
= 12570 7105
refl 12568
law 12600
subst 12599 82 83 1225 12601
subst 12571 12572 12534 12598 12602
mulS 69 1
law 12604
subst 12567 12568 12534 12603 12605
intro 12606
gen 12607
mp 12537 12565 12608
gen 12609
gen 12610
mp 87 12531 12611
intro 12612
+ 112 17
* 12614 5
= 12615 1
* 1 18
* 5 12614
= 12618 1
+ 6710 64
+ 1348 5369
= 12621 1
+ 70 64
+ 148 5369
+ 148 1
= 12624 12625
spec 66 1 1225
spec 65 5 12627
refl 12623
law 12629
subst 12626 64 59 12628 12630
+ 1 5369
= 12621 12632
spec 65 17 12627
refl 12620
law 12635
subst 12633 6710 70 12634 12636
subst 12622 12623 77 12631 12637
* 5 113
+ 1348 59
= 12639 12640
spec 73 17 4758
spec 12641 5 12642
subst 12619 12620 77 12638 12643
* 12614 1
* 1 12614
= 12645 12646
spec 66 18 1225
spec 12647 1 12648
subst 12616 12617 77 12644 12649
gen 12650
gen 12651
gen 12652
mp 81 12613 12653
intro 12654
* 17 11735
* 17 193
+ 69 12657
= 12656 12658
imp 72 12659
all 12660
* 5 1410
+ 59 12545
= 12662 12663
ind 72
* 17 7325
= 12666 1
= 69 1
+ 59 0
+ 69 0
= 12670 12591
refl 12669
law 12672
subst 12671 0 12545 12560 12673
= 1 12670
add0 59
law 12676
subst 12675 12669 59 12677 12673
subst 12668 12669 12663 12674 12678
= 12666 70
refl 12662
law 12681
subst 12680 1410 1 7359 12682
subst 12667 59 12663 12679 12683
mp 12664 12665 12684
* 112 11749
= 12686 1
* 17 9
s 18
* 112 12689
= 12690 1
+ 68 17
* 112 18
+ 12693 112
= 12694 1
+ 71 17
+ 662 148
+ 12697 112
= 12698 1
+ 70 17
+ 69 12700
+ 148 112
+ 662 12702
+ 662 1
= 12703 12704
* 112 6
= 1 12706
mulS 17 1
law 12708
refl 12657
law 12710
subst 12707 12657 12700 12709 12711
refl 12701
law 12713
subst 12705 12700 12657 12712 12714
+ 12697 1
+ 662 12625
= 12716 12717
+ 5341 5
+ 12719 1
+ 5341 8
= 12720 12721
all 12722
spec 23 69 1225
spec 12723 70 12724
spec 12718 17 12725
subst 12699 12701 12658 12715 12726
= 12694 3123
refl 12692
law 12729
subst 12728 68 71 1225 12730
subst 12695 12696 12658 12727 12731
mulS 17 8
law 12733
subst 12691 12692 12658 12732 12734
= 12686 606
addS 5 1
law 12737
refl 12656
law 12739
subst 12736 11735 9 12738 12740
subst 12687 12688 12658 12735 12741
intro 12742
gen 12743
mp 12661 12685 12744
gen 12745
gen 12746
mp 75 12655 12747
intro 12748
= 12533 10367
imp 65 12750
all 12751
= 12539 48
ind 65
= 12545 1
* 0 5
= 1 12756
spec 49 1 1225
refl 48
law 12759
subst 12757 48 0 12758 12760
subst 12755 0 48 12761 12550
mp 12753 12754 12762
= 12580 1
= 12577 1
+ 64 5
* 6 17
= 1 12767
spec 62 1 1225
spec 61 5 12769
refl 10367
law 12771
subst 12768 10367 12766 12770 12772
= 12577 42
refl 12575
law 12775
subst 12774 59 64 1225 12776
subst 12765 12766 10367 12773 12777
subst 12764 12575 10367 12778 12583
intro 12779
gen 12780
mp 12752 12763 12781
gen 12782
mp 67 12749 12783
intro 12784
* 6 193
+ 12533 193
= 12786 12787
imp 61 12788
all 12789
+ 12539 0
= 10508 12791
ind 61
= 10512 1
+ 12545 0
= 1 12795
add0 12539
law 12797
refl 12791
law 12799
subst 12796 12791 12539 12798 12800
subst 8888 12539 12791 12801 12553
subst 12794 0 12791 12802 10516
mp 12792 12793 12803
* 168 6
= 12805 1
+ 7581 168
= 12807 1
+ 60 6
+ 69 5
+ 12810 168
= 12811 1
+ 60 5
s 12813
+ 12810 17
s 12815
= 12816 1
+ 12575 1
s 12818
+ 12577 5
s 12820
= 12821 1
+ 12575 193
+ 12577 6
= 12824 11737
refl 12823
law 12826
subst 12825 12575 12533 12586 12827
= 1 12824
addS 12575 1
law 12830
subst 12829 12823 12819 12831 12827
subst 12822 12823 12787 12828 12832
= 12816 193
+ 12810 1
+ 12591 5
= 12835 12836
+ 752 1
+ 12704 5
= 12838 12839
all 12840
spec 29 59 1225
spec 12841 1 12842
spec 12837 5 12843
refl 12814
law 12845
subst 12834 12813 12818 12844 12846
subst 12817 12819 12787 12833 12847
addS 60 5
law 12849
subst 12812 12814 12787 12848 12850
= 12807 11741
subst 12852 58 60 1225 10636
subst 12808 12809 12787 12851 12853
mulS 6 1
law 12855
subst 12806 10634 12787 12854 12856
intro 12857
gen 12858
mp 12790 12804 12859
gen 12860
mp 63 12785 12861
intro 12862
* 51 193
= 12864 193
imp 56 12865
all 12866
* 51 0
= 12868 0
ind 56
mul0 51
law 12871
mp 12869 12870 12872
* 51 6
= 12874 1
+ 55 51
+ 343 51
= 12877 1
+ 55 0
s 12879
+ 343 0
s 12881
= 12882 1
s 55
= 344 193
refl 12884
law 12886
subst 12885 55 1 1225 12887
= 12882 193
add0 55
law 12890
refl 12880
law 12892
subst 12889 12879 55 12891 12893
subst 12883 12884 193 12888 12894
addS 55 0
law 12896
subst 12878 12880 193 12895 12897
mulS 51 1
law 12899
subst 12875 12876 193 12898 12900
intro 12901
gen 12902
mp 12867 12873 12903
mp 57 12863 12904
intro 12905
= 4704 1
+ 12539 1
+ 12545 5
= 12909 1
= 12909 13
refl 12908
law 12912
subst 12911 12539 0 12550 12913
subst 12910 2 1 12519 12914
mulS 1 0
law 12916
subst 12907 12908 1 12915 12917
gen 12918
mp 54 12906 12919
intro 12920
* 0 193
= 12922 0
imp 49 12923
all 12924
* 0 0
= 12926 0
ind 49
mul0 0
law 12929
mp 12927 12928 12930
* 0 6
= 12932 1
+ 48 0
+ 12756 0
= 12935 1
add0 48
law 12937
subst 12936 48 0 1225 12938
mulS 0 1
law 12940
subst 12933 12934 0 12939 12941
intro 12942
gen 12943
mp 12925 12931 12944
mp 50 12921 12945
intro 12946
= 113 25
imp 12948 9770
= 128 8
= 127 5
imp 12950 12951
all 12952
spec 40 17 1225
spec 12953 5 12954
spec 12949 1 12955
= 135 1
= 11797 1
spec 14 5 7352
subst 12958 13 8 12959 1225
subst 12957 42 8 12960 11833
mp 36 12956 12961
intro 12962
gen 12963
gen 12964
gen 12965
mp 47 12947 12966
intro 12967
+ 17 193
= 12969 11735
imp 12970 37
imp 38 12971
all 12972
= 7325 1410
imp 12974 104
ind 38
subst 12499 1410 1 7359 1225
subst 2190 7325 1 12977 11754
intro 12978
mp 12975 12976 12979
= 11792 9
inj 25 8
law 12982
+ 112 6
= 12984 1
subst 12985 11735 9 12738 1225
= 1 12984
addS 17 1
law 12988
refl 12969
law 12990
subst 12987 12969 11792 12989 12991
subst 11795 12969 9 12986 12992
mp 12981 12983 12993
mp 36 1225 12994
intro 12995
intro 12996
gen 12997
mp 12973 12980 12998
gen 12999
gen 13000
mp 41 12968 13001
intro 13002
+ 112 18
= 13004 1
+ 12614 5
= 13006 1
+ 4662 1
+ 17 112
+ 13009 1
= 13010 5413
spec 4609 17 4610
spec 13011 1 13012
= 13006 13
spec 3124 5 3125
refl 19
law 13016
subst 13014 18 4662 13015 13017
subst 13007 13008 31 13013 13018
= 1 13006
+ 12614 1
= 13021 5412
spec 5437 5 5438
spec 13022 1 13023
subst 13020 19 20 13024 13017
subst 13005 19 31 13019 13025
gen 13026
gen 13027
gen 13028
mp 35 13003 13029
intro 13030
+ 17 13
+ 135 17
= 1 13033
spec 5437 1 5438
spec 4608 5 13035
refl 26
law 13037
subst 13034 26 13032 13036 13038
= 13004 113
refl 20
law 13041
subst 13040 8 13 4922 13042
subst 13005 13032 26 13039 13043
subst 13007 20 26 13044 13024
gen 13045
gen 13046
gen 13047
mp 30 13031 13048
intro 13049
+ 18 193
+ 17 11735
= 13051 13052
imp 21 13053
all 13054
+ 8 0
+ 5 1410
= 13056 13057
ind 21
+ 18 0
= 13060 1
= 18 25
= 1 7325
refl 1410
law 13064
subst 13063 1410 1 7359 13065
refl 8
law 13067
subst 13062 1 1410 13066 13068
add0 8
law 13070
subst 13061 8 13057 13069 13071
mp 13058 13059 13072
+ 12614 6
= 13074 1
s 19
s 13006
= 13077 1
s 20
s 13004
= 13080 1
+ 17 9
+ 112 12689
= 13083 113
= 1 11749
subst 13085 11735 9 12738 11765
refl 13082
law 13087
subst 13084 9 11735 13086 13088
= 1 13083
addS 17 8
law 13091
subst 13090 13082 13079 13092 13088
subst 13081 13082 13052 13089 13093
= 13077 193
refl 13076
law 13096
subst 13095 19 20 1225 13097
subst 13078 13079 13052 13094 13098
addS 18 1
law 13100
subst 13075 13076 13052 13099 13101
intro 13102
gen 13103
mp 13055 13073 13104
gen 13105
gen 13106
mp 24 13050 13107
intro 13108
= 11735 7295
imp 14 13110
all 13111
= 1410 2
ind 14
+ 0 5
= 1 13115
refl 2
law 13117
subst 13116 2 1 12519 13118
subst 12497 1 2 13119 7359
mp 13113 13114 13120
= 12689 1
s 13
= 1 7298
spec 11 1 1225
spec 10 5 13125
subst 13124 7295 13123 13126 7371
= 12689 193
refl 9
law 13129
subst 13128 8 13 1225 13130
subst 13122 13123 7295 13127 13131
subst 11750 9 7295 13132 12738
intro 13133
gen 13134
mp 13112 13121 13135
gen 13136
mp 16 13109 13137
intro 13138
+ 6 193
s 11735
= 13140 13141
imp 10 13142
all 13143
+ 193 0
= 13145 7356
ind 10
+ 6 0
= 13148 1
subst 11686 1 1410 13066 11711
add0 193
law 13151
subst 13149 193 7356 13150 13152
mp 13146 13147 13153
+ 168 6
= 13155 1
s 7
s 7301
= 13158 1
s 9
s 12689
= 13161 193
refl 13160
law 13163
subst 13162 9 11735 13086 13164
= 13158 193
refl 13157
law 13167
subst 13166 7 9 1225 13168
subst 13159 13160 13141 13165 13169
addS 6 1
law 13171
subst 13156 13157 13141 13170 13172
intro 13173
gen 13174
mp 13144 13154 13175
gen 13176
mp 12 13139 13177
intro 13178
+ 0 193
= 13180 193
imp 3 13181
all 13182
+ 0 0
= 13184 0
ind 3
add0 0
law 13187
mp 13185 13186 13188
+ 0 6
= 13190 1
s 2
s 13115
= 13193 193
refl 13192
law 13195
subst 13194 2 1 1225 13196
addS 0 1
law 13198
subst 13191 13192 193 13197 13199
intro 13200
gen 13201
mp 13183 13189 13202
mp 4 13179 13203"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ 0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n1)))))))) → (n1 = n0)))) :=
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
