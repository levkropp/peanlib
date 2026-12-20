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
  peanis_table% "v n2
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n1
+ 4 4
= 12 13
imp 14 8
all 15
imp 16 8
= 12 1
= 4 0
imp 18 19
+ 2 4
= 21 0
imp 22 8
all 23
imp 24 8
s 12
+ 26 4
= 27 0
imp 28 8
all 29
imp 30 8
* 0 4
+ 32 12
v n3
= 33 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 31 39
imp 40 8
imp 25 41
imp 42 8
imp 20 43
imp 44 8
= 12 6
imp 46 8
all 47
imp 48 8
imp 45 49
all 50
imp 17 51
imp 11 52
all 53
all 54"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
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
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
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
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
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
+ 17 315
= 432 671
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
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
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
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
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
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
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
imp 350 799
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
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
+ 117 849
+ 17 371
= 875 876
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
= 17 389
imp 884 89
all 885
imp 886 89
imp 887 393
imp 393 887
imp 889 89
imp 888 890
imp 891 89
imp 883 892
imp 892 883
imp 894 89
imp 893 895
imp 896 89
all 897
all 898
= 450 117
imp 900 89
all 901
imp 902 89
imp 458 657
imp 903 904
all 905
all 906
all 907
all 908
= 117 864
imp 910 89
all 911
imp 912 89
imp 868 913
imp 913 868
imp 915 89
imp 914 916
hyp
= 117 389
imp 919 89
all 920
imp 921 89
imp 922 89
imp 923 913
imp 913 923
imp 925 89
imp 924 926
spec 873 17 918
mp 924 918 918
intro 929
intro 930
mp 927 928 931
intro 932
dne 933
spec 873 1 918
mp 870 918 918
intro 936
intro 937
mp 872 935 938
intro 939
dne 940
mp 868 941 918
imp 393 922
imp 922 393
imp 944 89
imp 943 945
+ 17 849
+ 132 371
= 947 948
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 946 89
imp 955 956
imp 956 955
imp 958 89
imp 957 959
spec 898 1 918
spec 897 17 961
mp 957 918 918
intro 963
intro 964
mp 960 962 965
intro 966
dne 967
= 371 17
imp 969 89
all 970
imp 971 89
= 371 117
imp 973 89
all 974
imp 975 89
imp 458 883
imp 976 977
= 371 132
imp 979 89
all 980
imp 981 89
imp 657 883
imp 982 983
all 984
all 978
all 986
spec 908 359 918
spec 987 5 988
spec 985 1 989
spec 978 17 990
imp 887 972
imp 972 887
imp 993 89
imp 992 994
spec 402 5 918
mp 992 918 918
intro 997
intro 998
mp 995 996 999
intro 1000
dne 1001
mp 887 1002 918
mp 972 991 1003
+ 477 450
= 459 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 327 1012
= 1 132
imp 271 1014
= 339 477
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 338 1020
imp 1021 89
imp 303 1022
imp 1023 89
imp 1015 1024
imp 1025 89
+ 734 315
= 432 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1026 1034
all 1035
spec 554 17 918
spec 1036 5 1037
spec 1013 1 1038
mp 350 1039 918
mp 551 1004 1040
mp 955 968 1041
mp 944 918 918
intro 1043
intro 1044
mp 946 1042 1045
intro 1046
dne 1047
mp 922 1048 918
mp 393 942 1049
intro 1050
mp 923 934 1051
intro 1052
mp 914 918 1053
mp 869 918 918
intro 1055
intro 1056
mp 872 935 1057
intro 1058
dne 1059
mp 925 918 918
intro 1061
intro 1062
mp 927 928 1063
intro 1064
dne 1065
mp 913 1066 918
mp 943 918 918
intro 1068
intro 1069
mp 946 1042 1070
intro 1071
dne 1072
mp 393 1073 918
mp 922 1067 1074
intro 1075
mp 840 1060 1076
intro 1077
mp 915 1054 1078
intro 1079
mp 915 918 918
intro 1081
intro 1082
mp 917 1080 1083
intro 1084
dne 1085
mp 913 1086 918
intro 1087
gen 1088
intro 1089
intro 1090
gen 1091
gen 1092
intro 1093
+ 132 735
+ 117 737
= 1095 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
v n7
* 1104 5
+ 477 1105
* 1104 1
+ 132 1107
= 1106 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
v n8
* 1116 5
+ 734 1117
* 1116 1
+ 477 1119
= 1118 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
* 1104 281
+ 477 1128
= 1129 1108
imp 1130 89
all 1131
imp 1132 89
spec 1125 69 918
* 734 69
+ 132 1135
* 734 70
+ 117 1137
= 1136 1138
spec 1131 70 918
= 1129 1
* 734 17
* 1142 5
+ 132 1143
* 1104 117
* 1145 17
+ 477 1146
= 1147 1
+ 477 1142
= 1149 1
= 1095 1
* 1142 1
+ 117 1152
* 1145 5
+ 132 1154
= 1155 1
* 17 734
* 1 1157
+ 1158 117
* 1104 153
+ 132 1160
= 1 1161
= 1161 1
+ 117 1158
+ 1 132
= 133 1165
spec 15 117 918
spec 1166 1158 1167
= 1161 133
= 1160 1
* 1 17
* 734 1171
* 5 117
* 1104 1173
= 1174 1
* 1 1142
* 5 1145
= 1177 59
* 1 1104
= 1107 1179
spec 66 734 918
spec 1180 17 1181
refl 1176
law 1183
subst 1178 1142 1157 1182 1184
* 1 734
* 1186 17
* 5 1104
* 1188 1
* 5 1107
= 1189 1190
spec 86 1 918
spec 85 734 1192
spec 1191 17 1193
* 737 17
* 1105 117
* 1 117
= 1196 1197
spec 1180 1 1181
refl 1195
law 1200
subst 1198 737 1186 1199 1201
= 1 1196
* 1105 1
* 1104 59
= 1204 1205
* 1117 1
* 1116 59
= 1207 1208
all 1209
spec 86 734 918
spec 1210 1 1211
spec 1206 17 1212
subst 1203 1195 1172 1213 1201
subst 1175 1195 1187 1202 1214
subst 1175 1187 1176 1194 1215
subst 1175 1176 1158 1185 1216
= 1160 1107
= 315 1197
spec 66 17 918
spec 1219 1 1220
refl 1137
law 1222
subst 1218 70 1171 1221 1223
subst 1170 1172 1158 1217 1224
refl 1138
law 1226
subst 1169 1137 1158 1225 1227
subst 1163 1164 1159 1168 1228
subst 1162 1138 1159 1229 1227
= 1155 133
= 1154 1
* 1157 1
* 117 1104
* 1234 5
= 1235 1
* 17 1186
* 117 1188
= 1238 1
* 1171 734
* 1173 1
* 5 315
= 1241 1242
spec 85 17 1192
spec 1243 734 1244
* 70 734
* 153 1104
= 1247 1179
refl 1246
law 1249
subst 1248 70 1171 1221 1250
= 1 1247
* 153 1
* 117 59
= 1253 1254
* 448 1
* 132 59
= 1256 1257
all 1258
spec 86 17 918
spec 1259 1 1260
spec 1255 734 1261
subst 1252 1246 1237 1262 1250
subst 1239 1246 1240 1251 1263
subst 1239 1240 1158 1245 1264
* 17 737
* 117 1105
= 1267 315
refl 1266
law 1269
subst 1268 737 1186 1199 1270
* 1234 1
* 117 1107
= 1272 1273
spec 1259 734 1260
spec 1274 1 1275
subst 1236 1266 1237 1271 1276
subst 1236 1237 1158 1265 1277
= 1154 64
refl 1152
law 1280
subst 1279 1142 1157 1182 1281
subst 1232 1233 1158 1278 1282
refl 1153
law 1284
subst 1231 1152 1158 1283 1285
subst 1156 1164 1159 1168 1286
subst 1156 1159 1138 1230 1287
+ 132 64
= 1095 1289
= 1 1145
refl 1142
law 1292
subst 1291 1142 477 918 1293
refl 581
law 1295
subst 1290 477 1142 1294 1296
subst 1151 1153 1138 1288 1297
subst 1150 581 1138 1298 918
+ 477 1171
= 1147 1300
refl 1144
law 1302
subst 1301 1142 477 918 1303
subst 1148 580 1138 1299 1304
* 5 1157
+ 1306 132
= 1 1147
+ 132 1306
+ 477 1
+ 1 477
= 1310 1311
spec 15 132 918
spec 1312 1306 1313
= 1147 1310
= 1146 1
* 1157 5
* 1234 17
= 1318 1
* 5 734
* 17 1320
* 17 1104
* 117 1322
= 1323 1
* 5 17
* 1325 734
* 17 117
* 1327 1
* 17 315
= 1328 1329
all 1255
spec 86 5 918
spec 1331 17 1332
spec 1330 734 1333
* 69 734
* 281 1104
= 1336 1179
spec 1219 5 1220
refl 1335
law 1339
subst 1337 69 1325 1338 1340
= 1 1336
* 281 1
* 117 70
= 1343 1344
spec 1259 5 1260
spec 1345 734 1346
subst 1342 1335 1321 1347 1340
subst 1324 1335 1326 1341 1348
subst 1324 1326 1306 1334 1349
* 17 735
* 1104 17
* 117 1352
= 1353 315
spec 1180 5 1181
refl 1351
law 1356
subst 1354 735 1320 1355 1357
spec 1274 5 1275
subst 1319 1351 1321 1358 1359
subst 1319 1321 1306 1350 1360
= 1146 1171
refl 1143
law 1363
subst 1362 1142 1157 1182 1364
subst 1316 1317 1306 1361 1365
subst 1315 1143 1306 1366 1303
subst 1148 1309 1307 1314 1367
subst 1308 1144 1307 1368 1303
= 1129 1310
= 1128 1
* 734 1325
* 1104 1327
= 1373 1
* 5 1142
* 17 1145
= 1376 70
refl 1375
law 1378
subst 1377 1142 1157 1182 1379
* 1320 17
* 1322 1
* 17 1107
= 1382 1383
spec 1331 734 1332
spec 1384 17 1385
* 735 17
* 1352 117
= 1388 1197
refl 1387
law 1390
subst 1389 735 1320 1355 1391
= 1 1388
* 1352 1
* 1104 70
= 1394 1395
spec 1210 5 1211
spec 1396 17 1397
subst 1393 1387 1372 1398 1391
subst 1374 1387 1381 1392 1399
subst 1374 1381 1375 1386 1400
subst 1374 1375 1306 1380 1401
= 1128 1107
refl 1135
law 1404
subst 1403 69 1325 1338 1405
subst 1371 1372 1306 1402 1406
refl 1136
law 1408
subst 1370 1135 1306 1407 1409
subst 1141 1309 1307 1314 1410
subst 1141 1307 1144 1369 1411
subst 1141 1144 1138 1305 1412
mp 1139 1140 1413
intro 1414
mp 1133 1134 1415
intro 1416
mp 1127 918 1417
intro 1418
gen 1419
mp 584 918 1420
intro 1421
dne 1422
mp 1115 918 1423
intro 1424
gen 1425
mp 587 918 1426
intro 1427
dne 1428
mp 1103 918 1429
intro 1430
gen 1431
mp 902 918 1432
intro 1433
dne 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
mp 909 1094 1441
intro 1442
spec 402 1 918
mp 399 918 918
intro 1445
intro 1446
mp 401 1444 1447
intro 1448
dne 1449
+ 0 371
= 947 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 397
spec 446 359 918
spec 1459 1 1460
= 875 1451
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
+ 117 371
= 947 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 875 948
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
+ 132 849
= 1484 876
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 883
imp 1483 1492
= 1484 1469
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 883 1491
imp 1500 1501
all 1502
all 1503
spec 669 359 918
spec 1504 1 1505
spec 1503 5 1506
spec 1493 0 1507
imp 1491 955
imp 883 1476
all 1510
spec 470 359 918
spec 1511 5 1512
spec 1509 1 1513
mp 883 1514 918
mp 1476 1508 1515
imp 397 1458
spec 600 359 918
spec 1517 5 1518
mp 972 1519 1003
mp 1468 1516 1520
mp 1458 1461 1521
mp 397 1450 1522
intro 1523
mp 888 918 1524
mp 993 918 918
intro 1526
intro 1527
mp 995 996 1528
intro 1529
dne 1530
spec 1459 5 1460
+ 477 849
= 1533 1469
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
= 1533 876
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 883 1547
imp 1540 1548
all 1549
spec 1504 5 1505
spec 1550 1 1551
spec 1502 0 1552
spec 1511 1 1512
spec 1510 5 1554
mp 1476 1555 1515
mp 883 1553 1556
spec 1517 1 1518
mp 398 918 918
intro 1559
intro 1560
mp 401 1444 1561
intro 1562
dne 1563
mp 393 1564 918
mp 397 1558 1565
mp 1458 1557 1566
mp 1468 1532 1567
mp 972 1531 1568
intro 1569
mp 889 1525 1570
intro 1571
intro 1572
mp 893 918 1573
imp 887 89
+ 51 849
= 1576 876
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
+ 51 371
= 875 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
= 1484 1584
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1583 1491
imp 1598 1599
spec 1550 51 1551
spec 1600 1 1601
imp 360 333
= 372 117
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 370 1608
imp 1609 89
imp 366 1610
imp 1611 89
imp 1603 1612
imp 1613 89
imp 1614 89
all 1615
imp 824 89
all 1617
imp 1618 89
spec 354 5 918
spec 1619 359 1620
imp 360 313
= 372 132
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 370 1627
imp 1628 89
imp 366 1629
imp 1630 89
imp 1622 1631
imp 1632 89
imp 1633 384
all 1634
imp 923 1635
imp 1635 923
imp 1637 89
imp 1636 1638
spec 847 17 918
mp 1636 918 918
intro 1641
intro 1642
mp 1639 1640 1643
intro 1644
dne 1645
mp 923 1646 918
spec 1634 1 1647
mp 1614 1648 918
spec 1510 17 1554
+ 477 371
= 947 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1633 1658
spec 1036 359 1037
spec 1659 1 1660
mp 1614 1661 918
mp 955 1650 1662
subst 1547 1 51 1649 1663
mp 1598 918 1664
intro 1665
gen 1666
mp 1616 1621 1667
intro 1668
dne 1669
mp 1591 1602 1670
= 947 1584
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
spec 1510 51 1554
imp 383 89
all 1680
spec 354 1 918
spec 353 359 1682
imp 1614 384
all 1684
imp 1575 1685
imp 1685 1575
imp 1687 89
imp 1686 1688
spec 847 5 918
mp 1686 918 918
intro 1691
intro 1692
mp 1689 1690 1693
intro 1694
dne 1695
imp 922 887
imp 887 922
imp 1698 89
imp 1697 1699
mp 1698 918 918
intro 1701
intro 1702
mp 1700 918 1703
intro 1704
dne 1705
mp 887 1706 918
mp 922 918 1707
intro 1708
mp 1575 1696 1709
spec 1684 1 1710
mp 383 1711 918
imp 1614 955
+ 477 315
= 432 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 824 1721
all 1722
spec 554 5 918
spec 1723 359 1724
spec 1713 1 1725
mp 383 1726 918
mp 1476 1555 1727
subst 1491 1 51 1712 1728
mp 1591 918 1729
intro 1730
gen 1731
mp 1681 1683 1732
intro 1733
dne 1734
mp 1678 1679 1735
mp 1583 1671 1736
mp 883 918 1737
intro 1738
+ 0 849
= 1740 876
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
= 1484 1451
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1747 1491
imp 1754 1755
spec 1550 0 1551
spec 1756 1 1757
mp 1468 1758 1520
spec 1510 0 1554
mp 888 918 918
intro 1761
intro 1762
mp 891 918 1763
intro 1764
dne 1765
mp 887 1766 918
mp 393 1564 1767
mp 397 1558 1768
mp 1458 1760 1769
mp 1747 1759 1770
mp 883 918 1771
intro 1772
mp 1575 1739 1773
intro 1774
dne 1775
intro 1776
mp 894 1574 1777
intro 1778
gen 1779
gen 1780
mp 899 1443 1781
intro 1782
imp 360 196
+ 849 1
= 1785 17
imp 1786 89
imp 370 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 366 1792
imp 1793 89
imp 1784 1794
imp 1795 89
imp 1796 89
all 1797
spec 311 1 918
spec 310 359 1799
= 17 864
imp 1801 89
all 1802
imp 1803 89
= 17 850
spec 911 5 918
* 359 17
+ 1807 51
= 1 1808
= 1808 1
imp 360 271
+ 1807 1
= 1812 117
imp 1813 89
imp 370 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 366 1819
imp 1820 89
imp 1811 1821
imp 1822 89
imp 360 270
* 359 117
+ 1825 1
= 1826 132
imp 1827 89
imp 370 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 366 1833
imp 1834 89
imp 1824 1835
imp 1836 89
imp 1633 1813
imp 1837 1838
= 1812 477
imp 1840 89
imp 370 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 366 1846
imp 1847 89
imp 1811 1848
imp 1849 89
imp 360 1014
= 372 477
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 370 1856
imp 1857 89
imp 366 1858
imp 1859 89
imp 1851 1860
imp 1861 89
= 1785 132
imp 1862 1863
imp 1850 1864
all 1865
= 282 734
imp 1867 89
imp 280 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 276 1873
imp 1874 89
imp 272 1875
imp 1876 89
= 1 477
imp 270 1878
= 316 734
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 255 1884
imp 1885 89
imp 276 1886
imp 1887 89
imp 1879 1888
imp 1889 89
= 256 477
imp 1890 1891
imp 1877 1892
all 1893
all 1894
spec 542 17 918
spec 1895 359 1896
spec 1866 5 1897
spec 1839 1 1898
mp 1823 1899 918
mp 1614 1900 918
= 1808 1812
refl 1
law 1903
subst 361 1 51 1649 1904
refl 850
law 1906
subst 1902 51 1 1905 1907
subst 1810 1785 17 1901 1908
subst 1809 850 17 1909 1907
mp 1805 1806 1910
intro 1911
mp 913 918 1912
intro 1913
gen 1914
mp 1616 1621 1915
intro 1916
dne 1917
mp 1804 918 1918
intro 1919
gen 1920
mp 1798 1800 1921
intro 1922
dne 1923
intro 1924
mp 869 918 1925
refl 5
law 1927
subst 333 5 864 918 1928
spec 862 1 918
subst 840 864 5 1929 1930
mp 1575 918 1931
intro 1932
gen 1933
mp 867 918 1934
intro 1935
dne 1936
intro 1937
mp 870 1926 1938
intro 1939
gen 1940
mp 874 1783 1941
intro 1942
spec 856 1 918
imp 861 855
imp 855 861
imp 1946 89
imp 1945 1947
spec 402 864 918
mp 1945 918 918
intro 1950
intro 1951
mp 1948 1949 1952
intro 1953
dne 1954
mp 861 1955 918
mp 855 1944 1956
intro 1957
gen 1958
mp 863 1943 1959
intro 1960
= 371 1808
imp 1962 89
spec 853 5 918
spec 1963 1 1964
mp 851 1965 918
mp 89 918 1966
intro 1967
gen 1968
mp 853 918 1969
intro 1970
dne 1971
intro 1972
gen 1973
mp 857 1961 1974
intro 1975
imp 209 89
s 1808
+ 1978 1
= 1979 1808
imp 1980 89
all 1981
imp 1982 89
spec 186 850 918
+ 1808 1
= 1985 1808
imp 1986 89
all 1987
imp 1988 89
+ 1825 51
s 1990
+ 1991 1
= 1992 1990
imp 1993 89
all 1994
imp 1995 89
+ 1990 1
= 1997 5
imp 1998 89
all 1999
imp 2000 89
= 1992 5
imp 2002 89
all 2003
imp 2004 89
imp 2001 2005
imp 1996 2006
* 359 132
+ 2008 51
s 2009
+ 2010 1
= 2011 17
imp 2012 89
all 2013
imp 2014 89
= 2011 5
imp 2016 89
all 2017
imp 2018 89
imp 113 2019
imp 2015 2020
all 2021
s 850
spec 130 2023 918
spec 2022 850 2024
spec 2007 850 2025
* 359 173
+ 2027 1
= 2028 1808
imp 2029 89
all 2030
imp 2031 89
= 1979 2027
imp 2033 89
all 2034
imp 2035 89
* 359 233
= 1992 2037
imp 2038 89
all 2039
imp 2040 89
+ 2037 1
= 2042 5
imp 2043 89
all 2044
imp 2045 89
imp 2046 2005
imp 2041 2047
* 359 6
spec 2022 2049 2024
spec 2048 850 2050
= 2023 2049
= 1978 1
imp 2053 2005
spec 115 2023 918
spec 2054 2049 2055
+ 5 5
+ 51 2057
+ 51 2058
= 1 2027
= 2027 1
+ 51 51
+ 51 5
* 2062 2063
+ 51 17
* 2062 2065
= 2066 1
+ 2063 2063
+ 2065 2065
= 2069 1
+ 5 2063
+ 51 2071
+ 17 2065
+ 51 2073
= 2074 221
+ 17 221
+ 51 25
= 2076 2077
+ 117 8
+ 5 118
= 2079 2080
all 2081
spec 34 5 918
spec 2082 51 2083
spec 2078 5 2084
refl 2072
law 2086
subst 2075 2071 2058 2085 2087
+ 2065 1
= 2089 2077
+ 2063 1
+ 51 8
= 2091 2092
all 2093
spec 23 51 918
spec 2094 5 2095
spec 2090 2063 2096
subst 2070 2072 2059 2088 2097
* 51 2063
+ 2099 2099
* 51 2065
+ 2101 2101
= 2102 1
+ 2063 2099
+ 2065 2101
= 2105 2089
= 2101 1
* 51 51
* 51 5
+ 2108 2109
* 51 17
+ 2108 2111
= 2112 1
+ 51 2109
+ 51 2111
= 2115 221
spec 56 5 918
refl 2114
law 2118
subst 2116 2109 5 2117 2119
+ 1 2111
= 2112 2121
spec 56 51 918
refl 2110
law 2124
subst 2122 2108 51 2123 2125
subst 2113 2114 2063 2120 2126
* 51 221
+ 2108 55
= 2128 2129
* 51 8
+ 2109 55
= 2131 2132
all 2133
spec 74 51 918
spec 2134 51 2135
spec 2130 5 2136
subst 2107 2110 2063 2127 2137
refl 2104
law 2139
subst 2106 2099 2063 2138 2140
+ 1 2101
= 2102 2142
refl 2100
law 2144
subst 2143 2099 2063 2138 2145
subst 2103 2104 2068 2141 2146
* 2062 1
+ 55 55
= 2148 2149
* 2063 1
+ 55 59
= 2151 2152
all 2153
spec 80 51 918
spec 2154 51 2155
spec 2150 2063 2156
subst 2067 2100 2068 2147 2157
subst 2067 2068 2059 2098 2158
* 2062 6
* 2062 173
= 2161 2148
= 173 1
+ 5 51
= 25 42
spec 15 5 918
spec 2165 51 2166
+ 17 51
= 1 2168
= 2168 1
+ 5 0
s 2171
+ 17 0
s 2173
= 2174 198
add0 5
law 2176
refl 2172
law 2178
subst 2175 2171 5 2177 2179
addS 5 0
law 2181
subst 2170 2172 6 2180 2182
refl 2164
law 2184
subst 2169 2164 6 2183 2185
subst 2163 2164 2063 2167 2186
refl 2160
law 2188
subst 2162 6 2063 2187 2189
* 1 173
= 2027 2191
= 1 2062
= 2062 1
+ 51 0
s 2195
= 2196 198
add0 51
law 2198
refl 2196
law 2200
subst 2197 2195 51 2199 2201
addS 51 0
law 2203
subst 2194 2196 359 2202 2204
refl 2062
law 2206
subst 2193 2062 359 2205 2207
refl 2049
law 2209
subst 2192 359 2062 2208 2210
subst 2061 2160 2064 2190 2211
subst 2061 2064 2059 2159 2212
subst 2060 2049 2059 2213 2210
+ 2058 51
+ 17 17
+ 51 2216
+ 2217 51
= 2218 1
+ 2057 51
+ 51 2220
+ 2216 51
+ 51 2222
= 2223 221
= 2222 1
+ 5 2164
+ 17 2168
= 2227 25
refl 2226
law 2229
subst 2228 2164 2063 2167 2230
+ 2216 1
+ 17 25
= 2232 2233
= 164 2079
all 2235
spec 23 5 918
spec 2236 5 2237
spec 2234 51 2238
subst 2225 2226 2071 2231 2239
subst 2225 2071 2058 2085 2240
refl 2221
law 2242
subst 2224 2220 2058 2241 2243
+ 2217 1
+ 51 2232
= 2245 2246
spec 2094 2057 2095
spec 2247 51 2248
subst 2219 2221 2059 2244 2249
s 2058
= 1 2218
+ 2058 0
s 2253
+ 2217 0
s 2255
= 2256 198
add0 2058
law 2258
refl 2254
law 2260
subst 2257 2253 2058 2259 2261
addS 2058 0
law 2263
subst 2219 2254 2251 2262 2264
refl 2215
law 2266
subst 2252 2215 2251 2265 2267
= 1978 198
+ 1 51
= 1808 2270
= 1807 1
* 2062 5
* 2062 17
= 2274 1
+ 2109 2109
+ 2111 2111
= 2277 1
+ 5 2109
+ 17 2111
= 2280 25
refl 2279
law 2282
subst 2281 2109 5 2117 2283
= 2277 2121
refl 2276
law 2286
subst 2285 2109 5 2117 2287
subst 2278 2279 2057 2284 2288
spec 2150 5 2156
subst 2275 2276 2057 2289 2290
= 1807 1171
refl 849
law 2293
subst 2292 359 2062 2208 2294
subst 2272 2273 2057 2291 2295
subst 2271 849 2057 2296 1907
subst 1810 2220 2058 2241 2297
refl 2023
law 2299
subst 2269 850 2058 2298 2300
subst 2053 2251 2215 2268 2301
subst 2053 2215 2059 2250 2302
subst 2053 2059 2049 2214 2303
mp 2052 2056 2304
mp 2036 2051 2305
= 1785 1808
imp 2307 89
all 2308
imp 2309 89
= 2028 849
imp 2311 89
all 2312
imp 2313 89
= 2042 1807
imp 2315 89
all 2316
imp 2317 89
= 1812 5
imp 2319 89
all 2320
imp 2321 89
imp 2322 2046
imp 2318 2323
* 359 475
+ 2325 1
= 2326 17
imp 2327 89
all 2328
imp 2329 89
= 2326 5
imp 2331 89
all 2332
imp 2333 89
imp 113 2334
imp 2330 2335
all 2336
spec 130 2049 918
spec 2337 371 2338
spec 2324 850 2339
+ 359 1
= 2341 359
imp 2342 89
all 2343
imp 2344 89
= 498 5
imp 2346 89
all 2347
imp 2348 89
= 2042 849
imp 2350 89
all 2351
imp 2352 89
imp 2349 2353
imp 2345 2354
= 1812 849
imp 2356 89
all 2357
imp 2358 89
imp 113 2359
imp 2345 2360
all 2361
= 2341 117
imp 2363 89
all 2364
imp 2365 89
= 1812 153
imp 2367 89
all 2368
imp 2369 89
imp 113 2370
imp 2366 2371
all 2372
all 2373
spec 162 359 918
spec 2374 359 2375
spec 2362 6 2376
spec 2355 1 2377
spec 97 359 918
mp 2345 2378 2379
spec 473 1 918
spec 472 5 2381
mp 1977 2382 918
mp 191 2380 2383
mp 2314 2340 2384
= 849 1
imp 2386 2322
spec 115 371 918
spec 2387 850 2388
mp 851 2389 918
mp 2310 2385 2390
mp 2032 2306 2391
mp 1983 2026 2392
spec 97 850 918
mp 1989 2393 2394
mp 1983 1984 2395
mp 89 918 2396
intro 2397
s 1807
+ 2399 1
= 2400 1807
imp 2401 89
all 2402
imp 2403 89
spec 186 849 918
= 1812 1807
imp 2406 89
all 2407
imp 2408 89
s 1825
+ 2410 1
= 2411 1825
imp 2412 89
all 2413
imp 2414 89
= 1826 5
imp 2416 89
all 2417
imp 2418 89
= 2411 5
imp 2420 89
all 2421
imp 2422 89
imp 2419 2423
imp 2415 2424
s 2008
+ 2426 1
= 2427 17
imp 2428 89
all 2429
imp 2430 89
= 2427 5
imp 2432 89
all 2433
imp 2434 89
imp 113 2435
imp 2431 2436
all 2437
s 849
spec 130 2439 918
spec 2438 849 2440
spec 2425 849 2441
= 1785 1807
imp 2443 89
all 2444
imp 2445 89
= 2400 849
imp 2447 89
all 2448
imp 2449 89
= 2411 1807
imp 2451 89
all 2452
imp 2453 89
imp 2322 2423
imp 2454 2455
spec 2438 371 2440
spec 2456 849 2457
= 2439 371
= 2399 1
imp 2460 2423
spec 115 2439 918
spec 2461 371 2462
= 1 849
refl 371
law 2465
subst 2464 371 850 918 2466
subst 1809 850 2058 2298 1907
s 2057
= 1 2222
+ 2057 0
s 2471
+ 2216 0
s 2473
= 2474 198
add0 2057
law 2476
refl 2472
law 2478
subst 2475 2471 2057 2477 2479
addS 2057 0
law 2481
subst 2225 2472 2469 2480 2482
refl 2220
law 2484
subst 2470 2220 2469 2483 2485
= 2399 198
refl 2439
law 2488
subst 2487 849 2057 2296 2489
subst 2460 2469 2220 2486 2490
subst 2460 2220 2058 2241 2491
subst 2460 2058 850 2468 2492
subst 2460 850 371 2467 2493
mp 2459 2463 2494
mp 2450 2458 2495
spec 2362 1 2376
spec 2361 5 2497
mp 2345 2498 2379
mp 209 2499 918
mp 2446 2496 2500
mp 2404 2442 2501
spec 97 849 918
mp 2409 2502 2503
mp 2404 2405 2504
mp 89 918 2505
intro 2506
mp 1977 2398 2507
intro 2508
dne 2509
intro 2510
gen 2511
gen 2512
mp 854 1976 2513
intro 2514
imp 1614 385
spec 387 5 918
spec 2516 1 2517
mp 383 2518 918
imp 196 972
imp 972 196
imp 2521 89
imp 2520 2522
imp 196 976
imp 976 196
imp 2525 89
imp 2524 2526
imp 2527 89
imp 1614 2528
= 70 132
imp 2530 89
all 2531
imp 2532 89
imp 196 2533
imp 2533 196
imp 2535 89
imp 2534 2536
imp 2537 89
imp 824 2538
all 2539
spec 802 5 918
spec 2540 359 2541
spec 2529 1 2542
mp 383 2543 918
mp 2520 918 918
intro 2545
intro 2546
mp 2523 2544 2547
intro 2548
dne 2549
mp 196 2550 918
mp 972 1531 2551
mp 887 918 2552
intro 2553
mp 197 2519 2554
intro 2555
gen 2556
intro 2557
mp 843 918 2558
= 0 51
= 221 51
imp 2561 89
all 2562
imp 2563 89
= 0 1
imp 2565 89
imp 225 2566
spec 194 0 918
spec 2567 51 2568
spec 231 0 918
mp 2564 2569 2570
spec 1684 1 918
mp 383 2572 918
imp 1614 196
all 2574
imp 887 2575
imp 2575 887
imp 2577 89
imp 2576 2578
spec 838 5 918
mp 2576 918 918
intro 2581
intro 2582
mp 2579 2580 2583
intro 2584
dne 2585
mp 887 2586 918
spec 2574 1 2587
mp 383 2588 918
subst 361 1 0 2589 1904
subst 2565 1 51 2573 2590
mp 2560 2571 2591
mp 89 918 2592
intro 2593
gen 2594
mp 1681 1683 2595
intro 2596
dne 2597
intro 2598
intro 2599
mp 844 2559 2600
intro 2601
gen 2602
mp 848 2515 2603
intro 2604
+ 117 69
+ 0 70
= 2606 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 350 196
all 2615
imp 225 2616
imp 2614 2617
spec 830 1 918
spec 829 0 2619
spec 2618 359 2620
mp 1458 2621 1566
= 2062 359
spec 364 51 918
= 1 359
refl 359
law 2626
subst 2625 359 2062 2208 2627
mp 2623 2624 2628
intro 2629
mp 366 2622 2630
intro 2631
mp 834 918 2632
spec 2574 1 918
mp 383 2634 918
subst 1491 1 0 2635 1728
mp 1468 918 2636
intro 2637
gen 2638
mp 1681 1683 2639
intro 2640
dne 2641
mp 1458 1461 2642
mp 397 1450 2643
intro 2644
mp 835 2633 2645
intro 2646
gen 2647
mp 839 2605 2648
intro 2649
= 498 17
imp 2651 89
all 2652
imp 2653 89
= 174 132
imp 2655 89
all 2656
imp 2657 89
imp 280 109
imp 2658 2659
imp 657 2660
all 2661
spec 647 5 918
spec 2662 1 2663
spec 645 17 2664
+ 477 153
= 2666 544
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
+ 734 450
= 449 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
+ 734 448
= 2682 451
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 458
imp 2681 2690
+ 117 735
+ 17 737
= 2692 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
= 1095 2693
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2700 2707
imp 1103 2708
all 2709
all 2710
spec 669 5 918
spec 2711 1 2712
spec 667 117 2713
spec 2691 17 2714
imp 270 1014
= 316 477
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 255 2721
imp 2722 89
imp 276 2723
imp 2724 89
imp 2716 2725
imp 2726 89
= 459 2674
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2727 2734
imp 271 1878
= 339 734
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 338 2741
imp 2742 89
imp 303 2743
imp 2744 89
imp 2736 2745
imp 2746 89
+ 1104 315
= 432 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2747 2755
all 2756
spec 554 117 918
spec 2757 5 2758
spec 2735 1 2759
mp 824 2760 918
mp 1721 2715 2761
mp 2673 2762 918
mp 551 2665 2763
mp 821 918 918
intro 2765
intro 2766
mp 823 918 2767
intro 2768
dne 2769
= 221 233
imp 2771 89
all 2772
imp 2773 89
= 221 475
imp 2775 89
all 2776
imp 2777 89
= 476 5
imp 2779 89
all 2780
imp 2781 89
imp 2782 225
imp 2778 2783
imp 113 225
imp 303 2785
all 2786
spec 130 51 918
spec 2787 173 2788
spec 2784 5 2789
= 2 117
imp 2791 89
all 2792
imp 2793 89
imp 102 231
spec 180 0 918
spec 2795 17 2796
spec 102 17 918
mp 2794 2797 2798
mp 2774 2790 2799
mp 2654 2800 918
mp 303 2770 2801
mp 338 918 918
intro 2803
intro 2804
mp 819 2802 2805
intro 2806
dne 2807
mp 338 2764 2808
mp 2654 2809 918
intro 2810
gen 2811
intro 2812
intro 2813
gen 2814
gen 2815
gen 2816
mp 831 2650 2817
intro 2818
+ 132 153
= 2820 433
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
+ 0 450
= 459 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 421
spec 446 5 918
spec 2836 17 2837
+ 477 448
= 2839 451
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
+ 17 568
= 2847 581
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 657 2854
all 2855
spec 470 5 918
spec 2856 1 2857
spec 468 17 2858
mp 551 2859 1040
subst 2846 1 0 918 2860
mp 2827 2838 2861
intro 2862
mp 795 918 2863
imp 270 196
= 316 0
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 255 2870
imp 2871 89
imp 276 2872
imp 2873 89
imp 2865 2874
imp 2875 89
imp 2876 89
all 2877
imp 787 89
all 2879
imp 2880 89
spec 354 0 918
spec 2881 5 2882
= 117 0
imp 2884 196
= 221 132
imp 2886 89
all 2887
imp 2888 89
+ 450 5
= 2890 0
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 280 2895
imp 2896 89
imp 2889 2897
imp 2898 89
imp 2885 2899
imp 2900 89
imp 2901 196
spec 789 17 918
spec 2902 1 2903
mp 2876 2904 918
= 2839 2828
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 109
imp 109 2912
imp 2914 89
imp 2913 2915
= 17 132
imp 2884 2917
= 498 132
imp 2919 89
all 2920
imp 2921 89
+ 450 117
= 2923 477
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2889 2930
imp 2931 89
imp 2918 2932
imp 2933 89
+ 734 568
+ 0 571
= 2935 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 519
imp 519 2943
imp 2945 89
imp 2944 2946
imp 2947 89
imp 2901 2948
imp 2934 2949
= 5 477
imp 698 2951
= 709 734
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 708 2957
imp 2958 89
imp 704 2959
imp 2960 89
imp 2952 2961
imp 2962 89
imp 698 196
= 722 0
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 512 2969
imp 2970 89
imp 704 2971
imp 2972 89
imp 2964 2973
imp 2974 89
+ 1104 735
+ 0 737
= 2976 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 109
imp 109 2984
imp 2986 89
imp 2985 2987
imp 2988 89
imp 2975 2989
imp 2963 2990
all 2991
= 477 0
= 5 734
imp 2993 2994
= 221 734
imp 2996 89
all 2997
imp 2998 89
= 174 734
imp 3000 89
all 3001
imp 3002 89
+ 737 17
= 3004 1104
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
imp 2999 3011
imp 3012 89
imp 2995 3013
imp 3014 89
imp 2993 333
= 7 734
imp 3017 89
all 3018
imp 3019 89
+ 737 5
= 3021 117
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 2999 3028
imp 3029 89
imp 3016 3030
imp 3031 89
+ 1116 1105
= 3033 1108
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 109
imp 109 3040
imp 3042 89
imp 3041 3043
imp 3044 89
imp 3032 3045
imp 3015 3046
all 3047
all 3048
= 734 0
imp 3050 699
= 221 1104
imp 3052 89
all 3053
imp 3054 89
= 174 1104
imp 3056 89
all 3057
imp 3058 89
+ 1107 17
= 3060 132
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3055 3067
imp 3068 89
imp 3051 3069
imp 3070 89
imp 3050 333
= 7 1104
imp 3073 89
all 3074
imp 3075 89
+ 1107 5
= 3077 117
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 3055 3084
imp 3085 89
imp 3072 3086
imp 3087 89
+ 477 1117
+ 132 1119
= 3089 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 109
imp 109 3097
imp 3099 89
imp 3098 3100
imp 3101 89
imp 3088 3102
imp 3071 3103
all 3104
all 3105
all 3106
spec 756 17 918
spec 3107 117 3108
spec 3049 0 3109
spec 2992 5 3110
spec 2950 1 3111
mp 770 3112 918
mp 2876 3113 918
mp 2913 918 918
intro 3115
intro 3116
mp 2916 3114 3117
intro 3118
dne 3119
= 315 132
imp 3121 89
all 3122
imp 3123 89
= 450 5
imp 3125 89
all 3126
imp 3127 89
= 2847 2936
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3128 3135
spec 600 17 918
spec 3136 117 3137
mp 3124 3138 918
mp 2912 3120 3139
subst 519 1 0 2905 3140
mp 271 918 3141
intro 3142
gen 3143
mp 2878 2883 3144
intro 3145
dne 3146
intro 3147
mp 796 2864 3148
intro 3149
intro 3150
gen 3151
gen 3152
gen 3153
mp 803 2819 3154
intro 3155
= 0 0
imp 271 3157
+ 70 0
= 3159 0
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 303 3164
imp 3165 89
imp 303 3166
imp 3167 89
imp 3158 3168
imp 3169 89
= 759 0
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 642 3175
imp 3176 89
imp 276 3177
imp 3178 89
imp 272 3179
imp 3180 89
imp 2876 109
imp 3181 3182
imp 2884 271
+ 450 17
= 3185 0
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 2658 3190
imp 3191 89
imp 2889 3192
imp 3193 89
imp 3184 3194
imp 3195 89
imp 2901 109
imp 3196 3197
all 3198
all 3183
all 3200
spec 775 0 918
spec 3201 5 3202
spec 3199 1 3203
spec 3183 0 3204
mp 787 3205 918
refl 0
law 3207
intro 3208
mp 3158 918 3209
mp 303 918 918
* 5 0
+ 3212 0
= 3213 0
spec 3161 0 918
* 17 0
+ 3216 0
= 3217 1
+ 0 0
add0 0
law 3220
+ 1 0
= 3217 3222
mul0 5
law 3224
refl 3213
law 3226
subst 3223 3212 0 3225 3227
subst 3218 3219 0 3221 3228
mp 3214 3215 3229
intro 3230
mp 3163 3211 3231
intro 3232
intro 3233
mp 3167 3210 3234
intro 3235
mp 3170 3206 3236
intro 3237
gen 3238
gen 3239
mp 790 3156 3240
intro 3241
imp 270 89
imp 2922 761
imp 3244 89
= 3185 477
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 2658 3250
imp 3251 89
= 117 17
imp 502 3247
imp 3254 89
imp 3253 89
imp 109 3256
= 476 477
imp 3258 89
all 3259
imp 3260 89
+ 448 117
= 3262 477
imp 3263 89
imp 3261 3264
imp 3265 89
+ 478 1
= 3267 734
imp 3268 89
all 3269
imp 3270 89
* 477 17
+ 3272 132
= 3273 734
imp 3274 89
imp 3271 3275
imp 3276 89
+ 568 1
= 3278 734
imp 3279 89
imp 3020 3280
imp 3281 89
= 132 1
imp 3283 89
imp 37 3284
imp 3285 89
imp 3282 3286
imp 3277 3287
s 734
+ 3289 1
= 3290 1104
imp 3291 89
all 3292
imp 3293 89
* 734 117
+ 3295 477
= 3296 1104
imp 3297 89
imp 3294 3298
imp 3299 89
+ 735 1
= 3301 1104
imp 3302 89
imp 3076 3303
imp 3304 89
= 477 1
imp 3306 89
imp 518 3307
imp 3308 89
imp 3305 3309
imp 3300 3310
all 3311
= 498 1116
imp 3313 89
all 3314
imp 3315 89
* 1104 132
+ 3317 17
= 3318 1116
imp 3319 89
imp 3316 3320
imp 3321 89
= 7 1116
imp 3323 89
all 3324
imp 3325 89
+ 1105 1
= 3327 1116
imp 3328 89
imp 3326 3329
imp 3330 89
= 132 5
imp 3332 520
imp 3333 89
imp 3331 3334
imp 3322 3335
all 3336
all 3337
v n9
= 498 3339
imp 3340 89
all 3341
imp 3342 89
* 1116 117
+ 3344 17
= 3345 3339
imp 3346 89
imp 3343 3347
imp 3348 89
= 7 3339
imp 3350 89
all 3351
imp 3352 89
+ 1117 1
= 3354 3339
imp 3355 89
imp 3353 3356
imp 3357 89
imp 3358 522
imp 3349 3359
all 3360
all 3361
all 3362
v n10
= 504 3364
imp 3365 89
imp 502 3366
imp 3367 89
= 513 3364
imp 3369 89
imp 512 3370
imp 3371 89
imp 3372 522
imp 3368 3373
all 3374
all 3375
all 3376
all 3377
spec 529 477 918
spec 3378 132 3379
spec 3363 5 3380
spec 3338 117 3381
spec 3312 1 3382
spec 3288 17 3383
mp 3266 3384 918
mp 3255 3385 918
mp 3253 918 918
intro 3387
intro 3388
mp 3257 3386 3389
intro 3390
dne 3391
intro 3392
mp 502 918 918
mp 3246 3394 918
intro 3395
mp 3255 3393 3396
mp 3253 918 3397
intro 3398
gen 3399
mp 3248 918 3400
intro 3401
dne 3402
intro 3403
mp 3249 918 918
intro 3405
intro 3406
mp 3251 918 3407
intro 3408
dne 3409
mp 3249 3404 3410
intro 3411
mp 2658 918 918
intro 3413
intro 3414
mp 3251 918 3415
intro 3416
dne 3417
mp 2658 3412 3418
intro 3419
= 5 132
imp 2884 3421
imp 2889 3252
imp 3423 89
imp 3422 3424
mp 3423 918 918
intro 3426
intro 3427
mp 3425 918 3428
intro 3429
dne 3430
= 0 117
imp 3432 89
= 2 132
imp 3434 89
all 3435
imp 3436 89
imp 2566 225
imp 102 3438
spec 215 0 918
spec 3439 117 3440
spec 102 117 918
mp 3437 3441 3442
subst 196 0 117 918 3208
mp 2884 918 3444
intro 3445
mp 3433 3443 3446
mp 2889 3431 3447
mp 3252 3420 3448
intro 3449
mp 2922 918 918
mp 760 3451 918
intro 3452
mp 3245 3450 3453
mp 37 918 3454
intro 3455
gen 3456
mp 762 918 3457
intro 3458
dne 3459
intro 3460
mp 763 918 918
intro 3462
intro 3463
mp 765 918 3464
intro 3465
dne 3466
mp 763 3461 3467
intro 3468
mp 642 918 918
intro 3470
intro 3471
mp 765 918 3472
intro 3473
dne 3474
mp 642 3469 3475
intro 3476
mp 767 918 918
intro 3478
intro 3479
mp 769 918 3480
intro 3481
dne 3482
= 0 17
imp 3484 89
spec 3439 17 3440
mp 2794 3486 2798
subst 196 0 17 918 3208
mp 270 918 3488
intro 3489
mp 3485 3487 3490
mp 276 3483 3491
mp 766 3477 3492
mp 109 918 3493
intro 3494
mp 314 918 918
intro 3496
intro 3497
mp 326 918 3498
intro 3499
dne 3500
mp 270 3501 918
subst 361 1 117 3502 1904
mp 758 918 918
intro 3504
intro 3505
mp 769 918 3506
intro 3507
dne 3508
mp 270 3509 918
subst 519 117 1 3503 3510
mp 109 918 3511
intro 3512
mp 3243 3495 3513
intro 3514
dne 3515
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 776 3242 3522
intro 3523
imp 698 89
+ 132 1105
+ 17 1107
= 3526 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
= 498 734
imp 3535 89
all 3536
imp 3537 89
imp 3020 519
imp 3538 3539
imp 3534 3540
+ 117 1117
+ 17 1119
= 3542 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3076 109
imp 3059 3551
imp 3550 3552
all 3553
spec 647 132 918
spec 3554 5 3555
spec 3541 1 3556
= 736 2693
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
+ 477 737
= 2692 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
+ 734 1107
= 3526 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
+ 734 1105
= 3581 3527
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 3534
imp 3580 3589
+ 117 1119
= 3089 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
= 3089 3543
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3550 3605
imp 3598 3606
all 3607
* 3339 5
+ 132 3609
* 3339 1
+ 117 3611
= 3610 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
+ 117 3609
+ 17 3611
= 3620 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 3610 3621
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3628 3635
imp 3619 3636
all 3637
all 3638
spec 669 132 918
spec 3639 5 3640
spec 3608 117 3641
spec 3590 1 3642
imp 2993 1014
= 3021 477
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3020 3649
imp 3650 89
imp 2999 3651
imp 3652 89
imp 3644 3653
imp 3654 89
+ 17 1105
= 3656 3573
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3655 3663
spec 2757 132 2758
spec 3664 5 3665
mp 720 3666 918
mp 3572 3643 3667
+ 477 1107
= 3581 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 1106 3527
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 3588
imp 3676 3684
+ 1104 1117
= 3686 3591
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
= 3686 3543
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3550 3700
imp 3693 3701
all 3702
spec 3639 117 3640
spec 3703 17 3704
spec 3685 1 3705
mp 745 3706 918
+ 17 735
= 3708 738
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
+ 117 1105
= 3716 3527
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
+ 117 1107
= 3656 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3723 3731
+ 17 1117
= 3733 3591
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3550 3740
all 3741
spec 470 132 918
spec 3742 1 3743
spec 3732 17 3744
imp 2993 313
= 3021 132
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3020 3751
imp 3752 89
imp 2999 3753
imp 3754 89
imp 3746 3755
imp 3756 89
= 3656 3669
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3757 3764
spec 1036 132 1037
spec 3765 1 3766
mp 733 3767 918
mp 3715 3745 3768
mp 2707 3707 3769
mp 3564 3668 3770
mp 2700 3557 3771
mp 717 918 918
intro 3773
intro 3774
mp 719 918 3775
intro 3776
dne 3777
= 0 132
imp 3779 89
= 2 477
imp 3781 89
all 3782
imp 3783 89
spec 3439 132 3440
spec 102 132 918
mp 3784 3785 3786
subst 196 0 132 918 3208
mp 698 918 3788
intro 3789
mp 3780 3787 3790
mp 704 3778 3791
mp 708 918 918
intro 3793
intro 3794
mp 715 3792 3795
intro 3796
dne 3797
mp 708 3772 3798
mp 730 918 918
intro 3800
intro 3801
mp 732 918 3802
intro 3803
dne 3804
mp 704 3805 3791
mp 512 918 918
intro 3807
intro 3808
mp 728 3806 3809
intro 3810
dne 3811
mp 512 3799 3812
mp 109 918 3813
intro 3814
mp 721 918 918
intro 3816
intro 3817
mp 732 918 3818
intro 3819
dne 3820
mp 698 3821 918
subst 361 1 17 3822 1904
+ 477 681
+ 132 48
= 3824 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 3253
imp 3253 3832
imp 3834 89
imp 3833 3835
+ 734 681
= 3837 683
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 3283
imp 3283 3844
imp 3846 89
imp 3845 3847
imp 3848 89
spec 696 117 918
spec 3849 17 3850
mp 3833 918 918
intro 3852
intro 3853
mp 3836 3851 3854
intro 3855
dne 3856
+ 734 69
+ 477 70
= 3858 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
subst 3866 132 0 918 918
mp 3832 3857 3867
subst 3283 17 1 3823 3868
mp 700 918 918
intro 3870
intro 3871
mp 719 918 3872
intro 3873
dne 3874
mp 698 3875 918
subst 519 117 1 3869 3876
mp 109 918 3877
intro 3878
mp 3525 3815 3879
intro 3880
dne 3881
intro 3882
mp 746 918 3883
= 2692 738
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
= 736 1096
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
= 3581 1108
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3534 3588
imp 3905 3906
spec 3703 5 3704
spec 3907 17 3908
= 3656 1108
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3534 3916
spec 3742 5 3743
spec 3917 117 3918
mp 3572 3919 3667
mp 3898 3909 3920
subst 333 5 1 918 1928
subst 3764 1 5 3922 3768
mp 3891 3921 3923
intro 3924
mp 747 3884 3925
intro 3926
intro 3927
intro 3928
gen 3929
gen 3930
gen 3931
gen 3932
gen 3933
mp 757 3524 3934
intro 3935
* 0 17
+ 132 3937
= 3938 1
= 682 1
add0 17
law 3941
= 682 118
spec 49 1 918
refl 683
law 3945
subst 3943 48 0 3944 3946
subst 3940 2173 17 3942 3947
subst 3939 683 17 3948 918
= 1 3938
+ 117 0
add0 117
law 3952
= 3938 133
spec 49 5 918
refl 682
law 3956
subst 3954 681 0 3955 3957
subst 3939 3951 117 3953 3958
subst 3950 682 117 3959 3957
subst 3283 682 17 3949 3960
mp 3253 918 3961
intro 3962
gen 3963
mp 686 918 3964
intro 3965
dne 3966
mp 37 918 3967
intro 3968
gen 3969
mp 689 918 3970
intro 3971
dne 3972
intro 3973
mp 691 918 3974
+ 132 681
= 3976 683
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
+ 17 681
= 3984 683
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
spec 679 0 918
spec 3991 5 3992
subst 3983 5 1 918 3993
intro 3994
mp 692 3975 3995
intro 3996
gen 3997
gen 3998
mp 697 3936 3999
intro 4000
+ 5 3216
+ 5 70
= 4002 4003
imp 4004 89
all 4005
imp 4006 89
spec 676 0 918
+ 1 3212
= 4009 4009
spec 4005 0 918
refl 4009
law 4012
mp 4010 4011 4013
intro 4014
mp 4007 4008 4015
intro 4016
gen 4017
gen 4018
mp 680 4001 4019
intro 4020
= 3686 1120
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 1116 3609
+ 734 3611
= 4029 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
* 1116 138
+ 1104 4038
= 4039 1120
imp 4040 89
all 4041
imp 4042 89
spec 4035 140 918
* 1104 140
+ 734 4045
* 1104 25
+ 132 4047
= 4046 4048
spec 4041 25 918
= 4039 1
+ 734 1145
+ 4052 1105
* 1116 132
+ 1104 4054
* 1116 17
+ 4055 4056
= 4057 1
+ 477 1352
+ 4059 1105
+ 734 3344
+ 4061 4056
= 4062 1
+ 1106 1352
+ 734 4056
+ 4065 3344
= 4066 1
+ 1108 1352
+ 3089 3344
= 4069 1
+ 1322 132
+ 1179 4071
* 1116 140
+ 477 4073
= 1 4074
= 4074 1
+ 1179 1322
+ 132 4077
* 5 1116
* 117 1116
+ 4079 4080
+ 477 4081
= 4082 1
+ 132 1322
+ 1179 4084
+ 477 4080
+ 4079 4086
+ 4079 1
= 4087 4088
spec 1312 1322 1313
refl 4085
law 4091
subst 4089 4084 4071 4090 4092
+ 477 4088
+ 4079 1310
= 4094 4095
+ 734 8
+ 734 1
+ 5 4098
= 4097 4099
all 4100
spec 34 132 918
spec 4101 1179 4102
spec 4096 1322 4103
subst 4083 4085 4072 4093 4104
= 4074 1310
= 4073 1
* 1104 42
* 1116 629
= 4109 1
+ 1107 1352
+ 1117 3344
= 4112 1
+ 1179 1352
+ 4079 3344
= 4115 4088
* 1 1116
= 1119 4117
spec 66 1104 918
spec 4118 17 4119
refl 4114
law 4121
subst 4116 1352 1322 4120 4122
+ 1 3344
= 4112 4124
spec 4118 1 4119
refl 4111
law 4127
subst 4125 1107 1179 4126 4128
subst 4113 4114 4077 4123 4129
* 1116 8
+ 1117 1119
= 4131 4132
* 3339 8
+ 3609 3611
= 4134 4135
all 4136
spec 74 1104 918
spec 4137 1 4138
spec 4133 17 4139
subst 4110 4111 4077 4130 4140
= 4073 1119
+ 1 117
= 118 4143
spec 15 17 918
spec 4144 1 4145
refl 4047
law 4147
subst 4142 25 42 4146 4148
subst 4107 4108 4077 4141 4149
refl 4048
law 4151
subst 4106 4047 4077 4150 4152
subst 4076 4078 4072 4105 4153
subst 4075 4048 4072 4154 4152
+ 1179 132
+ 4156 1322
+ 4079 477
+ 4158 4080
= 4159 1
+ 4158 1
= 4161 4095
* 17 3339
+ 4163 5
+ 4164 1
+ 4163 8
= 4165 4166
all 4167
spec 23 1179 918
spec 4168 132 4169
spec 4162 1322 4170
subst 4160 4085 4072 4093 4171
+ 4156 1352
+ 4158 3344
= 4174 4161
refl 4173
law 4176
subst 4175 1352 1322 4120 4177
= 4069 4124
= 3089 1
+ 132 1179
spec 1312 1179 1313
= 3089 1310
refl 1108
law 4184
subst 4183 1107 1179 4126 4185
subst 4180 4181 4156 4182 4186
refl 4068
law 4188
subst 4179 1108 4156 4187 4189
subst 4070 4173 4157 4178 4190
subst 4070 4157 4072 4172 4191
subst 4070 4072 4048 4155 4192
= 4066 4124
refl 4064
law 4195
subst 4194 1106 1108 918 4196
subst 4067 4068 4048 4193 4197
+ 1322 477
+ 1188 4199
= 1 4066
+ 1188 477
+ 4202 1322
* 17 1116
+ 4204 734
+ 4205 4080
= 4206 1
+ 477 1322
+ 1188 4208
+ 734 4080
+ 4204 4210
+ 4204 1
= 4211 4212
+ 1 734
= 4098 4214
spec 15 477 918
spec 4215 1322 4216
refl 4209
law 4218
subst 4213 4208 4199 4217 4219
+ 4205 1
+ 4204 4098
= 4221 4222
* 117 3339
+ 4224 5
+ 4225 1
+ 4224 8
= 4226 4227
all 4228
spec 23 1188 918
spec 4229 477 4230
spec 4223 1322 4231
subst 4207 4209 4200 4220 4232
+ 4202 1352
+ 4205 3344
= 4235 4221
refl 4234
law 4237
subst 4236 1352 1322 4120 4238
= 4065 1
+ 477 1188
spec 4215 1188 4216
= 4065 4098
spec 4118 5 4119
refl 1106
law 4245
subst 4243 1105 1188 4244 4246
subst 4240 4241 4202 4242 4247
subst 4194 1106 4202 4248 4196
subst 4067 4234 4203 4239 4249
subst 4067 4203 4200 4233 4250
subst 4201 4064 4200 4251 4196
+ 4199 1188
+ 4080 734
+ 4254 4204
= 4255 1
+ 1322 4202
+ 4080 4212
+ 4080 1
+ 4204 4259
= 4258 4260
* 132 3339
+ 4262 8
+ 4262 1
+ 5 4264
= 4263 4265
all 4266
spec 34 1322 918
spec 4267 1188 4268
spec 4261 477 4269
+ 1322 4241
+ 734 4204
+ 4080 4272
= 4273 4259
refl 4271
law 4275
subst 4274 4241 4202 4242 4276
+ 4254 1
+ 4080 4098
= 4278 4279
+ 4262 5
+ 4281 1
= 4282 4263
all 4283
spec 23 1322 918
spec 4284 477 4285
spec 4280 1188 4286
subst 4256 4271 4257 4277 4287
subst 4256 4257 4200 4270 4288
+ 4199 1105
+ 4254 4056
= 4291 4278
refl 4290
law 4293
subst 4292 1105 1188 4244 4294
+ 1 4056
= 4062 4296
= 4061 1
= 4061 4098
refl 4059
law 4300
subst 4299 1352 1322 4120 4301
subst 4298 4208 4199 4217 4302
refl 4060
law 4304
subst 4297 4059 4199 4303 4305
subst 4063 4290 4253 4295 4306
subst 4063 4253 4200 4289 4307
subst 4063 4200 4064 4252 4308
subst 4063 4064 4048 4198 4309
= 4057 4296
refl 4053
law 4312
subst 4311 4052 4059 918 4313
subst 4058 4060 4048 4310 4314
+ 1234 734
+ 1188 4316
= 1 4057
+ 4316 1188
* 132 1116
+ 4320 1104
+ 4321 4204
= 4322 1
+ 1188 734
+ 1234 4324
+ 4320 4212
+ 4320 1
+ 4204 4327
= 4326 4328
* 477 3339
+ 4330 8
+ 4330 1
+ 5 4332
= 4331 4333
all 4334
spec 34 1234 918
spec 4335 1188 4336
spec 4329 734 4337
+ 734 1188
+ 1234 4339
+ 1104 4204
+ 4320 4341
= 4342 4327
+ 1104 1
+ 1 1104
= 4344 4345
spec 15 734 918
spec 4346 1188 4347
refl 4340
law 4349
subst 4343 4339 4324 4348 4350
+ 4321 1
+ 4320 4344
= 4352 4353
+ 4330 5
+ 4355 1
= 4356 4331
all 4357
spec 23 1234 918
spec 4358 734 4359
spec 4354 1188 4360
subst 4323 4340 4325 4351 4361
subst 4323 4325 4317 4338 4362
+ 4316 1105
+ 4321 4056
= 4365 4352
refl 4364
law 4367
subst 4366 1105 1188 4244 4368
= 4055 1
+ 734 1234
spec 4346 1234 4347
= 4055 4344
spec 4118 117 4119
refl 4052
law 4375
subst 4373 1145 1234 4374 4376
subst 4370 4371 4316 4372 4377
subst 4311 4052 4316 4378 4313
subst 4058 4364 4319 4369 4379
subst 4058 4319 4317 4363 4380
subst 4318 4053 4317 4381 4313
+ 1188 1234
+ 734 4383
+ 4204 4320
+ 1104 4385
= 4386 1
+ 1188 4371
+ 1104 4320
+ 4204 4389
= 4390 4212
refl 4388
law 4392
subst 4391 4371 4316 4372 4393
+ 1104 4212
+ 4204 4344
= 4395 4396
+ 1116 8
+ 1116 1
+ 5 4399
= 4398 4400
all 4401
spec 34 734 918
spec 4402 1188 4403
spec 4397 1234 4404
subst 4387 4388 4317 4394 4405
= 4039 4344
= 4038 1
* 1104 629
* 1116 567
= 4410 1
+ 1105 1145
+ 4056 4054
= 4413 1
+ 1188 1145
+ 4204 4054
= 4416 4212
refl 4415
law 4418
subst 4417 1145 1234 4374 4419
+ 1 4054
= 4413 4421
refl 4412
law 4423
subst 4422 1105 1188 4244 4424
subst 4414 4415 4383 4420 4425
* 1116 25
+ 4056 1119
= 4427 4428
spec 4137 5 4138
spec 4429 117 4430
subst 4411 4412 4383 4426 4431
= 4038 1119
spec 1166 5 1167
refl 4045
law 4435
subst 4433 140 629 4434 4436
subst 4408 4409 4383 4432 4437
refl 4046
law 4439
subst 4407 4045 4383 4438 4440
subst 4051 4384 4317 4406 4441
subst 4051 4317 4053 4382 4442
subst 4051 4053 4048 4315 4443
mp 4049 4050 4444
intro 4445
mp 4043 4044 4446
intro 4447
mp 4037 918 4448
intro 4449
gen 4450
mp 1111 918 4451
intro 4452
dne 4453
mp 4028 918 4454
intro 4455
gen 4456
mp 1114 918 4457
intro 4458
dne 4459
mp 3905 918 4460
intro 4461
gen 4462
mp 584 918 4463
intro 4464
dne 4465
mp 3898 918 4466
intro 4467
gen 4468
mp 587 918 4469
intro 4470
dne 4471
intro 4472
intro 4473
gen 4474
gen 4475
gen 4476
gen 4477
mp 670 4021 4478
intro 4479
= 8 117
imp 4481 89
all 4482
imp 4483 89
imp 4484 519
imp 126 4485
spec 219 5 918
spec 4486 1 4487
+ 5 132
= 498 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 126
imp 664 4494
+ 5 477
= 174 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 113
imp 2700 4501
all 4502
spec 637 17 918
spec 4503 5 4504
spec 4495 1 4505
mp 458 4506 918
= 118 629
imp 4508 89
all 4509
imp 4510 89
= 133 5
imp 4512 89
all 4513
imp 4514 89
imp 4515 2349
imp 2922 4516
= 476 17
imp 4518 89
all 4519
imp 4520 89
imp 113 2782
imp 4521 4522
all 4523
spec 130 6 918
spec 4524 17 4525
spec 4517 42 4526
mp 642 4527 918
spec 4509 1 918
mp 2165 4529 4146
intro 4530
mp 4511 4528 4531
mp 633 4507 4532
mp 113 4488 4533
= 7 570
imp 4535 89
all 4536
imp 4537 89
= 174 4489
imp 4539 89
all 4540
imp 4541 89
imp 4542 113
imp 657 4543
spec 4503 1 4504
spec 4544 5 4545
+ 132 571
= 2847 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 664 4554
= 3708 1096
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 2700 4562
all 4563
spec 470 17 918
spec 4564 5 4565
spec 4555 1 4566
mp 458 4567 918
mp 467 4546 4568
= 118 570
imp 4570 89
all 4571
imp 4572 89
imp 4515 191
imp 2658 4574
+ 5 17
imp 113 2349
imp 2654 4577
all 4578
spec 130 198 918
spec 4579 17 4580
spec 4575 4576 4581
mp 255 4582 918
= 18 4576
spec 4571 5 918
spec 4144 5 4145
mp 4584 4585 4586
intro 4587
mp 4573 4583 4588
mp 4538 4569 4589
mp 209 4534 4590
intro 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
mp 648 4480 4597
intro 4598
= 174 17
imp 4600 89
all 4601
imp 4602 89
spec 186 5 918
+ 629 1
= 4605 17
imp 4606 89
all 4607
imp 4608 89
= 498 567
imp 4610 89
all 4611
imp 4612 89
+ 567 1
= 4614 5
imp 4615 89
all 4616
imp 4617 89
imp 4618 2349
imp 4613 4619
spec 4524 42 4525
spec 4620 5 4621
mp 633 4622 918
imp 191 4618
imp 657 4624
+ 17 477
+ 4626 1
= 4627 5
imp 4628 89
all 4629
imp 4630 89
imp 191 4631
imp 2700 4632
all 4633
spec 627 17 918
spec 4634 1 4635
spec 4625 5 4636
mp 467 4637 4568
imp 126 89
imp 4639 255
spec 473 5 918
spec 4640 1 4641
mp 205 4642 918
mp 338 4638 4643
mp 4609 4623 4644
mp 4603 4604 4645
intro 4646
dne 4647
intro 4648
intro 4649
gen 4650
gen 4651
gen 4652
mp 638 4599 4653
intro 4654
= 25 173
imp 4656 89
all 4657
imp 4658 89
= 118 233
imp 4660 89
all 4661
imp 4662 89
imp 2349 126
imp 4663 4664
= 133 17
imp 4666 89
all 4667
imp 4668 89
imp 113 4515
imp 4669 4670
all 4671
spec 130 5 918
spec 4672 6 4673
spec 4665 1 4674
spec 107 5 918
mp 4659 4675 4676
mp 191 4677 918
+ 117 132
+ 4679 1
= 4680 17
imp 4681 89
all 4682
imp 4683 89
= 164 17
imp 4685 89
all 4686
imp 4687 89
= 4680 140
imp 4689 89
all 4690
imp 4691 89
+ 132 477
+ 4693 1
= 4694 138
imp 4695 89
all 4696
imp 4697 89
= 139 5
imp 4699 89
all 4700
imp 4701 89
= 4694 5
imp 4703 89
all 4704
imp 4705 89
imp 4702 4706
imp 4698 4707
+ 477 734
+ 4709 1
= 4710 17
imp 4711 89
all 4712
imp 4713 89
= 4710 5
imp 4715 89
all 4716
imp 4717 89
imp 113 4718
imp 4714 4719
all 4720
spec 130 570 918
spec 4721 25 4722
spec 4708 5 4723
= 118 117
imp 4725 89
all 4726
imp 4727 89
= 133 132
imp 4729 89
all 4730
imp 4731 89
= 1310 5
imp 4733 89
all 4734
imp 4735 89
+ 132 5
= 4694 4737
imp 4738 89
all 4739
imp 4740 89
imp 4736 4741
imp 4732 4742
= 1310 477
imp 4744 89
all 4745
imp 4746 89
+ 477 17
+ 4748 1
+ 477 5
= 4749 4750
imp 4751 89
all 4752
imp 4753 89
imp 113 4754
imp 4747 4755
all 4756
= 4098 117
imp 4758 89
all 4759
imp 4760 89
+ 734 17
+ 4762 1
= 4763 140
imp 4764 89
all 4765
imp 4766 89
imp 113 4767
imp 4761 4768
all 4769
all 4770
spec 149 17 918
spec 4771 17 4772
spec 4757 117 4773
spec 4743 1 4774
spec 97 17 918
mp 4728 4775 4776
= 571 5
imp 4778 89
all 4779
imp 4780 89
imp 197 4736
imp 4781 4782
spec 565 117 918
spec 4783 1 4784
+ 138 571
= 580 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 3128
imp 3128 4793
imp 4795 89
imp 4794 4796
+ 4748 737
= 736 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 4781
imp 4781 4805
imp 4807 89
imp 4806 4808
imp 4809 89
+ 602 1107
= 3716 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
= 737 5
imp 4819 89
all 4820
imp 4821 89
imp 4818 4822
imp 4822 4818
imp 4824 89
imp 4823 4825
imp 4826 89
all 4827
spec 617 117 918
spec 4828 17 4829
spec 4810 1 4830
mp 4794 918 918
intro 4832
intro 4833
mp 4797 4831 4834
intro 4835
dne 4836
= 1 140
refl 25
law 4839
subst 4838 25 5 918 4840
subst 3564 5 25 4841 918
mp 4793 4837 4842
mp 3128 4785 4843
mp 197 4844 918
mp 4515 4777 4845
mp 4692 4724 4846
= 140 1
imp 4848 4702
spec 115 25 918
spec 4849 5 4850
mp 110 4851 918
mp 4688 4847 4852
intro 4853
= 117 1
imp 4855 89
imp 2782 4856
spec 194 17 918
spec 4857 5 4858
mp 2654 4859 918
= 3951 1
= 3951 118
subst 361 1 0 918 1904
refl 2173
law 4864
subst 4862 0 1 4863 4865
subst 4861 25 5 918 4866
= 1 3951
subst 4868 2173 17 3942 4865
subst 4855 2173 5 4867 4869
mp 37 4860 4870
intro 4871
mp 197 4854 4872
mp 4684 918 4873
intro 4874
gen 4875
mp 112 4678 4876
intro 4877
dne 4878
intro 4879
intro 4880
gen 4881
gen 4882
gen 4883
mp 628 4655 4884
intro 4885
imp 3135 3128
spec 446 17 918
spec 4887 1 4888
+ 602 448
+ 3951 450
= 4890 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
+ 570 568
+ 2173 571
= 4899 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 649 2936
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4907 4914
+ 567 735
+ 570 737
= 4916 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 1103
all 4925
+ 567 1105
+ 570 1107
= 4927 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
= 3526 3724
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4935 4942
all 4943
all 4944
spec 592 17 918
spec 4945 1 4946
spec 4926 0 4947
spec 4915 5 4948
+ 132 117
+ 4950 568
= 4951 650
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
= 1 2173
refl 2171
law 4960
subst 4959 2171 5 2177 4961
refl 8
law 4963
spec 4555 8 4566
mp 610 4965 918
subst 4554 8 8 4964 4966
subst 4958 5 2171 4962 4967
mp 4898 4949 4968
mp 2835 4889 4969
intro 4970
mp 611 918 4971
= 4890 460
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
+ 4950 571
= 2847 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4958 4987
spec 4564 8 4565
spec 4988 5 4989
+ 132 0
+ 4991 571
= 2847 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4914 4907
imp 1103 4924
all 5001
imp 4942 4935
all 5003
all 5004
spec 597 17 918
spec 5005 1 5006
spec 5002 0 5007
spec 5000 5 5008
spec 3136 1 3137
mp 421 5010 918
mp 2835 5009 5011
subst 4999 8 8 4964 5012
subst 4958 2171 5 2177 5013
mp 4979 4990 5014
intro 5015
mp 612 4972 5016
intro 5017
gen 5018
gen 5019
gen 5020
mp 618 4886 5021
intro 5022
= 449 2828
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
* 117 0
+ 17 5031
= 5032 433
imp 5033 89
all 5034
imp 5035 89
spec 5028 0 918
= 4002 2607
spec 5034 1 918
= 5032 1
= 153 1
+ 0 153
= 1 5042
= 5042 1
+ 0 1171
spec 3 1171 918
= 5042 2
refl 2607
law 5048
subst 5047 70 1171 1221 5049
subst 5044 5045 1171 5046 5050
subst 5043 2607 1171 5051 5049
subst 5041 1171 2607 5052 1221
= 1 153
refl 70
law 5055
subst 5054 70 5 918 5056
subst 519 70 2607 5053 5057
= 5032 25
mul0 17
law 5060
refl 4002
law 5062
subst 5059 3216 0 5061 5063
subst 5040 2171 5 2177 5064
subst 5040 5 2607 5058 5065
mp 5038 5039 5066
intro 5067
mp 5036 5037 5068
intro 5069
mp 5030 918 5070
intro 5071
gen 5072
mp 443 918 5073
intro 5074
dne 5075
intro 5076
gen 5077
gen 5078
mp 601 5023 5079
intro 5080
+ 117 477
+ 5082 735
+ 4679 737
= 5083 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
+ 132 734
+ 5092 1105
+ 4693 1107
= 5093 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
+ 5082 1142
= 5102 5084
imp 5103 89
all 5104
imp 5105 89
spec 5099 5 918
spec 5104 1 918
= 5102 1
+ 17 580
+ 117 1149
= 5111 1
+ 17 581
+ 117 1095
= 5114 1
* 1 477
+ 5116 570
+ 4679 735
= 1 5118
= 5118 1
+ 570 5116
+ 4679 1320
= 5122 1
+ 5116 117
+ 17 5124
+ 1320 1
+ 117 5126
+ 1320 118
= 5127 5128
+ 132 8
+ 5 133
= 5130 5131
all 5132
spec 34 17 918
spec 5133 5116 5134
spec 5129 117 5135
+ 117 5116
+ 17 5137
+ 132 1320
+ 117 5139
= 5140 118
spec 1166 5116 1167
refl 5138
law 5143
subst 5141 5137 5124 5142 5144
+ 117 133
= 4680 5146
+ 4737 1
= 5148 5130
all 5149
spec 23 17 918
spec 5150 117 5151
spec 5147 5116 5152
subst 5123 5138 5125 5145 5153
subst 5123 5125 5117 5136 5154
= 5118 4680
= 737 1186
spec 66 477 918
spec 5157 1 5158
refl 572
law 5160
subst 5156 571 5116 5159 5161
subst 5120 5121 5117 5155 5162
subst 5119 572 5117 5163 5161
= 5114 118
= 1095 133
subst 5166 571 5116 5159 1296
subst 1151 5137 5124 5142 5167
refl 5113
law 5169
subst 5165 581 5124 5168 5170
subst 5115 5125 5117 5136 5171
subst 5115 5117 572 5164 5172
= 5111 118
refl 5110
law 5175
subst 5174 580 581 918 5176
subst 5112 5113 572 5173 5177
* 5 477
+ 5179 567
= 1 5111
+ 5179 132
+ 17 5182
+ 1157 1
+ 117 5184
+ 1157 118
= 5185 5186
spec 5133 5179 5134
spec 5187 132 5188
+ 132 5179
spec 1312 5179 1313
= 1149 1310
spec 5157 5 5158
refl 580
law 5194
subst 5192 568 5179 5193 5195
subst 1150 5190 5182 5191 5196
subst 5174 580 5182 5197 5176
subst 5112 5183 5180 5189 5198
subst 5181 5110 5180 5199 5176
+ 567 5179
+ 5082 1157
= 5202 1
+ 17 5190
+ 477 1157
+ 117 5205
= 5206 118
refl 5204
law 5208
subst 5207 5190 5182 5191 5209
+ 5082 1
+ 117 1310
= 5211 5212
spec 5150 132 5151
spec 5213 5179 5214
subst 5203 5204 5183 5210 5215
subst 5203 5183 5180 5189 5216
= 5102 5211
refl 569
law 5219
subst 5218 568 5179 5193 5220
subst 5109 5201 5180 5217 5221
subst 5109 5180 5110 5200 5222
subst 5109 5110 572 5178 5223
mp 573 5108 5224
intro 5225
mp 5106 5107 5226
intro 5227
mp 5101 918 5228
intro 5229
gen 5230
mp 584 918 5231
intro 5232
dne 5233
mp 5091 918 5234
intro 5235
gen 5236
mp 587 918 5237
intro 5238
dne 5239
intro 5240
gen 5241
gen 5242
gen 5243
gen 5244
mp 598 5081 5245
intro 5246
= 1149 738
imp 5248 89
all 5249
imp 5250 89
spec 3674 5 918
spec 5249 1 918
= 5110 5113
+ 1 1149
+ 1 1095
= 5255 5256
= 1149 1095
imp 5257 5258
+ 1 4052
= 5260 13
= 4052 5
imp 5261 5262
all 5263
spec 46 580 918
spec 5264 581 5265
spec 5259 17 5266
= 1 5114
subst 5268 5113 5117 5172 5170
subst 5120 5117 5113 5269 5163
subst 5109 572 5113 5270 918
= 1 5102
subst 5272 569 5180 5222 5220
subst 5112 5180 569 5273 5199
subst 5112 569 5113 5271 5274
mp 5254 5267 5275
mp 582 5253 5276
intro 5277
mp 5251 5252 5278
intro 5279
mp 3676 918 5280
intro 5281
gen 5282
mp 575 918 5283
intro 5284
dne 5285
mp 745 918 5286
intro 5287
gen 5288
mp 578 918 5289
intro 5290
dne 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
mp 593 5247 5297
intro 5298
+ 153 1
= 5300 17
imp 5301 89
all 5302
imp 5303 89
= 118 153
imp 5305 89
all 5306
imp 5307 89
= 133 151
imp 5309 89
all 5310
imp 5311 89
= 152 5
imp 5313 89
all 5314
imp 5315 89
imp 5316 4515
imp 5312 5317
= 1310 17
imp 5319 89
all 5320
imp 5321 89
imp 113 4736
imp 5322 5323
all 5324
spec 130 17 918
spec 5325 70 5326
spec 5318 5 5327
= 133 448
imp 5329 89
all 5330
imp 5331 89
imp 225 5332
spec 561 17 918
spec 5333 1 5334
spec 3439 1 3440
spec 102 1 918
mp 102 5336 5337
subst 196 0 1 918 3208
mp 196 918 5339
intro 5340
mp 2566 5338 5341
mp 225 5335 5342
mp 5308 5328 5343
imp 5041 5316
spec 115 70 918
spec 5345 5 5346
mp 441 5347 918
mp 5304 5344 5348
intro 5349
= 153 315
subst 5351 1 0 918 5056
subst 5041 3216 0 5061 5352
subst 519 70 0 5353 5057
mp 271 918 5354
intro 5355
mp 197 5350 5356
mp 122 918 5357
intro 5358
gen 5359
mp 443 918 5360
intro 5361
dne 5362
intro 5363
intro 5364
gen 5365
gen 5366
mp 566 5299 5367
intro 5368
* 17 51
+ 5370 1
= 5371 69
imp 5372 89
all 5373
imp 5374 89
= 25 5370
imp 5376 89
all 5377
imp 5378 89
* 117 51
= 118 5380
imp 5381 89
all 5382
imp 5383 89
+ 5380 1
= 5385 5
imp 5386 89
all 5387
imp 5388 89
imp 5389 126
imp 5384 5390
* 5 51
spec 4672 5392 4673
spec 5391 59 5393
= 5 5392
imp 519 126
spec 115 5 918
spec 5396 5392 5397
= 1 5370
spec 53 5 918
refl 5392
law 5401
subst 5399 5392 5 5400 5402
mp 5395 5398 5403
mp 5379 5394 5404
= 25 17
imp 5406 89
all 5407
imp 5408 89
= 5385 153
imp 5410 89
all 5411
imp 5412 89
imp 225 5413
imp 4728 5414
= 152 448
imp 5416 89
all 5417
imp 5418 89
imp 113 5419
imp 4732 5420
all 5421
= 1310 117
imp 5423 89
all 5424
imp 5425 89
+ 3272 1
= 5427 153
imp 5428 89
all 5429
imp 5430 89
imp 113 5431
imp 5426 5432
all 5433
all 5434
spec 162 5 918
spec 5435 5 5436
spec 5422 51 5437
spec 5415 1 5438
spec 97 5 918
mp 5409 5439 5440
mp 225 5441 918
mp 5375 5405 5442
intro 5443
gen 5444
gen 5445
mp 562 5369 5446
intro 5447
= 5300 132
imp 5449 89
imp 280 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 276 5455
imp 5456 89
imp 2865 5457
imp 5458 89
imp 5459 89
all 5460
imp 1891 89
imp 255 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 303 5467
imp 5468 89
imp 299 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
spec 311 17 918
spec 5474 5 5475
= 449 1005
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
spec 5481 1 918
+ 117 3216
= 4003 5485
spec 546 0 918
= 432 1
+ 153 17
= 5489 1
+ 132 5031
= 1 5491
= 5491 1
= 5491 133
refl 5485
law 5495
subst 5494 3216 0 5061 5496
subst 5493 3951 117 3953 5497
subst 5492 5485 117 5498 5496
= 152 477
imp 5500 89
imp 512 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 2889 5506
imp 5507 89
imp 3184 5508
imp 5509 89
imp 2884 1014
= 2890 477
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 280 5516
imp 5517 89
imp 2889 5518
imp 5519 89
imp 5511 5520
imp 5521 89
imp 5522 5449
imp 5510 5523
imp 698 271
= 5427 734
imp 5526 89
imp 3020 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 704 5532
imp 5533 89
imp 5525 5534
imp 5535 89
imp 698 1878
= 722 734
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 512 5542
imp 5543 89
imp 704 5544
imp 5545 89
imp 5537 5546
imp 5547 89
imp 5548 514
imp 5536 5549
all 5550
= 282 1104
imp 5552 89
imp 280 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 276 5558
imp 5559 89
imp 272 5560
imp 5561 89
= 1 734
imp 270 5563
= 316 1104
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 255 5569
imp 5570 89
imp 276 5571
imp 5572 89
imp 5564 5573
imp 5574 89
= 256 734
imp 5575 5576
imp 5562 5577
all 5578
all 5579
spec 542 117 918
spec 5580 17 5581
spec 5551 1 5582
spec 5524 5 5583
mp 5459 5584 918
mp 770 5585 918
subst 5490 117 5485 5499 5586
+ 1171 5
= 1 5489
= 5489 42
refl 339
law 5591
subst 5590 70 1171 1221 5592
subst 5589 339 5588 5593 5592
+ 5 1171
spec 2165 1171 2166
= 432 25
refl 4003
law 5598
subst 5597 70 1171 1221 5599
subst 5488 5595 5588 5596 5600
subst 5488 5588 339 5594 5601
subst 5488 339 5485 5587 5602
mp 5486 5487 5603
intro 5604
mp 548 5484 5605
intro 5606
mp 5483 918 5607
intro 5608
gen 5609
mp 5461 5476 5610
intro 5611
dne 5612
intro 5613
gen 5614
gen 5615
gen 5616
mp 555 5448 5617
intro 5618
imp 2884 270
+ 503 1
= 5621 477
imp 5622 89
imp 512 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 2889 5628
imp 5629 89
imp 5620 5630
imp 5631 89
imp 5522 286
imp 5632 5633
imp 2889 5634
imp 5548 517
imp 5536 5636
imp 704 5637
all 5638
imp 5576 89
imp 255 5640
imp 5641 89
imp 5575 5642
imp 5562 5643
imp 276 5644
all 5645
all 5646
spec 536 117 918
spec 5647 17 5648
spec 5639 5 5649
spec 5635 1 5650
mp 276 5651 3491
mp 293 5652 918
mp 327 5653 918
mp 257 918 918
intro 5655
intro 5656
mp 259 5654 5657
intro 5658
dne 5659
mp 257 918 5660
intro 5661
+ 281 5
= 5663 1
spec 3 1 918
= 5663 13
= 281 1
= 281 1171
refl 69
law 5669
subst 5668 17 0 918 5670
subst 5667 681 0 3955 5671
refl 256
law 5673
subst 5666 69 0 5672 5674
subst 5664 2 1 5665 5675
subst 5664 1 117 3502 5676
mp 257 918 5677
intro 5678
mp 3243 5662 5679
intro 5680
dne 5681
intro 5682
intro 5683
gen 5684
gen 5685
gen 5686
gen 5687
mp 543 5619 5688
intro 5689
mp 290 918 918
intro 5691
intro 5692
mp 292 918 5693
intro 5694
dne 5695
mp 276 5696 918
= 5663 132
imp 5698 89
imp 2658 5699
imp 5700 89
* 477 132
+ 5702 1
= 5703 734
imp 5704 89
imp 3020 5705
imp 5706 89
= 5 17
imp 5708 89
imp 4855 5709
+ 503 5
= 5711 477
imp 5712 89
imp 708 5713
imp 5714 89
+ 5702 17
= 5716 734
imp 5717 89
imp 3538 5718
imp 5719 89
imp 3282 3334
imp 5720 5721
= 476 1104
imp 5723 89
all 5724
imp 5725 89
* 734 477
+ 5727 117
= 5728 1104
imp 5729 89
imp 5726 5730
imp 5731 89
= 477 5
imp 5733 4856
imp 5734 89
imp 3305 5735
imp 5732 5736
all 5737
* 1104 734
+ 5739 17
= 5740 1116
imp 5741 89
imp 3316 5742
imp 5743 89
= 734 5
imp 5745 520
imp 5746 89
imp 3331 5747
imp 5744 5748
all 5749
all 5750
spec 3363 117 3380
spec 5751 5 5752
spec 5738 1 5753
spec 5722 17 5754
mp 5715 5755 918
mp 3255 5756 918
mp 5708 918 918
intro 5758
intro 5759
mp 5710 5757 5760
intro 5761
dne 5762
subst 5707 5 17 5763 918
intro 5764
mp 3255 5765 3396
mp 508 918 5766
intro 5767
gen 5768
mp 3248 918 5769
intro 5770
dne 5771
intro 5772
mp 3249 5773 3410
intro 5774
mp 2658 5775 3418
intro 5776
mp 2889 3431 918
mp 3252 5777 5778
intro 5779
mp 283 918 918
intro 5781
intro 5782
mp 285 918 5783
intro 5784
dne 5785
mp 283 5780 5786
intro 5787
mp 280 918 918
intro 5789
intro 5790
mp 285 918 5791
intro 5792
dne 5793
mp 280 5788 5794
intro 5795
mp 286 5796 918
mp 5701 918 5797
intro 5798
gen 5799
mp 288 5697 5800
intro 5801
dne 5802
intro 5803
intro 5804
intro 5805
gen 5806
gen 5807
gen 5808
gen 5809
mp 537 5690 5810
intro 5811
= 477 198
imp 5813 89
all 5814
spec 226 132 918
spec 2784 132 2789
mp 2774 5817 2799
intro 3394
intro 5819
mp 507 918 5820
intro 5821
dne 5822
mp 502 5818 5823
mp 704 5816 5824
= 132 17
imp 518 89
imp 5826 5827
imp 5828 89
= 476 6
imp 5830 89
all 5831
imp 5832 89
* 198 132
+ 5834 117
= 5835 734
imp 5836 89
imp 5833 5837
imp 5838 89
* 198 17
+ 5840 5
= 5841 734
imp 5842 89
imp 178 5843
imp 5844 89
= 118 477
imp 5846 89
all 5847
imp 5848 89
= 4098 5
imp 5850 89
all 5851
imp 5852 89
= 8 734
imp 5854 89
all 5855
imp 5856 89
imp 5857 3306
imp 5853 5858
spec 219 132 918
spec 5859 17 5860
= 498 173
imp 5862 89
all 5863
imp 5864 89
* 6 117
+ 5866 17
= 5867 1104
+ 58 132
= 5869 1104
= 8 132
imp 5871 89
all 5872
imp 5873 89
imp 5870 5874
imp 5868 5875
imp 5865 5876
= 476 233
imp 5878 89
all 5879
imp 5880 89
* 173 5
+ 5882 117
= 5883 1116
* 173 1
+ 5885 477
= 5886 1116
imp 5887 209
imp 5884 5888
imp 5881 5889
all 5890
= 3267 475
imp 5892 89
all 5893
imp 5894 89
* 233 5
+ 5896 132
= 5897 3339
+ 238 17
= 5899 3339
imp 5900 209
imp 5898 5901
imp 5895 5902
all 5903
all 5904
= 484 3364
= 487 3364
imp 5907 209
imp 5906 5908
imp 482 5909
all 5910
all 5911
all 5912
v n11
= 484 5914
= 487 5914
imp 5916 209
imp 5915 5917
imp 482 5918
all 5919
all 5920
all 5921
all 5922
spec 496 734 918
spec 5923 1 5924
spec 5913 5 5925
spec 5905 117 5926
spec 5891 17 5927
spec 5877 132 5928
mp 178 5929 918
mp 5842 5930 918
mp 5836 5931 918
mp 5426 5861 5932
= 3267 173
imp 5934 89
all 5935
imp 5936 89
* 6 477
+ 5938 132
= 5939 1104
+ 58 17
= 5941 1104
imp 5942 5857
imp 5940 5943
imp 5937 5944
= 3290 233
imp 5946 89
all 5947
imp 5948 89
+ 5882 477
= 5950 1116
+ 5885 117
= 5952 1116
imp 5953 209
imp 5951 5954
imp 5949 5955
all 5956
s 1104
+ 5958 1
= 5959 475
imp 5960 89
all 5961
imp 5962 89
+ 5896 734
= 5964 3339
imp 5965 5901
imp 5963 5966
all 5967
all 5968
spec 5913 117 5925
spec 5969 5 5970
spec 5957 132 5971
spec 5945 17 5972
mp 5833 5973 918
mp 5836 5974 918
mp 5842 5975 918
mp 5849 5933 5976
mp 5826 918 5977
+ 5834 5
= 5835 5979
= 1165 42
imp 5981 5826
= 1311 13
imp 5983 5733
all 5984
spec 46 117 918
spec 5985 5 5986
spec 5982 5834 5987
= 5939 1
= 1104 1
= 5867 5941
refl 132
law 5992
subst 1878 132 17 5977 5993
refl 5841
law 5995
subst 5991 17 132 5994 5996
= 1 5867
subst 5998 5841 734 918 5996
subst 5990 5841 5979 5997 5999
subst 5989 734 5979 6000 918
mp 5980 5988 6001
mp 518 5978 6002
intro 6003
intro 6004
mp 5842 918 918
intro 6006
intro 6007
mp 5844 918 6008
intro 6009
dne 6010
mp 5842 6005 6011
intro 6012
mp 178 918 918
intro 6014
intro 6015
mp 5844 918 6016
intro 6017
dne 6018
mp 178 6013 6019
intro 6020
+ 1197 17
= 6022 1104
imp 6023 89
imp 2349 6024
imp 6025 89
subst 6026 477 198 918 918
mp 5845 6021 6027
intro 6028
mp 5836 918 918
intro 6030
intro 6031
mp 5838 918 6032
intro 6033
dne 6034
mp 5836 6029 6035
intro 6036
mp 5833 918 918
intro 6038
intro 6039
mp 5838 918 6040
intro 6041
dne 6042
mp 5833 6037 6043
intro 6044
= 3267 5
imp 6046 89
all 6047
imp 6048 89
+ 5116 132
= 6050 1104
imp 6051 89
imp 6049 6052
imp 6053 89
subst 6054 477 198 918 918
mp 5839 6045 6055
mp 5829 918 6056
intro 6057
gen 6058
mp 5815 5825 6059
intro 6060
dne 6061
intro 6062
intro 6063
gen 6064
gen 6065
gen 6066
gen 6067
gen 6068
gen 6069
mp 530 5812 6070
intro 6071
* 478 17
+ 6073 132
s 6074
+ 6075 1
= 6076 6074
imp 6077 89
all 6078
imp 6079 89
spec 186 484 918
* 478 5
+ 6082 117
+ 6083 1
= 6084 6074
imp 6085 89
all 6086
imp 6087 89
= 6076 6083
imp 6089 89
all 6090
imp 6091 89
* 3289 117
+ 6093 477
s 6094
+ 6095 1
* 3289 17
+ 6097 132
= 6096 6098
imp 6099 89
all 6100
imp 6101 89
+ 6098 1
= 6103 5
imp 6104 89
all 6105
imp 6106 89
= 6096 5
imp 6108 89
all 6109
imp 6110 89
imp 6107 6111
imp 6102 6112
* 5958 132
+ 6114 734
s 6115
+ 6116 1
= 6117 17
imp 6118 89
all 6119
imp 6120 89
= 6117 5
imp 6122 89
all 6123
imp 6124 89
imp 113 6125
imp 6121 6126
all 6127
s 484
spec 130 6129 918
spec 6128 487 6130
spec 6113 484 6131
+ 6073 478
+ 6133 1
= 6134 6083
imp 6135 89
all 6136
imp 6137 89
= 6076 6133
imp 6139 89
all 6140
imp 6141 89
+ 6093 3289
= 6096 6143
imp 6144 89
all 6145
imp 6146 89
+ 6143 1
= 6148 5
imp 6149 89
all 6150
imp 6151 89
imp 6152 6111
imp 6147 6153
+ 483 475
spec 6128 6155 6130
spec 6154 487 6156
+ 6073 475
+ 6158 1
= 6159 6133
imp 6160 89
all 6161
imp 6162 89
= 6076 6158
imp 6164 89
all 6165
imp 6166 89
+ 6093 478
= 6096 6168
imp 6169 89
all 6170
imp 6171 89
+ 6168 1
= 6173 5
imp 6174 89
all 6175
imp 6176 89
imp 6177 6111
imp 6172 6178
+ 483 233
spec 6128 6180 6130
spec 6179 6155 6181
= 6129 6180
= 6075 1
imp 6184 6111
spec 115 6129 918
spec 6185 6180 6186
= 1 6158
addS 483 117
law 6189
refl 6180
law 6191
subst 6188 6180 6129 6190 6192
mp 6183 6187 6193
mp 6167 6182 6194
+ 6073 1
= 6196 6073
imp 6197 89
all 6198
imp 6199 89
+ 6093 1
= 6201 6093
imp 6202 89
all 6203
imp 6204 89
+ 6093 5
= 6173 6206
imp 6207 89
all 6208
imp 6209 89
imp 6049 6210
imp 6205 6211
+ 6114 1
= 6213 6114
imp 6214 89
all 6215
imp 6216 89
+ 6114 17
+ 6218 1
+ 6114 5
= 6219 6220
imp 6221 89
all 6222
imp 6223 89
imp 113 6224
imp 6217 6225
all 6226
s 1116
* 6228 477
+ 6229 1
= 6230 117
imp 6231 89
all 6232
imp 6233 89
+ 6229 17
+ 6235 1
= 6236 140
imp 6237 89
all 6238
imp 6239 89
imp 113 6240
imp 6234 6241
all 6242
all 6243
spec 149 483 918
spec 6244 483 6245
spec 6227 233 6246
spec 6212 475 6247
spec 97 483 918
mp 6200 6248 6249
mp 482 6250 918
mp 6163 6195 6251
mp 6142 6157 6252
+ 6082 1
= 6254 6083
imp 6255 89
all 6256
imp 6257 89
= 6134 6082
imp 6259 89
all 6260
imp 6261 89
= 6148 6097
imp 6263 89
all 6264
imp 6265 89
+ 6097 1
= 6267 5
imp 6268 89
all 6269
imp 6270 89
imp 6271 6152
imp 6266 6272
+ 6114 5958
+ 6274 1
= 6275 17
imp 6276 89
all 6277
imp 6278 89
= 6275 5
imp 6280 89
all 6281
imp 6282 89
imp 113 6283
imp 6279 6284
all 6285
spec 130 6155 918
spec 6286 486 6287
spec 6273 487 6288
* 478 173
+ 6290 1
= 6291 6082
imp 6292 89
all 6293
imp 6294 89
= 6134 6290
imp 6296 89
all 6297
imp 6298 89
* 3289 233
= 6148 6300
imp 6301 89
all 6302
imp 6303 89
+ 6300 1
= 6305 5
imp 6306 89
all 6307
imp 6308 89
imp 6309 6152
imp 6304 6310
* 475 6
spec 6286 6312 6287
spec 6311 486 6313
= 6155 6312
= 6133 1
imp 6316 6152
spec 115 6155 918
spec 6317 6312 6318
= 1 6290
mulS 475 5
law 6321
refl 6312
law 6323
subst 6320 6312 6155 6322 6324
mp 6315 6319 6325
mp 6299 6314 6326
= 3267 478
imp 6328 89
all 6329
imp 6330 89
= 3290 3289
imp 6332 89
all 6333
imp 6334 89
* 3289 5
= 6305 6336
imp 6337 89
all 6338
imp 6339 89
imp 2349 6340
imp 6335 6341
= 5959 5958
imp 6343 89
all 6344
imp 6345 89
* 5958 17
+ 6347 1
* 5958 5
= 6348 6349
imp 6350 89
all 6351
imp 6352 89
imp 113 6353
imp 6346 6354
all 6355
+ 6228 1
= 6357 117
imp 6358 89
all 6359
imp 6360 89
* 6228 17
+ 6362 1
= 6363 153
imp 6364 89
all 6365
imp 6366 89
imp 113 6367
imp 6361 6368
all 6369
all 6370
spec 162 475 918
spec 6371 475 6372
spec 6356 6 6373
spec 6342 1 6374
spec 97 475 918
mp 6331 6375 6376
mp 191 6377 918
mp 6295 6327 6378
mp 6262 6289 6379
= 487 487
spec 6256 17 918
refl 487
law 6383
mp 6381 6382 6384
intro 6385
mp 6258 6380 6386
mp 6138 6253 6387
mp 6092 6132 6388
= 487 484
= 6083 1
imp 6391 6107
spec 115 487 918
spec 6392 484 6393
= 1 6074
refl 484
law 6396
subst 6395 484 477 918 6397
subst 6391 477 484 6398 918
mp 6390 6394 6399
mp 6088 6389 6400
mp 6080 6081 6401
intro 6402
mp 191 6403 2383
intro 6404
dne 6405
intro 6406
intro 6407
intro 6408
gen 6409
gen 6410
gen 6411
gen 6412
gen 6413
gen 6414
mp 497 6072 6415
intro 6416
imp 361 89
spec 215 1 918
spec 214 5 6419
imp 4639 4484
spec 211 5 918
spec 6421 1 6422
mp 205 6423 918
mp 209 6420 6424
spec 5396 1 5397
subst 361 1 5 918 1904
mp 109 6426 6427
mp 113 918 6428
intro 6429
mp 6418 6425 6430
intro 6431
gen 6432
gen 6433
mp 474 6417 6434
intro 6435
= 649 4547
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
= 1095 3565
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
spec 6448 1 918
= 451 449
spec 6438 5 918
+ 132 3272
= 1 6454
refl 449
law 6456
subst 6455 449 451 918 6457
mp 6452 6453 6458
intro 6459
mp 6440 6451 6460
intro 6461
mp 6450 918 6462
intro 6463
gen 6464
mp 454 918 6465
intro 6466
dne 6467
mp 6443 918 6468
intro 6469
gen 6470
mp 457 918 6471
intro 6472
dne 6473
intro 6474
gen 6475
gen 6476
gen 6477
mp 471 6436 6478
intro 6479
+ 117 151
= 450 6481
imp 6482 89
all 6483
imp 6484 89
= 450 151
imp 6486 89
all 6487
imp 6488 89
= 571 4737
imp 6490 89
all 6491
imp 6492 89
= 571 132
imp 6494 89
all 6495
imp 6496 89
imp 6493 6497
imp 4781 6498
= 737 18
imp 6500 89
all 6501
imp 6502 89
= 737 17
imp 6504 89
all 6505
imp 6506 89
imp 6503 6507
imp 4822 6508
all 6509
spec 430 117 918
spec 6510 17 6511
spec 6499 153 6512
= 153 153
spec 6487 5 918
refl 153
law 6516
mp 6514 6515 6517
intro 6518
mp 6489 6513 6519
= 315 432
spec 6483 1 918
= 448 1
= 1 6481
refl 432
law 6525
subst 6524 432 433 918 6526
+ 0 448
= 1 6528
= 6528 1
+ 0 1197
spec 3 1197 918
= 6528 2
* 1 132
= 450 6534
spec 66 117 918
spec 6535 1 6536
refl 433
law 6538
subst 6533 315 1197 6537 6539
subst 6530 6531 1197 6532 6540
subst 6529 433 1197 6541 6539
subst 6523 1197 433 6542 6537
subst 6523 433 432 6527 6543
mp 6521 6522 6544
intro 6545
mp 6485 6520 6546
mp 903 918 6547
intro 6548
gen 6549
mp 436 918 6550
intro 6551
dne 6552
mp 413 918 6553
intro 6554
gen 6555
mp 439 918 6556
intro 6557
dne 6558
intro 6559
gen 6560
gen 6561
mp 447 6480 6562
intro 6563
= 315 4576
imp 6565 89
all 6566
imp 6567 89
= 450 17
imp 6569 89
all 6570
imp 6571 89
= 450 18
imp 6573 89
all 6574
imp 6575 89
imp 6576 3128
imp 6572 6577
= 571 17
imp 6579 89
all 6580
imp 6581 89
= 571 18
imp 6583 89
all 6584
imp 6585 89
imp 6586 4781
imp 6582 6587
all 6588
spec 425 17 918
spec 6589 1 6590
spec 6578 5 6591
mp 421 6592 918
spec 2165 1 2166
subst 3128 8 13 6594 918
mp 6568 6593 6595
intro 6596
intro 6597
gen 6598
gen 6599
gen 6600
mp 431 6564 6601
intro 6602
= 450 602
imp 6604 89
all 6605
= 571 117
imp 6607 89
all 6608
imp 6609 89
+ 4950 1
= 6611 132
imp 6612 89
all 6613
imp 6614 89
refl 17
law 6616
subst 313 17 0 918 6617
spec 92 132 918
subst 4822 0 17 6618 6619
intro 6620
= 118 0
imp 6622 89
all 6623
imp 6624 89
spec 408 17 918
+ 0 132
= 4680 6627
imp 6628 89
all 6629
imp 6630 89
+ 0 5
= 5148 6632
imp 6633 89
all 6634
imp 6635 89
= 133 0
imp 6637 89
all 6638
imp 6639 89
imp 6636 6640
+ 4750 1
= 6642 18
imp 6643 89
all 6644
imp 6645 89
imp 6646 5322
all 6647
spec 171 17 918
spec 6648 0 6649
spec 6641 117 6650
= 6611 6627
imp 6652 89
all 6653
imp 6654 89
= 4680 4950
imp 6656 89
all 6657
imp 6658 89
+ 477 132
= 4694 6660
imp 6661 89
all 6662
imp 6663 89
+ 6660 1
= 6665 5
imp 6666 89
all 6667
imp 6668 89
imp 6669 4706
imp 6664 6670
+ 0 117
spec 4721 602 4722
spec 6671 6672 6673
= 570 602
= 4679 1
imp 6676 4706
spec 115 570 918
spec 6677 602 6678
= 1 4950
spec 1166 17 1167
refl 602
law 6682
subst 6680 602 570 6681 6683
mp 6675 6679 6684
mp 6659 6674 6685
= 133 6627
imp 6687 89
all 6688
imp 6689 89
= 6665 477
imp 6691 89
all 6692
imp 6693 89
imp 4736 6669
imp 6694 6695
+ 734 477
+ 6697 1
= 6698 17
imp 6699 89
all 6700
imp 6701 89
= 6698 5
imp 6703 89
all 6704
imp 6705 89
imp 113 6706
imp 6702 6707
all 6708
spec 130 602 918
spec 6709 117 6710
spec 6696 6672 6711
mp 6615 6712 918
= 117 6672
imp 3283 4736
spec 115 117 918
spec 6715 6672 6716
= 1 6627
spec 3 117 918
refl 6672
law 6720
subst 6718 6672 117 6719 6721
mp 6714 6717 6722
mp 6690 6713 6723
mp 6655 6686 6724
mp 6631 6651 6725
mp 6625 6626 6726
mp 270 6621 6727
intro 6728
= 3278 132
imp 6730 89
all 6731
imp 6732 89
= 6611 568
imp 6734 89
all 6735
imp 6736 89
= 6665 1142
imp 6738 89
all 6739
imp 6740 89
+ 1142 1
= 6742 5
imp 6743 89
all 6744
imp 6745 89
imp 6746 6669
imp 6741 6747
spec 6709 450 6710
spec 6748 117 6749
= 602 450
= 4950 1
imp 6752 6669
spec 115 602 918
spec 6753 450 6754
= 1 568
refl 450
law 6757
subst 6756 450 602 918 6758
mp 6751 6755 6759
mp 6737 6750 6760
= 5427 132
imp 6762 89
all 6763
imp 6764 89
= 3278 3272
imp 6766 89
all 6767
imp 6768 89
= 6742 3295
imp 6770 89
all 6771
imp 6772 89
+ 3295 1
= 6774 5
imp 6775 89
all 6776
imp 6777 89
imp 6778 6746
imp 6773 6779
+ 1145 1
= 6781 17
imp 6782 89
all 6783
imp 6784 89
= 6781 5
imp 6786 89
all 6787
imp 6788 89
imp 113 6789
imp 6785 6790
all 6791
spec 130 450 918
spec 6792 448 6793
spec 6780 117 6794
= 4098 734
imp 6796 89
all 6797
imp 6798 89
= 6742 735
imp 6800 89
all 6801
imp 6802 89
imp 113 6803
imp 6799 6804
= 4344 1104
imp 6806 89
all 6807
imp 6808 89
+ 1352 1
= 6810 1105
imp 6811 89
all 6812
imp 6813 89
imp 113 6814
imp 6809 6815
all 6816
= 4399 117
imp 6818 89
all 6819
imp 6820 89
+ 4056 1
= 6822 153
imp 6823 89
all 6824
imp 6825 89
imp 113 6826
imp 6821 6827
all 6828
all 6829
spec 162 132 918
spec 6830 132 6831
spec 6817 1 6832
spec 6805 5 6833
spec 97 132 918
mp 4747 6834 6835
mp 209 6836 6424
mp 6769 6795 6837
= 448 117
= 3272 1
imp 6840 6778
spec 115 448 918
spec 6841 117 6842
mp 6839 6843 918
mp 6765 6838 6844
mp 6733 6761 6845
mp 6615 6729 6846
mp 6610 918 6847
intro 6848
= 737 132
imp 6850 89
all 6851
imp 6852 89
spec 6851 1 918
= 4547 4950
+ 1 735
= 6856 1165
= 735 132
imp 6857 6858
+ 1 1352
= 6860 13
= 1352 5
imp 6861 6862
all 6863
spec 46 571 918
spec 6864 117 6865
spec 6859 132 6866
= 736 1
+ 3272 571
+ 3295 735
= 6870 1
* 477 25
* 734 140
= 6873 1
= 6873 737
refl 6872
law 6876
subst 6875 25 5 918 6877
subst 6874 568 4950 918 6878
= 1 6873
* 734 118
+ 3295 737
= 6881 6882
* 1104 8
+ 1105 1107
= 6884 6885
all 6886
spec 74 477 918
spec 6887 17 6888
spec 6883 1 6889
subst 6880 6872 6869 6890 6877
subst 6871 6872 4950 6879 6891
= 736 6856
= 1 3295
refl 3272
law 6895
subst 6894 3272 132 918 6896
refl 4547
law 6898
subst 6893 132 3272 6897 6899
subst 6868 6869 4950 6892 6900
mp 6855 6867 6901
mp 6607 6854 6902
intro 6903
mp 6853 918 6904
intro 6905
gen 6906
mp 112 918 6907
intro 6908
dne 6909
mp 6610 918 6910
intro 6911
mp 205 6849 6912
intro 6913
dne 6914
mp 6610 918 6915
intro 6916
gen 6917
mp 6606 918 6918
intro 6919
dne 6920
mp 6572 918 6921
intro 6922
gen 6923
mp 412 918 6924
intro 6925
dne 6926
intro 6927
intro 6928
gen 6929
gen 6930
gen 6931
mp 426 6603 6932
intro 6933
spec 219 1 918
spec 218 0 6935
mp 407 6936 918
mp 102 6937 5337
intro 6938
gen 6939
mp 409 6934 6940
intro 6941
spec 970 1 918
subst 333 5 389 918 1928
= 2273 1
= 2276 1
+ 1 55
= 2279 8
spec 56 1 918
refl 6947
law 6950
subst 6948 55 1 6949 6951
+ 1 2109
= 2276 6953
refl 2149
law 6955
subst 6954 55 1 6949 6956
subst 6946 6947 389 6952 6957
spec 2150 1 2156
subst 6945 2149 389 6958 6959
= 849 64
subst 6961 359 2062 2208 2466
subst 2386 2148 389 6960 6962
subst 2386 389 5 6944 6963
mp 394 6943 6964
intro 6965
mp 972 918 6966
intro 6967
gen 6968
mp 392 918 6969
intro 6970
dne 6971
intro 6972
mp 398 918 6973
spec 885 1 918
subst 2464 371 5 918 2466
subst 519 371 389 6963 6976
mp 390 6975 6977
intro 6978
mp 887 918 6979
intro 6980
gen 6981
mp 396 918 6982
intro 6983
dne 6984
intro 6985
mp 399 6974 6986
intro 6987
gen 6988
mp 403 6942 6989
intro 6990
= 8 51
imp 6992 89
all 6993
imp 6994 89
spec 218 51 6935
spec 357 1 918
spec 356 51 6997
mp 380 918 918
intro 6999
intro 7000
mp 382 918 7001
intro 7002
dne 7003
spec 231 51 918
mp 366 7004 7005
mp 370 918 918
intro 7007
intro 7008
mp 378 7006 7009
intro 7010
dne 7011
mp 370 6998 7012
mp 6995 6996 7013
mp 225 7014 5342
intro 7015
intro 7016
gen 7017
gen 7018
mp 388 6991 7019
intro 7020
+ 2168 1
= 7022 2164
imp 7023 89
all 7024
imp 7025 89
= 5148 18
imp 7027 89
all 7028
imp 7029 89
imp 7030 4669
all 7031
spec 171 5 918
spec 7032 1 7033
spec 169 51 7034
= 174 2164
imp 7036 89
all 7037
imp 7038 89
= 7022 173
imp 7040 89
all 7041
imp 7042 89
+ 117 51
+ 7044 1
= 7045 233
imp 7046 89
all 7047
imp 7048 89
= 7045 5
imp 7050 89
all 7051
imp 7052 89
imp 2349 7053
imp 7049 7054
+ 132 51
+ 7056 1
= 7057 17
imp 7058 89
all 7059
imp 7060 89
= 7057 5
imp 7062 89
all 7063
imp 7064 89
imp 113 7065
imp 7061 7066
all 7067
spec 130 2164 918
spec 7068 6 7069
spec 7055 2270 7070
= 2164 6
imp 2170 7053
spec 115 2164 918
spec 7073 6 7074
= 1 173
refl 6
law 7077
subst 7076 6 2063 2187 7078
subst 2170 2063 6 7079 2167
mp 7072 7075 7080
mp 7043 7071 7081
= 7 2164
imp 7083 89
all 7084
imp 7085 89
imp 191 2349
imp 5865 7087
spec 4524 198 4525
spec 7088 2270 7089
mp 178 7090 918
= 198 2270
= 6 1
imp 7093 191
spec 115 198 918
spec 7094 2270 7095
= 1 2164
spec 15 1 918
spec 14 51 7098
refl 2270
law 7100
subst 7097 2270 221 7099 7101
= 2164 1
s 3222
= 2172 198
add0 1
law 7106
refl 7104
law 7108
subst 7105 3222 1 7107 7109
addS 1 0
law 7111
subst 7103 7104 198 7110 7112
subst 7097 2270 198 7113 7101
subst 7093 2270 221 7099 7114
subst 7093 221 2270 7102 7115
mp 7092 7096 7116
mp 7086 7091 7117
mp 7039 7082 7118
mp 7026 7035 7119
intro 7120
gen 7121
gen 7122
mp 358 7021 7123
intro 7124
= 256 132
imp 7126 89
imp 255 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 225 7135
spec 268 5 918
spec 7136 1 7137
mp 225 7138 5342
imp 327 89
all 7140
imp 7141 89
imp 5522 89
all 7143
imp 7144 89
spec 7143 1 918
imp 286 5522
imp 517 5548
all 7148
imp 5642 5575
all 7150
all 7151
spec 331 117 918
spec 7152 17 7153
spec 7149 5 7154
spec 7147 1 7155
mp 260 7156 918
mp 327 7146 7157
intro 7158
mp 7145 918 7159
intro 7160
gen 7161
mp 262 918 7162
intro 7163
dne 7164
mp 7142 918 7165
intro 7166
gen 7167
mp 265 7139 7168
intro 7169
dne 7170
mp 353 918 7171
intro 7172
= 5 5
imp 196 7174
+ 59 17
= 7176 17
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 191 7181
imp 7182 89
imp 225 7183
imp 7184 89
imp 7175 7185
imp 7186 89
spec 351 5 918
intro 1928
mp 7175 918 7189
spec 2567 1 2568
mp 225 7191 918
mp 2565 7192 4863
intro 7193
dne 7194
intro 7195
mp 7184 7190 7196
intro 7197
mp 7187 7188 7198
intro 7199
mp 353 918 7200
intro 7201
mp 197 7173 7202
intro 7203
dne 7204
gen 7205
gen 7206
mp 355 7125 7207
intro 7208
spec 2567 17 2568
= 221 173
imp 7211 89
all 7212
imp 7213 89
imp 191 225
imp 7214 7215
spec 2787 198 2788
spec 7216 17 7217
spec 2795 1 2796
mp 102 7219 5337
mp 231 7218 7220
mp 255 918 918
intro 7222
intro 7223
mp 259 918 7224
intro 7225
dne 7226
mp 255 7221 7227
mp 276 7210 7228
mp 3484 7229 6618
intro 7230
dne 7231
intro 7232
mp 314 918 7233
mp 255 918 7227
spec 318 5 918
mp 259 918 5657
intro 7237
dne 7238
mp 257 7236 7239
intro 7240
mp 320 7235 7241
intro 7242
intro 7243
mp 324 7234 7244
intro 7245
intro 7246
gen 7247
gen 7248
gen 7249
gen 7250
mp 332 7209 7251
intro 7252
imp 5461 89
imp 517 89
all 7255
imp 7256 89
imp 2889 7257
imp 7258 89
imp 2885 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
spec 7262 5 918
imp 286 5632
imp 517 5536
all 7267
imp 5642 5562
all 7269
all 7270
spec 297 117 918
spec 7271 17 7272
spec 7268 5 7273
spec 7266 1 7274
mp 260 7275 918
mp 293 7265 7276
intro 7277
mp 7264 918 7278
intro 7279
gen 7280
mp 262 918 7281
intro 7282
dne 7283
mp 7254 918 7284
intro 7285
gen 7286
mp 265 7139 7287
intro 7288
dne 7289
mp 310 918 7290
intro 7291
imp 196 3157
+ 3212 1
= 7294 17
imp 7295 89
imp 338 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 225 7301
imp 7302 89
imp 7293 7303
imp 7304 89
spec 308 0 918
mp 7293 918 3209
mp 7302 7307 7196
intro 7308
mp 7305 7306 7309
intro 7310
mp 310 918 7311
intro 7312
mp 197 7292 7313
intro 7314
dne 7315
gen 7316
gen 7317
mp 312 7253 7318
intro 7319
mp 272 918 7233
spec 287 1 918
mp 260 7322 918
intro 7323
intro 7324
mp 290 7321 7325
intro 7326
intro 7327
gen 7328
gen 7329
gen 7330
gen 7331
mp 298 7320 7332
intro 7333
spec 226 1 918
mp 225 7335 918
imp 5455 89
all 7337
imp 7338 89
imp 5467 89
all 7340
imp 7341 89
subst 333 5 198 918 1928
= 7 173
imp 7344 89
all 7345
imp 7346 89
+ 5885 5
= 7348 132
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7347 7353
imp 7354 89
imp 7355 89
all 7356
spec 250 1 918
spec 249 17 7358
= 7 475
imp 7360 89
all 7361
imp 7362 89
+ 5896 1
= 7364 477
imp 7365 89
imp 7363 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
= 7 478
imp 7375 89
all 7376
imp 7377 89
+ 483 1
= 7379 734
imp 7380 89
imp 7378 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
spec 7387 1 918
= 174 233
imp 7391 89
all 7392
imp 7393 89
imp 7394 7350
imp 7395 89
spec 7369 5 918
mp 7394 918 918
mp 7349 7398 918
intro 7399
mp 7396 7397 7400
intro 7401
mp 7371 7390 7402
intro 7403
mp 7389 918 7404
intro 7405
gen 7406
mp 7351 918 7407
intro 7408
dne 7409
intro 7410
mp 7352 918 918
intro 7412
intro 7413
mp 7354 918 7414
intro 7415
dne 7416
mp 7352 7411 7417
intro 7418
mp 7347 918 918
intro 7420
intro 7421
mp 7354 918 7422
intro 7423
dne 7424
mp 7347 7419 7425
intro 7426
mp 7355 7427 918
mp 7374 918 7428
intro 7429
gen 7430
mp 7357 7359 7431
intro 7432
dne 7433
subst 7342 198 5 7343 7434
mp 7339 918 7435
intro 7436
gen 7437
mp 201 7336 7438
intro 7439
dne 7440
intro 7441
gen 7442
gen 7443
mp 269 7334 7444
intro 7445
= 239 173
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 237 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 249 7456
all 7457
= 7348 0
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7347 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
ind 249
+ 58 0
= 7470 0
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 231 7475
imp 7476 89
spec 7466 0 918
spec 231 1 918
mp 231 918 7479
* 198 0
+ 7481 0
= 7482 0
spec 7472 0 918
* 6 0
+ 7485 0
= 7486 1
mul0 198
law 7488
add0 7481
law 7490
subst 7487 7481 0 7489 7491
mp 7483 7484 7492
intro 7493
mp 7474 7480 7494
intro 7495
mp 7477 7478 7496
intro 7497
mp 7468 7469 7498
+ 486 5
= 7500 233
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7363 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
mp 243 918 918
intro 7511
intro 7512
mp 245 918 7513
intro 7514
dne 7515
* 478 1
+ 7517 5
= 7518 475
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7378 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
= 6 233
imp 7529 89
s 173
+ 7531 1
= 7532 475
imp 7533 89
all 7534
imp 7535 89
+ 486 173
= 7537 233
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
spec 7526 6 918
= 174 475
imp 7546 89
all 7547
imp 7548 89
imp 2163 89
s 233
+ 7551 1
= 7552 5
imp 7553 89
all 7554
imp 7555 89
imp 7550 7556
imp 2349 7557
spec 215 6 918
spec 7558 233 7559
mp 7549 7560 918
mp 7530 7561 918
mp 7536 918 7562
+ 238 6
= 7564 173
spec 7539 1 918
+ 483 173
= 7567 1
s 239
+ 483 17
s 7570
= 7571 198
refl 7569
law 7573
subst 7572 239 17 918 7574
addS 238 5
law 7576
subst 7568 7569 173 7575 7577
mp 7565 7566 7578
intro 7579
mp 7541 7563 7580
intro 7581
mp 7544 7545 7582
intro 7583
mp 7528 918 7584
intro 7585
+ 486 0
= 7587 233
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 2778 7592
imp 7593 89
spec 7526 0 918
spec 231 117 918
mp 2778 918 7596
* 233 198
+ 7598 0
= 7599 173
spec 7589 198 918
+ 6312 0
= 7602 1
+ 238 233
= 6155 1
+ 64 1
+ 64 173
= 7606 7607
= 1 475
subst 7076 6 233 918 7078
refl 233
law 7611
subst 7609 233 6 7610 7612
+ 58 6
refl 7614
law 7615
subst 7608 6 233 7613 7616
subst 7605 7564 173 7578 7617
mulS 233 1
law 7619
add0 7598
law 7621
subst 7603 7598 7604 7620 7622
subst 7603 7604 173 7618 7623
mp 7600 7601 7624
intro 7625
mp 7591 7597 7626
intro 7627
mp 7594 7595 7628
intro 7629
mp 7528 918 7630
intro 7631
mp 7530 7586 7632
intro 7633
dne 7634
mp 7528 918 7635
intro 7636
gen 7637
mp 242 7516 7638
intro 7639
dne 7640
intro 7641
mp 237 918 918
intro 7643
intro 7644
mp 245 918 7645
intro 7646
dne 7647
mp 237 7642 7648
mp 7510 918 7649
intro 7650
gen 7651
mp 248 918 7652
intro 7653
dne 7654
intro 7655
gen 7656
mp 7458 7499 7657
gen 7658
mp 251 7446 7659
intro 7660
gen 7220
mp 232 7661 7662
intro 7663
spec 203 1 918
mp 197 7665 7194
intro 7666
gen 7667
mp 227 7664 7668
intro 7669
spec 4524 1 4525
spec 4578 5 7671
imp 520 2349
imp 126 7673
spec 215 5 918
spec 7674 1 7675
mp 113 7676 918
mp 192 7677 918
mp 191 7672 7678
mp 209 7679 918
mp 4603 4604 7680
intro 7681
dne 7682
intro 7683
intro 7684
gen 7685
gen 7686
mp 220 7670 7687
intro 7688
mp 197 7665 918
= 476 117
imp 7691 89
all 7692
imp 7693 89
spec 7692 1 918
+ 475 5
= 7696 1
= 1 138
refl 140
law 7699
subst 7698 140 17 918 7700
subst 313 17 140 7701 6617
= 7696 133
+ 51 4143
+ 117 198
+ 132 6
= 1 7706
= 7706 1
+ 117 221
+ 132 2063
= 7710 1
+ 51 118
+ 51 4737
= 7713 221
spec 1166 1 1167
refl 7712
law 7716
subst 7714 118 4143 7715 7717
+ 132 221
+ 51 133
= 7719 7720
+ 477 8
+ 5 1310
= 7722 7723
all 7724
spec 34 117 918
spec 7725 51 7726
spec 7721 1 7727
subst 7711 7712 7704 7718 7728
= 7706 133
refl 7705
law 7731
subst 7730 198 221 7115 7732
subst 7708 7709 7704 7729 7733
subst 7707 7705 7704 7734 7732
+ 51 117
+ 7736 1
+ 51 132
+ 7738 5
= 7739 1
+ 7738 1
= 7741 7720
spec 2094 117 2095
spec 7742 1 7743
subst 7740 7712 7704 7718 7744
= 7696 13
= 475 1
spec 1166 51 1167
= 1 7056
= 7056 1
s 3951
s 4991
= 7752 198
refl 7751
law 7754
subst 7753 3951 117 3953 7755
addS 117 0
law 7757
subst 7750 7751 233 7756 7758
refl 7044
law 7760
subst 7749 7044 233 7759 7761
subst 7747 7044 7736 7748 7762
refl 498
law 7764
subst 7746 233 7736 7763 7765
subst 7697 7737 7704 7745 7766
subst 7697 7704 7705 7735 7767
subst 7703 198 5 7343 7768
subst 7697 140 17 7702 7769
mp 2651 7695 7770
intro 7771
mp 7694 918 7772
intro 7773
gen 7774
mp 201 7690 7775
intro 7776
dne 7777
mp 2654 918 7778
intro 7779
= 117 118
subst 7781 0 1 4863 4869
subst 4855 25 5 918 7782
mp 37 918 7783
intro 7784
dne 7785
mp 2654 918 7786
intro 7787
mp 197 7780 7788
intro 7789
dne 7790
mp 2654 918 7791
intro 7792
gen 7793
mp 112 918 7794
intro 7795
dne 7796
intro 7797
intro 7798
gen 7799
gen 7800
mp 216 7689 7801
intro 7802
imp 191 89
= 8 173
imp 7805 89
all 7806
imp 7807 89
imp 7804 7808
all 7809
imp 211 7810
all 7811
imp 102 89
imp 7813 407
all 7814
ind 211
mp 102 918 5337
intro 7817
dne 7818
intro 7819
gen 7820
mp 7815 7816 7821
= 25 233
imp 7823 89
all 7824
imp 7825 89
= 8 475
imp 7827 89
all 7828
imp 7829 89
spec 180 1 918
spec 179 17 7831
imp 4515 89
imp 7833 5874
spec 7834 1 918
imp 4515 5833
spec 180 17 918
spec 7836 1 7837
mp 126 7838 918
subst 2782 198 5 7343 7839
mp 2654 918 7840
intro 7841
mp 4639 7835 7842
mp 4484 7832 7843
subst 7830 198 5 7343 7844
mp 7826 918 7845
intro 7846
gen 7847
mp 201 7690 7848
intro 7849
dne 7850
mp 7808 918 7851
intro 7852
= 8 233
imp 7854 89
all 7855
imp 7856 89
spec 102 6 918
subst 7857 0 1 4863 7858
mp 7808 918 7859
intro 7860
mp 197 7853 7861
intro 7862
dne 7863
intro 7864
gen 7865
intro 7866
gen 7867
mp 7812 7822 7868
mp 212 7803 7869
intro 7870
= 198 0
imp 7872 89
= 6 198
imp 7874 89
all 7875
imp 7876 89
imp 7873 7877
imp 203 7878
all 7879
imp 3157 89
= 0 198
imp 7882 89
all 7883
imp 7884 89
imp 7881 7885
ind 203
mp 3157 918 3208
intro 7888
dne 7889
intro 7890
mp 7886 7887 7891
= 198 198
spec 7875 1 918
refl 198
law 7895
mp 7893 7894 7896
intro 7897
intro 7898
intro 7899
gen 7900
mp 7880 7892 7901
mp 204 7871 7902
intro 7903
mp 191 7672 918
spec 115 1 918
spec 114 5 7906
mp 361 7907 3922
mp 209 7905 7908
mp 4603 4604 7909
intro 7910
intro 7911
gen 7912
gen 7913
mp 195 7904 7914
intro 7915
nz 1
law 7917
+ 5 198
= 7919 2171
+ 1 6
= 7921 3222
= 6 0
imp 7922 7923
+ 1 173
= 7925 13
= 173 5
imp 7926 7927
all 7928
spec 46 198 918
spec 7929 0 7930
spec 7924 5 7931
+ 17 6
= 7933 1
+ 173 5
= 7935 1
subst 7936 5 2171 4962 918
+ 51 13
= 1 7935
+ 2065 5
= 7940 1
+ 51 18
= 7942 221
refl 2092
law 7944
subst 7943 8 13 6594 7945
spec 2090 1 2096
subst 7941 2092 7938 7946 7947
= 7935 13
refl 7
law 7950
subst 7949 6 2063 2187 7951
subst 7936 2091 7938 7948 7952
subst 7939 7 7938 7953 7951
+ 5 221
+ 17 2063
= 7956 1
spec 2078 1 2084
subst 7957 2092 7938 7946 7958
= 7933 25
refl 7919
law 7961
subst 7960 198 221 7115 7962
subst 7934 7955 7938 7959 7963
subst 7934 7938 7 7954 7964
subst 7934 7 2171 7937 7965
mp 7920 7932 7966
mp 7872 7918 7967
mp 89 918 7968
intro 7969
gen 7970
mp 184 918 7971
intro 7972
dne 7973
intro 7974
gen 7975
mp 187 7916 7976
intro 7977
spec 5863 1 918
+ 233 5
= 7980 198
subst 333 5 25 4841 1928
= 7980 1
+ 51 42
s 25
s 140
= 1 7986
= 7986 1
+ 42 51
+ 629 51
= 7990 1
+ 1 2065
= 7955 2092
spec 34 1 918
spec 33 51 7994
spec 7993 17 7995
+ 1 2168
+ 5 7044
= 7998 8
spec 4144 51 4145
refl 7997
law 8001
subst 7999 2168 2065 8000 8002
= 4605 2080
spec 23 1 918
spec 22 17 8005
spec 8004 51 8006
subst 7991 7997 7992 8003 8007
subst 7991 7992 7984 7996 8008
s 42
= 1 7990
+ 42 0
s 8012
+ 629 0
s 8014
= 8015 198
add0 42
law 8017
refl 8013
law 8019
subst 8016 8012 42 8018 8020
addS 42 0
law 8022
subst 7991 8013 8010 8021 8023
refl 7989
law 8025
subst 8011 7989 8010 8024 8026
= 7986 198
refl 7985
law 8029
subst 8028 25 42 4146 8030
subst 7988 8010 7989 8027 8031
subst 7988 7989 7984 8009 8032
subst 7987 7985 7984 8033 8030
+ 7736 5
= 8035 1
+ 51 140
= 8037 221
refl 2077
law 8039
subst 8038 25 42 4146 8040
= 7737 7712
spec 2094 17 2095
spec 8042 1 8043
subst 8036 2077 7984 8041 8044
= 7980 13
= 233 1
= 1 7044
= 7044 1
= 7751 198
refl 2174
law 8051
subst 8050 2173 17 3942 8052
addS 17 0
law 8054
subst 8049 2174 173 8053 8055
refl 2168
law 8057
subst 8048 2168 173 8056 8058
subst 8047 2168 2065 8000 8059
refl 174
law 8061
subst 8046 173 2065 8060 8062
subst 7983 2089 7984 8045 8063
subst 7983 7984 7985 8034 8064
subst 7981 25 5 7982 8065
mp 175 7979 8066
intro 8067
mp 5865 918 8068
intro 8069
gen 8070
mp 112 918 8071
intro 8072
dne 8073
intro 8074
gen 8075
gen 8076
mp 181 7978 8077
intro 8078
spec 135 1 918
+ 118 5
= 8081 18
= 5148 118
= 4737 117
imp 8083 8084
= 4749 8
= 4748 5
imp 8086 8087
all 8088
spec 40 118 918
spec 8089 17 8090
spec 8085 5 8091
+ 4737 17
= 8093 1
+ 1 629
+ 138 5
= 1 8096
= 8096 1
+ 567 5
= 8099 1
+ 5 4143
spec 2082 1 2083
spec 32 117 8102
+ 17 4737
= 8104 25
refl 2080
law 8106
subst 8105 118 4143 7715 8107
+ 17 133
= 4614 8109
spec 2236 117 2237
spec 8110 1 8111
subst 8100 2080 8101 8108 8112
subst 8100 8101 8095 8103 8113
= 8096 13
refl 164
law 8116
subst 8115 140 629 4434 8117
subst 8098 4605 8095 8114 8118
subst 8097 164 8095 8119 8117
+ 4143 5
+ 4489 17
= 8122 1
+ 1 140
+ 5 138
= 8125 8
refl 8124
law 8127
subst 8126 140 629 4434 8128
+ 4489 1
= 8130 5131
spec 22 117 8005
spec 8131 5 8132
subst 8123 8124 8095 8129 8133
= 8093 42
refl 8081
law 8136
subst 8135 118 4143 7715 8137
subst 8094 8121 8095 8134 8138
subst 8094 8095 164 8120 8139
subst 8094 164 18 918 8140
mp 8082 8092 8141
mp 119 8080 8142
intro 8143
mp 137 918 8144
intro 8145
gen 8146
mp 167 918 8147
intro 8148
dne 8149
intro 8150
gen 8151
gen 8152
gen 8153
mp 172 8079 8154
intro 8155
* 477 117
+ 8157 1
= 8158 151
imp 8159 89
all 8160
imp 8161 89
* 734 132
+ 8163 1
= 8164 8157
imp 8165 89
all 8166
imp 8167 89
+ 1173 450
+ 8157 8169
= 8170 151
spec 8166 8169 918
* 17 132
+ 8173 64
+ 8163 8174
= 8175 1197
= 1 4762
refl 4750
law 8178
subst 8177 4750 132 918 8179
subst 1878 132 4750 8180 5993
* 4762 5
+ 8173 8182
+ 8163 8183
* 4762 1
= 8184 8185
= 1 4737
refl 118
law 8188
subst 8187 118 17 918 8189
subst 313 17 118 8190 6617
= 8184 1
* 117 477
+ 1173 8193
+ 5116 8194
+ 64 8195
* 4750 118
* 4762 4737
= 1 8198
= 8198 1
* 4496 4143
+ 17 734
* 8202 4489
= 8203 1
+ 64 1173
+ 5116 8193
+ 8205 8206
+ 1325 8173
* 132 734
+ 1320 8209
+ 8208 8210
= 8211 1
+ 1173 8206
+ 64 8213
+ 8173 8210
+ 1325 8215
+ 1325 1
= 8216 8217
+ 8173 5126
+ 8173 1
+ 1320 8220
= 8219 8221
+ 8193 8
+ 8193 1
+ 5 8224
= 8223 8225
all 8226
spec 34 1173 918
spec 8227 5116 8228
spec 8222 8193 8229
refl 8214
law 8231
subst 8218 8213 8195 8230 8232
+ 8208 1
+ 1325 8220
= 8234 8235
+ 1327 5
+ 8237 1
+ 1327 8
= 8238 8239
all 8240
spec 23 64 918
spec 8241 1173 8242
spec 8236 8206 8243
subst 8212 8214 8196 8233 8244
* 5 4143
* 477 4143
+ 8246 8247
* 17 4489
* 734 4489
+ 8249 8250
= 8251 1
+ 8205 8247
+ 8208 8250
= 8254 8234
= 8250 1
+ 571 8157
+ 735 8163
= 8258 1
+ 5116 8157
+ 1320 8163
= 8261 5126
spec 5157 117 5158
refl 8260
law 8264
subst 8262 8157 8193 8263 8265
+ 1 8163
= 8258 8267
refl 8257
law 8269
subst 8268 571 5116 5159 8270
subst 8259 8260 8206 8266 8271
* 734 8
+ 735 737
= 8273 8274
spec 6887 1 6888
spec 8275 117 8276
subst 8256 8257 8206 8272 8277
refl 8253
law 8279
subst 8255 8247 8206 8278 8280
+ 1 8250
= 8251 8282
= 8249 1
+ 59 1173
+ 69 8173
+ 1 8173
= 8286 8287
= 70 1171
spec 66 5 918
spec 8289 1 8290
refl 8285
law 8292
subst 8288 59 64 8291 8293
* 117 8
+ 153 315
= 8295 8296
all 8297
spec 74 5 918
spec 8298 1 8299
spec 72 117 8300
subst 8284 8285 8205 8294 8301
refl 8248
law 8303
subst 8283 8246 8205 8302 8304
subst 8252 8253 8207 8281 8305
* 8202 1
+ 70 737
= 8307 8308
* 140 1
+ 315 59
= 8310 8311
all 8312
spec 80 5 918
spec 8313 477 8314
spec 8309 4143 8315
subst 8204 8248 8207 8306 8316
subst 8204 8207 8196 8245 8317
* 4496 118
* 8202 4737
= 8320 8307
refl 8319
law 8322
subst 8321 118 4143 7715 8323
* 1 4737
= 8198 8325
spec 4215 5 4216
refl 8197
law 8328
subst 8326 4750 4496 8327 8329
subst 8200 8319 8201 8324 8330
subst 8200 8201 8196 8318 8331
subst 8199 8197 8196 8332 8329
+ 5116 1173
+ 64 8334
+ 8193 8335
+ 1320 8173
+ 1325 8337
+ 8209 8338
= 8339 1
+ 8193 8334
+ 64 8341
+ 8209 8337
+ 1325 8343
= 8344 8217
= 8343 1
+ 8193 1173
+ 5116 8347
+ 8209 8173
+ 1320 8349
= 8350 5126
+ 8209 1
+ 1 8209
= 8352 8353
spec 15 8193 918
spec 8354 1173 8355
refl 8348
law 8357
subst 8351 8347 8194 8356 8358
+ 8209 5126
+ 1320 8352
= 8360 8361
* 477 1104
+ 8363 8
+ 8363 1
+ 5 8365
= 8364 8366
all 8367
spec 34 8193 918
spec 8368 5116 8369
spec 8362 1173 8370
subst 8346 8348 8195 8359 8371
refl 8342
law 8373
subst 8345 8341 8195 8372 8374
+ 8209 8217
+ 1325 8352
= 8376 8377
spec 8368 64 8369
spec 8378 8334 8379
subst 8340 8342 8196 8375 8380
* 4750 1
+ 1173 8382
+ 8193 8383
+ 8209 8183
= 8385 8352
= 8183 1
+ 64 5116
+ 1173 8388
+ 1325 1320
+ 8173 8390
= 8391 1
+ 1173 5116
+ 64 8393
+ 8173 1320
+ 1325 8395
= 8396 8217
= 8220 8287
spec 15 1173 918
spec 8398 5116 8399
refl 8394
law 8401
subst 8397 8393 8334 8400 8402
+ 8173 8217
= 8404 8235
spec 8227 64 8228
spec 8405 5116 8406
subst 8392 8394 8335 8403 8407
= 8183 8220
= 8182 1
* 4496 1
* 8202 5
= 8412 1
+ 59 571
+ 69 735
= 8415 1
+ 64 571
+ 1325 735
= 8418 8217
refl 8417
law 8420
subst 8419 571 5116 5159 8421
= 8415 6856
refl 8414
law 8424
subst 8423 59 64 8291 8425
subst 8416 8417 8388 8422 8426
spec 8309 1 8315
subst 8413 8414 8388 8427 8428
= 8182 64
refl 8382
law 8431
subst 8430 4750 4496 8327 8432
subst 8410 8411 8388 8429 8433
refl 8383
law 8435
subst 8409 8382 8388 8434 8436
subst 8387 8389 8335 8408 8437
refl 8384
law 8439
subst 8386 8383 8335 8438 8440
+ 1 8183
= 8184 8442
+ 8157 8383
refl 8444
law 8445
subst 8443 8157 8193 8263 8446
subst 8192 8384 8336 8441 8447
subst 8192 8336 8196 8381 8448
subst 8192 8196 8197 8333 8449
subst 8186 118 17 8191 8450
subst 8176 4750 132 8181 8451
mp 8171 8172 8452
intro 8453
mp 8168 918 8454
intro 8455
gen 8456
mp 121 918 8457
intro 8458
dne 8459
mp 8162 918 8460
intro 8461
gen 8462
mp 136 918 8463
intro 8464
dne 8465
intro 8466
intro 8467
gen 8468
gen 8469
gen 8470
gen 8471
mp 163 8156 8472
intro 8473
+ 477 117
+ 8475 1
= 8476 138
imp 8477 89
all 8478
imp 8479 89
+ 734 132
+ 8481 1
= 8482 8475
imp 8483 89
all 8484
imp 8485 89
+ 8475 8
= 8487 138
spec 8484 8 918
+ 8481 18
= 8490 4143
= 8490 4763
= 8490 1
+ 5 5082
+ 1 8494
+ 4750 118
+ 4762 4737
= 1 8497
= 8497 1
+ 4496 4143
+ 8202 4489
= 8501 1
+ 1 5082
+ 5 8503
spec 32 5082 8102
+ 477 4143
+ 5 8506
+ 734 4489
+ 17 8508
= 8509 25
= 8508 1
+ 1 8475
+ 5 8481
= 8513 8
spec 4215 117 4216
refl 8512
law 8516
subst 8514 8475 5082 8515 8517
+ 1104 8
+ 5 4344
= 8519 8520
all 8521
spec 34 477 918
spec 8522 1 8523
spec 4100 117 8524
subst 8511 8512 8503 8518 8525
refl 8507
law 8527
subst 8510 8506 8503 8526 8528
+ 8202 1
+ 17 4098
= 8530 8531
spec 2236 477 2237
spec 8532 4143 8533
subst 8502 8507 8504 8529 8534
subst 8502 8504 8495 8505 8535
+ 4496 118
+ 8202 4737
= 8538 8530
refl 8537
law 8540
subst 8539 118 4143 7715 8541
+ 1 4737
= 8497 8543
refl 8496
law 8545
subst 8544 4750 4496 8327 8546
subst 8499 8537 8500 8542 8547
subst 8499 8500 8495 8536 8548
subst 8498 8496 8495 8549 8546
+ 5082 13
+ 5092 4576
= 8552 1
+ 1 4496
+ 117 8554
+ 5 8202
+ 132 8556
= 8557 1
+ 117 4496
+ 1 8559
+ 132 8202
+ 5 8561
= 8562 8
+ 132 25
= 8564 8109
spec 7725 5 7726
spec 8565 477 8566
refl 8560
law 8568
subst 8563 8559 8494 8567 8569
spec 7725 1 7726
spec 5132 4496 8571
subst 8558 8560 8495 8570 8572
+ 477 13
+ 117 8574
+ 734 4576
+ 132 8576
= 8577 133
= 8576 1
+ 1 4750
+ 5 4762
= 8581 8
refl 8580
law 8583
subst 8582 4750 4496 8327 8584
spec 4100 5 8524
subst 8579 8580 8554 8585 8586
refl 8575
law 8588
subst 8578 8574 8554 8587 8589
+ 5092 1
+ 132 4098
= 8591 8592
= 6642 7722
all 8594
spec 23 117 918
spec 8595 477 8596
spec 8593 13 8597
subst 8553 8575 8555 8590 8598
subst 8553 8555 8495 8573 8599
+ 5082 8
+ 5092 18
= 8602 8591
refl 8601
law 8604
subst 8603 8 13 6594 8605
+ 1 18
= 8490 8607
refl 8487
law 8609
subst 8608 8475 5082 8515 8610
subst 8493 8601 8551 8606 8611
subst 8493 8551 8495 8600 8612
subst 8493 8495 8496 8550 8613
subst 8492 118 17 8191 8614
subst 8491 4750 132 8181 8615
mp 8488 8489 8616
intro 8617
mp 8486 918 8618
intro 8619
gen 8620
mp 121 918 8621
intro 8622
dne 8623
mp 8480 918 8624
intro 8625
gen 8626
mp 136 918 8627
intro 8628
dne 8629
intro 8630
intro 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 150 8474 8636
intro 8637
= 5130 17
spec 5424 8 918
+ 477 18
= 8641 1
= 8641 13
= 1 4748
refl 4737
law 8645
subst 8644 4737 117 918 8646
refl 117
law 8648
subst 1014 117 4737 8647 8649
+ 1 4489
+ 4748 5
= 1 8652
= 8652 1
+ 4626 5
= 8655 1
+ 5 1165
spec 32 132 8102
+ 17 4750
= 8659 25
spec 1312 1 1313
refl 5131
law 8662
subst 8660 133 1165 8661 8663
+ 17 1310
= 4627 8665
spec 2236 132 2237
spec 8666 1 8667
subst 8656 5131 8657 8664 8668
subst 8656 8657 8651 8658 8669
= 8652 13
spec 1312 5 1313
refl 5148
law 8673
subst 8671 4737 4489 8672 8674
subst 8654 8130 8651 8670 8675
subst 8653 5148 8651 8676 8674
+ 132 13
+ 477 4576
= 8679 1
+ 5 4748
= 8681 8
refl 8543
law 8683
subst 8682 4737 4489 8672 8684
spec 4101 1 4102
spec 7724 5 8686
subst 8680 8543 8651 8685 8687
= 8641 1310
refl 5130
law 8690
subst 8689 8 13 6594 8691
subst 8642 8678 8651 8688 8692
subst 8642 8651 5148 8677 8693
subst 8643 4737 117 8650 8694
subst 8642 118 17 8191 8695
mp 8639 8640 8696
intro 8697
mp 5426 918 8698
intro 8699
gen 8700
mp 121 918 8701
intro 8702
dne 8703
mp 4669 918 8704
intro 8705
gen 8706
mp 121 918 8707
intro 8708
dne 8709
intro 8710
intro 8711
gen 8712
gen 8713
gen 8714
mp 131 8638 8715
intro 8716
= 2171 1
spec 111 0 918
= 2173 1
subst 8720 5 1 918 2177
mp 8718 8719 8721
intro 8722
intro 8723
gen 8724
gen 8725
mp 116 8717 8726
intro 8727
= 2270 198
spec 105 51 918
= 1 6
subst 8731 198 221 7115 7896
subst 7103 221 198 8732 7099
mp 8729 8730 8733
intro 8734
gen 8735
mp 108 8728 8736
intro 8737
spec 100 1 918
mp 3 8739 5665
intro 8740
gen 8741
mp 103 8738 8742
intro 8743
= 3222 1
spec 95 0 918
mp 8745 8746 7107
intro 8747
gen 8748
mp 98 8744 8749
intro 8750
* 1 0
= 8752 0
spec 90 0 918
mul0 1
law 8755
mp 8753 8754 8756
intro 8757
gen 8758
mp 93 8751 8759
intro 8760
* 69 198
* 5 198
* 17 8763
= 8762 8764
imp 84 8765
all 8766
* 59 0
* 5 8752
= 8768 8769
ind 84
* 69 0
= 8772 1
= 3216 70
= 1 3212
refl 8752
law 8776
subst 8775 8752 0 8756 8777
refl 3212
law 8779
subst 8774 0 8752 8778 8780
= 1 3216
subst 8782 3212 0 3225 8780
subst 2565 3212 8769 8781 8783
mul0 59
law 8785
subst 8773 0 8769 8784 8786
mp 8770 8771 8787
* 281 6
= 8789 1
+ 82 69
* 281 5
+ 8792 281
= 8793 1
+ 83 69
* 117 69
+ 8796 281
= 8797 1
+ 59 5
* 17 8799
+ 69 17
* 117 8801
= 8802 315
* 17 6
= 1 8804
mulS 5 1
law 8806
refl 8763
law 8808
subst 8805 8763 8799 8807 8809
refl 8800
law 8811
subst 8803 8799 8763 8810 8812
= 1 8802
* 117 256
+ 8796 315
= 8815 8816
* 132 8
+ 448 450
= 8818 8819
all 8820
spec 74 17 918
spec 8821 59 8822
spec 8817 5 8823
subst 8814 8800 8795 8824 8812
subst 8798 8800 8764 8813 8825
+ 1 281
= 8793 8827
refl 8791
law 8829
subst 8828 82 83 918 8830
subst 8794 8795 8764 8826 8831
mulS 69 1
law 8833
subst 8790 8791 8764 8832 8834
intro 8835
gen 8836
mp 8767 8788 8837
gen 8838
gen 8839
mp 87 8761 8840
intro 8841
* 602 5
= 8843 1
* 1 18
* 5 602
= 8846 1
+ 1171 64
+ 1173 1325
= 8849 1
+ 70 64
+ 153 1325
= 8852 5300
spec 66 1 918
spec 65 5 8854
refl 8851
law 8856
subst 8853 64 59 8855 8857
+ 1 1325
= 8849 8859
spec 65 17 8854
refl 8848
law 8862
subst 8860 1171 70 8861 8863
subst 8850 8851 77 8858 8864
* 5 118
+ 1173 59
= 8866 8867
spec 74 1 918
spec 73 17 8869
spec 8868 5 8870
subst 8847 8848 77 8865 8871
* 602 1
* 1 602
= 8873 8874
spec 66 18 918
spec 8875 1 8876
subst 8844 8845 77 8872 8877
gen 8878
gen 8879
gen 8880
mp 81 8842 8881
intro 8882
* 17 7919
* 17 198
+ 69 8885
= 8884 8886
imp 72 8887
all 8888
* 5 3222
+ 59 3212
= 8890 8891
ind 72
* 17 2171
= 8894 1
= 69 1
+ 59 0
+ 69 0
= 8898 256
refl 8897
law 8900
subst 8899 0 3212 8783 8901
= 1 8898
add0 59
law 8904
subst 8903 8897 59 8905 8901
subst 8896 8897 8891 8902 8906
= 8894 70
refl 8890
law 8909
subst 8908 3222 1 7107 8910
subst 8895 59 8891 8907 8911
mp 8892 8893 8912
* 117 7933
= 8914 1
* 17 9
s 18
* 117 8917
= 8918 1
+ 68 17
* 117 18
+ 8921 117
= 8922 1
+ 71 17
+ 281 153
+ 8925 117
= 8926 1
+ 70 17
+ 69 8928
+ 153 117
+ 281 8930
= 8931 282
* 117 6
= 1 8933
mulS 17 1
law 8935
refl 8885
law 8937
subst 8934 8885 8928 8936 8938
refl 8929
law 8940
subst 8932 8928 8885 8939 8941
+ 8925 1
+ 281 5300
= 8943 8944
+ 5711 1
+ 503 8
= 8946 8947
all 8948
spec 23 69 918
spec 8949 70 8950
spec 8945 17 8951
subst 8927 8929 8886 8942 8952
= 8922 4143
refl 8920
law 8955
subst 8954 68 71 918 8956
subst 8923 8924 8886 8953 8957
mulS 17 8
law 8959
subst 8919 8920 8886 8958 8960
= 8914 315
addS 5 1
law 8963
refl 8884
law 8965
subst 8962 7919 9 8964 8966
subst 8915 8916 8886 8961 8967
intro 8968
gen 8969
mp 8889 8913 8970
gen 8971
gen 8972
mp 75 8883 8973
intro 8974
* 198 5
= 8763 8976
imp 65 8977
all 8978
= 8752 48
ind 65
= 3212 1
= 1 681
refl 48
law 8984
subst 8983 48 0 3944 8985
subst 8982 0 48 8986 8756
mp 8980 8981 8987
= 8804 1
= 8801 1
+ 64 5
* 6 17
= 1 8992
spec 62 1 918
spec 61 5 8994
refl 8976
law 8996
subst 8993 8976 8991 8995 8997
= 8801 42
refl 8799
law 9000
subst 8999 59 64 918 9001
subst 8990 8991 8976 8998 9002
subst 8989 8799 8976 9003 8807
intro 9004
gen 9005
mp 8979 8988 9006
gen 9007
mp 67 8975 9008
intro 9009
* 6 198
+ 8763 198
= 9011 9012
imp 61 9013
all 9014
+ 8752 0
= 7481 9016
ind 61
= 7485 1
= 1 3213
add0 8752
law 9021
refl 9016
law 9023
subst 9020 9016 8752 9022 9024
subst 2565 8752 9016 9025 8778
subst 9019 0 9016 9026 7489
mp 9017 9018 9027
* 173 6
= 9029 1
+ 5882 173
= 9031 1
+ 60 6
+ 69 5
+ 9034 173
= 9035 1
+ 60 5
s 9037
+ 9034 17
s 9039
= 9040 1
+ 8799 1
s 9042
+ 8801 5
s 9044
= 9045 1
+ 8799 198
+ 8801 6
= 9048 7921
refl 9047
law 9050
subst 9049 8799 8763 8810 9051
= 1 9048
addS 8799 1
law 9054
subst 9053 9047 9043 9055 9051
subst 9046 9047 9012 9052 9056
= 9040 198
+ 9034 1
+ 256 5
= 9059 9060
+ 5663 1
+ 282 5
= 9062 9063
all 9064
spec 29 59 918
spec 9065 1 9066
spec 9061 5 9067
refl 9038
law 9069
subst 9058 9037 9042 9068 9070
subst 9041 9043 9012 9057 9071
addS 60 5
law 9073
subst 9036 9038 9012 9072 9074
= 9031 7925
subst 9076 58 60 918 7616
subst 9032 9033 9012 9075 9077
mulS 6 1
law 9079
subst 9030 7614 9012 9078 9080
intro 9081
gen 9082
mp 9015 9028 9083
gen 9084
mp 63 9010 9085
intro 9086
* 51 198
= 9088 198
imp 56 9089
all 9090
* 51 0
= 9092 0
ind 56
mul0 51
law 9095
mp 9093 9094 9096
* 51 6
= 9098 1
+ 55 51
+ 2109 51
= 9101 1
+ 55 0
s 9103
+ 2109 0
s 9105
= 9106 1
s 55
s 2109
= 9109 198
refl 9108
law 9111
subst 9110 55 1 918 9112
= 9106 198
add0 55
law 9115
refl 9104
law 9117
subst 9114 9103 55 9116 9118
subst 9107 9108 198 9113 9119
addS 55 0
law 9121
subst 9102 9104 198 9120 9122
mulS 51 1
law 9124
subst 9099 9100 198 9123 9125
intro 9126
gen 9127
mp 9091 9097 9128
mp 57 9087 9129
intro 9130
= 5392 1
+ 8752 1
+ 3212 5
= 9134 1
= 9134 13
refl 9133
law 9137
subst 9136 8752 0 8756 9138
subst 9135 2 1 5665 9139
mulS 1 0
law 9141
subst 9132 9133 1 9140 9142
gen 9143
mp 54 9131 9144
intro 9145
* 0 198
= 9147 0
imp 49 9148
all 9149
* 0 0
= 9151 0
ind 49
mul0 0
law 9154
mp 9152 9153 9155
* 0 6
= 9157 1
+ 48 0
+ 681 0
= 9160 1
add0 48
law 9162
subst 9161 48 0 918 9163
mulS 0 1
law 9165
subst 9158 9159 0 9164 9166
intro 9167
gen 9168
mp 9150 9156 9169
mp 50 9146 9170
intro 9171
= 118 25
imp 9173 3253
= 133 8
imp 9175 3332
all 9176
spec 40 17 918
spec 9177 5 9178
spec 9174 1 9179
= 629 1
spec 14 5 7098
subst 9181 13 8 9182 918
subst 4848 42 8 9183 4146
mp 36 9180 9184
intro 9185
gen 9186
gen 9187
gen 9188
mp 47 9172 9189
intro 9190
+ 17 198
= 9192 7919
imp 9193 37
imp 38 9194
all 9195
= 2171 3222
imp 9197 109
ind 38
subst 8720 3222 1 7107 918
subst 519 2171 1 9200 4962
intro 9201
mp 9198 9199 9202
= 7985 9
inj 25 8
law 9205
+ 117 6
= 9207 1
subst 9208 7919 9 8964 918
= 1 9207
addS 17 1
law 9211
refl 9192
law 9213
subst 9210 9192 7985 9212 9214
subst 7988 9192 9 9209 9215
mp 9204 9206 9216
mp 36 918 9217
intro 9218
intro 9219
gen 9220
mp 9196 9203 9221
gen 9222
gen 9223
mp 41 9191 9224
intro 9225
+ 117 18
= 9227 1
+ 602 5
= 9229 1
+ 4576 1
+ 17 118
= 619 9232
spec 2236 17 2237
spec 9233 1 9234
= 9229 13
refl 19
law 9237
subst 9236 18 4576 4586 9238
subst 9230 9231 31 9235 9239
= 1 9229
+ 602 1
+ 117 25
= 9242 9243
spec 5150 5 5151
spec 9244 1 9245
subst 9241 19 20 9246 9238
subst 9228 19 31 9240 9247
gen 9248
gen 9249
gen 9250
mp 35 9226 9251
intro 9252
+ 17 13
+ 140 17
= 1 9255
spec 5150 1 5151
spec 2235 5 9257
refl 26
law 9259
subst 9256 26 9254 9258 9260
= 9227 118
refl 20
law 9263
subst 9262 8 13 6594 9264
subst 9228 9254 26 9261 9265
subst 9230 20 26 9266 9246
gen 9267
gen 9268
gen 9269
mp 30 9253 9270
intro 9271
+ 18 198
+ 17 7919
= 9273 9274
imp 21 9275
all 9276
+ 8 0
+ 5 3222
= 9278 9279
ind 21
+ 18 0
= 9282 1
= 18 25
= 1 2171
refl 3222
law 9286
subst 9285 3222 1 7107 9287
subst 9284 1 3222 9288 4964
add0 8
law 9290
subst 9283 8 9279 9289 9291
mp 9280 9281 9292
+ 602 6
= 9294 1
s 19
s 9229
= 9297 1
s 20
s 9227
= 9300 1
+ 17 9
+ 117 8917
= 9303 118
= 1 7933
subst 9305 7919 9 8964 7962
refl 9302
law 9307
subst 9304 9 7919 9306 9308
= 1 9303
addS 17 8
law 9311
subst 9310 9302 9299 9312 9308
subst 9301 9302 9274 9309 9313
= 9297 198
refl 9296
law 9316
subst 9315 19 20 918 9317
subst 9298 9299 9274 9314 9318
addS 18 1
law 9320
subst 9295 9296 9274 9319 9321
intro 9322
gen 9323
mp 9277 9293 9324
gen 9325
gen 9326
mp 24 9272 9327
intro 9328
+ 198 5
= 7919 9330
imp 14 9331
all 9332
= 3222 2
ind 14
= 1 6632
refl 2
law 9337
subst 9336 2 1 5665 9338
subst 8718 1 2 9339 7107
mp 9334 9335 9340
= 8917 1
s 13
+ 6 17
= 1 9344
spec 11 1 918
spec 10 5 9346
refl 9330
law 9348
subst 9345 9330 9343 9347 9349
= 8917 198
refl 9
law 9352
subst 9351 8 13 918 9353
subst 9342 9343 9330 9350 9354
subst 7934 9 9330 9355 8964
intro 9356
gen 9357
mp 9333 9341 9358
gen 9359
mp 16 9329 9360
intro 9361
+ 6 198
s 7919
= 9363 9364
imp 10 9365
all 9366
+ 198 0
= 9368 7104
ind 10
+ 6 0
= 9371 1
subst 7874 1 3222 9288 7896
add0 198
law 9374
subst 9372 198 7104 9373 9375
mp 9369 9370 9376
+ 173 6
= 9378 1
s 7
s 7935
= 9381 1
s 9
s 8917
= 9384 198
refl 9383
law 9386
subst 9385 9 7919 9306 9387
= 9381 198
refl 9380
law 9390
subst 9389 7 9 918 9391
subst 9382 9383 9364 9388 9392
addS 6 1
law 9394
subst 9379 9380 9364 9393 9395
intro 9396
gen 9397
mp 9367 9377 9398
gen 9399
mp 12 9362 9400
intro 9401
+ 0 198
= 9403 198
imp 3 9404
all 9405
= 3219 0
ind 3
mp 9407 9408 3221
+ 0 6
= 9410 1
s 2
s 6632
= 9413 198
refl 9412
law 9415
subst 9414 2 1 918 9416
addS 0 1
law 9418
subst 9411 9412 198 9417 9419
intro 9420
gen 9421
mp 9406 9409 9422
mp 4 9402 9423"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))))))) :=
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
