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
= 5 0
imp 12 8
all 13
imp 14 8
imp 15 8
imp 11 16
all 17"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
hyp
spec 867 1 869
mp 864 869 869
intro 871
intro 872
mp 866 870 873
intro 874
dne 875
mp 862 876 869
spec 396 1 869
mp 393 869 869
intro 879
intro 880
mp 395 878 881
intro 882
dne 883
mp 391 884 869
mp 387 877 885
intro 886
intro 887
gen 888
intro 889
imp 354 190
+ 843 1
= 892 17
imp 893 83
imp 364 894
imp 895 83
imp 896 83
all 897
imp 898 83
imp 360 899
imp 900 83
imp 891 901
imp 902 83
imp 903 83
all 904
spec 305 1 869
spec 304 353 906
= 17 858
imp 908 83
all 909
imp 910 83
imp 354 327
= 366 111
imp 913 83
all 914
imp 915 83
imp 916 83
imp 364 917
imp 918 83
imp 360 919
imp 920 83
imp 912 921
imp 922 83
imp 923 83
all 924
imp 818 83
all 926
imp 927 83
spec 348 5 869
spec 928 353 929
= 111 858
imp 931 83
all 932
imp 933 83
= 17 844
spec 932 5 869
* 353 17
+ 937 51
= 1 938
= 938 1
imp 354 265
+ 937 1
= 942 111
imp 943 83
imp 364 944
imp 945 83
imp 946 83
all 947
imp 948 83
imp 360 949
imp 950 83
imp 941 951
imp 952 83
imp 354 264
* 353 111
+ 955 1
= 956 126
imp 957 83
imp 364 958
imp 959 83
imp 960 83
all 961
imp 962 83
imp 360 963
imp 964 83
imp 954 965
imp 966 83
imp 354 307
= 366 126
imp 969 83
all 970
imp 971 83
imp 972 83
imp 364 973
imp 974 83
imp 360 975
imp 976 83
imp 968 977
imp 978 83
imp 979 943
imp 967 980
= 942 471
imp 982 83
imp 364 983
imp 984 83
imp 985 83
all 986
imp 987 83
imp 360 988
imp 989 83
imp 941 990
imp 991 83
= 1 126
imp 354 993
= 366 471
imp 995 83
all 996
imp 997 83
imp 998 83
imp 364 999
imp 1000 83
imp 360 1001
imp 1002 83
imp 994 1003
imp 1004 83
= 892 126
imp 1005 1006
imp 992 1007
all 1008
= 276 728
imp 1010 83
imp 274 1011
imp 1012 83
imp 1013 83
all 1014
imp 1015 83
imp 270 1016
imp 1017 83
imp 266 1018
imp 1019 83
= 1 471
imp 264 1021
= 310 728
imp 1023 83
all 1024
imp 1025 83
imp 1026 83
imp 249 1027
imp 1028 83
imp 270 1029
imp 1030 83
imp 1022 1031
imp 1032 83
= 250 471
imp 1033 1034
imp 1020 1035
all 1036
all 1037
spec 536 17 869
spec 1038 353 1039
spec 1009 5 1040
spec 981 1 1041
mp 953 1042 869
mp 923 1043 869
= 938 942
imp 979 378
= 111 383
imp 1047 83
all 1048
imp 1049 83
imp 1050 83
all 1046
imp 1051 1052
imp 1052 1051
imp 1054 83
imp 1053 1055
spec 841 17 869
mp 1053 869 869
intro 1058
intro 1059
mp 1056 1057 1060
intro 1061
dne 1062
mp 1051 1063 869
spec 1046 1 1064
mp 923 1065 869
refl 1
law 1067
subst 355 1 51 1066 1068
refl 844
law 1070
subst 1045 51 1 1069 1071
subst 940 892 17 1044 1072
subst 939 844 17 1073 1071
mp 935 936 1074
intro 1075
mp 934 869 1076
intro 1077
gen 1078
mp 925 930 1079
intro 1080
dne 1081
mp 911 869 1082
intro 1083
gen 1084
mp 905 907 1085
intro 1086
dne 1087
intro 1088
mp 863 869 1089
= 17 383
imp 1091 83
all 1092
imp 1093 83
imp 1094 83
refl 5
law 1096
subst 327 5 858 869 1097
spec 856 1 869
subst 834 858 5 1098 1099
mp 1095 869 1100
intro 1101
gen 1102
mp 861 869 1103
intro 1104
dne 1105
intro 1106
mp 864 1090 1107
intro 1108
gen 1109
mp 868 890 1110
intro 1111
spec 850 1 869
imp 855 849
imp 849 855
imp 1115 83
imp 1114 1116
spec 396 858 869
mp 1114 869 869
intro 1119
intro 1120
mp 1117 1118 1121
intro 1122
dne 1123
mp 855 1124 869
mp 849 1113 1125
intro 1126
gen 1127
mp 857 1112 1128
intro 1129
= 365 938
imp 1131 83
spec 847 5 869
spec 1132 1 1133
mp 845 1134 869
mp 83 869 1135
intro 1136
gen 1137
mp 847 869 1138
intro 1139
dne 1140
intro 1141
gen 1142
mp 851 1130 1143
intro 1144
imp 203 83
s 938
+ 1147 1
= 1148 938
imp 1149 83
all 1150
imp 1151 83
spec 180 844 869
+ 938 1
= 1154 938
imp 1155 83
all 1156
imp 1157 83
+ 955 51
s 1159
+ 1160 1
= 1161 1159
imp 1162 83
all 1163
imp 1164 83
+ 1159 1
= 1166 5
imp 1167 83
all 1168
imp 1169 83
= 1161 5
imp 1171 83
all 1172
imp 1173 83
imp 1170 1174
imp 1165 1175
* 353 126
+ 1177 51
s 1178
+ 1179 1
= 1180 17
imp 1181 83
all 1182
imp 1183 83
= 1180 5
imp 1185 83
all 1186
imp 1187 83
imp 107 1188
imp 1184 1189
all 1190
s 844
spec 124 1192 869
spec 1191 844 1193
spec 1176 844 1194
* 353 167
+ 1196 1
= 1197 938
imp 1198 83
all 1199
imp 1200 83
= 1148 1196
imp 1202 83
all 1203
imp 1204 83
* 353 227
= 1161 1206
imp 1207 83
all 1208
imp 1209 83
+ 1206 1
= 1211 5
imp 1212 83
all 1213
imp 1214 83
imp 1215 1174
imp 1210 1216
* 353 6
spec 1191 1218 1193
spec 1217 844 1219
= 1192 1218
= 1147 1
imp 1222 1174
spec 109 1192 869
spec 1223 1218 1224
+ 5 5
+ 51 1226
+ 51 1227
= 1 1196
= 1196 1
+ 51 51
+ 51 5
* 1231 1232
+ 51 17
* 1231 1234
= 1235 1
+ 1232 1232
+ 1234 1234
= 1238 1
+ 5 1232
+ 51 1240
+ 17 1234
+ 51 1242
= 1243 215
+ 17 215
+ 51 25
= 1245 1246
+ 111 8
+ 5 112
= 1248 1249
all 1250
spec 34 5 869
spec 1251 51 1252
spec 1247 5 1253
refl 1241
law 1255
subst 1244 1240 1227 1254 1256
+ 1234 1
= 1258 1246
+ 1232 1
+ 51 8
= 1260 1261
all 1262
spec 23 51 869
spec 1263 5 1264
spec 1259 1232 1265
subst 1239 1241 1228 1257 1266
* 51 1232
+ 1268 1268
* 51 1234
+ 1270 1270
= 1271 1
+ 1232 1268
+ 1234 1270
= 1274 1258
= 1270 1
* 51 51
* 51 5
+ 1277 1278
* 51 17
+ 1277 1280
= 1281 1
+ 51 1278
+ 51 1280
= 1284 215
spec 56 5 869
refl 1283
law 1287
subst 1285 1278 5 1286 1288
+ 1 1280
= 1281 1290
spec 56 51 869
refl 1279
law 1293
subst 1291 1277 51 1292 1294
subst 1282 1283 1232 1289 1295
* 51 215
+ 1277 55
= 1297 1298
* 51 8
+ 1278 55
= 1300 1301
all 1302
spec 74 51 869
spec 1303 51 1304
spec 1299 5 1305
subst 1276 1279 1232 1296 1306
refl 1273
law 1308
subst 1275 1268 1232 1307 1309
+ 1 1270
= 1271 1311
refl 1269
law 1313
subst 1312 1268 1232 1307 1314
subst 1272 1273 1237 1310 1315
* 1231 1
+ 55 55
= 1317 1318
* 1232 1
+ 55 59
= 1320 1321
all 1322
spec 80 51 869
spec 1323 51 1324
spec 1319 1232 1325
subst 1236 1269 1237 1316 1326
subst 1236 1237 1228 1267 1327
* 1231 6
* 1231 167
= 1330 1317
= 167 1
+ 5 51
= 25 42
spec 15 5 869
spec 1334 51 1335
+ 17 51
= 1 1337
= 1337 1
+ 5 0
s 1340
+ 17 0
s 1342
= 1343 192
add0 5
law 1345
refl 1341
law 1347
subst 1344 1340 5 1346 1348
addS 5 0
law 1350
subst 1339 1341 6 1349 1351
refl 1333
law 1353
subst 1338 1333 6 1352 1354
subst 1332 1333 1232 1336 1355
refl 1329
law 1357
subst 1331 6 1232 1356 1358
* 1 167
= 1196 1360
= 1 1231
= 1231 1
+ 51 0
s 1364
= 1365 192
add0 51
law 1367
refl 1365
law 1369
subst 1366 1364 51 1368 1370
addS 51 0
law 1372
subst 1363 1365 353 1371 1373
refl 1231
law 1375
subst 1362 1231 353 1374 1376
refl 1218
law 1378
subst 1361 353 1231 1377 1379
subst 1230 1329 1233 1359 1380
subst 1230 1233 1228 1328 1381
subst 1229 1218 1228 1382 1379
+ 1227 51
+ 17 17
+ 51 1385
+ 1386 51
= 1387 1
+ 1226 51
+ 51 1389
+ 1385 51
+ 51 1391
= 1392 215
= 1391 1
+ 5 1333
+ 17 1337
= 1396 25
refl 1395
law 1398
subst 1397 1333 1232 1336 1399
+ 1385 1
+ 17 25
= 1401 1402
= 158 1248
all 1404
spec 23 5 869
spec 1405 5 1406
spec 1403 51 1407
subst 1394 1395 1240 1400 1408
subst 1394 1240 1227 1254 1409
refl 1390
law 1411
subst 1393 1389 1227 1410 1412
+ 1386 1
+ 51 1401
= 1414 1415
spec 1263 1226 1264
spec 1416 51 1417
subst 1388 1390 1228 1413 1418
s 1227
= 1 1387
+ 1227 0
s 1422
+ 1386 0
s 1424
= 1425 192
add0 1227
law 1427
refl 1423
law 1429
subst 1426 1422 1227 1428 1430
addS 1227 0
law 1432
subst 1388 1423 1420 1431 1433
refl 1384
law 1435
subst 1421 1384 1420 1434 1436
= 1147 192
+ 1 51
= 938 1439
= 937 1
* 1231 5
* 1231 17
= 1443 1
+ 1278 1278
+ 1280 1280
= 1446 1
+ 5 1278
+ 17 1280
= 1449 25
refl 1448
law 1451
subst 1450 1278 5 1286 1452
= 1446 1290
refl 1445
law 1455
subst 1454 1278 5 1286 1456
subst 1447 1448 1226 1453 1457
spec 1319 5 1325
subst 1444 1445 1226 1458 1459
* 1 17
= 937 1461
refl 843
law 1463
subst 1462 353 1231 1377 1464
subst 1441 1442 1226 1460 1465
subst 1440 843 1226 1466 1071
subst 940 1389 1227 1410 1467
refl 1192
law 1469
subst 1438 844 1227 1468 1470
subst 1222 1420 1384 1437 1471
subst 1222 1384 1228 1419 1472
subst 1222 1228 1218 1383 1473
mp 1221 1225 1474
mp 1205 1220 1475
= 892 938
imp 1477 83
all 1478
imp 1479 83
= 1197 843
imp 1481 83
all 1482
imp 1483 83
= 1211 937
imp 1485 83
all 1486
imp 1487 83
= 942 5
imp 1489 83
all 1490
imp 1491 83
imp 1492 1215
imp 1488 1493
* 353 469
+ 1495 1
= 1496 17
imp 1497 83
all 1498
imp 1499 83
= 1496 5
imp 1501 83
all 1502
imp 1503 83
imp 107 1504
imp 1500 1505
all 1506
spec 124 1218 869
spec 1507 365 1508
spec 1494 844 1509
+ 353 1
= 1511 353
imp 1512 83
all 1513
imp 1514 83
= 492 5
imp 1516 83
all 1517
imp 1518 83
= 1211 843
imp 1520 83
all 1521
imp 1522 83
imp 1519 1523
imp 1515 1524
= 942 843
imp 1526 83
all 1527
imp 1528 83
imp 107 1529
imp 1515 1530
all 1531
= 1511 111
imp 1533 83
all 1534
imp 1535 83
= 942 147
imp 1537 83
all 1538
imp 1539 83
imp 107 1540
imp 1536 1541
all 1542
all 1543
spec 156 353 869
spec 1544 353 1545
spec 1532 6 1546
spec 1525 1 1547
spec 91 353 869
mp 1515 1548 1549
spec 467 1 869
spec 466 5 1551
mp 1146 1552 869
mp 185 1550 1553
mp 1484 1510 1554
= 843 1
imp 1556 1492
spec 109 365 869
spec 1557 844 1558
mp 845 1559 869
mp 1480 1555 1560
mp 1201 1476 1561
mp 1152 1195 1562
spec 91 844 869
mp 1158 1563 1564
mp 1152 1153 1565
mp 83 869 1566
intro 1567
s 937
+ 1569 1
= 1570 937
imp 1571 83
all 1572
imp 1573 83
spec 180 843 869
= 942 937
imp 1576 83
all 1577
imp 1578 83
s 955
+ 1580 1
= 1581 955
imp 1582 83
all 1583
imp 1584 83
= 956 5
imp 1586 83
all 1587
imp 1588 83
= 1581 5
imp 1590 83
all 1591
imp 1592 83
imp 1589 1593
imp 1585 1594
s 1177
+ 1596 1
= 1597 17
imp 1598 83
all 1599
imp 1600 83
= 1597 5
imp 1602 83
all 1603
imp 1604 83
imp 107 1605
imp 1601 1606
all 1607
s 843
spec 124 1609 869
spec 1608 843 1610
spec 1595 843 1611
= 892 937
imp 1613 83
all 1614
imp 1615 83
= 1570 843
imp 1617 83
all 1618
imp 1619 83
= 1581 937
imp 1621 83
all 1622
imp 1623 83
imp 1492 1593
imp 1624 1625
spec 1608 365 1610
spec 1626 843 1627
= 1609 365
= 1569 1
imp 1630 1593
spec 109 1609 869
spec 1631 365 1632
= 1 843
refl 365
law 1635
subst 1634 365 844 869 1636
subst 939 844 1227 1468 1071
s 1226
= 1 1391
+ 1226 0
s 1641
+ 1385 0
s 1643
= 1644 192
add0 1226
law 1646
refl 1642
law 1648
subst 1645 1641 1226 1647 1649
addS 1226 0
law 1651
subst 1394 1642 1639 1650 1652
refl 1389
law 1654
subst 1640 1389 1639 1653 1655
= 1569 192
refl 1609
law 1658
subst 1657 843 1226 1466 1659
subst 1630 1639 1389 1656 1660
subst 1630 1389 1227 1410 1661
subst 1630 1227 844 1638 1662
subst 1630 844 365 1637 1663
mp 1629 1633 1664
mp 1620 1628 1665
spec 1532 1 1546
spec 1531 5 1667
mp 1515 1668 1549
mp 203 1669 869
mp 1616 1666 1670
mp 1574 1612 1671
spec 91 843 869
mp 1579 1672 1673
mp 1574 1575 1674
mp 83 869 1675
intro 1676
mp 1146 1568 1677
intro 1678
dne 1679
intro 1680
gen 1681
gen 1682
mp 848 1145 1683
intro 1684
imp 923 379
spec 381 5 869
spec 1686 1 1687
mp 377 1688 869
= 365 17
imp 1690 83
all 1691
imp 1692 83
imp 1094 1693
imp 1693 1094
imp 1695 83
imp 1694 1696
spec 396 5 869
mp 1695 869 869
intro 1699
intro 1700
mp 1697 1698 1701
intro 1702
dne 1703
imp 190 1693
imp 1693 190
imp 1706 83
imp 1705 1707
= 365 111
imp 1709 83
all 1710
imp 1711 83
imp 190 1712
imp 1712 190
imp 1714 83
imp 1713 1715
imp 1716 83
imp 923 1717
= 70 126
imp 1719 83
all 1720
imp 1721 83
imp 190 1722
imp 1722 190
imp 1724 83
imp 1723 1725
imp 1726 83
imp 818 1727
all 1728
spec 796 5 869
spec 1729 353 1730
spec 1718 1 1731
mp 377 1732 869
mp 1705 869 869
intro 1734
intro 1735
mp 1708 1733 1736
intro 1737
dne 1738
mp 190 1739 869
mp 1693 1704 1740
mp 1094 869 1741
intro 1742
mp 191 1689 1743
intro 1744
gen 1745
intro 1746
mp 837 869 1747
imp 377 83
all 1749
spec 348 1 869
spec 347 353 1751
= 0 51
= 215 51
imp 1754 83
all 1755
imp 1756 83
= 0 1
imp 1758 83
imp 219 1759
spec 188 0 869
spec 1760 51 1761
spec 225 0 869
mp 1757 1762 1763
imp 923 378
spec 1765 1 869
mp 377 1766 869
imp 923 190
all 1768
imp 1094 1769
imp 1769 1094
imp 1771 83
imp 1770 1772
spec 832 5 869
mp 1770 869 869
intro 1775
intro 1776
mp 1773 1774 1777
intro 1778
dne 1779
mp 1094 1780 869
spec 1768 1 1781
mp 377 1782 869
subst 355 1 0 1783 1068
subst 1758 1 51 1767 1784
mp 1753 1764 1785
mp 83 869 1786
intro 1787
gen 1788
mp 1750 1752 1789
intro 1790
dne 1791
intro 1792
intro 1793
mp 838 1748 1794
intro 1795
gen 1796
mp 842 1685 1797
intro 1798
+ 17 843
+ 0 365
= 1800 1801
imp 1802 83
all 1803
imp 1804 83
imp 1805 83
all 1806
imp 1807 83
+ 111 69
+ 0 70
= 1809 1810
imp 1811 83
all 1812
imp 1813 83
imp 1814 83
all 1815
imp 1816 83
imp 344 190
all 1818
imp 219 1819
imp 1817 1820
spec 824 1 869
spec 823 0 1822
spec 1821 353 1823
imp 391 1808
spec 594 353 869
spec 1825 1 1826
mp 392 869 869
intro 1828
intro 1829
mp 395 878 1830
intro 1831
dne 1832
mp 387 1833 869
mp 391 1827 1834
mp 1808 1824 1835
= 1231 353
spec 358 51 869
= 1 353
refl 353
law 1840
subst 1839 353 1231 1377 1841
mp 1837 1838 1842
intro 1843
mp 360 1836 1844
intro 1845
mp 828 869 1846
imp 1808 391
spec 440 353 869
spec 1848 1 1849
+ 111 843
= 1851 1801
imp 1852 83
all 1853
imp 1854 83
imp 1855 83
all 1856
imp 1857 83
+ 126 843
+ 17 365
= 1859 1860
imp 1861 83
all 1862
imp 1863 83
imp 1864 83
all 1865
imp 1866 83
spec 1768 1 869
mp 377 1868 869
+ 111 365
= 1800 1870
imp 1871 83
all 1872
imp 1873 83
imp 1874 83
all 1875
imp 1876 83
= 1851 1860
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
all 1882
imp 1883 83
imp 1884 1877
all 1885
spec 464 353 869
spec 1886 1 1887
spec 1885 5 1888
+ 126 365
= 1800 1890
imp 1891 83
all 1892
imp 1893 83
imp 1894 83
all 1895
imp 1896 83
imp 923 1897
+ 471 309
= 426 1899
imp 1900 83
all 1901
imp 1902 83
imp 1903 83
all 1904
imp 1905 83
imp 818 1906
all 1907
spec 548 5 869
spec 1908 353 1909
spec 1898 1 1910
mp 377 1911 869
mp 1877 1889 1912
subst 1867 1 0 1869 1913
mp 1858 869 1914
intro 1915
gen 1916
mp 1750 1752 1917
intro 1918
dne 1919
mp 1808 1850 1920
mp 391 884 1921
intro 1922
mp 829 1847 1923
intro 1924
gen 1925
mp 833 1799 1926
intro 1927
= 492 17
imp 1929 83
all 1930
imp 1931 83
= 168 126
imp 1933 83
all 1934
imp 1935 83
imp 274 103
imp 1936 1937
imp 651 1938
all 1939
spec 641 5 869
spec 1940 1 1941
spec 639 17 1942
+ 471 147
= 1944 538
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
all 1949
imp 1950 83
+ 728 444
= 443 1952
imp 1953 83
all 1954
imp 1955 83
imp 1956 83
all 1957
imp 1958 83
+ 728 442
= 1960 445
imp 1961 83
all 1962
imp 1963 83
imp 1964 83
all 1965
imp 1966 83
imp 1967 452
imp 1959 1968
+ 126 729
+ 111 731
= 1970 1971
imp 1972 83
all 1973
imp 1974 83
imp 1975 83
all 1976
imp 1977 83
+ 111 729
+ 17 731
= 1979 1980
imp 1981 83
all 1982
imp 1983 83
imp 1984 83
all 1985
imp 1986 83
= 1970 1980
imp 1988 83
all 1989
imp 1990 83
imp 1991 83
all 1992
imp 1993 83
imp 1987 1994
imp 1978 1995
all 1996
all 1997
spec 663 5 869
spec 1998 1 1999
spec 661 111 2000
spec 1969 17 2001
imp 264 993
= 310 471
imp 2004 83
all 2005
imp 2006 83
imp 2007 83
imp 249 2008
imp 2009 83
imp 270 2010
imp 2011 83
imp 2003 2012
imp 2013 83
= 453 1952
imp 2015 83
all 2016
imp 2017 83
imp 2018 83
all 2019
imp 2020 83
imp 2014 2021
imp 265 1021
= 333 728
imp 2024 83
all 2025
imp 2026 83
imp 2027 83
imp 332 2028
imp 2029 83
imp 297 2030
imp 2031 83
imp 2023 2032
imp 2033 83
v n7
+ 2035 309
= 426 2036
imp 2037 83
all 2038
imp 2039 83
imp 2040 83
all 2041
imp 2042 83
imp 2034 2043
all 2044
spec 548 111 869
spec 2045 5 2046
spec 2022 1 2047
mp 818 2048 869
mp 1906 2002 2049
mp 1951 2050 869
mp 545 1943 2051
mp 815 869 869
intro 2053
intro 2054
mp 817 869 2055
intro 2056
dne 2057
= 215 227
imp 2059 83
all 2060
imp 2061 83
= 215 469
imp 2063 83
all 2064
imp 2065 83
= 470 5
imp 2067 83
all 2068
imp 2069 83
imp 2070 219
imp 2066 2071
imp 107 219
imp 297 2073
all 2074
spec 124 51 869
spec 2075 167 2076
spec 2072 5 2077
= 2 111
imp 2079 83
all 2080
imp 2081 83
imp 96 225
spec 174 0 869
spec 2083 17 2084
spec 96 17 869
mp 2082 2085 2086
mp 2062 2078 2087
mp 1932 2088 869
mp 297 2058 2089
mp 332 869 869
intro 2091
intro 2092
mp 813 2090 2093
intro 2094
dne 2095
mp 332 2052 2096
mp 1932 2097 869
intro 2098
gen 2099
intro 2100
intro 2101
gen 2102
gen 2103
gen 2104
mp 825 1928 2105
intro 2106
+ 126 147
= 2108 427
imp 2109 83
all 2110
imp 2111 83
imp 2112 83
all 2113
imp 2114 83
+ 0 444
= 453 2116
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
all 2121
imp 2122 83
imp 2123 415
spec 440 5 869
spec 2124 17 2125
+ 471 442
= 2127 445
imp 2128 83
all 2129
imp 2130 83
imp 2131 83
all 2132
imp 2133 83
+ 17 562
= 2135 575
imp 2136 83
all 2137
imp 2138 83
imp 2139 83
all 2140
imp 2141 83
imp 651 2142
all 2143
spec 464 5 869
spec 2144 1 2145
spec 462 17 2146
+ 471 444
= 453 2148
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
imp 321 2155
imp 265 993
= 333 471
imp 2158 83
all 2159
imp 2160 83
imp 2161 83
imp 332 2162
imp 2163 83
imp 297 2164
imp 2165 83
imp 2157 2166
imp 2167 83
+ 728 309
= 426 2169
imp 2170 83
all 2171
imp 2172 83
imp 2173 83
all 2174
imp 2175 83
imp 2168 2176
all 2177
spec 548 17 869
spec 2178 5 2179
spec 2156 1 2180
mp 344 2181 869
mp 545 2147 2182
subst 2134 1 0 869 2183
mp 2115 2126 2184
intro 2185
mp 789 869 2186
imp 264 190
= 310 0
imp 2189 83
all 2190
imp 2191 83
imp 2192 83
imp 249 2193
imp 2194 83
imp 270 2195
imp 2196 83
imp 2188 2197
imp 2198 83
imp 2199 83
all 2200
imp 781 83
all 2202
imp 2203 83
spec 348 0 869
spec 2204 5 2205
= 111 0
imp 2207 190
= 215 126
imp 2209 83
all 2210
imp 2211 83
+ 444 5
= 2213 0
imp 2214 83
all 2215
imp 2216 83
imp 2217 83
imp 274 2218
imp 2219 83
imp 2212 2220
imp 2221 83
imp 2208 2222
imp 2223 83
imp 2224 190
spec 783 17 869
spec 2225 1 2226
mp 2199 2227 869
= 2127 2116
imp 2229 83
all 2230
imp 2231 83
imp 2232 83
all 2233
imp 2234 83
imp 2235 103
imp 103 2235
imp 2237 83
imp 2236 2238
= 17 126
imp 2207 2240
= 492 126
imp 2242 83
all 2243
imp 2244 83
+ 444 111
= 2246 471
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
imp 2245 2251
imp 2252 83
imp 2212 2253
imp 2254 83
imp 2241 2255
imp 2256 83
+ 728 562
+ 0 565
= 2258 2259
imp 2260 83
all 2261
imp 2262 83
imp 2263 83
all 2264
imp 2265 83
imp 2266 513
imp 513 2266
imp 2268 83
imp 2267 2269
imp 2270 83
imp 2224 2271
imp 2257 2272
= 5 471
imp 692 2274
= 703 728
imp 2276 83
all 2277
imp 2278 83
imp 2279 83
imp 702 2280
imp 2281 83
imp 698 2282
imp 2283 83
imp 2275 2284
imp 2285 83
imp 692 190
= 716 0
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
imp 506 2292
imp 2293 83
imp 698 2294
imp 2295 83
imp 2287 2296
imp 2297 83
+ 2035 729
+ 0 731
= 2299 2300
imp 2301 83
all 2302
imp 2303 83
imp 2304 83
all 2305
imp 2306 83
imp 2307 103
imp 103 2307
imp 2309 83
imp 2308 2310
imp 2311 83
imp 2298 2312
imp 2286 2313
all 2314
= 471 0
= 5 728
imp 2316 2317
= 215 728
imp 2319 83
all 2320
imp 2321 83
= 168 728
imp 2323 83
all 2324
imp 2325 83
+ 731 17
= 2327 2035
imp 2328 83
all 2329
imp 2330 83
imp 2331 83
imp 2326 2332
imp 2333 83
imp 2322 2334
imp 2335 83
imp 2318 2336
imp 2337 83
imp 2316 327
= 7 728
imp 2340 83
all 2341
imp 2342 83
+ 731 5
= 2344 111
imp 2345 83
all 2346
imp 2347 83
imp 2348 83
imp 2343 2349
imp 2350 83
imp 2322 2351
imp 2352 83
imp 2339 2353
imp 2354 83
v n8
* 2035 5
+ 2356 2357
* 2035 1
+ 126 2359
= 2358 2360
imp 2361 83
all 2362
imp 2363 83
imp 2364 83
all 2365
imp 2366 83
imp 2367 103
imp 103 2367
imp 2369 83
imp 2368 2370
imp 2371 83
imp 2355 2372
imp 2338 2373
all 2374
all 2375
= 728 0
imp 2377 693
= 215 2035
imp 2379 83
all 2380
imp 2381 83
= 168 2035
imp 2383 83
all 2384
imp 2385 83
+ 2359 17
= 2387 126
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 2386 2392
imp 2393 83
imp 2382 2394
imp 2395 83
imp 2378 2396
imp 2397 83
imp 2377 327
= 7 2035
imp 2400 83
all 2401
imp 2402 83
+ 2359 5
= 2404 111
imp 2405 83
all 2406
imp 2407 83
imp 2408 83
imp 2403 2409
imp 2410 83
imp 2382 2411
imp 2412 83
imp 2399 2413
imp 2414 83
* 2356 5
+ 471 2416
* 2356 1
+ 126 2418
= 2417 2419
imp 2420 83
all 2421
imp 2422 83
imp 2423 83
all 2424
imp 2425 83
imp 2426 103
imp 103 2426
imp 2428 83
imp 2427 2429
imp 2430 83
imp 2415 2431
imp 2398 2432
all 2433
all 2434
all 2435
spec 750 17 869
spec 2436 111 2437
spec 2376 0 2438
spec 2315 5 2439
spec 2273 1 2440
mp 764 2441 869
mp 2199 2442 869
mp 2236 869 869
intro 2444
intro 2445
mp 2239 2443 2446
intro 2447
dne 2448
= 309 126
imp 2450 83
all 2451
imp 2452 83
= 444 5
imp 2454 83
all 2455
imp 2456 83
= 2135 2259
imp 2458 83
all 2459
imp 2460 83
imp 2461 83
all 2462
imp 2463 83
imp 2457 2464
spec 594 17 869
spec 2465 111 2466
mp 2453 2467 869
mp 2235 2449 2468
subst 513 1 0 2228 2469
mp 265 869 2470
intro 2471
gen 2472
mp 2201 2206 2473
intro 2474
dne 2475
intro 2476
mp 790 2187 2477
intro 2478
intro 2479
gen 2480
gen 2481
gen 2482
mp 797 2107 2483
intro 2484
= 0 0
imp 265 2486
+ 70 0
= 2488 0
imp 2489 83
all 2490
imp 2491 83
imp 2492 83
imp 297 2493
imp 2494 83
imp 297 2495
imp 2496 83
imp 2487 2497
imp 2498 83
= 753 0
imp 2500 83
all 2501
imp 2502 83
imp 2503 83
imp 636 2504
imp 2505 83
imp 270 2506
imp 2507 83
imp 266 2508
imp 2509 83
imp 2199 103
imp 2510 2511
imp 2207 265
+ 444 17
= 2514 0
imp 2515 83
all 2516
imp 2517 83
imp 2518 83
imp 1936 2519
imp 2520 83
imp 2212 2521
imp 2522 83
imp 2513 2523
imp 2524 83
imp 2224 103
imp 2525 2526
all 2527
all 2512
all 2529
spec 769 0 869
spec 2530 5 2531
spec 2528 1 2532
spec 2512 0 2533
mp 781 2534 869
refl 0
law 2536
intro 2537
mp 2487 869 2538
mp 297 869 869
* 5 0
+ 2541 0
= 2542 0
spec 2490 0 869
* 17 0
+ 2545 0
= 2546 1
+ 0 0
add0 0
law 2549
+ 1 0
= 2546 2551
mul0 5
law 2553
refl 2542
law 2555
subst 2552 2541 0 2554 2556
subst 2547 2548 0 2550 2557
mp 2543 2544 2558
intro 2559
mp 2492 2540 2560
intro 2561
intro 2562
mp 2496 2539 2563
intro 2564
mp 2499 2535 2565
intro 2566
gen 2567
gen 2568
mp 784 2485 2569
intro 2570
imp 264 83
imp 2245 755
imp 2573 83
= 2514 471
imp 2575 83
all 2576
imp 2577 83
imp 2578 83
imp 1936 2579
imp 2580 83
= 111 17
imp 496 2576
imp 2583 83
imp 2582 83
imp 103 2585
= 470 471
imp 2587 83
all 2588
imp 2589 83
+ 442 111
= 2591 471
imp 2592 83
imp 2590 2593
imp 2594 83
+ 472 1
= 2596 728
imp 2597 83
all 2598
imp 2599 83
* 471 17
+ 2601 126
= 2602 728
imp 2603 83
imp 2600 2604
imp 2605 83
+ 562 1
= 2607 728
imp 2608 83
imp 2343 2609
imp 2610 83
= 126 1
imp 2612 83
imp 37 2613
imp 2614 83
imp 2611 2615
imp 2606 2616
s 728
+ 2618 1
= 2619 2035
imp 2620 83
all 2621
imp 2622 83
* 728 111
+ 2624 471
= 2625 2035
imp 2626 83
imp 2623 2627
imp 2628 83
+ 729 1
= 2630 2035
imp 2631 83
imp 2403 2632
imp 2633 83
= 471 1
imp 2635 83
imp 512 2636
imp 2637 83
imp 2634 2638
imp 2629 2639
all 2640
= 492 2356
imp 2642 83
all 2643
imp 2644 83
* 2035 126
+ 2646 17
= 2647 2356
imp 2648 83
imp 2645 2649
imp 2650 83
= 7 2356
imp 2652 83
all 2653
imp 2654 83
+ 2357 1
= 2656 2356
imp 2657 83
imp 2655 2658
imp 2659 83
= 126 5
imp 2661 514
imp 2662 83
imp 2660 2663
imp 2651 2664
all 2665
all 2666
v n9
= 492 2668
imp 2669 83
all 2670
imp 2671 83
* 2356 111
+ 2673 17
= 2674 2668
imp 2675 83
imp 2672 2676
imp 2677 83
= 7 2668
imp 2679 83
all 2680
imp 2681 83
+ 2416 1
= 2683 2668
imp 2684 83
imp 2682 2685
imp 2686 83
imp 2687 516
imp 2678 2688
all 2689
all 2690
all 2691
v n10
= 498 2693
imp 2694 83
imp 496 2695
imp 2696 83
= 507 2693
imp 2698 83
imp 506 2699
imp 2700 83
imp 2701 516
imp 2697 2702
all 2703
all 2704
all 2705
all 2706
spec 523 471 869
spec 2707 126 2708
spec 2692 5 2709
spec 2667 111 2710
spec 2641 1 2711
spec 2617 17 2712
mp 2595 2713 869
mp 2584 2714 869
mp 2582 869 869
intro 2716
intro 2717
mp 2586 2715 2718
intro 2719
dne 2720
intro 2721
mp 496 869 869
mp 2575 2723 869
intro 2724
mp 2584 2722 2725
mp 2582 869 2726
intro 2727
gen 2728
mp 2577 869 2729
intro 2730
dne 2731
intro 2732
mp 2578 869 869
intro 2734
intro 2735
mp 2580 869 2736
intro 2737
dne 2738
mp 2578 2733 2739
intro 2740
mp 1936 869 869
intro 2742
intro 2743
mp 2580 869 2744
intro 2745
dne 2746
mp 1936 2741 2747
intro 2748
= 5 126
imp 2207 2750
imp 2212 2581
imp 2752 83
imp 2751 2753
mp 2752 869 869
intro 2755
intro 2756
mp 2754 869 2757
intro 2758
dne 2759
= 0 111
imp 2761 83
= 2 126
imp 2763 83
all 2764
imp 2765 83
imp 1759 219
imp 96 2767
spec 209 0 869
spec 2768 111 2769
spec 96 111 869
mp 2766 2770 2771
subst 190 0 111 869 2537
mp 2207 869 2773
intro 2774
mp 2762 2772 2775
mp 2212 2760 2776
mp 2581 2749 2777
intro 2778
mp 2245 869 869
mp 754 2780 869
intro 2781
mp 2574 2779 2782
mp 37 869 2783
intro 2784
gen 2785
mp 756 869 2786
intro 2787
dne 2788
intro 2789
mp 757 869 869
intro 2791
intro 2792
mp 759 869 2793
intro 2794
dne 2795
mp 757 2790 2796
intro 2797
mp 636 869 869
intro 2799
intro 2800
mp 759 869 2801
intro 2802
dne 2803
mp 636 2798 2804
intro 2805
mp 761 869 869
intro 2807
intro 2808
mp 763 869 2809
intro 2810
dne 2811
= 0 17
imp 2813 83
spec 2768 17 2769
mp 2082 2815 2086
subst 190 0 17 869 2537
mp 264 869 2817
intro 2818
mp 2814 2816 2819
mp 270 2812 2820
mp 760 2806 2821
mp 103 869 2822
intro 2823
mp 308 869 869
intro 2825
intro 2826
mp 320 869 2827
intro 2828
dne 2829
mp 264 2830 869
subst 355 1 111 2831 1068
mp 752 869 869
intro 2833
intro 2834
mp 763 869 2835
intro 2836
dne 2837
mp 264 2838 869
subst 513 111 1 2832 2839
mp 103 869 2840
intro 2841
mp 2572 2824 2842
intro 2843
dne 2844
intro 2845
intro 2846
gen 2847
gen 2848
gen 2849
gen 2850
mp 770 2571 2851
intro 2852
imp 692 83
+ 126 2357
+ 17 2359
= 2855 2856
imp 2857 83
all 2858
imp 2859 83
imp 2860 83
all 2861
imp 2862 83
= 492 728
imp 2864 83
all 2865
imp 2866 83
imp 2343 513
imp 2867 2868
imp 2863 2869
+ 111 2416
+ 17 2418
= 2871 2872
imp 2873 83
all 2874
imp 2875 83
imp 2876 83
all 2877
imp 2878 83
imp 2403 103
imp 2386 2880
imp 2879 2881
all 2882
spec 641 126 869
spec 2883 5 2884
spec 2870 1 2885
= 730 1980
imp 2887 83
all 2888
imp 2889 83
imp 2890 83
all 2891
imp 2892 83
+ 471 731
= 1979 2894
imp 2895 83
all 2896
imp 2897 83
imp 2898 83
all 2899
imp 2900 83
+ 728 2359
= 2855 2902
imp 2903 83
all 2904
imp 2905 83
imp 2906 83
all 2907
imp 2908 83
+ 728 2357
= 2910 2856
imp 2911 83
all 2912
imp 2913 83
imp 2914 83
all 2915
imp 2916 83
imp 2917 2863
imp 2909 2918
+ 111 2418
= 2417 2920
imp 2921 83
all 2922
imp 2923 83
imp 2924 83
all 2925
imp 2926 83
= 2417 2872
imp 2928 83
all 2929
imp 2930 83
imp 2931 83
all 2932
imp 2933 83
imp 2879 2934
imp 2927 2935
all 2936
* 2668 5
+ 126 2938
* 2668 1
+ 111 2940
= 2939 2941
imp 2942 83
all 2943
imp 2944 83
imp 2945 83
all 2946
imp 2947 83
+ 111 2938
+ 17 2940
= 2949 2950
imp 2951 83
all 2952
imp 2953 83
imp 2954 83
all 2955
imp 2956 83
= 2939 2950
imp 2958 83
all 2959
imp 2960 83
imp 2961 83
all 2962
imp 2963 83
imp 2957 2964
imp 2948 2965
all 2966
all 2967
spec 663 126 869
spec 2968 5 2969
spec 2937 111 2970
spec 2919 1 2971
imp 2316 993
= 2344 471
imp 2974 83
all 2975
imp 2976 83
imp 2977 83
imp 2343 2978
imp 2979 83
imp 2322 2980
imp 2981 83
imp 2973 2982
imp 2983 83
+ 17 2357
= 2985 2902
imp 2986 83
all 2987
imp 2988 83
imp 2989 83
all 2990
imp 2991 83
imp 2984 2992
spec 2045 126 2046
spec 2993 5 2994
mp 714 2995 869
mp 2901 2972 2996
+ 471 2359
= 2910 2998
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
all 3003
imp 3004 83
+ 471 2357
= 3006 2856
imp 3007 83
all 3008
imp 3009 83
imp 3010 83
all 3011
imp 3012 83
imp 3013 2917
imp 3005 3014
+ 2035 2416
= 3016 2920
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
= 3016 2872
imp 3024 83
all 3025
imp 3026 83
imp 3027 83
all 3028
imp 3029 83
imp 2879 3030
imp 3023 3031
all 3032
spec 2968 111 2969
spec 3033 17 3034
spec 3015 1 3035
mp 739 3036 869
+ 17 729
= 3038 732
imp 3039 83
all 3040
imp 3041 83
imp 3042 83
all 3043
imp 3044 83
+ 111 2357
= 3046 2856
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
all 3051
imp 3052 83
+ 111 2359
= 2985 3054
imp 3055 83
all 3056
imp 3057 83
imp 3058 83
all 3059
imp 3060 83
imp 3053 3061
+ 17 2416
= 3063 2920
imp 3064 83
all 3065
imp 3066 83
imp 3067 83
all 3068
imp 3069 83
imp 2879 3070
all 3071
spec 464 126 869
spec 3072 1 3073
spec 3062 17 3074
imp 2316 307
= 2344 126
imp 3077 83
all 3078
imp 3079 83
imp 3080 83
imp 2343 3081
imp 3082 83
imp 2322 3083
imp 3084 83
imp 3076 3085
imp 3086 83
= 2985 2998
imp 3088 83
all 3089
imp 3090 83
imp 3091 83
all 3092
imp 3093 83
imp 3087 3094
spec 2178 126 2179
spec 3095 1 3096
mp 727 3097 869
mp 3045 3075 3098
mp 1994 3037 3099
mp 2893 2997 3100
mp 1987 2886 3101
mp 711 869 869
intro 3103
intro 3104
mp 713 869 3105
intro 3106
dne 3107
= 0 126
imp 3109 83
= 2 471
imp 3111 83
all 3112
imp 3113 83
spec 2768 126 2769
spec 96 126 869
mp 3114 3115 3116
subst 190 0 126 869 2537
mp 692 869 3118
intro 3119
mp 3110 3117 3120
mp 698 3108 3121
mp 702 869 869
intro 3123
intro 3124
mp 709 3122 3125
intro 3126
dne 3127
mp 702 3102 3128
mp 724 869 869
intro 3130
intro 3131
mp 726 869 3132
intro 3133
dne 3134
mp 698 3135 3121
mp 506 869 869
intro 3137
intro 3138
mp 722 3136 3139
intro 3140
dne 3141
mp 506 3129 3142
mp 103 869 3143
intro 3144
mp 715 869 869
intro 3146
intro 3147
mp 726 869 3148
intro 3149
dne 3150
mp 692 3151 869
subst 355 1 17 3152 1068
+ 471 675
+ 126 48
= 3154 3155
imp 3156 83
all 3157
imp 3158 83
imp 3159 83
all 3160
imp 3161 83
imp 3162 2582
imp 2582 3162
imp 3164 83
imp 3163 3165
+ 728 675
= 3167 677
imp 3168 83
all 3169
imp 3170 83
imp 3171 83
all 3172
imp 3173 83
imp 3174 2612
imp 2612 3174
imp 3176 83
imp 3175 3177
imp 3178 83
spec 690 111 869
spec 3179 17 3180
mp 3163 869 869
intro 3182
intro 3183
mp 3166 3181 3184
intro 3185
dne 3186
+ 728 69
+ 471 70
= 3188 3189
imp 3190 83
all 3191
imp 3192 83
imp 3193 83
all 3194
imp 3195 83
subst 3196 126 0 869 869
mp 3162 3187 3197
subst 2612 17 1 3153 3198
mp 694 869 869
intro 3200
intro 3201
mp 713 869 3202
intro 3203
dne 3204
mp 692 3205 869
subst 513 111 1 3199 3206
mp 103 869 3207
intro 3208
mp 2854 3145 3209
intro 3210
dne 3211
intro 3212
mp 740 869 3213
= 1979 732
imp 3215 83
all 3216
imp 3217 83
imp 3218 83
all 3219
imp 3220 83
= 730 1971
imp 3222 83
all 3223
imp 3224 83
imp 3225 83
all 3226
imp 3227 83
= 2910 2360
imp 3229 83
all 3230
imp 3231 83
imp 3232 83
all 3233
imp 3234 83
imp 2863 2917
imp 3235 3236
spec 3033 5 3034
spec 3237 17 3238
= 2985 2360
imp 3240 83
all 3241
imp 3242 83
imp 3243 83
all 3244
imp 3245 83
imp 2863 3246
spec 3072 5 3073
spec 3247 111 3248
mp 2901 3249 2996
mp 3228 3239 3250
subst 327 5 1 869 1097
subst 3094 1 5 3252 3098
mp 3221 3251 3253
intro 3254
mp 741 3214 3255
intro 3256
intro 3257
intro 3258
gen 3259
gen 3260
gen 3261
gen 3262
gen 3263
mp 751 2853 3264
intro 3265
* 0 17
+ 126 3267
= 3268 1
= 676 1
add0 17
law 3271
= 676 112
spec 49 1 869
refl 677
law 3275
subst 3273 48 0 3274 3276
subst 3270 1342 17 3272 3277
subst 3269 677 17 3278 869
= 1 3268
+ 111 0
add0 111
law 3282
= 3268 127
spec 49 5 869
refl 676
law 3286
subst 3284 675 0 3285 3287
subst 3269 3281 111 3283 3288
subst 3280 676 111 3289 3287
subst 2612 676 17 3279 3290
mp 2582 869 3291
intro 3292
gen 3293
mp 680 869 3294
intro 3295
dne 3296
mp 37 869 3297
intro 3298
gen 3299
mp 683 869 3300
intro 3301
dne 3302
intro 3303
mp 685 869 3304
+ 126 675
= 3306 677
imp 3307 83
all 3308
imp 3309 83
imp 3310 83
all 3311
imp 3312 83
+ 17 675
= 3314 677
imp 3315 83
all 3316
imp 3317 83
imp 3318 83
all 3319
imp 3320 83
spec 673 0 869
spec 3321 5 3322
subst 3313 5 1 869 3323
intro 3324
mp 686 3305 3325
intro 3326
gen 3327
gen 3328
mp 691 3266 3329
intro 3330
+ 5 2545
+ 5 70
= 3332 3333
imp 3334 83
all 3335
imp 3336 83
spec 670 0 869
+ 1 2541
= 3339 3339
spec 3335 0 869
refl 3339
law 3342
mp 3340 3341 3343
intro 3344
mp 3337 3338 3345
intro 3346
gen 3347
gen 3348
mp 674 3331 3349
intro 3350
= 3006 2360
imp 3352 83
all 3353
imp 3354 83
imp 3355 83
all 3356
+ 471 2418
= 3016 3358
imp 3359 83
all 3360
imp 3361 83
imp 3362 83
all 3363
imp 3364 83
+ 2356 2938
+ 728 2940
= 3366 3367
imp 3368 83
all 3369
imp 3370 83
imp 3371 83
all 3372
imp 3373 83
* 2356 132
+ 2035 3375
= 3376 3358
imp 3377 83
all 3378
imp 3379 83
spec 3372 134 869
* 2035 134
+ 728 3382
* 2035 25
+ 126 3384
= 3383 3385
spec 3378 25 869
= 3376 1
* 2035 111
+ 728 3389
+ 3390 2357
* 2356 126
+ 2035 3392
* 2356 17
+ 3393 3394
= 3395 1
* 2035 17
+ 471 3397
+ 3398 2357
+ 728 2673
+ 3400 3394
= 3401 1
+ 3006 3397
+ 728 3394
+ 3404 2673
= 3405 1
+ 2360 3397
+ 2417 2673
= 3408 1
* 1 2035
* 17 2035
+ 3411 126
+ 3410 3412
* 2356 134
+ 471 3414
= 1 3415
= 3415 1
+ 3410 3411
+ 126 3418
* 5 2356
* 111 2356
+ 3420 3421
+ 471 3422
= 3423 1
+ 126 3411
+ 3410 3425
+ 471 3421
+ 3420 3427
+ 3420 1
= 3428 3429
+ 471 1
+ 1 471
= 3431 3432
spec 15 126 869
spec 3433 3411 3434
refl 3426
law 3436
subst 3430 3425 3412 3435 3437
+ 471 3429
+ 3420 3431
= 3439 3440
+ 728 8
+ 728 1
+ 5 3443
= 3442 3444
all 3445
spec 34 126 869
spec 3446 3410 3447
spec 3441 3411 3448
subst 3424 3426 3413 3438 3449
= 3415 3431
= 3414 1
* 2035 42
* 2356 623
= 3454 1
+ 2359 3397
+ 2416 2673
= 3457 1
+ 3410 3397
+ 3420 2673
= 3460 3429
* 1 2356
= 2418 3462
spec 66 2035 869
spec 3463 17 3464
refl 3459
law 3466
subst 3461 3397 3411 3465 3467
+ 1 2673
= 3457 3469
spec 3463 1 3464
refl 3456
law 3472
subst 3470 2359 3410 3471 3473
subst 3458 3459 3418 3468 3474
* 2356 8
+ 2416 2418
= 3476 3477
* 2668 8
+ 2938 2940
= 3479 3480
all 3481
spec 74 2035 869
spec 3482 1 3483
spec 3478 17 3484
subst 3455 3456 3418 3475 3485
= 3414 2418
+ 1 111
= 112 3488
spec 15 17 869
spec 3489 1 3490
refl 3384
law 3492
subst 3487 25 42 3491 3493
subst 3452 3453 3418 3486 3494
refl 3385
law 3496
subst 3451 3384 3418 3495 3497
subst 3417 3419 3413 3450 3498
subst 3416 3385 3413 3499 3497
+ 3410 126
+ 3501 3411
+ 3420 471
+ 3503 3421
= 3504 1
+ 3503 1
= 3506 3440
* 17 2668
+ 3508 5
+ 3509 1
+ 3508 8
= 3510 3511
all 3512
spec 23 3410 869
spec 3513 126 3514
spec 3507 3411 3515
subst 3505 3426 3413 3438 3516
+ 3501 3397
+ 3503 2673
= 3519 3506
refl 3518
law 3521
subst 3520 3397 3411 3465 3522
= 3408 3469
= 2417 1
+ 126 3410
spec 3433 3410 3434
= 2417 3431
refl 2360
law 3529
subst 3528 2359 3410 3471 3530
subst 3525 3526 3501 3527 3531
refl 3407
law 3533
subst 3524 2360 3501 3532 3534
subst 3409 3518 3502 3523 3535
subst 3409 3502 3413 3517 3536
subst 3409 3413 3385 3500 3537
= 3405 3469
refl 3403
law 3540
subst 3539 3006 2360 869 3541
subst 3406 3407 3385 3538 3542
* 5 2035
+ 3411 471
+ 3544 3545
= 1 3405
+ 3544 471
+ 3548 3411
* 17 2356
+ 3550 728
+ 3551 3421
= 3552 1
+ 471 3411
+ 3544 3554
+ 728 3421
+ 3550 3556
+ 3550 1
= 3557 3558
+ 1 728
= 3443 3560
spec 15 471 869
spec 3561 3411 3562
refl 3555
law 3564
subst 3559 3554 3545 3563 3565
+ 3551 1
+ 3550 3443
= 3567 3568
* 111 2668
+ 3570 5
+ 3571 1
+ 3570 8
= 3572 3573
all 3574
spec 23 3544 869
spec 3575 471 3576
spec 3569 3411 3577
subst 3553 3555 3546 3566 3578
+ 3548 3397
+ 3551 2673
= 3581 3567
refl 3580
law 3583
subst 3582 3397 3411 3465 3584
= 3404 1
+ 471 3544
spec 3561 3544 3562
= 3404 3443
spec 3463 5 3464
refl 3006
law 3591
subst 3589 2357 3544 3590 3592
subst 3586 3587 3548 3588 3593
subst 3539 3006 3548 3594 3541
subst 3406 3580 3549 3585 3595
subst 3406 3549 3546 3579 3596
subst 3547 3403 3546 3597 3541
+ 3545 3544
+ 3421 728
+ 3600 3550
= 3601 1
+ 3411 3548
+ 3421 3558
+ 3421 1
+ 3550 3605
= 3604 3606
* 126 2668
+ 3608 8
+ 3608 1
+ 5 3610
= 3609 3611
all 3612
spec 34 3411 869
spec 3613 3544 3614
spec 3607 471 3615
+ 3411 3587
+ 728 3550
+ 3421 3618
= 3619 3605
refl 3617
law 3621
subst 3620 3587 3548 3588 3622
+ 3600 1
+ 3421 3443
= 3624 3625
+ 3608 5
+ 3627 1
= 3628 3609
all 3629
spec 23 3411 869
spec 3630 471 3631
spec 3626 3544 3632
subst 3602 3617 3603 3623 3633
subst 3602 3603 3546 3616 3634
+ 3545 2357
+ 3600 3394
= 3637 3624
refl 3636
law 3639
subst 3638 2357 3544 3590 3640
+ 1 3394
= 3401 3642
= 3400 1
= 3400 3443
refl 3398
law 3646
subst 3645 3397 3411 3465 3647
subst 3644 3554 3545 3563 3648
refl 3399
law 3650
subst 3643 3398 3545 3649 3651
subst 3402 3636 3599 3641 3652
subst 3402 3599 3546 3635 3653
subst 3402 3546 3403 3598 3654
subst 3402 3403 3385 3543 3655
= 3395 3642
refl 3391
law 3658
subst 3657 3390 3398 869 3659
subst 3396 3399 3385 3656 3660
* 111 2035
+ 3662 728
+ 3544 3663
= 1 3395
+ 3663 3544
* 126 2356
+ 3667 2035
+ 3668 3550
= 3669 1
+ 3544 728
+ 3662 3671
+ 3667 3558
+ 3667 1
+ 3550 3674
= 3673 3675
* 471 2668
+ 3677 8
+ 3677 1
+ 5 3679
= 3678 3680
all 3681
spec 34 3662 869
spec 3682 3544 3683
spec 3676 728 3684
+ 728 3544
+ 3662 3686
+ 2035 3550
+ 3667 3688
= 3689 3674
+ 2035 1
+ 1 2035
= 3691 3692
spec 15 728 869
spec 3693 3544 3694
refl 3687
law 3696
subst 3690 3686 3671 3695 3697
+ 3668 1
+ 3667 3691
= 3699 3700
+ 3677 5
+ 3702 1
= 3703 3678
all 3704
spec 23 3662 869
spec 3705 728 3706
spec 3701 3544 3707
subst 3670 3687 3672 3698 3708
subst 3670 3672 3664 3685 3709
+ 3663 2357
+ 3668 3394
= 3712 3699
refl 3711
law 3714
subst 3713 2357 3544 3590 3715
= 3393 1
+ 728 3662
spec 3693 3662 3694
= 3393 3691
spec 3463 111 3464
refl 3390
law 3722
subst 3720 3389 3662 3721 3723
subst 3717 3718 3663 3719 3724
subst 3657 3390 3663 3725 3659
subst 3396 3711 3666 3716 3726
subst 3396 3666 3664 3710 3727
subst 3665 3391 3664 3728 3659
+ 3544 3662
+ 728 3730
+ 3550 3667
+ 2035 3732
= 3733 1
+ 3544 3718
+ 2035 3667
+ 3550 3736
= 3737 3558
refl 3735
law 3739
subst 3738 3718 3663 3719 3740
+ 2035 3558
+ 3550 3691
= 3742 3743
+ 2356 8
+ 2356 1
+ 5 3746
= 3745 3747
all 3748
spec 34 728 869
spec 3749 3544 3750
spec 3744 3662 3751
subst 3734 3735 3664 3741 3752
= 3376 3691
= 3375 1
* 2035 623
* 2356 561
= 3757 1
+ 2357 3389
+ 3394 3392
= 3760 1
+ 3544 3389
+ 3550 3392
= 3763 3558
refl 3762
law 3765
subst 3764 3389 3662 3721 3766
+ 1 3392
= 3760 3768
refl 3759
law 3770
subst 3769 2357 3544 3590 3771
subst 3761 3762 3730 3767 3772
* 2356 25
+ 3394 2418
= 3774 3775
spec 3482 5 3483
spec 3776 111 3777
subst 3758 3759 3730 3773 3778
= 3375 2418
+ 1 126
= 127 3781
spec 15 111 869
spec 3782 5 3783
refl 3382
law 3785
subst 3780 134 623 3784 3786
subst 3755 3756 3730 3779 3787
refl 3383
law 3789
subst 3754 3382 3730 3788 3790
subst 3388 3731 3664 3753 3791
subst 3388 3664 3391 3729 3792
subst 3388 3391 3385 3661 3793
mp 3386 3387 3794
intro 3795
mp 3380 3381 3796
intro 3797
mp 3374 869 3798
intro 3799
gen 3800
mp 3354 869 3801
intro 3802
dne 3803
mp 3365 869 3804
intro 3805
gen 3806
mp 3357 869 3807
intro 3808
dne 3809
mp 3235 869 3810
intro 3811
gen 3812
mp 578 869 3813
intro 3814
dne 3815
mp 3228 869 3816
intro 3817
gen 3818
mp 581 869 3819
intro 3820
dne 3821
intro 3822
intro 3823
gen 3824
gen 3825
gen 3826
gen 3827
mp 664 3351 3828
intro 3829
= 8 111
imp 3831 83
all 3832
imp 3833 83
imp 3834 513
imp 120 3835
spec 213 5 869
spec 3836 1 3837
+ 5 126
= 492 3839
imp 3840 83
all 3841
imp 3842 83
imp 3843 120
imp 658 3844
+ 5 471
= 168 3846
imp 3847 83
all 3848
imp 3849 83
imp 3850 107
imp 1987 3851
all 3852
spec 631 17 869
spec 3853 5 3854
spec 3845 1 3855
mp 452 3856 869
= 112 623
imp 3858 83
all 3859
imp 3860 83
= 127 5
imp 3862 83
all 3863
imp 3864 83
imp 3865 1519
imp 2245 3866
= 470 17
imp 3868 83
all 3869
imp 3870 83
imp 107 2070
imp 3871 3872
all 3873
spec 124 6 869
spec 3874 17 3875
spec 3867 42 3876
mp 636 3877 869
spec 3859 1 869
mp 1334 3879 3491
intro 3880
mp 3861 3878 3881
mp 627 3857 3882
mp 107 3838 3883
= 7 564
imp 3885 83
all 3886
imp 3887 83
= 168 3839
imp 3889 83
all 3890
imp 3891 83
imp 3892 107
imp 651 3893
spec 3853 1 3854
spec 3894 5 3895
+ 126 565
= 2135 3897
imp 3898 83
all 3899
imp 3900 83
imp 3901 83
all 3902
imp 3903 83
imp 658 3904
= 3038 1971
imp 3906 83
all 3907
imp 3908 83
imp 3909 83
all 3910
imp 3911 83
imp 1987 3912
all 3913
spec 464 17 869
spec 3914 5 3915
spec 3905 1 3916
mp 452 3917 869
mp 461 3896 3918
= 112 564
imp 3920 83
all 3921
imp 3922 83
imp 3865 185
imp 1936 3924
+ 5 17
imp 107 1519
imp 1932 3927
all 3928
spec 124 192 869
spec 3929 17 3930
spec 3925 3926 3931
mp 249 3932 869
= 18 3926
spec 3921 5 869
spec 3489 5 3490
mp 3934 3935 3936
intro 3937
mp 3923 3933 3938
mp 3888 3919 3939
mp 203 3884 3940
intro 3941
intro 3942
intro 3943
gen 3944
gen 3945
gen 3946
mp 642 3830 3947
intro 3948
= 168 17
imp 3950 83
all 3951
imp 3952 83
spec 180 5 869
+ 623 1
= 3955 17
imp 3956 83
all 3957
imp 3958 83
= 492 561
imp 3960 83
all 3961
imp 3962 83
+ 561 1
= 3964 5
imp 3965 83
all 3966
imp 3967 83
imp 3968 1519
imp 3963 3969
spec 3874 42 3875
spec 3970 5 3971
mp 627 3972 869
imp 185 3968
imp 651 3974
+ 17 471
+ 3976 1
= 3977 5
imp 3978 83
all 3979
imp 3980 83
imp 185 3981
imp 1987 3982
all 3983
spec 621 17 869
spec 3984 1 3985
spec 3975 5 3986
mp 461 3987 3918
imp 120 83
imp 3989 249
spec 467 5 869
spec 3990 1 3991
mp 199 3992 869
mp 332 3988 3993
mp 3959 3973 3994
mp 3953 3954 3995
intro 3996
dne 3997
intro 3998
intro 3999
gen 4000
gen 4001
gen 4002
mp 632 3949 4003
intro 4004
= 25 167
imp 4006 83
all 4007
imp 4008 83
= 112 227
imp 4010 83
all 4011
imp 4012 83
imp 1519 120
imp 4013 4014
= 127 17
imp 4016 83
all 4017
imp 4018 83
imp 107 3865
imp 4019 4020
all 4021
spec 124 5 869
spec 4022 6 4023
spec 4015 1 4024
spec 101 5 869
mp 4009 4025 4026
mp 185 4027 869
+ 111 126
+ 4029 1
= 4030 17
imp 4031 83
all 4032
imp 4033 83
= 158 17
imp 4035 83
all 4036
imp 4037 83
= 4030 134
imp 4039 83
all 4040
imp 4041 83
+ 126 471
+ 4043 1
= 4044 132
imp 4045 83
all 4046
imp 4047 83
= 133 5
imp 4049 83
all 4050
imp 4051 83
= 4044 5
imp 4053 83
all 4054
imp 4055 83
imp 4052 4056
imp 4048 4057
+ 471 728
+ 4059 1
= 4060 17
imp 4061 83
all 4062
imp 4063 83
= 4060 5
imp 4065 83
all 4066
imp 4067 83
imp 107 4068
imp 4064 4069
all 4070
spec 124 564 869
spec 4071 25 4072
spec 4058 5 4073
= 112 111
imp 4075 83
all 4076
imp 4077 83
= 127 126
imp 4079 83
all 4080
imp 4081 83
= 3431 5
imp 4083 83
all 4084
imp 4085 83
+ 126 5
= 4044 4087
imp 4088 83
all 4089
imp 4090 83
imp 4086 4091
imp 4082 4092
= 3431 471
imp 4094 83
all 4095
imp 4096 83
+ 471 17
+ 4098 1
+ 471 5
= 4099 4100
imp 4101 83
all 4102
imp 4103 83
imp 107 4104
imp 4097 4105
all 4106
= 3443 111
imp 4108 83
all 4109
imp 4110 83
+ 728 17
+ 4112 1
= 4113 134
imp 4114 83
all 4115
imp 4116 83
imp 107 4117
imp 4111 4118
all 4119
all 4120
spec 143 17 869
spec 4121 17 4122
spec 4107 111 4123
spec 4093 1 4124
spec 91 17 869
mp 4078 4125 4126
= 565 5
imp 4128 83
all 4129
imp 4130 83
imp 191 4086
imp 4131 4132
spec 559 111 869
spec 4133 1 4134
+ 132 565
= 574 4136
imp 4137 83
all 4138
imp 4139 83
imp 4140 83
all 4141
imp 4142 83
imp 4143 2457
imp 2457 4143
imp 4145 83
imp 4144 4146
+ 4098 731
= 730 4148
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
all 4153
imp 4154 83
imp 4155 4131
imp 4131 4155
imp 4157 83
imp 4156 4158
imp 4159 83
+ 596 2359
= 3046 4161
imp 4162 83
all 4163
imp 4164 83
imp 4165 83
all 4166
imp 4167 83
= 731 5
imp 4169 83
all 4170
imp 4171 83
imp 4168 4172
imp 4172 4168
imp 4174 83
imp 4173 4175
imp 4176 83
all 4177
spec 611 111 869
spec 4178 17 4179
spec 4160 1 4180
mp 4144 869 869
intro 4182
intro 4183
mp 4147 4181 4184
intro 4185
dne 4186
= 1 134
refl 25
law 4189
subst 4188 25 5 869 4190
subst 2893 5 25 4191 869
mp 4143 4187 4192
mp 2457 4135 4193
mp 191 4194 869
mp 3865 4127 4195
mp 4042 4074 4196
= 134 1
imp 4198 4052
spec 109 25 869
spec 4199 5 4200
mp 104 4201 869
mp 4038 4197 4202
intro 4203
= 111 1
imp 4205 83
imp 2070 4206
spec 188 17 869
spec 4207 5 4208
mp 1932 4209 869
= 3281 1
= 3281 112
subst 355 1 0 869 1068
refl 1342
law 4214
subst 4212 0 1 4213 4215
subst 4211 25 5 869 4216
= 1 3281
subst 4218 1342 17 3272 4215
subst 4205 1342 5 4217 4219
mp 37 4210 4220
intro 4221
mp 191 4204 4222
mp 4034 869 4223
intro 4224
gen 4225
mp 106 4028 4226
intro 4227
dne 4228
intro 4229
intro 4230
gen 4231
gen 4232
gen 4233
mp 622 4005 4234
intro 4235
imp 2464 2457
spec 440 17 869
spec 4237 1 4238
+ 596 442
+ 3281 444
= 4240 4241
imp 4242 83
all 4243
imp 4244 83
imp 4245 83
all 4246
imp 4247 83
+ 564 562
+ 1342 565
= 4249 4250
imp 4251 83
all 4252
imp 4253 83
imp 4254 83
all 4255
imp 4256 83
= 643 2259
imp 4258 83
all 4259
imp 4260 83
imp 4261 83
all 4262
imp 4263 83
imp 4257 4264
+ 561 729
+ 564 731
= 4266 4267
imp 4268 83
all 4269
imp 4270 83
imp 4271 83
all 4272
imp 4273 83
imp 4274 1978
all 4275
+ 561 2357
+ 564 2359
= 4277 4278
imp 4279 83
all 4280
imp 4281 83
imp 4282 83
all 4283
imp 4284 83
= 2855 3054
imp 4286 83
all 4287
imp 4288 83
imp 4289 83
all 4290
imp 4291 83
imp 4285 4292
all 4293
all 4294
spec 586 17 869
spec 4295 1 4296
spec 4276 0 4297
spec 4265 5 4298
+ 126 111
+ 4300 562
= 4301 644
imp 4302 83
all 4303
imp 4304 83
imp 4305 83
all 4306
imp 4307 83
= 1 1342
refl 1340
law 4310
subst 4309 1340 5 1346 4311
refl 8
law 4313
spec 3905 8 3916
mp 604 4315 869
subst 3904 8 8 4314 4316
subst 4308 5 1340 4312 4317
mp 4248 4299 4318
mp 2123 4239 4319
intro 4320
mp 605 869 4321
= 4240 454
imp 4323 83
all 4324
imp 4325 83
imp 4326 83
all 4327
imp 4328 83
+ 4300 565
= 2135 4330
imp 4331 83
all 4332
imp 4333 83
imp 4334 83
all 4335
imp 4336 83
imp 4308 4337
spec 3914 8 3915
spec 4338 5 4339
+ 126 0
+ 4341 565
= 2135 4342
imp 4343 83
all 4344
imp 4345 83
imp 4346 83
all 4347
imp 4348 83
imp 4264 4257
imp 1978 4274
all 4351
imp 4292 4285
all 4353
all 4354
spec 591 17 869
spec 4355 1 4356
spec 4352 0 4357
spec 4350 5 4358
spec 2465 1 2466
mp 415 4360 869
mp 2123 4359 4361
subst 4349 8 8 4314 4362
subst 4308 1340 5 1346 4363
mp 4329 4340 4364
intro 4365
mp 606 4322 4366
intro 4367
gen 4368
gen 4369
gen 4370
mp 612 4236 4371
intro 4372
= 443 2116
imp 4374 83
all 4375
imp 4376 83
imp 4377 83
all 4378
imp 4379 83
* 111 0
+ 17 4381
= 4382 427
imp 4383 83
all 4384
imp 4385 83
spec 4378 0 869
= 3332 1810
spec 4384 1 869
= 4382 1
= 147 1
+ 0 147
= 1 4392
= 4392 1
+ 0 1461
spec 3 1461 869
= 4392 2
* 1 111
= 309 4398
spec 66 17 869
spec 4399 1 4400
refl 1810
law 4402
subst 4397 70 1461 4401 4403
subst 4394 4395 1461 4396 4404
subst 4393 1810 1461 4405 4403
subst 4391 1461 1810 4406 4401
= 1 147
refl 70
law 4409
subst 4408 70 5 869 4410
subst 513 70 1810 4407 4411
= 4382 25
mul0 17
law 4414
refl 3332
law 4416
subst 4413 2545 0 4415 4417
subst 4390 1340 5 1346 4418
subst 4390 5 1810 4412 4419
mp 4388 4389 4420
intro 4421
mp 4386 4387 4422
intro 4423
mp 4380 869 4424
intro 4425
gen 4426
mp 437 869 4427
intro 4428
dne 4429
intro 4430
gen 4431
gen 4432
mp 595 4373 4433
intro 4434
+ 111 471
+ 4436 729
+ 4029 731
= 4437 4438
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
all 4443
imp 4444 83
+ 126 728
+ 4446 2357
+ 4043 2359
= 4447 4448
imp 4449 83
all 4450
imp 4451 83
imp 4452 83
all 4453
imp 4454 83
* 728 17
+ 4436 4456
= 4457 4438
imp 4458 83
all 4459
imp 4460 83
spec 4453 5 869
spec 4459 1 869
= 4457 1
+ 17 574
+ 471 4456
+ 111 4466
= 4467 1
+ 17 575
+ 111 1970
= 4470 1
* 1 471
+ 4472 564
+ 4029 729
= 1 4474
= 4474 1
+ 564 4472
* 5 728
+ 4029 4478
= 4479 1
+ 4472 111
+ 17 4481
+ 4478 1
+ 111 4483
+ 4478 112
= 4484 4485
+ 126 8
+ 5 127
= 4487 4488
all 4489
spec 34 17 869
spec 4490 4472 4491
spec 4486 111 4492
+ 111 4472
+ 17 4494
+ 126 4478
+ 111 4496
= 4497 112
spec 3782 4472 3783
refl 4495
law 4500
subst 4498 4494 4481 4499 4501
+ 111 127
= 4030 4503
+ 4087 1
= 4505 4487
all 4506
spec 23 17 869
spec 4507 111 4508
spec 4504 4472 4509
subst 4480 4495 4482 4502 4510
subst 4480 4482 4473 4493 4511
= 4474 4030
* 1 728
= 731 4514
spec 66 471 869
spec 4515 1 4516
refl 566
law 4518
subst 4513 565 4472 4517 4519
subst 4476 4477 4473 4512 4520
subst 4475 566 4473 4521 4519
= 4470 112
= 1970 1
= 1970 127
refl 575
law 4526
subst 4525 565 4472 4517 4527
subst 4524 4494 4481 4499 4528
refl 4469
law 4530
subst 4523 575 4481 4529 4531
subst 4471 4482 4473 4493 4532
subst 4471 4473 566 4522 4533
= 4467 112
refl 4465
law 4536
subst 4535 574 575 869 4537
subst 4468 4469 566 4534 4538
* 5 471
+ 4540 561
= 1 4467
+ 4540 126
+ 17 4543
* 17 728
+ 4545 1
+ 111 4546
+ 4545 112
= 4547 4548
spec 4490 4540 4491
spec 4549 126 4550
= 4466 1
+ 126 4540
spec 3433 4540 3434
= 4466 3431
spec 4515 5 4516
refl 574
law 4557
subst 4555 562 4540 4556 4558
subst 4552 4553 4543 4554 4559
subst 4535 574 4543 4560 4537
subst 4468 4544 4541 4551 4561
subst 4542 4465 4541 4562 4537
+ 561 4540
+ 4436 4545
= 4565 1
+ 17 4553
+ 471 4545
+ 111 4568
= 4569 112
refl 4567
law 4571
subst 4570 4553 4543 4554 4572
+ 4436 1
+ 111 3431
= 4574 4575
spec 4507 126 4508
spec 4576 4540 4577
subst 4566 4567 4544 4573 4578
subst 4566 4544 4541 4551 4579
= 4457 4574
refl 563
law 4582
subst 4581 562 4540 4556 4583
subst 4464 4564 4541 4580 4584
subst 4464 4541 4465 4563 4585
subst 4464 4465 566 4539 4586
mp 567 4463 4587
intro 4588
mp 4461 4462 4589
intro 4590
mp 4455 869 4591
intro 4592
gen 4593
mp 578 869 4594
intro 4595
dne 4596
mp 4445 869 4597
intro 4598
gen 4599
mp 581 869 4600
intro 4601
dne 4602
intro 4603
gen 4604
gen 4605
gen 4606
gen 4607
mp 592 4435 4608
intro 4609
= 4466 732
imp 4611 83
all 4612
imp 4613 83
spec 3003 5 869
spec 4612 1 869
= 4465 4469
+ 1 4466
+ 1 1970
= 4618 4619
= 4466 1970
imp 4620 4621
+ 1 3390
= 4623 13
= 3390 5
imp 4624 4625
all 4626
spec 46 574 869
spec 4627 575 4628
spec 4622 17 4629
= 1 4470
subst 4631 4469 4473 4533 4531
subst 4476 4473 4469 4632 4521
subst 4464 566 4469 4633 869
= 1 4457
subst 4635 563 4541 4585 4583
subst 4468 4541 563 4636 4562
subst 4468 563 4469 4634 4637
mp 4617 4630 4638
mp 576 4616 4639
intro 4640
mp 4614 4615 4641
intro 4642
mp 3005 869 4643
intro 4644
gen 4645
mp 569 869 4646
intro 4647
dne 4648
mp 739 869 4649
intro 4650
gen 4651
mp 572 869 4652
intro 4653
dne 4654
intro 4655
gen 4656
gen 4657
gen 4658
gen 4659
mp 587 4610 4660
intro 4661
+ 147 1
= 4663 17
imp 4664 83
all 4665
imp 4666 83
= 112 147
imp 4668 83
all 4669
imp 4670 83
= 127 145
imp 4672 83
all 4673
imp 4674 83
= 146 5
imp 4676 83
all 4677
imp 4678 83
imp 4679 3865
imp 4675 4680
= 3431 17
imp 4682 83
all 4683
imp 4684 83
imp 107 4086
imp 4685 4686
all 4687
spec 124 17 869
spec 4688 70 4689
spec 4681 5 4690
= 127 442
imp 4692 83
all 4693
imp 4694 83
imp 219 4695
spec 555 17 869
spec 4696 1 4697
spec 2768 1 2769
spec 96 1 869
mp 96 4699 4700
subst 190 0 1 869 2537
mp 190 869 4702
intro 4703
mp 1759 4701 4704
mp 219 4698 4705
mp 4671 4691 4706
imp 4391 4679
spec 109 70 869
spec 4708 5 4709
mp 435 4710 869
mp 4667 4707 4711
intro 4712
= 147 309
subst 4714 1 0 869 4410
subst 4391 2545 0 4415 4715
subst 513 70 0 4716 4411
mp 265 869 4717
intro 4718
mp 191 4713 4719
mp 116 869 4720
intro 4721
gen 4722
mp 437 869 4723
intro 4724
dne 4725
intro 4726
intro 4727
gen 4728
gen 4729
mp 560 4662 4730
intro 4731
* 17 51
+ 4733 1
= 4734 69
imp 4735 83
all 4736
imp 4737 83
= 25 4733
imp 4739 83
all 4740
imp 4741 83
* 111 51
= 112 4743
imp 4744 83
all 4745
imp 4746 83
+ 4743 1
= 4748 5
imp 4749 83
all 4750
imp 4751 83
imp 4752 120
imp 4747 4753
* 5 51
spec 4022 4755 4023
spec 4754 59 4756
= 5 4755
imp 513 120
spec 109 5 869
spec 4759 4755 4760
= 1 4733
spec 53 5 869
refl 4755
law 4764
subst 4762 4755 5 4763 4765
mp 4758 4761 4766
mp 4742 4757 4767
= 25 17
imp 4769 83
all 4770
imp 4771 83
= 4748 147
imp 4773 83
all 4774
imp 4775 83
imp 219 4776
imp 4078 4777
= 146 442
imp 4779 83
all 4780
imp 4781 83
imp 107 4782
imp 4082 4783
all 4784
= 3431 111
imp 4786 83
all 4787
imp 4788 83
+ 2601 1
= 4790 147
imp 4791 83
all 4792
imp 4793 83
imp 107 4794
imp 4789 4795
all 4796
all 4797
spec 156 5 869
spec 4798 5 4799
spec 4785 51 4800
spec 4778 1 4801
spec 91 5 869
mp 4772 4802 4803
mp 219 4804 869
mp 4738 4768 4805
intro 4806
gen 4807
gen 4808
mp 556 4732 4809
intro 4810
= 4663 126
imp 4812 83
imp 274 4813
imp 4814 83
imp 4815 83
all 4816
imp 4817 83
imp 270 4818
imp 4819 83
imp 2188 4820
imp 4821 83
imp 4822 83
all 4823
imp 1034 83
imp 249 4825
imp 4826 83
imp 4827 83
all 4828
imp 4829 83
imp 297 4830
imp 4831 83
imp 293 4832
imp 4833 83
imp 4834 83
all 4835
imp 4836 83
spec 305 17 869
spec 4837 5 4838
= 443 2148
imp 4840 83
all 4841
imp 4842 83
imp 4843 83
all 4844
imp 4845 83
spec 4844 1 869
+ 111 2545
= 3333 4848
spec 540 0 869
= 426 1
+ 147 17
= 4852 1
+ 126 4381
= 1 4854
= 4854 1
= 4854 127
refl 4848
law 4858
subst 4857 2545 0 4415 4859
subst 4856 3281 111 3283 4860
subst 4855 4848 111 4861 4859
= 146 471
imp 4863 83
imp 506 4864
imp 4865 83
imp 4866 83
all 4867
imp 4868 83
imp 2212 4869
imp 4870 83
imp 2513 4871
imp 4872 83
imp 2207 993
= 2213 471
imp 4875 83
all 4876
imp 4877 83
imp 4878 83
imp 274 4879
imp 4880 83
imp 2212 4881
imp 4882 83
imp 4874 4883
imp 4884 83
imp 4885 4812
imp 4873 4886
imp 692 265
= 4790 728
imp 4889 83
imp 2343 4890
imp 4891 83
imp 4892 83
all 4893
imp 4894 83
imp 698 4895
imp 4896 83
imp 4888 4897
imp 4898 83
imp 692 1021
= 716 728
imp 4901 83
all 4902
imp 4903 83
imp 4904 83
imp 506 4905
imp 4906 83
imp 698 4907
imp 4908 83
imp 4900 4909
imp 4910 83
imp 4911 508
imp 4899 4912
all 4913
= 276 2035
imp 4915 83
imp 274 4916
imp 4917 83
imp 4918 83
all 4919
imp 4920 83
imp 270 4921
imp 4922 83
imp 266 4923
imp 4924 83
= 1 728
imp 264 4926
= 310 2035
imp 4928 83
all 4929
imp 4930 83
imp 4931 83
imp 249 4932
imp 4933 83
imp 270 4934
imp 4935 83
imp 4927 4936
imp 4937 83
= 250 728
imp 4938 4939
imp 4925 4940
all 4941
all 4942
spec 536 111 869
spec 4943 17 4944
spec 4914 1 4945
spec 4887 5 4946
mp 4822 4947 869
mp 764 4948 869
subst 4853 111 4848 4862 4949
+ 1461 5
= 1 4852
= 4852 42
refl 333
law 4954
subst 4953 70 1461 4401 4955
subst 4952 333 4951 4956 4955
+ 5 1461
spec 1334 1461 1335
= 426 25
refl 3333
law 4961
subst 4960 70 1461 4401 4962
subst 4851 4958 4951 4959 4963
subst 4851 4951 333 4957 4964
subst 4851 333 4848 4950 4965
mp 4849 4850 4966
intro 4967
mp 542 4847 4968
intro 4969
mp 4846 869 4970
intro 4971
gen 4972
mp 4824 4839 4973
intro 4974
dne 4975
intro 4976
gen 4977
gen 4978
gen 4979
mp 549 4811 4980
intro 4981
imp 2207 264
+ 497 1
= 4984 471
imp 4985 83
imp 506 4986
imp 4987 83
imp 4988 83
all 4989
imp 4990 83
imp 2212 4991
imp 4992 83
imp 4983 4993
imp 4994 83
imp 4885 280
imp 4995 4996
imp 2212 4997
imp 4911 511
imp 4899 4999
imp 698 5000
all 5001
imp 4939 83
imp 249 5003
imp 5004 83
imp 4938 5005
imp 4925 5006
imp 270 5007
all 5008
all 5009
spec 530 111 869
spec 5010 17 5011
spec 5002 5 5012
spec 4998 1 5013
mp 270 5014 2820
mp 287 5015 869
mp 321 5016 869
mp 251 869 869
intro 5018
intro 5019
mp 253 5017 5020
intro 5021
dne 5022
mp 251 869 5023
intro 5024
+ 275 5
= 5026 1
spec 3 1 869
= 5026 13
= 275 1
= 275 1461
refl 69
law 5032
subst 5031 17 0 869 5033
subst 5030 675 0 3285 5034
refl 250
law 5036
subst 5029 69 0 5035 5037
subst 5027 2 1 5028 5038
subst 5027 1 111 2831 5039
mp 251 869 5040
intro 5041
mp 2572 5025 5042
intro 5043
dne 5044
intro 5045
intro 5046
gen 5047
gen 5048
gen 5049
gen 5050
mp 537 4982 5051
intro 5052
mp 284 869 869
intro 5054
intro 5055
mp 286 869 5056
intro 5057
dne 5058
mp 270 5059 869
= 5026 126
imp 5061 83
imp 1936 5062
imp 5063 83
* 471 126
+ 5065 1
= 5066 728
imp 5067 83
imp 2343 5068
imp 5069 83
= 5 17
imp 5071 83
imp 4205 5072
+ 497 5
= 5074 471
imp 5075 83
imp 702 5076
imp 5077 83
+ 5065 17
= 5079 728
imp 5080 83
imp 2867 5081
imp 5082 83
imp 2611 2663
imp 5083 5084
= 470 2035
imp 5086 83
all 5087
imp 5088 83
* 728 471
+ 5090 111
= 5091 2035
imp 5092 83
imp 5089 5093
imp 5094 83
= 471 5
imp 5096 4206
imp 5097 83
imp 2634 5098
imp 5095 5099
all 5100
* 2035 728
+ 5102 17
= 5103 2356
imp 5104 83
imp 2645 5105
imp 5106 83
= 728 5
imp 5108 514
imp 5109 83
imp 2660 5110
imp 5107 5111
all 5112
all 5113
spec 2692 111 2709
spec 5114 5 5115
spec 5101 1 5116
spec 5085 17 5117
mp 5078 5118 869
mp 2584 5119 869
mp 5071 869 869
intro 5121
intro 5122
mp 5073 5120 5123
intro 5124
dne 5125
subst 5070 5 17 5126 869
intro 5127
mp 2584 5128 2725
mp 502 869 5129
intro 5130
gen 5131
mp 2577 869 5132
intro 5133
dne 5134
intro 5135
mp 2578 5136 2739
intro 5137
mp 1936 5138 2747
intro 5139
mp 2212 2760 869
mp 2581 5140 5141
intro 5142
mp 277 869 869
intro 5144
intro 5145
mp 279 869 5146
intro 5147
dne 5148
mp 277 5143 5149
intro 5150
mp 274 869 869
intro 5152
intro 5153
mp 279 869 5154
intro 5155
dne 5156
mp 274 5151 5157
intro 5158
mp 280 5159 869
mp 5064 869 5160
intro 5161
gen 5162
mp 282 5060 5163
intro 5164
dne 5165
intro 5166
intro 5167
intro 5168
gen 5169
gen 5170
gen 5171
gen 5172
mp 531 5053 5173
intro 5174
= 471 192
imp 5176 83
all 5177
spec 220 126 869
spec 2072 126 2077
mp 2062 5180 2087
intro 2723
intro 5182
mp 501 869 5183
intro 5184
dne 5185
mp 496 5181 5186
mp 698 5179 5187
= 126 17
imp 512 83
imp 5189 5190
imp 5191 83
= 470 6
imp 5193 83
all 5194
imp 5195 83
* 192 126
+ 5197 111
= 5198 728
imp 5199 83
imp 5196 5200
imp 5201 83
* 192 17
+ 5203 5
= 5204 728
imp 5205 83
imp 172 5206
imp 5207 83
= 112 471
imp 5209 83
all 5210
imp 5211 83
= 3443 5
imp 5213 83
all 5214
imp 5215 83
= 8 728
imp 5217 83
all 5218
imp 5219 83
imp 5220 2635
imp 5216 5221
spec 213 126 869
spec 5222 17 5223
= 492 167
imp 5225 83
all 5226
imp 5227 83
* 6 111
+ 5229 17
= 5230 2035
+ 58 126
= 5232 2035
= 8 126
imp 5234 83
all 5235
imp 5236 83
imp 5233 5237
imp 5231 5238
imp 5228 5239
= 470 227
imp 5241 83
all 5242
imp 5243 83
* 167 5
+ 5245 111
= 5246 2356
* 167 1
+ 5248 471
= 5249 2356
imp 5250 203
imp 5247 5251
imp 5244 5252
all 5253
= 2596 469
imp 5255 83
all 5256
imp 5257 83
* 227 5
+ 5259 126
= 5260 2668
+ 232 17
= 5262 2668
imp 5263 203
imp 5261 5264
imp 5258 5265
all 5266
all 5267
= 478 2693
= 481 2693
imp 5270 203
imp 5269 5271
imp 476 5272
all 5273
all 5274
all 5275
v n11
= 478 5277
= 481 5277
imp 5279 203
imp 5278 5280
imp 476 5281
all 5282
all 5283
all 5284
all 5285
spec 490 728 869
spec 5286 1 5287
spec 5276 5 5288
spec 5268 111 5289
spec 5254 17 5290
spec 5240 126 5291
mp 172 5292 869
mp 5205 5293 869
mp 5199 5294 869
mp 4789 5224 5295
= 2596 167
imp 5297 83
all 5298
imp 5299 83
* 6 471
+ 5301 126
= 5302 2035
+ 58 17
= 5304 2035
imp 5305 5220
imp 5303 5306
imp 5300 5307
= 2619 227
imp 5309 83
all 5310
imp 5311 83
+ 5245 471
= 5313 2356
+ 5248 111
= 5315 2356
imp 5316 203
imp 5314 5317
imp 5312 5318
all 5319
s 2035
+ 5321 1
= 5322 469
imp 5323 83
all 5324
imp 5325 83
+ 5259 728
= 5327 2668
imp 5328 5264
imp 5326 5329
all 5330
all 5331
spec 5276 111 5288
spec 5332 5 5333
spec 5320 126 5334
spec 5308 17 5335
mp 5196 5336 869
mp 5199 5337 869
mp 5205 5338 869
mp 5212 5296 5339
mp 5189 869 5340
+ 5197 5
= 5198 5342
= 3781 42
imp 5344 5189
= 3432 13
imp 5346 5096
all 5347
spec 46 111 869
spec 5348 5 5349
spec 5345 5197 5350
= 5302 1
= 2035 1
= 5230 5304
refl 126
law 5355
subst 1021 126 17 5340 5356
refl 5204
law 5358
subst 5354 17 126 5357 5359
= 1 5230
subst 5361 5204 728 869 5359
subst 5353 5204 5342 5360 5362
subst 5352 728 5342 5363 869
mp 5343 5351 5364
mp 512 5341 5365
intro 5366
intro 5367
mp 5205 869 869
intro 5369
intro 5370
mp 5207 869 5371
intro 5372
dne 5373
mp 5205 5368 5374
intro 5375
mp 172 869 869
intro 5377
intro 5378
mp 5207 869 5379
intro 5380
dne 5381
mp 172 5376 5382
intro 5383
+ 4398 17
= 5385 2035
imp 5386 83
imp 1519 5387
imp 5388 83
subst 5389 471 192 869 869
mp 5208 5384 5390
intro 5391
mp 5199 869 869
intro 5393
intro 5394
mp 5201 869 5395
intro 5396
dne 5397
mp 5199 5392 5398
intro 5399
mp 5196 869 869
intro 5401
intro 5402
mp 5201 869 5403
intro 5404
dne 5405
mp 5196 5400 5406
intro 5407
= 2596 5
imp 5409 83
all 5410
imp 5411 83
+ 4472 126
= 5413 2035
imp 5414 83
imp 5412 5415
imp 5416 83
subst 5417 471 192 869 869
mp 5202 5408 5418
mp 5192 869 5419
intro 5420
gen 5421
mp 5178 5188 5422
intro 5423
dne 5424
intro 5425
intro 5426
gen 5427
gen 5428
gen 5429
gen 5430
gen 5431
gen 5432
mp 524 5175 5433
intro 5434
* 472 17
+ 5436 126
s 5437
+ 5438 1
= 5439 5437
imp 5440 83
all 5441
imp 5442 83
spec 180 478 869
* 472 5
+ 5445 111
+ 5446 1
= 5447 5437
imp 5448 83
all 5449
imp 5450 83
= 5439 5446
imp 5452 83
all 5453
imp 5454 83
* 2618 111
+ 5456 471
s 5457
+ 5458 1
* 2618 17
+ 5460 126
= 5459 5461
imp 5462 83
all 5463
imp 5464 83
+ 5461 1
= 5466 5
imp 5467 83
all 5468
imp 5469 83
= 5459 5
imp 5471 83
all 5472
imp 5473 83
imp 5470 5474
imp 5465 5475
* 5321 126
+ 5477 728
s 5478
+ 5479 1
= 5480 17
imp 5481 83
all 5482
imp 5483 83
= 5480 5
imp 5485 83
all 5486
imp 5487 83
imp 107 5488
imp 5484 5489
all 5490
s 478
spec 124 5492 869
spec 5491 481 5493
spec 5476 478 5494
+ 5436 472
+ 5496 1
= 5497 5446
imp 5498 83
all 5499
imp 5500 83
= 5439 5496
imp 5502 83
all 5503
imp 5504 83
+ 5456 2618
= 5459 5506
imp 5507 83
all 5508
imp 5509 83
+ 5506 1
= 5511 5
imp 5512 83
all 5513
imp 5514 83
imp 5515 5474
imp 5510 5516
+ 477 469
spec 5491 5518 5493
spec 5517 481 5519
+ 5436 469
+ 5521 1
= 5522 5496
imp 5523 83
all 5524
imp 5525 83
= 5439 5521
imp 5527 83
all 5528
imp 5529 83
+ 5456 472
= 5459 5531
imp 5532 83
all 5533
imp 5534 83
+ 5531 1
= 5536 5
imp 5537 83
all 5538
imp 5539 83
imp 5540 5474
imp 5535 5541
+ 477 227
spec 5491 5543 5493
spec 5542 5518 5544
= 5492 5543
= 5438 1
imp 5547 5474
spec 109 5492 869
spec 5548 5543 5549
= 1 5521
addS 477 111
law 5552
refl 5543
law 5554
subst 5551 5543 5492 5553 5555
mp 5546 5550 5556
mp 5530 5545 5557
+ 5436 1
= 5559 5436
imp 5560 83
all 5561
imp 5562 83
+ 5456 1
= 5564 5456
imp 5565 83
all 5566
imp 5567 83
+ 5456 5
= 5536 5569
imp 5570 83
all 5571
imp 5572 83
imp 5412 5573
imp 5568 5574
+ 5477 1
= 5576 5477
imp 5577 83
all 5578
imp 5579 83
+ 5477 17
+ 5581 1
+ 5477 5
= 5582 5583
imp 5584 83
all 5585
imp 5586 83
imp 107 5587
imp 5580 5588
all 5589
s 2356
* 5591 471
+ 5592 1
= 5593 111
imp 5594 83
all 5595
imp 5596 83
+ 5592 17
+ 5598 1
= 5599 134
imp 5600 83
all 5601
imp 5602 83
imp 107 5603
imp 5597 5604
all 5605
all 5606
spec 143 477 869
spec 5607 477 5608
spec 5590 227 5609
spec 5575 469 5610
spec 91 477 869
mp 5563 5611 5612
mp 476 5613 869
mp 5526 5558 5614
mp 5505 5520 5615
+ 5445 1
= 5617 5446
imp 5618 83
all 5619
imp 5620 83
= 5497 5445
imp 5622 83
all 5623
imp 5624 83
= 5511 5460
imp 5626 83
all 5627
imp 5628 83
+ 5460 1
= 5630 5
imp 5631 83
all 5632
imp 5633 83
imp 5634 5515
imp 5629 5635
+ 5477 5321
+ 5637 1
= 5638 17
imp 5639 83
all 5640
imp 5641 83
= 5638 5
imp 5643 83
all 5644
imp 5645 83
imp 107 5646
imp 5642 5647
all 5648
spec 124 5518 869
spec 5649 480 5650
spec 5636 481 5651
* 472 167
+ 5653 1
= 5654 5445
imp 5655 83
all 5656
imp 5657 83
= 5497 5653
imp 5659 83
all 5660
imp 5661 83
* 2618 227
= 5511 5663
imp 5664 83
all 5665
imp 5666 83
+ 5663 1
= 5668 5
imp 5669 83
all 5670
imp 5671 83
imp 5672 5515
imp 5667 5673
* 469 6
spec 5649 5675 5650
spec 5674 480 5676
= 5518 5675
= 5496 1
imp 5679 5515
spec 109 5518 869
spec 5680 5675 5681
= 1 5653
mulS 469 5
law 5684
refl 5675
law 5686
subst 5683 5675 5518 5685 5687
mp 5678 5682 5688
mp 5662 5677 5689
= 2596 472
imp 5691 83
all 5692
imp 5693 83
= 2619 2618
imp 5695 83
all 5696
imp 5697 83
* 2618 5
= 5668 5699
imp 5700 83
all 5701
imp 5702 83
imp 1519 5703
imp 5698 5704
= 5322 5321
imp 5706 83
all 5707
imp 5708 83
* 5321 17
+ 5710 1
* 5321 5
= 5711 5712
imp 5713 83
all 5714
imp 5715 83
imp 107 5716
imp 5709 5717
all 5718
+ 5591 1
= 5720 111
imp 5721 83
all 5722
imp 5723 83
* 5591 17
+ 5725 1
= 5726 147
imp 5727 83
all 5728
imp 5729 83
imp 107 5730
imp 5724 5731
all 5732
all 5733
spec 156 469 869
spec 5734 469 5735
spec 5719 6 5736
spec 5705 1 5737
spec 91 469 869
mp 5694 5738 5739
mp 185 5740 869
mp 5658 5690 5741
mp 5625 5652 5742
= 481 481
spec 5619 17 869
refl 481
law 5746
mp 5744 5745 5747
intro 5748
mp 5621 5743 5749
mp 5501 5616 5750
mp 5455 5495 5751
= 481 478
= 5446 1
imp 5754 5470
spec 109 481 869
spec 5755 478 5756
= 1 5437
refl 478
law 5759
subst 5758 478 471 869 5760
subst 5754 471 478 5761 869
mp 5753 5757 5762
mp 5451 5752 5763
mp 5443 5444 5764
intro 5765
mp 185 5766 1553
intro 5767
dne 5768
intro 5769
intro 5770
intro 5771
gen 5772
gen 5773
gen 5774
gen 5775
gen 5776
gen 5777
mp 491 5435 5778
intro 5779
imp 355 83
spec 209 1 869
spec 208 5 5782
imp 3989 3834
spec 205 5 869
spec 5784 1 5785
mp 199 5786 869
mp 203 5783 5787
spec 4759 1 4760
subst 355 1 5 869 1068
mp 103 5789 5790
mp 107 869 5791
intro 5792
mp 5781 5788 5793
intro 5794
gen 5795
gen 5796
mp 468 5780 5797
intro 5798
= 643 3897
imp 5800 83
all 5801
imp 5802 83
imp 5803 83
all 5804
imp 5805 83
= 1970 2894
imp 5807 83
all 5808
imp 5809 83
imp 5810 83
all 5811
imp 5812 83
spec 5811 1 869
= 445 443
spec 5801 5 869
+ 126 2601
= 1 5817
refl 443
law 5819
subst 5818 443 445 869 5820
mp 5815 5816 5821
intro 5822
mp 5803 5814 5823
intro 5824
mp 5813 869 5825
intro 5826
gen 5827
mp 448 869 5828
intro 5829
dne 5830
mp 5806 869 5831
intro 5832
gen 5833
mp 451 869 5834
intro 5835
dne 5836
intro 5837
gen 5838
gen 5839
gen 5840
mp 465 5799 5841
intro 5842
= 444 111
imp 5844 83
all 5845
imp 5846 83
+ 111 145
= 444 5848
imp 5849 83
all 5850
imp 5851 83
= 444 145
imp 5853 83
all 5854
imp 5855 83
= 565 4087
imp 5857 83
all 5858
imp 5859 83
= 565 126
imp 5861 83
all 5862
imp 5863 83
imp 5860 5864
imp 4131 5865
= 731 18
imp 5867 83
all 5868
imp 5869 83
= 731 17
imp 5871 83
all 5872
imp 5873 83
imp 5870 5874
imp 4172 5875
all 5876
spec 424 111 869
spec 5877 17 5878
spec 5866 147 5879
= 147 147
spec 5854 5 869
refl 147
law 5883
mp 5881 5882 5884
intro 5885
mp 5856 5880 5886
= 309 426
spec 5850 1 869
= 442 1
= 1 5848
refl 426
law 5892
subst 5891 426 427 869 5893
+ 0 442
= 1 5895
= 5895 1
+ 0 4398
spec 3 4398 869
= 5895 2
* 1 126
= 444 5901
spec 66 111 869
spec 5902 1 5903
refl 427
law 5905
subst 5900 309 4398 5904 5906
subst 5897 5898 4398 5899 5907
subst 5896 427 4398 5908 5906
subst 5890 4398 427 5909 5904
subst 5890 427 426 5894 5910
mp 5888 5889 5911
intro 5912
mp 5852 5887 5913
mp 5847 869 5914
intro 5915
gen 5916
mp 430 869 5917
intro 5918
dne 5919
mp 407 869 5920
intro 5921
gen 5922
mp 433 869 5923
intro 5924
dne 5925
intro 5926
gen 5927
gen 5928
mp 441 5843 5929
intro 5930
= 309 3926
imp 5932 83
all 5933
imp 5934 83
= 444 17
imp 5936 83
all 5937
imp 5938 83
= 444 18
imp 5940 83
all 5941
imp 5942 83
imp 5943 2457
imp 5939 5944
= 565 17
imp 5946 83
all 5947
imp 5948 83
= 565 18
imp 5950 83
all 5951
imp 5952 83
imp 5953 4131
imp 5949 5954
all 5955
spec 419 17 869
spec 5956 1 5957
spec 5945 5 5958
mp 415 5959 869
spec 1334 1 1335
subst 2457 8 13 5961 869
mp 5935 5960 5962
intro 5963
intro 5964
gen 5965
gen 5966
gen 5967
mp 425 5931 5968
intro 5969
= 444 596
imp 5971 83
all 5972
= 565 111
imp 5974 83
all 5975
imp 5976 83
+ 4300 1
= 5978 126
imp 5979 83
all 5980
imp 5981 83
refl 17
law 5983
subst 307 17 0 869 5984
spec 86 126 869
subst 4172 0 17 5985 5986
intro 5987
= 112 0
imp 5989 83
all 5990
imp 5991 83
spec 402 17 869
+ 0 126
= 4030 5994
imp 5995 83
all 5996
imp 5997 83
+ 0 5
= 4505 5999
imp 6000 83
all 6001
imp 6002 83
= 127 0
imp 6004 83
all 6005
imp 6006 83
imp 6003 6007
+ 4100 1
= 6009 18
imp 6010 83
all 6011
imp 6012 83
imp 6013 4685
all 6014
spec 165 17 869
spec 6015 0 6016
spec 6008 111 6017
= 5978 5994
imp 6019 83
all 6020
imp 6021 83
= 4030 4300
imp 6023 83
all 6024
imp 6025 83
+ 471 126
= 4044 6027
imp 6028 83
all 6029
imp 6030 83
+ 6027 1
= 6032 5
imp 6033 83
all 6034
imp 6035 83
imp 6036 4056
imp 6031 6037
+ 0 111
spec 4071 596 4072
spec 6038 6039 6040
= 564 596
= 4029 1
imp 6043 4056
spec 109 564 869
spec 6044 596 6045
= 1 4300
spec 3782 17 3783
refl 596
law 6049
subst 6047 596 564 6048 6050
mp 6042 6046 6051
mp 6026 6041 6052
= 127 5994
imp 6054 83
all 6055
imp 6056 83
= 6032 471
imp 6058 83
all 6059
imp 6060 83
imp 4086 6036
imp 6061 6062
+ 728 471
+ 6064 1
= 6065 17
imp 6066 83
all 6067
imp 6068 83
= 6065 5
imp 6070 83
all 6071
imp 6072 83
imp 107 6073
imp 6069 6074
all 6075
spec 124 596 869
spec 6076 111 6077
spec 6063 6039 6078
mp 5982 6079 869
= 111 6039
imp 2612 4086
spec 109 111 869
spec 6082 6039 6083
= 1 5994
spec 3 111 869
refl 6039
law 6087
subst 6085 6039 111 6086 6088
mp 6081 6084 6089
mp 6057 6080 6090
mp 6022 6053 6091
mp 5998 6018 6092
mp 5992 5993 6093
mp 264 5988 6094
intro 6095
= 2607 126
imp 6097 83
all 6098
imp 6099 83
= 5978 562
imp 6101 83
all 6102
imp 6103 83
= 6032 4456
imp 6105 83
all 6106
imp 6107 83
+ 4456 1
= 6109 5
imp 6110 83
all 6111
imp 6112 83
imp 6113 6036
imp 6108 6114
spec 6076 444 6077
spec 6115 111 6116
= 596 444
= 4300 1
imp 6119 6036
spec 109 596 869
spec 6120 444 6121
= 1 562
refl 444
law 6124
subst 6123 444 596 869 6125
mp 6118 6122 6126
mp 6104 6117 6127
= 4790 126
imp 6129 83
all 6130
imp 6131 83
= 2607 2601
imp 6133 83
all 6134
imp 6135 83
= 6109 2624
imp 6137 83
all 6138
imp 6139 83
+ 2624 1
= 6141 5
imp 6142 83
all 6143
imp 6144 83
imp 6145 6113
imp 6140 6146
+ 3389 1
= 6148 17
imp 6149 83
all 6150
imp 6151 83
= 6148 5
imp 6153 83
all 6154
imp 6155 83
imp 107 6156
imp 6152 6157
all 6158
spec 124 444 869
spec 6159 442 6160
spec 6147 111 6161
= 3443 728
imp 6163 83
all 6164
imp 6165 83
= 6109 729
imp 6167 83
all 6168
imp 6169 83
imp 107 6170
imp 6166 6171
= 3691 2035
imp 6173 83
all 6174
imp 6175 83
+ 3397 1
= 6177 2357
imp 6178 83
all 6179
imp 6180 83
imp 107 6181
imp 6176 6182
all 6183
= 3746 111
imp 6185 83
all 6186
imp 6187 83
+ 3394 1
= 6189 147
imp 6190 83
all 6191
imp 6192 83
imp 107 6193
imp 6188 6194
all 6195
all 6196
spec 156 126 869
spec 6197 126 6198
spec 6184 1 6199
spec 6172 5 6200
spec 91 126 869
mp 4097 6201 6202
mp 203 6203 5787
mp 6136 6162 6204
= 442 111
= 2601 1
imp 6207 6145
spec 109 442 869
spec 6208 111 6209
mp 6206 6210 869
mp 6132 6205 6211
mp 6100 6128 6212
mp 5982 6096 6213
mp 5977 869 6214
intro 6215
= 731 126
imp 6217 83
all 6218
imp 6219 83
spec 6218 1 869
= 3897 4300
+ 1 729
= 6223 3781
= 729 126
imp 6224 6225
+ 1 3397
= 6227 13
= 3397 5
imp 6228 6229
all 6230
spec 46 565 869
spec 6231 111 6232
spec 6226 126 6233
= 730 1
+ 2601 565
+ 2624 729
= 6237 1
* 471 25
* 728 134
= 6240 1
= 6240 731
refl 6239
law 6243
subst 6242 25 5 869 6244
subst 6241 562 4300 869 6245
= 1 6240
* 728 112
+ 2624 731
= 6248 6249
* 2035 8
+ 2357 2359
= 6251 6252
all 6253
spec 74 471 869
spec 6254 17 6255
spec 6250 1 6256
subst 6247 6239 6236 6257 6244
subst 6238 6239 4300 6246 6258
= 730 6223
= 1 2624
refl 2601
law 6262
subst 6261 2601 126 869 6263
refl 3897
law 6265
subst 6260 126 2601 6264 6266
subst 6235 6236 4300 6259 6267
mp 6222 6234 6268
mp 5974 6221 6269
intro 6270
mp 6220 869 6271
intro 6272
gen 6273
mp 106 869 6274
intro 6275
dne 6276
mp 5977 869 6277
intro 6278
mp 199 6216 6279
intro 6280
dne 6281
mp 5977 869 6282
intro 6283
gen 6284
mp 5973 869 6285
intro 6286
dne 6287
mp 5939 869 6288
intro 6289
gen 6290
mp 406 869 6291
intro 6292
dne 6293
intro 6294
intro 6295
gen 6296
gen 6297
gen 6298
mp 420 5970 6299
intro 6300
spec 213 1 869
spec 212 0 6302
mp 401 6303 869
mp 96 6304 4700
intro 6305
gen 6306
mp 403 6301 6307
intro 6308
spec 1691 1 869
subst 327 5 383 869 1097
= 1442 1
= 1445 1
+ 1 55
= 1448 8
spec 56 1 869
refl 6314
law 6317
subst 6315 55 1 6316 6318
+ 1 1278
= 1445 6320
refl 1318
law 6322
subst 6321 55 1 6316 6323
subst 6313 6314 383 6319 6324
spec 1319 1 1325
subst 6312 1318 383 6325 6326
= 843 64
subst 6328 353 1231 1377 1636
subst 1556 1317 383 6327 6329
subst 1556 383 5 6311 6330
mp 388 6310 6331
intro 6332
mp 1693 869 6333
intro 6334
gen 6335
mp 386 869 6336
intro 6337
dne 6338
intro 6339
mp 392 869 6340
spec 1092 1 869
subst 1634 365 5 869 1636
subst 513 365 383 6330 6343
mp 384 6342 6344
intro 6345
mp 1094 869 6346
intro 6347
gen 6348
mp 390 869 6349
intro 6350
dne 6351
intro 6352
mp 393 6341 6353
intro 6354
gen 6355
mp 397 6309 6356
intro 6357
= 8 51
imp 6359 83
all 6360
imp 6361 83
spec 212 51 6302
spec 351 1 869
spec 350 51 6364
mp 374 869 869
intro 6366
intro 6367
mp 376 869 6368
intro 6369
dne 6370
spec 225 51 869
mp 360 6371 6372
mp 364 869 869
intro 6374
intro 6375
mp 372 6373 6376
intro 6377
dne 6378
mp 364 6365 6379
mp 6362 6363 6380
mp 219 6381 4705
intro 6382
intro 6383
gen 6384
gen 6385
mp 382 6358 6386
intro 6387
+ 1337 1
= 6389 1333
imp 6390 83
all 6391
imp 6392 83
= 4505 18
imp 6394 83
all 6395
imp 6396 83
imp 6397 4019
all 6398
spec 165 5 869
spec 6399 1 6400
spec 163 51 6401
= 168 1333
imp 6403 83
all 6404
imp 6405 83
= 6389 167
imp 6407 83
all 6408
imp 6409 83
+ 111 51
+ 6411 1
= 6412 227
imp 6413 83
all 6414
imp 6415 83
= 6412 5
imp 6417 83
all 6418
imp 6419 83
imp 1519 6420
imp 6416 6421
+ 126 51
+ 6423 1
= 6424 17
imp 6425 83
all 6426
imp 6427 83
= 6424 5
imp 6429 83
all 6430
imp 6431 83
imp 107 6432
imp 6428 6433
all 6434
spec 124 1333 869
spec 6435 6 6436
spec 6422 1439 6437
= 1333 6
imp 1339 6420
spec 109 1333 869
spec 6440 6 6441
= 1 167
refl 6
law 6444
subst 6443 6 1232 1356 6445
subst 1339 1232 6 6446 1336
mp 6439 6442 6447
mp 6410 6438 6448
= 7 1333
imp 6450 83
all 6451
imp 6452 83
imp 185 1519
imp 5228 6454
spec 3874 192 3875
spec 6455 1439 6456
mp 172 6457 869
= 192 1439
= 6 1
imp 6460 185
spec 109 192 869
spec 6461 1439 6462
= 1 1333
spec 15 1 869
spec 14 51 6465
refl 1439
law 6467
subst 6464 1439 215 6466 6468
= 1333 1
s 2551
= 1341 192
add0 1
law 6473
refl 6471
law 6475
subst 6472 2551 1 6474 6476
addS 1 0
law 6478
subst 6470 6471 192 6477 6479
subst 6464 1439 192 6480 6468
subst 6460 1439 215 6466 6481
subst 6460 215 1439 6469 6482
mp 6459 6463 6483
mp 6453 6458 6484
mp 6406 6449 6485
mp 6393 6402 6486
intro 6487
gen 6488
gen 6489
mp 352 6388 6490
intro 6491
= 250 126
imp 6493 83
imp 249 6494
imp 6495 83
imp 6496 83
all 6497
imp 6498 83
imp 6499 83
all 6500
imp 6501 83
imp 219 6502
spec 262 5 869
spec 6503 1 6504
mp 219 6505 4705
imp 321 83
all 6507
imp 6508 83
imp 4885 83
all 6510
imp 6511 83
spec 6510 1 869
imp 280 4885
imp 511 4911
all 6515
imp 5005 4938
all 6517
all 6518
spec 325 111 869
spec 6519 17 6520
spec 6516 5 6521
spec 6514 1 6522
mp 254 6523 869
mp 321 6513 6524
intro 6525
mp 6512 869 6526
intro 6527
gen 6528
mp 256 869 6529
intro 6530
dne 6531
mp 6509 869 6532
intro 6533
gen 6534
mp 259 6506 6535
intro 6536
dne 6537
mp 347 869 6538
intro 6539
= 5 5
imp 190 6541
+ 59 17
= 6543 17
imp 6544 83
all 6545
imp 6546 83
imp 6547 83
imp 185 6548
imp 6549 83
imp 219 6550
imp 6551 83
imp 6542 6552
imp 6553 83
spec 345 5 869
intro 1097
mp 6542 869 6556
spec 1760 1 1761
mp 219 6558 869
mp 1758 6559 4213
intro 6560
dne 6561
intro 6562
mp 6551 6557 6563
intro 6564
mp 6554 6555 6565
intro 6566
mp 347 869 6567
intro 6568
mp 191 6540 6569
intro 6570
dne 6571
gen 6572
gen 6573
mp 349 6492 6574
intro 6575
spec 1760 17 1761
= 215 167
imp 6578 83
all 6579
imp 6580 83
imp 185 219
imp 6581 6582
spec 2075 192 2076
spec 6583 17 6584
spec 2083 1 2084
mp 96 6586 4700
mp 225 6585 6587
mp 249 869 869
intro 6589
intro 6590
mp 253 869 6591
intro 6592
dne 6593
mp 249 6588 6594
mp 270 6577 6595
mp 2813 6596 5985
intro 6597
dne 6598
intro 6599
mp 308 869 6600
mp 249 869 6594
spec 312 5 869
mp 253 869 5020
intro 6604
dne 6605
mp 251 6603 6606
intro 6607
mp 314 6602 6608
intro 6609
intro 6610
mp 318 6601 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
mp 326 6576 6618
intro 6619
imp 4824 83
imp 511 83
all 6622
imp 6623 83
imp 2212 6624
imp 6625 83
imp 2208 6626
imp 6627 83
imp 6628 83
all 6629
imp 6630 83
spec 6629 5 869
imp 280 4995
imp 511 4899
all 6634
imp 5005 4925
all 6636
all 6637
spec 291 111 869
spec 6638 17 6639
spec 6635 5 6640
spec 6633 1 6641
mp 254 6642 869
mp 287 6632 6643
intro 6644
mp 6631 869 6645
intro 6646
gen 6647
mp 256 869 6648
intro 6649
dne 6650
mp 6621 869 6651
intro 6652
gen 6653
mp 259 6506 6654
intro 6655
dne 6656
mp 304 869 6657
intro 6658
imp 190 2486
+ 2541 1
= 6661 17
imp 6662 83
imp 332 6663
imp 6664 83
imp 6665 83
all 6666
imp 6667 83
imp 219 6668
imp 6669 83
imp 6660 6670
imp 6671 83
spec 302 0 869
mp 6660 869 2538
mp 6669 6674 6563
intro 6675
mp 6672 6673 6676
intro 6677
mp 304 869 6678
intro 6679
mp 191 6659 6680
intro 6681
dne 6682
gen 6683
gen 6684
mp 306 6620 6685
intro 6686
mp 266 869 6600
spec 281 1 869
mp 254 6689 869
intro 6690
intro 6691
mp 284 6688 6692
intro 6693
intro 6694
gen 6695
gen 6696
gen 6697
gen 6698
mp 292 6687 6699
intro 6700
spec 220 1 869
mp 219 6702 869
imp 4818 83
all 6704
imp 6705 83
imp 4830 83
all 6707
imp 6708 83
subst 327 5 192 869 1097
= 7 167
imp 6711 83
all 6712
imp 6713 83
+ 5248 5
= 6715 126
imp 6716 83
all 6717
imp 6718 83
imp 6719 83
imp 6714 6720
imp 6721 83
imp 6722 83
all 6723
spec 244 1 869
spec 243 17 6725
= 7 469
imp 6727 83
all 6728
imp 6729 83
+ 5259 1
= 6731 471
imp 6732 83
imp 6730 6733
imp 6734 83
imp 6735 83
all 6736
imp 6737 83
imp 6738 83
all 6739
imp 6740 83
= 7 472
imp 6742 83
all 6743
imp 6744 83
+ 477 1
= 6746 728
imp 6747 83
imp 6745 6748
imp 6749 83
imp 6750 83
all 6751
imp 6752 83
imp 6753 83
all 6754
imp 6755 83
spec 6754 1 869
= 168 227
imp 6758 83
all 6759
imp 6760 83
imp 6761 6717
imp 6762 83
spec 6736 5 869
mp 6761 869 869
mp 6716 6765 869
intro 6766
mp 6763 6764 6767
intro 6768
mp 6738 6757 6769
intro 6770
mp 6756 869 6771
intro 6772
gen 6773
mp 6718 869 6774
intro 6775
dne 6776
intro 6777
mp 6719 869 869
intro 6779
intro 6780
mp 6721 869 6781
intro 6782
dne 6783
mp 6719 6778 6784
intro 6785
mp 6714 869 869
intro 6787
intro 6788
mp 6721 869 6789
intro 6790
dne 6791
mp 6714 6786 6792
intro 6793
mp 6722 6794 869
mp 6741 869 6795
intro 6796
gen 6797
mp 6724 6726 6798
intro 6799
dne 6800
subst 6709 192 5 6710 6801
mp 6706 869 6802
intro 6803
gen 6804
mp 195 6703 6805
intro 6806
dne 6807
intro 6808
gen 6809
gen 6810
mp 263 6701 6811
intro 6812
= 233 167
imp 6814 83
all 6815
imp 6816 83
imp 6817 83
imp 231 6818
imp 6819 83
imp 6820 83
all 6821
imp 6822 83
imp 243 6823
all 6824
= 6715 0
imp 6826 83
all 6827
imp 6828 83
imp 6829 83
imp 6714 6830
imp 6831 83
imp 6832 83
all 6833
imp 6834 83
ind 243
+ 58 0
= 6837 0
imp 6838 83
all 6839
imp 6840 83
imp 6841 83
imp 225 6842
imp 6843 83
spec 6833 0 869
spec 225 1 869
mp 225 869 6846
* 192 0
+ 6848 0
= 6849 0
spec 6839 0 869
* 6 0
+ 6852 0
= 6853 1
mul0 192
law 6855
add0 6848
law 6857
subst 6854 6848 0 6856 6858
mp 6850 6851 6859
intro 6860
mp 6841 6847 6861
intro 6862
mp 6844 6845 6863
intro 6864
mp 6835 6836 6865
+ 480 5
= 6867 227
imp 6868 83
all 6869
imp 6870 83
imp 6871 83
imp 6730 6872
imp 6873 83
imp 6874 83
all 6875
imp 6876 83
mp 237 869 869
intro 6878
intro 6879
mp 239 869 6880
intro 6881
dne 6882
* 472 1
+ 6884 5
= 6885 469
imp 6886 83
all 6887
imp 6888 83
imp 6889 83
imp 6745 6890
imp 6891 83
imp 6892 83
all 6893
imp 6894 83
= 6 227
imp 6896 83
s 167
+ 6898 1
= 6899 469
imp 6900 83
all 6901
imp 6902 83
+ 480 167
= 6904 227
imp 6905 83
all 6906
imp 6907 83
imp 6908 83
imp 6903 6909
imp 6910 83
spec 6893 6 869
= 168 469
imp 6913 83
all 6914
imp 6915 83
imp 1332 83
s 227
+ 6918 1
= 6919 5
imp 6920 83
all 6921
imp 6922 83
imp 6917 6923
imp 1519 6924
spec 209 6 869
spec 6925 227 6926
mp 6916 6927 869
mp 6897 6928 869
mp 6903 869 6929
+ 232 6
= 6931 167
spec 6906 1 869
+ 477 167
= 6934 1
s 233
+ 477 17
s 6937
= 6938 192
refl 6936
law 6940
subst 6939 233 17 869 6941
addS 232 5
law 6943
subst 6935 6936 167 6942 6944
mp 6932 6933 6945
intro 6946
mp 6908 6930 6947
intro 6948
mp 6911 6912 6949
intro 6950
mp 6895 869 6951
intro 6952
+ 480 0
= 6954 227
imp 6955 83
all 6956
imp 6957 83
imp 6958 83
imp 2066 6959
imp 6960 83
spec 6893 0 869
spec 225 111 869
mp 2066 869 6963
* 227 192
+ 6965 0
= 6966 167
spec 6956 192 869
+ 5675 0
= 6969 1
+ 232 227
= 5518 1
+ 64 1
+ 64 167
= 6973 6974
= 1 469
subst 6443 6 227 869 6445
refl 227
law 6978
subst 6976 227 6 6977 6979
+ 58 6
refl 6981
law 6982
subst 6975 6 227 6980 6983
subst 6972 6931 167 6945 6984
mulS 227 1
law 6986
add0 6965
law 6988
subst 6970 6965 6971 6987 6989
subst 6970 6971 167 6985 6990
mp 6967 6968 6991
intro 6992
mp 6958 6964 6993
intro 6994
mp 6961 6962 6995
intro 6996
mp 6895 869 6997
intro 6998
mp 6897 6953 6999
intro 7000
dne 7001
mp 6895 869 7002
intro 7003
gen 7004
mp 236 6883 7005
intro 7006
dne 7007
intro 7008
mp 231 869 869
intro 7010
intro 7011
mp 239 869 7012
intro 7013
dne 7014
mp 231 7009 7015
mp 6877 869 7016
intro 7017
gen 7018
mp 242 869 7019
intro 7020
dne 7021
intro 7022
gen 7023
mp 6825 6866 7024
gen 7025
mp 245 6813 7026
intro 7027
gen 6587
mp 226 7028 7029
intro 7030
spec 197 1 869
mp 191 7032 6561
intro 7033
gen 7034
mp 221 7031 7035
intro 7036
spec 3874 1 3875
spec 3928 5 7038
imp 514 1519
imp 120 7040
spec 209 5 869
spec 7041 1 7042
mp 107 7043 869
mp 186 7044 869
mp 185 7039 7045
mp 203 7046 869
mp 3953 3954 7047
intro 7048
dne 7049
intro 7050
intro 7051
gen 7052
gen 7053
mp 214 7037 7054
intro 7055
mp 191 7032 869
= 470 111
imp 7058 83
all 7059
imp 7060 83
spec 7059 1 869
+ 469 5
= 7063 1
= 1 132
refl 134
law 7066
subst 7065 134 17 869 7067
subst 307 17 134 7068 5984
= 7063 127
+ 51 3488
+ 111 192
+ 126 6
= 1 7073
= 7073 1
+ 111 215
+ 126 1232
= 7077 1
+ 51 112
+ 51 4087
= 7080 215
spec 3782 1 3783
refl 7079
law 7083
subst 7081 112 3488 7082 7084
+ 126 215
+ 51 127
= 7086 7087
+ 471 8
+ 5 3431
= 7089 7090
all 7091
spec 34 111 869
spec 7092 51 7093
spec 7088 1 7094
subst 7078 7079 7071 7085 7095
= 7073 127
refl 7072
law 7098
subst 7097 192 215 6482 7099
subst 7075 7076 7071 7096 7100
subst 7074 7072 7071 7101 7099
+ 51 111
+ 7103 1
+ 51 126
+ 7105 5
= 7106 1
+ 7105 1
= 7108 7087
spec 1263 111 1264
spec 7109 1 7110
subst 7107 7079 7071 7085 7111
= 7063 13
= 469 1
spec 3782 51 3783
= 1 6423
= 6423 1
s 3281
s 4341
= 7119 192
refl 7118
law 7121
subst 7120 3281 111 3283 7122
addS 111 0
law 7124
subst 7117 7118 227 7123 7125
refl 6411
law 7127
subst 7116 6411 227 7126 7128
subst 7114 6411 7103 7115 7129
refl 492
law 7131
subst 7113 227 7103 7130 7132
subst 7064 7104 7071 7112 7133
subst 7064 7071 7072 7102 7134
subst 7070 192 5 6710 7135
subst 7064 134 17 7069 7136
mp 1929 7062 7137
intro 7138
mp 7061 869 7139
intro 7140
gen 7141
mp 195 7057 7142
intro 7143
dne 7144
mp 1932 869 7145
intro 7146
= 111 112
subst 7148 0 1 4213 4219
subst 4205 25 5 869 7149
mp 37 869 7150
intro 7151
dne 7152
mp 1932 869 7153
intro 7154
mp 191 7147 7155
intro 7156
dne 7157
mp 1932 869 7158
intro 7159
gen 7160
mp 106 869 7161
intro 7162
dne 7163
intro 7164
intro 7165
gen 7166
gen 7167
mp 210 7056 7168
intro 7169
imp 185 83
= 8 167
imp 7172 83
all 7173
imp 7174 83
imp 7171 7175
all 7176
imp 205 7177
all 7178
imp 96 83
imp 7180 401
all 7181
ind 205
mp 96 869 4700
intro 7184
dne 7185
intro 7186
gen 7187
mp 7182 7183 7188
= 25 227
imp 7190 83
all 7191
imp 7192 83
= 8 469
imp 7194 83
all 7195
imp 7196 83
spec 174 1 869
spec 173 17 7198
imp 3865 83
imp 7200 5237
spec 7201 1 869
imp 3865 5196
spec 174 17 869
spec 7203 1 7204
mp 120 7205 869
subst 2070 192 5 6710 7206
mp 1932 869 7207
intro 7208
mp 3989 7202 7209
mp 3834 7199 7210
subst 7197 192 5 6710 7211
mp 7193 869 7212
intro 7213
gen 7214
mp 195 7057 7215
intro 7216
dne 7217
mp 7175 869 7218
intro 7219
= 8 227
imp 7221 83
all 7222
imp 7223 83
spec 96 6 869
subst 7224 0 1 4213 7225
mp 7175 869 7226
intro 7227
mp 191 7220 7228
intro 7229
dne 7230
intro 7231
gen 7232
intro 7233
gen 7234
mp 7179 7189 7235
mp 206 7170 7236
intro 7237
= 192 0
imp 7239 83
= 6 192
imp 7241 83
all 7242
imp 7243 83
imp 7240 7244
imp 197 7245
all 7246
imp 2486 83
= 0 192
imp 7249 83
all 7250
imp 7251 83
imp 7248 7252
ind 197
mp 2486 869 2537
intro 7255
dne 7256
intro 7257
mp 7253 7254 7258
= 192 192
spec 7242 1 869
refl 192
law 7262
mp 7260 7261 7263
intro 7264
intro 7265
intro 7266
gen 7267
mp 7247 7259 7268
mp 198 7238 7269
intro 7270
mp 185 7039 869
spec 109 1 869
spec 108 5 7273
mp 355 7274 3252
mp 203 7272 7275
mp 3953 3954 7276
intro 7277
intro 7278
gen 7279
gen 7280
mp 189 7271 7281
intro 7282
nz 1
law 7284
+ 5 192
= 7286 1340
+ 1 6
= 7288 2551
= 6 0
imp 7289 7290
+ 1 167
= 7292 13
= 167 5
imp 7293 7294
all 7295
spec 46 192 869
spec 7296 0 7297
spec 7291 5 7298
+ 17 6
= 7300 1
+ 167 5
= 7302 1
subst 7303 5 1340 4312 869
+ 51 13
= 1 7302
+ 1234 5
= 7307 1
+ 51 18
= 7309 215
refl 1261
law 7311
subst 7310 8 13 5961 7312
spec 1259 1 1265
subst 7308 1261 7305 7313 7314
= 7302 13
refl 7
law 7317
subst 7316 6 1232 1356 7318
subst 7303 1260 7305 7315 7319
subst 7306 7 7305 7320 7318
+ 5 215
+ 17 1232
= 7323 1
spec 1247 1 1253
subst 7324 1261 7305 7313 7325
= 7300 25
refl 7286
law 7328
subst 7327 192 215 6482 7329
subst 7301 7322 7305 7326 7330
subst 7301 7305 7 7321 7331
subst 7301 7 1340 7304 7332
mp 7287 7299 7333
mp 7239 7285 7334
mp 83 869 7335
intro 7336
gen 7337
mp 178 869 7338
intro 7339
dne 7340
intro 7341
gen 7342
mp 181 7283 7343
intro 7344
spec 5226 1 869
+ 227 5
= 7347 192
subst 327 5 25 4191 1097
= 7347 1
+ 51 42
s 25
s 134
= 1 7353
= 7353 1
+ 42 51
+ 623 51
= 7357 1
+ 1 1234
= 7322 1261
spec 34 1 869
spec 33 51 7361
spec 7360 17 7362
+ 1 1337
+ 5 6411
= 7365 8
spec 3489 51 3490
refl 7364
law 7368
subst 7366 1337 1234 7367 7369
= 3955 1249
spec 23 1 869
spec 22 17 7372
spec 7371 51 7373
subst 7358 7364 7359 7370 7374
subst 7358 7359 7351 7363 7375
s 42
= 1 7357
+ 42 0
s 7379
+ 623 0
s 7381
= 7382 192
add0 42
law 7384
refl 7380
law 7386
subst 7383 7379 42 7385 7387
addS 42 0
law 7389
subst 7358 7380 7377 7388 7390
refl 7356
law 7392
subst 7378 7356 7377 7391 7393
= 7353 192
refl 7352
law 7396
subst 7395 25 42 3491 7397
subst 7355 7377 7356 7394 7398
subst 7355 7356 7351 7376 7399
subst 7354 7352 7351 7400 7397
+ 7103 5
= 7402 1
+ 51 134
= 7404 215
refl 1246
law 7406
subst 7405 25 42 3491 7407
= 7104 7079
spec 1263 17 1264
spec 7409 1 7410
subst 7403 1246 7351 7408 7411
= 7347 13
= 227 1
= 1 6411
= 6411 1
= 7118 192
refl 1343
law 7418
subst 7417 1342 17 3272 7419
addS 17 0
law 7421
subst 7416 1343 167 7420 7422
refl 1337
law 7424
subst 7415 1337 167 7423 7425
subst 7414 1337 1234 7367 7426
refl 168
law 7428
subst 7413 167 1234 7427 7429
subst 7350 1258 7351 7412 7430
subst 7350 7351 7352 7401 7431
subst 7348 25 5 7349 7432
mp 169 7346 7433
intro 7434
mp 5228 869 7435
intro 7436
gen 7437
mp 106 869 7438
intro 7439
dne 7440
intro 7441
gen 7442
gen 7443
mp 175 7345 7444
intro 7445
spec 129 1 869
+ 112 5
= 7448 18
= 4505 112
= 4087 111
imp 7450 7451
= 4099 8
= 4098 5
imp 7453 7454
all 7455
spec 40 112 869
spec 7456 17 7457
spec 7452 5 7458
+ 4087 17
= 7460 1
+ 1 623
+ 132 5
= 1 7463
= 7463 1
+ 561 5
= 7466 1
+ 5 3488
spec 1251 1 1252
spec 32 111 7469
+ 17 4087
= 7471 25
refl 1249
law 7473
subst 7472 112 3488 7082 7474
+ 17 127
= 3964 7476
spec 1405 111 1406
spec 7477 1 7478
subst 7467 1249 7468 7475 7479
subst 7467 7468 7462 7470 7480
= 7463 13
refl 158
law 7483
subst 7482 134 623 3784 7484
subst 7465 3955 7462 7481 7485
subst 7464 158 7462 7486 7484
+ 3488 5
+ 3839 17
= 7489 1
+ 1 134
+ 5 132
= 7492 8
refl 7491
law 7494
subst 7493 134 623 3784 7495
+ 3839 1
= 7497 4488
spec 22 111 7372
spec 7498 5 7499
subst 7490 7491 7462 7496 7500
= 7460 42
refl 7448
law 7503
subst 7502 112 3488 7082 7504
subst 7461 7488 7462 7501 7505
subst 7461 7462 158 7487 7506
subst 7461 158 18 869 7507
mp 7449 7459 7508
mp 113 7447 7509
intro 7510
mp 131 869 7511
intro 7512
gen 7513
mp 161 869 7514
intro 7515
dne 7516
intro 7517
gen 7518
gen 7519
gen 7520
mp 166 7446 7521
intro 7522
* 471 111
+ 7524 1
= 7525 145
imp 7526 83
all 7527
imp 7528 83
* 728 126
+ 7530 1
= 7531 7524
imp 7532 83
all 7533
imp 7534 83
* 5 111
+ 7536 444
+ 7524 7537
= 7538 145
spec 7533 7537 869
* 17 126
+ 7541 64
+ 7530 7542
= 7543 4398
= 1 4112
refl 4100
law 7546
subst 7545 4100 126 869 7547
subst 1021 126 4100 7548 5356
* 4112 5
+ 7541 7550
+ 7530 7551
* 4112 1
= 7552 7553
= 1 4087
refl 112
law 7556
subst 7555 112 17 869 7557
subst 307 17 112 7558 5984
= 7552 1
* 111 471
+ 7536 7561
+ 4472 7562
+ 64 7563
* 4100 112
* 4112 4087
= 1 7566
= 7566 1
* 3846 3488
+ 17 728
* 7570 3839
= 7571 1
+ 64 7536
+ 4472 7561
+ 7573 7574
* 5 17
+ 7576 7541
* 126 728
+ 4478 7578
+ 7577 7579
= 7580 1
+ 7536 7574
+ 64 7582
+ 7541 7579
+ 7576 7584
+ 7576 1
= 7585 7586
+ 7541 4483
+ 7541 1
+ 4478 7589
= 7588 7590
+ 7561 8
+ 7561 1
+ 5 7593
= 7592 7594
all 7595
spec 34 7536 869
spec 7596 4472 7597
spec 7591 7561 7598
refl 7583
law 7600
subst 7587 7582 7563 7599 7601
+ 7577 1
+ 7576 7589
= 7603 7604
* 17 111
+ 7606 5
+ 7607 1
+ 7606 8
= 7608 7609
all 7610
spec 23 64 869
spec 7611 7536 7612
spec 7605 7574 7613
subst 7581 7583 7564 7602 7614
* 5 3488
* 471 3488
+ 7616 7617
* 17 3839
* 728 3839
+ 7619 7620
= 7621 1
+ 7573 7617
+ 7577 7620
= 7624 7603
= 7620 1
+ 565 7524
+ 729 7530
= 7628 1
+ 4472 7524
+ 4478 7530
= 7631 4483
spec 4515 111 4516
refl 7630
law 7634
subst 7632 7524 7561 7633 7635
+ 1 7530
= 7628 7637
refl 7627
law 7639
subst 7638 565 4472 4517 7640
subst 7629 7630 7574 7636 7641
* 728 8
+ 729 731
= 7643 7644
spec 6254 1 6255
spec 7645 111 7646
subst 7626 7627 7574 7642 7647
refl 7623
law 7649
subst 7625 7617 7574 7648 7650
+ 1 7620
= 7621 7652
= 7619 1
+ 59 7536
+ 69 7541
+ 1 7541
= 7656 7657
= 70 1461
spec 66 5 869
spec 7659 1 7660
refl 7655
law 7662
subst 7658 59 64 7661 7663
* 111 8
+ 147 309
= 7665 7666
all 7667
spec 74 5 869
spec 7668 1 7669
spec 72 111 7670
subst 7654 7655 7573 7664 7671
refl 7618
law 7673
subst 7653 7616 7573 7672 7674
subst 7622 7623 7575 7651 7675
* 7570 1
+ 70 731
= 7677 7678
* 134 1
+ 309 59
= 7680 7681
all 7682
spec 80 5 869
spec 7683 471 7684
spec 7679 3488 7685
subst 7572 7618 7575 7676 7686
subst 7572 7575 7564 7615 7687
* 3846 112
* 7570 4087
= 7690 7677
refl 7689
law 7692
subst 7691 112 3488 7082 7693
* 1 4087
= 7566 7695
spec 3561 5 3562
refl 7565
law 7698
subst 7696 4100 3846 7697 7699
subst 7568 7689 7569 7694 7700
subst 7568 7569 7564 7688 7701
subst 7567 7565 7564 7702 7699
+ 4472 7536
+ 64 7704
+ 7561 7705
+ 4478 7541
+ 7576 7707
+ 7578 7708
= 7709 1
+ 7561 7704
+ 64 7711
+ 7578 7707
+ 7576 7713
= 7714 7586
= 7713 1
+ 7561 7536
+ 4472 7717
+ 7578 7541
+ 4478 7719
= 7720 4483
+ 7578 1
+ 1 7578
= 7722 7723
spec 15 7561 869
spec 7724 7536 7725
refl 7718
law 7727
subst 7721 7717 7562 7726 7728
+ 7578 4483
+ 4478 7722
= 7730 7731
* 471 2035
+ 7733 8
+ 7733 1
+ 5 7735
= 7734 7736
all 7737
spec 34 7561 869
spec 7738 4472 7739
spec 7732 7536 7740
subst 7716 7718 7563 7729 7741
refl 7712
law 7743
subst 7715 7711 7563 7742 7744
+ 7578 7586
+ 7576 7722
= 7746 7747
spec 7738 64 7739
spec 7748 7704 7749
subst 7710 7712 7564 7745 7750
* 4100 1
+ 7536 7752
+ 7561 7753
+ 7578 7551
= 7755 7722
= 7551 1
+ 64 4472
+ 7536 7758
+ 7576 4478
+ 7541 7760
= 7761 1
+ 7536 4472
+ 64 7763
+ 7541 4478
+ 7576 7765
= 7766 7586
= 7589 7657
spec 15 7536 869
spec 7768 4472 7769
refl 7764
law 7771
subst 7767 7763 7704 7770 7772
+ 7541 7586
= 7774 7604
spec 7596 64 7597
spec 7775 4472 7776
subst 7762 7764 7705 7773 7777
= 7551 7589
= 7550 1
* 3846 1
* 7570 5
= 7782 1
+ 59 565
+ 69 729
= 7785 1
+ 64 565
+ 7576 729
= 7788 7586
refl 7787
law 7790
subst 7789 565 4472 4517 7791
= 7785 6223
refl 7784
law 7794
subst 7793 59 64 7661 7795
subst 7786 7787 7758 7792 7796
spec 7679 1 7685
subst 7783 7784 7758 7797 7798
= 7550 64
refl 7752
law 7801
subst 7800 4100 3846 7697 7802
subst 7780 7781 7758 7799 7803
refl 7753
law 7805
subst 7779 7752 7758 7804 7806
subst 7757 7759 7705 7778 7807
refl 7754
law 7809
subst 7756 7753 7705 7808 7810
+ 1 7551
= 7552 7812
+ 7524 7753
refl 7814
law 7815
subst 7813 7524 7561 7633 7816
subst 7560 7754 7706 7811 7817
subst 7560 7706 7564 7751 7818
subst 7560 7564 7565 7703 7819
subst 7554 112 17 7559 7820
subst 7544 4100 126 7549 7821
mp 7539 7540 7822
intro 7823
mp 7535 869 7824
intro 7825
gen 7826
mp 115 869 7827
intro 7828
dne 7829
mp 7529 869 7830
intro 7831
gen 7832
mp 130 869 7833
intro 7834
dne 7835
intro 7836
intro 7837
gen 7838
gen 7839
gen 7840
gen 7841
mp 157 7523 7842
intro 7843
+ 471 111
+ 7845 1
= 7846 132
imp 7847 83
all 7848
imp 7849 83
+ 728 126
+ 7851 1
= 7852 7845
imp 7853 83
all 7854
imp 7855 83
+ 7845 8
= 7857 132
spec 7854 8 869
+ 7851 18
= 7860 3488
= 7860 4113
= 7860 1
+ 5 4436
+ 1 7864
+ 4100 112
+ 4112 4087
= 1 7867
= 7867 1
+ 3846 3488
+ 7570 3839
= 7871 1
+ 1 4436
+ 5 7873
spec 32 4436 7469
+ 471 3488
+ 5 7876
+ 728 3839
+ 17 7878
= 7879 25
= 7878 1
+ 1 7845
+ 5 7851
= 7883 8
spec 3561 111 3562
refl 7882
law 7886
subst 7884 7845 4436 7885 7887
+ 2035 8
+ 5 3691
= 7889 7890
all 7891
spec 34 471 869
spec 7892 1 7893
spec 3445 111 7894
subst 7881 7882 7873 7888 7895
refl 7877
law 7897
subst 7880 7876 7873 7896 7898
+ 7570 1
+ 17 3443
= 7900 7901
spec 1405 471 1406
spec 7902 3488 7903
subst 7872 7877 7874 7899 7904
subst 7872 7874 7865 7875 7905
+ 3846 112
+ 7570 4087
= 7908 7900
refl 7907
law 7910
subst 7909 112 3488 7082 7911
+ 1 4087
= 7867 7913
refl 7866
law 7915
subst 7914 4100 3846 7697 7916
subst 7869 7907 7870 7912 7917
subst 7869 7870 7865 7906 7918
subst 7868 7866 7865 7919 7916
+ 4436 13
+ 4446 3926
= 7922 1
+ 1 3846
+ 111 7924
+ 5 7570
+ 126 7926
= 7927 1
+ 111 3846
+ 1 7929
+ 126 7570
+ 5 7931
= 7932 8
+ 126 25
= 7934 7476
spec 7092 5 7093
spec 7935 471 7936
refl 7930
law 7938
subst 7933 7929 7864 7937 7939
spec 7092 1 7093
spec 4489 3846 7941
subst 7928 7930 7865 7940 7942
+ 471 13
+ 111 7944
+ 728 3926
+ 126 7946
= 7947 127
= 7946 1
+ 1 4100
+ 5 4112
= 7951 8
refl 7950
law 7953
subst 7952 4100 3846 7697 7954
spec 3445 5 7894
subst 7949 7950 7924 7955 7956
refl 7945
law 7958
subst 7948 7944 7924 7957 7959
+ 4446 1
+ 126 3443
= 7961 7962
= 6009 7089
all 7964
spec 23 111 869
spec 7965 471 7966
spec 7963 13 7967
subst 7923 7945 7925 7960 7968
subst 7923 7925 7865 7943 7969
+ 4436 8
+ 4446 18
= 7972 7961
refl 7971
law 7974
subst 7973 8 13 5961 7975
+ 1 18
= 7860 7977
refl 7857
law 7979
subst 7978 7845 4436 7885 7980
subst 7863 7971 7921 7976 7981
subst 7863 7921 7865 7970 7982
subst 7863 7865 7866 7920 7983
subst 7862 112 17 7559 7984
subst 7861 4100 126 7549 7985
mp 7858 7859 7986
intro 7987
mp 7856 869 7988
intro 7989
gen 7990
mp 115 869 7991
intro 7992
dne 7993
mp 7850 869 7994
intro 7995
gen 7996
mp 130 869 7997
intro 7998
dne 7999
intro 8000
intro 8001
gen 8002
gen 8003
gen 8004
gen 8005
mp 144 7844 8006
intro 8007
= 4487 17
spec 4787 8 869
+ 471 18
= 8011 1
= 8011 13
= 1 4098
refl 4087
law 8015
subst 8014 4087 111 869 8016
refl 111
law 8018
subst 993 111 4087 8017 8019
+ 1 3839
+ 4098 5
= 1 8022
= 8022 1
+ 3976 5
= 8025 1
+ 5 3781
spec 32 126 7469
+ 17 4100
= 8029 25
spec 3433 1 3434
refl 4488
law 8032
subst 8030 127 3781 8031 8033
+ 17 3431
= 3977 8035
spec 1405 126 1406
spec 8036 1 8037
subst 8026 4488 8027 8034 8038
subst 8026 8027 8021 8028 8039
= 8022 13
spec 3433 5 3434
refl 4505
law 8043
subst 8041 4087 3839 8042 8044
subst 8024 7497 8021 8040 8045
subst 8023 4505 8021 8046 8044
+ 126 13
+ 471 3926
= 8049 1
+ 5 4098
= 8051 8
refl 7913
law 8053
subst 8052 4087 3839 8042 8054
spec 3446 1 3447
spec 7091 5 8056
subst 8050 7913 8021 8055 8057
= 8011 3431
refl 4487
law 8060
subst 8059 8 13 5961 8061
subst 8012 8048 8021 8058 8062
subst 8012 8021 4505 8047 8063
subst 8013 4087 111 8020 8064
subst 8012 112 17 7559 8065
mp 8009 8010 8066
intro 8067
mp 4789 869 8068
intro 8069
gen 8070
mp 115 869 8071
intro 8072
dne 8073
mp 4019 869 8074
intro 8075
gen 8076
mp 115 869 8077
intro 8078
dne 8079
intro 8080
intro 8081
gen 8082
gen 8083
gen 8084
mp 125 8008 8085
intro 8086
= 1340 1
spec 105 0 869
= 1342 1
subst 8090 5 1 869 1346
mp 8088 8089 8091
intro 8092
intro 8093
gen 8094
gen 8095
mp 110 8087 8096
intro 8097
= 1439 192
spec 99 51 869
= 1 6
subst 8101 192 215 6482 7263
subst 6470 215 192 8102 6466
mp 8099 8100 8103
intro 8104
gen 8105
mp 102 8098 8106
intro 8107
spec 94 1 869
mp 3 8109 5028
intro 8110
gen 8111
mp 97 8108 8112
intro 8113
= 2551 1
spec 89 0 869
mp 8115 8116 6474
intro 8117
gen 8118
mp 92 8114 8119
intro 8120
* 1 0
= 8122 0
spec 84 0 869
mul0 1
law 8125
mp 8123 8124 8126
intro 8127
gen 8128
mp 87 8121 8129
intro 8130
* 596 5
= 8132 1
* 1 18
* 5 596
= 8135 1
+ 1461 64
+ 7536 7576
= 8138 1
+ 70 64
+ 147 7576
= 8141 4663
spec 66 1 869
spec 65 5 8143
refl 8140
law 8145
subst 8142 64 59 8144 8146
+ 1 7576
= 8138 8148
spec 65 17 8143
refl 8137
law 8151
subst 8149 1461 70 8150 8152
subst 8139 8140 77 8147 8153
* 5 112
+ 7536 59
= 8155 8156
spec 74 1 869
spec 73 17 8158
spec 8157 5 8159
subst 8136 8137 77 8154 8160
* 596 1
* 1 596
= 8162 8163
spec 66 18 869
spec 8164 1 8165
subst 8133 8134 77 8161 8166
gen 8167
gen 8168
gen 8169
mp 81 8131 8170
intro 8171
* 17 7286
* 17 192
+ 69 8174
= 8173 8175
imp 72 8176
all 8177
* 5 2551
+ 59 2541
= 8179 8180
ind 72
* 17 1340
= 8183 1
= 69 1
+ 59 0
+ 69 0
= 8187 250
= 1 2545
refl 2541
law 8190
subst 8189 2541 0 2554 8191
refl 8186
law 8193
subst 8188 0 2541 8192 8194
= 1 8187
add0 59
law 8197
subst 8196 8186 59 8198 8194
subst 8185 8186 8180 8195 8199
= 8183 70
refl 8179
law 8202
subst 8201 2551 1 6474 8203
subst 8184 59 8180 8200 8204
mp 8181 8182 8205
* 111 7300
= 8207 1
* 17 9
s 18
* 111 8210
= 8211 1
+ 68 17
* 111 18
+ 8214 111
= 8215 1
+ 71 17
+ 275 147
+ 8218 111
= 8219 1
+ 70 17
+ 69 8221
+ 147 111
+ 275 8223
= 8224 276
* 111 6
= 1 8226
mulS 17 1
law 8228
refl 8174
law 8230
subst 8227 8174 8221 8229 8231
refl 8222
law 8233
subst 8225 8221 8174 8232 8234
+ 8218 1
+ 275 4663
= 8236 8237
+ 5074 1
+ 497 8
= 8239 8240
all 8241
spec 23 69 869
spec 8242 70 8243
spec 8238 17 8244
subst 8220 8222 8175 8235 8245
= 8215 3488
refl 8213
law 8248
subst 8247 68 71 869 8249
subst 8216 8217 8175 8246 8250
mulS 17 8
law 8252
subst 8212 8213 8175 8251 8253
= 8207 309
addS 5 1
law 8256
refl 8173
law 8258
subst 8255 7286 9 8257 8259
subst 8208 8209 8175 8254 8260
intro 8261
gen 8262
mp 8178 8206 8263
gen 8264
gen 8265
mp 75 8172 8266
intro 8267
* 5 192
* 192 5
= 8269 8270
imp 65 8271
all 8272
= 8122 48
ind 65
= 2541 1
= 1 675
refl 48
law 8278
subst 8277 48 0 3274 8279
subst 8276 0 48 8280 8126
mp 8274 8275 8281
* 17 6
= 8283 1
+ 59 5
+ 69 17
= 8286 1
+ 64 5
* 6 17
= 1 8289
spec 62 1 869
spec 61 5 8291
refl 8270
law 8293
subst 8290 8270 8288 8292 8294
= 8286 42
refl 8285
law 8297
subst 8296 59 64 869 8298
subst 8287 8288 8270 8295 8299
mulS 5 1
law 8301
subst 8284 8285 8270 8300 8302
intro 8303
gen 8304
mp 8273 8282 8305
gen 8306
mp 67 8268 8307
intro 8308
* 6 192
+ 8269 192
= 8310 8311
imp 61 8312
all 8313
+ 8122 0
= 6848 8315
ind 61
= 6852 1
= 1 2542
add0 8122
law 8320
refl 8315
law 8322
subst 8319 8315 8122 8321 8323
= 1 2541
refl 8122
law 8326
subst 8325 8122 0 8126 8327
subst 1758 8122 8315 8324 8328
subst 8318 0 8315 8329 6856
mp 8316 8317 8330
* 167 6
= 8332 1
+ 5245 167
= 8334 1
+ 60 6
+ 69 5
+ 8337 167
= 8338 1
+ 60 5
s 8340
+ 8337 17
s 8342
= 8343 1
+ 8285 1
s 8345
+ 8286 5
s 8347
= 8348 1
+ 8285 192
+ 8286 6
= 8351 7288
= 1 8283
refl 8269
law 8354
subst 8353 8269 8285 8302 8355
refl 8350
law 8357
subst 8352 8285 8269 8356 8358
= 1 8351
addS 8285 1
law 8361
subst 8360 8350 8346 8362 8358
subst 8349 8350 8311 8359 8363
= 8343 192
+ 8337 1
+ 250 5
= 8366 8367
+ 5026 1
+ 276 5
= 8369 8370
all 8371
spec 29 59 869
spec 8372 1 8373
spec 8368 5 8374
refl 8341
law 8376
subst 8365 8340 8345 8375 8377
subst 8344 8346 8311 8364 8378
addS 60 5
law 8380
subst 8339 8341 8311 8379 8381
= 8334 7292
subst 8383 58 60 869 6983
subst 8335 8336 8311 8382 8384
mulS 6 1
law 8386
subst 8333 6981 8311 8385 8387
intro 8388
gen 8389
mp 8314 8331 8390
gen 8391
mp 63 8309 8392
intro 8393
* 51 192
= 8395 192
imp 56 8396
all 8397
* 51 0
= 8399 0
ind 56
mul0 51
law 8402
mp 8400 8401 8403
* 51 6
= 8405 1
+ 55 51
+ 1278 51
= 8408 1
+ 55 0
s 8410
+ 1278 0
s 8412
= 8413 1
s 55
s 1278
= 8416 192
refl 8415
law 8418
subst 8417 55 1 869 8419
= 8413 192
add0 55
law 8422
refl 8411
law 8424
subst 8421 8410 55 8423 8425
subst 8414 8415 192 8420 8426
addS 55 0
law 8428
subst 8409 8411 192 8427 8429
mulS 51 1
law 8431
subst 8406 8407 192 8430 8432
intro 8433
gen 8434
mp 8398 8404 8435
mp 57 8394 8436
intro 8437
= 4755 1
+ 8122 1
+ 2541 5
= 8441 1
= 8441 13
refl 8440
law 8444
subst 8443 8122 0 8126 8445
subst 8442 2 1 5028 8446
mulS 1 0
law 8448
subst 8439 8440 1 8447 8449
gen 8450
mp 54 8438 8451
intro 8452
* 0 192
= 8454 0
imp 49 8455
all 8456
* 0 0
= 8458 0
ind 49
mul0 0
law 8461
mp 8459 8460 8462
* 0 6
= 8464 1
+ 48 0
+ 675 0
= 8467 1
add0 48
law 8469
subst 8468 48 0 869 8470
mulS 0 1
law 8472
subst 8465 8466 0 8471 8473
intro 8474
gen 8475
mp 8457 8463 8476
mp 50 8453 8477
intro 8478
= 112 25
imp 8480 2582
= 127 8
imp 8482 2661
all 8483
spec 40 17 869
spec 8484 5 8485
spec 8481 1 8486
= 623 1
spec 14 5 6465
subst 8488 13 8 8489 869
subst 4198 42 8 8490 3491
mp 36 8487 8491
intro 8492
gen 8493
gen 8494
gen 8495
mp 47 8479 8496
intro 8497
+ 17 192
= 8499 7286
imp 8500 37
imp 38 8501
all 8502
= 1340 2551
imp 8504 103
ind 38
subst 8090 2551 1 6474 869
subst 513 1340 1 8507 4312
intro 8508
mp 8505 8506 8509
= 7352 9
inj 25 8
law 8512
+ 111 6
= 8514 1
subst 8515 7286 9 8257 869
= 1 8514
addS 17 1
law 8518
refl 8499
law 8520
subst 8517 8499 7352 8519 8521
subst 7355 8499 9 8516 8522
mp 8511 8513 8523
mp 36 869 8524
intro 8525
intro 8526
gen 8527
mp 8503 8510 8528
gen 8529
gen 8530
mp 41 8498 8531
intro 8532
+ 111 18
= 8534 1
+ 596 5
= 8536 1
+ 3926 1
+ 17 112
= 613 8539
spec 1405 17 1406
spec 8540 1 8541
= 8536 13
refl 19
law 8544
subst 8543 18 3926 3936 8545
subst 8537 8538 31 8542 8546
= 1 8536
+ 596 1
+ 111 25
= 8549 8550
spec 4507 5 4508
spec 8551 1 8552
subst 8548 19 20 8553 8545
subst 8535 19 31 8547 8554
gen 8555
gen 8556
gen 8557
mp 35 8533 8558
intro 8559
+ 17 13
+ 134 17
= 1 8562
spec 4507 1 4508
spec 1404 5 8564
refl 26
law 8566
subst 8563 26 8561 8565 8567
= 8534 112
refl 20
law 8570
subst 8569 8 13 5961 8571
subst 8535 8561 26 8568 8572
subst 8537 20 26 8573 8553
gen 8574
gen 8575
gen 8576
mp 30 8560 8577
intro 8578
+ 18 192
+ 17 7286
= 8580 8581
imp 21 8582
all 8583
+ 8 0
+ 5 2551
= 8585 8586
ind 21
+ 18 0
= 8589 1
= 18 25
= 1 1340
refl 2551
law 8593
subst 8592 2551 1 6474 8594
subst 8591 1 2551 8595 4314
add0 8
law 8597
subst 8590 8 8586 8596 8598
mp 8587 8588 8599
+ 596 6
= 8601 1
s 19
s 8536
= 8604 1
s 20
s 8534
= 8607 1
+ 17 9
+ 111 8210
= 8610 112
= 1 7300
subst 8612 7286 9 8257 7329
refl 8609
law 8614
subst 8611 9 7286 8613 8615
= 1 8610
addS 17 8
law 8618
subst 8617 8609 8606 8619 8615
subst 8608 8609 8581 8616 8620
= 8604 192
refl 8603
law 8623
subst 8622 19 20 869 8624
subst 8605 8606 8581 8621 8625
addS 18 1
law 8627
subst 8602 8603 8581 8626 8628
intro 8629
gen 8630
mp 8584 8600 8631
gen 8632
gen 8633
mp 24 8579 8634
intro 8635
+ 192 5
= 7286 8637
imp 14 8638
all 8639
= 2551 2
ind 14
= 1 5999
refl 2
law 8644
subst 8643 2 1 5028 8645
subst 8088 1 2 8646 6474
mp 8641 8642 8647
= 8210 1
s 13
+ 6 17
= 1 8651
spec 11 1 869
spec 10 5 8653
refl 8637
law 8655
subst 8652 8637 8650 8654 8656
= 8210 192
refl 9
law 8659
subst 8658 8 13 869 8660
subst 8649 8650 8637 8657 8661
subst 7301 9 8637 8662 8257
intro 8663
gen 8664
mp 8640 8648 8665
gen 8666
mp 16 8636 8667
intro 8668
+ 6 192
s 7286
= 8670 8671
imp 10 8672
all 8673
+ 192 0
= 8675 6471
ind 10
+ 6 0
= 8678 1
subst 7241 1 2551 8595 7263
add0 192
law 8681
subst 8679 192 6471 8680 8682
mp 8676 8677 8683
+ 167 6
= 8685 1
s 7
s 7302
= 8688 1
s 9
s 8210
= 8691 192
refl 8690
law 8693
subst 8692 9 7286 8613 8694
= 8688 192
refl 8687
law 8697
subst 8696 7 9 869 8698
subst 8689 8690 8671 8695 8699
addS 6 1
law 8701
subst 8686 8687 8671 8700 8702
intro 8703
gen 8704
mp 8674 8684 8705
gen 8706
mp 12 8669 8707
intro 8708
+ 0 192
= 8710 192
imp 3 8711
all 8712
= 2548 0
ind 3
mp 8714 8715 2550
+ 0 6
= 8717 1
s 2
s 5999
= 8720 192
refl 8719
law 8722
subst 8721 2 1 869 8723
addS 0 1
law 8725
subst 8718 8719 192 8724 8726
intro 8727
gen 8728
mp 8713 8716 8729
mp 4 8709 8730"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False))) :=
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
