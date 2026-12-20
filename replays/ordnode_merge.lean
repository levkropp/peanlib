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
s 2
v n3
* 3 4
s 5
v n0
+ 6 7
v n2
v n1
+ 9 10
+ 11 1
= 8 12
bot
imp 13 14
all 15
imp 16 14
+ 9 7
* 3 10
= 18 19
imp 20 14
all 21
imp 22 14
+ 4 9
* 2 24
+ 25 7
s 3
s 27
s 28
s 29
s 30
s 31
* 32 10
+ 33 28
= 26 34
imp 35 14
all 36
imp 37 14
imp 23 38
imp 17 39
all 40
all 41
all 42"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
imp 196 95
imp 208 188
all 209
all 210
= 113 8
= 20 0
+ 113 20
= 214 11
imp 213 215
imp 212 216
all 217
all 218
all 219
all 220
+ 57 0
= 177 222
all 223
* 1 20
+ 225 0
= 8 226
imp 105 227
all 228
all 229
all 230
* 113 20
= 232 65
imp 213 233
imp 212 234
all 235
all 236
all 237
all 238
v n6
v n5
+ 240 241
= 242 20
+ 128 113
= 244 8
* 240 0
+ 246 128
* 241 0
+ 248 113
+ 247 249
+ 76 8
= 250 251
imp 245 252
imp 243 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
* 241 128
= 262 20
* 241 113
= 264 8
* 128 0
+ 266 113
* 241 267
= 268 251
imp 265 269
imp 263 270
all 271
all 272
all 273
all 274
all 275
all 276
s 57
s 278
s 279
s 280
s 281
s 282
s 283
s 284
* 285 8
+ 286 281
s 287
+ 288 0
* 278 214
= 289 290
imp 291 95
all 292
imp 293 95
imp 294 95
* 285 20
+ 296 281
s 297
+ 298 0
= 299 8
imp 300 95
all 301
imp 302 95
imp 303 95
= 11 297
imp 305 95
all 306
imp 307 95
imp 304 308
* 278 21
* 285 0
+ 311 281
hyp
spec 210 312 313
spec 309 310 314
+ 21 57
* 316 282
* 279 8
s 285
s 319
s 320
s 321
s 322
s 323
s 324
s 325
s 326
s 327
s 328
s 329
s 330
s 331
s 332
s 333
* 318 334
+ 317 335
* 290 285
+ 336 337
s 338
+ 339 0
= 340 338
imp 341 95
all 342
imp 343 95
+ 11 57
* 345 282
* 279 0
* 347 334
+ 346 348
* 310 285
+ 349 350
spec 173 351 313
* 279 113
s 353
* 354 282
* 20 334
+ 355 356
* 288 285
+ 357 358
+ 359 0
= 360 338
imp 361 95
all 362
imp 363 95
= 340 359
imp 365 95
all 366
imp 367 95
+ 214 57
* 369 282
* 279 20
* 371 334
+ 370 372
* 278 244
* 374 285
+ 373 375
s 376
+ 377 0
* 279 128
s 379
* 380 282
* 113 334
+ 381 382
* 298 285
+ 383 384
= 378 385
imp 386 95
all 387
imp 388 95
+ 385 0
= 390 8
imp 391 95
all 392
imp 393 95
= 378 8
imp 395 95
all 396
imp 397 95
imp 394 398
imp 389 399
+ 244 57
* 401 282
* 353 334
+ 402 403
+ 241 128
* 278 405
* 406 285
+ 404 407
s 408
+ 409 0
= 410 20
imp 411 95
all 412
imp 413 95
= 410 8
imp 415 95
all 416
imp 417 95
imp 109 418
imp 414 419
all 420
s 371
* 422 282
* 8 334
+ 423 424
s 312
* 426 285
+ 425 427
s 351
spec 126 429 313
spec 421 428 430
spec 400 351 431
s 334
s 433
s 434
s 435
s 436
s 437
s 438
s 439
s 440
s 441
s 442
s 443
s 444
s 445
s 446
s 447
s 448
s 449
s 450
s 451
s 452
s 453
s 454
s 455
s 456
s 457
s 458
s 459
+ 460 8
+ 429 461
= 462 428
spec 366 461 313
+ 460 20
+ 339 465
= 466 0
s 460
s 468
s 469
s 470
s 471
s 472
s 473
s 474
s 475
s 476
s 477
s 478
s 479
s 480
s 481
s 482
s 483
s 484
s 485
s 486
s 487
s 488
s 489
s 490
s 491
s 492
s 493
s 494
* 495 0
* 334 8
* 327 20
+ 498 474
+ 497 499
+ 496 500
= 0 359
= 359 0
+ 498 282
+ 497 504
+ 54 505
* 1 8
+ 225 468
+ 507 508
+ 496 509
+ 506 510
+ 505 509
= 512 500
+ 1 495
= 514 495
* 334 20
* 327 113
+ 517 282
+ 516 518
* 1 113
+ 520 468
+ 225 521
+ 519 522
+ 517 474
+ 516 524
= 523 525
+ 54 519
+ 496 522
+ 527 528
+ 496 525
= 529 530
imp 526 531
imp 515 532
* 334 113
* 327 128
+ 535 282
+ 534 536
* 1 128
+ 538 468
+ 520 539
+ 537 540
= 541 8
+ 54 537
+ 496 540
+ 543 544
+ 496 8
= 545 546
imp 542 547
imp 515 548
all 549
= 514 20
* 334 128
* 327 241
+ 553 282
+ 552 554
* 1 241
+ 556 468
+ 538 557
+ 555 558
= 559 8
+ 54 555
+ 496 558
+ 561 562
= 563 251
imp 560 564
imp 551 565
all 566
all 567
* 334 241
* 327 240
+ 570 282
+ 569 571
+ 572 113
= 573 8
+ 54 572
+ 496 113
+ 575 576
= 577 251
imp 574 578
imp 551 579
all 580
all 581
all 582
+ 54 128
+ 584 576
= 585 251
imp 245 586
imp 551 587
all 588
all 589
all 590
all 591
+ 1 241
= 593 20
+ 584 249
= 595 251
imp 245 596
imp 594 597
all 598
all 599
all 600
all 601
all 602
spec 260 1 313
spec 603 495 604
spec 592 505 605
spec 583 509 606
spec 568 495 607
spec 550 500 608
spec 533 0 609
spec 6 495 313
mp 515 610 611
+ 504 508
= 613 499
+ 334 1
= 615 334
+ 518 521
= 617 524
* 334 0
+ 619 518
+ 54 521
+ 620 621
+ 619 524
= 622 623
imp 618 624
imp 616 625
+ 536 539
= 627 8
+ 619 536
+ 54 539
+ 629 630
+ 619 8
= 631 632
imp 628 633
imp 616 634
all 635
= 615 20
+ 554 557
= 638 8
+ 619 554
+ 54 557
+ 640 641
= 642 251
imp 639 643
imp 637 644
all 645
all 646
+ 571 113
= 648 8
+ 619 571
+ 54 113
+ 650 651
= 652 251
imp 649 653
imp 637 654
all 655
all 656
all 657
+ 619 128
+ 659 651
= 660 251
imp 245 661
imp 637 662
all 663
all 664
all 665
all 666
+ 334 241
= 668 20
+ 659 249
= 670 251
imp 245 671
imp 669 672
all 673
all 674
all 675
all 676
all 677
spec 260 334 313
spec 678 1 679
spec 667 504 680
spec 658 508 681
spec 647 334 682
spec 636 499 683
spec 626 8 684
spec 3 334 313
mp 616 685 686
+ 282 468
= 688 474
+ 327 1
= 690 327
* 327 0
+ 692 282
+ 54 468
+ 693 694
+ 692 474
= 695 696
imp 689 697
imp 691 698
= 688 8
+ 692 8
= 695 701
imp 700 702
imp 691 703
all 704
= 690 20
= 695 251
imp 700 707
imp 706 708
all 709
all 710
+ 282 113
= 712 8
+ 693 651
= 714 251
imp 713 715
imp 706 716
all 717
all 718
all 719
+ 692 128
+ 721 651
= 722 251
imp 245 723
imp 706 724
all 725
all 726
all 727
all 728
+ 327 241
= 730 20
+ 721 249
= 732 251
imp 245 733
imp 731 734
all 735
all 736
all 737
all 738
all 739
spec 260 327 313
spec 740 1 741
spec 729 282 742
spec 720 468 743
spec 711 327 744
spec 705 474 745
spec 699 20 746
spec 3 327 313
mp 691 747 748
= 688 0
+ 468 282
= 751 0
+ 468 281
s 753
= 754 177
= 753 0
+ 468 280
s 757
= 758 177
= 757 0
+ 468 279
s 761
= 762 177
= 761 0
+ 468 278
s 765
= 766 177
= 765 0
+ 468 57
s 769
= 770 177
= 769 0
+ 468 1
s 773
= 774 177
spec 3 468 313
refl 774
law 777
subst 775 773 468 776 778
addS 468 1
law 780
subst 772 774 469 779 781
refl 770
law 783
subst 771 769 469 782 784
addS 468 57
law 786
subst 768 770 470 785 787
refl 766
law 789
subst 767 765 470 788 790
addS 468 278
law 792
subst 764 766 471 791 793
refl 762
law 795
subst 763 761 471 794 796
addS 468 279
law 798
subst 760 762 472 797 799
refl 758
law 801
subst 759 757 472 800 802
addS 468 280
law 804
subst 756 758 473 803 805
refl 754
law 807
subst 755 753 473 806 808
addS 468 281
law 810
subst 752 754 474 809 811
+ 282 0
+ 0 282
= 813 814
spec 18 282 313
spec 815 468 816
subst 750 751 474 812 817
mp 689 749 818
mp 614 687 819
mp 513 612 820
= 427 510
= 425 506
+ 507 519
= 357 824
= 358 0
+ 824 0
= 359 827
imp 826 828
imp 825 829
= 383 8
= 384 0
= 385 11
imp 832 833
imp 831 834
all 835
* 279 241
s 837
* 838 282
* 128 334
+ 839 840
= 841 8
+ 841 20
= 843 11
imp 213 844
imp 842 845
all 846
all 847
spec 220 425 313
spec 848 427 849
spec 836 506 850
spec 830 510 851
= 357 0
+ 507 504
+ 54 854
+ 225 1
+ 497 856
+ 54 857
+ 855 858
+ 854 857
= 860 505
+ 1 1
= 862 1
+ 225 518
+ 520 1
+ 516 865
+ 864 866
= 867 519
+ 54 864
+ 54 866
+ 869 870
= 871 527
imp 868 872
imp 863 873
+ 520 536
+ 538 1
+ 534 876
+ 875 877
= 878 8
+ 54 875
+ 54 877
+ 880 881
+ 54 8
= 882 883
imp 879 884
imp 863 885
all 886
= 862 20
+ 538 554
+ 556 1
+ 552 890
+ 889 891
= 892 8
+ 54 889
+ 54 891
+ 894 895
= 896 251
imp 893 897
imp 888 898
all 899
all 900
+ 556 571
+ 902 113
= 903 8
+ 54 902
+ 905 651
= 906 251
imp 904 907
imp 888 908
all 909
all 910
all 911
+ 584 651
= 913 251
imp 245 914
imp 888 915
all 916
all 917
all 918
all 919
spec 603 1 604
spec 920 854 921
spec 912 857 922
spec 901 1 923
spec 887 505 924
spec 874 0 925
spec 3 1 313
mp 863 926 927
+ 504 856
= 929 504
+ 1 334
= 931 334
+ 518 865
= 933 518
+ 54 518
+ 619 865
+ 935 936
= 937 620
imp 934 938
imp 932 939
+ 536 876
= 941 8
+ 54 536
+ 619 876
+ 943 944
= 945 632
imp 942 946
imp 932 947
all 948
= 931 20
+ 554 890
= 951 8
+ 54 554
+ 619 890
+ 953 954
= 955 251
imp 952 956
imp 950 957
all 958
all 959
+ 54 571
+ 619 113
+ 961 962
= 963 251
imp 649 964
imp 950 965
all 966
all 967
all 968
+ 584 962
= 970 251
imp 245 971
imp 950 972
all 973
all 974
all 975
all 976
spec 603 334 604
spec 977 504 978
spec 969 856 979
spec 960 334 980
spec 949 504 981
spec 940 8 982
spec 6 334 313
mp 932 983 984
+ 282 1
= 986 282
+ 54 1
+ 693 988
= 989 693
imp 987 990
imp 691 991
= 986 8
= 989 701
imp 993 994
imp 691 995
all 996
= 989 251
imp 993 998
imp 706 999
all 1000
all 1001
spec 720 1 743
spec 1002 327 1003
spec 997 282 1004
spec 992 20 1005
mp 691 1006 748
spec 3 282 313
mp 987 1007 1008
mp 930 985 1009
mp 861 928 1010
= 424 858
= 423 855
+ 507 864
= 355 1014
= 356 0
+ 1014 0
= 357 1017
imp 1016 1018
imp 1015 1019
= 381 8
= 382 0
= 383 11
imp 1022 1023
imp 1021 1024
all 1025
= 839 8
+ 839 20
= 1028 11
imp 213 1029
imp 1027 1030
all 1031
all 1032
spec 220 423 313
spec 1033 424 1034
spec 1026 855 1035
spec 1020 858 1036
= 355 0
* 282 422
* 282 354
= 1040 0
+ 371 57
+ 507 1042
+ 54 1043
* 282 1044
* 282 1043
= 1046 854
* 282 1
= 1048 1
+ 353 57
+ 225 1050
* 282 1051
= 1052 864
+ 54 1051
* 282 1054
= 1055 869
imp 1053 1056
imp 1049 1057
+ 379 57
+ 520 1059
* 282 1060
= 1061 8
+ 54 1060
* 282 1063
= 1064 883
imp 1062 1065
imp 1049 1066
all 1067
= 1048 20
+ 837 57
+ 538 1070
* 282 1071
= 1072 8
+ 54 1071
* 282 1074
= 1075 251
imp 1073 1076
imp 1069 1077
all 1078
all 1079
* 282 113
= 1081 8
* 282 651
= 1083 251
imp 1082 1084
imp 1069 1085
all 1086
all 1087
all 1088
* 282 128
= 1090 20
* 282 267
= 1092 251
imp 1082 1093
imp 1091 1094
all 1095
all 1096
all 1097
all 1098
spec 276 282 313
spec 1099 1 1100
spec 1089 1043 1101
spec 1080 1 1102
spec 1068 854 1103
spec 1058 0 1104
spec 52 282 313
mp 1049 1105 1106
* 282 1042
= 1108 504
* 282 1050
= 1110 518
+ 54 1050
* 282 1112
= 1113 935
imp 1111 1114
imp 1049 1115
* 282 1059
= 1117 8
+ 54 1059
* 282 1119
= 1120 883
imp 1118 1121
imp 1049 1122
all 1123
* 282 1070
= 1125 8
+ 54 1070
* 282 1127
= 1128 251
imp 1126 1129
imp 1069 1130
all 1131
all 1132
spec 1089 1042 1101
spec 1133 1 1134
spec 1124 504 1135
spec 1116 8 1136
mp 1049 1137 1106
* 282 57
= 1139 282
* 282 279
= 1141 327
+ 347 57
* 282 1143
= 1144 693
imp 1140 1145
imp 1142 1146
= 1139 8
= 1144 701
imp 1148 1149
imp 1142 1150
all 1151
= 1141 20
= 1144 251
imp 1148 1154
imp 1153 1155
all 1156
all 1157
+ 347 113
* 282 1159
= 1160 251
imp 1082 1161
imp 1153 1162
all 1163
all 1164
all 1165
spec 1099 279 1100
spec 1166 57 1167
spec 1158 327 1168
spec 1152 282 1169
spec 1147 20 1170
= 1141 0
* 282 278
+ 1173 282
= 1174 0
+ 321 282
= 1176 0
+ 321 281
s 1178
= 1179 177
= 1178 0
+ 321 280
s 1182
= 1183 177
= 1182 0
+ 321 279
s 1186
= 1187 177
= 1186 0
+ 321 278
s 1190
= 1191 177
= 1190 0
+ 321 57
s 1194
= 1195 177
= 1194 0
+ 321 1
s 1198
= 1199 177
spec 3 321 313
refl 1199
law 1202
subst 1200 1198 321 1201 1203
addS 321 1
law 1205
subst 1197 1199 322 1204 1206
refl 1195
law 1208
subst 1196 1194 322 1207 1209
addS 321 57
law 1211
subst 1193 1195 323 1210 1212
refl 1191
law 1214
subst 1192 1190 323 1213 1215
addS 321 278
law 1217
subst 1189 1191 324 1216 1218
refl 1187
law 1220
subst 1188 1186 324 1219 1221
addS 321 279
law 1223
subst 1185 1187 325 1222 1224
refl 1183
law 1226
subst 1184 1182 325 1225 1227
addS 321 280
law 1229
subst 1181 1183 326 1228 1230
refl 1179
law 1232
subst 1180 1178 326 1231 1233
addS 321 281
law 1235
subst 1177 1179 327 1234 1236
= 282 282
= 1173 321
= 282 0
+ 321 0
= 1174 1241
imp 1240 1242
imp 1239 1243
= 1173 8
= 1174 11
imp 1240 1246
imp 1245 1247
all 1248
+ 1173 20
= 1250 11
imp 213 1251
imp 1245 1252
all 1253
all 1254
spec 220 1173 313
spec 1255 282 1256
spec 1249 321 1257
spec 1244 282 1258
= 1173 0
+ 1139 282
= 1261 0
+ 282 282
= 1263 0
+ 282 281
s 1265
= 1266 177
= 1265 0
+ 282 280
s 1269
= 1270 177
= 1269 0
+ 282 279
s 1273
= 1274 177
= 1273 0
+ 282 278
s 1277
= 1278 177
= 1277 0
+ 282 57
s 1281
= 1282 177
= 1281 0
s 986
= 1285 177
refl 1285
law 1287
subst 1286 986 282 1008 1288
addS 282 1
law 1290
subst 1284 1285 283 1289 1291
refl 1282
law 1293
subst 1283 1281 283 1292 1294
addS 282 57
law 1296
subst 1280 1282 284 1295 1297
refl 1278
law 1299
subst 1279 1277 284 1298 1300
addS 282 278
law 1302
subst 1276 1278 285 1301 1303
refl 1274
law 1305
subst 1275 1273 285 1304 1306
addS 282 279
law 1308
subst 1272 1274 319 1307 1309
refl 1270
law 1311
subst 1271 1269 319 1310 1312
addS 282 280
law 1314
subst 1268 1270 320 1313 1315
refl 1266
law 1317
subst 1267 1265 320 1316 1318
addS 282 281
law 1320
subst 1264 1266 321 1319 1321
= 1261 813
imp 1240 1323
imp 1140 1324
= 1261 11
imp 1240 1326
imp 1148 1327
all 1328
+ 1139 20
= 1330 11
imp 213 1331
imp 1148 1332
all 1333
all 1334
spec 220 1139 313
spec 1335 282 1336
spec 1329 282 1337
spec 1325 282 1338
spec 59 282 313
mp 1140 1339 1340
refl 282
law 1342
mp 1238 1341 1343
subst 1262 1263 321 1322 1344
mulS 282 57
law 1346
subst 1260 1261 321 1345 1347
mp 1239 1259 1348
mp 1238 1349 1343
subst 1175 1176 327 1237 1350
mulS 282 278
law 1352
subst 1172 1174 327 1351 1353
mp 1142 1171 1354
mp 1140 1355 1340
mp 1109 1138 1356
mp 1047 1107 1357
= 422 1044
= 354 0
* 282 0
= 1040 1361
imp 1360 1362
imp 1238 1363
= 282 8
= 380 0
* 282 380
= 1367 65
imp 1366 1368
imp 1365 1369
all 1370
* 282 20
= 1372 65
imp 213 1373
imp 1365 1374
all 1375
all 1376
spec 238 282 313
spec 1377 422 1378
spec 1371 282 1379
spec 1364 1044 1380
mp 1238 1381 1343
+ 57 371
+ 57 353
= 1384 0
+ 225 57
+ 507 1386
+ 54 1387
+ 371 1
+ 507 1389
+ 54 1390
+ 1388 1391
+ 1387 1390
= 1393 1043
+ 520 57
+ 225 1395
+ 353 1
+ 225 1397
+ 1396 1398
= 1399 1051
+ 54 1396
+ 54 1398
+ 1401 1402
= 1403 1054
imp 1400 1404
imp 863 1405
+ 538 57
+ 520 1407
+ 379 1
+ 520 1409
+ 1408 1410
= 1411 8
+ 54 1408
+ 54 1410
+ 1413 1414
= 1415 883
imp 1412 1416
imp 863 1417
all 1418
+ 556 57
+ 538 1420
+ 837 1
+ 538 1422
+ 1421 1423
= 1424 8
+ 54 1421
+ 54 1423
+ 1426 1427
= 1428 251
imp 1425 1429
imp 888 1430
all 1431
all 1432
* 1 240
+ 1434 57
+ 556 1435
+ 1436 113
= 1437 8
+ 54 1436
+ 1439 651
= 1440 251
imp 1438 1441
imp 888 1442
all 1443
all 1444
all 1445
spec 920 1387 921
spec 1446 1390 1447
spec 1433 1 1448
spec 1419 1043 1449
spec 1406 0 1450
mp 863 1451 927
+ 1386 1389
= 1453 1042
+ 1395 1397
= 1455 1050
+ 54 1395
+ 54 1397
+ 1457 1458
= 1459 1112
imp 1456 1460
imp 863 1461
+ 1407 1409
= 1463 8
+ 54 1407
+ 54 1409
+ 1465 1466
= 1467 883
imp 1464 1468
imp 863 1469
all 1470
+ 1420 1422
= 1472 8
+ 54 1420
+ 54 1422
+ 1474 1475
= 1476 251
imp 1473 1477
imp 888 1478
all 1479
all 1480
+ 1435 113
= 1482 8
+ 54 1435
+ 1484 651
= 1485 251
imp 1483 1486
imp 888 1487
all 1488
all 1489
all 1490
spec 920 1386 921
spec 1491 1389 1492
spec 1481 1 1493
spec 1471 1042 1494
spec 1462 8 1495
mp 863 1496 927
+ 57 1
= 1498 57
+ 1 279
= 1500 279
+ 54 57
+ 347 1
+ 1502 1503
= 1504 1143
imp 1499 1505
imp 1501 1506
= 1498 8
+ 347 8
= 1504 1509
imp 1508 1510
imp 1501 1511
all 1512
= 1500 20
= 1504 251
imp 1508 1515
imp 1514 1516
all 1517
all 1518
+ 57 113
= 1520 8
+ 1502 1159
= 1522 251
imp 1521 1523
imp 1514 1524
all 1525
all 1526
all 1527
+ 584 1159
= 1529 251
imp 245 1530
imp 1514 1531
all 1532
all 1533
all 1534
all 1535
spec 603 279 604
spec 1536 57 1537
spec 1528 1 1538
spec 1519 279 1539
spec 1513 57 1540
spec 1507 20 1541
spec 6 279 313
mp 1501 1542 1543
spec 3 57 313
mp 1499 1544 1545
mp 1454 1497 1546
mp 1394 1452 1547
= 371 1391
= 57 1388
+ 507 1396
= 57 1551
= 353 0
+ 1551 0
= 1384 1554
imp 1553 1555
imp 1552 1556
= 57 8
= 379 0
+ 57 379
= 1560 11
imp 1559 1561
imp 1558 1562
all 1563
+ 57 20
= 1565 11
imp 213 1566
imp 1558 1567
all 1568
all 1569
spec 220 57 313
spec 1570 371 1571
spec 1564 1388 1572
spec 1557 1391 1573
= 57 1387
= 57 0
+ 507 0
= 57 1577
imp 1576 1578
spec 230 0 313
spec 229 57 1580
spec 1579 1387 1581
= 57 1386
= 57 226
imp 1576 1584
+ 520 0
= 8 1586
imp 105 1587
all 1588
spec 230 8 313
spec 1589 57 1590
spec 1585 1386 1591
= 57 57
= 57 1586
imp 1576 1594
+ 538 0
= 8 1596
imp 105 1597
all 1598
spec 230 20 313
spec 1599 57 1600
spec 1595 57 1601
refl 57
law 1603
mp 1593 1602 1604
mp 1583 1592 1605
mp 1575 1582 1606
mp 1550 1574 1607
* 57 20
+ 1609 1
+ 507 1610
+ 54 1611
* 279 1612
* 279 1611
= 1614 1390
* 279 1
= 1616 1
* 57 113
+ 1618 1
+ 225 1619
* 279 1620
= 1621 1398
+ 54 1620
* 279 1623
= 1624 1402
imp 1622 1625
imp 1617 1626
* 57 128
+ 1628 1
+ 520 1629
* 279 1630
= 1631 8
+ 54 1630
* 279 1633
= 1634 883
imp 1632 1635
imp 1617 1636
all 1637
= 1616 20
* 57 241
+ 1640 1
+ 538 1641
* 279 1642
= 1643 8
+ 54 1642
* 279 1645
= 1646 251
imp 1644 1647
imp 1639 1648
all 1649
all 1650
= 353 8
* 279 651
= 1653 251
imp 1652 1654
imp 1639 1655
all 1656
all 1657
all 1658
= 379 20
* 279 267
= 1661 251
imp 1652 1662
imp 1660 1663
all 1664
all 1665
all 1666
all 1667
spec 276 279 313
spec 1668 1 1669
spec 1659 1611 1670
spec 1651 1 1671
spec 1638 1390 1672
spec 1627 0 1673
spec 52 279 313
mp 1617 1674 1675
* 279 1610
= 1677 1389
* 279 1619
= 1679 1397
+ 54 1619
* 279 1681
= 1682 1458
imp 1680 1683
imp 1617 1684
* 279 1629
= 1686 8
+ 54 1629
* 279 1688
= 1689 883
imp 1687 1690
imp 1617 1691
all 1692
* 279 1641
= 1694 8
+ 54 1641
* 279 1696
= 1697 251
imp 1695 1698
imp 1639 1699
all 1700
all 1701
spec 1659 1610 1670
spec 1702 1 1703
spec 1693 1389 1704
spec 1685 8 1705
mp 1617 1706 1675
* 279 57
= 1708 279
+ 61 1
* 279 1710
= 1711 1503
imp 1617 1712
imp 1709 1713
= 1616 8
= 1711 1509
imp 1715 1716
imp 1709 1717
all 1718
= 1708 20
= 1711 251
imp 1715 1721
imp 1720 1722
all 1723
all 1724
+ 61 113
* 279 1726
= 1727 251
imp 1652 1728
imp 1720 1729
all 1730
all 1731
all 1732
spec 1668 57 1669
spec 1733 1 1734
spec 1725 279 1735
spec 1719 1 1736
spec 1714 20 1737
spec 59 279 313
mp 1709 1738 1739
mp 1617 1740 1675
mp 1678 1707 1741
mp 1615 1676 1742
= 20 1612
= 279 279
= 113 0
= 353 347
imp 1746 1747
imp 1745 1748
= 279 8
= 128 0
= 379 65
imp 1751 1752
imp 1750 1753
all 1754
= 371 65
imp 213 1756
imp 1750 1757
all 1758
all 1759
spec 238 279 313
spec 1760 20 1761
spec 1755 279 1762
spec 1749 1612 1763
refl 279
law 1765
mp 1745 1764 1766
+ 507 1620
= 0 1768
= 1768 0
+ 1 20
spec 6 20 313
+ 1 1611
+ 1 1620
= 1774 5
= 1620 0
+ 1 1610
+ 1 1619
= 1778 5
= 1619 0
+ 20 1
add0 20
law 1782
= 1619 2
spec 62 20 313
refl 1610
law 1786
subst 1784 1609 20 1785 1787
subst 1780 1781 20 1783 1788
refl 1777
law 1790
subst 1779 1610 20 1789 1791
+ 0 1619
= 1620 1793
spec 55 8 313
refl 1611
law 1796
subst 1794 507 1 1795 1797
subst 1776 1777 1771 1792 1798
subst 1776 1771 20 1772 1799
refl 1773
law 1801
subst 1775 1611 20 1800 1802
+ 0 1620
= 1768 1804
spec 55 0 313
refl 1612
law 1807
subst 1805 54 1 1806 1808
subst 1770 1773 1771 1803 1809
subst 1770 1771 20 1772 1810
subst 1769 1612 20 1811 1808
mp 1744 1767 1812
subst 1553 1613 1391 1743 1813
mp 1549 1608 1814
subst 1385 1392 1044 1548 1815
spec 223 371 313
subst 1360 1383 1044 1816 1817
mp 1359 1382 1818
subst 1041 1045 855 1358 1819
* 354 0
* 0 354
= 1821 1822
spec 72 422 313
spec 1823 282 1824
subst 1038 1039 855 1820 1825
mp 1013 1037 1826
= 516 0
* 57 8
+ 1829 856
+ 54 1830
* 334 1831
* 334 1830
= 1833 857
* 334 1
= 1835 1
+ 1609 865
* 334 1837
= 1838 866
+ 54 1837
* 334 1840
= 1841 870
imp 1839 1842
imp 1836 1843
+ 1618 876
* 334 1845
= 1846 8
+ 54 1845
* 334 1848
= 1849 883
imp 1847 1850
imp 1836 1851
all 1852
= 1835 20
+ 1628 890
* 334 1855
= 1856 8
+ 54 1855
* 334 1858
= 1859 251
imp 1857 1860
imp 1854 1861
all 1862
all 1863
= 534 8
* 334 651
= 1866 251
imp 1865 1867
imp 1854 1868
all 1869
all 1870
all 1871
= 552 20
* 334 267
= 1874 251
imp 1865 1875
imp 1873 1876
all 1877
all 1878
all 1879
all 1880
spec 276 334 313
spec 1881 1 1882
spec 1872 1830 1883
spec 1864 1 1884
spec 1853 857 1885
spec 1844 0 1886
spec 52 334 313
mp 1836 1887 1888
* 334 856
= 1890 856
* 334 57
= 1892 334
* 334 865
= 1894 865
+ 61 865
* 334 1896
= 1897 936
imp 1895 1898
imp 1893 1899
* 334 876
= 1901 8
+ 61 876
* 334 1903
= 1904 632
imp 1902 1905
imp 1893 1906
all 1907
= 1892 20
* 334 890
= 1910 8
+ 61 890
* 334 1912
= 1913 251
imp 1911 1914
imp 1909 1915
all 1916
all 1917
* 334 1726
= 1919 251
imp 1865 1920
imp 1909 1921
all 1922
all 1923
all 1924
spec 1881 57 1882
spec 1925 856 1926
spec 1918 334 1927
spec 1908 856 1928
spec 1900 8 1929
spec 59 334 313
mp 1893 1930 1931
* 334 988
= 1933 988
imp 1836 1934
imp 1836 1935
= 1835 8
= 1933 883
imp 1937 1938
imp 1836 1939
all 1940
= 1933 251
imp 1937 1942
imp 1854 1943
all 1944
all 1945
spec 1872 1 1883
spec 1946 1 1947
spec 1941 1 1948
spec 1936 20 1949
mp 1836 1950 1888
mp 1836 1951 1888
mp 1891 1932 1952
mp 1834 1889 1953
= 8 1831
= 334 334
= 516 619
imp 213 1957
imp 1956 1958
= 334 8
= 534 65
imp 1746 1961
imp 1960 1962
all 1963
= 516 65
imp 213 1965
imp 1960 1966
all 1967
all 1968
spec 238 334 313
spec 1969 8 1970
spec 1964 334 1971
spec 1959 1831 1972
refl 334
law 1974
mp 1956 1973 1975
+ 507 1837
= 0 1977
= 1977 0
+ 1 8
spec 6 8 313
+ 1 1830
+ 1 1837
= 1983 5
= 1837 0
+ 8 1
add0 8
law 1987
+ 8 856
+ 20 865
= 1990 28
= 865 0
add0 1
law 1993
= 865 2
spec 55 20 313
refl 856
law 1997
subst 1995 225 1 1996 1998
subst 1992 862 1 1994 1999
refl 1989
law 2001
subst 1991 856 1 2000 2002
+ 0 865
= 1837 2004
spec 62 8 313
refl 1830
law 2007
subst 2005 1829 8 2006 2008
subst 1985 1989 1986 2003 2009
subst 1985 1986 8 1988 2010
refl 1982
law 2012
subst 1984 1830 8 2011 2013
+ 0 1837
= 1977 2015
refl 1831
law 2017
subst 2016 54 1 1806 2018
subst 1979 1982 1980 2014 2019
subst 1979 1980 8 1981 2020
subst 1978 1831 8 2021 2018
mp 1955 1976 2022
subst 1828 1832 858 1954 2023
* 0 20
= 76 2025
spec 72 8 313
spec 2026 334 2027
subst 1016 497 858 2024 2028
mp 1012 1827 2029
subst 853 859 506 1011 2030
mp 823 852 2031
* 285 426
* 285 288
= 2034 0
+ 225 282
+ 507 2036
+ 311 2037
* 285 2038
* 285 2037
= 2040 509
* 285 285
= 2042 495
+ 520 282
+ 225 2044
* 285 2045
= 2046 522
+ 311 2045
* 285 2048
= 2049 528
imp 2047 2050
imp 2043 2051
+ 538 282
+ 520 2053
* 285 2054
= 2055 8
+ 311 2054
* 285 2057
= 2058 546
imp 2056 2059
imp 2043 2060
all 2061
= 2042 20
+ 556 282
+ 538 2064
* 285 2065
= 2066 8
+ 311 2065
* 285 2068
= 2069 251
imp 2067 2070
imp 2063 2071
all 2072
all 2073
* 285 113
= 2075 8
+ 311 113
* 285 2077
= 2078 251
imp 2076 2079
imp 2063 2080
all 2081
all 2082
all 2083
* 285 128
= 2085 20
* 285 267
= 2087 251
imp 2076 2088
imp 2086 2089
all 2090
all 2091
all 2092
all 2093
spec 276 285 313
spec 2094 285 2095
spec 2084 2037 2096
spec 2074 495 2097
spec 2062 509 2098
spec 2052 0 2099
= 2042 0
* 285 284
+ 2102 285
= 2103 0
+ 486 285
= 2105 0
+ 486 284
s 2107
= 2108 177
= 2107 0
+ 486 283
s 2111
= 2112 177
= 2111 0
+ 486 282
s 2115
= 2116 177
= 2115 0
+ 486 281
s 2119
= 2120 177
= 2119 0
+ 486 280
s 2123
= 2124 177
= 2123 0
+ 486 279
s 2127
= 2128 177
= 2127 0
+ 486 278
s 2131
= 2132 177
= 2131 0
+ 486 57
s 2135
= 2136 177
= 2135 0
+ 486 1
s 2139
= 2140 177
spec 3 486 313
refl 2140
law 2143
subst 2141 2139 486 2142 2144
addS 486 1
law 2146
subst 2138 2140 487 2145 2147
refl 2136
law 2149
subst 2137 2135 487 2148 2150
addS 486 57
law 2152
subst 2134 2136 488 2151 2153
refl 2132
law 2155
subst 2133 2131 488 2154 2156
addS 486 278
law 2158
subst 2130 2132 489 2157 2159
refl 2128
law 2161
subst 2129 2127 489 2160 2162
addS 486 279
law 2164
subst 2126 2128 490 2163 2165
refl 2124
law 2167
subst 2125 2123 490 2166 2168
addS 486 280
law 2170
subst 2122 2124 491 2169 2171
refl 2120
law 2173
subst 2121 2119 491 2172 2174
addS 486 281
law 2176
subst 2118 2120 492 2175 2177
refl 2116
law 2179
subst 2117 2115 492 2178 2180
addS 486 282
law 2182
subst 2114 2116 493 2181 2183
refl 2112
law 2185
subst 2113 2111 493 2184 2186
addS 486 283
law 2188
subst 2110 2112 494 2187 2189
refl 2108
law 2191
subst 2109 2107 494 2190 2192
addS 486 284
law 2194
subst 2106 2108 495 2193 2195
= 285 285
= 2102 486
= 285 0
+ 486 0
= 2103 2200
imp 2199 2201
imp 2198 2202
= 2102 8
= 2103 11
imp 2199 2205
imp 2204 2206
all 2207
+ 2102 20
= 2209 11
imp 213 2210
imp 2204 2211
all 2212
all 2213
spec 220 2102 313
spec 2214 285 2215
spec 2208 486 2216
spec 2203 285 2217
= 2102 0
* 285 283
+ 2220 285
= 2221 0
+ 477 285
= 2223 0
+ 477 284
s 2225
= 2226 177
= 2225 0
+ 477 283
s 2229
= 2230 177
= 2229 0
+ 477 282
s 2233
= 2234 177
= 2233 0
+ 477 281
s 2237
= 2238 177
= 2237 0
+ 477 280
s 2241
= 2242 177
= 2241 0
+ 477 279
s 2245
= 2246 177
= 2245 0
+ 477 278
s 2249
= 2250 177
= 2249 0
+ 477 57
s 2253
= 2254 177
= 2253 0
+ 477 1
s 2257
= 2258 177
spec 3 477 313
refl 2258
law 2261
subst 2259 2257 477 2260 2262
addS 477 1
law 2264
subst 2256 2258 478 2263 2265
refl 2254
law 2267
subst 2255 2253 478 2266 2268
addS 477 57
law 2270
subst 2252 2254 479 2269 2271
refl 2250
law 2273
subst 2251 2249 479 2272 2274
addS 477 278
law 2276
subst 2248 2250 480 2275 2277
refl 2246
law 2279
subst 2247 2245 480 2278 2280
addS 477 279
law 2282
subst 2244 2246 481 2281 2283
refl 2242
law 2285
subst 2243 2241 481 2284 2286
addS 477 280
law 2288
subst 2240 2242 482 2287 2289
refl 2238
law 2291
subst 2239 2237 482 2290 2292
addS 477 281
law 2294
subst 2236 2238 483 2293 2295
refl 2234
law 2297
subst 2235 2233 483 2296 2298
addS 477 282
law 2300
subst 2232 2234 484 2299 2301
refl 2230
law 2303
subst 2231 2229 484 2302 2304
addS 477 283
law 2306
subst 2228 2230 485 2305 2307
refl 2226
law 2309
subst 2227 2225 485 2308 2310
addS 477 284
law 2312
subst 2224 2226 486 2311 2313
= 2220 477
+ 477 0
= 2221 2316
imp 2199 2317
imp 2315 2318
= 2220 8
= 2221 11
imp 2199 2321
imp 2320 2322
all 2323
+ 2220 20
= 2325 11
imp 213 2326
imp 2320 2327
all 2328
all 2329
spec 220 2220 313
spec 2330 285 2331
spec 2324 477 2332
spec 2319 285 2333
= 2220 0
* 285 282
+ 2336 285
= 2337 0
+ 468 285
= 2339 0
+ 468 284
s 2341
= 2342 177
= 2341 0
+ 468 283
s 2345
= 2346 177
= 2345 0
s 751
= 2349 177
refl 2349
law 2351
subst 2350 751 474 812 2352
addS 468 282
law 2354
subst 2348 2349 475 2353 2355
refl 2346
law 2357
subst 2347 2345 475 2356 2358
addS 468 283
law 2360
subst 2344 2346 476 2359 2361
refl 2342
law 2363
subst 2343 2341 476 2362 2364
addS 468 284
law 2366
subst 2340 2342 477 2365 2367
= 2336 468
+ 468 0
= 2337 2370
imp 2199 2371
imp 2369 2372
= 2336 8
= 2337 11
imp 2199 2375
imp 2374 2376
all 2377
+ 2336 20
= 2379 11
imp 213 2380
imp 2374 2381
all 2382
all 2383
spec 220 2336 313
spec 2384 285 2385
spec 2378 468 2386
spec 2373 285 2387
= 2336 0
* 285 281
+ 2390 285
= 2391 0
+ 452 285
= 2393 0
+ 452 284
s 2395
= 2396 177
= 2395 0
+ 452 283
s 2399
= 2400 177
= 2399 0
+ 452 282
s 2403
= 2404 177
= 2403 0
+ 452 281
s 2407
= 2408 177
= 2407 0
+ 452 280
s 2411
= 2412 177
= 2411 0
+ 452 279
s 2415
= 2416 177
= 2415 0
+ 452 278
s 2419
= 2420 177
= 2419 0
+ 452 57
s 2423
= 2424 177
= 2423 0
+ 452 1
s 2427
= 2428 177
spec 3 452 313
refl 2428
law 2431
subst 2429 2427 452 2430 2432
addS 452 1
law 2434
subst 2426 2428 453 2433 2435
refl 2424
law 2437
subst 2425 2423 453 2436 2438
addS 452 57
law 2440
subst 2422 2424 454 2439 2441
refl 2420
law 2443
subst 2421 2419 454 2442 2444
addS 452 278
law 2446
subst 2418 2420 455 2445 2447
refl 2416
law 2449
subst 2417 2415 455 2448 2450
addS 452 279
law 2452
subst 2414 2416 456 2451 2453
refl 2412
law 2455
subst 2413 2411 456 2454 2456
addS 452 280
law 2458
subst 2410 2412 457 2457 2459
refl 2408
law 2461
subst 2409 2407 457 2460 2462
addS 452 281
law 2464
subst 2406 2408 458 2463 2465
refl 2404
law 2467
subst 2405 2403 458 2466 2468
addS 452 282
law 2470
subst 2402 2404 459 2469 2471
refl 2400
law 2473
subst 2401 2399 459 2472 2474
addS 452 283
law 2476
subst 2398 2400 460 2475 2477
refl 2396
law 2479
subst 2397 2395 460 2478 2480
addS 452 284
law 2482
subst 2394 2396 468 2481 2483
= 2390 452
+ 452 0
= 2391 2486
imp 2199 2487
imp 2485 2488
= 2390 8
= 2391 11
imp 2199 2491
imp 2490 2492
all 2493
+ 2390 20
= 2495 11
imp 213 2496
imp 2490 2497
all 2498
all 2499
spec 220 2390 313
spec 2500 285 2501
spec 2494 452 2502
spec 2489 285 2503
= 2390 0
* 285 280
+ 2506 285
= 2507 0
+ 443 285
= 2509 0
+ 443 284
s 2511
= 2512 177
= 2511 0
+ 443 283
s 2515
= 2516 177
= 2515 0
+ 443 282
s 2519
= 2520 177
= 2519 0
+ 443 281
s 2523
= 2524 177
= 2523 0
+ 443 280
s 2527
= 2528 177
= 2527 0
+ 443 279
s 2531
= 2532 177
= 2531 0
+ 443 278
s 2535
= 2536 177
= 2535 0
+ 443 57
s 2539
= 2540 177
= 2539 0
+ 443 1
s 2543
= 2544 177
spec 3 443 313
refl 2544
law 2547
subst 2545 2543 443 2546 2548
addS 443 1
law 2550
subst 2542 2544 444 2549 2551
refl 2540
law 2553
subst 2541 2539 444 2552 2554
addS 443 57
law 2556
subst 2538 2540 445 2555 2557
refl 2536
law 2559
subst 2537 2535 445 2558 2560
addS 443 278
law 2562
subst 2534 2536 446 2561 2563
refl 2532
law 2565
subst 2533 2531 446 2564 2566
addS 443 279
law 2568
subst 2530 2532 447 2567 2569
refl 2528
law 2571
subst 2529 2527 447 2570 2572
addS 443 280
law 2574
subst 2526 2528 448 2573 2575
refl 2524
law 2577
subst 2525 2523 448 2576 2578
addS 443 281
law 2580
subst 2522 2524 449 2579 2581
refl 2520
law 2583
subst 2521 2519 449 2582 2584
addS 443 282
law 2586
subst 2518 2520 450 2585 2587
refl 2516
law 2589
subst 2517 2515 450 2588 2590
addS 443 283
law 2592
subst 2514 2516 451 2591 2593
refl 2512
law 2595
subst 2513 2511 451 2594 2596
addS 443 284
law 2598
subst 2510 2512 452 2597 2599
= 2506 443
+ 443 0
= 2507 2602
imp 2199 2603
imp 2601 2604
= 2506 8
= 2507 11
imp 2199 2607
imp 2606 2608
all 2609
+ 2506 20
= 2611 11
imp 213 2612
imp 2606 2613
all 2614
all 2615
spec 220 2506 313
spec 2616 285 2617
spec 2610 443 2618
spec 2605 285 2619
= 2506 0
* 285 279
+ 2622 285
= 2623 0
+ 434 285
= 2625 0
+ 434 284
s 2627
= 2628 177
= 2627 0
+ 434 283
s 2631
= 2632 177
= 2631 0
+ 434 282
s 2635
= 2636 177
= 2635 0
+ 434 281
s 2639
= 2640 177
= 2639 0
+ 434 280
s 2643
= 2644 177
= 2643 0
+ 434 279
s 2647
= 2648 177
= 2647 0
+ 434 278
s 2651
= 2652 177
= 2651 0
+ 434 57
s 2655
= 2656 177
= 2655 0
+ 434 1
s 2659
= 2660 177
spec 3 434 313
refl 2660
law 2663
subst 2661 2659 434 2662 2664
addS 434 1
law 2666
subst 2658 2660 435 2665 2667
refl 2656
law 2669
subst 2657 2655 435 2668 2670
addS 434 57
law 2672
subst 2654 2656 436 2671 2673
refl 2652
law 2675
subst 2653 2651 436 2674 2676
addS 434 278
law 2678
subst 2650 2652 437 2677 2679
refl 2648
law 2681
subst 2649 2647 437 2680 2682
addS 434 279
law 2684
subst 2646 2648 438 2683 2685
refl 2644
law 2687
subst 2645 2643 438 2686 2688
addS 434 280
law 2690
subst 2642 2644 439 2689 2691
refl 2640
law 2693
subst 2641 2639 439 2692 2694
addS 434 281
law 2696
subst 2638 2640 440 2695 2697
refl 2636
law 2699
subst 2637 2635 440 2698 2700
addS 434 282
law 2702
subst 2634 2636 441 2701 2703
refl 2632
law 2705
subst 2633 2631 441 2704 2706
addS 434 283
law 2708
subst 2630 2632 442 2707 2709
refl 2628
law 2711
subst 2629 2627 442 2710 2712
addS 434 284
law 2714
subst 2626 2628 443 2713 2715
= 2622 434
+ 434 0
= 2623 2718
imp 2199 2719
imp 2717 2720
= 2622 8
= 2623 11
imp 2199 2723
imp 2722 2724
all 2725
+ 2622 20
= 2727 11
imp 213 2728
imp 2722 2729
all 2730
all 2731
spec 220 2622 313
spec 2732 285 2733
spec 2726 434 2734
spec 2721 285 2735
= 2622 0
* 285 278
+ 2738 285
= 2739 0
+ 327 285
= 2741 0
+ 327 284
s 2743
= 2744 177
= 2743 0
+ 327 283
s 2747
= 2748 177
= 2747 0
+ 327 282
s 2751
= 2752 177
= 2751 0
+ 327 281
s 2755
= 2756 177
= 2755 0
+ 327 280
s 2759
= 2760 177
= 2759 0
+ 327 279
s 2763
= 2764 177
= 2763 0
+ 327 278
s 2767
= 2768 177
= 2767 0
+ 327 57
s 2771
= 2772 177
= 2771 0
s 690
= 2775 177
refl 2775
law 2777
subst 2776 690 327 748 2778
addS 327 1
law 2780
subst 2774 2775 328 2779 2781
refl 2772
law 2783
subst 2773 2771 328 2782 2784
addS 327 57
law 2786
subst 2770 2772 329 2785 2787
refl 2768
law 2789
subst 2769 2767 329 2788 2790
addS 327 278
law 2792
subst 2766 2768 330 2791 2793
refl 2764
law 2795
subst 2765 2763 330 2794 2796
addS 327 279
law 2798
subst 2762 2764 331 2797 2799
refl 2760
law 2801
subst 2761 2759 331 2800 2802
addS 327 280
law 2804
subst 2758 2760 332 2803 2805
refl 2756
law 2807
subst 2757 2755 332 2806 2808
addS 327 281
law 2810
subst 2754 2756 333 2809 2811
refl 2752
law 2813
subst 2753 2751 333 2812 2814
addS 327 282
law 2816
subst 2750 2752 334 2815 2817
refl 2748
law 2819
subst 2749 2747 334 2818 2820
addS 327 283
law 2822
subst 2746 2748 433 2821 2823
refl 2744
law 2825
subst 2745 2743 433 2824 2826
addS 327 284
law 2828
subst 2742 2744 434 2827 2829
= 2738 327
+ 327 0
= 2739 2832
imp 2199 2833
imp 2831 2834
= 2738 8
= 2739 11
imp 2199 2837
imp 2836 2838
all 2839
+ 2738 20
= 2841 11
imp 213 2842
imp 2836 2843
all 2844
all 2845
spec 220 2738 313
spec 2846 285 2847
spec 2840 327 2848
spec 2835 285 2849
= 2738 0
* 285 57
+ 2852 285
= 2853 0
+ 285 285
= 2855 0
+ 285 284
s 2857
= 2858 177
= 2857 0
+ 285 283
s 2861
= 2862 177
= 2861 0
+ 285 282
s 2865
= 2866 177
= 2865 0
+ 285 281
s 2869
= 2870 177
= 2869 0
+ 285 280
s 2873
= 2874 177
= 2873 0
+ 285 279
s 2877
= 2878 177
= 2877 0
+ 285 278
s 2881
= 2882 177
= 2881 0
+ 285 57
s 2885
= 2886 177
= 2885 0
+ 285 1
s 2889
= 2890 177
spec 3 285 313
refl 2890
law 2893
subst 2891 2889 285 2892 2894
addS 285 1
law 2896
subst 2888 2890 319 2895 2897
refl 2886
law 2899
subst 2887 2885 319 2898 2900
addS 285 57
law 2902
subst 2884 2886 320 2901 2903
refl 2882
law 2905
subst 2883 2881 320 2904 2906
addS 285 278
law 2908
subst 2880 2882 321 2907 2909
refl 2878
law 2911
subst 2879 2877 321 2910 2912
addS 285 279
law 2914
subst 2876 2878 322 2913 2915
refl 2874
law 2917
subst 2875 2873 322 2916 2918
addS 285 280
law 2920
subst 2872 2874 323 2919 2921
refl 2870
law 2923
subst 2871 2869 323 2922 2924
addS 285 281
law 2926
subst 2868 2870 324 2925 2927
refl 2866
law 2929
subst 2867 2865 324 2928 2930
addS 285 282
law 2932
subst 2864 2866 325 2931 2933
refl 2862
law 2935
subst 2863 2861 325 2934 2936
addS 285 283
law 2938
subst 2860 2862 326 2937 2939
refl 2858
law 2941
subst 2859 2857 326 2940 2942
addS 285 284
law 2944
subst 2856 2858 327 2943 2945
= 2852 285
+ 285 0
= 2853 2948
imp 2199 2949
imp 2947 2950
= 2852 8
= 2853 11
imp 2199 2953
imp 2952 2954
all 2955
+ 2852 20
= 2957 11
imp 213 2958
imp 2952 2959
all 2960
all 2961
spec 220 2852 313
spec 2962 285 2963
spec 2956 285 2964
spec 2951 285 2965
spec 59 285 313
mp 2947 2966 2967
refl 285
law 2969
mp 2197 2968 2970
subst 2854 2855 327 2946 2971
mulS 285 57
law 2973
subst 2851 2853 327 2972 2974
mp 2831 2850 2975
mp 2197 2976 2970
subst 2740 2741 434 2830 2977
mulS 285 278
law 2979
subst 2737 2739 434 2978 2980
mp 2717 2736 2981
mp 2197 2982 2970
subst 2624 2625 443 2716 2983
mulS 285 279
law 2985
subst 2621 2623 443 2984 2986
mp 2601 2620 2987
mp 2197 2988 2970
subst 2508 2509 452 2600 2989
mulS 285 280
law 2991
subst 2505 2507 452 2990 2992
mp 2485 2504 2993
mp 2197 2994 2970
subst 2392 2393 468 2484 2995
mulS 285 281
law 2997
subst 2389 2391 468 2996 2998
mp 2369 2388 2999
mp 2197 3000 2970
subst 2338 2339 477 2368 3001
mulS 285 282
law 3003
subst 2335 2337 477 3002 3004
mp 2315 2334 3005
mp 2197 3006 2970
subst 2222 2223 486 2314 3007
mulS 285 283
law 3009
subst 2219 2221 486 3008 3010
mp 2198 2218 3011
mp 2197 3012 2970
subst 2104 2105 495 2196 3013
mulS 285 284
law 3015
subst 2101 2103 495 3014 3016
mp 2043 2100 3017
* 285 2036
= 3019 508
* 285 1
= 3021 1
* 285 2044
= 3023 521
+ 54 2044
* 285 3025
= 3026 621
imp 3024 3027
imp 3022 3028
* 285 2053
= 3030 8
+ 54 2053
* 285 3032
= 3033 883
imp 3031 3034
imp 3022 3035
all 3036
= 3021 20
* 285 2064
= 3039 8
+ 54 2064
* 285 3041
= 3042 251
imp 3040 3043
imp 3038 3044
all 3045
all 3046
* 285 651
= 3048 251
imp 2076 3049
imp 3038 3050
all 3051
all 3052
all 3053
spec 2094 1 2095
spec 3054 2036 3055
spec 3047 1 3056
spec 3037 508 3057
spec 3029 8 3058
spec 52 285 313
mp 3022 3059 3060
+ 54 282
* 285 3062
= 3063 694
imp 2369 3064
imp 3022 3065
= 3063 883
imp 2374 3067
imp 3022 3068
all 3069
= 3063 251
imp 2374 3071
imp 3038 3072
all 3073
all 3074
spec 3054 282 3055
spec 3075 1 3076
spec 3070 468 3077
spec 3066 20 3078
mp 3022 3079 3060
mp 2369 3080 2999
mp 3020 3061 3081
mp 2041 3018 3082
= 426 2038
= 288 0
= 2034 311
imp 3085 3086
imp 2197 3087
= 285 8
= 298 0
* 285 298
= 3091 65
imp 3090 3092
imp 3089 3093
all 3094
= 296 65
imp 213 3096
imp 3089 3097
all 3098
all 3099
spec 238 285 313
spec 3100 426 3101
spec 3095 285 3102
spec 3088 2038 3103
mp 2197 3104 2970
+ 57 312
+ 57 287
= 3107 0
+ 225 281
+ 507 3109
+ 311 3110
+ 1388 3111
+ 1387 3110
= 3113 2037
+ 1 285
= 3115 285
+ 520 281
+ 225 3117
+ 1396 3118
= 3119 2045
+ 311 3118
+ 1401 3121
= 3122 2048
imp 3120 3123
imp 3116 3124
+ 538 281
+ 520 3126
+ 1408 3127
= 3128 8
+ 311 3127
+ 1413 3130
+ 311 8
= 3131 3132
imp 3129 3133
imp 3116 3134
all 3135
= 3115 20
+ 556 281
+ 538 3138
+ 1421 3139
= 3140 8
+ 311 3139
+ 1426 3142
= 3143 251
imp 3141 3144
imp 3137 3145
all 3146
all 3147
+ 1439 2077
= 3149 251
imp 1438 3150
imp 3137 3151
all 3152
all 3153
all 3154
+ 584 2077
= 3156 251
imp 245 3157
imp 3137 3158
all 3159
all 3160
all 3161
all 3162
spec 603 285 604
spec 3163 1387 3164
spec 3155 3110 3165
spec 3148 285 3166
spec 3136 2037 3167
spec 3125 0 3168
spec 6 285 313
mp 3116 3169 3170
+ 1386 3109
= 3172 2036
+ 1395 3117
= 3174 2044
+ 54 3117
+ 1457 3176
= 3177 3025
imp 3175 3178
imp 863 3179
+ 1407 3126
= 3181 8
+ 54 3126
+ 1465 3183
= 3184 883
imp 3182 3185
imp 863 3186
all 3187
+ 1420 3138
= 3189 8
+ 54 3138
+ 1474 3191
= 3192 251
imp 3190 3193
imp 888 3194
all 3195
all 3196
spec 1491 3109 1492
spec 3197 1 3198
spec 3188 2036 3199
spec 3180 8 3200
mp 863 3201 927
+ 57 281
= 3203 282
+ 54 281
+ 1502 3205
= 3206 3062
imp 3204 3207
imp 863 3208
= 3203 8
= 3206 883
imp 3210 3211
imp 863 3212
all 3213
= 3206 251
imp 3210 3215
imp 888 3216
all 3217
all 3218
+ 1502 651
= 3220 251
imp 1521 3221
imp 888 3222
all 3223
all 3224
all 3225
spec 920 57 921
spec 3226 281 3227
spec 3219 1 3228
spec 3214 282 3229
spec 3209 20 3230
mp 863 3231 927
= 3203 0
+ 281 57
= 3234 0
+ 281 1
s 3236
= 3237 177
spec 3 281 313
refl 3237
law 3240
subst 3238 3236 281 3239 3241
addS 281 1
law 3243
subst 3235 3237 282 3242 3244
+ 0 57
= 222 3246
spec 18 57 313
spec 3247 281 3248
subst 3233 3234 282 3245 3249
mp 3204 3232 3250
mp 3173 3202 3251
mp 3114 3171 3252
= 312 3111
= 287 0
= 3107 1554
imp 3255 3256
imp 1552 3257
= 297 0
+ 57 297
= 3260 11
imp 3259 3261
imp 1558 3262
all 3263
spec 1570 312 1571
spec 3264 1388 3265
spec 3258 3111 3266
mp 1550 3267 1607
+ 507 856
+ 311 3269
+ 54 3110
+ 3270 3271
+ 3269 3110
= 3273 3110
= 2889 285
+ 225 865
+ 3276 3118
= 3277 3118
+ 311 3276
+ 54 3118
+ 3279 3280
= 3281 3121
imp 3278 3282
imp 3275 3283
+ 520 876
+ 3285 3127
= 3286 8
+ 311 3285
+ 54 3127
+ 3288 3289
= 3290 3132
imp 3287 3291
imp 3275 3292
all 3293
= 2889 20
+ 538 890
+ 3296 3139
= 3297 8
+ 311 3296
+ 54 3139
+ 3299 3300
= 3301 251
imp 3298 3302
imp 3295 3303
all 3304
all 3305
+ 1434 1
+ 556 3307
+ 3308 113
= 3309 8
+ 311 3308
+ 3311 651
= 3312 251
imp 3310 3313
imp 3295 3314
all 3315
all 3316
all 3317
+ 311 128
+ 3319 651
= 3320 251
imp 245 3321
imp 3295 3322
all 3323
all 3324
all 3325
all 3326
+ 285 241
= 3328 20
+ 3319 249
= 3330 251
imp 245 3331
imp 3329 3332
all 3333
all 3334
all 3335
all 3336
all 3337
spec 260 285 313
spec 3338 1 3339
spec 3327 3269 3340
spec 3318 3110 3341
spec 3306 285 3342
spec 3294 3110 3343
spec 3284 0 3344
mp 3275 3345 2892
+ 856 3109
= 3347 3109
+ 865 3117
= 3349 3117
+ 54 865
+ 3351 3176
= 3352 3176
imp 3350 3353
imp 863 3354
+ 876 3126
= 3356 8
+ 54 876
+ 3358 3183
= 3359 883
imp 3357 3360
imp 863 3361
all 3362
+ 890 3138
= 3364 8
+ 54 890
+ 3366 3191
= 3367 251
imp 3365 3368
imp 888 3369
all 3370
all 3371
+ 3307 113
= 3373 8
+ 54 3307
+ 3375 651
= 3376 251
imp 3374 3377
imp 888 3378
all 3379
all 3380
all 3381
spec 920 856 921
spec 3382 3109 3383
spec 3372 1 3384
spec 3363 3109 3385
spec 3355 8 3386
mp 863 3387 927
+ 1 281
= 3389 281
+ 988 3205
= 3391 3205
imp 3390 3392
imp 863 3393
= 3389 8
= 3391 883
imp 3395 3396
imp 863 3397
all 3398
= 3391 251
imp 3395 3400
imp 888 3401
all 3402
all 3403
+ 1 113
= 3405 8
+ 988 651
= 3407 251
imp 3406 3408
imp 888 3409
all 3410
all 3411
all 3412
spec 920 1 921
spec 3413 281 3414
spec 3404 1 3415
spec 3399 281 3416
spec 3394 20 3417
mp 863 3418 927
spec 6 281 313
mp 3390 3419 3420
mp 3348 3388 3421
mp 3274 3346 3422
= 281 3271
= 311 3270
+ 286 3276
= 286 3426
= 281 0
+ 3426 0
= 287 3429
imp 3428 3430
imp 3427 3431
= 296 8
= 297 11
imp 3428 3434
imp 3433 3435
all 3436
+ 2075 20
= 3438 11
imp 213 3439
imp 2076 3440
all 3441
all 3442
spec 220 311 313
spec 3443 281 3444
spec 3437 3270 3445
spec 3432 3271 3446
= 286 0
+ 61 3269
* 285 3449
* 285 3269
= 3451 3269
* 285 3276
= 3453 3276
+ 61 3276
* 285 3455
= 3456 3279
imp 3454 3457
imp 2947 3458
* 285 3285
= 3460 8
+ 61 3285
* 285 3462
= 3463 3132
imp 3461 3464
imp 2947 3465
all 3466
= 2852 20
* 285 3296
= 3469 8
+ 61 3296
* 285 3471
= 3472 251
imp 3470 3473
imp 3468 3474
all 3475
all 3476
* 285 1726
= 3478 251
imp 2076 3479
imp 3468 3480
all 3481
all 3482
all 3483
spec 2094 57 2095
spec 3484 3269 3485
spec 3477 285 3486
spec 3467 3269 3487
spec 3459 0 3488
mp 2947 3489 2967
* 285 856
= 3491 856
* 285 865
= 3493 865
* 285 3351
= 3495 3351
imp 3494 3496
imp 3022 3497
* 285 876
= 3499 8
* 285 3358
= 3501 883
imp 3500 3502
imp 3022 3503
all 3504
* 285 890
= 3506 8
* 285 3366
= 3508 251
imp 3507 3509
imp 3038 3510
all 3511
all 3512
spec 3054 856 3055
spec 3513 1 3514
spec 3505 856 3515
spec 3498 8 3516
mp 3022 3517 3060
* 285 988
= 3519 988
imp 3022 3520
imp 3022 3521
= 3021 8
= 3519 883
imp 3523 3524
imp 3022 3525
all 3526
= 3519 251
imp 3523 3528
imp 3038 3529
all 3530
all 3531
spec 3054 1 3055
spec 3532 1 3533
spec 3527 1 3534
spec 3522 20 3535
mp 3022 3536 3060
mp 3022 3537 3060
mp 3492 3518 3538
mp 3452 3490 3539
= 0 3449
= 286 311
imp 105 3542
imp 2197 3543
spec 3100 0 3101
spec 3099 285 3545
spec 3544 3449 3546
mp 2197 3547 2970
+ 1829 3276
= 0 3549
= 3549 0
add0 0
law 3552
+ 0 3269
+ 8 3276
= 3555 11
= 3276 0
+ 1 856
+ 1 865
= 3559 5
refl 3558
law 3561
subst 3560 856 1 2000 3562
= 3276 2004
refl 3269
law 3565
subst 3564 507 1 1795 3566
subst 3557 3558 862 3563 3567
subst 3557 862 1 1994 3568
refl 3554
law 3570
subst 3556 3269 1 3569 3571
+ 0 3276
= 3549 3573
spec 62 0 313
refl 3449
law 3576
subst 3574 61 0 3575 3577
subst 3551 3554 2 3572 3578
subst 3551 2 0 3553 3579
subst 3550 3449 0 3580 3577
mp 3541 3548 3581
subst 3448 3450 3270 3540 3582
mp 3425 3447 3583
= 281 3110
= 281 1577
imp 3428 3586
spec 229 281 1580
spec 3587 3110 3588
= 281 3109
= 281 226
imp 3428 3591
spec 1589 281 1590
spec 3592 3109 3593
= 281 281
= 281 1586
imp 3428 3596
spec 1599 281 1600
spec 3597 281 3598
refl 281
law 3600
mp 3595 3599 3601
mp 3590 3594 3602
mp 3585 3589 3603
mp 3424 3584 3604
subst 3255 3272 3111 3423 3605
mp 3254 3268 3606
subst 3108 3112 2038 3253 3607
spec 223 312 313
subst 3085 3106 2038 3608 3609
mp 3084 3105 3610
subst 2035 2039 510 3083 3611
* 288 0
* 0 288
= 3613 3614
spec 72 426 313
spec 3615 285 3616
subst 826 2033 510 3612 3617
mp 822 2032 3618
subst 503 511 501 821 3619
refl 428
law 3621
subst 502 428 501 3620 3622
* 333 8
+ 498 283
+ 3624 3625
+ 496 3626
+ 225 460
+ 1829 3628
+ 54 3629
+ 3627 3630
+ 3626 3629
= 3632 500
+ 495 1
= 3634 495
* 333 20
+ 517 283
+ 3636 3637
+ 520 460
+ 1609 3639
+ 3638 3640
= 3641 525
+ 496 3638
+ 54 3640
+ 3643 3644
= 3645 530
imp 3642 3646
imp 3635 3647
* 333 113
+ 535 283
+ 3649 3650
+ 538 460
+ 1618 3652
+ 3651 3653
= 3654 8
+ 496 3651
+ 54 3653
+ 3656 3657
= 3658 546
imp 3655 3659
imp 3635 3660
all 3661
= 3634 20
* 333 128
+ 553 283
+ 3664 3665
+ 556 460
+ 1628 3667
+ 3666 3668
= 3669 8
+ 496 3666
+ 54 3668
+ 3671 3672
= 3673 251
imp 3670 3674
imp 3663 3675
all 3676
all 3677
* 333 241
+ 570 283
+ 3679 3680
+ 3681 113
= 3682 8
+ 496 3681
+ 3684 651
= 3685 251
imp 3683 3686
imp 3663 3687
all 3688
all 3689
all 3690
+ 496 128
+ 3692 651
= 3693 251
imp 245 3694
imp 3663 3695
all 3696
all 3697
all 3698
all 3699
+ 495 241
= 3701 20
+ 3692 249
= 3703 251
imp 245 3704
imp 3702 3705
all 3706
all 3707
all 3708
all 3709
all 3710
spec 260 495 313
spec 3711 1 3712
spec 3700 3626 3713
spec 3691 3629 3714
spec 3678 495 3715
spec 3662 500 3716
spec 3648 0 3717
spec 3 495 313
mp 3635 3718 3719
+ 3625 3628
= 3721 499
+ 333 57
= 3723 334
+ 3637 3639
= 3725 524
* 333 0
+ 3727 3637
+ 61 3639
+ 3728 3729
= 3730 623
imp 3726 3731
imp 3724 3732
+ 3650 3652
= 3734 8
+ 3727 3650
+ 61 3652
+ 3736 3737
= 3738 632
imp 3735 3739
imp 3724 3740
all 3741
= 3723 20
+ 3665 3667
= 3744 8
+ 3727 3665
+ 61 3667
+ 3746 3747
= 3748 251
imp 3745 3749
imp 3743 3750
all 3751
all 3752
+ 3680 113
= 3754 8
+ 3727 3680
+ 3756 1726
= 3757 251
imp 3755 3758
imp 3743 3759
all 3760
all 3761
all 3762
+ 3727 128
+ 3764 1726
= 3765 251
imp 245 3766
imp 3743 3767
all 3768
all 3769
all 3770
all 3771
+ 333 241
= 3773 20
+ 3764 249
= 3775 251
imp 245 3776
imp 3774 3777
all 3778
all 3779
all 3780
all 3781
all 3782
spec 260 333 313
spec 3783 57 3784
spec 3772 3625 3785
spec 3763 3628 3786
spec 3753 334 3787
spec 3742 499 3788
spec 3733 8 3789
= 3723 0
+ 333 1
s 3792
= 3793 177
spec 3 333 313
refl 3793
law 3796
subst 3794 3792 333 3795 3797
addS 333 1
law 3799
subst 3791 3793 334 3798 3800
mp 3724 3790 3801
+ 283 460
= 3803 474
+ 692 283
+ 54 460
+ 3805 3806
= 3807 696
imp 3804 3808
imp 691 3809
= 3803 8
= 3807 701
imp 3811 3812
imp 691 3813
all 3814
= 3807 251
imp 3811 3816
imp 706 3817
all 3818
all 3819
+ 283 113
= 3821 8
+ 3805 651
= 3823 251
imp 3822 3824
imp 706 3825
all 3826
all 3827
all 3828
spec 729 283 742
spec 3829 460 3830
spec 3820 327 3831
spec 3815 474 3832
spec 3810 20 3833
mp 691 3834 748
= 3803 0
+ 460 283
= 3837 0
+ 460 282
s 3839
= 3840 177
= 3839 0
+ 460 281
s 3843
= 3844 177
= 3843 0
+ 460 280
s 3847
= 3848 177
= 3847 0
+ 460 279
s 3851
= 3852 177
= 3851 0
+ 460 278
s 3855
= 3856 177
= 3855 0
+ 460 57
s 3859
= 3860 177
= 3859 0
+ 460 1
s 3863
= 3864 177
spec 3 460 313
refl 3864
law 3867
subst 3865 3863 460 3866 3868
addS 460 1
law 3870
subst 3862 3864 468 3869 3871
refl 3860
law 3873
subst 3861 3859 468 3872 3874
addS 460 57
law 3876
subst 3858 3860 469 3875 3877
refl 3856
law 3879
subst 3857 3855 469 3878 3880
addS 460 278
law 3882
subst 3854 3856 470 3881 3883
refl 3852
law 3885
subst 3853 3851 470 3884 3886
addS 460 279
law 3888
subst 3850 3852 471 3887 3889
refl 3848
law 3891
subst 3849 3847 471 3890 3892
addS 460 280
law 3894
subst 3846 3848 472 3893 3895
refl 3844
law 3897
subst 3845 3843 472 3896 3898
addS 460 281
law 3900
subst 3842 3844 473 3899 3901
refl 3840
law 3903
subst 3841 3839 473 3902 3904
addS 460 282
law 3906
subst 3838 3840 474 3905 3907
+ 283 0
+ 0 283
= 3909 3910
spec 18 283 313
spec 3911 460 3912
subst 3836 3837 474 3908 3913
mp 3804 3835 3914
mp 3722 3802 3915
mp 3633 3720 3916
= 461 3630
= 429 3627
* 495 8
+ 3920 3638
= 339 3921
= 465 0
+ 3921 0
= 466 3924
imp 3923 3925
imp 3922 3926
= 377 8
+ 460 113
= 3929 0
+ 377 3929
= 3931 11
imp 3930 3932
imp 3928 3933
all 3934
= 409 8
+ 409 20
= 3937 11
imp 213 3938
imp 3936 3939
all 3940
all 3941
spec 220 429 313
spec 3942 461 3943
spec 3935 3627 3944
spec 3927 3630 3945
= 339 0
+ 57 351
+ 57 338
= 3949 0
+ 3624 504
+ 496 3951
+ 1388 3952
+ 1387 3951
= 3954 3626
+ 3636 518
+ 1396 3956
= 3957 3638
+ 496 3956
+ 1401 3959
= 3960 3643
imp 3958 3961
imp 515 3962
+ 3649 536
+ 1408 3964
= 3965 8
+ 496 3964
+ 1413 3967
= 3968 546
imp 3966 3969
imp 515 3970
all 3971
+ 3664 554
+ 1421 3973
= 3974 8
+ 496 3973
+ 1426 3976
= 3977 251
imp 3975 3978
imp 551 3979
all 3980
all 3981
+ 1439 576
= 3983 251
imp 1438 3984
imp 551 3985
all 3986
all 3987
all 3988
spec 592 1387 605
spec 3989 3951 3990
spec 3982 495 3991
spec 3972 3626 3992
spec 3963 0 3993
mp 515 3994 611
+ 1386 504
= 3996 3625
+ 1 333
= 3998 333
+ 1395 518
= 4000 3637
+ 3727 518
+ 1457 4002
= 4003 3728
imp 4001 4004
imp 3999 4005
+ 1407 536
= 4007 8
+ 3727 536
+ 1465 4009
+ 3727 8
= 4010 4011
imp 4008 4012
imp 3999 4013
all 4014
= 3998 20
+ 1420 554
= 4017 8
+ 3727 554
+ 1474 4019
= 4020 251
imp 4018 4021
imp 4016 4022
all 4023
all 4024
+ 3727 113
+ 1484 4026
= 4027 251
imp 1483 4028
imp 4016 4029
all 4030
all 4031
all 4032
+ 584 4026
= 4034 251
imp 245 4035
imp 4016 4036
all 4037
all 4038
all 4039
all 4040
spec 603 333 604
spec 4041 1386 4042
spec 4033 504 4043
spec 4025 333 4044
spec 4015 3625 4045
spec 4006 8 4046
spec 6 333 313
mp 3999 4047 4048
+ 57 282
= 4050 283
+ 1 327
= 4052 327
+ 1502 693
= 4054 3805
imp 4051 4055
imp 4053 4056
= 4050 8
= 4054 701
imp 4058 4059
imp 4053 4060
all 4061
= 4052 20
= 4054 251
imp 4058 4064
imp 4063 4065
all 4066
all 4067
+ 692 113
+ 1502 4069
= 4070 251
imp 1521 4071
imp 4063 4072
all 4073
all 4074
all 4075
+ 584 4069
= 4077 251
imp 245 4078
imp 4063 4079
all 4080
all 4081
all 4082
all 4083
spec 603 327 604
spec 4084 57 4085
spec 4076 282 4086
spec 4068 327 4087
spec 4062 283 4088
spec 4057 20 4089
spec 6 327 313
mp 4053 4090 4091
= 4050 0
spec 3247 282 3248
subst 4093 1281 283 1292 4094
mp 4051 4092 4095
mp 3997 4049 4096
mp 3955 3995 4097
= 351 3952
= 338 0
= 3949 1554
imp 4100 4101
imp 1552 4102
= 376 0
+ 57 376
= 4105 11
imp 4104 4106
imp 1558 4107
all 4108
spec 1570 351 1571
spec 4109 1388 4110
spec 4103 3952 4111
mp 1550 4112 1607
* 282 8
+ 4114 2036
+ 496 4115
* 327 8
+ 498 1
+ 4117 4118
+ 54 4119
+ 4116 4120
+ 4115 4119
= 4122 3951
+ 1372 2044
+ 517 1
+ 498 4125
+ 4124 4126
= 4127 3956
+ 496 4124
+ 54 4126
+ 4129 4130
= 4131 3959
imp 4128 4132
imp 3635 4133
+ 1081 2053
+ 535 1
+ 517 4136
+ 4135 4137
= 4138 8
+ 496 4135
+ 54 4137
+ 4140 4141
= 4142 546
imp 4139 4143
imp 3635 4144
all 4145
+ 1090 2064
+ 553 1
+ 535 4148
+ 4147 4149
= 4150 8
+ 496 4147
+ 54 4149
+ 4152 4153
= 4154 251
imp 4151 4155
imp 3663 4156
all 4157
all 4158
* 282 241
+ 1434 282
+ 4160 4161
+ 4162 113
= 4163 8
+ 496 4162
+ 4165 651
= 4166 251
imp 4164 4167
imp 3663 4168
all 4169
all 4170
all 4171
spec 3700 4115 3713
spec 4172 4119 4173
spec 4159 495 4174
spec 4146 3951 4175
spec 4134 0 4176
mp 3635 4177 3719
+ 2036 4118
= 4179 504
+ 282 327
= 4181 333
+ 2044 4125
= 4183 518
+ 1361 2044
+ 692 4125
+ 4185 4186
= 4187 4002
imp 4184 4188
imp 4182 4189
+ 2053 4136
= 4191 8
+ 1361 2053
+ 692 4136
+ 4193 4194
= 4195 4011
imp 4192 4196
imp 4182 4197
all 4198
= 4181 20
+ 2064 4148
= 4201 8
+ 1361 2064
+ 692 4148
+ 4203 4204
= 4205 251
imp 4202 4206
imp 4200 4207
all 4208
all 4209
+ 4161 113
= 4211 8
+ 1361 4161
+ 4213 4069
= 4214 251
imp 4212 4215
imp 4200 4216
all 4217
all 4218
all 4219
+ 1361 128
+ 4221 4069
= 4222 251
imp 245 4223
imp 4200 4224
all 4225
all 4226
all 4227
all 4228
+ 282 241
= 4230 20
+ 4221 249
= 4232 251
imp 245 4233
imp 4231 4234
all 4235
all 4236
all 4237
all 4238
all 4239
spec 260 282 313
spec 4240 327 4241
spec 4229 2036 4242
spec 4220 4118 4243
spec 4210 333 4244
spec 4199 504 4245
spec 4190 8 4246
= 4181 0
spec 815 327 816
subst 4248 2751 333 2812 4249
mp 4182 4247 4250
+ 692 1
+ 3062 4252
= 4253 693
imp 987 4254
imp 4053 4255
= 4253 701
imp 993 4257
imp 4053 4258
all 4259
= 4253 251
imp 993 4261
imp 4063 4262
all 4263
all 4264
+ 3062 4069
= 4266 251
imp 713 4267
imp 4063 4268
all 4269
all 4270
all 4271
spec 4084 282 4085
spec 4272 1 4273
spec 4265 327 4274
spec 4260 282 4275
spec 4256 20 4276
mp 4053 4277 4091
mp 987 4278 1008
mp 4180 4251 4279
mp 4123 4178 4280
= 350 4120
= 349 4116
+ 3920 4124
= 336 4284
= 337 0
+ 4284 0
= 338 4287
imp 4286 4288
imp 4285 4289
= 373 8
= 375 0
= 376 11
imp 4292 4293
imp 4291 4294
all 4295
= 404 8
+ 404 20
= 4298 11
imp 213 4299
imp 4297 4300
all 4301
all 4302
spec 220 349 313
spec 4303 350 4304
spec 4296 4116 4305
spec 4290 4120 4306
= 336 0
+ 1361 4115
* 489 0
+ 4310 3269
+ 4309 4311
+ 4115 3269
= 4313 4115
+ 282 489
= 4315 495
+ 4124 3276
= 4317 4124
+ 1361 4124
+ 4310 3276
+ 4319 4320
= 4321 4129
imp 4318 4322
imp 4316 4323
+ 4135 3285
= 4325 8
+ 1361 4135
+ 4310 3285
+ 4327 4328
= 4329 546
imp 4326 4330
imp 4316 4331
all 4332
= 4315 20
+ 4147 3296
= 4335 8
+ 1361 4147
+ 4310 3296
+ 4337 4338
= 4339 251
imp 4336 4340
imp 4334 4341
all 4342
all 4343
+ 1361 4162
+ 4310 113
+ 4345 4346
= 4347 251
imp 4164 4348
imp 4334 4349
all 4350
all 4351
all 4352
+ 4221 4346
= 4354 251
imp 245 4355
imp 4334 4356
all 4357
all 4358
all 4359
all 4360
spec 4240 489 4241
spec 4361 4115 4362
spec 4353 3269 4363
spec 4344 495 4364
spec 4333 4115 4365
spec 4324 0 4366
= 4315 0
+ 489 282
= 4369 0
+ 489 281
s 4371
= 4372 177
= 4371 0
+ 489 280
s 4375
= 4376 177
= 4375 0
+ 489 279
s 4379
= 4380 177
= 4379 0
+ 489 278
s 4383
= 4384 177
= 4383 0
+ 489 57
s 4387
= 4388 177
= 4387 0
+ 489 1
s 4391
= 4392 177
spec 3 489 313
refl 4392
law 4395
subst 4393 4391 489 4394 4396
addS 489 1
law 4398
subst 4390 4392 490 4397 4399
refl 4388
law 4401
subst 4389 4387 490 4400 4402
addS 489 57
law 4404
subst 4386 4388 491 4403 4405
refl 4384
law 4407
subst 4385 4383 491 4406 4408
addS 489 278
law 4410
subst 4382 4384 492 4409 4411
refl 4380
law 4413
subst 4381 4379 492 4412 4414
addS 489 279
law 4416
subst 4378 4380 493 4415 4417
refl 4376
law 4419
subst 4377 4375 493 4418 4420
addS 489 280
law 4422
subst 4374 4376 494 4421 4423
refl 4372
law 4425
subst 4373 4371 494 4424 4426
addS 489 281
law 4428
subst 4370 4372 495 4427 4429
spec 815 489 816
subst 4368 4369 495 4430 4431
mp 4316 4367 4432
+ 2036 856
= 4434 2036
+ 2044 865
= 4436 2044
+ 4185 3351
= 4438 4185
imp 4437 4439
imp 987 4440
+ 2053 876
= 4442 8
+ 4193 3358
+ 1361 8
= 4444 4445
imp 4443 4446
imp 987 4447
all 4448
= 986 20
+ 2064 890
= 4451 8
+ 4203 3366
= 4453 251
imp 4452 4454
imp 4450 4455
all 4456
all 4457
+ 4213 651
= 4459 251
imp 4212 4460
imp 4450 4461
all 4462
all 4463
all 4464
+ 4221 651
= 4466 251
imp 245 4467
imp 4450 4468
all 4469
all 4470
all 4471
all 4472
spec 4240 1 4241
spec 4473 2036 4474
spec 4465 856 4475
spec 4458 282 4476
spec 4449 2036 4477
spec 4441 8 4478
mp 987 4479 1008
+ 3062 988
= 4481 3062
imp 987 4482
imp 863 4483
= 4481 883
imp 993 4485
imp 863 4486
all 4487
= 4481 251
imp 993 4489
imp 888 4490
all 4491
all 4492
+ 3062 651
= 4494 251
imp 713 4495
imp 888 4496
all 4497
all 4498
all 4499
spec 920 282 921
spec 4500 1 4501
spec 4493 1 4502
spec 4488 282 4503
spec 4484 20 4504
mp 863 4505 927
mp 987 4506 1008
mp 4435 4480 4507
mp 4314 4433 4508
= 348 4311
= 346 4309
+ 4114 4124
= 317 4512
= 335 0
+ 4512 0
= 336 4515
imp 4514 4516
imp 4513 4517
= 370 8
= 372 0
= 373 11
imp 4520 4521
imp 4519 4522
all 4523
= 402 8
+ 402 20
= 4526 11
imp 213 4527
imp 4525 4528
all 4529
all 4530
spec 220 346 313
spec 4531 348 4532
spec 4524 4309 4533
spec 4518 4311 4534
= 317 0
* 282 345
* 282 316
= 4538 0
+ 1829 1386
+ 61 4540
* 282 4541
* 282 4540
= 4543 4115
+ 1609 1395
* 282 4545
= 4546 4124
+ 61 4545
* 282 4548
= 4549 4319
imp 4547 4550
imp 1140 4551
+ 1618 1407
* 282 4553
= 4554 8
+ 61 4553
* 282 4556
= 4557 4445
imp 4555 4558
imp 1140 4559
all 4560
= 1139 20
+ 1628 1420
* 282 4563
= 4564 8
+ 61 4563
* 282 4566
= 4567 251
imp 4565 4568
imp 4562 4569
all 4570
all 4571
* 282 1726
= 4573 251
imp 1082 4574
imp 4562 4575
all 4576
all 4577
all 4578
spec 1099 57 1100
spec 4579 4540 4580
spec 4572 282 4581
spec 4561 4115 4582
spec 4552 0 4583
mp 1140 4584 1340
* 282 1386
= 4586 2036
* 282 1395
= 4588 2044
+ 61 1395
* 282 4590
= 4591 4185
imp 4589 4592
imp 1140 4593
* 282 1407
= 4595 8
+ 61 1407
* 282 4597
= 4598 4445
imp 4596 4599
imp 1140 4600
all 4601
* 282 1420
= 4603 8
+ 61 1420
* 282 4605
= 4606 251
imp 4604 4607
imp 4562 4608
all 4609
all 4610
spec 4579 1386 4580
spec 4611 282 4612
spec 4602 2036 4613
spec 4594 8 4614
mp 1140 4615 1340
* 282 1502
= 4617 3062
imp 1140 4618
imp 1049 4619
= 4617 883
imp 1148 4621
imp 1049 4622
all 4623
= 4617 251
imp 1148 4625
imp 1069 4626
all 4627
all 4628
spec 1089 57 1101
spec 4629 1 4630
spec 4624 282 4631
spec 4620 20 4632
mp 1049 4633 1106
mp 1140 4634 1340
mp 4587 4616 4635
mp 4544 4585 4636
= 345 4541
= 316 0
= 4538 1361
imp 4639 4640
imp 1238 4641
= 369 0
* 282 369
= 4644 65
imp 4643 4645
imp 1365 4646
all 4647
spec 1377 345 1378
spec 4648 282 4649
spec 4642 4541 4650
mp 1238 4651 1343
+ 61 1830
+ 4653 1388
+ 1830 1387
= 4655 4540
+ 1837 1396
= 4657 4545
+ 61 1837
+ 4659 1401
= 4660 4548
imp 4658 4661
imp 1499 4662
+ 1845 1408
= 4664 8
+ 61 1845
+ 4666 1413
+ 61 8
= 4667 4668
imp 4665 4669
imp 1499 4670
all 4671
= 1498 20
+ 1855 1421
= 4674 8
+ 61 1855
+ 4676 1426
= 4677 251
imp 4675 4678
imp 4673 4679
all 4680
all 4681
+ 1640 3307
+ 4683 113
= 4684 8
+ 61 4683
+ 4686 651
= 4687 251
imp 4685 4688
imp 4673 4689
all 4690
all 4691
all 4692
+ 61 128
+ 4694 651
= 4695 251
imp 245 4696
imp 4673 4697
all 4698
all 4699
all 4700
all 4701
+ 57 241
= 4703 20
+ 4694 249
= 4705 251
imp 245 4706
imp 4704 4707
all 4708
all 4709
all 4710
all 4711
all 4712
spec 260 57 313
spec 4713 1 4714
spec 4702 1830 4715
spec 4693 1387 4716
spec 4682 57 4717
spec 4672 4540 4718
spec 4663 0 4719
mp 1499 4720 1545
+ 856 1386
= 4722 1386
+ 865 1395
= 4724 1395
+ 1896 1457
= 4726 4590
imp 4725 4727
imp 1499 4728
+ 876 1407
= 4730 8
+ 1903 1465
= 4732 4668
imp 4731 4733
imp 1499 4734
all 4735
+ 890 1420
= 4737 8
+ 1912 1474
= 4739 251
imp 4738 4740
imp 4673 4741
all 4742
all 4743
+ 61 3307
+ 4745 651
= 4746 251
imp 3374 4747
imp 4673 4748
all 4749
all 4750
all 4751
spec 4702 856 4715
spec 4752 1386 4753
spec 4744 57 4754
spec 4736 1386 4755
spec 4729 8 4756
mp 1499 4757 1545
+ 1 57
= 4759 57
+ 988 1502
= 4761 1502
imp 4760 4762
imp 863 4763
= 4759 8
= 4761 883
imp 4765 4766
imp 863 4767
all 4768
= 4761 251
imp 4765 4770
imp 888 4771
all 4772
all 4773
spec 3413 57 3414
spec 4774 1 4775
spec 4769 57 4776
spec 4764 20 4777
mp 863 4778 927
spec 6 57 313
mp 4760 4779 4780
mp 4723 4758 4781
mp 4656 4721 4782
= 11 4653
+ 1829 1837
= 21 4785
+ 4785 0
= 316 4787
imp 1576 4788
imp 4786 4789
= 214 8
= 369 11
imp 1576 4792
imp 4791 4793
all 4794
+ 244 20
= 4796 11
imp 213 4797
imp 245 4798
all 4799
all 4800
spec 220 11 313
spec 4801 57 4802
spec 4795 4653 4803
spec 4790 1388 4804
= 21 0
+ 1831 3449
+ 1830 3269
= 4808 1830
+ 1837 3276
= 4810 1837
+ 1840 3455
= 4812 4659
imp 4811 4813
imp 4760 4814
+ 1845 3285
= 4816 8
+ 1848 3462
= 4818 4668
imp 4817 4819
imp 4760 4820
all 4821
= 4759 20
+ 1855 3296
= 4824 8
+ 1858 3471
= 4826 251
imp 4825 4827
imp 4823 4828
all 4829
all 4830
+ 54 4683
+ 4832 1726
= 4833 251
imp 4685 4834
imp 4823 4835
all 4836
all 4837
all 4838
+ 584 1726
= 4840 251
imp 245 4841
imp 4823 4842
all 4843
all 4844
all 4845
all 4846
spec 603 57 604
spec 4847 1830 4848
spec 4839 3269 4849
spec 4831 57 4850
spec 4822 1830 4851
spec 4815 0 4852
mp 4760 4853 4780
+ 856 856
= 4855 856
+ 865 865
= 4857 865
+ 1896 3351
= 4859 1896
imp 4858 4860
imp 1499 4861
+ 876 876
= 4863 8
+ 1903 3358
= 4865 4668
imp 4864 4866
imp 1499 4867
all 4868
+ 890 890
= 4870 8
+ 1912 3366
= 4872 251
imp 4871 4873
imp 4673 4874
all 4875
all 4876
spec 4752 856 4753
spec 4877 57 4878
spec 4869 856 4879
spec 4862 8 4880
mp 1499 4881 1545
+ 988 988
= 4883 988
imp 863 4884
imp 863 4885
= 862 8
= 4883 883
imp 4887 4888
imp 863 4889
all 4890
= 4883 251
imp 4887 4892
imp 888 4893
all 4894
all 4895
spec 3413 1 3414
spec 4896 1 4897
spec 4891 1 4898
spec 4886 20 4899
mp 863 4900 927
mp 863 4901 927
mp 4856 4882 4902
mp 4809 4854 4903
= 20 1977
+ 1977 0
= 21 4906
imp 105 4907
imp 4905 4908
= 128 8
= 134 11
imp 213 4911
imp 4910 4912
all 4913
all 4914
spec 220 8 313
spec 4915 0 4916
spec 218 1831 4917
spec 4909 3449 4918
mp 1955 4919 2022
mp 3541 4920 3581
subst 4806 4807 4653 4904 4921
mp 4784 4805 4922
mp 1550 4923 1607
subst 4639 4654 4541 4783 4924
mp 4638 4652 4925
subst 4539 4542 4309 4637 4926
* 316 0
* 0 316
= 4928 4929
spec 72 345 313
spec 4930 282 4931
subst 4536 4537 4309 4927 4932
mp 4511 4535 4933
* 334 347
* 334 318
= 4936 0
+ 347 3269
* 334 4938
* 334 3269
= 4940 3269
* 334 279
= 4942 489
* 334 3276
= 4944 3276
+ 347 3276
* 334 4946
= 4947 4320
imp 4945 4948
imp 4943 4949
* 334 3285
= 4951 8
+ 347 3285
* 334 4953
+ 4310 8
= 4954 4955
imp 4952 4956
imp 4943 4957
all 4958
= 4942 20
* 334 3296
= 4961 8
+ 347 3296
* 334 4963
= 4964 251
imp 4962 4965
imp 4960 4966
all 4967
all 4968
* 334 1159
= 4970 251
imp 1865 4971
imp 4960 4972
all 4973
all 4974
all 4975
spec 1881 279 1882
spec 4976 3269 4977
spec 4969 489 4978
spec 4959 3269 4979
spec 4950 0 4980
= 4942 0
* 334 278
+ 4983 334
= 4984 0
+ 457 334
= 4986 0
+ 457 333
s 4988
= 4989 177
= 4988 0
+ 457 332
s 4992
= 4993 177
= 4992 0
+ 457 331
s 4996
= 4997 177
= 4996 0
+ 457 330
s 5000
= 5001 177
= 5000 0
+ 457 329
s 5004
= 5005 177
= 5004 0
+ 457 328
s 5008
= 5009 177
= 5008 0
+ 457 327
s 5012
= 5013 177
= 5012 0
+ 457 326
s 5016
= 5017 177
= 5016 0
+ 457 325
s 5020
= 5021 177
= 5020 0
+ 457 324
s 5024
= 5025 177
= 5024 0
+ 457 323
s 5028
= 5029 177
= 5028 0
+ 457 322
s 5032
= 5033 177
= 5032 0
+ 457 321
s 5036
= 5037 177
= 5036 0
+ 457 320
s 5040
= 5041 177
= 5040 0
+ 457 319
s 5044
= 5045 177
= 5044 0
+ 457 285
s 5048
= 5049 177
= 5048 0
+ 457 284
s 5052
= 5053 177
= 5052 0
+ 457 283
s 5056
= 5057 177
= 5056 0
+ 457 282
s 5060
= 5061 177
= 5060 0
+ 457 281
s 5064
= 5065 177
= 5064 0
+ 457 280
s 5068
= 5069 177
= 5068 0
+ 457 279
s 5072
= 5073 177
= 5072 0
+ 457 278
s 5076
= 5077 177
= 5076 0
+ 457 57
s 5080
= 5081 177
= 5080 0
+ 457 1
s 5084
= 5085 177
spec 3 457 313
refl 5085
law 5088
subst 5086 5084 457 5087 5089
addS 457 1
law 5091
subst 5083 5085 458 5090 5092
refl 5081
law 5094
subst 5082 5080 458 5093 5095
addS 457 57
law 5097
subst 5079 5081 459 5096 5098
refl 5077
law 5100
subst 5078 5076 459 5099 5101
addS 457 278
law 5103
subst 5075 5077 460 5102 5104
refl 5073
law 5106
subst 5074 5072 460 5105 5107
addS 457 279
law 5109
subst 5071 5073 468 5108 5110
refl 5069
law 5112
subst 5070 5068 468 5111 5113
addS 457 280
law 5115
subst 5067 5069 469 5114 5116
refl 5065
law 5118
subst 5066 5064 469 5117 5119
addS 457 281
law 5121
subst 5063 5065 470 5120 5122
refl 5061
law 5124
subst 5062 5060 470 5123 5125
addS 457 282
law 5127
subst 5059 5061 471 5126 5128
refl 5057
law 5130
subst 5058 5056 471 5129 5131
addS 457 283
law 5133
subst 5055 5057 472 5132 5134
refl 5053
law 5136
subst 5054 5052 472 5135 5137
addS 457 284
law 5139
subst 5051 5053 473 5138 5140
refl 5049
law 5142
subst 5050 5048 473 5141 5143
addS 457 285
law 5145
subst 5047 5049 474 5144 5146
refl 5045
law 5148
subst 5046 5044 474 5147 5149
addS 457 319
law 5151
subst 5043 5045 475 5150 5152
refl 5041
law 5154
subst 5042 5040 475 5153 5155
addS 457 320
law 5157
subst 5039 5041 476 5156 5158
refl 5037
law 5160
subst 5038 5036 476 5159 5161
addS 457 321
law 5163
subst 5035 5037 477 5162 5164
refl 5033
law 5166
subst 5034 5032 477 5165 5167
addS 457 322
law 5169
subst 5031 5033 478 5168 5170
refl 5029
law 5172
subst 5030 5028 478 5171 5173
addS 457 323
law 5175
subst 5027 5029 479 5174 5176
refl 5025
law 5178
subst 5026 5024 479 5177 5179
addS 457 324
law 5181
subst 5023 5025 480 5180 5182
refl 5021
law 5184
subst 5022 5020 480 5183 5185
addS 457 325
law 5187
subst 5019 5021 481 5186 5188
refl 5017
law 5190
subst 5018 5016 481 5189 5191
addS 457 326
law 5193
subst 5015 5017 482 5192 5194
refl 5013
law 5196
subst 5014 5012 482 5195 5197
addS 457 327
law 5199
subst 5011 5013 483 5198 5200
refl 5009
law 5202
subst 5010 5008 483 5201 5203
addS 457 328
law 5205
subst 5007 5009 484 5204 5206
refl 5005
law 5208
subst 5006 5004 484 5207 5209
addS 457 329
law 5211
subst 5003 5005 485 5210 5212
refl 5001
law 5214
subst 5002 5000 485 5213 5215
addS 457 330
law 5217
subst 4999 5001 486 5216 5218
refl 4997
law 5220
subst 4998 4996 486 5219 5221
addS 457 331
law 5223
subst 4995 4997 487 5222 5224
refl 4993
law 5226
subst 4994 4992 487 5225 5227
addS 457 332
law 5229
subst 4991 4993 488 5228 5230
refl 4989
law 5232
subst 4990 4988 488 5231 5233
addS 457 333
law 5235
subst 4987 4989 489 5234 5236
= 4983 457
= 334 0
+ 457 0
= 4984 5240
imp 5239 5241
imp 5238 5242
= 4983 8
= 4984 11
imp 5239 5245
imp 5244 5246
all 5247
+ 4983 20
= 5249 11
imp 213 5250
imp 5244 5251
all 5252
all 5253
spec 220 4983 313
spec 5254 334 5255
spec 5248 457 5256
spec 5243 334 5257
= 4983 0
+ 1892 334
= 5260 0
+ 334 334
= 5262 0
+ 334 333
s 5264
= 5265 177
= 5264 0
+ 334 332
s 5268
= 5269 177
= 5268 0
+ 334 331
s 5272
= 5273 177
= 5272 0
+ 334 330
s 5276
= 5277 177
= 5276 0
+ 334 329
s 5280
= 5281 177
= 5280 0
+ 334 328
s 5284
= 5285 177
= 5284 0
+ 334 327
s 5288
= 5289 177
= 5288 0
+ 334 326
s 5292
= 5293 177
= 5292 0
+ 334 325
s 5296
= 5297 177
= 5296 0
+ 334 324
s 5300
= 5301 177
= 5300 0
+ 334 323
s 5304
= 5305 177
= 5304 0
+ 334 322
s 5308
= 5309 177
= 5308 0
+ 334 321
s 5312
= 5313 177
= 5312 0
+ 334 320
s 5316
= 5317 177
= 5316 0
+ 334 319
s 5320
= 5321 177
= 5320 0
+ 334 285
s 5324
= 5325 177
= 5324 0
+ 334 284
s 5328
= 5329 177
= 5328 0
+ 334 283
s 5332
= 5333 177
= 5332 0
+ 334 282
s 5336
= 5337 177
= 5336 0
+ 334 281
s 5340
= 5341 177
= 5340 0
+ 334 280
s 5344
= 5345 177
= 5344 0
+ 334 279
s 5348
= 5349 177
= 5348 0
+ 334 278
s 5352
= 5353 177
= 5352 0
+ 334 57
s 5356
= 5357 177
= 5356 0
s 615
= 5360 177
refl 5360
law 5362
subst 5361 615 334 686 5363
addS 334 1
law 5365
subst 5359 5360 433 5364 5366
refl 5357
law 5368
subst 5358 5356 433 5367 5369
addS 334 57
law 5371
subst 5355 5357 434 5370 5372
refl 5353
law 5374
subst 5354 5352 434 5373 5375
addS 334 278
law 5377
subst 5351 5353 435 5376 5378
refl 5349
law 5380
subst 5350 5348 435 5379 5381
addS 334 279
law 5383
subst 5347 5349 436 5382 5384
refl 5345
law 5386
subst 5346 5344 436 5385 5387
addS 334 280
law 5389
subst 5343 5345 437 5388 5390
refl 5341
law 5392
subst 5342 5340 437 5391 5393
addS 334 281
law 5395
subst 5339 5341 438 5394 5396
refl 5337
law 5398
subst 5338 5336 438 5397 5399
addS 334 282
law 5401
subst 5335 5337 439 5400 5402
refl 5333
law 5404
subst 5334 5332 439 5403 5405
addS 334 283
law 5407
subst 5331 5333 440 5406 5408
refl 5329
law 5410
subst 5330 5328 440 5409 5411
addS 334 284
law 5413
subst 5327 5329 441 5412 5414
refl 5325
law 5416
subst 5326 5324 441 5415 5417
addS 334 285
law 5419
subst 5323 5325 442 5418 5420
refl 5321
law 5422
subst 5322 5320 442 5421 5423
addS 334 319
law 5425
subst 5319 5321 443 5424 5426
refl 5317
law 5428
subst 5318 5316 443 5427 5429
addS 334 320
law 5431
subst 5315 5317 444 5430 5432
refl 5313
law 5434
subst 5314 5312 444 5433 5435
addS 334 321
law 5437
subst 5311 5313 445 5436 5438
refl 5309
law 5440
subst 5310 5308 445 5439 5441
addS 334 322
law 5443
subst 5307 5309 446 5442 5444
refl 5305
law 5446
subst 5306 5304 446 5445 5447
addS 334 323
law 5449
subst 5303 5305 447 5448 5450
refl 5301
law 5452
subst 5302 5300 447 5451 5453
addS 334 324
law 5455
subst 5299 5301 448 5454 5456
refl 5297
law 5458
subst 5298 5296 448 5457 5459
addS 334 325
law 5461
subst 5295 5297 449 5460 5462
refl 5293
law 5464
subst 5294 5292 449 5463 5465
addS 334 326
law 5467
subst 5291 5293 450 5466 5468
refl 5289
law 5470
subst 5290 5288 450 5469 5471
addS 334 327
law 5473
subst 5287 5289 451 5472 5474
refl 5285
law 5476
subst 5286 5284 451 5475 5477
addS 334 328
law 5479
subst 5283 5285 452 5478 5480
refl 5281
law 5482
subst 5282 5280 452 5481 5483
addS 334 329
law 5485
subst 5279 5281 453 5484 5486
refl 5277
law 5488
subst 5278 5276 453 5487 5489
addS 334 330
law 5491
subst 5275 5277 454 5490 5492
refl 5273
law 5494
subst 5274 5272 454 5493 5495
addS 334 331
law 5497
subst 5271 5273 455 5496 5498
refl 5269
law 5500
subst 5270 5268 455 5499 5501
addS 334 332
law 5503
subst 5267 5269 456 5502 5504
refl 5265
law 5506
subst 5266 5264 456 5505 5507
addS 334 333
law 5509
subst 5263 5265 457 5508 5510
+ 334 0
= 5260 5512
imp 5239 5513
imp 1893 5514
= 1892 8
= 5260 11
imp 5239 5517
imp 5516 5518
all 5519
+ 1892 20
= 5521 11
imp 213 5522
imp 5516 5523
all 5524
all 5525
spec 220 1892 313
spec 5526 334 5527
spec 5520 334 5528
spec 5515 334 5529
mp 1893 5530 1931
mp 1956 5531 1975
subst 5261 5262 457 5511 5532
mulS 334 57
law 5534
subst 5259 5260 457 5533 5535
mp 5238 5258 5536
mp 1956 5537 1975
subst 4985 4986 489 5237 5538
mulS 334 278
law 5540
subst 4982 4984 489 5539 5541
mp 4943 4981 5542
* 334 3351
= 5544 3351
imp 1895 5545
imp 1836 5546
* 334 3358
= 5548 883
imp 1902 5549
imp 1836 5550
all 5551
* 334 3366
= 5553 251
imp 1911 5554
imp 1854 5555
all 5556
all 5557
spec 1872 856 1883
spec 5558 1 5559
spec 5552 856 5560
spec 5547 8 5561
mp 1836 5562 1888
mp 1891 5563 1952
mp 4941 5543 5564
= 347 4938
= 318 0
= 4936 619
imp 5567 5568
imp 1956 5569
= 371 0
* 334 371
= 5572 65
imp 5571 5573
imp 1960 5574
all 5575
spec 1969 347 1970
spec 5576 334 5577
spec 5570 4938 5578
mp 1956 5579 1975
* 279 3449
* 279 3269
= 5582 3269
* 279 3276
= 5584 3276
* 279 3455
= 5586 4946
imp 5585 5587
imp 1709 5588
* 279 3285
= 5590 8
* 279 3462
= 5592 1509
imp 5591 5593
imp 1709 5594
all 5595
* 279 3296
= 5597 8
* 279 3471
= 5599 251
imp 5598 5600
imp 1720 5601
all 5602
all 5603
spec 1733 3269 1734
spec 5604 279 5605
spec 5596 3269 5606
spec 5589 0 5607
mp 1709 5608 1739
* 279 856
= 5610 856
* 279 865
= 5612 865
* 279 3351
= 5614 3351
imp 5613 5615
imp 1617 5616
* 279 876
= 5618 8
* 279 3358
= 5620 883
imp 5619 5621
imp 1617 5622
all 5623
* 279 890
= 5625 8
* 279 3366
= 5627 251
imp 5626 5628
imp 1639 5629
all 5630
all 5631
spec 1659 856 1670
spec 5632 1 5633
spec 5624 856 5634
spec 5617 8 5635
mp 1617 5636 1675
* 279 988
= 5638 988
imp 1617 5639
imp 1617 5640
= 5638 883
imp 1715 5642
imp 1617 5643
all 5644
= 5638 251
imp 1715 5646
imp 1639 5647
all 5648
all 5649
spec 1659 1 1670
spec 5650 1 5651
spec 5645 1 5652
spec 5641 20 5653
mp 1617 5654 1675
mp 1617 5655 1675
mp 5611 5637 5656
mp 5583 5609 5657
= 318 347
imp 105 5659
imp 1745 5660
spec 1760 0 1761
spec 1759 279 5662
spec 5661 3449 5663
mp 1745 5664 1766
mp 3541 5665 3581
subst 5567 5581 4938 5658 5666
mp 5566 5580 5667
subst 4937 4939 4311 5565 5668
* 318 0
* 0 318
= 5670 5671
spec 72 347 313
spec 5672 334 5673
subst 4514 4935 4311 5669 5674
mp 4510 4934 5675
subst 4308 4312 4116 4509 5676
mp 4283 4307 5677
* 285 310
* 285 290
= 5680 0
* 278 8
* 278 20
+ 5683 1
+ 5682 5684
+ 54 5685
* 285 5686
* 285 5685
= 5688 4119
* 278 113
+ 5690 1
+ 5683 5691
* 285 5692
= 5693 4126
+ 54 5692
* 285 5695
= 5696 4130
imp 5694 5697
imp 3022 5698
* 278 128
+ 5700 1
+ 5690 5701
* 285 5702
= 5703 8
+ 54 5702
* 285 5705
= 5706 883
imp 5704 5707
imp 3022 5708
all 5709
* 278 241
+ 5711 1
+ 5700 5712
* 285 5713
= 5714 8
+ 54 5713
* 285 5716
= 5717 251
imp 5715 5718
imp 3038 5719
all 5720
all 5721
spec 3054 5685 3055
spec 5722 1 5723
spec 5710 4119 5724
spec 5699 0 5725
mp 3022 5726 3060
* 285 5684
= 5728 4118
* 285 5691
= 5730 4125
* 278 0
+ 5732 5691
* 285 5733
= 5734 4186
imp 5731 5735
imp 2831 5736
* 285 5701
= 5738 8
+ 5732 5701
* 285 5740
= 5741 701
imp 5739 5742
imp 2831 5743
all 5744
= 2738 20
* 285 5712
= 5747 8
+ 5732 5712
* 285 5749
= 5750 251
imp 5748 5751
imp 5746 5752
all 5753
all 5754
+ 5732 113
* 285 5756
= 5757 251
imp 2076 5758
imp 5746 5759
all 5760
all 5761
all 5762
spec 2094 278 2095
spec 5763 5684 5764
spec 5755 327 5765
spec 5745 4118 5766
spec 5737 8 5767
mp 2831 5768 2975
+ 5732 1
* 285 5770
= 5771 4252
imp 3022 5772
imp 2831 5773
= 5771 701
imp 3523 5775
imp 2831 5776
all 5777
= 5771 251
imp 3523 5779
imp 5746 5780
all 5781
all 5782
spec 5763 1 5764
spec 5783 327 5784
spec 5778 1 5785
spec 5774 20 5786
mp 2831 5787 2975
mp 3022 5788 3060
mp 5729 5769 5789
mp 5689 5727 5790
= 310 5686
= 290 0
= 5680 311
imp 5793 5794
imp 2197 5795
= 374 0
* 285 374
= 5798 65
imp 5797 5799
imp 3089 5800
all 5801
spec 3100 310 3101
spec 5802 285 5803
spec 5796 5686 5804
mp 2197 5805 2970
+ 1829 1610
+ 54 5807
* 278 5808
* 278 5807
= 5810 5685
* 278 1
= 5812 1
+ 1609 1619
* 278 5814
= 5815 5692
+ 54 5814
* 278 5817
= 5818 5695
imp 5816 5819
imp 5813 5820
+ 1618 1629
* 278 5822
= 5823 8
+ 54 5822
* 278 5825
= 5826 883
imp 5824 5827
imp 5813 5828
all 5829
= 5812 20
+ 1628 1641
* 278 5832
= 5833 8
+ 54 5832
* 278 5835
= 5836 251
imp 5834 5837
imp 5831 5838
all 5839
all 5840
= 5690 8
* 278 651
= 5843 251
imp 5842 5844
imp 5831 5845
all 5846
all 5847
all 5848
= 5700 20
* 278 267
= 5851 251
imp 5842 5852
imp 5850 5853
all 5854
all 5855
all 5856
all 5857
spec 276 278 313
spec 5858 1 5859
spec 5849 5807 5860
spec 5841 1 5861
spec 5830 5685 5862
spec 5821 0 5863
spec 52 278 313
mp 5813 5864 5865
* 278 1610
= 5867 5684
* 278 57
= 5869 278
* 278 1619
= 5871 5691
+ 61 1619
* 278 5873
= 5874 5733
imp 5872 5875
imp 5870 5876
* 278 1629
= 5878 8
+ 61 1629
* 278 5880
+ 5732 8
= 5881 5882
imp 5879 5883
imp 5870 5884
all 5885
= 5869 20
* 278 1641
= 5888 8
+ 61 1641
* 278 5890
= 5891 251
imp 5889 5892
imp 5887 5893
all 5894
all 5895
* 278 1726
= 5897 251
imp 5842 5898
imp 5887 5899
all 5900
all 5901
all 5902
spec 5858 57 5859
spec 5903 1610 5904
spec 5896 278 5905
spec 5886 5684 5906
spec 5877 8 5907
spec 59 278 313
mp 5870 5908 5909
* 278 1710
= 5911 5770
imp 5813 5912
imp 5870 5913
= 5812 8
= 5911 5882
imp 5915 5916
imp 5870 5917
all 5918
= 5911 251
imp 5915 5920
imp 5887 5921
all 5922
all 5923
spec 5903 1 5904
spec 5924 278 5925
spec 5919 1 5926
spec 5914 20 5927
mp 5870 5928 5909
mp 5813 5929 5865
mp 5868 5910 5930
mp 5811 5866 5931
= 21 5808
= 278 278
= 214 0
= 290 5732
imp 5935 5936
imp 5934 5937
= 278 8
= 244 0
= 374 65
imp 5940 5941
imp 5939 5942
all 5943
= 5683 65
imp 213 5945
imp 5939 5946
all 5947
all 5948
spec 238 278 313
spec 5949 21 5950
spec 5944 278 5951
spec 5938 5808 5952
refl 278
law 5954
mp 5934 5953 5955
+ 1612 1831
+ 1611 1830
= 5958 5807
+ 1620 1837
= 5960 5814
+ 1623 1840
= 5962 5817
imp 5961 5963
imp 863 5964
+ 1630 1845
= 5966 8
+ 1633 1848
= 5968 883
imp 5967 5969
imp 863 5970
all 5971
+ 1642 1855
= 5973 8
+ 1645 1858
= 5975 251
imp 5974 5976
imp 888 5977
all 5978
all 5979
* 57 240
+ 5981 1
+ 556 5982
+ 5983 113
= 5984 8
+ 54 5983
+ 5986 651
= 5987 251
imp 5985 5988
imp 888 5989
all 5990
all 5991
all 5992
spec 920 1611 921
spec 5993 1830 5994
spec 5980 1 5995
spec 5972 5807 5996
spec 5965 0 5997
mp 863 5998 927
+ 1610 856
= 6000 1610
+ 1619 865
= 6002 1619
+ 1681 1896
= 6004 5873
imp 6003 6005
imp 4760 6006
+ 1629 876
= 6008 8
+ 1688 1903
= 6010 4668
imp 6009 6011
imp 4760 6012
all 6013
+ 1641 890
= 6015 8
+ 1696 1912
= 6017 251
imp 6016 6018
imp 4823 6019
all 6020
all 6021
+ 5982 113
= 6023 8
+ 54 5982
+ 6025 1726
= 6026 251
imp 6024 6027
imp 4823 6028
all 6029
all 6030
all 6031
spec 4847 1610 4848
spec 6032 856 6033
spec 6022 57 6034
spec 6014 1610 6035
spec 6007 8 6036
mp 4760 6037 4780
+ 1710 988
= 6039 1710
imp 863 6040
imp 1499 6041
= 6039 4668
imp 4887 6043
imp 1499 6044
all 6045
= 6039 251
imp 4887 6047
imp 4673 6048
all 6049
all 6050
+ 1710 651
= 6052 251
imp 3406 6053
imp 4673 6054
all 6055
all 6056
all 6057
spec 4702 1 4715
spec 6058 1 6059
spec 6051 57 6060
spec 6046 1 6061
spec 6042 20 6062
mp 1499 6063 1545
mp 863 6064 927
mp 6001 6038 6065
mp 5959 5999 6066
= 113 1768
+ 1768 0
= 214 6069
imp 213 6070
imp 6068 6071
= 244 11
imp 1746 6073
imp 4910 6074
all 6075
= 241 8
+ 241 20
= 6078 11
imp 213 6079
imp 6077 6080
all 6081
all 6082
spec 220 20 313
spec 6083 8 6084
spec 6076 1612 6085
spec 6072 1831 6086
mp 1744 6087 1812
mp 1955 6088 2022
subst 5935 5957 5808 6067 6089
mp 5933 5956 6090
subst 5793 5809 5686 5932 6091
mp 5792 5806 6092
subst 5681 5687 4120 5791 6093
* 290 0
* 0 290
= 6095 6096
spec 72 310 313
spec 6097 285 6098
subst 4286 5679 4120 6094 6099
mp 4282 5678 6100
subst 4100 4121 3952 4281 6101
mp 4099 4113 6102
subst 3950 3953 3627 4098 6103
spec 223 351 313
subst 3947 3948 3627 6104 6105
mp 3919 3946 6106
+ 507 3628
+ 54 6108
+ 6109 1831
+ 6108 1830
= 6111 3629
+ 225 3639
+ 6113 1837
= 6114 3640
+ 54 6113
+ 6116 1840
= 6117 3644
imp 6115 6118
imp 863 6119
+ 520 3652
+ 6121 1845
= 6122 8
+ 54 6121
+ 6124 1848
= 6125 883
imp 6123 6126
imp 863 6127
all 6128
+ 538 3667
+ 6130 1855
= 6131 8
+ 54 6130
+ 6133 1858
= 6134 251
imp 6132 6135
imp 888 6136
all 6137
all 6138
+ 1434 460
+ 556 6140
+ 6141 113
= 6142 8
+ 54 6141
+ 6144 651
= 6145 251
imp 6143 6146
imp 888 6147
all 6148
all 6149
all 6150
spec 920 6108 921
spec 6151 1830 6152
spec 6139 1 6153
spec 6129 3629 6154
spec 6120 0 6155
mp 863 6156 927
+ 3628 856
= 6158 3628
+ 3639 865
= 6160 3639
+ 54 3639
+ 6162 1896
= 6163 3729
imp 6161 6164
imp 4760 6165
+ 3652 876
= 6167 8
+ 54 3652
+ 6169 1903
= 6170 4668
imp 6168 6171
imp 4760 6172
all 6173
+ 3667 890
= 6175 8
+ 54 3667
+ 6177 1912
= 6178 251
imp 6176 6179
imp 4823 6180
all 6181
all 6182
+ 6140 113
= 6184 8
+ 54 6140
+ 6186 1726
= 6187 251
imp 6185 6188
imp 4823 6189
all 6190
all 6191
all 6192
spec 4847 3628 4848
spec 6193 856 6194
spec 6183 57 6195
spec 6174 3628 6196
spec 6166 8 6197
mp 4760 6198 4780
= 3863 460
+ 3806 988
= 6201 3806
imp 6200 6202
imp 863 6203
= 3863 8
= 6201 883
imp 6205 6206
imp 863 6207
all 6208
= 6201 251
imp 6205 6210
imp 888 6211
all 6212
all 6213
= 3929 8
+ 3806 651
= 6216 251
imp 6215 6217
imp 888 6218
all 6219
all 6220
all 6221
spec 920 460 921
spec 6222 1 6223
spec 6214 1 6224
spec 6209 460 6225
spec 6204 20 6226
mp 863 6227 927
mp 6200 6228 3866
mp 6159 6199 6229
mp 6112 6157 6230
= 460 6109
+ 507 6113
= 460 6233
+ 6233 0
= 465 6235
imp 213 6236
imp 6234 6237
= 460 8
= 3929 11
imp 1746 6240
imp 6239 6241
all 6242
= 465 11
imp 213 6244
imp 6239 6245
all 6246
all 6247
spec 220 460 313
spec 6248 8 6249
spec 6243 6109 6250
spec 6238 1831 6251
= 460 6108
= 460 0
= 460 1577
imp 6254 6255
spec 229 460 1580
spec 6256 6108 6257
= 460 3628
= 460 226
imp 6254 6260
spec 1589 460 1590
spec 6261 3628 6262
= 460 460
= 460 1586
imp 6254 6265
spec 1599 460 1600
spec 6266 460 6267
refl 460
law 6269
mp 6264 6268 6270
mp 6259 6263 6271
mp 6253 6258 6272
mp 6232 6252 6273
mp 1955 6274 2022
subst 3923 6110 3630 6231 6275
mp 3918 6107 6276
subst 467 3631 501 3917 6277
subst 467 501 428 3623 6278
mp 463 464 6279
intro 6280
mp 368 432 6281
+ 358 0
= 6283 337
imp 6284 95
all 6285
imp 6286 95
+ 357 0
= 6288 336
imp 6289 95
all 6290
imp 6291 95
+ 383 0
= 6293 373
imp 6294 95
all 6295
imp 6296 95
+ 384 0
= 6298 8
imp 6299 95
all 6300
imp 6301 95
+ 373 8
= 390 6303
imp 6304 95
all 6305
imp 6306 95
imp 6302 6307
imp 6297 6308
+ 841 0
= 6310 404
imp 6311 95
all 6312
imp 6313 95
+ 843 0
+ 404 8
= 6315 6316
imp 6317 95
all 6318
imp 6319 95
imp 109 6320
imp 6314 6321
all 6322
* 279 240
s 6324
* 6325 282
* 241 334
+ 6326 6327
+ 6328 0
= 6329 113
imp 6330 95
all 6331
imp 6332 95
+ 6328 20
+ 6334 0
= 6335 136
imp 6336 95
all 6337
imp 6338 95
imp 109 6339
imp 6333 6340
all 6341
all 6342
spec 145 425 313
spec 6343 349 6344
spec 6323 427 6345
spec 6309 350 6346
+ 356 0
= 6348 335
imp 6349 95
all 6350
imp 6351 95
+ 355 0
= 6353 317
imp 6354 95
all 6355
imp 6356 95
+ 381 0
= 6358 370
imp 6359 95
all 6360
imp 6361 95
+ 382 0
= 6363 8
imp 6364 95
all 6365
imp 6366 95
+ 370 8
= 6293 6368
imp 6369 95
all 6370
imp 6371 95
imp 6367 6372
imp 6362 6373
+ 839 0
= 6375 402
imp 6376 95
all 6377
imp 6378 95
+ 1028 0
+ 402 8
= 6380 6381
imp 6382 95
all 6383
imp 6384 95
imp 109 6385
imp 6379 6386
all 6387
+ 6326 0
= 6389 113
imp 6390 95
all 6391
imp 6392 95
+ 6326 20
+ 6394 0
= 6395 136
imp 6396 95
all 6397
imp 6398 95
imp 109 6399
imp 6393 6400
all 6401
all 6402
spec 145 423 313
spec 6403 346 6404
spec 6388 424 6405
spec 6374 348 6406
= 813 282
imp 6408 95
all 6409
imp 6410 95
+ 354 0
= 6412 316
imp 6413 95
all 6414
imp 6415 95
+ 380 0
= 6417 369
imp 6418 95
all 6419
imp 6420 95
= 813 8
imp 6422 95
all 6423
imp 6424 95
* 369 8
= 6358 6426
imp 6427 95
all 6428
imp 6429 95
imp 6425 6430
imp 6421 6431
+ 838 0
= 6433 401
imp 6434 95
all 6435
imp 6436 95
* 838 20
+ 6438 0
* 401 8
= 6439 6440
imp 6441 95
all 6442
imp 6443 95
imp 109 6444
imp 6437 6445
all 6446
+ 6325 0
= 6448 113
imp 6449 95
all 6450
imp 6451 95
* 6325 20
+ 6453 0
= 6454 149
imp 6455 95
all 6456
imp 6457 95
imp 109 6458
imp 6452 6459
all 6460
all 6461
spec 158 422 313
spec 6462 345 6463
spec 6447 282 6464
spec 6432 282 6465
mp 6416 6466 313
spec 98 282 313
mp 6411 6467 6468
mp 6357 6407 6469
= 5512 334
imp 6471 95
all 6472
imp 6473 95
= 28 318
imp 6475 95
all 6476
imp 6477 95
= 114 371
imp 6479 95
all 6480
imp 6481 95
= 5512 8
imp 6483 95
all 6484
imp 6485 95
* 371 8
= 6363 6487
imp 6488 95
all 6489
imp 6490 95
imp 6486 6491
imp 6482 6492
= 129 353
imp 6494 95
all 6495
imp 6496 95
* 353 8
= 148 6498
imp 6499 95
all 6500
imp 6501 95
imp 109 6502
imp 6497 6503
all 6504
+ 241 0
= 6506 113
imp 6507 95
all 6508
imp 6509 95
* 241 20
+ 6511 0
= 6512 149
imp 6513 95
all 6514
imp 6515 95
imp 109 6516
imp 6510 6517
all 6518
all 6519
spec 158 8 313
spec 6520 347 6521
spec 6505 334 6522
spec 6493 334 6523
mp 6478 6524 313
spec 98 334 313
mp 6474 6525 6526
mp 6352 6470 6527
mp 6292 6347 6528
= 2948 285
imp 6530 95
all 6531
imp 6532 95
= 299 374
imp 6534 95
all 6535
imp 6536 95
= 2948 8
imp 6538 95
all 6539
imp 6540 95
* 374 8
= 6298 6542
imp 6543 95
all 6544
imp 6545 95
imp 6541 6546
imp 6537 6547
+ 2075 281
s 6549
+ 6550 0
= 6551 406
imp 6552 95
all 6553
imp 6554 95
* 6550 20
+ 6556 0
* 406 8
= 6557 6558
imp 6559 95
all 6560
imp 6561 95
imp 109 6562
imp 6555 6563
all 6564
+ 2085 281
s 6566
+ 6567 0
= 6568 113
imp 6569 95
all 6570
imp 6571 95
* 6567 20
+ 6573 0
= 6574 149
imp 6575 95
all 6576
imp 6577 95
imp 109 6578
imp 6572 6579
all 6580
all 6581
spec 158 426 313
spec 6582 310 6583
spec 6565 285 6584
spec 6548 285 6585
mp 294 6586 313
spec 98 285 313
mp 6533 6587 6588
mp 6287 6529 6589
mp 364 6282 6590
mp 344 352 6591
intro 6592
mp 295 315 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
intro 6599
* 241 8
+ 6601 128
* 240 6602
= 6603 0
* 262 0
+ 6605 264
* 240 241
* 6607 8
* 240 128
+ 6608 6609
= 6610 0
+ 76 264
+ 149 6609
+ 149 0
= 6613 6614
refl 6612
law 6616
subst 6615 264 8 313 6617
+ 70 6609
= 6610 6619
refl 6606
law 6621
subst 6620 262 20 313 6622
subst 6611 6612 251 6618 6623
* 128 241
* 0 6625
* 113 241
+ 6626 6627
= 0 6610
+ 6626 264
* 241 240
* 8 6631
+ 6632 6609
+ 6632 0
= 6633 6634
* 0 240
= 246 6636
spec 72 241 313
spec 6637 113 6638
refl 6630
law 6640
subst 6635 264 6627 6639 6641
+ 0 6609
= 6610 6643
= 6608 0
* 6625 0
* 6631 8
= 6647 0
* 0 241
* 128 6649
* 8 240
* 241 6651
= 6652 0
* 0 128
* 6654 241
* 8 241
* 6656 0
* 8 248
= 6657 6658
spec 92 0 313
spec 91 128 6660
spec 6659 241 6661
* 266 241
* 6601 240
= 6664 6636
= 248 6649
spec 72 128 313
spec 6666 0 6667
refl 6663
law 6669
subst 6665 266 6654 6668 6670
= 0 6664
* 6601 0
* 241 65
= 6673 6674
* 240 8
* 6676 0
* 240 65
= 6677 6678
all 6679
spec 92 128 313
spec 6680 0 6681
spec 6675 241 6682
subst 6672 6663 6650 6683 6670
subst 6653 6663 6655 6671 6684
subst 6653 6655 6626 6662 6685
* 128 248
* 241 6676
= 6688 248
spec 6637 0 6638
refl 6687
law 6691
subst 6689 248 6649 6690 6692
* 6631 0
* 241 246
= 6694 6695
spec 6680 241 6681
spec 6696 0 6697
subst 6648 6687 6650 6693 6698
subst 6648 6650 6626 6686 6699
= 6608 70
spec 6637 128 6638
refl 6605
law 6703
subst 6701 262 6625 6702 6704
subst 6645 6646 6626 6700 6705
subst 6644 6605 6626 6706 6622
subst 6611 6630 6628 6642 6707
subst 6629 6606 6628 6708 6622
+ 6654 113
* 241 6710
+ 6656 128
* 240 6712
= 6713 0
* 241 6654
+ 6715 264
* 240 6656
+ 6717 6609
= 6718 0
= 6718 6643
= 6717 0
* 0 262
* 8 6607
= 6723 65
refl 6722
law 6725
subst 6724 262 6625 6702 6726
* 6649 128
* 6651 0
* 8 246
= 6729 6730
spec 91 241 6660
spec 6731 128 6732
* 248 128
* 6676 241
= 6735 6649
refl 6734
law 6737
subst 6736 248 6649 6690 6738
= 0 6735
v n7
* 6741 8
* 6742 0
* 6741 65
= 6743 6744
all 6745
spec 92 241 313
spec 6746 0 6747
spec 6679 128 6748
subst 6740 6734 6715 6749 6738
subst 6721 6734 6728 6739 6750
subst 6721 6728 6722 6733 6751
subst 6721 6722 6626 6727 6752
refl 6716
law 6754
subst 6720 6715 6626 6753 6755
subst 6719 6630 6628 6642 6756
+ 6656 0
* 240 6758
+ 6717 246
= 6759 6760
* 6741 11
* 6741 0
+ 6742 6763
= 6762 6764
all 6765
spec 80 241 313
spec 6766 6654 6767
spec 6761 113 6768
subst 6714 6716 6628 6757 6769
= 6603 246
+ 0 128
= 6602 6772
refl 267
law 6774
subst 6773 266 6654 6668 6775
refl 268
law 6777
subst 6771 267 6710 6776 6778
subst 6604 6711 6628 6770 6779
subst 6604 6628 6606 6709 6780
subst 6604 6606 251 6624 6781
intro 6782
intro 6783
gen 6784
gen 6785
gen 6786
gen 6787
gen 6788
gen 6789
mp 277 6600 6790
intro 6791
+ 6742 241
+ 6676 128
+ 6793 6794
= 6795 0
* 242 0
+ 6797 244
+ 6741 240
* 6799 8
+ 6800 405
= 6801 0
+ 76 244
+ 149 405
= 6804 6614
refl 6803
law 6806
subst 6805 244 8 313 6807
+ 70 405
= 6801 6809
refl 6798
law 6811
subst 6810 242 20 313 6812
subst 6802 6803 251 6808 6813
+ 113 128
+ 6636 6815
+ 6649 6816
= 0 6801
+ 6649 6636
+ 6819 6815
* 8 6741
+ 6651 6821
+ 6822 0
+ 6821 0
+ 6651 6824
= 6823 6825
* 20 6741
+ 6827 8
+ 6828 0
+ 6827 11
= 6829 6830
all 6831
spec 26 6649 313
spec 6832 6636 6833
spec 6826 6815 6834
+ 6819 244
+ 6822 405
= 6837 6823
+ 0 241
= 6506 6839
spec 18 128 313
spec 6840 113 6841
refl 6836
law 6843
subst 6838 244 6815 6842 6844
+ 0 405
= 6801 6846
= 6800 0
+ 241 240
* 6849 0
+ 240 6741
* 6851 8
= 6852 0
+ 248 246
+ 6676 6742
= 6855 0
+ 6649 246
+ 6651 6742
+ 6651 0
= 6858 6859
* 0 6741
= 6763 6861
spec 72 240 313
spec 6862 0 6863
refl 6857
law 6865
subst 6860 246 6636 6864 6866
+ 0 6742
= 6855 6868
refl 6854
law 6870
subst 6869 248 6649 6690 6871
subst 6856 6857 6819 6867 6872
* 6851 0
+ 246 6763
= 6874 6875
+ 6741 8
* 6877 0
+ 6763 65
= 6878 6879
all 6880
spec 86 241 313
spec 6881 240 6882
spec 6876 0 6883
subst 6853 6854 6819 6873 6884
= 6800 70
+ 6741 0
+ 0 6741
= 6887 6888
spec 18 240 313
spec 6889 241 6890
refl 6797
law 6892
subst 6886 242 6849 6891 6893
subst 6848 6850 6819 6885 6894
subst 6847 6797 6819 6895 6812
subst 6802 6836 6820 6845 6896
subst 6802 6820 6817 6835 6897
subst 6818 6798 6817 6898 6812
+ 6636 128
+ 6649 113
+ 6900 6901
+ 6821 241
+ 6651 128
+ 6903 6904
= 6905 0
+ 6649 6815
+ 6636 6907
+ 6821 6859
= 6909 6825
v n8
* 20 6911
+ 6912 11
+ 6912 0
+ 8 6914
= 6913 6915
all 6916
spec 37 6636 313
spec 6917 6649 6918
spec 6910 6815 6919
+ 128 6901
+ 6636 6921
+ 241 6904
+ 6821 6923
= 6924 6824
= 6923 0
+ 6649 244
+ 6651 405
= 6928 6859
refl 6927
law 6930
subst 6929 244 6815 6842 6931
+ 241 6859
+ 6651 6506
= 6933 6934
+ 240 11
+ 240 0
+ 8 6937
= 6936 6938
all 6939
spec 37 128 313
spec 6940 6649 6941
spec 6935 113 6942
subst 6926 6927 6907 6932 6943
refl 6922
law 6945
subst 6925 6921 6907 6944 6946
+ 6903 0
+ 6821 6506
= 6948 6949
+ 6912 8
+ 6951 0
= 6952 6913
all 6953
spec 26 6636 313
spec 6954 128 6955
spec 6950 6901 6956
subst 6906 6922 6908 6947 6957
subst 6906 6908 6817 6920 6958
+ 6900 249
+ 6903 6794
= 6961 6948
= 6794 6772
refl 249
law 6964
subst 6963 248 6649 6690 6965
refl 6960
law 6967
subst 6962 249 6901 6966 6968
+ 0 6794
= 6795 6970
= 6793 6839
refl 247
law 6973
subst 6972 246 6636 6864 6974
refl 250
law 6976
subst 6971 247 6900 6975 6977
subst 6796 6960 6902 6969 6978
subst 6796 6902 6817 6959 6979
subst 6796 6817 6798 6899 6980
subst 6796 6798 251 6814 6981
intro 6982
intro 6983
gen 6984
gen 6985
gen 6986
gen 6987
gen 6988
gen 6989
gen 6990
mp 261 6792 6991
intro 6992
* 128 113
= 6994 0
* 8 20
* 20 113
= 6997 76
refl 6996
law 6999
subst 6998 20 0 313 7000
* 0 113
= 6994 7002
refl 232
law 7004
subst 7003 113 8 313 7005
subst 6995 6996 65 7001 7006
intro 7007
intro 7008
gen 7009
gen 7010
gen 7011
gen 7012
mp 239 6993 7013
intro 7014
+ 520 8
= 0 7016
= 7016 0
spec 6 0 313
= 7016 16
refl 226
law 7021
subst 7020 225 1 1996 7022
subst 7018 5 0 7019 7023
subst 7017 226 0 7024 7022
subst 213 0 226 7025 313
intro 7026
gen 7027
gen 7028
gen 7029
mp 231 7015 7030
intro 7031
= 9 0
spec 18 0 313
spec 17 57 7034
+ 8 57
= 0 7036
= 7036 0
s 2
s 1986
= 7040 177
refl 7039
law 7042
subst 7041 2 0 3553 7043
addS 0 1
law 7045
subst 7038 7039 177 7044 7046
refl 3246
law 7048
subst 7037 3246 177 7047 7049
subst 7033 3246 222 7035 7050
gen 7051
mp 224 7032 7052
intro 7053
+ 8 20
+ 20 113
= 7056 28
refl 7055
law 7058
subst 7057 20 0 313 7059
+ 0 113
= 244 7061
refl 214
law 7063
subst 7062 113 8 313 7064
subst 5940 7055 11 7060 7065
intro 7066
intro 7067
gen 7068
gen 7069
gen 7070
gen 7071
mp 221 7054 7072
intro 7073
imp 188 95
spec 206 0 313
spec 205 8 7076
mp 7075 7077 313
mp 196 313 7078
intro 7079
dne 7080
intro 7081
gen 7082
gen 7083
mp 211 7074 7084
intro 7085
= 0 8
imp 7087 95
spec 199 0 313
spec 198 8 7089
imp 122 95
= 11 113
imp 7092 95
all 7093
imp 7094 95
imp 7091 7095
spec 190 8 313
spec 7096 0 7097
mp 184 7098 313
mp 188 7090 7099
imp 213 122
spec 111 8 313
spec 7101 0 7102
refl 0
law 7104
subst 7087 0 8 313 7105
mp 105 7103 7106
mp 109 313 7107
intro 7108
mp 7088 7100 7109
intro 7110
gen 7111
gen 7112
mp 207 7086 7113
intro 7114
s 113
+ 7116 0
= 7117 20
imp 7118 95
all 7119
imp 7120 95
spec 182 0 313
mp 176 7122 313
s 128
+ 7124 0
= 7125 113
imp 7126 95
all 7127
imp 7128 95
spec 7127 0 313
+ 7124 8
= 7131 0
= 0 113
= 0 134
refl 136
law 7135
subst 7134 136 20 313 7136
refl 20
law 7138
subst 7133 20 136 7137 7139
= 7131 129
= 0 20
refl 8
law 7143
subst 7142 8 177 313 7144
+ 57 7061
+ 113 177
+ 128 9
= 0 7148
= 7148 0
+ 113 222
+ 57 8
+ 128 7152
= 7153 0
+ 57 114
+ 128 8
+ 57 7156
= 7157 222
= 129 6772
spec 18 113 313
spec 7159 0 7160
refl 7155
law 7162
subst 7158 114 7061 7161 7163
+ 128 222
+ 57 129
= 7165 7166
+ 241 11
+ 8 6506
= 7168 7169
all 7170
spec 37 113 313
spec 7171 57 7172
spec 7167 0 7173
subst 7154 7155 7146 7164 7174
= 7148 129
refl 7147
law 7177
subst 7176 177 222 7051 7178
subst 7150 7151 7146 7175 7179
subst 7149 7147 7146 7180 7178
+ 1520 0
+ 57 128
+ 7183 8
= 7184 0
+ 7183 0
= 7186 7166
+ 7152 0
+ 57 11
= 7188 7189
all 7190
spec 26 57 313
spec 7191 113 7192
spec 7187 0 7193
subst 7185 7155 7146 7164 7194
= 7131 16
= 7124 0
+ 113 57
spec 7159 57 7160
+ 128 57
= 0 7200
= 7200 0
+ 113 1
s 7203
+ 128 1
s 7205
= 7206 177
add0 113
law 7208
refl 7204
law 7210
subst 7207 7203 113 7209 7211
addS 113 1
law 7213
subst 7202 7204 7116 7212 7214
refl 7198
law 7216
subst 7201 7198 7116 7215 7217
subst 7197 7198 1520 7199 7218
refl 7117
law 7220
subst 7196 7116 1520 7219 7221
subst 7132 7182 7146 7195 7222
subst 7132 7146 7147 7181 7223
subst 7141 177 8 7145 7224
subst 7132 136 20 7140 7225
mp 7118 7130 7226
intro 7227
mp 7129 313 7228
intro 7229
gen 7230
mp 180 7123 7231
intro 7232
dne 7233
mp 7121 313 7234
intro 7235
= 113 114
subst 7087 0 1 313 7105
= 0 7203
refl 1781
law 7240
subst 7239 1781 20 1783 7241
subst 7237 1 0 7238 7242
subst 1746 28 8 313 7243
mp 40 313 7244
intro 7245
dne 7246
mp 7121 313 7247
intro 7248
mp 176 7236 7249
intro 7250
dne 7251
mp 7121 313 7252
intro 7253
gen 7254
mp 108 313 7255
intro 7256
dne 7257
intro 7258
intro 7259
gen 7260
gen 7261
mp 200 7115 7262
intro 7263
= 11 160
imp 7265 95
all 7266
imp 7267 95
imp 208 7268
all 7269
imp 190 7270
all 7271
imp 103 95
= 11 1
imp 7274 95
all 7275
imp 7276 95
imp 7273 7277
all 7278
ind 190
spec 103 0 313
mp 103 313 7281
intro 7282
dne 7283
intro 7284
gen 7285
mp 7279 7280 7286
= 28 7116
imp 7288 95
all 7289
imp 7290 95
= 11 7124
imp 7292 95
all 7293
imp 7294 95
spec 167 0 313
spec 166 20 7296
= 129 8
imp 7298 95
all 7299
imp 7300 95
imp 7301 95
= 11 128
imp 7303 95
all 7304
imp 7305 95
imp 7302 7306
spec 7307 0 313
= 7125 8
imp 7309 95
all 7310
imp 7311 95
= 7125 9
imp 7313 95
all 7314
imp 7315 95
imp 7301 7316
spec 167 20 313
spec 7317 0 7318
mp 122 7319 313
subst 7312 177 8 7145 7320
mp 7121 313 7321
intro 7322
mp 7091 7308 7323
mp 7095 7297 7324
subst 7295 177 8 7145 7325
mp 7291 313 7326
intro 7327
gen 7328
mp 180 7123 7329
intro 7330
dne 7331
mp 7268 313 7332
intro 7333
= 11 7116
imp 7335 95
all 7336
imp 7337 95
spec 103 9 313
subst 7338 1 0 7238 7339
mp 7268 313 7340
intro 7341
mp 176 7334 7342
intro 7343
dne 7344
intro 7345
gen 7346
intro 7347
gen 7348
mp 7272 7287 7349
mp 191 7264 7350
intro 7351
= 177 1
imp 7353 95
= 9 177
imp 7355 95
all 7356
imp 7357 95
imp 7354 7358
imp 182 7359
all 7360
= 1 1
imp 7362 95
= 1 177
imp 7364 95
all 7365
imp 7366 95
imp 7363 7367
ind 182
refl 1
law 7370
mp 7362 313 7371
intro 7372
dne 7373
intro 7374
mp 7368 7369 7375
= 177 177
spec 7356 0 313
refl 177
law 7379
mp 7377 7378 7380
intro 7381
intro 7382
intro 7383
gen 7384
mp 7361 7376 7385
mp 183 7352 7386
intro 7387
nz 0
law 7389
+ 8 177
= 7391 1986
+ 0 9
= 7393 2
= 9 1
imp 7394 7395
+ 0 160
= 7397 16
= 160 8
imp 7398 7399
all 7400
spec 49 177 313
spec 7401 1 7402
spec 7396 8 7403
+ 20 9
= 7405 0
+ 160 8
= 7407 0
= 0 1781
refl 1986
law 7410
subst 7409 1986 8 1988 7411
subst 7408 8 1986 7412 313
+ 57 16
= 0 7407
+ 1565 8
= 7416 0
+ 57 21
= 7418 222
= 28 45
spec 18 8 313
spec 7420 0 7421
refl 7189
law 7423
subst 7419 11 16 7422 7424
+ 1565 0
+ 57 28
= 7426 7427
spec 7191 8 7192
spec 7428 0 7429
subst 7417 7189 7414 7425 7430
= 7407 16
= 160 0
spec 7420 57 7421
+ 20 57
= 0 7435
= 7435 0
s 1781
= 7438 177
refl 7040
law 7440
subst 7439 1986 8 1988 7441
addS 8 1
law 7443
subst 7437 7040 9 7442 7444
refl 7036
law 7446
subst 7436 7036 9 7445 7447
subst 7433 7036 7152 7434 7448
refl 10
law 7450
subst 7432 9 7152 7449 7451
subst 7408 7188 7414 7431 7452
subst 7415 10 7414 7453 7451
+ 8 222
+ 20 7152
= 7456 0
+ 20 222
= 7458 7427
+ 113 11
+ 8 114
= 7460 7461
all 7462
spec 37 8 313
spec 7463 57 7464
spec 7459 0 7465
subst 7457 7189 7414 7425 7466
= 7405 28
refl 7391
law 7469
subst 7468 177 222 7051 7470
subst 7406 7455 7414 7467 7471
subst 7406 7414 10 7454 7472
subst 7406 10 1986 7413 7473
mp 7392 7404 7474
mp 7353 7390 7475
mp 95 313 7476
intro 7477
gen 7478
mp 171 313 7479
intro 7480
dne 7481
intro 7482
gen 7483
mp 174 7388 7484
intro 7485
= 7117 160
imp 7487 95
all 7488
imp 7489 95
spec 7488 0 313
+ 7116 8
= 7492 177
= 0 136
refl 28
law 7495
subst 7494 28 8 313 7496
subst 7142 8 28 7497 7144
= 7492 0
+ 57 45
s 28
s 136
= 0 7502
= 7502 0
+ 45 57
+ 8 113
+ 7506 57
= 7507 0
+ 0 1565
= 7455 7189
spec 37 0 313
spec 36 57 7511
spec 7510 20 7512
+ 0 7435
+ 8 7198
= 7515 11
= 114 7061
spec 18 20 313
spec 7517 57 7518
refl 7514
law 7520
subst 7516 7435 1565 7519 7521
+ 7506 0
= 7523 7461
spec 26 0 313
spec 25 20 7525
spec 7524 57 7526
subst 7508 7514 7509 7522 7527
subst 7508 7509 7500 7513 7528
s 45
= 0 7507
+ 45 1
s 7532
+ 7506 1
s 7534
= 7535 177
add0 45
law 7537
refl 7533
law 7539
subst 7536 7532 45 7538 7540
addS 45 1
law 7542
subst 7508 7533 7530 7541 7543
refl 7505
law 7545
subst 7531 7505 7530 7544 7546
= 7502 177
spec 7517 0 7518
refl 7501
law 7550
subst 7548 28 45 7549 7551
subst 7504 7530 7505 7547 7552
subst 7504 7505 7500 7529 7553
subst 7503 7501 7500 7554 7551
+ 1520 8
= 7556 0
+ 57 136
= 7558 222
refl 7427
law 7560
subst 7559 28 45 7549 7561
= 7182 7155
spec 7191 20 7192
spec 7563 0 7564
subst 7557 7427 7500 7562 7565
= 7492 16
= 7116 0
= 0 7198
= 7198 0
= 7204 177
refl 7438
law 7572
subst 7571 1781 20 1783 7573
addS 20 1
law 7575
subst 7570 7438 160 7574 7576
refl 7435
law 7578
subst 7569 7435 160 7577 7579
subst 7568 7435 1565 7519 7580
refl 161
law 7582
subst 7567 160 1565 7581 7583
subst 7499 7426 7500 7566 7584
subst 7499 7500 7501 7555 7585
subst 7493 28 8 7498 7586
mp 162 7491 7587
intro 7588
mp 7490 313 7589
intro 7590
gen 7591
mp 108 313 7592
intro 7593
dne 7594
intro 7595
gen 7596
gen 7597
mp 168 7486 7598
intro 7599
+ 264 0
= 7601 147
imp 7602 95
all 7603
imp 7604 95
+ 6609 0
= 7606 264
imp 7607 95
all 7608
imp 7609 95
* 8 113
+ 7611 266
+ 264 7612
= 7613 147
spec 7608 7612 313
* 20 128
+ 7616 70
+ 6609 7617
= 7618 7002
+ 241 8
= 0 241
+ 240 20
= 0 7622
refl 7620
law 7624
subst 7623 7620 128 313 7625
refl 128
law 7627
subst 7621 128 7620 7626 7628
* 7622 8
+ 7616 7630
+ 6609 7631
* 7622 0
= 7632 7633
= 0 7156
refl 114
law 7636
subst 7635 114 20 313 7637
subst 7133 20 114 7638 7139
= 7632 0
+ 7611 6627
+ 6649 7641
+ 70 7642
* 7620 114
* 7622 7156
= 0 7645
= 7645 0
+ 8 241
* 7648 7061
+ 20 240
+ 8 128
* 7650 7651
= 7652 0
+ 70 7611
+ 6649 6627
+ 7654 7655
+ 6996 7616
* 128 240
+ 6651 7658
+ 7657 7659
= 7660 0
+ 7611 7655
+ 70 7662
+ 7616 7659
+ 6996 7664
+ 6996 0
= 7665 7666
+ 7616 6859
+ 7616 0
+ 6651 7669
= 7668 7670
+ 6627 11
+ 6627 0
+ 8 7673
= 7672 7674
all 7675
spec 37 7611 313
spec 7676 6649 7677
spec 7671 6627 7678
refl 7663
law 7680
subst 7667 7662 7642 7679 7681
+ 7657 0
+ 6996 7669
= 7683 7684
+ 6997 8
+ 7686 0
+ 6997 11
= 7687 7688
all 7689
spec 26 70 313
spec 7690 7611 7691
spec 7685 7655 7692
subst 7661 7663 7643 7682 7693
* 8 7061
* 241 7061
+ 7695 7696
* 20 7651
* 240 7651
+ 7698 7699
= 7700 0
+ 7654 7696
+ 7657 7699
= 7703 7683
= 7699 0
+ 248 264
+ 6676 6609
= 7707 0
+ 6649 264
+ 6651 6609
= 7710 6859
refl 7709
law 7712
subst 7711 264 6627 6639 7713
= 7707 6643
refl 7706
law 7716
subst 7715 248 6649 6690 7717
subst 7708 7709 7655 7714 7718
* 240 11
+ 6676 246
= 7720 7721
spec 6766 0 6767
spec 7722 113 7723
subst 7705 7706 7655 7719 7724
refl 7702
law 7726
subst 7704 7696 7655 7725 7727
+ 0 7699
= 7700 7729
= 7698 0
+ 65 7611
+ 75 7616
+ 0 7616
= 7733 7734
spec 2026 0 2027
refl 7732
law 7737
subst 7735 65 70 7736 7738
* 113 11
* 113 0
+ 149 7741
= 7740 7742
all 7743
spec 80 8 313
spec 7744 0 7745
spec 78 113 7746
subst 7731 7732 7654 7739 7747
refl 7697
law 7749
subst 7730 7695 7654 7748 7750
subst 7701 7702 7656 7728 7751
* 7650 0
+ 76 246
= 7753 7754
* 136 0
+ 7741 65
= 7756 7757
all 7758
spec 86 8 313
spec 7759 241 7760
spec 7755 7061 7761
subst 7653 7697 7656 7752 7762
subst 7653 7656 7643 7694 7763
* 7648 114
* 7650 7156
= 7766 7753
refl 7765
law 7768
subst 7767 114 7061 7161 7769
* 0 7156
= 7645 7771
+ 0 240
= 6937 7773
spec 18 241 313
spec 7774 8 7775
refl 7644
law 7777
subst 7772 7620 7648 7776 7778
subst 7647 7765 7649 7770 7779
subst 7647 7649 7643 7764 7780
subst 7646 7644 7643 7781 7778
+ 6649 7611
+ 70 7783
+ 6627 7784
+ 6651 7616
+ 6996 7786
+ 7658 7787
= 7788 0
+ 6627 7783
+ 70 7790
+ 7658 7786
+ 6996 7792
= 7793 7666
= 7792 0
+ 6627 7611
+ 6649 7796
+ 7658 7616
+ 6651 7798
= 7799 6859
+ 7658 0
+ 0 7658
= 7801 7802
spec 18 6627 313
spec 7803 7611 7804
refl 7797
law 7806
subst 7800 7796 7641 7805 7807
+ 7658 6859
+ 6651 7801
= 7809 7810
* 241 6741
+ 7812 11
+ 7812 0
+ 8 7814
= 7813 7815
all 7816
spec 37 6627 313
spec 7817 6649 7818
spec 7811 7611 7819
subst 7795 7797 7642 7808 7820
refl 7791
law 7822
subst 7794 7790 7642 7821 7823
+ 7658 7666
+ 6996 7801
= 7825 7826
spec 7817 70 7818
spec 7827 7783 7828
subst 7789 7791 7643 7824 7829
* 7620 0
+ 7611 7831
+ 6627 7832
+ 7658 7631
= 7834 7801
= 7631 0
+ 70 6649
+ 7611 7837
+ 6996 6651
+ 7616 7839
= 7840 0
+ 7611 6649
+ 70 7842
+ 7616 6651
+ 6996 7844
= 7845 7666
= 7669 7734
spec 18 7611 313
spec 7847 6649 7848
refl 7843
law 7850
subst 7846 7842 7783 7849 7851
+ 7616 7666
= 7853 7684
spec 7676 70 7677
spec 7854 6649 7855
subst 7841 7843 7784 7852 7856
= 7631 7669
= 7630 0
* 7648 0
* 7650 8
= 7861 0
+ 65 248
+ 75 6676
= 7864 0
+ 70 248
+ 6996 6676
= 7867 7666
refl 7866
law 7869
subst 7868 248 6649 6690 7870
+ 0 6676
= 7864 7872
refl 7863
law 7874
subst 7873 65 70 7736 7875
subst 7865 7866 7837 7871 7876
spec 7755 0 7761
subst 7862 7863 7837 7877 7878
= 7630 70
refl 7831
law 7881
subst 7880 7620 7648 7776 7882
subst 7859 7860 7837 7879 7883
refl 7832
law 7885
subst 7858 7831 7837 7884 7886
subst 7836 7838 7784 7857 7887
refl 7833
law 7889
subst 7835 7832 7784 7888 7890
+ 0 7631
= 7632 7892
+ 264 7832
refl 7894
law 7895
subst 7893 264 6627 6639 7896
subst 7640 7833 7785 7891 7897
subst 7640 7785 7643 7830 7898
subst 7640 7643 7644 7782 7899
subst 7634 114 20 7639 7900
subst 7619 7620 128 7629 7901
mp 7614 7615 7902
intro 7903
mp 7610 313 7904
intro 7905
gen 7906
mp 117 313 7907
intro 7908
dne 7909
mp 7605 313 7910
intro 7911
gen 7912
mp 132 313 7913
intro 7914
dne 7915
intro 7916
intro 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 159 7600 7922
intro 7923
+ 241 113
+ 7925 0
= 7926 134
imp 7927 95
all 7928
imp 7929 95
+ 240 128
+ 7931 0
= 7932 7925
imp 7933 95
all 7934
imp 7935 95
+ 7925 11
= 7937 134
spec 7934 11 313
+ 7931 21
= 7940 7061
+ 7622 0
= 7940 7942
= 7940 0
+ 113 241
+ 8 7945
+ 0 7946
+ 7620 114
+ 7622 7156
= 0 7949
= 7949 0
+ 7648 7061
+ 7650 7651
= 7953 0
+ 0 7945
+ 8 7955
spec 7463 0 7464
spec 35 7945 7957
+ 241 7061
+ 8 7959
+ 240 7651
+ 20 7961
= 7962 28
= 7961 0
+ 0 7925
+ 8 7931
= 7966 11
spec 7774 113 7775
refl 7965
law 7969
subst 7967 7925 7945 7968 7970
+ 6741 11
+ 8 6887
= 7972 7973
all 7974
spec 37 241 313
spec 7975 0 7976
spec 6939 113 7977
subst 7964 7965 7955 7971 7978
refl 7960
law 7980
subst 7963 7959 7955 7979 7981
+ 7650 0
+ 20 6937
= 7983 7984
+ 136 0
= 7986 7460
all 7987
spec 26 8 313
spec 7988 241 7989
spec 7985 7061 7990
subst 7954 7960 7956 7982 7991
subst 7954 7956 7947 7958 7992
+ 7648 114
+ 7650 7156
= 7995 7983
refl 7994
law 7997
subst 7996 114 7061 7161 7998
+ 0 7156
= 7949 8000
refl 7948
law 8002
subst 8001 7620 7648 7776 8003
subst 7951 7994 7952 7999 8004
subst 7951 7952 7947 7993 8005
subst 7950 7948 7947 8006 8003
+ 7945 16
+ 128 240
+ 8009 7055
= 8010 0
+ 0 7648
+ 113 8012
+ 8 7650
+ 128 8014
= 8015 0
+ 113 7648
+ 0 8017
+ 128 7650
+ 8 8019
= 8020 11
+ 128 28
+ 20 129
= 8022 8023
spec 7171 8 7172
spec 8024 241 8025
refl 8018
law 8027
subst 8021 8017 7946 8026 8028
+ 128 11
+ 8 129
= 8030 8031
spec 7171 0 7172
spec 8032 7648 8033
subst 8016 8018 7947 8029 8034
+ 241 16
+ 113 8036
+ 240 7055
+ 128 8038
= 8039 129
= 8038 0
+ 0 7620
+ 8 7622
= 8043 11
refl 8042
law 8045
subst 8044 7620 7648 7776 8046
spec 6939 8 7977
subst 8041 8042 8012 8047 8048
refl 8037
law 8050
subst 8040 8036 8012 8049 8051
+ 8009 0
+ 128 6937
= 8053 8054
+ 7620 0
= 8056 7168
all 8057
spec 26 113 313
spec 8058 241 8059
spec 8055 16 8060
subst 8011 8037 8013 8052 8061
subst 8011 8013 7947 8035 8062
+ 7945 11
+ 8009 21
= 8065 8053
refl 8064
law 8067
subst 8066 11 16 7422 8068
+ 0 21
= 7940 8070
refl 7937
law 8072
subst 8071 7925 7945 7968 8073
subst 7944 8064 8008 8069 8074
subst 7944 8008 7947 8063 8075
subst 7944 7947 7948 8007 8076
subst 7943 114 20 7639 8077
subst 7941 7620 128 7629 8078
mp 7938 7939 8079
intro 8080
mp 7936 313 8081
intro 8082
gen 8083
mp 117 313 8084
intro 8085
dne 8086
mp 7930 313 8087
intro 8088
gen 8089
mp 132 313 8090
intro 8091
dne 8092
intro 8093
intro 8094
gen 8095
gen 8096
gen 8097
gen 8098
mp 146 7924 8099
intro 8100
= 129 20
imp 8102 95
all 8103
imp 8104 95
= 8030 20
spec 6508 11 313
+ 241 21
= 8108 0
= 8108 16
= 0 128
= 0 6078
refl 7156
law 8113
subst 8112 7156 113 313 8114
refl 113
law 8116
subst 8111 113 7156 8115 8117
+ 0 7651
+ 7156 0
+ 6078 8
= 0 8121
= 8121 0
+ 7651 0
+ 20 241
+ 8125 8
= 8126 0
+ 8 6772
spec 35 128 7957
+ 20 7620
= 8130 28
spec 6840 0 6841
refl 8031
law 8133
subst 8131 129 6772 8132 8134
+ 8125 0
+ 20 6506
= 8136 8137
spec 7988 128 7989
spec 8138 0 8139
subst 8127 8031 8128 8135 8140
subst 8127 8128 8119 8129 8141
= 8121 16
spec 6840 8 6841
refl 8120
law 8145
subst 8143 7156 7651 8144 8146
subst 8123 8124 8119 8142 8147
subst 8122 8120 8119 8148 8146
+ 128 16
+ 241 7055
= 8151 0
+ 8 6078
= 8153 11
refl 8000
law 8155
subst 8154 7156 7651 8144 8156
spec 6940 0 6941
spec 7170 8 8158
subst 8152 8000 8119 8157 8159
= 8108 6506
refl 8030
law 8162
subst 8161 11 16 7422 8163
subst 8109 8150 8119 8160 8164
subst 8109 8119 8120 8149 8165
subst 8110 7156 113 8118 8166
subst 8109 114 20 7639 8167
mp 8106 8107 8168
intro 8169
mp 6510 313 8170
intro 8171
gen 8172
mp 117 313 8173
intro 8174
dne 8175
mp 8105 313 8176
intro 8177
gen 8178
mp 117 313 8179
intro 8180
dne 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
mp 127 8101 8187
intro 8188
= 1986 0
spec 107 1 313
= 1781 0
subst 8192 8 0 313 1988
mp 8190 8191 8193
intro 8194
intro 8195
gen 8196
gen 8197
mp 112 8189 8198
intro 8199
spec 101 0 313
mp 6 8201 7019
intro 8202
gen 8203
mp 104 8200 8204
intro 8205
spec 96 1 313
mp 3 8207 3553
intro 8208
gen 8209
mp 99 8206 8210
intro 8211
* 75 177
* 8 177
* 20 8214
= 8213 8215
imp 90 8216
all 8217
* 65 1
* 8 51
= 8219 8220
ind 90
* 75 1
= 8223 0
= 1 0
* 8 1
* 20 1
= 8227 76
= 0 8226
mul0 0
law 8230
refl 51
law 8232
subst 8229 51 1 8231 8233
refl 8226
law 8235
subst 8228 1 51 8234 8236
= 0 8227
mul0 8
law 8239
subst 8238 8226 1 8240 8236
subst 8225 8226 8220 8237 8241
mul0 65
law 8243
subst 8224 1 8220 8242 8244
mp 8221 8222 8245
* 232 9
= 8247 0
+ 88 75
* 232 8
+ 8250 232
= 8251 0
+ 89 75
* 113 75
+ 8254 232
= 8255 0
+ 65 8
* 20 8257
+ 75 20
* 113 8259
= 8260 7741
* 20 9
= 0 8262
mulS 8 0
law 8264
refl 8214
law 8266
subst 8263 8214 8257 8265 8267
refl 8258
law 8269
subst 8261 8257 8214 8268 8270
= 0 8260
+ 75 0
* 113 8273
+ 8254 7741
= 8274 8275
* 128 11
* 128 8
+ 8278 266
= 8277 8279
all 8280
spec 80 20 313
spec 8281 65 8282
spec 8276 8 8283
subst 8272 8258 8253 8284 8270
subst 8256 8258 8215 8271 8285
+ 0 232
= 8251 8287
refl 8249
law 8289
subst 8288 88 89 313 8290
subst 8252 8253 8215 8286 8291
mulS 75 0
law 8293
subst 8248 8249 8215 8292 8294
intro 8295
gen 8296
mp 8218 8246 8297
gen 8298
gen 8299
mp 93 8212 8300
intro 8301
* 214 8
= 8303 0
* 0 21
* 8 214
= 8306 0
+ 2025 70
+ 7611 6996
= 8309 0
+ 76 70
+ 149 6996
= 8312 6614
spec 72 0 313
spec 71 8 8314
refl 8311
law 8316
subst 8313 70 65 8315 8317
+ 0 6996
= 8309 8319
spec 71 20 8314
refl 8308
law 8322
subst 8320 2025 76 8321 8323
subst 8310 8311 83 8318 8324
* 8 114
+ 7611 65
= 8326 8327
spec 80 0 313
spec 79 20 8329
spec 8328 8 8330
subst 8307 8308 83 8325 8331
* 214 0
* 0 214
= 8333 8334
spec 72 21 313
spec 8335 0 8336
subst 8304 8305 83 8332 8337
gen 8338
gen 8339
gen 8340
mp 87 8302 8341
intro 8342
* 20 7391
* 20 177
+ 75 8345
= 8344 8346
imp 78 8347
all 8348
* 8 2
+ 65 8226
= 8350 8351
ind 78
* 20 1986
= 8354 0
= 75 0
+ 65 1
+ 75 1
= 8358 8273
refl 8357
law 8360
subst 8359 1 8226 8241 8361
= 0 8358
add0 65
law 8364
subst 8363 8357 65 8365 8361
subst 8356 8357 8351 8362 8366
= 8354 76
refl 8350
law 8369
subst 8368 2 0 3553 8370
subst 8355 65 8351 8367 8371
mp 8352 8353 8372
* 113 7405
= 8374 0
* 20 12
s 21
* 113 8377
= 8378 0
+ 74 20
* 113 21
+ 8381 113
= 8382 0
+ 77 20
+ 232 149
+ 8385 113
= 8386 0
+ 76 20
+ 75 8388
+ 149 113
+ 232 8390
+ 232 0
= 8391 8392
* 113 9
= 0 8394
mulS 20 0
law 8396
refl 8345
law 8398
subst 8395 8345 8388 8397 8399
refl 8389
law 8401
subst 8393 8388 8345 8400 8402
+ 8385 0
+ 232 6614
= 8404 8405
+ 6994 8
+ 8407 0
+ 6994 11
= 8408 8409
all 8410
spec 26 75 313
spec 8411 76 8412
spec 8406 20 8413
subst 8387 8389 8346 8403 8414
= 8382 7061
refl 8380
law 8417
subst 8416 74 77 313 8418
subst 8383 8384 8346 8415 8419
mulS 20 11
law 8421
subst 8379 8380 8346 8420 8422
= 8374 7741
addS 8 0
law 8425
refl 8344
law 8427
subst 8424 7391 12 8426 8428
subst 8375 8376 8346 8423 8429
intro 8430
gen 8431
mp 8349 8373 8432
gen 8433
gen 8434
mp 81 8343 8435
intro 8436
* 177 8
= 8214 8438
imp 71 8439
all 8440
= 51 54
ind 71
= 8226 0
= 0 507
refl 54
law 8446
subst 8445 54 1 1806 8447
subst 8444 1 54 8448 8231
mp 8442 8443 8449
= 8262 0
= 8259 0
+ 70 8
* 9 20
= 0 8454
spec 68 0 313
spec 67 8 8456
refl 8438
law 8458
subst 8455 8438 8453 8457 8459
= 8259 45
refl 8257
law 8462
subst 8461 65 70 313 8463
subst 8452 8453 8438 8460 8464
subst 8451 8257 8438 8465 8265
intro 8466
gen 8467
mp 8441 8450 8468
gen 8469
mp 73 8437 8470
intro 8471
* 9 177
+ 8214 177
= 8473 8474
imp 67 8475
all 8476
* 177 1
+ 51 1
= 8478 8479
ind 67
* 9 1
= 8482 0
+ 8226 1
= 0 8484
add0 51
law 8486
refl 8479
law 8488
subst 8485 8479 51 8487 8489
subst 8225 51 8479 8490 8234
mul0 177
law 8492
subst 8483 1 8479 8491 8493
mp 8480 8481 8494
* 160 9
= 8496 0
+ 64 9
* 160 8
+ 8499 160
= 8500 0
+ 66 9
+ 75 8
+ 8503 160
= 8504 0
+ 66 8
s 8506
+ 8503 20
s 8508
= 8509 0
+ 8257 0
s 8511
+ 8259 8
s 8513
= 8514 0
+ 8257 177
+ 8259 9
= 8517 7393
refl 8516
law 8519
subst 8518 8257 8214 8268 8520
= 0 8517
addS 8257 0
law 8523
subst 8522 8516 8512 8524 8520
subst 8515 8516 8474 8521 8525
= 8509 177
+ 8503 0
+ 8273 8
= 8528 8529
+ 232 8
+ 8531 0
+ 8392 8
= 8532 8533
all 8534
spec 32 65 313
spec 8535 0 8536
spec 8530 8 8537
refl 8507
law 8539
subst 8527 8506 8511 8538 8540
subst 8510 8512 8474 8526 8541
addS 66 8
law 8543
subst 8505 8507 8474 8542 8544
= 8500 7397
refl 8498
law 8547
subst 8546 64 66 313 8548
subst 8501 8502 8474 8545 8549
mulS 9 0
law 8551
subst 8497 8498 8474 8550 8552
intro 8553
gen 8554
mp 8477 8495 8555
gen 8556
mp 69 8472 8557
intro 8558
* 57 177
= 8560 177
imp 62 8561
all 8562
* 57 1
= 8564 1
ind 62
mul0 57
law 8567
mp 8565 8566 8568
* 57 9
= 8570 0
+ 61 57
+ 1829 57
= 8573 0
s 1710
+ 1829 1
s 8576
= 8577 0
s 61
s 1829
= 8580 177
refl 8579
law 8582
subst 8581 61 0 313 8583
= 8577 177
add0 61
law 8586
refl 8575
law 8588
subst 8585 1710 61 8587 8589
subst 8578 8579 177 8584 8590
addS 61 1
law 8592
subst 8574 8575 177 8591 8593
mulS 57 0
law 8595
subst 8571 8572 177 8594 8596
intro 8597
gen 8598
mp 8563 8569 8599
mp 63 8559 8600
intro 8601
* 8 57
= 8603 0
+ 51 0
+ 8226 8
= 8606 0
= 8606 16
refl 8605
law 8609
subst 8608 51 1 8231 8610
subst 8607 5 0 7019 8611
mulS 0 1
law 8613
subst 8604 8605 0 8612 8614
gen 8615
mp 60 8602 8616
intro 8617
* 1 177
= 8619 1
imp 55 8620
all 8621
* 1 1
= 8623 1
ind 55
mul0 1
law 8626
mp 8624 8625 8627
* 1 9
= 8629 0
+ 507 1
= 8631 0
add0 54
law 8633
subst 8632 54 1 313 8634
mulS 1 0
law 8636
subst 8630 988 1 8635 8637
intro 8638
gen 8639
mp 8622 8628 8640
mp 56 8618 8641
intro 8642
gen 8231
mp 53 8643 8644
intro 8645
= 114 28
= 113 20
imp 8647 8648
= 129 11
imp 8650 4910
all 8651
spec 43 20 313
spec 8652 8 8653
spec 8649 0 8654
= 136 0
= 7506 0
spec 17 8 7034
subst 8657 16 11 8658 313
subst 8656 45 11 8659 7549
mp 39 8655 8660
intro 8661
gen 8662
gen 8663
gen 8664
mp 50 8646 8665
intro 8666
+ 20 177
= 8668 7391
imp 8669 40
imp 41 8670
all 8671
= 1986 2
imp 8673 105
ind 41
subst 8192 2 0 3553 313
subst 213 1986 0 8676 7412
intro 8677
mp 8674 8675 8678
= 7501 12
inj 28 11
law 8681
+ 113 9
= 8683 0
subst 8684 7391 12 8426 313
= 0 8683
addS 20 0
law 8687
refl 8668
law 8689
subst 8686 8668 7501 8688 8690
subst 7504 8668 12 8685 8691
mp 8680 8682 8692
mp 39 313 8693
intro 8694
intro 8695
gen 8696
mp 8672 8679 8697
gen 8698
gen 8699
mp 44 8667 8700
intro 8701
+ 113 21
= 8703 0
+ 214 8
= 8705 0
+ 7055 0
+ 7056 0
+ 20 114
= 8708 8709
spec 7988 20 7989
spec 8710 0 8711
= 8705 16
spec 7517 8 7518
refl 22
law 8715
subst 8713 21 7055 8714 8716
subst 8706 8707 34 8712 8717
= 0 8705
+ 214 0
+ 113 28
= 8720 8721
= 8120 8030
all 8723
spec 26 20 313
spec 8724 8 8725
spec 8722 0 8726
subst 8719 22 23 8727 8716
subst 8704 22 34 8718 8728
gen 8729
gen 8730
gen 8731
mp 38 8702 8732
intro 8733
+ 20 16
+ 136 20
= 0 8736
spec 8724 0 8725
spec 7987 8 8738
refl 29
law 8740
subst 8737 29 8735 8739 8741
= 8703 114
refl 23
law 8744
subst 8743 11 16 7422 8745
subst 8704 8735 29 8742 8746
subst 8706 23 29 8747 8727
gen 8748
gen 8749
gen 8750
mp 33 8734 8751
intro 8752
+ 21 177
+ 20 7391
= 8754 8755
imp 24 8756
all 8757
+ 11 1
+ 8 2
= 8759 8760
ind 24
+ 21 1
= 8763 0
= 21 28
= 0 1986
refl 2
law 8767
subst 8766 2 0 3553 8768
refl 11
law 8770
subst 8765 0 2 8769 8771
add0 11
law 8773
subst 8764 11 8760 8772 8774
mp 8761 8762 8775
+ 214 9
= 8777 0
s 22
s 8705
= 8780 0
s 23
s 8703
= 8783 0
+ 20 12
+ 113 8377
= 8786 114
= 0 7405
subst 8788 7391 12 8426 7470
refl 8785
law 8790
subst 8787 12 7391 8789 8791
= 0 8786
addS 20 11
law 8794
subst 8793 8785 8782 8795 8791
subst 8784 8785 8755 8792 8796
= 8780 177
refl 8779
law 8799
subst 8798 22 23 313 8800
subst 8781 8782 8755 8797 8801
addS 21 0
law 8803
subst 8778 8779 8755 8802 8804
intro 8805
gen 8806
mp 8758 8776 8807
gen 8808
gen 8809
mp 27 8753 8810
intro 8811
+ 177 8
= 7391 8813
imp 17 8814
all 8815
= 2 5
ind 17
= 0 1980
refl 5
law 8820
subst 8819 5 0 7019 8821
subst 8190 0 5 8822 3553
mp 8817 8818 8823
= 8377 0
s 16
+ 9 20
= 0 8827
spec 14 0 313
spec 13 8 8829
refl 8813
law 8831
subst 8828 8813 8826 8830 8832
= 8377 177
refl 12
law 8835
subst 8834 11 16 313 8836
subst 8825 8826 8813 8833 8837
subst 7406 12 8813 8838 8426
intro 8839
gen 8840
mp 8816 8824 8841
gen 8842
mp 19 8812 8843
intro 8844
+ 9 177
s 7391
= 8846 8847
imp 13 8848
all 8849
+ 177 1
= 8851 7039
ind 13
+ 9 1
= 8854 0
subst 7355 0 2 8769 7380
add0 177
law 8857
subst 8855 177 7039 8856 8858
mp 8852 8853 8859
+ 160 9
= 8861 0
s 10
s 7407
= 8864 0
s 12
s 8377
= 8867 177
refl 8866
law 8869
subst 8868 12 7391 8789 8870
= 8864 177
refl 8863
law 8873
subst 8872 10 12 313 8874
subst 8865 8866 8847 8871 8875
addS 9 0
law 8877
subst 8862 8863 8847 8876 8878
intro 8879
gen 8880
mp 8850 8860 8881
gen 8882
mp 15 8845 8883
intro 8884
+ 1 177
= 8886 177
imp 6 8887
all 8888
ind 6
mp 863 8890 1994
+ 1 9
= 8892 0
s 5
s 1980
= 8895 177
refl 8894
law 8897
subst 8896 5 0 313 8898
addS 1 0
law 8900
subst 8893 8894 177 8899 8901
intro 8902
gen 8903
mp 8889 8891 8904
mp 7 8885 8905
intro 8906
gen 3553
mp 4 8907 8908"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n3) = ((n1 + n2) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False) → ((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * (n0 + n1)) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n3) = ((n1 + n2) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 + n1)) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) :=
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
