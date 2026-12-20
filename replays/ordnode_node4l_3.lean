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
v n1
* 2 3
v n0
+ 4 5
v n3
v n2
+ 7 8
+ 9 1
= 6 10
bot
imp 11 12
all 13
imp 14 12
+ 7 5
s 2
* 17 8
= 16 18
imp 19 12
all 20
imp 21 12
+ 3 5
= 23 18
imp 24 12
all 25
imp 26 12
imp 22 27
imp 15 28
all 29
all 30
all 31"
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
* 279 20
s 280
+ 281 0
= 282 8
imp 283 95
all 284
imp 285 95
imp 286 95
* 279 113
s 288
+ 289 0
= 290 8
imp 291 95
all 292
imp 293 95
imp 294 95
= 11 288
imp 296 95
all 297
imp 298 95
imp 295 299
* 279 8
hyp
spec 210 301 302
spec 300 0 303
+ 214 57
* 305 279
s 279
s 307
* 280 308
+ 306 309
s 308
* 8 311
+ 310 312
s 313
+ 314 0
= 315 313
imp 316 95
all 317
imp 318 95
+ 21 57
* 320 279
* 301 308
+ 321 322
* 0 311
+ 323 324
spec 173 325 302
* 278 8
* 327 279
* 113 308
+ 328 329
* 281 311
+ 330 331
+ 332 0
= 333 313
imp 334 95
all 335
imp 336 95
= 315 332
imp 338 95
all 339
imp 340 95
+ 244 57
* 342 279
* 288 308
+ 343 344
* 20 311
+ 345 346
s 347
+ 348 0
* 278 20
* 350 279
* 128 308
+ 351 352
* 289 311
+ 353 354
= 349 355
imp 356 95
all 357
imp 358 95
+ 355 0
= 360 8
imp 361 95
all 362
imp 363 95
= 349 8
imp 365 95
all 366
imp 367 95
imp 364 368
imp 359 369
+ 241 128
+ 371 57
* 372 279
* 279 128
* 374 308
+ 373 375
* 113 311
+ 376 377
s 378
+ 379 0
= 380 20
imp 381 95
all 382
imp 383 95
= 380 8
imp 385 95
all 386
imp 387 95
imp 109 388
imp 384 389
all 390
* 278 0
* 392 279
* 20 308
+ 393 394
s 301
* 396 311
+ 395 397
s 325
spec 126 399 302
spec 391 398 400
spec 370 325 401
+ 278 350
+ 399 403
= 404 398
spec 339 403 302
* 278 113
+ 278 407
+ 314 408
= 409 0
* 311 0
s 311
s 412
s 413
s 414
s 415
s 416
s 417
s 418
s 419
s 420
s 421
s 422
* 423 8
* 308 20
+ 425 311
+ 424 426
+ 411 427
= 0 332
= 332 0
* 1 8
+ 425 1
+ 431 432
+ 411 433
+ 225 311
+ 424 435
+ 54 436
+ 434 437
+ 433 436
= 439 427
+ 311 1
= 441 311
* 308 113
+ 443 1
+ 225 444
* 423 20
* 1 113
+ 447 311
+ 446 448
+ 445 449
+ 443 311
+ 446 451
= 450 452
+ 411 445
+ 54 449
+ 454 455
+ 411 452
= 456 457
imp 453 458
imp 442 459
* 308 128
+ 461 1
+ 447 462
* 423 113
* 1 128
+ 465 311
+ 464 466
+ 463 467
= 468 8
+ 411 463
+ 54 467
+ 470 471
+ 411 8
= 472 473
imp 469 474
imp 442 475
all 476
= 441 20
* 308 241
+ 479 1
+ 465 480
* 423 128
* 1 241
+ 483 311
+ 482 484
+ 481 485
= 486 8
+ 411 481
+ 54 485
+ 488 489
= 490 251
imp 487 491
imp 478 492
all 493
all 494
* 308 240
+ 496 1
+ 483 497
+ 498 113
= 499 8
+ 411 498
+ 54 113
+ 501 502
= 503 251
imp 500 504
imp 478 505
all 506
all 507
all 508
+ 411 128
+ 510 502
= 511 251
imp 245 512
imp 478 513
all 514
all 515
all 516
all 517
+ 311 241
= 519 20
+ 510 249
= 521 251
imp 245 522
imp 520 523
all 524
all 525
all 526
all 527
all 528
spec 260 311 302
spec 529 1 530
spec 518 433 531
spec 509 436 532
spec 495 311 533
spec 477 427 534
spec 460 0 535
spec 3 311 302
mp 442 536 537
+ 432 435
= 539 426
+ 1 423
= 541 423
+ 444 448
= 543 451
+ 54 444
* 423 0
+ 546 448
+ 545 547
+ 546 451
= 548 549
imp 544 550
imp 542 551
+ 462 466
= 553 8
+ 54 462
+ 546 466
+ 555 556
+ 546 8
= 557 558
imp 554 559
imp 542 560
all 561
= 541 20
+ 480 484
= 564 8
+ 54 480
+ 546 484
+ 566 567
= 568 251
imp 565 569
imp 563 570
all 571
all 572
+ 497 113
= 574 8
+ 54 497
+ 546 113
+ 576 577
= 578 251
imp 575 579
imp 563 580
all 581
all 582
all 583
+ 54 128
+ 585 577
= 586 251
imp 245 587
imp 563 588
all 589
all 590
all 591
all 592
+ 1 241
= 594 20
+ 585 249
= 596 251
imp 245 597
imp 595 598
all 599
all 600
all 601
all 602
all 603
spec 260 1 302
spec 604 423 605
spec 593 432 606
spec 584 435 607
spec 573 423 608
spec 562 426 609
spec 552 8 610
spec 6 423 302
mp 542 611 612
+ 1 311
= 614 311
+ 308 1
= 616 308
* 308 0
+ 618 1
+ 54 311
+ 619 620
+ 618 311
= 621 622
imp 615 623
imp 617 624
= 614 8
+ 618 8
= 621 627
imp 626 628
imp 617 629
all 630
= 616 20
= 621 251
imp 626 633
imp 632 634
all 635
all 636
+ 1 113
= 638 8
+ 619 502
= 640 251
imp 639 641
imp 632 642
all 643
all 644
all 645
+ 618 128
+ 647 502
= 648 251
imp 245 649
imp 632 650
all 651
all 652
all 653
all 654
+ 308 241
= 656 20
+ 647 249
= 658 251
imp 245 659
imp 657 660
all 661
all 662
all 663
all 664
all 665
spec 260 308 302
spec 666 1 667
spec 655 1 668
spec 646 311 669
spec 637 308 670
spec 631 311 671
spec 625 20 672
spec 3 308 302
mp 617 673 674
spec 6 311 302
mp 615 675 676
mp 540 613 677
mp 440 538 678
= 397 437
= 395 434
* 311 8
+ 682 445
= 330 683
= 331 0
+ 683 0
= 332 686
imp 685 687
imp 684 688
= 353 8
= 354 0
= 355 11
imp 691 692
imp 690 693
all 694
* 407 279
* 241 308
+ 696 697
= 698 8
+ 698 20
= 700 11
imp 213 701
imp 699 702
all 703
all 704
spec 220 395 302
spec 705 397 706
spec 695 434 707
spec 689 437 708
= 330 0
+ 225 1
+ 431 711
+ 411 712
+ 54 433
+ 713 714
+ 712 433
= 716 433
+ 447 1
+ 225 718
+ 719 445
= 720 445
+ 411 719
+ 54 445
+ 722 723
= 724 454
imp 721 725
imp 442 726
+ 465 1
+ 447 728
+ 729 463
= 730 8
+ 411 729
+ 54 463
+ 732 733
= 734 473
imp 731 735
imp 442 736
all 737
+ 483 1
+ 465 739
+ 740 481
= 741 8
+ 411 740
+ 54 481
+ 743 744
= 745 251
imp 742 746
imp 478 747
all 748
all 749
* 1 240
+ 751 1
+ 483 752
+ 753 113
= 754 8
+ 411 753
+ 756 502
= 757 251
imp 755 758
imp 478 759
all 760
all 761
all 762
spec 518 712 531
spec 763 433 764
spec 750 311 765
spec 738 433 766
spec 727 0 767
mp 442 768 537
+ 711 432
= 770 432
+ 1 1
= 772 1
+ 718 444
= 774 444
+ 54 718
+ 776 545
= 777 545
imp 775 778
imp 773 779
+ 728 462
= 781 8
+ 54 728
+ 783 555
+ 54 8
= 784 785
imp 782 786
imp 773 787
all 788
= 772 20
+ 739 480
= 791 8
+ 54 739
+ 793 566
= 794 251
imp 792 795
imp 790 796
all 797
all 798
+ 752 113
= 800 8
+ 54 752
+ 802 502
= 803 251
imp 801 804
imp 790 805
all 806
all 807
all 808
+ 585 502
= 810 251
imp 245 811
imp 790 812
all 813
all 814
all 815
all 816
spec 604 1 605
spec 817 711 818
spec 809 432 819
spec 799 1 820
spec 789 432 821
spec 780 8 822
spec 3 1 302
mp 773 823 824
+ 1 308
= 826 308
+ 54 1
+ 828 619
= 829 619
imp 773 830
imp 827 831
= 772 8
= 829 627
imp 833 834
imp 827 835
all 836
= 826 20
= 829 251
imp 833 839
imp 838 840
all 841
all 842
+ 618 113
+ 828 844
= 845 251
imp 639 846
imp 838 847
all 848
all 849
all 850
+ 585 844
= 852 251
imp 245 853
imp 838 854
all 855
all 856
all 857
all 858
spec 604 308 605
spec 859 1 860
spec 851 1 861
spec 843 308 862
spec 837 1 863
spec 832 20 864
spec 6 308 302
mp 827 865 866
mp 773 867 824
mp 771 825 868
mp 717 769 869
= 394 714
= 393 713
+ 682 719
= 328 873
= 329 0
+ 873 0
= 330 876
imp 875 877
imp 874 878
= 351 8
= 352 0
= 353 11
imp 881 882
imp 880 883
all 884
= 696 8
+ 696 20
= 887 11
imp 213 888
imp 886 889
all 890
all 891
spec 220 393 302
spec 892 394 893
spec 885 713 894
spec 879 714 895
= 328 0
* 279 392
* 279 327
= 899 0
+ 392 712
* 279 901
* 279 712
= 903 712
* 279 278
= 905 311
* 279 719
= 907 719
+ 392 719
* 279 909
= 910 722
imp 908 911
imp 906 912
* 279 729
= 914 8
+ 392 729
* 279 916
= 917 473
imp 915 918
imp 906 919
all 920
= 905 20
* 279 740
= 923 8
+ 392 740
* 279 925
= 926 251
imp 924 927
imp 922 928
all 929
all 930
= 288 8
+ 392 113
* 279 933
= 934 251
imp 932 935
imp 922 936
all 937
all 938
all 939
= 374 20
* 279 267
= 942 251
imp 932 943
imp 941 944
all 945
all 946
all 947
all 948
spec 276 279 302
spec 949 278 950
spec 940 712 951
spec 931 311 952
spec 921 712 953
spec 913 0 954
= 905 0
* 279 57
+ 957 279
= 958 0
+ 279 279
= 960 0
+ 279 278
s 962
= 963 177
= 962 0
+ 279 57
s 966
= 967 177
= 966 0
+ 279 1
s 970
= 971 177
spec 3 279 302
refl 971
law 974
subst 972 970 279 973 975
addS 279 1
law 977
subst 969 971 307 976 978
refl 967
law 980
subst 968 966 307 979 981
addS 279 57
law 983
subst 965 967 308 982 984
refl 963
law 986
subst 964 962 308 985 987
addS 279 278
law 989
subst 961 963 311 988 990
= 279 279
= 957 279
= 279 0
+ 279 0
= 958 995
imp 994 996
imp 993 997
= 957 8
= 958 11
imp 994 1000
imp 999 1001
all 1002
+ 957 20
= 1004 11
imp 213 1005
imp 999 1006
all 1007
all 1008
spec 220 957 302
spec 1009 279 1010
spec 1003 279 1011
spec 998 279 1012
spec 59 279 302
mp 993 1013 1014
refl 279
law 1016
mp 992 1015 1017
subst 959 960 311 991 1018
mulS 279 57
law 1020
subst 956 958 311 1019 1021
mp 906 955 1022
* 279 711
= 1024 711
* 279 1
= 1026 1
* 279 718
= 1028 718
* 279 776
= 1030 776
imp 1029 1031
imp 1027 1032
* 279 728
= 1034 8
* 279 783
= 1036 785
imp 1035 1037
imp 1027 1038
all 1039
= 1026 20
* 279 739
= 1042 8
* 279 793
= 1044 251
imp 1043 1045
imp 1041 1046
all 1047
all 1048
* 279 502
= 1050 251
imp 932 1051
imp 1041 1052
all 1053
all 1054
all 1055
spec 949 1 950
spec 1056 711 1057
spec 1049 1 1058
spec 1040 711 1059
spec 1033 8 1060
spec 52 279 302
mp 1027 1061 1062
* 279 828
= 1064 828
imp 1027 1065
imp 1027 1066
= 1026 8
= 1064 785
imp 1068 1069
imp 1027 1070
all 1071
= 1064 251
imp 1068 1073
imp 1041 1074
all 1075
all 1076
spec 1056 1 1057
spec 1077 1 1078
spec 1072 1 1079
spec 1067 20 1080
mp 1027 1081 1062
mp 1027 1082 1062
mp 1025 1063 1083
mp 904 1023 1084
= 392 901
= 327 0
* 279 0
= 899 1088
imp 1087 1089
imp 992 1090
= 279 8
= 350 0
* 279 350
= 1094 65
imp 1093 1095
imp 1092 1096
all 1097
= 280 65
imp 213 1099
imp 1092 1100
all 1101
all 1102
spec 238 279 302
spec 1103 392 1104
spec 1098 279 1105
spec 1091 901 1106
mp 992 1107 1017
+ 61 712
* 278 1109
* 278 712
= 1111 712
* 278 57
= 1113 278
* 278 719
= 1115 719
+ 61 719
* 278 1117
= 1118 909
imp 1116 1119
imp 1114 1120
* 278 729
= 1122 8
+ 61 729
* 278 1124
+ 392 8
= 1125 1126
imp 1123 1127
imp 1114 1128
all 1129
= 1113 20
* 278 740
= 1132 8
+ 61 740
* 278 1134
= 1135 251
imp 1133 1136
imp 1131 1137
all 1138
all 1139
= 407 8
+ 61 113
* 278 1142
= 1143 251
imp 1141 1144
imp 1131 1145
all 1146
all 1147
all 1148
* 278 128
= 1150 20
* 278 267
= 1152 251
imp 1141 1153
imp 1151 1154
all 1155
all 1156
all 1157
all 1158
spec 276 278 302
spec 1159 57 1160
spec 1149 712 1161
spec 1140 278 1162
spec 1130 712 1163
spec 1121 0 1164
spec 59 278 302
mp 1114 1165 1166
* 278 711
= 1168 711
* 278 1
= 1170 1
* 278 718
= 1172 718
* 278 776
= 1174 776
imp 1173 1175
imp 1171 1176
* 278 728
= 1178 8
* 278 783
= 1180 785
imp 1179 1181
imp 1171 1182
all 1183
= 1170 20
* 278 739
= 1186 8
* 278 793
= 1188 251
imp 1187 1189
imp 1185 1190
all 1191
all 1192
* 278 502
= 1194 251
imp 1141 1195
imp 1185 1196
all 1197
all 1198
all 1199
spec 1159 1 1160
spec 1200 711 1201
spec 1193 1 1202
spec 1184 711 1203
spec 1177 8 1204
spec 52 278 302
mp 1171 1205 1206
* 278 828
= 1208 828
imp 1171 1209
imp 1171 1210
= 1170 8
= 1208 785
imp 1212 1213
imp 1171 1214
all 1215
= 1208 251
imp 1212 1217
imp 1185 1218
all 1219
all 1220
spec 1200 1 1201
spec 1221 1 1222
spec 1216 1 1223
spec 1211 20 1224
mp 1171 1225 1206
mp 1171 1226 1206
mp 1169 1207 1227
mp 1112 1167 1228
= 0 1109
= 278 278
= 327 392
imp 105 1232
imp 1231 1233
= 278 8
= 350 65
imp 213 1236
imp 1235 1237
all 1238
all 1239
spec 238 278 302
spec 1240 0 1241
spec 1239 278 1242
spec 1234 1109 1243
refl 278
law 1245
mp 1231 1244 1246
* 57 8
+ 1248 719
= 0 1249
= 1249 0
add0 0
law 1252
+ 0 712
+ 8 719
= 1255 11
= 719 0
add0 1
law 1258
+ 1 711
+ 1 718
= 1261 5
= 718 0
= 718 2
spec 55 20 302
refl 711
law 1266
subst 1264 225 1 1265 1267
subst 1263 772 1 1259 1268
refl 1260
law 1270
subst 1262 711 1 1269 1271
+ 0 718
= 719 1273
spec 55 8 302
refl 712
law 1276
subst 1274 431 1 1275 1277
subst 1257 1260 772 1272 1278
subst 1257 772 1 1259 1279
refl 1254
law 1281
subst 1256 712 1 1280 1282
+ 0 719
= 1249 1284
spec 62 0 302
refl 1109
law 1287
subst 1285 61 0 1286 1288
subst 1251 1254 2 1283 1289
subst 1251 2 0 1253 1290
subst 1250 1109 0 1291 1288
mp 1230 1247 1292
subst 1087 1110 901 1229 1293
mp 1086 1108 1294
subst 900 902 713 1085 1295
* 327 0
* 0 327
= 1297 1298
spec 72 392 302
spec 1299 279 1300
subst 897 898 713 1296 1301
mp 872 896 1302
= 443 0
* 57 20
+ 1305 1
+ 431 1306
+ 54 1307
* 308 1308
* 308 1307
= 1310 433
* 308 1
= 1312 1
* 57 113
+ 1314 1
+ 225 1315
* 308 1316
= 1317 445
+ 54 1316
* 308 1319
= 1320 723
imp 1318 1321
imp 1313 1322
* 57 128
+ 1324 1
+ 447 1325
* 308 1326
= 1327 8
+ 54 1326
* 308 1329
= 1330 785
imp 1328 1331
imp 1313 1332
all 1333
= 1312 20
* 57 241
+ 1336 1
+ 465 1337
* 308 1338
= 1339 8
+ 54 1338
* 308 1341
= 1342 251
imp 1340 1343
imp 1335 1344
all 1345
all 1346
= 443 8
* 308 502
= 1349 251
imp 1348 1350
imp 1335 1351
all 1352
all 1353
all 1354
= 461 20
* 308 267
= 1357 251
imp 1348 1358
imp 1356 1359
all 1360
all 1361
all 1362
all 1363
spec 276 308 302
spec 1364 1 1365
spec 1355 1307 1366
spec 1347 1 1367
spec 1334 433 1368
spec 1323 0 1369
spec 52 308 302
mp 1313 1370 1371
* 308 1306
= 1373 432
* 308 1315
= 1375 444
+ 54 1315
* 308 1377
= 1378 545
imp 1376 1379
imp 1313 1380
* 308 1325
= 1382 8
+ 54 1325
* 308 1384
= 1385 785
imp 1383 1386
imp 1313 1387
all 1388
* 308 1337
= 1390 8
+ 54 1337
* 308 1392
= 1393 251
imp 1391 1394
imp 1335 1395
all 1396
all 1397
spec 1355 1306 1366
spec 1398 1 1399
spec 1389 432 1400
spec 1381 8 1401
mp 1313 1402 1371
* 308 57
= 1404 308
+ 61 1
* 308 1406
= 1407 619
imp 1313 1408
imp 1405 1409
= 1312 8
= 1407 627
imp 1411 1412
imp 1405 1413
all 1414
= 1404 20
= 1407 251
imp 1411 1417
imp 1416 1418
all 1419
all 1420
* 308 1142
= 1422 251
imp 1348 1423
imp 1416 1424
all 1425
all 1426
all 1427
spec 1364 57 1365
spec 1428 1 1429
spec 1421 308 1430
spec 1415 1 1431
spec 1410 20 1432
spec 59 308 302
mp 1405 1433 1434
mp 1313 1435 1371
mp 1374 1403 1436
mp 1311 1372 1437
= 20 1308
= 308 308
= 113 0
= 443 618
imp 1441 1442
imp 1440 1443
= 308 8
= 128 0
= 461 65
imp 1446 1447
imp 1445 1448
all 1449
= 425 65
imp 213 1451
imp 1445 1452
all 1453
all 1454
spec 238 308 302
spec 1455 20 1456
spec 1450 308 1457
spec 1444 1308 1458
refl 308
law 1460
mp 1440 1459 1461
+ 431 1316
= 0 1463
= 1463 0
+ 1 20
spec 6 20 302
+ 1 1307
+ 1 1316
= 1469 5
= 1316 0
+ 1 1306
+ 1 1315
= 1473 5
= 1315 0
+ 20 1
add0 20
law 1477
= 1315 2
spec 62 20 302
refl 1306
law 1481
subst 1479 1305 20 1480 1482
subst 1475 1476 20 1478 1483
refl 1472
law 1485
subst 1474 1306 20 1484 1486
+ 0 1315
= 1316 1488
refl 1307
law 1490
subst 1489 431 1 1275 1491
subst 1471 1472 1466 1487 1492
subst 1471 1466 20 1467 1493
refl 1468
law 1495
subst 1470 1307 20 1494 1496
+ 0 1316
= 1463 1498
spec 55 0 302
refl 1308
law 1501
subst 1499 54 1 1500 1502
subst 1465 1468 1466 1497 1503
subst 1465 1466 20 1467 1504
subst 1464 1308 20 1505 1502
mp 1439 1462 1506
subst 1304 1309 714 1438 1507
* 113 0
* 0 113
= 1509 1510
spec 72 20 302
spec 1511 308 1512
subst 875 425 714 1508 1513
mp 871 1303 1514
subst 710 715 434 870 1515
mp 681 709 1516
* 311 396
* 311 281
= 1519 0
+ 225 57
+ 301 1521
+ 54 1522
* 311 1523
* 311 1522
= 1525 436
* 311 1
= 1527 1
+ 447 57
+ 280 1529
* 311 1530
= 1531 449
+ 54 1530
* 311 1533
= 1534 455
imp 1532 1535
imp 1528 1536
+ 465 57
+ 288 1538
* 311 1539
= 1540 8
+ 54 1539
* 311 1542
= 1543 785
imp 1541 1544
imp 1528 1545
all 1546
= 1527 20
+ 483 57
+ 374 1549
* 311 1550
= 1551 8
+ 54 1550
* 311 1553
= 1554 251
imp 1552 1555
imp 1548 1556
all 1557
all 1558
* 311 113
= 1560 8
* 311 502
= 1562 251
imp 1561 1563
imp 1548 1564
all 1565
all 1566
all 1567
* 311 128
= 1569 20
* 311 267
= 1571 251
imp 1561 1572
imp 1570 1573
all 1574
all 1575
all 1576
all 1577
spec 276 311 302
spec 1578 1 1579
spec 1568 1522 1580
spec 1559 1 1581
spec 1547 436 1582
spec 1537 0 1583
spec 52 311 302
mp 1528 1584 1585
* 311 1521
= 1587 435
* 311 279
= 1589 423
* 311 1529
= 1591 448
+ 1088 1529
* 311 1593
= 1594 547
imp 1592 1595
imp 1590 1596
* 311 1538
= 1598 8
+ 1088 1538
* 311 1600
= 1601 558
imp 1599 1602
imp 1590 1603
all 1604
= 1589 20
* 311 1549
= 1607 8
+ 1088 1549
* 311 1609
= 1610 251
imp 1608 1611
imp 1606 1612
all 1613
all 1614
+ 1088 113
* 311 1616
= 1617 251
imp 1561 1618
imp 1606 1619
all 1620
all 1621
all 1622
spec 1578 279 1579
spec 1623 1521 1624
spec 1615 423 1625
spec 1605 435 1626
spec 1597 8 1627
= 1589 0
* 311 278
+ 1630 311
= 1631 0
+ 417 311
= 1633 0
+ 417 308
s 1635
= 1636 177
= 1635 0
+ 417 307
s 1639
= 1640 177
= 1639 0
+ 417 279
s 1643
= 1644 177
= 1643 0
+ 417 278
s 1647
= 1648 177
= 1647 0
+ 417 57
s 1651
= 1652 177
= 1651 0
+ 417 1
s 1655
= 1656 177
spec 3 417 302
refl 1656
law 1659
subst 1657 1655 417 1658 1660
addS 417 1
law 1662
subst 1654 1656 418 1661 1663
refl 1652
law 1665
subst 1653 1651 418 1664 1666
addS 417 57
law 1668
subst 1650 1652 419 1667 1669
refl 1648
law 1671
subst 1649 1647 419 1670 1672
addS 417 278
law 1674
subst 1646 1648 420 1673 1675
refl 1644
law 1677
subst 1645 1643 420 1676 1678
addS 417 279
law 1680
subst 1642 1644 421 1679 1681
refl 1640
law 1683
subst 1641 1639 421 1682 1684
addS 417 307
law 1686
subst 1638 1640 422 1685 1687
refl 1636
law 1689
subst 1637 1635 422 1688 1690
addS 417 308
law 1692
subst 1634 1636 423 1691 1693
= 311 311
= 1630 417
= 311 0
+ 417 0
= 1631 1698
imp 1697 1699
imp 1696 1700
= 1630 8
= 1631 11
imp 1697 1703
imp 1702 1704
all 1705
+ 1630 20
= 1707 11
imp 213 1708
imp 1702 1709
all 1710
all 1711
spec 220 1630 302
spec 1712 311 1713
spec 1706 417 1714
spec 1701 311 1715
= 1630 0
* 311 57
+ 1718 311
= 1719 0
+ 311 311
= 1721 0
+ 311 308
s 1723
= 1724 177
= 1723 0
+ 311 307
s 1727
= 1728 177
= 1727 0
+ 311 279
s 1731
= 1732 177
= 1731 0
+ 311 278
s 1735
= 1736 177
= 1735 0
+ 311 57
s 1739
= 1740 177
= 1739 0
s 441
= 1743 177
refl 1743
law 1745
subst 1744 441 311 537 1746
addS 311 1
law 1748
subst 1742 1743 412 1747 1749
refl 1740
law 1751
subst 1741 1739 412 1750 1752
addS 311 57
law 1754
subst 1738 1740 413 1753 1755
refl 1736
law 1757
subst 1737 1735 413 1756 1758
addS 311 278
law 1760
subst 1734 1736 414 1759 1761
refl 1732
law 1763
subst 1733 1731 414 1762 1764
addS 311 279
law 1766
subst 1730 1732 415 1765 1767
refl 1728
law 1769
subst 1729 1727 415 1768 1770
addS 311 307
law 1772
subst 1726 1728 416 1771 1773
refl 1724
law 1775
subst 1725 1723 416 1774 1776
addS 311 308
law 1778
subst 1722 1724 417 1777 1779
= 1718 311
+ 311 0
= 1719 1782
imp 1697 1783
imp 1781 1784
= 1718 8
= 1719 11
imp 1697 1787
imp 1786 1788
all 1789
+ 1718 20
= 1791 11
imp 213 1792
imp 1786 1793
all 1794
all 1795
spec 220 1718 302
spec 1796 311 1797
spec 1790 311 1798
spec 1785 311 1799
spec 59 311 302
mp 1781 1800 1801
refl 311
law 1803
mp 1695 1802 1804
subst 1720 1721 417 1780 1805
mulS 311 57
law 1807
subst 1717 1719 417 1806 1808
mp 1696 1716 1809
mp 1695 1810 1804
subst 1632 1633 423 1694 1811
mulS 311 278
law 1813
subst 1629 1631 423 1812 1814
mp 1590 1628 1815
+ 54 57
* 311 1817
= 1818 620
imp 1781 1819
imp 1528 1820
= 1818 785
imp 1786 1822
imp 1528 1823
all 1824
= 1818 251
imp 1786 1826
imp 1548 1827
all 1828
all 1829
spec 1568 57 1580
spec 1830 1 1831
spec 1825 311 1832
spec 1821 20 1833
mp 1528 1834 1585
mp 1781 1835 1801
mp 1588 1816 1836
mp 1526 1586 1837
= 396 1523
= 281 0
= 1519 411
imp 1840 1841
imp 1695 1842
= 311 8
= 289 0
* 311 289
= 1846 65
imp 1845 1847
imp 1844 1848
all 1849
* 311 20
= 1851 65
imp 213 1852
imp 1844 1853
all 1854
all 1855
spec 238 311 302
spec 1856 396 1857
spec 1850 311 1858
spec 1843 1523 1859
mp 1695 1860 1804
+ 57 301
+ 57 280
= 1863 0
+ 431 1521
+ 54 1865
+ 301 711
+ 54 1867
+ 1866 1868
+ 1865 1867
= 1870 1522
+ 225 1529
+ 280 718
+ 1872 1873
= 1874 1530
+ 54 1872
+ 54 1873
+ 1876 1877
= 1878 1533
imp 1875 1879
imp 773 1880
+ 447 1538
+ 288 728
+ 1882 1883
= 1884 8
+ 54 1882
+ 54 1883
+ 1886 1887
= 1888 785
imp 1885 1889
imp 773 1890
all 1891
+ 465 1549
+ 374 739
+ 1893 1894
= 1895 8
+ 54 1893
+ 54 1894
+ 1897 1898
= 1899 251
imp 1896 1900
imp 790 1901
all 1902
all 1903
+ 751 57
+ 483 1905
+ 1906 113
= 1907 8
+ 54 1906
+ 1909 502
= 1910 251
imp 1908 1911
imp 790 1912
all 1913
all 1914
all 1915
spec 817 1865 818
spec 1916 1867 1917
spec 1904 1 1918
spec 1892 1522 1919
spec 1881 0 1920
mp 773 1921 824
+ 1521 711
= 1923 1521
+ 1 279
= 1925 279
+ 1529 718
= 1927 1529
+ 54 1529
+ 1088 718
+ 1929 1930
= 1931 1593
imp 1928 1932
imp 1926 1933
+ 1538 728
= 1935 8
+ 54 1538
+ 1088 728
+ 1937 1938
+ 1088 8
= 1939 1940
imp 1936 1941
imp 1926 1942
all 1943
= 1925 20
+ 1549 739
= 1946 8
+ 54 1549
+ 1088 739
+ 1948 1949
= 1950 251
imp 1947 1951
imp 1945 1952
all 1953
all 1954
+ 1905 113
= 1956 8
+ 54 1905
+ 1958 1616
= 1959 251
imp 1957 1960
imp 1945 1961
all 1962
all 1963
all 1964
+ 585 1616
= 1966 251
imp 245 1967
imp 1945 1968
all 1969
all 1970
all 1971
all 1972
spec 604 279 605
spec 1973 1521 1974
spec 1965 711 1975
spec 1955 279 1976
spec 1944 1521 1977
spec 1934 8 1978
spec 6 279 302
mp 1926 1979 1980
+ 57 1
= 1982 57
+ 1817 828
= 1984 1817
imp 1983 1985
imp 773 1986
= 1982 8
= 1984 785
imp 1988 1989
imp 773 1990
all 1991
= 1984 251
imp 1988 1993
imp 790 1994
all 1995
all 1996
+ 57 113
= 1998 8
+ 1817 502
= 2000 251
imp 1999 2001
imp 790 2002
all 2003
all 2004
all 2005
spec 817 57 818
spec 2006 1 2007
spec 1997 1 2008
spec 1992 57 2009
spec 1987 20 2010
mp 773 2011 824
spec 3 57 302
mp 1983 2012 2013
mp 1924 1981 2014
mp 1871 1922 2015
= 301 1868
= 57 1866
+ 431 1872
= 57 2019
= 280 0
+ 2019 0
= 1863 2022
imp 2021 2023
imp 2020 2024
= 57 8
= 288 0
+ 57 288
= 2028 11
imp 2027 2029
imp 2026 2030
all 2031
+ 57 20
= 2033 11
imp 213 2034
imp 2026 2035
all 2036
all 2037
spec 220 57 302
spec 2038 301 2039
spec 2032 1866 2040
spec 2025 1868 2041
= 57 1865
= 57 0
+ 431 0
= 57 2045
imp 2044 2046
spec 230 0 302
spec 229 57 2048
spec 2047 1865 2049
= 57 1521
= 57 226
imp 2044 2052
+ 447 0
= 8 2054
imp 105 2055
all 2056
spec 230 8 302
spec 2057 57 2058
spec 2053 1521 2059
= 57 57
= 57 2054
imp 2044 2062
+ 465 0
= 8 2064
imp 105 2065
all 2066
spec 230 20 302
spec 2067 57 2068
spec 2063 57 2069
refl 57
law 2071
mp 2061 2070 2072
mp 2051 2060 2073
mp 2043 2050 2074
mp 2018 2042 2075
+ 1248 711
+ 54 2077
* 279 2078
* 279 2077
= 2080 1867
+ 1305 718
* 279 2082
= 2083 1873
+ 54 2082
* 279 2085
= 2086 1877
imp 2084 2087
imp 1027 2088
+ 1314 728
* 279 2090
= 2091 8
+ 54 2090
* 279 2093
= 2094 785
imp 2092 2095
imp 1027 2096
all 2097
+ 1324 739
* 279 2099
= 2100 8
+ 54 2099
* 279 2102
= 2103 251
imp 2101 2104
imp 1041 2105
all 2106
all 2107
spec 1056 2077 1057
spec 2108 1 2109
spec 2098 1867 2110
spec 2089 0 2111
mp 1027 2112 1062
+ 61 718
* 279 2114
= 2115 1930
imp 1029 2116
imp 993 2117
+ 61 728
* 279 2119
= 2120 1940
imp 1035 2121
imp 993 2122
all 2123
= 957 20
+ 61 739
* 279 2126
= 2127 251
imp 1043 2128
imp 2125 2129
all 2130
all 2131
* 279 1142
= 2133 251
imp 932 2134
imp 2125 2135
all 2136
all 2137
all 2138
spec 949 57 950
spec 2139 711 2140
spec 2132 279 2141
spec 2124 711 2142
spec 2118 8 2143
mp 993 2144 1014
mp 1025 2145 1083
mp 2081 2113 2146
= 8 2078
= 280 1088
imp 213 2149
imp 992 2150
= 288 65
imp 1441 2152
imp 1092 2153
all 2154
spec 1103 8 1104
spec 2155 279 2156
spec 2151 2078 2157
mp 992 2158 1017
+ 431 2082
= 0 2160
= 2160 0
+ 1 8
spec 6 8 302
+ 1 2077
+ 1 2082
= 2166 5
= 2082 0
+ 8 1
add0 8
law 2170
+ 8 711
+ 20 718
= 2173 28
refl 2172
law 2175
subst 2174 711 1 1269 2176
= 2082 1273
spec 62 8 302
refl 2077
law 2180
subst 2178 1248 8 2179 2181
subst 2168 2172 2169 2177 2182
subst 2168 2169 8 2171 2183
refl 2165
law 2185
subst 2167 2077 8 2184 2186
+ 0 2082
= 2160 2188
refl 2078
law 2190
subst 2189 54 1 1500 2191
subst 2162 2165 2163 2187 2192
subst 2162 2163 8 2164 2193
subst 2161 2078 8 2194 2191
mp 2148 2159 2195
subst 2021 2079 1868 2147 2196
mp 2017 2076 2197
subst 1864 1869 1523 2016 2198
spec 223 301 302
subst 1840 1862 1523 2199 2200
mp 1839 1861 2201
subst 1520 1524 437 1838 2202
* 281 0
* 0 281
= 2204 2205
spec 72 396 302
spec 2206 311 2207
subst 685 1518 437 2203 2208
mp 680 1517 2209
subst 430 438 428 679 2210
refl 398
law 2212
subst 429 398 428 2211 2213
+ 280 307
+ 424 2215
+ 411 2216
+ 350 278
+ 431 2218
+ 54 2219
+ 2217 2220
+ 2216 2219
= 2222 427
+ 288 307
+ 446 2224
+ 407 278
+ 225 2226
+ 2225 2227
= 2228 452
+ 411 2225
+ 54 2227
+ 2230 2231
= 2232 457
imp 2229 2233
imp 442 2234
+ 374 307
+ 464 2236
+ 1150 278
+ 447 2238
+ 2237 2239
= 2240 8
+ 411 2237
+ 54 2239
+ 2242 2243
= 2244 473
imp 2241 2245
imp 442 2246
all 2247
* 279 241
+ 2249 307
+ 482 2250
* 278 241
+ 2252 278
+ 465 2253
+ 2251 2254
= 2255 8
+ 411 2251
+ 54 2254
+ 2257 2258
= 2259 251
imp 2256 2260
imp 478 2261
all 2262
all 2263
* 423 241
* 279 240
+ 2266 307
+ 2265 2267
+ 2268 113
= 2269 8
+ 411 2268
+ 2271 502
= 2272 251
imp 2270 2273
imp 478 2274
all 2275
all 2276
all 2277
spec 518 2216 531
spec 2278 2219 2279
spec 2264 311 2280
spec 2248 427 2281
spec 2235 0 2282
mp 442 2283 537
+ 2215 2218
= 2285 426
+ 423 1
= 2287 423
+ 2224 2226
= 2289 451
+ 546 2224
+ 54 2226
+ 2291 2292
= 2293 549
imp 2290 2294
imp 2288 2295
+ 2236 2238
= 2297 8
+ 546 2236
+ 54 2238
+ 2299 2300
= 2301 558
imp 2298 2302
imp 2288 2303
all 2304
= 2287 20
+ 2250 2253
= 2307 8
+ 546 2250
+ 54 2253
+ 2309 2310
= 2311 251
imp 2308 2312
imp 2306 2313
all 2314
all 2315
+ 2267 113
= 2317 8
+ 546 2267
+ 2319 502
= 2320 251
imp 2318 2321
imp 2306 2322
all 2323
all 2324
all 2325
+ 546 128
+ 2327 502
= 2328 251
imp 245 2329
imp 2306 2330
all 2331
all 2332
all 2333
all 2334
+ 423 241
= 2336 20
+ 2327 249
= 2338 251
imp 245 2339
imp 2337 2340
all 2341
all 2342
all 2343
all 2344
all 2345
spec 260 423 302
spec 2346 1 2347
spec 2335 2215 2348
spec 2326 2218 2349
spec 2316 423 2350
spec 2305 426 2351
spec 2296 8 2352
spec 3 423 302
mp 2288 2353 2354
+ 307 278
= 2356 311
= 962 308
+ 1088 307
+ 392 278
+ 2359 2360
= 2361 622
imp 2357 2362
imp 2358 2363
= 2356 8
= 2361 627
imp 2365 2366
imp 2358 2367
all 2368
= 962 20
= 2361 251
imp 2365 2371
imp 2370 2372
all 2373
all 2374
+ 307 113
= 2376 8
+ 2359 933
= 2378 251
imp 2377 2379
imp 2370 2380
all 2381
all 2382
all 2383
+ 1088 128
+ 2385 933
= 2386 251
imp 245 2387
imp 2370 2388
all 2389
all 2390
all 2391
all 2392
+ 279 241
= 2394 20
+ 2385 249
= 2396 251
imp 245 2397
imp 2395 2398
all 2399
all 2400
all 2401
all 2402
all 2403
spec 260 279 302
spec 2404 278 2405
spec 2393 307 2406
spec 2384 278 2407
spec 2375 308 2408
spec 2369 311 2409
spec 2364 20 2410
mp 2358 2411 985
= 2356 0
+ 307 57
s 2414
= 2415 177
= 2414 0
+ 307 1
s 2418
= 2419 177
spec 3 307 302
refl 2419
law 2422
subst 2420 2418 307 2421 2423
addS 307 1
law 2425
subst 2417 2419 308 2424 2426
refl 2415
law 2428
subst 2416 2414 308 2427 2429
addS 307 57
law 2431
subst 2413 2415 311 2430 2432
mp 2357 2412 2433
mp 2286 2355 2434
mp 2223 2284 2435
= 403 2220
= 399 2217
+ 682 2225
= 314 2439
= 408 0
+ 2439 0
= 409 2442
imp 2441 2443
imp 2440 2444
= 348 8
+ 278 1150
= 2447 0
+ 348 2447
= 2449 11
imp 2448 2450
imp 2446 2451
all 2452
= 379 8
+ 379 20
= 2455 11
imp 213 2456
imp 2454 2457
all 2458
all 2459
spec 220 399 302
spec 2460 403 2461
spec 2453 2217 2462
spec 2445 2220 2463
= 314 0
+ 57 325
+ 57 313
= 2467 0
+ 280 279
+ 424 2469
+ 411 2470
+ 1866 2471
+ 1865 2470
= 2473 2216
+ 288 279
+ 446 2475
+ 1872 2476
= 2477 2225
+ 411 2476
+ 1876 2479
= 2480 2230
imp 2478 2481
imp 615 2482
+ 374 279
+ 464 2484
+ 1882 2485
= 2486 8
+ 411 2485
+ 1886 2488
= 2489 473
imp 2487 2490
imp 615 2491
all 2492
= 614 20
+ 2249 279
+ 482 2495
+ 1893 2496
= 2497 8
+ 411 2496
+ 1897 2499
= 2500 251
imp 2498 2501
imp 2494 2502
all 2503
all 2504
+ 411 113
+ 1909 2506
= 2507 251
imp 1908 2508
imp 2494 2509
all 2510
all 2511
all 2512
+ 585 2506
= 2514 251
imp 245 2515
imp 2494 2516
all 2517
all 2518
all 2519
all 2520
spec 604 311 605
spec 2521 1865 2522
spec 2513 2470 2523
spec 2505 311 2524
spec 2493 2216 2525
spec 2483 0 2526
mp 615 2527 676
+ 1521 2469
= 2529 2215
+ 1529 2475
= 2531 2224
+ 546 2475
+ 1929 2533
= 2534 2291
imp 2532 2535
imp 542 2536
+ 1538 2484
= 2538 8
+ 546 2484
+ 1937 2540
= 2541 558
imp 2539 2542
imp 542 2543
all 2544
+ 1549 2495
= 2546 8
+ 546 2495
+ 1948 2548
= 2549 251
imp 2547 2550
imp 563 2551
all 2552
all 2553
+ 1958 577
= 2555 251
imp 1957 2556
imp 563 2557
all 2558
all 2559
all 2560
spec 593 1521 606
spec 2561 2469 2562
spec 2554 423 2563
spec 2545 2215 2564
spec 2537 8 2565
mp 542 2566 612
+ 57 279
= 2568 307
+ 1088 279
+ 1817 2570
= 2571 2359
imp 2569 2572
imp 1926 2573
= 2568 8
= 2571 1940
imp 2575 2576
imp 1926 2577
all 2578
= 2571 251
imp 2575 2580
imp 1945 2581
all 2582
all 2583
+ 1817 1616
= 2585 251
imp 1999 2586
imp 1945 2587
all 2588
all 2589
all 2590
spec 1973 57 1974
spec 2591 279 2592
spec 2584 279 2593
spec 2579 307 2594
spec 2574 20 2595
mp 1926 2596 1980
= 2568 0
+ 0 57
= 222 2599
spec 18 57 302
spec 2600 279 2601
subst 2598 966 307 979 2602
mp 2569 2597 2603
mp 2530 2567 2604
mp 2474 2528 2605
= 325 2471
= 313 0
= 2467 2022
imp 2608 2609
imp 2020 2610
= 347 0
+ 57 347
= 2613 11
imp 2612 2614
imp 2026 2615
all 2616
spec 2038 325 2039
spec 2617 1866 2618
spec 2611 2471 2619
mp 2018 2620 2075
+ 54 2470
+ 2622 713
+ 2470 712
= 2624 2470
+ 2476 719
= 2626 2476
+ 54 2476
+ 2628 722
= 2629 2479
imp 2627 2630
imp 615 2631
+ 2485 729
= 2633 8
+ 54 2485
+ 2635 732
= 2636 473
imp 2634 2637
imp 615 2638
all 2639
+ 2496 740
= 2641 8
+ 54 2496
+ 2643 743
= 2644 251
imp 2642 2645
imp 2494 2646
all 2647
all 2648
+ 2266 279
+ 2265 2650
+ 2651 113
= 2652 8
+ 54 2651
+ 2654 2506
= 2655 251
imp 2653 2656
imp 2494 2657
all 2658
all 2659
all 2660
spec 2521 2470 2522
spec 2661 712 2662
spec 2649 311 2663
spec 2640 2470 2664
spec 2632 0 2665
mp 615 2666 676
+ 2469 711
= 2668 2469
+ 2475 718
= 2670 2475
+ 2533 776
= 2672 2533
imp 2671 2673
imp 2288 2674
+ 2484 728
= 2676 8
+ 2540 783
= 2678 558
imp 2677 2679
imp 2288 2680
all 2681
+ 2495 739
= 2683 8
+ 2548 793
= 2685 251
imp 2684 2686
imp 2306 2687
all 2688
all 2689
+ 2650 113
= 2691 8
+ 546 2650
+ 2693 502
= 2694 251
imp 2692 2695
imp 2306 2696
all 2697
all 2698
all 2699
spec 2335 2469 2348
spec 2700 711 2701
spec 2690 423 2702
spec 2682 2469 2703
spec 2675 8 2704
mp 2288 2705 2354
= 970 279
+ 2570 828
= 2708 2570
imp 2707 2709
imp 2707 2710
= 970 8
= 2708 1940
imp 2712 2713
imp 2707 2714
all 2715
= 970 20
= 2708 251
imp 2712 2718
imp 2717 2719
all 2720
all 2721
+ 279 113
= 2723 8
+ 2570 502
= 2725 251
imp 2724 2726
imp 2717 2727
all 2728
all 2729
all 2730
+ 2385 502
= 2732 251
imp 245 2733
imp 2717 2734
all 2735
all 2736
all 2737
all 2738
spec 2404 1 2405
spec 2739 279 2740
spec 2731 1 2741
spec 2722 279 2742
spec 2716 279 2743
spec 2711 20 2744
mp 2707 2745 973
mp 2707 2746 973
mp 2669 2706 2747
mp 2625 2667 2748
= 324 713
= 323 2622
+ 431 2476
= 310 2752
= 312 0
+ 2752 0
= 313 2755
imp 2754 2756
imp 2753 2757
= 345 8
= 346 0
= 347 11
imp 2760 2761
imp 2759 2762
all 2763
= 376 8
+ 376 20
= 2766 11
imp 213 2767
imp 2765 2768
all 2769
all 2770
spec 220 323 302
spec 2771 324 2772
spec 2764 2622 2773
spec 2758 713 2774
= 310 0
+ 301 2469
+ 54 2777
* 420 8
+ 2779 711
+ 54 2780
+ 2778 2781
+ 2777 2780
= 2783 2470
+ 280 2475
* 420 20
+ 2786 718
+ 2785 2787
= 2788 2476
+ 54 2785
+ 54 2787
+ 2790 2791
= 2792 2628
imp 2789 2793
imp 773 2794
+ 288 2484
* 420 113
+ 2797 728
+ 2796 2798
= 2799 8
+ 54 2796
+ 54 2798
+ 2801 2802
= 2803 785
imp 2800 2804
imp 773 2805
all 2806
+ 374 2495
* 420 128
+ 2809 739
+ 2808 2810
= 2811 8
+ 54 2808
+ 54 2810
+ 2813 2814
= 2815 251
imp 2812 2816
imp 790 2817
all 2818
all 2819
+ 2249 2650
+ 2821 113
= 2822 8
+ 54 2821
+ 2824 502
= 2825 251
imp 2823 2826
imp 790 2827
all 2828
all 2829
all 2830
spec 817 2777 818
spec 2831 2780 2832
spec 2820 1 2833
spec 2807 2470 2834
spec 2795 0 2835
mp 773 2836 824
+ 279 420
= 2838 423
+ 1088 2475
* 420 0
+ 2841 718
+ 2840 2842
= 2843 2533
imp 2671 2844
imp 2839 2845
+ 1088 2484
+ 2841 728
+ 2847 2848
= 2849 558
imp 2677 2850
imp 2839 2851
all 2852
= 2838 20
+ 1088 2495
+ 2841 739
+ 2855 2856
= 2857 251
imp 2684 2858
imp 2854 2859
all 2860
all 2861
+ 1088 2650
+ 2841 113
+ 2863 2864
= 2865 251
imp 2692 2866
imp 2854 2867
all 2868
all 2869
all 2870
+ 2385 2864
= 2872 251
imp 245 2873
imp 2854 2874
all 2875
all 2876
all 2877
all 2878
spec 2404 420 2405
spec 2879 2469 2880
spec 2871 711 2881
spec 2862 423 2882
spec 2853 2469 2883
spec 2846 8 2884
= 2838 0
+ 420 279
= 2887 0
+ 420 278
s 2889
= 2890 177
= 2889 0
+ 420 57
s 2893
= 2894 177
= 2893 0
+ 420 1
s 2897
= 2898 177
spec 3 420 302
refl 2898
law 2901
subst 2899 2897 420 2900 2902
addS 420 1
law 2904
subst 2896 2898 421 2903 2905
refl 2894
law 2907
subst 2895 2893 421 2906 2908
addS 420 57
law 2910
subst 2892 2894 422 2909 2911
refl 2890
law 2913
subst 2891 2889 422 2912 2914
addS 420 278
law 2916
subst 2888 2890 423 2915 2917
+ 0 279
= 995 2919
spec 18 279 302
spec 2920 420 2921
subst 2886 2887 423 2918 2922
mp 2839 2885 2923
mp 2669 2924 2747
mp 2784 2837 2925
= 322 2781
= 321 2778
+ 431 2785
= 306 2929
= 309 0
+ 2929 0
= 310 2932
imp 2931 2933
imp 2930 2934
= 343 8
= 344 0
= 345 11
imp 2937 2938
imp 2936 2939
all 2940
= 373 8
+ 373 20
= 2943 11
imp 213 2944
imp 2942 2945
all 2946
all 2947
spec 220 321 302
spec 2948 322 2949
spec 2941 2778 2950
spec 2935 2781 2951
= 306 0
* 279 320
* 279 305
= 2955 0
+ 1305 57
+ 1248 2957
+ 54 2958
* 279 2959
* 279 2958
= 2961 2777
+ 1314 57
+ 1305 2963
* 279 2964
= 2965 2785
+ 54 2964
* 279 2967
= 2968 2790
imp 2966 2969
imp 1027 2970
+ 1324 57
+ 1314 2972
* 279 2973
= 2974 8
+ 54 2973
* 279 2976
= 2977 785
imp 2975 2978
imp 1027 2979
all 2980
+ 1336 57
+ 1324 2982
* 279 2983
= 2984 8
+ 54 2983
* 279 2986
= 2987 251
imp 2985 2988
imp 1041 2989
all 2990
all 2991
spec 1056 2958 1057
spec 2992 1 2993
spec 2981 2777 2994
spec 2971 0 2995
mp 1027 2996 1062
* 279 2957
= 2998 2469
* 279 2963
= 3000 2475
+ 61 2963
* 279 3002
= 3003 2840
imp 3001 3004
imp 993 3005
* 279 2972
= 3007 8
+ 61 2972
* 279 3009
= 3010 1940
imp 3008 3011
imp 993 3012
all 3013
* 279 2982
= 3015 8
+ 61 2982
* 279 3017
= 3018 251
imp 3016 3019
imp 2125 3020
all 3021
all 3022
spec 2139 2957 2140
spec 3023 279 3024
spec 3014 2469 3025
spec 3006 8 3026
mp 993 3027 1014
+ 61 57
* 279 3029
= 3030 2570
imp 993 3031
imp 993 3032
= 3030 1940
imp 999 3034
imp 993 3035
all 3036
= 3030 251
imp 999 3038
imp 2125 3039
all 3040
all 3041
spec 2139 57 2140
spec 3042 279 3043
spec 3037 279 3044
spec 3033 20 3045
mp 993 3046 1014
mp 993 3047 1014
mp 2999 3028 3048
mp 2962 2997 3049
= 320 2959
= 305 0
= 2955 1088
imp 3052 3053
imp 992 3054
= 342 0
* 279 342
= 3057 65
imp 3056 3058
imp 1092 3059
all 3060
spec 1103 320 1104
spec 3061 279 3062
spec 3055 2959 3063
mp 992 3064 1017
+ 1248 1306
+ 54 3066
+ 3067 1866
+ 3066 1865
= 3069 2958
+ 1305 1315
+ 3071 1872
= 3072 2964
+ 54 3071
+ 3074 1876
= 3075 2967
imp 3073 3076
imp 773 3077
+ 1314 1325
+ 3079 1882
= 3080 8
+ 54 3079
+ 3082 1886
= 3083 785
imp 3081 3084
imp 773 3085
all 3086
+ 1324 1337
+ 3088 1893
= 3089 8
+ 54 3088
+ 3091 1897
= 3092 251
imp 3090 3093
imp 790 3094
all 3095
all 3096
* 57 240
+ 3098 1
+ 1336 3099
+ 3100 113
= 3101 8
+ 54 3100
+ 3103 502
= 3104 251
imp 3102 3105
imp 790 3106
all 3107
all 3108
all 3109
spec 817 3066 818
spec 3110 1865 3111
spec 3097 1 3112
spec 3087 2958 3113
spec 3078 0 3114
mp 773 3115 824
+ 1306 1521
= 3117 2957
+ 1315 1529
= 3119 2963
+ 61 1315
+ 3121 1929
= 3122 3002
imp 3120 3123
imp 1983 3124
+ 1325 1538
= 3126 8
+ 61 1325
+ 3128 1937
+ 61 8
= 3129 3130
imp 3127 3131
imp 1983 3132
all 3133
= 1982 20
+ 1337 1549
= 3136 8
+ 61 1337
+ 3138 1948
= 3139 251
imp 3137 3140
imp 3135 3141
all 3142
all 3143
+ 3099 113
= 3145 8
+ 61 3099
+ 3147 502
= 3148 251
imp 3146 3149
imp 3135 3150
all 3151
all 3152
all 3153
+ 61 128
+ 3155 502
= 3156 251
imp 245 3157
imp 3135 3158
all 3159
all 3160
all 3161
all 3162
+ 57 241
= 3164 20
+ 3155 249
= 3166 251
imp 245 3167
imp 3165 3168
all 3169
all 3170
all 3171
all 3172
all 3173
spec 260 57 302
spec 3174 1 3175
spec 3163 1306 3176
spec 3154 1521 3177
spec 3144 57 3178
spec 3134 2957 3179
spec 3125 8 3180
mp 1983 3181 2013
+ 1 57
= 3183 57
+ 1406 1817
= 3185 3029
imp 3184 3186
imp 1983 3187
= 3183 8
= 3185 3130
imp 3189 3190
imp 1983 3191
all 3192
= 3185 251
imp 3189 3194
imp 3135 3195
all 3196
all 3197
+ 1406 502
= 3199 251
imp 639 3200
imp 3135 3201
all 3202
all 3203
all 3204
spec 3163 1 3176
spec 3205 57 3206
spec 3198 57 3207
spec 3193 57 3208
spec 3188 20 3209
mp 1983 3210 2013
spec 6 57 302
mp 3184 3211 3212
mp 3118 3182 3213
mp 3070 3116 3214
= 21 3067
+ 431 3071
= 214 3217
+ 3217 0
= 305 3219
imp 2044 3220
imp 3218 3221
= 342 11
imp 2044 3223
imp 245 3224
all 3225
= 371 8
+ 371 20
= 3228 11
imp 213 3229
imp 3227 3230
all 3231
all 3232
spec 220 21 302
spec 3233 57 3234
spec 3226 3067 3235
spec 3222 1866 3236
= 214 0
+ 1308 2078
+ 1307 2077
= 3240 3066
+ 1316 2082
= 3242 3071
+ 1319 2085
= 3244 3074
imp 3243 3245
imp 773 3246
+ 1326 2090
= 3248 8
+ 1329 2093
= 3250 785
imp 3249 3251
imp 773 3252
all 3253
+ 1338 2099
= 3255 8
+ 1341 2102
= 3257 251
imp 3256 3258
imp 790 3259
all 3260
all 3261
+ 483 3099
+ 3263 113
= 3264 8
+ 54 3263
+ 3266 502
= 3267 251
imp 3265 3268
imp 790 3269
all 3270
all 3271
all 3272
spec 817 1307 818
spec 3273 2077 3274
spec 3262 1 3275
spec 3254 3066 3276
spec 3247 0 3277
mp 773 3278 824
+ 1306 711
= 3280 1306
+ 1315 718
= 3282 1315
+ 1377 2114
= 3284 3121
imp 3283 3285
imp 3184 3286
+ 1325 728
= 3288 8
+ 1384 2119
= 3290 3130
imp 3289 3291
imp 3184 3292
all 3293
= 3183 20
+ 1337 739
= 3296 8
+ 1392 2126
= 3298 251
imp 3297 3299
imp 3295 3300
all 3301
all 3302
+ 54 3099
+ 3304 1142
= 3305 251
imp 3146 3306
imp 3295 3307
all 3308
all 3309
all 3310
+ 585 1142
= 3312 251
imp 245 3313
imp 3295 3314
all 3315
all 3316
all 3317
all 3318
spec 604 57 605
spec 3319 1306 3320
spec 3311 711 3321
spec 3303 57 3322
spec 3294 1306 3323
spec 3287 8 3324
mp 3184 3325 3212
+ 1406 828
= 3327 1406
imp 773 3328
imp 1983 3329
= 3327 3130
imp 833 3331
imp 1983 3332
all 3333
= 3327 251
imp 833 3335
imp 3135 3336
all 3337
all 3338
spec 3205 1 3206
spec 3339 57 3340
spec 3334 1 3341
spec 3330 20 3342
mp 1983 3343 2013
mp 773 3344 824
mp 3281 3326 3345
mp 3241 3279 3346
= 113 1463
+ 1463 0
= 214 3349
imp 213 3350
imp 3348 3351
= 128 8
= 244 11
imp 1441 3354
imp 3353 3355
all 3356
= 241 8
+ 241 20
= 3359 11
imp 213 3360
imp 3358 3361
all 3362
all 3363
spec 220 20 302
spec 3364 8 3365
spec 3357 1308 3366
spec 3352 2078 3367
mp 1439 3368 1506
mp 2148 3369 2195
subst 3238 3239 3067 3347 3370
mp 3216 3237 3371
mp 2018 3372 2075
subst 3052 3068 2959 3215 3373
mp 3051 3065 3374
subst 2956 2960 2778 3050 3375
* 305 0
* 0 305
= 3377 3378
spec 72 320 302
spec 3379 279 3380
subst 2953 2954 2778 3376 3381
mp 2928 2952 3382
* 308 301
* 308 280
= 3385 0
* 308 1868
* 308 1867
= 3388 2780
* 308 1873
= 3390 2787
* 308 1877
= 3392 2791
imp 3391 3393
imp 1313 3394
* 308 1883
= 3396 8
* 308 1887
= 3398 785
imp 3397 3399
imp 1313 3400
all 3401
* 308 1894
= 3403 8
* 308 1898
= 3405 251
imp 3404 3406
imp 1335 3407
all 3408
all 3409
spec 1355 1867 1366
spec 3410 1 3411
spec 3402 2780 3412
spec 3395 0 3413
mp 1313 3414 1371
* 308 711
= 3416 711
* 308 279
= 3418 420
* 308 718
= 3420 718
* 308 1930
= 3422 2842
imp 3421 3423
imp 3419 3424
* 308 728
= 3426 8
* 308 1938
+ 2841 8
= 3428 3429
imp 3427 3430
imp 3419 3431
all 3432
= 3418 20
* 308 739
= 3435 8
* 308 1949
= 3437 251
imp 3436 3438
imp 3434 3439
all 3440
all 3441
* 308 1616
= 3443 251
imp 1348 3444
imp 3434 3445
all 3446
all 3447
all 3448
spec 1364 279 1365
spec 3449 711 3450
spec 3442 420 3451
spec 3433 711 3452
spec 3425 8 3453
= 3418 0
* 308 278
+ 3456 308
= 3457 0
+ 415 308
= 3459 0
+ 415 307
s 3461
= 3462 177
= 3461 0
+ 415 279
s 3465
= 3466 177
= 3465 0
+ 415 278
s 3469
= 3470 177
= 3469 0
+ 415 57
s 3473
= 3474 177
= 3473 0
+ 415 1
s 3477
= 3478 177
spec 3 415 302
refl 3478
law 3481
subst 3479 3477 415 3480 3482
addS 415 1
law 3484
subst 3476 3478 416 3483 3485
refl 3474
law 3487
subst 3475 3473 416 3486 3488
addS 415 57
law 3490
subst 3472 3474 417 3489 3491
refl 3470
law 3493
subst 3471 3469 417 3492 3494
addS 415 278
law 3496
subst 3468 3470 418 3495 3497
refl 3466
law 3499
subst 3467 3465 418 3498 3500
addS 415 279
law 3502
subst 3464 3466 419 3501 3503
refl 3462
law 3505
subst 3463 3461 419 3504 3506
addS 415 307
law 3508
subst 3460 3462 420 3507 3509
= 3456 415
= 308 0
+ 415 0
= 3457 3513
imp 3512 3514
imp 3511 3515
= 3456 8
= 3457 11
imp 3512 3518
imp 3517 3519
all 3520
+ 3456 20
= 3522 11
imp 213 3523
imp 3517 3524
all 3525
all 3526
spec 220 3456 302
spec 3527 308 3528
spec 3521 415 3529
spec 3516 308 3530
= 3456 0
+ 1404 308
= 3533 0
+ 308 308
= 3535 0
+ 308 307
s 3537
= 3538 177
= 3537 0
+ 308 279
s 3541
= 3542 177
= 3541 0
+ 308 278
s 3545
= 3546 177
= 3545 0
+ 308 57
s 3549
= 3550 177
= 3549 0
s 616
= 3553 177
refl 3553
law 3555
subst 3554 616 308 674 3556
addS 308 1
law 3558
subst 3552 3553 311 3557 3559
refl 3550
law 3561
subst 3551 3549 311 3560 3562
addS 308 57
law 3564
subst 3548 3550 412 3563 3565
refl 3546
law 3567
subst 3547 3545 412 3566 3568
addS 308 278
law 3570
subst 3544 3546 413 3569 3571
refl 3542
law 3573
subst 3543 3541 413 3572 3574
addS 308 279
law 3576
subst 3540 3542 414 3575 3577
refl 3538
law 3579
subst 3539 3537 414 3578 3580
addS 308 307
law 3582
subst 3536 3538 415 3581 3583
+ 308 0
= 3533 3585
imp 3512 3586
imp 1405 3587
= 1404 8
= 3533 11
imp 3512 3590
imp 3589 3591
all 3592
+ 1404 20
= 3594 11
imp 213 3595
imp 3589 3596
all 3597
all 3598
spec 220 1404 302
spec 3599 308 3600
spec 3593 308 3601
spec 3588 308 3602
mp 1405 3603 1434
mp 1440 3604 1461
subst 3534 3535 415 3584 3605
mulS 308 57
law 3607
subst 3532 3533 415 3606 3608
mp 3511 3531 3609
mp 1440 3610 1461
subst 3458 3459 420 3510 3611
mulS 308 278
law 3613
subst 3455 3457 420 3612 3614
mp 3419 3454 3615
* 308 828
= 3617 828
imp 1313 3618
imp 1313 3619
= 3617 785
imp 1411 3621
imp 1313 3622
all 3623
= 3617 251
imp 1411 3625
imp 1335 3626
all 3627
all 3628
spec 1355 1 1366
spec 3629 1 3630
spec 3624 1 3631
spec 3620 20 3632
mp 1313 3633 1371
mp 1313 3634 1371
mp 3417 3616 3635
mp 3389 3415 3636
= 3385 618
imp 2021 3638
imp 1440 3639
* 308 288
= 3641 65
imp 2027 3642
imp 1445 3643
all 3644
spec 1455 301 1456
spec 3645 308 3646
spec 3640 1868 3647
mp 1440 3648 1461
mp 2017 3649 2197
subst 3386 3387 2781 3637 3650
* 280 0
* 0 280
= 3652 3653
spec 72 301 302
spec 3654 308 3655
subst 2931 3384 2781 3651 3656
mp 2927 3383 3657
subst 2776 2782 2622 2926 3658
mp 2751 2775 3659
= 682 0
* 311 1109
* 311 712
= 3663 712
* 311 719
= 3665 719
* 311 1117
= 3667 722
imp 3666 3668
imp 1781 3669
* 311 729
= 3671 8
* 311 1124
= 3673 473
imp 3672 3674
imp 1781 3675
all 3676
= 1718 20
* 311 740
= 3679 8
* 311 1134
= 3681 251
imp 3680 3682
imp 3678 3683
all 3684
all 3685
* 311 1142
= 3687 251
imp 1561 3688
imp 3678 3689
all 3690
all 3691
all 3692
spec 1578 57 1579
spec 3693 712 3694
spec 3686 311 3695
spec 3677 712 3696
spec 3670 0 3697
mp 1781 3698 1801
* 311 711
= 3700 711
* 311 718
= 3702 718
* 311 776
= 3704 776
imp 3703 3705
imp 1528 3706
* 311 728
= 3708 8
* 311 783
= 3710 785
imp 3709 3711
imp 1528 3712
all 3713
* 311 739
= 3715 8
* 311 793
= 3717 251
imp 3716 3718
imp 1548 3719
all 3720
all 3721
spec 1568 711 1580
spec 3722 1 3723
spec 3714 711 3724
spec 3707 8 3725
mp 1528 3726 1585
* 311 828
= 3728 828
imp 1528 3729
imp 1528 3730
= 1527 8
= 3728 785
imp 3732 3733
imp 1528 3734
all 3735
= 3728 251
imp 3732 3737
imp 1548 3738
all 3739
all 3740
spec 1568 1 1580
spec 3741 1 3742
spec 3736 1 3743
spec 3731 20 3744
mp 1528 3745 1585
mp 1528 3746 1585
mp 3701 3727 3747
mp 3664 3699 3748
= 682 411
imp 105 3750
imp 1695 3751
spec 1856 0 1857
spec 1855 311 3753
spec 3752 1109 3754
mp 1695 3755 1804
mp 1230 3756 1292
subst 3661 3662 713 3749 3757
spec 72 0 302
spec 71 311 3759
subst 2754 411 713 3758 3760
mp 2750 3660 3761
subst 2608 2623 2471 2749 3762
mp 2607 2621 3763
subst 2468 2472 2217 2606 3764
spec 223 325 302
subst 2465 2466 2217 3765 3766
mp 2438 2464 3767
+ 225 278
+ 431 3769
+ 54 3770
+ 350 1
+ 431 3772
+ 54 3773
+ 3771 3774
+ 3770 3773
= 3776 2219
+ 447 278
+ 225 3778
+ 407 1
+ 225 3780
+ 3779 3781
= 3782 2227
+ 54 3779
+ 54 3781
+ 3784 3785
= 3786 2231
imp 3783 3787
imp 773 3788
+ 465 278
+ 447 3790
+ 1150 1
+ 447 3792
+ 3791 3793
= 3794 8
+ 54 3791
+ 54 3793
+ 3796 3797
= 3798 785
imp 3795 3799
imp 773 3800
all 3801
+ 483 278
+ 465 3803
+ 2252 1
+ 465 3805
+ 3804 3806
= 3807 8
+ 54 3804
+ 54 3806
+ 3809 3810
= 3811 251
imp 3808 3812
imp 790 3813
all 3814
all 3815
+ 751 278
+ 483 3817
+ 3818 113
= 3819 8
+ 54 3818
+ 3821 502
= 3822 251
imp 3820 3823
imp 790 3824
all 3825
all 3826
all 3827
spec 817 3770 818
spec 3828 3773 3829
spec 3816 1 3830
spec 3802 2219 3831
spec 3789 0 3832
mp 773 3833 824
+ 3769 3772
= 3835 2218
+ 3778 3780
= 3837 2226
+ 54 3778
+ 54 3780
+ 3839 3840
= 3841 2292
imp 3838 3842
imp 773 3843
+ 3790 3792
= 3845 8
+ 54 3790
+ 54 3792
+ 3847 3848
= 3849 785
imp 3846 3850
imp 773 3851
all 3852
+ 3803 3805
= 3854 8
+ 54 3803
+ 54 3805
+ 3856 3857
= 3858 251
imp 3855 3859
imp 790 3860
all 3861
all 3862
+ 3817 113
= 3864 8
+ 54 3817
+ 3866 502
= 3867 251
imp 3865 3868
imp 790 3869
all 3870
all 3871
all 3872
spec 817 3769 818
spec 3873 3772 3874
spec 3863 1 3875
spec 3853 2218 3876
spec 3844 8 3877
mp 773 3878 824
+ 278 1
= 3880 278
+ 1 278
= 3882 278
+ 54 278
+ 392 1
+ 3884 3885
= 3886 2360
imp 3881 3887
imp 3883 3888
= 3880 8
= 3886 1126
imp 3890 3891
imp 3883 3892
all 3893
= 3882 20
= 3886 251
imp 3890 3896
imp 3895 3897
all 3898
all 3899
+ 278 113
= 3901 8
+ 3884 933
= 3903 251
imp 3902 3904
imp 3895 3905
all 3906
all 3907
all 3908
+ 585 933
= 3910 251
imp 245 3911
imp 3895 3912
all 3913
all 3914
all 3915
all 3916
spec 604 278 605
spec 3917 278 3918
spec 3909 1 3919
spec 3900 278 3920
spec 3894 278 3921
spec 3889 20 3922
spec 6 278 302
mp 3883 3923 3924
spec 3 278 302
mp 3881 3925 3926
mp 3836 3879 3927
mp 3777 3834 3928
= 350 3774
= 278 3771
+ 431 3779
= 278 3932
= 407 0
+ 3932 0
= 408 3935
imp 3934 3936
imp 3933 3937
= 1150 0
= 2447 11
imp 3939 3940
imp 1235 3941
all 3942
+ 278 20
= 3944 11
imp 213 3945
imp 1235 3946
all 3947
all 3948
spec 220 278 302
spec 3949 350 3950
spec 3943 3771 3951
spec 3938 3774 3952
= 278 3770
= 278 0
= 278 2045
imp 3955 3956
spec 229 278 2048
spec 3957 3770 3958
= 278 3769
= 278 226
imp 3955 3961
spec 2057 278 2058
spec 3962 3769 3963
= 278 2054
imp 3955 3965
spec 2067 278 2068
spec 3966 278 3967
mp 1231 3968 1246
mp 3960 3964 3969
mp 3954 3959 3970
mp 3931 3953 3971
* 278 1308
* 278 1307
= 3974 3773
* 278 1316
= 3976 3781
* 278 1319
= 3978 3785
imp 3977 3979
imp 1171 3980
* 278 1326
= 3982 8
* 278 1329
= 3984 785
imp 3983 3985
imp 1171 3986
all 3987
* 278 1338
= 3989 8
* 278 1341
= 3991 251
imp 3990 3992
imp 1185 3993
all 3994
all 3995
spec 1200 1307 1201
spec 3996 1 3997
spec 3988 3773 3998
spec 3981 0 3999
mp 1171 4000 1206
* 278 1306
= 4002 3772
* 278 1315
= 4004 3780
* 278 1377
= 4006 3840
imp 4005 4007
imp 1171 4008
* 278 1325
= 4010 8
* 278 1384
= 4012 785
imp 4011 4013
imp 1171 4014
all 4015
* 278 1337
= 4017 8
* 278 1392
= 4019 251
imp 4018 4020
imp 1185 4021
all 4022
all 4023
spec 1200 1306 1201
spec 4024 1 4025
spec 4016 3772 4026
spec 4009 8 4027
mp 1171 4028 1206
* 278 1406
= 4030 3885
imp 1171 4031
imp 1114 4032
= 4030 1126
imp 1212 4034
imp 1114 4035
all 4036
= 4030 251
imp 1212 4038
imp 1131 4039
all 4040
all 4041
spec 1149 1 1161
spec 4042 278 4043
spec 4037 1 4044
spec 4033 20 4045
mp 1114 4046 1166
mp 1171 4047 1206
mp 4003 4029 4048
mp 3975 4001 4049
= 407 392
imp 1441 4051
imp 1231 4052
= 1150 65
imp 1446 4054
imp 1235 4055
all 4056
spec 1240 20 1241
spec 4057 278 4058
spec 4053 1308 4059
mp 1231 4060 1246
mp 1439 4061 1506
subst 3934 3973 3774 4050 4062
mp 3930 3972 4063
subst 2441 3775 2220 3929 4064
mp 2437 3768 4065
subst 410 2221 428 2436 4066
subst 410 428 398 2214 4067
mp 405 406 4068
intro 4069
mp 341 402 4070
+ 331 0
= 4072 312
imp 4073 95
all 4074
imp 4075 95
+ 330 0
= 4077 310
imp 4078 95
all 4079
imp 4080 95
+ 353 0
= 4082 345
imp 4083 95
all 4084
imp 4085 95
+ 354 0
= 4087 8
imp 4088 95
all 4089
imp 4090 95
+ 345 8
= 360 4092
imp 4093 95
all 4094
imp 4095 95
imp 4091 4096
imp 4086 4097
+ 698 0
= 4099 376
imp 4100 95
all 4101
imp 4102 95
+ 700 0
+ 376 8
= 4104 4105
imp 4106 95
all 4107
imp 4108 95
imp 109 4109
imp 4103 4110
all 4111
* 1150 279
* 240 308
+ 4113 4114
+ 4115 0
= 4116 113
imp 4117 95
all 4118
imp 4119 95
+ 4115 20
+ 4121 0
= 4122 136
imp 4123 95
all 4124
imp 4125 95
imp 109 4126
imp 4120 4127
all 4128
all 4129
spec 145 395 302
spec 4130 323 4131
spec 4112 397 4132
spec 4098 324 4133
+ 329 0
= 4135 309
imp 4136 95
all 4137
imp 4138 95
+ 328 0
= 4140 306
imp 4141 95
all 4142
imp 4143 95
+ 351 0
= 4145 343
imp 4146 95
all 4147
imp 4148 95
+ 352 0
= 4150 8
imp 4151 95
all 4152
imp 4153 95
+ 343 8
= 4082 4155
imp 4156 95
all 4157
imp 4158 95
imp 4154 4159
imp 4149 4160
+ 696 0
= 4162 373
imp 4163 95
all 4164
imp 4165 95
+ 887 0
+ 373 8
= 4167 4168
imp 4169 95
all 4170
imp 4171 95
imp 109 4172
imp 4166 4173
all 4174
+ 4113 0
= 4176 113
imp 4177 95
all 4178
imp 4179 95
+ 4113 20
+ 4181 0
= 4182 136
imp 4183 95
all 4184
imp 4185 95
imp 109 4186
imp 4180 4187
all 4188
all 4189
spec 145 393 302
spec 4190 321 4191
spec 4175 394 4192
spec 4161 322 4193
= 995 279
imp 4195 95
all 4196
imp 4197 95
+ 327 0
= 4199 305
imp 4200 95
all 4201
imp 4202 95
+ 350 0
= 4204 342
imp 4205 95
all 4206
imp 4207 95
= 995 8
imp 4209 95
all 4210
imp 4211 95
* 342 8
= 4145 4213
imp 4214 95
all 4215
imp 4216 95
imp 4212 4217
imp 4208 4218
+ 407 0
= 4220 372
imp 4221 95
all 4222
imp 4223 95
* 407 20
+ 4225 0
* 372 8
= 4226 4227
imp 4228 95
all 4229
imp 4230 95
imp 109 4231
imp 4224 4232
all 4233
+ 1150 0
= 4235 113
imp 4236 95
all 4237
imp 4238 95
* 1150 20
+ 4240 0
= 4241 149
imp 4242 95
all 4243
imp 4244 95
imp 109 4245
imp 4239 4246
all 4247
all 4248
spec 158 392 302
spec 4249 320 4250
spec 4234 279 4251
spec 4219 279 4252
mp 4203 4253 302
spec 98 279 302
mp 4198 4254 4255
mp 4144 4194 4256
= 3585 308
imp 4258 95
all 4259
imp 4260 95
= 114 280
imp 4262 95
all 4263
imp 4264 95
= 129 288
imp 4266 95
all 4267
imp 4268 95
= 3585 8
imp 4270 95
all 4271
imp 4272 95
* 288 8
= 4150 4274
imp 4275 95
all 4276
imp 4277 95
imp 4273 4278
imp 4269 4279
+ 241 0
= 4281 374
imp 4282 95
all 4283
imp 4284 95
* 241 20
+ 4286 0
* 374 8
= 4287 4288
imp 4289 95
all 4290
imp 4291 95
imp 109 4292
imp 4285 4293
all 4294
+ 240 0
= 4296 113
imp 4297 95
all 4298
imp 4299 95
* 240 20
+ 4301 0
= 4302 149
imp 4303 95
all 4304
imp 4305 95
imp 109 4306
imp 4300 4307
all 4308
all 4309
spec 158 20 302
spec 4310 301 4311
spec 4295 308 4312
spec 4280 308 4313
mp 4265 4314 302
spec 98 308 302
mp 4261 4315 4316
mp 4139 4257 4317
mp 4081 4134 4318
= 1782 311
imp 4320 95
all 4321
imp 4322 95
= 290 20
imp 4324 95
all 4325
imp 4326 95
= 1782 8
imp 4328 95
all 4329
imp 4330 95
= 4087 75
imp 4332 95
all 4333
imp 4334 95
imp 4331 4335
imp 4327 4336
s 374
+ 4338 0
= 4339 113
imp 4340 95
all 4341
imp 4342 95
* 4338 20
+ 4344 0
= 4345 149
imp 4346 95
all 4347
imp 4348 95
imp 109 4349
imp 4343 4350
all 4351
s 2249
+ 4353 0
= 4354 113
imp 4355 95
all 4356
imp 4357 95
* 4353 20
+ 4359 0
= 4360 149
imp 4361 95
all 4362
imp 4363 95
imp 109 4364
imp 4358 4365
all 4366
all 4367
spec 158 396 302
spec 4368 0 4369
spec 4352 311 4370
spec 4337 311 4371
mp 286 4372 302
spec 98 311 302
mp 4323 4373 4374
mp 4076 4319 4375
mp 337 4071 4376
mp 319 326 4377
intro 4378
mp 287 304 4379
intro 4380
intro 4381
gen 4382
gen 4383
gen 4384
intro 4385
* 241 8
+ 4387 128
* 240 4388
= 4389 0
* 262 0
+ 4391 264
* 240 241
* 4393 8
* 240 128
+ 4394 4395
= 4396 0
+ 76 264
+ 149 4395
+ 149 0
= 4399 4400
refl 4398
law 4402
subst 4401 264 8 302 4403
+ 70 4395
= 4396 4405
refl 4392
law 4407
subst 4406 262 20 302 4408
subst 4397 4398 251 4404 4409
* 128 241
* 0 4411
* 113 241
+ 4412 4413
= 0 4396
+ 4412 264
* 241 240
* 8 4417
+ 4418 4395
+ 4418 0
= 4419 4420
* 0 240
= 246 4422
spec 72 241 302
spec 4423 113 4424
refl 4416
law 4426
subst 4421 264 4413 4425 4427
+ 0 4395
= 4396 4429
= 4394 0
* 4411 0
* 4417 8
= 4433 0
* 0 241
* 128 4435
* 8 240
* 241 4437
= 4438 0
* 0 128
* 4440 241
* 8 241
* 4442 0
* 8 248
= 4443 4444
spec 92 0 302
spec 91 128 4446
spec 4445 241 4447
* 266 241
* 4387 240
= 4450 4422
= 248 4435
spec 72 128 302
spec 4452 0 4453
refl 4449
law 4455
subst 4451 266 4440 4454 4456
= 0 4450
* 4387 0
* 241 65
= 4459 4460
* 240 8
* 4462 0
* 240 65
= 4463 4464
all 4465
spec 92 128 302
spec 4466 0 4467
spec 4461 241 4468
subst 4458 4449 4436 4469 4456
subst 4439 4449 4441 4457 4470
subst 4439 4441 4412 4448 4471
* 128 248
* 241 4462
= 4474 248
spec 4423 0 4424
refl 4473
law 4477
subst 4475 248 4435 4476 4478
* 4417 0
* 241 246
= 4480 4481
spec 4466 241 4467
spec 4482 0 4483
subst 4434 4473 4436 4479 4484
subst 4434 4436 4412 4472 4485
= 4394 70
spec 4423 128 4424
refl 4391
law 4489
subst 4487 262 4411 4488 4490
subst 4431 4432 4412 4486 4491
subst 4430 4391 4412 4492 4408
subst 4397 4416 4414 4428 4493
subst 4415 4392 4414 4494 4408
+ 4440 113
* 241 4496
+ 4442 128
* 240 4498
= 4499 0
* 241 4440
+ 4501 264
* 240 4442
+ 4503 4395
= 4504 0
= 4504 4429
= 4503 0
* 0 262
* 8 4393
= 4509 65
refl 4508
law 4511
subst 4510 262 4411 4488 4512
* 4435 128
* 4437 0
* 8 246
= 4515 4516
spec 91 241 4446
spec 4517 128 4518
* 248 128
* 4462 241
= 4521 4435
refl 4520
law 4523
subst 4522 248 4435 4476 4524
= 0 4521
v n7
* 4527 8
* 4528 0
* 4527 65
= 4529 4530
all 4531
spec 92 241 302
spec 4532 0 4533
spec 4465 128 4534
subst 4526 4520 4501 4535 4524
subst 4507 4520 4514 4525 4536
subst 4507 4514 4508 4519 4537
subst 4507 4508 4412 4513 4538
refl 4502
law 4540
subst 4506 4501 4412 4539 4541
subst 4505 4416 4414 4428 4542
+ 4442 0
* 240 4544
+ 4503 246
= 4545 4546
* 4527 11
* 4527 0
+ 4528 4549
= 4548 4550
all 4551
spec 80 241 302
spec 4552 4440 4553
spec 4547 113 4554
subst 4500 4502 4414 4543 4555
= 4389 246
+ 0 128
= 4388 4558
refl 267
law 4560
subst 4559 266 4440 4454 4561
refl 268
law 4563
subst 4557 267 4496 4562 4564
subst 4390 4497 4414 4556 4565
subst 4390 4414 4392 4495 4566
subst 4390 4392 251 4410 4567
intro 4568
intro 4569
gen 4570
gen 4571
gen 4572
gen 4573
gen 4574
gen 4575
mp 277 4386 4576
intro 4577
+ 4528 241
+ 4462 128
+ 4579 4580
= 4581 0
* 242 0
+ 4583 244
+ 4527 240
* 4585 8
+ 4586 371
= 4587 0
+ 76 244
+ 149 371
= 4590 4400
refl 4589
law 4592
subst 4591 244 8 302 4593
+ 70 371
= 4587 4595
refl 4584
law 4597
subst 4596 242 20 302 4598
subst 4588 4589 251 4594 4599
+ 113 128
+ 4422 4601
+ 4435 4602
= 0 4587
+ 4435 4422
+ 4605 4601
* 8 4527
+ 4437 4607
+ 4608 0
+ 4607 0
+ 4437 4610
= 4609 4611
* 20 4527
+ 4613 8
+ 4614 0
+ 4613 11
= 4615 4616
all 4617
spec 26 4435 302
spec 4618 4422 4619
spec 4612 4601 4620
+ 4605 244
+ 4608 371
= 4623 4609
+ 0 241
= 4281 4625
spec 18 128 302
spec 4626 113 4627
refl 4622
law 4629
subst 4624 244 4601 4628 4630
+ 0 371
= 4587 4632
= 4586 0
+ 241 240
* 4635 0
+ 240 4527
* 4637 8
= 4638 0
+ 248 246
+ 4462 4528
= 4641 0
+ 4435 246
+ 4437 4528
+ 4437 0
= 4644 4645
* 0 4527
= 4549 4647
spec 72 240 302
spec 4648 0 4649
refl 4643
law 4651
subst 4646 246 4422 4650 4652
+ 0 4528
= 4641 4654
refl 4640
law 4656
subst 4655 248 4435 4476 4657
subst 4642 4643 4605 4653 4658
* 4637 0
+ 246 4549
= 4660 4661
+ 4527 8
* 4663 0
+ 4549 65
= 4664 4665
all 4666
spec 86 241 302
spec 4667 240 4668
spec 4662 0 4669
subst 4639 4640 4605 4659 4670
= 4586 70
+ 4527 0
+ 0 4527
= 4673 4674
spec 18 240 302
spec 4675 241 4676
refl 4583
law 4678
subst 4672 242 4635 4677 4679
subst 4634 4636 4605 4671 4680
subst 4633 4583 4605 4681 4598
subst 4588 4622 4606 4631 4682
subst 4588 4606 4603 4621 4683
subst 4604 4584 4603 4684 4598
+ 4422 128
+ 4435 113
+ 4686 4687
+ 4607 241
+ 4437 128
+ 4689 4690
= 4691 0
+ 4435 4601
+ 4422 4693
+ 4607 4645
= 4695 4611
v n8
* 20 4697
+ 4698 11
+ 4698 0
+ 8 4700
= 4699 4701
all 4702
spec 37 4422 302
spec 4703 4435 4704
spec 4696 4601 4705
+ 128 4687
+ 4422 4707
+ 241 4690
+ 4607 4709
= 4710 4610
= 4709 0
+ 4435 244
+ 4437 371
= 4714 4645
refl 4713
law 4716
subst 4715 244 4601 4628 4717
+ 241 4645
+ 4437 4281
= 4719 4720
+ 240 11
+ 8 4296
= 4722 4723
all 4724
spec 37 128 302
spec 4725 4435 4726
spec 4721 113 4727
subst 4712 4713 4693 4718 4728
refl 4708
law 4730
subst 4711 4707 4693 4729 4731
+ 4689 0
+ 4607 4281
= 4733 4734
+ 4698 8
+ 4736 0
= 4737 4699
all 4738
spec 26 4422 302
spec 4739 128 4740
spec 4735 4687 4741
subst 4692 4708 4694 4732 4742
subst 4692 4694 4603 4706 4743
+ 4686 249
+ 4689 4580
= 4746 4733
= 4580 4558
refl 249
law 4749
subst 4748 248 4435 4476 4750
refl 4745
law 4752
subst 4747 249 4687 4751 4753
+ 0 4580
= 4581 4755
= 4579 4625
refl 247
law 4758
subst 4757 246 4422 4650 4759
refl 250
law 4761
subst 4756 247 4686 4760 4762
subst 4582 4745 4688 4754 4763
subst 4582 4688 4603 4744 4764
subst 4582 4603 4584 4685 4765
subst 4582 4584 251 4600 4766
intro 4767
intro 4768
gen 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
gen 4775
mp 261 4578 4776
intro 4777
* 128 113
= 4779 0
* 8 20
* 20 113
= 4782 76
refl 4781
law 4784
subst 4783 20 0 302 4785
= 4779 1510
refl 232
law 4788
subst 4787 113 8 302 4789
subst 4780 4781 65 4786 4790
intro 4791
intro 4792
gen 4793
gen 4794
gen 4795
gen 4796
mp 239 4778 4797
intro 4798
+ 447 8
= 0 4800
= 4800 0
spec 6 0 302
= 4800 16
refl 226
law 4805
subst 4804 225 1 1265 4806
subst 4802 5 0 4803 4807
subst 4801 226 0 4808 4806
subst 213 0 226 4809 302
intro 4810
gen 4811
gen 4812
gen 4813
mp 231 4799 4814
intro 4815
= 9 0
spec 18 0 302
spec 17 57 4818
+ 8 57
= 0 4820
= 4820 0
s 2
s 2169
= 4824 177
refl 4823
law 4826
subst 4825 2 0 1253 4827
addS 0 1
law 4829
subst 4822 4823 177 4828 4830
refl 2599
law 4832
subst 4821 2599 177 4831 4833
subst 4817 2599 222 4819 4834
gen 4835
mp 224 4816 4836
intro 4837
= 244 0
+ 8 20
+ 20 113
= 4841 28
refl 4840
law 4843
subst 4842 20 0 302 4844
+ 0 113
= 244 4846
refl 214
law 4848
subst 4847 113 8 302 4849
subst 4839 4840 11 4845 4850
intro 4851
intro 4852
gen 4853
gen 4854
gen 4855
gen 4856
mp 221 4838 4857
intro 4858
imp 188 95
spec 206 0 302
spec 205 8 4861
mp 4860 4862 302
mp 196 302 4863
intro 4864
dne 4865
intro 4866
gen 4867
gen 4868
mp 211 4859 4869
intro 4870
= 0 8
imp 4872 95
spec 199 0 302
spec 198 8 4874
imp 122 95
= 11 113
imp 4877 95
all 4878
imp 4879 95
imp 4876 4880
spec 190 8 302
spec 4881 0 4882
mp 184 4883 302
mp 188 4875 4884
imp 213 122
spec 111 8 302
spec 4886 0 4887
refl 0
law 4889
subst 4872 0 8 302 4890
mp 105 4888 4891
mp 109 302 4892
intro 4893
mp 4873 4885 4894
intro 4895
gen 4896
gen 4897
mp 207 4871 4898
intro 4899
s 113
+ 4901 0
= 4902 20
imp 4903 95
all 4904
imp 4905 95
spec 182 0 302
mp 176 4907 302
s 128
+ 4909 0
= 4910 113
imp 4911 95
all 4912
imp 4913 95
spec 4912 0 302
+ 4909 8
= 4916 0
= 0 113
= 0 134
refl 136
law 4920
subst 4919 136 20 302 4921
refl 20
law 4923
subst 4918 20 136 4922 4924
= 4916 129
= 0 20
refl 8
law 4928
subst 4927 8 177 302 4929
+ 57 4846
+ 113 177
+ 128 9
= 0 4933
= 4933 0
+ 113 222
+ 57 8
+ 128 4937
= 4938 0
+ 57 114
+ 128 8
+ 57 4941
= 4942 222
= 129 4558
spec 18 113 302
spec 4944 0 4945
refl 4940
law 4947
subst 4943 114 4846 4946 4948
+ 128 222
+ 57 129
= 4950 4951
+ 241 11
+ 8 4281
= 4953 4954
all 4955
spec 37 113 302
spec 4956 57 4957
spec 4952 0 4958
subst 4939 4940 4931 4949 4959
= 4933 129
refl 4932
law 4962
subst 4961 177 222 4835 4963
subst 4935 4936 4931 4960 4964
subst 4934 4932 4931 4965 4963
+ 1998 0
+ 57 128
+ 4968 8
= 4969 0
+ 4968 0
= 4971 4951
+ 4937 0
+ 57 11
= 4973 4974
all 4975
spec 26 57 302
spec 4976 113 4977
spec 4972 0 4978
subst 4970 4940 4931 4949 4979
= 4916 16
= 4909 0
+ 113 57
spec 4944 57 4945
+ 128 57
= 0 4985
= 4985 0
+ 113 1
s 4988
+ 128 1
s 4990
= 4991 177
add0 113
law 4993
refl 4989
law 4995
subst 4992 4988 113 4994 4996
addS 113 1
law 4998
subst 4987 4989 4901 4997 4999
refl 4983
law 5001
subst 4986 4983 4901 5000 5002
subst 4982 4983 1998 4984 5003
refl 4902
law 5005
subst 4981 4901 1998 5004 5006
subst 4917 4967 4931 4980 5007
subst 4917 4931 4932 4966 5008
subst 4926 177 8 4930 5009
subst 4917 136 20 4925 5010
mp 4903 4915 5011
intro 5012
mp 4914 302 5013
intro 5014
gen 5015
mp 180 4908 5016
intro 5017
dne 5018
mp 4906 302 5019
intro 5020
= 113 114
subst 4872 0 1 302 4890
= 0 4988
refl 1476
law 5025
subst 5024 1476 20 1478 5026
subst 5022 1 0 5023 5027
subst 1441 28 8 302 5028
mp 40 302 5029
intro 5030
dne 5031
mp 4906 302 5032
intro 5033
mp 176 5021 5034
intro 5035
dne 5036
mp 4906 302 5037
intro 5038
gen 5039
mp 108 302 5040
intro 5041
dne 5042
intro 5043
intro 5044
gen 5045
gen 5046
mp 200 4900 5047
intro 5048
= 11 160
imp 5050 95
all 5051
imp 5052 95
imp 208 5053
all 5054
imp 190 5055
all 5056
imp 103 95
= 11 1
imp 5059 95
all 5060
imp 5061 95
imp 5058 5062
all 5063
ind 190
spec 103 0 302
mp 103 302 5066
intro 5067
dne 5068
intro 5069
gen 5070
mp 5064 5065 5071
= 28 4901
imp 5073 95
all 5074
imp 5075 95
= 11 4909
imp 5077 95
all 5078
imp 5079 95
spec 167 0 302
spec 166 20 5081
= 129 8
imp 5083 95
all 5084
imp 5085 95
imp 5086 95
= 11 128
imp 5088 95
all 5089
imp 5090 95
imp 5087 5091
spec 5092 0 302
= 4910 8
imp 5094 95
all 5095
imp 5096 95
= 4910 9
imp 5098 95
all 5099
imp 5100 95
imp 5086 5101
spec 167 20 302
spec 5102 0 5103
mp 122 5104 302
subst 5097 177 8 4930 5105
mp 4906 302 5106
intro 5107
mp 4876 5093 5108
mp 4880 5082 5109
subst 5080 177 8 4930 5110
mp 5076 302 5111
intro 5112
gen 5113
mp 180 4908 5114
intro 5115
dne 5116
mp 5053 302 5117
intro 5118
= 11 4901
imp 5120 95
all 5121
imp 5122 95
spec 103 9 302
subst 5123 1 0 5023 5124
mp 5053 302 5125
intro 5126
mp 176 5119 5127
intro 5128
dne 5129
intro 5130
gen 5131
intro 5132
gen 5133
mp 5057 5072 5134
mp 191 5049 5135
intro 5136
= 177 1
imp 5138 95
= 9 177
imp 5140 95
all 5141
imp 5142 95
imp 5139 5143
imp 182 5144
all 5145
= 1 1
imp 5147 95
= 1 177
imp 5149 95
all 5150
imp 5151 95
imp 5148 5152
ind 182
refl 1
law 5155
mp 5147 302 5156
intro 5157
dne 5158
intro 5159
mp 5153 5154 5160
= 177 177
spec 5141 0 302
refl 177
law 5164
mp 5162 5163 5165
intro 5166
intro 5167
intro 5168
gen 5169
mp 5146 5161 5170
mp 183 5137 5171
intro 5172
nz 0
law 5174
+ 8 177
= 5176 2169
+ 0 9
= 5178 2
= 9 1
imp 5179 5180
+ 0 160
= 5182 16
= 160 8
imp 5183 5184
all 5185
spec 49 177 302
spec 5186 1 5187
spec 5181 8 5188
+ 20 9
= 5190 0
+ 160 8
= 5192 0
= 0 1476
refl 2169
law 5195
subst 5194 2169 8 2171 5196
subst 5193 8 2169 5197 302
+ 57 16
= 0 5192
+ 2033 8
= 5201 0
+ 57 21
= 5203 222
= 28 45
spec 18 8 302
spec 5205 0 5206
refl 4974
law 5208
subst 5204 11 16 5207 5209
+ 2033 0
+ 57 28
= 5211 5212
spec 4976 8 4977
spec 5213 0 5214
subst 5202 4974 5199 5210 5215
= 5192 16
= 160 0
spec 5205 57 5206
+ 20 57
= 0 5220
= 5220 0
s 1476
= 5223 177
refl 4824
law 5225
subst 5224 2169 8 2171 5226
addS 8 1
law 5228
subst 5222 4824 9 5227 5229
refl 4820
law 5231
subst 5221 4820 9 5230 5232
subst 5218 4820 4937 5219 5233
refl 10
law 5235
subst 5217 9 4937 5234 5236
subst 5193 4973 5199 5216 5237
subst 5200 10 5199 5238 5236
+ 8 222
+ 20 4937
= 5241 0
+ 20 222
= 5243 5212
+ 113 11
+ 8 114
= 5245 5246
all 5247
spec 37 8 302
spec 5248 57 5249
spec 5244 0 5250
subst 5242 4974 5199 5210 5251
= 5190 28
refl 5176
law 5254
subst 5253 177 222 4835 5255
subst 5191 5240 5199 5252 5256
subst 5191 5199 10 5239 5257
subst 5191 10 2169 5198 5258
mp 5177 5189 5259
mp 5138 5175 5260
mp 95 302 5261
intro 5262
gen 5263
mp 171 302 5264
intro 5265
dne 5266
intro 5267
gen 5268
mp 174 5173 5269
intro 5270
= 4902 160
imp 5272 95
all 5273
imp 5274 95
spec 5273 0 302
+ 4901 8
= 5277 177
= 0 136
refl 28
law 5280
subst 5279 28 8 302 5281
subst 4927 8 28 5282 4929
= 5277 0
+ 57 45
s 28
s 136
= 0 5287
= 5287 0
+ 45 57
+ 8 113
+ 5291 57
= 5292 0
+ 0 2033
= 5240 4974
spec 37 0 302
spec 36 57 5296
spec 5295 20 5297
+ 0 5220
+ 8 4983
= 5300 11
= 114 4846
spec 18 20 302
spec 5302 57 5303
refl 5299
law 5305
subst 5301 5220 2033 5304 5306
+ 5291 0
= 5308 5246
spec 26 0 302
spec 25 20 5310
spec 5309 57 5311
subst 5293 5299 5294 5307 5312
subst 5293 5294 5285 5298 5313
s 45
= 0 5292
+ 45 1
s 5317
+ 5291 1
s 5319
= 5320 177
add0 45
law 5322
refl 5318
law 5324
subst 5321 5317 45 5323 5325
addS 45 1
law 5327
subst 5293 5318 5315 5326 5328
refl 5290
law 5330
subst 5316 5290 5315 5329 5331
= 5287 177
spec 5302 0 5303
refl 5286
law 5335
subst 5333 28 45 5334 5336
subst 5289 5315 5290 5332 5337
subst 5289 5290 5285 5314 5338
subst 5288 5286 5285 5339 5336
+ 1998 8
= 5341 0
+ 57 136
= 5343 222
refl 5212
law 5345
subst 5344 28 45 5334 5346
= 4967 4940
spec 4976 20 4977
spec 5348 0 5349
subst 5342 5212 5285 5347 5350
= 5277 16
= 4901 0
= 0 4983
= 4983 0
= 4989 177
refl 5223
law 5357
subst 5356 1476 20 1478 5358
addS 20 1
law 5360
subst 5355 5223 160 5359 5361
refl 5220
law 5363
subst 5354 5220 160 5362 5364
subst 5353 5220 2033 5304 5365
refl 161
law 5367
subst 5352 160 2033 5366 5368
subst 5284 5211 5285 5351 5369
subst 5284 5285 5286 5340 5370
subst 5278 28 8 5283 5371
mp 162 5276 5372
intro 5373
mp 5275 302 5374
intro 5375
gen 5376
mp 108 302 5377
intro 5378
dne 5379
intro 5380
gen 5381
gen 5382
mp 168 5271 5383
intro 5384
+ 264 0
= 5386 147
imp 5387 95
all 5388
imp 5389 95
+ 4395 0
= 5391 264
imp 5392 95
all 5393
imp 5394 95
* 8 113
+ 5396 266
+ 264 5397
= 5398 147
spec 5393 5397 302
* 20 128
+ 5401 70
+ 4395 5402
= 5403 1510
+ 241 8
= 0 241
+ 240 20
= 0 5407
refl 5405
law 5409
subst 5408 5405 128 302 5410
refl 128
law 5412
subst 5406 128 5405 5411 5413
* 5407 8
+ 5401 5415
+ 4395 5416
* 5407 0
= 5417 5418
= 0 4941
refl 114
law 5421
subst 5420 114 20 302 5422
subst 4918 20 114 5423 4924
= 5417 0
+ 5396 4413
+ 4435 5426
+ 70 5427
* 5405 114
* 5407 4941
= 0 5430
= 5430 0
+ 8 241
* 5433 4846
+ 20 240
+ 8 128
* 5435 5436
= 5437 0
+ 70 5396
+ 4435 4413
+ 5439 5440
+ 4781 5401
* 128 240
+ 4437 5443
+ 5442 5444
= 5445 0
+ 5396 5440
+ 70 5447
+ 5401 5444
+ 4781 5449
+ 4781 0
= 5450 5451
+ 5401 4645
+ 5401 0
+ 4437 5454
= 5453 5455
+ 4413 11
+ 4413 0
+ 8 5458
= 5457 5459
all 5460
spec 37 5396 302
spec 5461 4435 5462
spec 5456 4413 5463
refl 5448
law 5465
subst 5452 5447 5427 5464 5466
+ 5442 0
+ 4781 5454
= 5468 5469
+ 4782 8
+ 5471 0
+ 4782 11
= 5472 5473
all 5474
spec 26 70 302
spec 5475 5396 5476
spec 5470 5440 5477
subst 5446 5448 5428 5467 5478
* 8 4846
* 241 4846
+ 5480 5481
* 20 5436
* 240 5436
+ 5483 5484
= 5485 0
+ 5439 5481
+ 5442 5484
= 5488 5468
= 5484 0
+ 248 264
+ 4462 4395
= 5492 0
+ 4435 264
+ 4437 4395
= 5495 4645
refl 5494
law 5497
subst 5496 264 4413 4425 5498
= 5492 4429
refl 5491
law 5501
subst 5500 248 4435 4476 5502
subst 5493 5494 5440 5499 5503
* 240 11
+ 4462 246
= 5505 5506
spec 4552 0 4553
spec 5507 113 5508
subst 5490 5491 5440 5504 5509
refl 5487
law 5511
subst 5489 5481 5440 5510 5512
+ 0 5484
= 5485 5514
= 5483 0
+ 65 5396
+ 75 5401
+ 0 5401
= 5518 5519
* 0 20
= 76 5521
spec 72 8 302
spec 5522 0 5523
refl 5517
law 5525
subst 5520 65 70 5524 5526
* 113 11
+ 149 1509
= 5528 5529
all 5530
spec 80 8 302
spec 5531 0 5532
spec 78 113 5533
subst 5516 5517 5439 5527 5534
refl 5482
law 5536
subst 5515 5480 5439 5535 5537
subst 5486 5487 5441 5513 5538
* 5435 0
+ 76 246
= 5540 5541
* 136 0
+ 1509 65
= 5543 5544
all 5545
spec 86 8 302
spec 5546 241 5547
spec 5542 4846 5548
subst 5438 5482 5441 5539 5549
subst 5438 5441 5428 5479 5550
* 5433 114
* 5435 4941
= 5553 5540
refl 5552
law 5555
subst 5554 114 4846 4946 5556
* 0 4941
= 5430 5558
+ 0 240
= 4296 5560
spec 18 241 302
spec 5561 8 5562
refl 5429
law 5564
subst 5559 5405 5433 5563 5565
subst 5432 5552 5434 5557 5566
subst 5432 5434 5428 5551 5567
subst 5431 5429 5428 5568 5565
+ 4435 5396
+ 70 5570
+ 4413 5571
+ 4437 5401
+ 4781 5573
+ 5443 5574
= 5575 0
+ 4413 5570
+ 70 5577
+ 5443 5573
+ 4781 5579
= 5580 5451
= 5579 0
+ 4413 5396
+ 4435 5583
+ 5443 5401
+ 4437 5585
= 5586 4645
+ 5443 0
+ 0 5443
= 5588 5589
spec 18 4413 302
spec 5590 5396 5591
refl 5584
law 5593
subst 5587 5583 5426 5592 5594
+ 5443 4645
+ 4437 5588
= 5596 5597
* 241 4527
+ 5599 11
+ 5599 0
+ 8 5601
= 5600 5602
all 5603
spec 37 4413 302
spec 5604 4435 5605
spec 5598 5396 5606
subst 5582 5584 5427 5595 5607
refl 5578
law 5609
subst 5581 5577 5427 5608 5610
+ 5443 5451
+ 4781 5588
= 5612 5613
spec 5604 70 5605
spec 5614 5570 5615
subst 5576 5578 5428 5611 5616
* 5405 0
+ 5396 5618
+ 4413 5619
+ 5443 5416
= 5621 5588
= 5416 0
+ 70 4435
+ 5396 5624
+ 4781 4437
+ 5401 5626
= 5627 0
+ 5396 4435
+ 70 5629
+ 5401 4437
+ 4781 5631
= 5632 5451
= 5454 5519
spec 18 5396 302
spec 5634 4435 5635
refl 5630
law 5637
subst 5633 5629 5570 5636 5638
+ 5401 5451
= 5640 5469
spec 5461 70 5462
spec 5641 4435 5642
subst 5628 5630 5571 5639 5643
= 5416 5454
= 5415 0
* 5433 0
* 5435 8
= 5648 0
+ 65 248
+ 75 4462
= 5651 0
+ 70 248
+ 4781 4462
= 5654 5451
refl 5653
law 5656
subst 5655 248 4435 4476 5657
+ 0 4462
= 5651 5659
refl 5650
law 5661
subst 5660 65 70 5524 5662
subst 5652 5653 5624 5658 5663
spec 5542 0 5548
subst 5649 5650 5624 5664 5665
= 5415 70
refl 5618
law 5668
subst 5667 5405 5433 5563 5669
subst 5646 5647 5624 5666 5670
refl 5619
law 5672
subst 5645 5618 5624 5671 5673
subst 5623 5625 5571 5644 5674
refl 5620
law 5676
subst 5622 5619 5571 5675 5677
+ 0 5416
= 5417 5679
+ 264 5619
refl 5681
law 5682
subst 5680 264 4413 4425 5683
subst 5425 5620 5572 5678 5684
subst 5425 5572 5428 5617 5685
subst 5425 5428 5429 5569 5686
subst 5419 114 20 5424 5687
subst 5404 5405 128 5414 5688
mp 5399 5400 5689
intro 5690
mp 5395 302 5691
intro 5692
gen 5693
mp 117 302 5694
intro 5695
dne 5696
mp 5390 302 5697
intro 5698
gen 5699
mp 132 302 5700
intro 5701
dne 5702
intro 5703
intro 5704
gen 5705
gen 5706
gen 5707
gen 5708
mp 159 5385 5709
intro 5710
+ 241 113
+ 5712 0
= 5713 134
imp 5714 95
all 5715
imp 5716 95
+ 240 128
+ 5718 0
= 5719 5712
imp 5720 95
all 5721
imp 5722 95
+ 5712 11
= 5724 134
spec 5721 11 302
+ 5718 21
= 5727 4846
+ 5407 0
= 5727 5729
= 5727 0
+ 113 241
+ 8 5732
+ 0 5733
+ 5405 114
+ 5407 4941
= 0 5736
= 5736 0
+ 5433 4846
+ 5435 5436
= 5740 0
+ 0 5732
+ 8 5742
spec 5248 0 5249
spec 35 5732 5744
+ 241 4846
+ 8 5746
+ 240 5436
+ 20 5748
= 5749 28
= 5748 0
+ 0 5712
+ 8 5718
= 5753 11
spec 5561 113 5562
refl 5752
law 5756
subst 5754 5712 5732 5755 5757
+ 4527 11
+ 8 4673
= 5759 5760
all 5761
spec 37 241 302
spec 5762 0 5763
spec 4724 113 5764
subst 5751 5752 5742 5758 5765
refl 5747
law 5767
subst 5750 5746 5742 5766 5768
+ 5435 0
+ 20 4296
= 5770 5771
+ 136 0
= 5773 5245
all 5774
spec 26 8 302
spec 5775 241 5776
spec 5772 4846 5777
subst 5741 5747 5743 5769 5778
subst 5741 5743 5734 5745 5779
+ 5433 114
+ 5435 4941
= 5782 5770
refl 5781
law 5784
subst 5783 114 4846 4946 5785
+ 0 4941
= 5736 5787
refl 5735
law 5789
subst 5788 5405 5433 5563 5790
subst 5738 5781 5739 5786 5791
subst 5738 5739 5734 5780 5792
subst 5737 5735 5734 5793 5790
+ 5732 16
+ 128 240
+ 5796 4840
= 5797 0
+ 0 5433
+ 113 5799
+ 8 5435
+ 128 5801
= 5802 0
+ 113 5433
+ 0 5804
+ 128 5435
+ 8 5806
= 5807 11
+ 128 28
+ 20 129
= 5809 5810
spec 4956 8 4957
spec 5811 241 5812
refl 5805
law 5814
subst 5808 5804 5733 5813 5815
+ 128 11
+ 8 129
= 5817 5818
spec 4956 0 4957
spec 5819 5433 5820
subst 5803 5805 5734 5816 5821
+ 241 16
+ 113 5823
+ 240 4840
+ 128 5825
= 5826 129
= 5825 0
+ 0 5405
+ 8 5407
= 5830 11
refl 5829
law 5832
subst 5831 5405 5433 5563 5833
spec 4724 8 5764
subst 5828 5829 5799 5834 5835
refl 5824
law 5837
subst 5827 5823 5799 5836 5838
+ 5796 0
+ 128 4296
= 5840 5841
+ 5405 0
= 5843 4953
all 5844
spec 26 113 302
spec 5845 241 5846
spec 5842 16 5847
subst 5798 5824 5800 5839 5848
subst 5798 5800 5734 5822 5849
+ 5732 11
+ 5796 21
= 5852 5840
refl 5851
law 5854
subst 5853 11 16 5207 5855
+ 0 21
= 5727 5857
refl 5724
law 5859
subst 5858 5712 5732 5755 5860
subst 5731 5851 5795 5856 5861
subst 5731 5795 5734 5850 5862
subst 5731 5734 5735 5794 5863
subst 5730 114 20 5424 5864
subst 5728 5405 128 5414 5865
mp 5725 5726 5866
intro 5867
mp 5723 302 5868
intro 5869
gen 5870
mp 117 302 5871
intro 5872
dne 5873
mp 5717 302 5874
intro 5875
gen 5876
mp 132 302 5877
intro 5878
dne 5879
intro 5880
intro 5881
gen 5882
gen 5883
gen 5884
gen 5885
mp 146 5711 5886
intro 5887
= 129 20
imp 5889 95
all 5890
imp 5891 95
= 4281 113
imp 5893 95
all 5894
imp 5895 95
= 5817 20
spec 5894 11 302
+ 241 21
= 5899 0
= 5899 16
= 0 128
= 0 3359
refl 4941
law 5904
subst 5903 4941 113 302 5905
refl 113
law 5907
subst 5902 113 4941 5906 5908
+ 0 5436
+ 4941 0
+ 3359 8
= 0 5912
= 5912 0
+ 5436 0
+ 20 241
+ 5916 8
= 5917 0
+ 8 4558
spec 35 128 5744
+ 20 5405
= 5921 28
spec 4626 0 4627
refl 5818
law 5924
subst 5922 129 4558 5923 5925
+ 5916 0
+ 20 4281
= 5927 5928
spec 5775 128 5776
spec 5929 0 5930
subst 5918 5818 5919 5926 5931
subst 5918 5919 5910 5920 5932
= 5912 16
spec 4626 8 4627
refl 5911
law 5936
subst 5934 4941 5436 5935 5937
subst 5914 5915 5910 5933 5938
subst 5913 5911 5910 5939 5937
+ 128 16
+ 241 4840
= 5942 0
+ 8 3359
= 5944 11
refl 5787
law 5946
subst 5945 4941 5436 5935 5947
spec 4725 0 4726
spec 4955 8 5949
subst 5943 5787 5910 5948 5950
= 5899 4281
refl 5817
law 5953
subst 5952 11 16 5207 5954
subst 5900 5941 5910 5951 5955
subst 5900 5910 5911 5940 5956
subst 5901 4941 113 5909 5957
subst 5900 114 20 5424 5958
mp 5897 5898 5959
intro 5960
mp 5896 302 5961
intro 5962
gen 5963
mp 117 302 5964
intro 5965
dne 5966
mp 5892 302 5967
intro 5968
gen 5969
mp 117 302 5970
intro 5971
dne 5972
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
mp 127 5888 5978
intro 5979
= 2169 0
spec 107 1 302
= 1476 0
subst 5983 8 0 302 2171
mp 5981 5982 5984
intro 5985
intro 5986
gen 5987
gen 5988
mp 112 5980 5989
intro 5990
spec 101 0 302
mp 6 5992 4803
intro 5993
gen 5994
mp 104 5991 5995
intro 5996
spec 96 1 302
mp 3 5998 1253
intro 5999
gen 6000
mp 99 5997 6001
intro 6002
* 75 177
* 8 177
* 20 6005
= 6004 6006
imp 90 6007
all 6008
* 65 1
* 8 51
= 6010 6011
ind 90
* 75 1
= 6014 0
= 1 0
* 8 1
* 20 1
= 6018 76
= 0 6017
mul0 0
law 6021
refl 51
law 6023
subst 6020 51 1 6022 6024
refl 6017
law 6026
subst 6019 1 51 6025 6027
= 0 6018
mul0 8
law 6030
subst 6029 6017 1 6031 6027
subst 6016 6017 6011 6028 6032
mul0 65
law 6034
subst 6015 1 6011 6033 6035
mp 6012 6013 6036
* 232 9
= 6038 0
+ 88 75
* 232 8
+ 6041 232
= 6042 0
+ 89 75
* 113 75
+ 6045 232
= 6046 0
+ 65 8
* 20 6048
+ 75 20
* 113 6050
= 6051 1509
* 20 9
= 0 6053
mulS 8 0
law 6055
refl 6005
law 6057
subst 6054 6005 6048 6056 6058
refl 6049
law 6060
subst 6052 6048 6005 6059 6061
= 0 6051
+ 75 0
* 113 6064
+ 6045 1509
= 6065 6066
* 128 11
* 128 8
+ 6069 266
= 6068 6070
all 6071
spec 80 20 302
spec 6072 65 6073
spec 6067 8 6074
subst 6063 6049 6044 6075 6061
subst 6047 6049 6006 6062 6076
+ 0 232
= 6042 6078
refl 6040
law 6080
subst 6079 88 89 302 6081
subst 6043 6044 6006 6077 6082
mulS 75 0
law 6084
subst 6039 6040 6006 6083 6085
intro 6086
gen 6087
mp 6009 6037 6088
gen 6089
gen 6090
mp 93 6003 6091
intro 6092
* 214 8
= 6094 0
* 0 21
* 8 214
= 6097 0
+ 5521 70
+ 5396 4781
= 6100 0
+ 76 70
+ 149 4781
= 6103 4400
spec 71 8 3759
refl 6102
law 6106
subst 6104 70 65 6105 6107
+ 0 4781
= 6100 6109
spec 71 20 3759
refl 6099
law 6112
subst 6110 5521 76 6111 6113
subst 6101 6102 83 6108 6114
* 8 114
+ 5396 65
= 6116 6117
spec 80 0 302
spec 79 20 6119
spec 6118 8 6120
subst 6098 6099 83 6115 6121
* 214 0
* 0 214
= 6123 6124
spec 72 21 302
spec 6125 0 6126
subst 6095 6096 83 6122 6127
gen 6128
gen 6129
gen 6130
mp 87 6093 6131
intro 6132
* 20 5176
* 20 177
+ 75 6135
= 6134 6136
imp 78 6137
all 6138
* 8 2
+ 65 6017
= 6140 6141
ind 78
* 20 2169
= 6144 0
= 75 0
+ 65 1
+ 75 1
= 6148 6064
refl 6147
law 6150
subst 6149 1 6017 6032 6151
= 0 6148
add0 65
law 6154
subst 6153 6147 65 6155 6151
subst 6146 6147 6141 6152 6156
= 6144 76
refl 6140
law 6159
subst 6158 2 0 1253 6160
subst 6145 65 6141 6157 6161
mp 6142 6143 6162
* 113 5190
= 6164 0
* 20 12
s 21
* 113 6167
= 6168 0
+ 74 20
* 113 21
+ 6171 113
= 6172 0
+ 77 20
+ 232 149
+ 6175 113
= 6176 0
+ 76 20
+ 75 6178
+ 149 113
+ 232 6180
+ 232 0
= 6181 6182
* 113 9
= 0 6184
mulS 20 0
law 6186
refl 6135
law 6188
subst 6185 6135 6178 6187 6189
refl 6179
law 6191
subst 6183 6178 6135 6190 6192
+ 6175 0
+ 232 4400
= 6194 6195
+ 4779 8
+ 6197 0
+ 4779 11
= 6198 6199
all 6200
spec 26 75 302
spec 6201 76 6202
spec 6196 20 6203
subst 6177 6179 6136 6193 6204
= 6172 4846
refl 6170
law 6207
subst 6206 74 77 302 6208
subst 6173 6174 6136 6205 6209
mulS 20 11
law 6211
subst 6169 6170 6136 6210 6212
= 6164 1509
addS 8 0
law 6215
refl 6134
law 6217
subst 6214 5176 12 6216 6218
subst 6165 6166 6136 6213 6219
intro 6220
gen 6221
mp 6139 6163 6222
gen 6223
gen 6224
mp 81 6133 6225
intro 6226
* 177 8
= 6005 6228
imp 71 6229
all 6230
= 51 54
ind 71
= 6017 0
= 0 431
refl 54
law 6236
subst 6235 54 1 1500 6237
subst 6234 1 54 6238 6022
mp 6232 6233 6239
= 6053 0
= 6050 0
+ 70 8
* 9 20
= 0 6244
spec 68 0 302
spec 67 8 6246
refl 6228
law 6248
subst 6245 6228 6243 6247 6249
= 6050 45
refl 6048
law 6252
subst 6251 65 70 302 6253
subst 6242 6243 6228 6250 6254
subst 6241 6048 6228 6255 6056
intro 6256
gen 6257
mp 6231 6240 6258
gen 6259
mp 73 6227 6260
intro 6261
* 9 177
+ 6005 177
= 6263 6264
imp 67 6265
all 6266
* 177 1
+ 51 1
= 6268 6269
ind 67
* 9 1
= 6272 0
+ 6017 1
= 0 6274
add0 51
law 6276
refl 6269
law 6278
subst 6275 6269 51 6277 6279
subst 6016 51 6269 6280 6025
mul0 177
law 6282
subst 6273 1 6269 6281 6283
mp 6270 6271 6284
* 160 9
= 6286 0
+ 64 9
* 160 8
+ 6289 160
= 6290 0
+ 66 9
+ 75 8
+ 6293 160
= 6294 0
+ 66 8
s 6296
+ 6293 20
s 6298
= 6299 0
+ 6048 0
s 6301
+ 6050 8
s 6303
= 6304 0
+ 6048 177
+ 6050 9
= 6307 5178
refl 6306
law 6309
subst 6308 6048 6005 6059 6310
= 0 6307
addS 6048 0
law 6313
subst 6312 6306 6302 6314 6310
subst 6305 6306 6264 6311 6315
= 6299 177
+ 6293 0
+ 6064 8
= 6318 6319
+ 232 8
+ 6321 0
+ 6182 8
= 6322 6323
all 6324
spec 32 65 302
spec 6325 0 6326
spec 6320 8 6327
refl 6297
law 6329
subst 6317 6296 6301 6328 6330
subst 6300 6302 6264 6316 6331
addS 66 8
law 6333
subst 6295 6297 6264 6332 6334
= 6290 5182
refl 6288
law 6337
subst 6336 64 66 302 6338
subst 6291 6292 6264 6335 6339
mulS 9 0
law 6341
subst 6287 6288 6264 6340 6342
intro 6343
gen 6344
mp 6267 6285 6345
gen 6346
mp 69 6262 6347
intro 6348
* 57 177
= 6350 177
imp 62 6351
all 6352
* 57 1
= 6354 1
ind 62
mul0 57
law 6357
mp 6355 6356 6358
* 57 9
= 6360 0
+ 1248 57
= 6362 0
s 1406
+ 1248 1
s 6365
= 6366 0
s 61
s 1248
= 6369 177
refl 6368
law 6371
subst 6370 61 0 302 6372
= 6366 177
add0 61
law 6375
refl 6364
law 6377
subst 6374 1406 61 6376 6378
subst 6367 6368 177 6373 6379
addS 61 1
law 6381
subst 6363 6364 177 6380 6382
mulS 57 0
law 6384
subst 6361 3029 177 6383 6385
intro 6386
gen 6387
mp 6353 6359 6388
mp 63 6349 6389
intro 6390
* 8 57
= 6392 0
+ 51 0
+ 6017 8
= 6395 0
= 6395 16
refl 6394
law 6398
subst 6397 51 1 6022 6399
subst 6396 5 0 4803 6400
mulS 0 1
law 6402
subst 6393 6394 0 6401 6403
gen 6404
mp 60 6391 6405
intro 6406
* 1 177
= 6408 1
imp 55 6409
all 6410
* 1 1
= 6412 1
ind 55
mul0 1
law 6415
mp 6413 6414 6416
* 1 9
= 6418 0
+ 431 1
= 6420 0
add0 54
law 6422
subst 6421 54 1 302 6423
mulS 1 0
law 6425
subst 6419 828 1 6424 6426
intro 6427
gen 6428
mp 6411 6417 6429
mp 56 6407 6430
intro 6431
gen 6022
mp 53 6432 6433
intro 6434
= 114 28
= 113 20
imp 6436 6437
= 129 11
imp 6439 3353
all 6440
spec 43 20 302
spec 6441 8 6442
spec 6438 0 6443
= 136 0
= 5291 0
spec 17 8 4818
subst 6446 16 11 6447 302
subst 6445 45 11 6448 5334
mp 39 6444 6449
intro 6450
gen 6451
gen 6452
gen 6453
mp 50 6435 6454
intro 6455
+ 20 177
= 6457 5176
imp 6458 40
imp 41 6459
all 6460
= 2169 2
imp 6462 105
ind 41
subst 5983 2 0 1253 302
subst 213 2169 0 6465 5197
intro 6466
mp 6463 6464 6467
= 5286 12
inj 28 11
law 6470
+ 113 9
= 6472 0
subst 6473 5176 12 6216 302
= 0 6472
addS 20 0
law 6476
refl 6457
law 6478
subst 6475 6457 5286 6477 6479
subst 5289 6457 12 6474 6480
mp 6469 6471 6481
mp 39 302 6482
intro 6483
intro 6484
gen 6485
mp 6461 6468 6486
gen 6487
gen 6488
mp 44 6456 6489
intro 6490
+ 113 21
= 6492 0
+ 214 8
= 6494 0
+ 4840 0
+ 4841 0
+ 20 114
= 6497 6498
spec 5775 20 5776
spec 6499 0 6500
= 6494 16
spec 5302 8 5303
refl 22
law 6504
subst 6502 21 4840 6503 6505
subst 6495 6496 34 6501 6506
= 0 6494
+ 214 0
+ 113 28
= 6509 6510
= 5911 5817
all 6512
spec 26 20 302
spec 6513 8 6514
spec 6511 0 6515
subst 6508 22 23 6516 6505
subst 6493 22 34 6507 6517
gen 6518
gen 6519
gen 6520
mp 38 6491 6521
intro 6522
+ 20 16
+ 136 20
= 0 6525
spec 6513 0 6514
spec 5774 8 6527
refl 29
law 6529
subst 6526 29 6524 6528 6530
= 6492 114
refl 23
law 6533
subst 6532 11 16 5207 6534
subst 6493 6524 29 6531 6535
subst 6495 23 29 6536 6516
gen 6537
gen 6538
gen 6539
mp 33 6523 6540
intro 6541
+ 21 177
+ 20 5176
= 6543 6544
imp 24 6545
all 6546
+ 11 1
+ 8 2
= 6548 6549
ind 24
+ 21 1
= 6552 0
= 21 28
= 0 2169
refl 2
law 6556
subst 6555 2 0 1253 6557
refl 11
law 6559
subst 6554 0 2 6558 6560
add0 11
law 6562
subst 6553 11 6549 6561 6563
mp 6550 6551 6564
+ 214 9
= 6566 0
s 22
s 6494
= 6569 0
s 23
s 6492
= 6572 0
+ 20 12
+ 113 6167
= 6575 114
= 0 5190
subst 6577 5176 12 6216 5255
refl 6574
law 6579
subst 6576 12 5176 6578 6580
= 0 6575
addS 20 11
law 6583
subst 6582 6574 6571 6584 6580
subst 6573 6574 6544 6581 6585
= 6569 177
refl 6568
law 6588
subst 6587 22 23 302 6589
subst 6570 6571 6544 6586 6590
addS 21 0
law 6592
subst 6567 6568 6544 6591 6593
intro 6594
gen 6595
mp 6547 6565 6596
gen 6597
gen 6598
mp 27 6542 6599
intro 6600
+ 177 8
= 5176 6602
imp 17 6603
all 6604
= 2 5
ind 17
= 0 2163
refl 5
law 6609
subst 6608 5 0 4803 6610
subst 5981 0 5 6611 1253
mp 6606 6607 6612
= 6167 0
s 16
+ 9 20
= 0 6616
spec 14 0 302
spec 13 8 6618
refl 6602
law 6620
subst 6617 6602 6615 6619 6621
= 6167 177
refl 12
law 6624
subst 6623 11 16 302 6625
subst 6614 6615 6602 6622 6626
subst 5191 12 6602 6627 6216
intro 6628
gen 6629
mp 6605 6613 6630
gen 6631
mp 19 6601 6632
intro 6633
+ 9 177
s 5176
= 6635 6636
imp 13 6637
all 6638
+ 177 1
= 6640 4823
ind 13
+ 9 1
= 6643 0
subst 5140 0 2 6558 5165
add0 177
law 6646
subst 6644 177 4823 6645 6647
mp 6641 6642 6648
+ 160 9
= 6650 0
s 10
s 5192
= 6653 0
s 12
s 6167
= 6656 177
refl 6655
law 6658
subst 6657 12 5176 6578 6659
= 6653 177
refl 6652
law 6662
subst 6661 10 12 302 6663
subst 6654 6655 6636 6660 6664
addS 9 0
law 6666
subst 6651 6652 6636 6665 6667
intro 6668
gen 6669
mp 6639 6649 6670
gen 6671
mp 15 6634 6672
intro 6673
+ 1 177
= 6675 177
imp 6 6676
all 6677
ind 6
mp 773 6679 1259
+ 1 9
= 6681 0
s 5
s 2163
= 6684 177
refl 6683
law 6686
subst 6685 5 0 302 6687
addS 1 0
law 6689
subst 6682 6683 177 6688 6690
intro 6691
gen 6692
mp 6678 6680 6693
mp 7 6674 6694
intro 6695
gen 1253
mp 4 6696 6697"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n3) = ((n0 + n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n3) = ((n0 + n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → (∃ n3 : Nat, ((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))))))) :=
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
