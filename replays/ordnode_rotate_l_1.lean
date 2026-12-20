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
v n0
+ 5 6
v n2
v n1
+ 8 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
+ 9 6
* 3 8
= 16 17
imp 18 12
all 19
imp 20 12
+ 4 6
= 22 17
imp 23 12
all 24
imp 25 12
imp 21 26
imp 15 27
all 28
all 29
all 30"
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
= 282 113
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
spec 300 20 303
* 21 279
* 280 279
+ 305 306
s 279
* 113 308
+ 307 309
s 310
+ 311 0
= 312 310
imp 313 95
all 314
imp 315 95
* 11 279
* 301 279
+ 317 318
* 20 308
+ 319 320
spec 173 321 302
* 288 279
* 8 279
+ 323 324
* 281 308
+ 325 326
+ 327 0
= 328 310
imp 329 95
all 330
imp 331 95
= 312 327
imp 333 95
all 334
imp 335 95
* 214 279
+ 337 323
* 128 308
+ 338 339
s 340
+ 341 0
* 279 128
* 343 279
* 20 279
+ 344 345
* 289 308
+ 346 347
= 342 348
imp 349 95
all 350
imp 351 95
+ 348 0
= 353 8
imp 354 95
all 355
imp 356 95
= 342 8
imp 358 95
all 359
imp 360 95
imp 357 361
imp 352 362
* 244 279
+ 364 344
* 241 308
+ 365 366
s 367
+ 368 0
= 369 20
imp 370 95
all 371
imp 372 95
= 369 8
imp 374 95
all 375
imp 376 95
imp 109 377
imp 373 378
all 379
* 0 279
+ 306 381
s 301
* 383 308
+ 382 384
s 321
spec 126 386 302
spec 380 385 387
spec 363 321 388
s 308
* 390 20
+ 279 391
+ 386 392
= 393 385
spec 334 392 302
* 390 113
+ 279 396
+ 311 397
= 398 0
* 279 0
s 390
s 401
s 402
s 403
s 404
s 405
s 406
* 407 8
* 404 20
+ 409 308
+ 408 410
+ 400 411
= 0 327
= 327 0
* 1 8
+ 409 1
+ 415 416
+ 400 417
+ 225 308
+ 408 419
+ 54 420
+ 418 421
+ 417 420
= 423 411
+ 279 1
= 425 279
* 404 113
+ 427 1
+ 225 428
* 407 20
* 1 113
+ 431 308
+ 430 432
+ 429 433
+ 427 308
+ 430 435
= 434 436
+ 400 429
+ 54 433
+ 438 439
+ 400 436
= 440 441
imp 437 442
imp 426 443
* 404 128
+ 445 1
+ 431 446
* 407 113
* 1 128
+ 449 308
+ 448 450
+ 447 451
= 452 8
+ 400 447
+ 54 451
+ 454 455
+ 400 8
= 456 457
imp 453 458
imp 426 459
all 460
= 425 20
* 404 241
+ 463 1
+ 449 464
* 407 128
* 1 241
+ 467 308
+ 466 468
+ 465 469
= 470 8
+ 400 465
+ 54 469
+ 472 473
= 474 251
imp 471 475
imp 462 476
all 477
all 478
* 404 240
+ 480 1
+ 467 481
+ 482 113
= 483 8
+ 400 482
+ 54 113
+ 485 486
= 487 251
imp 484 488
imp 462 489
all 490
all 491
all 492
+ 400 128
+ 494 486
= 495 251
imp 245 496
imp 462 497
all 498
all 499
all 500
all 501
+ 279 241
= 503 20
+ 494 249
= 505 251
imp 245 506
imp 504 507
all 508
all 509
all 510
all 511
all 512
spec 260 279 302
spec 513 1 514
spec 502 417 515
spec 493 420 516
spec 479 279 517
spec 461 411 518
spec 444 0 519
spec 3 279 302
mp 426 520 521
+ 416 419
= 523 410
+ 1 407
= 525 407
+ 428 432
= 527 435
+ 54 428
* 407 0
+ 530 432
+ 529 531
+ 530 435
= 532 533
imp 528 534
imp 526 535
+ 446 450
= 537 8
+ 54 446
+ 530 450
+ 539 540
+ 530 8
= 541 542
imp 538 543
imp 526 544
all 545
= 525 20
+ 464 468
= 548 8
+ 54 464
+ 530 468
+ 550 551
= 552 251
imp 549 553
imp 547 554
all 555
all 556
+ 481 113
= 558 8
+ 54 481
+ 530 113
+ 560 561
= 562 251
imp 559 563
imp 547 564
all 565
all 566
all 567
+ 54 128
+ 569 561
= 570 251
imp 245 571
imp 547 572
all 573
all 574
all 575
all 576
+ 1 241
= 578 20
+ 569 249
= 580 251
imp 245 581
imp 579 582
all 583
all 584
all 585
all 586
all 587
spec 260 1 302
spec 588 407 589
spec 577 416 590
spec 568 419 591
spec 557 407 592
spec 546 410 593
spec 536 8 594
spec 6 407 302
mp 526 595 596
+ 1 308
= 598 308
+ 404 1
= 600 404
* 404 0
+ 602 1
+ 54 308
+ 603 604
+ 602 308
= 605 606
imp 599 607
imp 601 608
= 598 8
+ 602 8
= 605 611
imp 610 612
imp 601 613
all 614
= 600 20
= 605 251
imp 610 617
imp 616 618
all 619
all 620
+ 1 113
= 622 8
+ 603 486
= 624 251
imp 623 625
imp 616 626
all 627
all 628
all 629
+ 602 128
+ 631 486
= 632 251
imp 245 633
imp 616 634
all 635
all 636
all 637
all 638
+ 404 241
= 640 20
+ 631 249
= 642 251
imp 245 643
imp 641 644
all 645
all 646
all 647
all 648
all 649
spec 260 404 302
spec 650 1 651
spec 639 1 652
spec 630 308 653
spec 621 404 654
spec 615 308 655
spec 609 20 656
spec 3 404 302
mp 601 657 658
spec 6 308 302
mp 599 659 660
mp 524 597 661
mp 424 522 662
= 384 421
= 382 418
+ 301 429
= 325 666
= 326 0
+ 666 0
= 327 669
imp 668 670
imp 667 671
= 346 8
= 347 0
= 348 11
imp 674 675
imp 673 676
all 677
* 279 241
* 679 279
* 113 279
+ 680 681
= 682 8
+ 682 20
= 684 11
imp 213 685
imp 683 686
all 687
all 688
spec 220 382 302
spec 689 384 690
spec 678 418 691
spec 672 421 692
= 325 0
+ 54 417
+ 225 1
+ 415 696
+ 400 697
+ 695 698
+ 417 697
= 700 417
+ 1 279
= 702 279
+ 431 1
+ 225 704
+ 429 705
= 706 429
+ 54 429
+ 400 705
+ 708 709
= 710 438
imp 707 711
imp 703 712
+ 449 1
+ 431 714
+ 447 715
= 716 8
+ 54 447
+ 400 715
+ 718 719
= 720 457
imp 717 721
imp 703 722
all 723
= 702 20
+ 467 1
+ 449 726
+ 465 727
= 728 8
+ 54 465
+ 400 727
+ 730 731
= 732 251
imp 729 733
imp 725 734
all 735
all 736
+ 54 482
+ 400 113
+ 738 739
= 740 251
imp 484 741
imp 725 742
all 743
all 744
all 745
+ 569 739
= 747 251
imp 245 748
imp 725 749
all 750
all 751
all 752
all 753
spec 588 279 589
spec 754 417 755
spec 746 697 756
spec 737 279 757
spec 724 417 758
spec 713 0 759
spec 6 279 302
mp 703 760 761
+ 416 696
= 763 416
+ 1 1
= 765 1
+ 428 704
= 767 428
+ 54 704
+ 529 769
= 770 529
imp 768 771
imp 766 772
+ 446 714
= 774 8
+ 54 714
+ 539 776
+ 54 8
= 777 778
imp 775 779
imp 766 780
all 781
= 765 20
+ 464 726
= 784 8
+ 54 726
+ 550 786
= 787 251
imp 785 788
imp 783 789
all 790
all 791
+ 560 486
= 793 251
imp 559 794
imp 783 795
all 796
all 797
all 798
+ 569 486
= 800 251
imp 245 801
imp 783 802
all 803
all 804
all 805
all 806
spec 588 1 589
spec 807 416 808
spec 799 696 809
spec 792 1 810
spec 782 416 811
spec 773 8 812
spec 3 1 302
mp 766 813 814
+ 54 1
+ 603 816
= 817 603
imp 766 818
imp 601 819
= 765 8
= 817 611
imp 821 822
imp 601 823
all 824
= 817 251
imp 821 826
imp 616 827
all 828
all 829
spec 630 1 653
spec 830 404 831
spec 825 1 832
spec 820 20 833
mp 601 834 658
mp 766 835 814
mp 764 815 836
mp 701 762 837
= 381 698
= 306 695
+ 415 429
= 323 841
= 324 0
+ 841 0
= 325 844
imp 843 845
imp 842 846
= 344 8
= 345 0
= 346 11
imp 849 850
imp 848 851
all 852
= 680 8
+ 680 20
= 855 11
imp 213 856
imp 854 857
all 858
all 859
spec 220 306 302
spec 860 381 861
spec 853 695 862
spec 847 698 863
= 323 0
* 279 280
* 279 288
= 867 0
+ 280 1
+ 415 869
+ 54 870
* 279 871
* 279 870
= 873 417
* 279 1
= 875 1
+ 288 1
+ 225 877
* 279 878
= 879 429
+ 54 878
* 279 881
= 882 708
imp 880 883
imp 876 884
+ 343 1
+ 431 886
* 279 887
= 888 8
+ 54 887
* 279 890
= 891 778
imp 889 892
imp 876 893
all 894
= 875 20
+ 679 1
+ 449 897
* 279 898
= 899 8
+ 54 898
* 279 901
= 902 251
imp 900 903
imp 896 904
all 905
all 906
= 288 8
* 279 486
= 909 251
imp 908 910
imp 896 911
all 912
all 913
all 914
= 343 20
* 279 267
= 917 251
imp 908 918
imp 916 919
all 920
all 921
all 922
all 923
spec 276 279 302
spec 924 1 925
spec 915 870 926
spec 907 1 927
spec 895 417 928
spec 885 0 929
spec 52 279 302
mp 876 930 931
* 279 869
= 933 416
* 279 877
= 935 428
+ 54 877
* 279 937
= 938 529
imp 936 939
imp 876 940
* 279 886
= 942 8
+ 54 886
* 279 944
= 945 778
imp 943 946
imp 876 947
all 948
* 279 897
= 950 8
+ 54 897
* 279 952
= 953 251
imp 951 954
imp 896 955
all 956
all 957
spec 915 869 926
spec 958 1 959
spec 949 416 960
spec 941 8 961
mp 876 962 931
* 279 279
= 964 404
+ 400 1
* 279 966
= 967 603
imp 876 968
imp 965 969
= 875 8
= 967 611
imp 971 972
imp 965 973
all 974
= 964 20
= 967 251
imp 971 977
imp 976 978
all 979
all 980
* 279 739
= 982 251
imp 908 983
imp 976 984
all 985
all 986
all 987
spec 924 279 925
spec 988 1 989
spec 981 404 990
spec 975 1 991
spec 970 20 992
= 964 0
* 279 278
+ 995 279
= 996 0
+ 401 279
= 998 0
+ 401 278
s 1000
= 1001 177
= 1000 0
+ 401 57
s 1004
= 1005 177
= 1004 0
+ 401 1
s 1008
= 1009 177
spec 3 401 302
refl 1009
law 1012
subst 1010 1008 401 1011 1013
addS 401 1
law 1015
subst 1007 1009 402 1014 1016
refl 1005
law 1018
subst 1006 1004 402 1017 1019
addS 401 57
law 1021
subst 1003 1005 403 1020 1022
refl 1001
law 1024
subst 1002 1000 403 1023 1025
addS 401 278
law 1027
subst 999 1001 404 1026 1028
= 279 279
= 995 401
= 279 0
+ 401 0
= 996 1033
imp 1032 1034
imp 1031 1035
= 995 8
= 996 11
imp 1032 1038
imp 1037 1039
all 1040
+ 995 20
= 1042 11
imp 213 1043
imp 1037 1044
all 1045
all 1046
spec 220 995 302
spec 1047 279 1048
spec 1041 401 1049
spec 1036 279 1050
= 995 0
* 279 57
+ 1053 279
= 1054 0
+ 279 279
= 1056 0
+ 279 278
s 1058
= 1059 177
= 1058 0
+ 279 57
s 1062
= 1063 177
= 1062 0
s 425
= 1066 177
refl 1066
law 1068
subst 1067 425 279 521 1069
addS 279 1
law 1071
subst 1065 1066 308 1070 1072
refl 1063
law 1074
subst 1064 1062 308 1073 1075
addS 279 57
law 1077
subst 1061 1063 390 1076 1078
refl 1059
law 1080
subst 1060 1058 390 1079 1081
addS 279 278
law 1083
subst 1057 1059 401 1082 1084
= 1053 279
+ 279 0
= 1054 1087
imp 1032 1088
imp 1086 1089
= 1053 8
= 1054 11
imp 1032 1092
imp 1091 1093
all 1094
+ 1053 20
= 1096 11
imp 213 1097
imp 1091 1098
all 1099
all 1100
spec 220 1053 302
spec 1101 279 1102
spec 1095 279 1103
spec 1090 279 1104
spec 59 279 302
mp 1086 1105 1106
refl 279
law 1108
mp 1030 1107 1109
subst 1055 1056 401 1085 1110
mulS 279 57
law 1112
subst 1052 1054 401 1111 1113
mp 1031 1051 1114
mp 1030 1115 1109
subst 997 998 404 1029 1116
mulS 279 278
law 1118
subst 994 996 404 1117 1119
mp 965 993 1120
mp 876 1121 931
mp 934 963 1122
mp 874 932 1123
= 280 871
= 288 0
= 867 400
imp 1126 1127
imp 1030 1128
= 279 8
= 343 0
* 279 343
= 1132 65
imp 1131 1133
imp 1130 1134
all 1135
= 280 65
imp 213 1137
imp 1130 1138
all 1139
all 1140
spec 238 279 302
spec 1141 280 1142
spec 1136 279 1143
spec 1129 871 1144
mp 1030 1145 1109
* 57 20
+ 1147 1
+ 415 1148
+ 54 1149
* 279 1150
* 279 1149
= 1152 870
* 57 113
+ 1154 1
+ 225 1155
* 279 1156
= 1157 878
+ 54 1156
* 279 1159
= 1160 881
imp 1158 1161
imp 876 1162
* 57 128
+ 1164 1
+ 431 1165
* 279 1166
= 1167 8
+ 54 1166
* 279 1169
= 1170 778
imp 1168 1171
imp 876 1172
all 1173
* 57 241
+ 1175 1
+ 449 1176
* 279 1177
= 1178 8
+ 54 1177
* 279 1180
= 1181 251
imp 1179 1182
imp 896 1183
all 1184
all 1185
spec 915 1149 926
spec 1186 1 1187
spec 1174 870 1188
spec 1163 0 1189
mp 876 1190 931
* 279 1148
= 1192 869
* 279 1155
= 1194 877
+ 54 1155
* 279 1196
= 1197 937
imp 1195 1198
imp 876 1199
* 279 1165
= 1201 8
+ 54 1165
* 279 1203
= 1204 778
imp 1202 1205
imp 876 1206
all 1207
* 279 1176
= 1209 8
+ 54 1176
* 279 1211
= 1212 251
imp 1210 1213
imp 896 1214
all 1215
all 1216
spec 915 1148 926
spec 1217 1 1218
spec 1208 869 1219
spec 1200 8 1220
mp 876 1221 931
+ 61 1
* 279 1223
= 1224 966
imp 876 1225
imp 1086 1226
= 1224 457
imp 971 1228
imp 1086 1229
all 1230
= 1053 20
= 1224 251
imp 971 1233
imp 1232 1234
all 1235
all 1236
+ 61 113
* 279 1238
= 1239 251
imp 908 1240
imp 1232 1241
all 1242
all 1243
all 1244
spec 924 57 925
spec 1245 1 1246
spec 1237 279 1247
spec 1231 1 1248
spec 1227 20 1249
mp 1086 1250 1106
mp 876 1251 931
mp 1193 1222 1252
mp 1153 1191 1253
= 20 1150
= 113 0
= 288 400
imp 1256 1257
imp 1030 1258
= 128 0
= 343 65
imp 1260 1261
imp 1130 1262
all 1263
spec 1141 20 1142
spec 1264 279 1265
spec 1259 1150 1266
mp 1030 1267 1109
+ 415 1156
= 0 1269
= 1269 0
+ 1 20
spec 6 20 302
+ 1 1149
+ 1 1156
= 1275 5
= 1156 0
+ 1 1148
+ 1 1155
= 1279 5
= 1155 0
+ 20 1
add0 20
law 1283
= 1155 2
spec 62 20 302
refl 1148
law 1287
subst 1285 1147 20 1286 1288
subst 1281 1282 20 1284 1289
refl 1278
law 1291
subst 1280 1148 20 1290 1292
+ 0 1155
= 1156 1294
spec 55 8 302
refl 1149
law 1297
subst 1295 415 1 1296 1298
subst 1277 1278 1272 1293 1299
subst 1277 1272 20 1273 1300
refl 1274
law 1302
subst 1276 1149 20 1301 1303
+ 0 1156
= 1269 1305
spec 55 0 302
refl 1150
law 1308
subst 1306 54 1 1307 1309
subst 1271 1274 1272 1304 1310
subst 1271 1272 20 1273 1311
subst 1270 1150 20 1312 1309
mp 1255 1268 1313
subst 1126 1151 871 1254 1314
mp 1125 1146 1315
subst 868 872 695 1124 1316
* 288 0
* 0 288
= 1318 1319
spec 72 280 302
spec 1320 279 1321
subst 865 866 695 1317 1322
mp 840 864 1323
= 301 0
+ 61 697
* 279 1326
* 279 697
= 1328 697
* 279 705
= 1330 705
+ 61 705
* 279 1332
= 1333 709
imp 1331 1334
imp 1086 1335
* 279 715
= 1337 8
+ 61 715
* 279 1339
= 1340 457
imp 1338 1341
imp 1086 1342
all 1343
* 279 727
= 1345 8
+ 61 727
* 279 1347
= 1348 251
imp 1346 1349
imp 1232 1350
all 1351
all 1352
spec 1245 697 1246
spec 1353 279 1354
spec 1344 697 1355
spec 1336 0 1356
mp 1086 1357 1106
* 279 696
= 1359 696
* 279 704
= 1361 704
* 279 769
= 1363 769
imp 1362 1364
imp 876 1365
* 279 714
= 1367 8
* 279 776
= 1369 778
imp 1368 1370
imp 876 1371
all 1372
* 279 726
= 1374 8
* 279 786
= 1376 251
imp 1375 1377
imp 896 1378
all 1379
all 1380
spec 915 696 926
spec 1381 1 1382
spec 1373 696 1383
spec 1366 8 1384
mp 876 1385 931
* 279 816
= 1387 816
imp 876 1388
imp 876 1389
= 1387 778
imp 971 1391
imp 876 1392
all 1393
= 1387 251
imp 971 1395
imp 896 1396
all 1397
all 1398
spec 915 1 926
spec 1399 1 1400
spec 1394 1 1401
spec 1390 20 1402
mp 876 1403 931
mp 876 1404 931
mp 1360 1386 1405
mp 1329 1358 1406
= 0 1326
= 301 400
imp 105 1409
imp 1030 1410
spec 1141 0 1142
spec 1140 279 1412
spec 1411 1326 1413
mp 1030 1414 1109
* 57 8
+ 1416 705
= 0 1417
= 1417 0
add0 0
law 1420
+ 0 697
+ 8 705
= 1423 11
= 705 0
add0 1
law 1426
+ 1 696
+ 1 704
= 1429 5
= 704 0
= 704 2
spec 55 20 302
refl 696
law 1434
subst 1432 225 1 1433 1435
subst 1431 765 1 1427 1436
refl 1428
law 1438
subst 1430 696 1 1437 1439
+ 0 704
= 705 1441
refl 697
law 1443
subst 1442 415 1 1296 1444
subst 1425 1428 765 1440 1445
subst 1425 765 1 1427 1446
refl 1422
law 1448
subst 1424 697 1 1447 1449
+ 0 705
= 1417 1451
spec 62 0 302
refl 1326
law 1454
subst 1452 61 0 1453 1455
subst 1419 1422 2 1450 1456
subst 1419 2 0 1421 1457
subst 1418 1326 0 1458 1455
mp 1408 1415 1459
subst 1325 1327 698 1407 1460
spec 72 0 302
spec 71 279 1462
subst 843 400 698 1461 1463
mp 839 1324 1464
subst 694 699 418 838 1465
mp 665 693 1466
* 308 383
* 308 281
= 1469 0
+ 225 57
+ 301 1471
+ 54 1472
* 308 1473
* 308 1472
= 1475 420
* 308 1
= 1477 1
+ 431 57
+ 280 1479
* 308 1480
= 1481 433
+ 54 1480
* 308 1483
= 1484 439
imp 1482 1485
imp 1478 1486
+ 449 57
+ 288 1488
* 308 1489
= 1490 8
+ 54 1489
* 308 1492
= 1493 778
imp 1491 1494
imp 1478 1495
all 1496
= 1477 20
+ 467 57
+ 343 1499
* 308 1500
= 1501 8
+ 54 1500
* 308 1503
= 1504 251
imp 1502 1505
imp 1498 1506
all 1507
all 1508
* 308 113
= 1510 8
* 308 486
= 1512 251
imp 1511 1513
imp 1498 1514
all 1515
all 1516
all 1517
* 308 128
= 1519 20
* 308 267
= 1521 251
imp 1511 1522
imp 1520 1523
all 1524
all 1525
all 1526
all 1527
spec 276 308 302
spec 1528 1 1529
spec 1518 1472 1530
spec 1509 1 1531
spec 1497 420 1532
spec 1487 0 1533
spec 52 308 302
mp 1478 1534 1535
* 308 1471
= 1537 419
* 308 279
= 1539 407
* 308 1479
= 1541 432
+ 400 1479
* 308 1543
= 1544 531
imp 1542 1545
imp 1540 1546
* 308 1488
= 1548 8
+ 400 1488
* 308 1550
= 1551 542
imp 1549 1552
imp 1540 1553
all 1554
= 1539 20
* 308 1499
= 1557 8
+ 400 1499
* 308 1559
= 1560 251
imp 1558 1561
imp 1556 1562
all 1563
all 1564
* 308 739
= 1566 251
imp 1511 1567
imp 1556 1568
all 1569
all 1570
all 1571
spec 1528 279 1529
spec 1572 1471 1573
spec 1565 407 1574
spec 1555 419 1575
spec 1547 8 1576
= 1539 0
* 308 278
+ 1579 308
= 1580 0
+ 403 308
= 1582 0
+ 403 279
s 1584
= 1585 177
= 1584 0
+ 403 278
s 1588
= 1589 177
= 1588 0
+ 403 57
s 1592
= 1593 177
= 1592 0
+ 403 1
s 1596
= 1597 177
spec 3 403 302
refl 1597
law 1600
subst 1598 1596 403 1599 1601
addS 403 1
law 1603
subst 1595 1597 404 1602 1604
refl 1593
law 1606
subst 1594 1592 404 1605 1607
addS 403 57
law 1609
subst 1591 1593 405 1608 1610
refl 1589
law 1612
subst 1590 1588 405 1611 1613
addS 403 278
law 1615
subst 1587 1589 406 1614 1616
refl 1585
law 1618
subst 1586 1584 406 1617 1619
addS 403 279
law 1621
subst 1583 1585 407 1620 1622
= 308 308
= 1579 403
= 308 0
+ 403 0
= 1580 1627
imp 1626 1628
imp 1625 1629
= 1579 8
= 1580 11
imp 1626 1632
imp 1631 1633
all 1634
+ 1579 20
= 1636 11
imp 213 1637
imp 1631 1638
all 1639
all 1640
spec 220 1579 302
spec 1641 308 1642
spec 1635 403 1643
spec 1630 308 1644
= 1579 0
* 308 57
+ 1647 308
= 1648 0
+ 308 308
= 1650 0
+ 308 279
s 1652
= 1653 177
= 1652 0
+ 308 278
s 1656
= 1657 177
= 1656 0
+ 308 57
s 1660
= 1661 177
= 1660 0
+ 308 1
s 1664
= 1665 177
spec 3 308 302
refl 1665
law 1668
subst 1666 1664 308 1667 1669
addS 308 1
law 1671
subst 1663 1665 390 1670 1672
refl 1661
law 1674
subst 1662 1660 390 1673 1675
addS 308 57
law 1677
subst 1659 1661 401 1676 1678
refl 1657
law 1680
subst 1658 1656 401 1679 1681
addS 308 278
law 1683
subst 1655 1657 402 1682 1684
refl 1653
law 1686
subst 1654 1652 402 1685 1687
addS 308 279
law 1689
subst 1651 1653 403 1688 1690
= 1647 308
+ 308 0
= 1648 1693
imp 1626 1694
imp 1692 1695
= 1647 8
= 1648 11
imp 1626 1698
imp 1697 1699
all 1700
+ 1647 20
= 1702 11
imp 213 1703
imp 1697 1704
all 1705
all 1706
spec 220 1647 302
spec 1707 308 1708
spec 1701 308 1709
spec 1696 308 1710
spec 59 308 302
mp 1692 1711 1712
refl 308
law 1714
mp 1624 1713 1715
subst 1649 1650 403 1691 1716
mulS 308 57
law 1718
subst 1646 1648 403 1717 1719
mp 1625 1645 1720
mp 1624 1721 1715
subst 1581 1582 407 1623 1722
mulS 308 278
law 1724
subst 1578 1580 407 1723 1725
mp 1540 1577 1726
+ 54 57
* 308 1728
= 1729 604
imp 1692 1730
imp 1478 1731
= 1729 778
imp 1697 1733
imp 1478 1734
all 1735
= 1729 251
imp 1697 1737
imp 1498 1738
all 1739
all 1740
spec 1518 57 1530
spec 1741 1 1742
spec 1736 308 1743
spec 1732 20 1744
mp 1478 1745 1535
mp 1692 1746 1712
mp 1538 1727 1747
mp 1476 1536 1748
= 383 1473
= 281 0
* 308 0
= 1469 1752
imp 1751 1753
imp 1624 1754
= 308 8
= 289 0
* 308 289
= 1758 65
imp 1757 1759
imp 1756 1760
all 1761
* 308 20
= 1763 65
imp 213 1764
imp 1756 1765
all 1766
all 1767
spec 238 308 302
spec 1768 383 1769
spec 1762 308 1770
spec 1755 1473 1771
mp 1624 1772 1715
+ 57 301
+ 57 280
= 1775 0
+ 415 1471
+ 54 1777
+ 301 696
+ 54 1779
+ 1778 1780
+ 1777 1779
= 1782 1472
+ 225 1479
+ 280 704
+ 1784 1785
= 1786 1480
+ 54 1784
+ 54 1785
+ 1788 1789
= 1790 1483
imp 1787 1791
imp 766 1792
+ 431 1488
+ 288 714
+ 1794 1795
= 1796 8
+ 54 1794
+ 54 1795
+ 1798 1799
= 1800 778
imp 1797 1801
imp 766 1802
all 1803
+ 449 1499
+ 343 726
+ 1805 1806
= 1807 8
+ 54 1805
+ 54 1806
+ 1809 1810
= 1811 251
imp 1808 1812
imp 783 1813
all 1814
all 1815
* 1 240
+ 1817 57
+ 467 1818
+ 1819 113
= 1820 8
+ 54 1819
+ 1822 486
= 1823 251
imp 1821 1824
imp 783 1825
all 1826
all 1827
all 1828
spec 807 1777 808
spec 1829 1779 1830
spec 1816 1 1831
spec 1804 1472 1832
spec 1793 0 1833
mp 766 1834 814
+ 1471 696
= 1836 1471
+ 1479 704
= 1838 1479
+ 54 1479
+ 400 704
+ 1840 1841
= 1842 1543
imp 1839 1843
imp 703 1844
+ 1488 714
= 1846 8
+ 54 1488
+ 400 714
+ 1848 1849
= 1850 457
imp 1847 1851
imp 703 1852
all 1853
+ 1499 726
= 1855 8
+ 54 1499
+ 400 726
+ 1857 1858
= 1859 251
imp 1856 1860
imp 725 1861
all 1862
all 1863
+ 1818 113
= 1865 8
+ 54 1818
+ 1867 739
= 1868 251
imp 1866 1869
imp 725 1870
all 1871
all 1872
all 1873
spec 754 1471 755
spec 1874 696 1875
spec 1864 279 1876
spec 1854 1471 1877
spec 1845 8 1878
mp 703 1879 761
+ 57 1
= 1881 57
+ 1728 816
= 1883 1728
imp 1882 1884
imp 766 1885
= 1881 8
= 1883 778
imp 1887 1888
imp 766 1889
all 1890
= 1883 251
imp 1887 1892
imp 783 1893
all 1894
all 1895
+ 57 113
= 1897 8
+ 1728 486
= 1899 251
imp 1898 1900
imp 783 1901
all 1902
all 1903
all 1904
spec 807 57 808
spec 1905 1 1906
spec 1896 1 1907
spec 1891 57 1908
spec 1886 20 1909
mp 766 1910 814
spec 3 57 302
mp 1882 1911 1912
mp 1837 1880 1913
mp 1783 1835 1914
= 301 1780
= 57 1778
+ 415 1784
= 57 1918
= 280 0
+ 1918 0
= 1775 1921
imp 1920 1922
imp 1919 1923
= 57 8
+ 57 288
= 1926 11
imp 1126 1927
imp 1925 1928
all 1929
+ 57 20
= 1931 11
imp 213 1932
imp 1925 1933
all 1934
all 1935
spec 220 57 302
spec 1936 301 1937
spec 1930 1778 1938
spec 1924 1780 1939
= 57 1777
= 57 0
+ 415 0
= 57 1943
imp 1942 1944
spec 230 0 302
spec 229 57 1946
spec 1945 1777 1947
= 57 1471
= 57 226
imp 1942 1950
+ 431 0
= 8 1952
imp 105 1953
all 1954
spec 230 8 302
spec 1955 57 1956
spec 1951 1471 1957
= 57 57
= 57 1952
imp 1942 1960
+ 449 0
= 8 1962
imp 105 1963
all 1964
spec 230 20 302
spec 1965 57 1966
spec 1961 57 1967
refl 57
law 1969
mp 1959 1968 1970
mp 1949 1958 1971
mp 1941 1948 1972
mp 1917 1940 1973
+ 1416 696
+ 54 1975
* 279 1976
* 279 1975
= 1978 1779
+ 1147 704
* 279 1980
= 1981 1785
+ 54 1980
* 279 1983
= 1984 1789
imp 1982 1985
imp 876 1986
+ 1154 714
* 279 1988
= 1989 8
+ 54 1988
* 279 1991
= 1992 778
imp 1990 1993
imp 876 1994
all 1995
+ 1164 726
* 279 1997
= 1998 8
+ 54 1997
* 279 2000
= 2001 251
imp 1999 2002
imp 896 2003
all 2004
all 2005
spec 915 1975 926
spec 2006 1 2007
spec 1996 1779 2008
spec 1987 0 2009
mp 876 2010 931
+ 61 704
* 279 2012
= 2013 1841
imp 1362 2014
imp 1086 2015
+ 61 714
* 279 2017
= 2018 457
imp 1368 2019
imp 1086 2020
all 2021
+ 61 726
* 279 2023
= 2024 251
imp 1375 2025
imp 1232 2026
all 2027
all 2028
spec 1245 696 1246
spec 2029 279 2030
spec 2022 696 2031
spec 2016 8 2032
mp 1086 2033 1106
mp 1360 2034 1405
mp 1979 2011 2035
= 8 1976
= 280 400
imp 213 2038
imp 1030 2039
= 288 65
imp 1256 2041
imp 1130 2042
all 2043
spec 1141 8 1142
spec 2044 279 2045
spec 2040 1976 2046
mp 1030 2047 1109
+ 415 1980
= 0 2049
= 2049 0
+ 1 8
spec 6 8 302
+ 1 1975
+ 1 1980
= 2055 5
= 1980 0
+ 8 1
add0 8
law 2059
+ 8 696
+ 20 704
= 2062 28
refl 2061
law 2064
subst 2063 696 1 1437 2065
= 1980 1441
spec 62 8 302
refl 1975
law 2069
subst 2067 1416 8 2068 2070
subst 2057 2061 2058 2066 2071
subst 2057 2058 8 2060 2072
refl 2054
law 2074
subst 2056 1975 8 2073 2075
+ 0 1980
= 2049 2077
refl 1976
law 2079
subst 2078 54 1 1307 2080
subst 2051 2054 2052 2076 2081
subst 2051 2052 8 2053 2082
subst 2050 1976 8 2083 2080
mp 2037 2048 2084
subst 1920 1977 1780 2036 2085
mp 1916 1974 2086
subst 1776 1781 1473 1915 2087
spec 223 301 302
subst 1751 1774 1473 2088 2089
mp 1750 1773 2090
subst 1470 1474 421 1749 2091
* 281 0
* 0 281
= 2093 2094
spec 72 383 302
spec 2095 308 2096
subst 668 1468 421 2092 2097
mp 664 1467 2098
subst 414 422 412 663 2099
refl 385
law 2101
subst 413 385 412 2100 2102
+ 1763 57
+ 408 2104
+ 400 2105
+ 391 279
+ 415 2107
+ 54 2108
+ 2106 2109
+ 2105 2108
= 2111 411
+ 1510 57
+ 430 2113
+ 396 279
+ 225 2115
+ 2114 2116
= 2117 436
+ 400 2114
+ 54 2116
+ 2119 2120
= 2121 441
imp 2118 2122
imp 426 2123
+ 1519 57
+ 448 2125
* 390 128
+ 2127 279
+ 431 2128
+ 2126 2129
= 2130 8
+ 400 2126
+ 54 2129
+ 2132 2133
= 2134 457
imp 2131 2135
imp 426 2136
all 2137
* 308 241
+ 2139 57
+ 466 2140
* 390 241
+ 2142 279
+ 449 2143
+ 2141 2144
= 2145 8
+ 400 2141
+ 54 2144
+ 2147 2148
= 2149 251
imp 2146 2150
imp 462 2151
all 2152
all 2153
* 407 241
* 308 240
+ 2156 57
+ 2155 2157
+ 2158 113
= 2159 8
+ 400 2158
+ 2161 486
= 2162 251
imp 2160 2163
imp 462 2164
all 2165
all 2166
all 2167
spec 502 2105 515
spec 2168 2108 2169
spec 2154 279 2170
spec 2138 411 2171
spec 2124 0 2172
mp 426 2173 521
+ 2104 2107
= 2175 410
+ 407 1
= 2177 407
+ 2113 2115
= 2179 435
+ 530 2113
+ 54 2115
+ 2181 2182
= 2183 533
imp 2180 2184
imp 2178 2185
+ 2125 2128
= 2187 8
+ 530 2125
+ 54 2128
+ 2189 2190
= 2191 542
imp 2188 2192
imp 2178 2193
all 2194
= 2177 20
+ 2140 2143
= 2197 8
+ 530 2140
+ 54 2143
+ 2199 2200
= 2201 251
imp 2198 2202
imp 2196 2203
all 2204
all 2205
+ 2157 113
= 2207 8
+ 530 2157
+ 2209 486
= 2210 251
imp 2208 2211
imp 2196 2212
all 2213
all 2214
all 2215
+ 530 128
+ 2217 486
= 2218 251
imp 245 2219
imp 2196 2220
all 2221
all 2222
all 2223
all 2224
+ 407 241
= 2226 20
+ 2217 249
= 2228 251
imp 245 2229
imp 2227 2230
all 2231
all 2232
all 2233
all 2234
all 2235
spec 260 407 302
spec 2236 1 2237
spec 2225 2104 2238
spec 2216 2107 2239
spec 2206 407 2240
spec 2195 410 2241
spec 2186 8 2242
spec 3 407 302
mp 2178 2243 2244
+ 57 279
= 2246 308
+ 308 390
= 2248 404
+ 1752 57
* 390 0
+ 2251 279
+ 2250 2252
= 2253 606
imp 2247 2254
imp 2249 2255
= 2246 8
= 2253 611
imp 2257 2258
imp 2249 2259
all 2260
= 2248 20
= 2253 251
imp 2257 2263
imp 2262 2264
all 2265
all 2266
+ 2251 113
+ 2250 2268
= 2269 251
imp 1898 2270
imp 2262 2271
all 2272
all 2273
all 2274
+ 1752 128
+ 2276 2268
= 2277 251
imp 245 2278
imp 2262 2279
all 2280
all 2281
all 2282
all 2283
+ 308 241
= 2285 20
+ 2276 249
= 2287 251
imp 245 2288
imp 2286 2289
all 2290
all 2291
all 2292
all 2293
all 2294
spec 260 308 302
spec 2295 390 2296
spec 2284 57 2297
spec 2275 279 2298
spec 2267 404 2299
spec 2261 308 2300
spec 2256 20 2301
= 2248 0
+ 390 308
= 2304 0
+ 390 279
s 2306
= 2307 177
= 2306 0
+ 390 278
s 2310
= 2311 177
= 2310 0
+ 390 57
s 2314
= 2315 177
= 2314 0
+ 390 1
s 2318
= 2319 177
spec 3 390 302
refl 2319
law 2322
subst 2320 2318 390 2321 2323
addS 390 1
law 2325
subst 2317 2319 401 2324 2326
refl 2315
law 2328
subst 2316 2314 401 2327 2329
addS 390 57
law 2331
subst 2313 2315 402 2330 2332
refl 2311
law 2334
subst 2312 2310 402 2333 2335
addS 390 278
law 2337
subst 2309 2311 403 2336 2338
refl 2307
law 2340
subst 2308 2306 403 2339 2341
addS 390 279
law 2343
subst 2305 2307 404 2342 2344
+ 0 308
= 1693 2346
spec 18 308 302
spec 2347 390 2348
subst 2303 2304 404 2345 2349
mp 2249 2302 2350
= 2246 0
+ 0 57
= 222 2353
spec 18 57 302
spec 2354 279 2355
subst 2352 1062 308 1073 2356
mp 2247 2351 2357
mp 2176 2245 2358
mp 2112 2174 2359
= 392 2109
= 386 2106
+ 301 2114
= 311 2363
= 397 0
+ 2363 0
= 398 2366
imp 2365 2367
imp 2364 2368
= 341 8
+ 279 2127
= 2371 0
+ 341 2371
= 2373 11
imp 2372 2374
imp 2370 2375
all 2376
= 368 8
+ 368 20
= 2379 11
imp 213 2380
imp 2378 2381
all 2382
all 2383
spec 220 386 302
spec 2384 392 2385
spec 2377 2106 2386
spec 2369 2109 2387
= 311 0
+ 57 321
+ 57 310
= 2391 0
+ 1763 1
+ 408 2393
+ 400 2394
+ 1778 2395
+ 1777 2394
= 2397 2105
+ 1510 1
+ 430 2399
+ 1784 2400
= 2401 2114
+ 400 2400
+ 1788 2403
= 2404 2119
imp 2402 2405
imp 703 2406
+ 1519 1
+ 448 2408
+ 1794 2409
= 2410 8
+ 400 2409
+ 1798 2412
= 2413 457
imp 2411 2414
imp 703 2415
all 2416
+ 2139 1
+ 466 2418
+ 1805 2419
= 2420 8
+ 400 2419
+ 1809 2422
= 2423 251
imp 2421 2424
imp 725 2425
all 2426
all 2427
+ 1822 739
= 2429 251
imp 1821 2430
imp 725 2431
all 2432
all 2433
all 2434
spec 754 1777 755
spec 2435 2394 2436
spec 2428 279 2437
spec 2417 2105 2438
spec 2407 0 2439
mp 703 2440 761
+ 1471 2393
= 2442 2104
+ 1479 2399
= 2444 2113
+ 530 2399
+ 1840 2446
= 2447 2181
imp 2445 2448
imp 526 2449
+ 1488 2408
= 2451 8
+ 530 2408
+ 1848 2453
= 2454 542
imp 2452 2455
imp 526 2456
all 2457
+ 1499 2418
= 2459 8
+ 530 2418
+ 1857 2461
= 2462 251
imp 2460 2463
imp 547 2464
all 2465
all 2466
+ 1867 561
= 2468 251
imp 1866 2469
imp 547 2470
all 2471
all 2472
all 2473
spec 577 1471 590
spec 2474 2393 2475
spec 2467 407 2476
spec 2458 2104 2477
spec 2450 8 2478
mp 526 2479 596
+ 1752 1
+ 1728 2481
= 2482 2250
imp 1882 2483
imp 599 2484
+ 1752 8
= 2482 2486
imp 1887 2487
imp 599 2488
all 2489
= 598 20
= 2482 251
imp 1887 2492
imp 2491 2493
all 2494
all 2495
+ 1752 113
+ 1728 2497
= 2498 251
imp 1898 2499
imp 2491 2500
all 2501
all 2502
all 2503
+ 569 2497
= 2505 251
imp 245 2506
imp 2491 2507
all 2508
all 2509
all 2510
all 2511
spec 588 308 589
spec 2512 57 2513
spec 2504 1 2514
spec 2496 308 2515
spec 2490 57 2516
spec 2485 20 2517
mp 599 2518 660
mp 1882 2519 1912
mp 2443 2480 2520
mp 2398 2441 2521
= 321 2395
= 310 0
= 2391 1921
imp 2524 2525
imp 1919 2526
= 340 0
+ 57 340
= 2529 11
imp 2528 2530
imp 1925 2531
all 2532
spec 1936 321 1937
spec 2533 1778 2534
spec 2527 2395 2535
mp 1917 2536 1973
+ 408 696
+ 400 2538
+ 415 2393
+ 54 2540
+ 2539 2541
+ 2538 2540
= 2543 2394
+ 430 704
+ 225 2399
+ 2545 2546
= 2547 2400
+ 400 2545
+ 54 2546
+ 2549 2550
= 2551 2403
imp 2548 2552
imp 426 2553
+ 448 714
+ 431 2408
+ 2555 2556
= 2557 8
+ 400 2555
+ 54 2556
+ 2559 2560
= 2561 457
imp 2558 2562
imp 426 2563
all 2564
+ 466 726
+ 449 2418
+ 2566 2567
= 2568 8
+ 400 2566
+ 54 2567
+ 2570 2571
= 2572 251
imp 2569 2573
imp 462 2574
all 2575
all 2576
+ 1817 1
+ 2155 2578
+ 2579 113
= 2580 8
+ 400 2579
+ 2582 486
= 2583 251
imp 2581 2584
imp 462 2585
all 2586
all 2587
all 2588
spec 502 2538 515
spec 2589 2540 2590
spec 2577 279 2591
spec 2565 2394 2592
spec 2554 0 2593
mp 426 2594 521
+ 696 2393
= 2596 2393
+ 704 2399
= 2598 2399
+ 530 704
+ 54 2399
+ 2600 2601
= 2602 2446
imp 2599 2603
imp 2178 2604
+ 714 2408
= 2606 8
+ 530 714
+ 54 2408
+ 2608 2609
= 2610 542
imp 2607 2611
imp 2178 2612
all 2613
+ 726 2418
= 2615 8
+ 530 726
+ 54 2418
+ 2617 2618
= 2619 251
imp 2616 2620
imp 2196 2621
all 2622
all 2623
+ 2578 113
= 2625 8
+ 530 2578
+ 2627 486
= 2628 251
imp 2626 2629
imp 2196 2630
all 2631
all 2632
all 2633
spec 2225 696 2238
spec 2634 2393 2635
spec 2624 407 2636
spec 2614 2393 2637
spec 2605 8 2638
mp 2178 2639 2244
+ 816 2481
= 2641 2481
imp 766 2642
imp 599 2643
= 2641 2486
imp 821 2645
imp 599 2646
all 2647
= 2641 251
imp 821 2649
imp 2491 2650
all 2651
all 2652
+ 816 2497
= 2654 251
imp 623 2655
imp 2491 2656
all 2657
all 2658
all 2659
spec 2512 1 2513
spec 2660 1 2661
spec 2653 308 2662
spec 2648 1 2663
spec 2644 20 2664
mp 599 2665 660
mp 766 2666 814
mp 2597 2640 2667
mp 2544 2595 2668
= 320 2541
= 319 2539
+ 301 2545
= 307 2672
= 309 0
+ 2672 0
= 310 2675
imp 2674 2676
imp 2673 2677
= 338 8
= 339 0
= 340 11
imp 2680 2681
imp 2679 2682
all 2683
= 365 8
+ 365 20
= 2686 11
imp 213 2687
imp 2685 2688
all 2689
all 2690
spec 220 319 302
spec 2691 320 2692
spec 2684 2539 2693
spec 2678 2541 2694
= 307 0
+ 400 1779
* 404 8
+ 2698 696
+ 54 2699
+ 2697 2700
+ 1779 2699
= 2702 2538
+ 409 704
+ 1785 2704
= 2705 2545
+ 400 1785
+ 54 2704
+ 2707 2708
= 2709 2549
imp 2706 2710
imp 426 2711
+ 427 714
+ 1795 2713
= 2714 8
+ 400 1795
+ 54 2713
+ 2716 2717
= 2718 457
imp 2715 2719
imp 426 2720
all 2721
+ 445 726
+ 1806 2723
= 2724 8
+ 400 1806
+ 54 2723
+ 2726 2727
= 2728 251
imp 2725 2729
imp 462 2730
all 2731
all 2732
+ 679 2578
+ 2734 113
= 2735 8
+ 400 2734
+ 2737 486
= 2738 251
imp 2736 2739
imp 462 2740
all 2741
all 2742
all 2743
spec 502 1779 515
spec 2744 2699 2745
spec 2733 279 2746
spec 2722 2538 2747
spec 2712 0 2748
mp 426 2749 521
+ 696 696
= 2751 696
+ 279 404
= 2753 407
+ 704 704
= 2755 704
+ 602 704
+ 1841 2757
= 2758 2600
imp 2756 2759
imp 2754 2760
+ 714 714
= 2762 8
+ 602 714
+ 1849 2764
= 2765 542
imp 2763 2766
imp 2754 2767
all 2768
= 2753 20
+ 726 726
= 2771 8
+ 602 726
+ 1858 2773
= 2774 251
imp 2772 2775
imp 2770 2776
all 2777
all 2778
+ 400 2578
+ 602 113
+ 2780 2781
= 2782 251
imp 2626 2783
imp 2770 2784
all 2785
all 2786
all 2787
+ 494 2781
= 2789 251
imp 245 2790
imp 2770 2791
all 2792
all 2793
all 2794
all 2795
spec 513 404 514
spec 2796 696 2797
spec 2788 696 2798
spec 2779 407 2799
spec 2769 696 2800
spec 2761 8 2801
= 2753 0
+ 404 279
= 2804 0
+ 404 278
s 2806
= 2807 177
= 2806 0
+ 404 57
s 2810
= 2811 177
= 2810 0
s 600
= 2814 177
refl 2814
law 2816
subst 2815 600 404 658 2817
addS 404 1
law 2819
subst 2813 2814 405 2818 2820
refl 2811
law 2822
subst 2812 2810 405 2821 2823
addS 404 57
law 2825
subst 2809 2811 406 2824 2826
refl 2807
law 2828
subst 2808 2806 406 2827 2829
addS 404 278
law 2831
subst 2805 2807 407 2830 2832
+ 0 279
= 1087 2834
spec 18 279 302
spec 2835 404 2836
subst 2803 2804 407 2833 2837
mp 2754 2802 2838
+ 816 816
= 2840 816
imp 766 2841
imp 766 2842
= 2840 778
imp 821 2844
imp 766 2845
all 2846
= 2840 251
imp 821 2848
imp 783 2849
all 2850
all 2851
+ 816 486
= 2853 251
imp 623 2854
imp 783 2855
all 2856
all 2857
all 2858
spec 807 1 808
spec 2859 1 2860
spec 2852 1 2861
spec 2847 1 2862
spec 2843 20 2863
mp 766 2864 814
mp 766 2865 814
mp 2752 2839 2866
mp 2703 2750 2867
= 318 2700
= 317 2697
+ 301 1785
= 305 2871
= 306 0
+ 2871 0
= 307 2874
imp 2873 2875
imp 2872 2876
= 337 8
= 338 11
imp 865 2879
imp 2878 2880
all 2881
= 364 8
+ 364 20
= 2884 11
imp 213 2885
imp 2883 2886
all 2887
all 2888
spec 220 317 302
spec 2889 318 2890
spec 2882 2697 2891
spec 2877 2700 2892
= 305 0
* 279 11
* 279 21
= 2896 0
+ 61 1975
* 279 2898
+ 61 1980
* 279 2900
= 2901 2707
imp 1982 2902
imp 1086 2903
+ 61 1988
* 279 2905
= 2906 457
imp 1990 2907
imp 1086 2908
all 2909
+ 61 1997
* 279 2911
= 2912 251
imp 1999 2913
imp 1232 2914
all 2915
all 2916
spec 1245 1975 1246
spec 2917 279 2918
spec 2910 1779 2919
spec 2904 0 2920
mp 1086 2921 1106
mp 1979 2922 2035
= 11 2898
= 21 0
= 2896 400
imp 2925 2926
imp 1030 2927
= 214 0
* 279 214
= 2930 65
imp 2929 2931
imp 1130 2932
all 2933
spec 1141 11 1142
spec 2934 279 2935
spec 2928 2898 2936
mp 1030 2937 1109
+ 1976 1326
+ 1975 697
= 2940 1975
+ 1 57
= 2942 57
+ 1980 705
= 2944 1980
+ 1983 1332
= 2946 2900
imp 2945 2947
imp 2943 2948
+ 1988 715
= 2950 8
+ 1991 1339
+ 61 8
= 2952 2953
imp 2951 2954
imp 2943 2955
all 2956
= 2942 20
+ 1997 727
= 2959 8
+ 2000 1347
= 2961 251
imp 2960 2962
imp 2958 2963
all 2964
all 2965
+ 1175 2578
+ 2967 113
= 2968 8
+ 54 2967
+ 2970 1238
= 2971 251
imp 2969 2972
imp 2958 2973
all 2974
all 2975
all 2976
+ 569 1238
= 2978 251
imp 245 2979
imp 2958 2980
all 2981
all 2982
all 2983
all 2984
spec 588 57 589
spec 2985 1975 2986
spec 2977 697 2987
spec 2966 57 2988
spec 2957 1975 2989
spec 2949 0 2990
spec 6 57 302
mp 2943 2991 2992
+ 2012 769
= 2994 2012
imp 2756 2995
imp 1882 2996
+ 2017 776
= 2998 2953
imp 2763 2999
imp 1882 3000
all 3001
= 1881 20
+ 2023 786
= 3004 251
imp 2772 3005
imp 3003 3006
all 3007
all 3008
+ 61 2578
+ 3010 486
= 3011 251
imp 2626 3012
imp 3003 3013
all 3014
all 3015
all 3016
+ 61 128
+ 3018 486
= 3019 251
imp 245 3020
imp 3003 3021
all 3022
all 3023
all 3024
all 3025
+ 57 241
= 3027 20
+ 3018 249
= 3029 251
imp 245 3030
imp 3028 3031
all 3032
all 3033
all 3034
all 3035
all 3036
spec 260 57 302
spec 3037 1 3038
spec 3026 696 3039
spec 3017 696 3040
spec 3009 57 3041
spec 3002 696 3042
spec 2997 8 3043
mp 1882 3044 1912
mp 2752 3045 2866
mp 2941 2993 3046
= 20 2049
+ 2049 0
= 21 3049
imp 105 3050
imp 3048 3051
= 128 8
= 134 11
imp 213 3054
imp 3053 3055
all 3056
all 3057
spec 220 8 302
spec 3058 0 3059
spec 218 1976 3060
spec 3052 1326 3061
mp 2037 3062 2084
mp 1408 3063 1459
subst 2925 2939 2898 3047 3064
mp 2924 2938 3065
subst 2897 2899 2697 2923 3066
* 0 21
= 82 3068
spec 72 11 302
spec 3069 279 3070
subst 2894 2895 2697 3067 3071
mp 2870 2893 3072
* 279 301
= 866 0
* 279 1780
* 279 1779
= 3077 2699
* 279 1785
= 3079 2704
* 279 1789
= 3081 2708
imp 3080 3082
imp 876 3083
* 279 1795
= 3085 8
* 279 1799
= 3087 778
imp 3086 3088
imp 876 3089
all 3090
* 279 1806
= 3092 8
* 279 1810
= 3094 251
imp 3093 3095
imp 896 3096
all 3097
all 3098
spec 915 1779 926
spec 3099 1 3100
spec 3091 2699 3101
spec 3084 0 3102
mp 876 3103 931
* 279 1841
= 3105 2757
imp 1362 3106
imp 965 3107
* 279 1849
= 3109 611
imp 1368 3110
imp 965 3111
all 3112
* 279 1858
= 3114 251
imp 1375 3115
imp 976 3116
all 3117
all 3118
spec 988 696 989
spec 3119 404 3120
spec 3113 696 3121
spec 3108 8 3122
mp 965 3123 1120
mp 1360 3124 1405
mp 3078 3104 3125
= 866 400
imp 1920 3127
imp 1030 3128
= 867 65
imp 1126 3130
imp 1130 3131
all 3132
spec 1141 301 1142
spec 3133 279 3134
spec 3129 1780 3135
mp 1030 3136 1109
mp 1916 3137 2086
subst 3075 3076 2700 3126 3138
* 280 0
* 0 280
= 3140 3141
spec 72 301 302
spec 3142 279 3143
subst 2873 3074 2700 3139 3144
mp 2869 3073 3145
subst 2696 2701 2539 2868 3146
mp 2671 2695 3147
= 1510 0
* 308 1150
* 308 1149
= 3151 2540
* 308 1156
= 3153 2546
* 308 1159
= 3155 2550
imp 3154 3156
imp 1478 3157
* 308 1166
= 3159 8
* 308 1169
= 3161 778
imp 3160 3162
imp 1478 3163
all 3164
* 308 1177
= 3166 8
* 308 1180
= 3168 251
imp 3167 3169
imp 1498 3170
all 3171
all 3172
spec 1518 1149 1530
spec 3173 1 3174
spec 3165 2540 3175
spec 3158 0 3176
mp 1478 3177 1535
* 308 1148
= 3179 2393
* 308 1155
= 3181 2399
* 308 1196
= 3183 2601
imp 3182 3184
imp 1478 3185
* 308 1165
= 3187 8
* 308 1203
= 3189 778
imp 3188 3190
imp 1478 3191
all 3192
* 308 1176
= 3194 8
* 308 1211
= 3196 251
imp 3195 3197
imp 1498 3198
all 3199
all 3200
spec 1518 1148 1530
spec 3201 1 3202
spec 3193 2393 3203
spec 3186 8 3204
mp 1478 3205 1535
* 308 1223
= 3207 2481
imp 1478 3208
imp 1692 3209
= 1477 8
= 3207 2486
imp 3211 3212
imp 1692 3213
all 3214
= 1647 20
= 3207 251
imp 3211 3217
imp 3216 3218
all 3219
all 3220
* 308 1238
= 3222 251
imp 1511 3223
imp 3216 3224
all 3225
all 3226
all 3227
spec 1528 57 1529
spec 3228 1 3229
spec 3221 308 3230
spec 3215 1 3231
spec 3210 20 3232
mp 1692 3233 1712
mp 1478 3234 1535
mp 3180 3206 3235
mp 3152 3178 3236
= 1510 1752
imp 1256 3238
imp 1624 3239
= 1519 65
imp 1260 3241
imp 1756 3242
all 3243
spec 1768 20 1769
spec 3244 308 3245
spec 3240 1150 3246
mp 1624 3247 1715
mp 1255 3248 1313
subst 3149 3150 2541 3237 3249
* 113 0
* 0 113
= 3251 3252
spec 72 20 302
spec 3253 308 3254
subst 2674 1763 2541 3250 3255
mp 2670 3148 3256
subst 2524 2542 2395 2669 3257
mp 2523 2537 3258
subst 2392 2396 2106 2522 3259
spec 223 321 302
subst 2389 2390 2106 3260 3261
mp 2362 2388 3262
+ 225 279
+ 415 3264
+ 54 3265
+ 391 1
+ 415 3267
+ 54 3268
+ 3266 3269
+ 3265 3268
= 3271 2108
+ 431 279
+ 225 3273
+ 396 1
+ 225 3275
+ 3274 3276
= 3277 2116
+ 54 3274
+ 54 3276
+ 3279 3280
= 3281 2120
imp 3278 3282
imp 766 3283
+ 449 279
+ 431 3285
+ 2127 1
+ 431 3287
+ 3286 3288
= 3289 8
+ 54 3286
+ 54 3288
+ 3291 3292
= 3293 778
imp 3290 3294
imp 766 3295
all 3296
+ 467 279
+ 449 3298
+ 2142 1
+ 449 3300
+ 3299 3301
= 3302 8
+ 54 3299
+ 54 3301
+ 3304 3305
= 3306 251
imp 3303 3307
imp 783 3308
all 3309
all 3310
+ 1817 279
+ 467 3312
+ 3313 113
= 3314 8
+ 54 3313
+ 3316 486
= 3317 251
imp 3315 3318
imp 783 3319
all 3320
all 3321
all 3322
spec 807 3265 808
spec 3323 3268 3324
spec 3311 1 3325
spec 3297 2108 3326
spec 3284 0 3327
mp 766 3328 814
+ 3264 3267
= 3330 2107
+ 3273 3275
= 3332 2115
+ 54 3273
+ 54 3275
+ 3334 3335
= 3336 2182
imp 3333 3337
imp 766 3338
+ 3285 3287
= 3340 8
+ 54 3285
+ 54 3287
+ 3342 3343
= 3344 778
imp 3341 3345
imp 766 3346
all 3347
+ 3298 3300
= 3349 8
+ 54 3298
+ 54 3300
+ 3351 3352
= 3353 251
imp 3350 3354
imp 783 3355
all 3356
all 3357
+ 3312 113
= 3359 8
+ 54 3312
+ 3361 486
= 3362 251
imp 3360 3363
imp 783 3364
all 3365
all 3366
all 3367
spec 807 3264 808
spec 3368 3267 3369
spec 3358 1 3370
spec 3348 2107 3371
spec 3339 8 3372
mp 766 3373 814
+ 1 390
= 3375 390
+ 54 279
+ 2251 1
+ 3377 3378
= 3379 2252
imp 426 3380
imp 3376 3381
= 425 8
+ 2251 8
= 3379 3384
imp 3383 3385
imp 3376 3386
all 3387
= 3375 20
= 3379 251
imp 3383 3390
imp 3389 3391
all 3392
all 3393
+ 279 113
= 3395 8
+ 3377 2268
= 3397 251
imp 3396 3398
imp 3389 3399
all 3400
all 3401
all 3402
+ 569 2268
= 3404 251
imp 245 3405
imp 3389 3406
all 3407
all 3408
all 3409
all 3410
spec 588 390 589
spec 3411 279 3412
spec 3403 1 3413
spec 3394 390 3414
spec 3388 279 3415
spec 3382 20 3416
spec 6 390 302
mp 3376 3417 3418
mp 426 3419 521
mp 3331 3374 3420
mp 3272 3329 3421
= 391 3269
= 279 3266
+ 415 3274
= 279 3425
= 396 0
+ 3425 0
= 397 3428
imp 3427 3429
imp 3426 3430
= 2127 0
= 2371 11
imp 3432 3433
imp 1130 3434
all 3435
+ 279 20
= 3437 11
imp 213 3438
imp 1130 3439
all 3440
all 3441
spec 220 279 302
spec 3442 391 3443
spec 3436 3266 3444
spec 3431 3269 3445
= 279 3265
= 279 1943
imp 1032 3448
spec 229 279 1946
spec 3449 3265 3450
= 279 3264
= 279 226
imp 1032 3453
spec 1955 279 1956
spec 3454 3264 3455
= 279 1952
imp 1032 3457
spec 1965 279 1966
spec 3458 279 3459
mp 1030 3460 1109
mp 3452 3456 3461
mp 3447 3451 3462
mp 3424 3446 3463
* 390 1150
* 390 1149
= 3466 3268
* 390 1
= 3468 1
* 390 1156
= 3470 3276
* 390 1159
= 3472 3280
imp 3471 3473
imp 3469 3474
* 390 1166
= 3476 8
* 390 1169
= 3478 778
imp 3477 3479
imp 3469 3480
all 3481
= 3468 20
* 390 1177
= 3484 8
* 390 1180
= 3486 251
imp 3485 3487
imp 3483 3488
all 3489
all 3490
= 396 8
* 390 486
= 3493 251
imp 3492 3494
imp 3483 3495
all 3496
all 3497
all 3498
= 2127 20
* 390 267
= 3501 251
imp 3492 3502
imp 3500 3503
all 3504
all 3505
all 3506
all 3507
spec 276 390 302
spec 3508 1 3509
spec 3499 1149 3510
spec 3491 1 3511
spec 3482 3268 3512
spec 3475 0 3513
spec 52 390 302
mp 3469 3514 3515
* 390 1148
= 3517 3267
* 390 1155
= 3519 3275
* 390 1196
= 3521 3335
imp 3520 3522
imp 3469 3523
* 390 1165
= 3525 8
* 390 1203
= 3527 778
imp 3526 3528
imp 3469 3529
all 3530
* 390 1176
= 3532 8
* 390 1211
= 3534 251
imp 3533 3535
imp 3483 3536
all 3537
all 3538
spec 3499 1148 3510
spec 3539 1 3540
spec 3531 3267 3541
spec 3524 8 3542
mp 3469 3543 3515
* 390 57
= 3545 390
* 390 1223
= 3547 3378
imp 3469 3548
imp 3546 3549
= 3468 8
= 3547 3384
imp 3551 3552
imp 3546 3553
all 3554
= 3545 20
= 3547 251
imp 3551 3557
imp 3556 3558
all 3559
all 3560
* 390 1238
= 3562 251
imp 3492 3563
imp 3556 3564
all 3565
all 3566
all 3567
spec 3508 57 3509
spec 3568 1 3569
spec 3561 390 3570
spec 3555 1 3571
spec 3550 20 3572
spec 59 390 302
mp 3546 3573 3574
mp 3469 3575 3515
mp 3518 3544 3576
mp 3467 3516 3577
= 390 390
= 396 2251
imp 1256 3580
imp 3579 3581
= 390 8
= 2127 65
imp 1260 3584
imp 3583 3585
all 3586
= 391 65
imp 213 3588
imp 3583 3589
all 3590
all 3591
spec 238 390 302
spec 3592 20 3593
spec 3587 390 3594
spec 3582 1150 3595
refl 390
law 3597
mp 3579 3596 3598
mp 1255 3599 1313
subst 3427 3465 3269 3578 3600
mp 3423 3464 3601
subst 2365 3270 2109 3422 3602
mp 2361 3263 3603
subst 399 2110 412 2360 3604
subst 399 412 385 2103 3605
mp 394 395 3606
intro 3607
mp 336 389 3608
+ 326 0
= 3610 309
imp 3611 95
all 3612
imp 3613 95
+ 325 0
= 3615 307
imp 3616 95
all 3617
imp 3618 95
+ 346 0
= 3620 338
imp 3621 95
all 3622
imp 3623 95
+ 347 0
= 3625 8
imp 3626 95
all 3627
imp 3628 95
+ 338 8
= 353 3630
imp 3631 95
all 3632
imp 3633 95
imp 3629 3634
imp 3624 3635
+ 682 0
= 3637 365
imp 3638 95
all 3639
imp 3640 95
+ 684 0
+ 365 8
= 3642 3643
imp 3644 95
all 3645
imp 3646 95
imp 109 3647
imp 3641 3648
all 3649
* 279 240
* 3651 279
* 128 279
+ 3652 3653
+ 3654 0
= 3655 113
imp 3656 95
all 3657
imp 3658 95
+ 3654 20
+ 3660 0
= 3661 136
imp 3662 95
all 3663
imp 3664 95
imp 109 3665
imp 3659 3666
all 3667
all 3668
spec 145 382 302
spec 3669 319 3670
spec 3650 384 3671
spec 3636 320 3672
+ 324 0
= 3674 306
imp 3675 95
all 3676
imp 3677 95
+ 323 0
= 3679 305
imp 3680 95
all 3681
imp 3682 95
+ 344 0
= 3684 337
imp 3685 95
all 3686
imp 3687 95
+ 345 0
= 3689 8
imp 3690 95
all 3691
imp 3692 95
+ 337 8
= 3620 3694
imp 3695 95
all 3696
imp 3697 95
imp 3693 3698
imp 3688 3699
+ 680 0
= 3701 364
imp 3702 95
all 3703
imp 3704 95
+ 855 0
+ 364 8
= 3706 3707
imp 3708 95
all 3709
imp 3710 95
imp 109 3711
imp 3705 3712
all 3713
+ 3652 0
= 3715 113
imp 3716 95
all 3717
imp 3718 95
+ 3652 20
+ 3720 0
= 3721 136
imp 3722 95
all 3723
imp 3724 95
imp 109 3725
imp 3719 3726
all 3727
all 3728
spec 145 306 302
spec 3729 317 3730
spec 3714 381 3731
spec 3700 318 3732
= 1087 279
imp 3734 95
all 3735
imp 3736 95
+ 288 0
= 3738 21
imp 3739 95
all 3740
imp 3741 95
+ 343 0
= 3743 214
imp 3744 95
all 3745
imp 3746 95
= 1087 8
imp 3748 95
all 3749
imp 3750 95
* 214 8
= 3684 3752
imp 3753 95
all 3754
imp 3755 95
imp 3751 3756
imp 3747 3757
+ 679 0
= 3759 244
imp 3760 95
all 3761
imp 3762 95
* 679 20
+ 3764 0
* 244 8
= 3765 3766
imp 3767 95
all 3768
imp 3769 95
imp 109 3770
imp 3763 3771
all 3772
+ 3651 0
= 3774 113
imp 3775 95
all 3776
imp 3777 95
* 3651 20
+ 3779 0
= 3780 149
imp 3781 95
all 3782
imp 3783 95
imp 109 3784
imp 3778 3785
all 3786
all 3787
spec 158 280 302
spec 3788 11 3789
spec 3773 279 3790
spec 3758 279 3791
mp 3742 3792 302
spec 98 279 302
mp 3737 3793 3794
mp 3683 3733 3795
= 11 280
imp 3797 95
all 3798
imp 3799 95
= 28 288
imp 3801 95
all 3802
imp 3803 95
* 288 8
= 3689 3805
imp 3806 95
all 3807
imp 3808 95
imp 3751 3809
imp 3804 3810
= 114 343
imp 3812 95
all 3813
imp 3814 95
+ 232 0
* 343 8
= 3816 3817
imp 3818 95
all 3819
imp 3820 95
imp 109 3821
imp 3815 3822
all 3823
spec 158 0 302
spec 157 301 3825
spec 3824 279 3826
spec 3811 279 3827
mp 3800 3828 302
mp 3737 3829 3794
mp 3678 3796 3830
mp 3619 3673 3831
= 1693 308
imp 3833 95
all 3834
imp 3835 95
= 290 128
imp 3837 95
all 3838
imp 3839 95
= 1693 8
imp 3841 95
all 3842
imp 3843 95
* 128 8
= 3625 3845
imp 3846 95
all 3847
imp 3848 95
imp 3844 3849
imp 3840 3850
s 343
+ 3852 0
= 3853 241
imp 3854 95
all 3855
imp 3856 95
* 3852 20
+ 3858 0
* 241 8
= 3859 3860
imp 3861 95
all 3862
imp 3863 95
imp 109 3864
imp 3857 3865
all 3866
s 679
+ 3868 0
= 3869 113
imp 3870 95
all 3871
imp 3872 95
* 3868 20
+ 3874 0
= 3875 149
imp 3876 95
all 3877
imp 3878 95
imp 109 3879
imp 3873 3880
all 3881
all 3882
spec 158 383 302
spec 3883 20 3884
spec 3867 308 3885
spec 3851 308 3886
mp 286 3887 302
spec 98 308 302
mp 3836 3888 3889
mp 3614 3832 3890
mp 332 3609 3891
mp 316 322 3892
intro 3893
mp 287 304 3894
intro 3895
intro 3896
gen 3897
gen 3898
gen 3899
intro 3900
+ 3860 128
* 240 3902
= 3903 0
* 262 0
+ 3905 264
* 240 241
* 3907 8
* 240 128
+ 3908 3909
= 3910 0
+ 76 264
+ 149 3909
+ 149 0
= 3913 3914
refl 3912
law 3916
subst 3915 264 8 302 3917
+ 70 3909
= 3910 3919
refl 3906
law 3921
subst 3920 262 20 302 3922
subst 3911 3912 251 3918 3923
* 128 241
* 0 3925
* 113 241
+ 3926 3927
= 0 3910
+ 3926 264
* 241 240
* 8 3931
+ 3932 3909
+ 3932 0
= 3933 3934
* 0 240
= 246 3936
spec 72 241 302
spec 3937 113 3938
refl 3930
law 3940
subst 3935 264 3927 3939 3941
+ 0 3909
= 3910 3943
= 3908 0
* 3925 0
* 3931 8
= 3947 0
* 0 241
* 128 3949
* 8 240
* 241 3951
= 3952 0
* 0 128
* 3954 241
* 8 241
* 3956 0
* 8 248
= 3957 3958
spec 92 0 302
spec 91 128 3960
spec 3959 241 3961
* 266 241
* 3860 240
= 3964 3936
= 248 3949
spec 72 128 302
spec 3966 0 3967
refl 3963
law 3969
subst 3965 266 3954 3968 3970
= 0 3964
* 3860 0
* 241 65
= 3973 3974
* 240 8
* 3976 0
* 240 65
= 3977 3978
all 3979
spec 92 128 302
spec 3980 0 3981
spec 3975 241 3982
subst 3972 3963 3950 3983 3970
subst 3953 3963 3955 3971 3984
subst 3953 3955 3926 3962 3985
* 128 248
* 241 3976
= 3988 248
spec 3937 0 3938
refl 3987
law 3991
subst 3989 248 3949 3990 3992
* 3931 0
* 241 246
= 3994 3995
spec 3980 241 3981
spec 3996 0 3997
subst 3948 3987 3950 3993 3998
subst 3948 3950 3926 3986 3999
= 3908 70
spec 3937 128 3938
refl 3905
law 4003
subst 4001 262 3925 4002 4004
subst 3945 3946 3926 4000 4005
subst 3944 3905 3926 4006 3922
subst 3911 3930 3928 3942 4007
subst 3929 3906 3928 4008 3922
+ 3954 113
* 241 4010
+ 3956 128
* 240 4012
= 4013 0
* 241 3954
+ 4015 264
* 240 3956
+ 4017 3909
= 4018 0
= 4018 3943
= 4017 0
* 0 262
* 8 3907
= 4023 65
refl 4022
law 4025
subst 4024 262 3925 4002 4026
* 3949 128
* 3951 0
* 8 246
= 4029 4030
spec 91 241 3960
spec 4031 128 4032
* 248 128
* 3976 241
= 4035 3949
refl 4034
law 4037
subst 4036 248 3949 3990 4038
= 0 4035
v n7
* 4041 8
* 4042 0
* 4041 65
= 4043 4044
all 4045
spec 92 241 302
spec 4046 0 4047
spec 3979 128 4048
subst 4040 4034 4015 4049 4038
subst 4021 4034 4028 4039 4050
subst 4021 4028 4022 4033 4051
subst 4021 4022 3926 4027 4052
refl 4016
law 4054
subst 4020 4015 3926 4053 4055
subst 4019 3930 3928 3942 4056
+ 3956 0
* 240 4058
+ 4017 246
= 4059 4060
* 4041 11
* 4041 0
+ 4042 4063
= 4062 4064
all 4065
spec 80 241 302
spec 4066 3954 4067
spec 4061 113 4068
subst 4014 4016 3928 4057 4069
= 3903 246
+ 0 128
= 3902 4072
refl 267
law 4074
subst 4073 266 3954 3968 4075
refl 268
law 4077
subst 4071 267 4010 4076 4078
subst 3904 4011 3928 4070 4079
subst 3904 3928 3906 4009 4080
subst 3904 3906 251 3924 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
gen 4087
gen 4088
gen 4089
mp 277 3901 4090
intro 4091
+ 4042 241
+ 3976 128
+ 4093 4094
= 4095 0
* 242 0
+ 4097 244
+ 4041 240
* 4099 8
+ 241 128
+ 4100 4101
= 4102 0
+ 76 244
+ 149 4101
= 4105 3914
refl 4104
law 4107
subst 4106 244 8 302 4108
+ 70 4101
= 4102 4110
refl 4098
law 4112
subst 4111 242 20 302 4113
subst 4103 4104 251 4109 4114
+ 113 128
+ 3936 4116
+ 3949 4117
= 0 4102
+ 3949 3936
+ 4120 4116
* 8 4041
+ 3951 4122
+ 4123 0
+ 4122 0
+ 3951 4125
= 4124 4126
* 20 4041
+ 4128 8
+ 4129 0
+ 4128 11
= 4130 4131
all 4132
spec 26 3949 302
spec 4133 3936 4134
spec 4127 4116 4135
+ 4120 244
+ 4123 4101
= 4138 4124
+ 241 0
+ 0 241
= 4140 4141
spec 18 128 302
spec 4142 113 4143
refl 4137
law 4145
subst 4139 244 4116 4144 4146
+ 0 4101
= 4102 4148
= 4100 0
+ 241 240
* 4151 0
+ 240 4041
* 4153 8
= 4154 0
+ 248 246
+ 3976 4042
= 4157 0
+ 3949 246
+ 3951 4042
+ 3951 0
= 4160 4161
* 0 4041
= 4063 4163
spec 72 240 302
spec 4164 0 4165
refl 4159
law 4167
subst 4162 246 3936 4166 4168
+ 0 4042
= 4157 4170
refl 4156
law 4172
subst 4171 248 3949 3990 4173
subst 4158 4159 4120 4169 4174
* 4153 0
+ 246 4063
= 4176 4177
+ 4041 8
* 4179 0
+ 4063 65
= 4180 4181
all 4182
spec 86 241 302
spec 4183 240 4184
spec 4178 0 4185
subst 4155 4156 4120 4175 4186
= 4100 70
+ 4041 0
+ 0 4041
= 4189 4190
spec 18 240 302
spec 4191 241 4192
refl 4097
law 4194
subst 4188 242 4151 4193 4195
subst 4150 4152 4120 4187 4196
subst 4149 4097 4120 4197 4113
subst 4103 4137 4121 4147 4198
subst 4103 4121 4118 4136 4199
subst 4119 4098 4118 4200 4113
+ 3936 128
+ 3949 113
+ 4202 4203
+ 4122 241
+ 3951 128
+ 4205 4206
= 4207 0
+ 3949 4116
+ 3936 4209
+ 4122 4161
= 4211 4126
v n8
* 20 4213
+ 4214 11
+ 4214 0
+ 8 4216
= 4215 4217
all 4218
spec 37 3936 302
spec 4219 3949 4220
spec 4212 4116 4221
+ 128 4203
+ 3936 4223
+ 241 4206
+ 4122 4225
= 4226 4125
= 4225 0
+ 3949 244
+ 3951 4101
= 4230 4161
refl 4229
law 4232
subst 4231 244 4116 4144 4233
+ 241 4161
+ 3951 4140
= 4235 4236
+ 240 11
+ 240 0
+ 8 4239
= 4238 4240
all 4241
spec 37 128 302
spec 4242 3949 4243
spec 4237 113 4244
subst 4228 4229 4209 4234 4245
refl 4224
law 4247
subst 4227 4223 4209 4246 4248
+ 4205 0
+ 4122 4140
= 4250 4251
+ 4214 8
+ 4253 0
= 4254 4215
all 4255
spec 26 3936 302
spec 4256 128 4257
spec 4252 4203 4258
subst 4208 4224 4210 4249 4259
subst 4208 4210 4118 4222 4260
+ 4202 249
+ 4205 4094
= 4263 4250
= 4094 4072
refl 249
law 4266
subst 4265 248 3949 3990 4267
refl 4262
law 4269
subst 4264 249 4203 4268 4270
+ 0 4094
= 4095 4272
= 4093 4141
refl 247
law 4275
subst 4274 246 3936 4166 4276
refl 250
law 4278
subst 4273 247 4202 4277 4279
subst 4096 4262 4204 4271 4280
subst 4096 4204 4118 4261 4281
subst 4096 4118 4098 4201 4282
subst 4096 4098 251 4115 4283
intro 4284
intro 4285
gen 4286
gen 4287
gen 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 261 4092 4293
intro 4294
* 128 113
= 4296 0
* 8 20
* 20 113
= 4299 76
refl 4298
law 4301
subst 4300 20 0 302 4302
= 4296 3252
refl 232
law 4305
subst 4304 113 8 302 4306
subst 4297 4298 65 4303 4307
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 239 4295 4314
intro 4315
+ 431 8
= 0 4317
= 4317 0
spec 6 0 302
= 4317 16
refl 226
law 4322
subst 4321 225 1 1433 4323
subst 4319 5 0 4320 4324
subst 4318 226 0 4325 4323
subst 213 0 226 4326 302
intro 4327
gen 4328
gen 4329
gen 4330
mp 231 4316 4331
intro 4332
= 9 0
spec 18 0 302
spec 17 57 4335
+ 8 57
= 0 4337
= 4337 0
s 2
s 2058
= 4341 177
refl 4340
law 4343
subst 4342 2 0 1421 4344
addS 0 1
law 4346
subst 4339 4340 177 4345 4347
refl 2353
law 4349
subst 4338 2353 177 4348 4350
subst 4334 2353 222 4336 4351
gen 4352
mp 224 4333 4353
intro 4354
= 244 0
+ 8 20
+ 20 113
= 4358 28
refl 4357
law 4360
subst 4359 20 0 302 4361
+ 0 113
= 244 4363
refl 214
law 4365
subst 4364 113 8 302 4366
subst 4356 4357 11 4362 4367
intro 4368
intro 4369
gen 4370
gen 4371
gen 4372
gen 4373
mp 221 4355 4374
intro 4375
imp 188 95
spec 206 0 302
spec 205 8 4378
mp 4377 4379 302
mp 196 302 4380
intro 4381
dne 4382
intro 4383
gen 4384
gen 4385
mp 211 4376 4386
intro 4387
= 0 8
imp 4389 95
spec 199 0 302
spec 198 8 4391
imp 122 95
= 11 113
imp 4394 95
all 4395
imp 4396 95
imp 4393 4397
spec 190 8 302
spec 4398 0 4399
mp 184 4400 302
mp 188 4392 4401
imp 213 122
spec 111 8 302
spec 4403 0 4404
refl 0
law 4406
subst 4389 0 8 302 4407
mp 105 4405 4408
mp 109 302 4409
intro 4410
mp 4390 4402 4411
intro 4412
gen 4413
gen 4414
mp 207 4388 4415
intro 4416
s 113
+ 4418 0
= 4419 20
imp 4420 95
all 4421
imp 4422 95
spec 182 0 302
mp 176 4424 302
s 128
+ 4426 0
= 4427 113
imp 4428 95
all 4429
imp 4430 95
spec 4429 0 302
+ 4426 8
= 4433 0
= 0 113
= 0 134
refl 136
law 4437
subst 4436 136 20 302 4438
refl 20
law 4440
subst 4435 20 136 4439 4441
= 4433 129
= 0 20
refl 8
law 4445
subst 4444 8 177 302 4446
+ 57 4363
+ 113 177
+ 128 9
= 0 4450
= 4450 0
+ 113 222
+ 57 8
+ 128 4454
= 4455 0
+ 57 114
+ 128 8
+ 57 4458
= 4459 222
= 129 4072
spec 18 113 302
spec 4461 0 4462
refl 4457
law 4464
subst 4460 114 4363 4463 4465
+ 128 222
+ 57 129
= 4467 4468
+ 241 11
+ 8 4140
= 4470 4471
all 4472
spec 37 113 302
spec 4473 57 4474
spec 4469 0 4475
subst 4456 4457 4448 4466 4476
= 4450 129
refl 4449
law 4479
subst 4478 177 222 4352 4480
subst 4452 4453 4448 4477 4481
subst 4451 4449 4448 4482 4480
+ 1897 0
+ 57 128
+ 4485 8
= 4486 0
+ 4485 0
= 4488 4468
+ 4454 0
+ 57 11
= 4490 4491
all 4492
spec 26 57 302
spec 4493 113 4494
spec 4489 0 4495
subst 4487 4457 4448 4466 4496
= 4433 16
= 4426 0
+ 113 57
spec 4461 57 4462
+ 128 57
= 0 4502
= 4502 0
+ 113 1
s 4505
+ 128 1
s 4507
= 4508 177
add0 113
law 4510
refl 4506
law 4512
subst 4509 4505 113 4511 4513
addS 113 1
law 4515
subst 4504 4506 4418 4514 4516
refl 4500
law 4518
subst 4503 4500 4418 4517 4519
subst 4499 4500 1897 4501 4520
refl 4419
law 4522
subst 4498 4418 1897 4521 4523
subst 4434 4484 4448 4497 4524
subst 4434 4448 4449 4483 4525
subst 4443 177 8 4447 4526
subst 4434 136 20 4442 4527
mp 4420 4432 4528
intro 4529
mp 4431 302 4530
intro 4531
gen 4532
mp 180 4425 4533
intro 4534
dne 4535
mp 4423 302 4536
intro 4537
= 113 114
subst 4389 0 1 302 4407
= 0 4505
refl 1282
law 4542
subst 4541 1282 20 1284 4543
subst 4539 1 0 4540 4544
subst 1256 28 8 302 4545
mp 40 302 4546
intro 4547
dne 4548
mp 4423 302 4549
intro 4550
mp 176 4538 4551
intro 4552
dne 4553
mp 4423 302 4554
intro 4555
gen 4556
mp 108 302 4557
intro 4558
dne 4559
intro 4560
intro 4561
gen 4562
gen 4563
mp 200 4417 4564
intro 4565
= 11 160
imp 4567 95
all 4568
imp 4569 95
imp 208 4570
all 4571
imp 190 4572
all 4573
imp 103 95
= 11 1
imp 4576 95
all 4577
imp 4578 95
imp 4575 4579
all 4580
ind 190
spec 103 0 302
mp 103 302 4583
intro 4584
dne 4585
intro 4586
gen 4587
mp 4581 4582 4588
= 28 4418
imp 4590 95
all 4591
imp 4592 95
= 11 4426
imp 4594 95
all 4595
imp 4596 95
spec 167 0 302
spec 166 20 4598
= 129 8
imp 4600 95
all 4601
imp 4602 95
imp 4603 95
= 11 128
imp 4605 95
all 4606
imp 4607 95
imp 4604 4608
spec 4609 0 302
= 4427 8
imp 4611 95
all 4612
imp 4613 95
= 4427 9
imp 4615 95
all 4616
imp 4617 95
imp 4603 4618
spec 167 20 302
spec 4619 0 4620
mp 122 4621 302
subst 4614 177 8 4447 4622
mp 4423 302 4623
intro 4624
mp 4393 4610 4625
mp 4397 4599 4626
subst 4597 177 8 4447 4627
mp 4593 302 4628
intro 4629
gen 4630
mp 180 4425 4631
intro 4632
dne 4633
mp 4570 302 4634
intro 4635
= 11 4418
imp 4637 95
all 4638
imp 4639 95
spec 103 9 302
subst 4640 1 0 4540 4641
mp 4570 302 4642
intro 4643
mp 176 4636 4644
intro 4645
dne 4646
intro 4647
gen 4648
intro 4649
gen 4650
mp 4574 4589 4651
mp 191 4566 4652
intro 4653
= 177 1
imp 4655 95
= 9 177
imp 4657 95
all 4658
imp 4659 95
imp 4656 4660
imp 182 4661
all 4662
= 1 1
imp 4664 95
= 1 177
imp 4666 95
all 4667
imp 4668 95
imp 4665 4669
ind 182
refl 1
law 4672
mp 4664 302 4673
intro 4674
dne 4675
intro 4676
mp 4670 4671 4677
= 177 177
spec 4658 0 302
refl 177
law 4681
mp 4679 4680 4682
intro 4683
intro 4684
intro 4685
gen 4686
mp 4663 4678 4687
mp 183 4654 4688
intro 4689
nz 0
law 4691
+ 8 177
= 4693 2058
+ 0 9
= 4695 2
= 9 1
imp 4696 4697
+ 0 160
= 4699 16
= 160 8
imp 4700 4701
all 4702
spec 49 177 302
spec 4703 1 4704
spec 4698 8 4705
+ 20 9
= 4707 0
+ 160 8
= 4709 0
= 0 1282
refl 2058
law 4712
subst 4711 2058 8 2060 4713
subst 4710 8 2058 4714 302
+ 57 16
= 0 4709
+ 1931 8
= 4718 0
+ 57 21
= 4720 222
= 28 45
spec 18 8 302
spec 4722 0 4723
refl 4491
law 4725
subst 4721 11 16 4724 4726
+ 1931 0
+ 57 28
= 4728 4729
spec 4493 8 4494
spec 4730 0 4731
subst 4719 4491 4716 4727 4732
= 4709 16
= 160 0
spec 4722 57 4723
+ 20 57
= 0 4737
= 4737 0
s 1282
= 4740 177
refl 4341
law 4742
subst 4741 2058 8 2060 4743
addS 8 1
law 4745
subst 4739 4341 9 4744 4746
refl 4337
law 4748
subst 4738 4337 9 4747 4749
subst 4735 4337 4454 4736 4750
refl 10
law 4752
subst 4734 9 4454 4751 4753
subst 4710 4490 4716 4733 4754
subst 4717 10 4716 4755 4753
+ 8 222
+ 20 4454
= 4758 0
+ 20 222
= 4760 4729
+ 113 11
+ 8 114
= 4762 4763
all 4764
spec 37 8 302
spec 4765 57 4766
spec 4761 0 4767
subst 4759 4491 4716 4727 4768
= 4707 28
refl 4693
law 4771
subst 4770 177 222 4352 4772
subst 4708 4757 4716 4769 4773
subst 4708 4716 10 4756 4774
subst 4708 10 2058 4715 4775
mp 4694 4706 4776
mp 4655 4692 4777
mp 95 302 4778
intro 4779
gen 4780
mp 171 302 4781
intro 4782
dne 4783
intro 4784
gen 4785
mp 174 4690 4786
intro 4787
= 4419 160
imp 4789 95
all 4790
imp 4791 95
spec 4790 0 302
+ 4418 8
= 4794 177
= 0 136
refl 28
law 4797
subst 4796 28 8 302 4798
subst 4444 8 28 4799 4446
= 4794 0
+ 57 45
s 28
s 136
= 0 4804
= 4804 0
+ 45 57
+ 8 113
+ 4808 57
= 4809 0
+ 0 1931
= 4757 4491
spec 37 0 302
spec 36 57 4813
spec 4812 20 4814
+ 0 4737
+ 8 4500
= 4817 11
= 114 4363
spec 18 20 302
spec 4819 57 4820
refl 4816
law 4822
subst 4818 4737 1931 4821 4823
+ 4808 0
= 4825 4763
spec 26 0 302
spec 25 20 4827
spec 4826 57 4828
subst 4810 4816 4811 4824 4829
subst 4810 4811 4802 4815 4830
s 45
= 0 4809
+ 45 1
s 4834
+ 4808 1
s 4836
= 4837 177
add0 45
law 4839
refl 4835
law 4841
subst 4838 4834 45 4840 4842
addS 45 1
law 4844
subst 4810 4835 4832 4843 4845
refl 4807
law 4847
subst 4833 4807 4832 4846 4848
= 4804 177
spec 4819 0 4820
refl 4803
law 4852
subst 4850 28 45 4851 4853
subst 4806 4832 4807 4849 4854
subst 4806 4807 4802 4831 4855
subst 4805 4803 4802 4856 4853
+ 1897 8
= 4858 0
+ 57 136
= 4860 222
refl 4729
law 4862
subst 4861 28 45 4851 4863
= 4484 4457
spec 4493 20 4494
spec 4865 0 4866
subst 4859 4729 4802 4864 4867
= 4794 16
= 4418 0
= 0 4500
= 4500 0
= 4506 177
refl 4740
law 4874
subst 4873 1282 20 1284 4875
addS 20 1
law 4877
subst 4872 4740 160 4876 4878
refl 4737
law 4880
subst 4871 4737 160 4879 4881
subst 4870 4737 1931 4821 4882
refl 161
law 4884
subst 4869 160 1931 4883 4885
subst 4801 4728 4802 4868 4886
subst 4801 4802 4803 4857 4887
subst 4795 28 8 4800 4888
mp 162 4793 4889
intro 4890
mp 4792 302 4891
intro 4892
gen 4893
mp 108 302 4894
intro 4895
dne 4896
intro 4897
gen 4898
gen 4899
mp 168 4788 4900
intro 4901
+ 264 0
= 4903 147
imp 4904 95
all 4905
imp 4906 95
+ 3909 0
= 4908 264
imp 4909 95
all 4910
imp 4911 95
* 8 113
+ 4913 266
+ 264 4914
= 4915 147
spec 4910 4914 302
* 20 128
+ 4918 70
+ 3909 4919
= 4920 3252
+ 241 8
= 0 241
+ 240 20
= 0 4924
refl 4922
law 4926
subst 4925 4922 128 302 4927
refl 128
law 4929
subst 4923 128 4922 4928 4930
* 4924 8
+ 4918 4932
+ 3909 4933
* 4924 0
= 4934 4935
= 0 4458
refl 114
law 4938
subst 4937 114 20 302 4939
subst 4435 20 114 4940 4441
= 4934 0
+ 4913 3927
+ 3949 4943
+ 70 4944
* 4922 114
* 4924 4458
= 0 4947
= 4947 0
+ 8 241
* 4950 4363
+ 20 240
+ 8 128
* 4952 4953
= 4954 0
+ 70 4913
+ 3949 3927
+ 4956 4957
+ 4298 4918
* 128 240
+ 3951 4960
+ 4959 4961
= 4962 0
+ 4913 4957
+ 70 4964
+ 4918 4961
+ 4298 4966
+ 4298 0
= 4967 4968
+ 4918 4161
+ 4918 0
+ 3951 4971
= 4970 4972
+ 3927 11
+ 3927 0
+ 8 4975
= 4974 4976
all 4977
spec 37 4913 302
spec 4978 3949 4979
spec 4973 3927 4980
refl 4965
law 4982
subst 4969 4964 4944 4981 4983
+ 4959 0
+ 4298 4971
= 4985 4986
+ 4299 8
+ 4988 0
+ 4299 11
= 4989 4990
all 4991
spec 26 70 302
spec 4992 4913 4993
spec 4987 4957 4994
subst 4963 4965 4945 4984 4995
* 8 4363
* 241 4363
+ 4997 4998
* 20 4953
* 240 4953
+ 5000 5001
= 5002 0
+ 4956 4998
+ 4959 5001
= 5005 4985
= 5001 0
+ 248 264
+ 3976 3909
= 5009 0
+ 3949 264
+ 3951 3909
= 5012 4161
refl 5011
law 5014
subst 5013 264 3927 3939 5015
= 5009 3943
refl 5008
law 5018
subst 5017 248 3949 3990 5019
subst 5010 5011 4957 5016 5020
* 240 11
+ 3976 246
= 5022 5023
spec 4066 0 4067
spec 5024 113 5025
subst 5007 5008 4957 5021 5026
refl 5004
law 5028
subst 5006 4998 4957 5027 5029
+ 0 5001
= 5002 5031
= 5000 0
+ 65 4913
+ 75 4918
+ 0 4918
= 5035 5036
* 0 20
= 76 5038
spec 72 8 302
spec 5039 0 5040
refl 5034
law 5042
subst 5037 65 70 5041 5043
* 113 11
+ 149 3251
= 5045 5046
all 5047
spec 80 8 302
spec 5048 0 5049
spec 78 113 5050
subst 5033 5034 4956 5044 5051
refl 4999
law 5053
subst 5032 4997 4956 5052 5054
subst 5003 5004 4958 5030 5055
* 4952 0
+ 76 246
= 5057 5058
* 136 0
+ 3251 65
= 5060 5061
all 5062
spec 86 8 302
spec 5063 241 5064
spec 5059 4363 5065
subst 4955 4999 4958 5056 5066
subst 4955 4958 4945 4996 5067
* 4950 114
* 4952 4458
= 5070 5057
refl 5069
law 5072
subst 5071 114 4363 4463 5073
* 0 4458
= 4947 5075
+ 0 240
= 4239 5077
spec 18 241 302
spec 5078 8 5079
refl 4946
law 5081
subst 5076 4922 4950 5080 5082
subst 4949 5069 4951 5074 5083
subst 4949 4951 4945 5068 5084
subst 4948 4946 4945 5085 5082
+ 3949 4913
+ 70 5087
+ 3927 5088
+ 3951 4918
+ 4298 5090
+ 4960 5091
= 5092 0
+ 3927 5087
+ 70 5094
+ 4960 5090
+ 4298 5096
= 5097 4968
= 5096 0
+ 3927 4913
+ 3949 5100
+ 4960 4918
+ 3951 5102
= 5103 4161
+ 4960 0
+ 0 4960
= 5105 5106
spec 18 3927 302
spec 5107 4913 5108
refl 5101
law 5110
subst 5104 5100 4943 5109 5111
+ 4960 4161
+ 3951 5105
= 5113 5114
* 241 4041
+ 5116 11
+ 5116 0
+ 8 5118
= 5117 5119
all 5120
spec 37 3927 302
spec 5121 3949 5122
spec 5115 4913 5123
subst 5099 5101 4944 5112 5124
refl 5095
law 5126
subst 5098 5094 4944 5125 5127
+ 4960 4968
+ 4298 5105
= 5129 5130
spec 5121 70 5122
spec 5131 5087 5132
subst 5093 5095 4945 5128 5133
* 4922 0
+ 4913 5135
+ 3927 5136
+ 4960 4933
= 5138 5105
= 4933 0
+ 70 3949
+ 4913 5141
+ 4298 3951
+ 4918 5143
= 5144 0
+ 4913 3949
+ 70 5146
+ 4918 3951
+ 4298 5148
= 5149 4968
= 4971 5036
spec 18 4913 302
spec 5151 3949 5152
refl 5147
law 5154
subst 5150 5146 5087 5153 5155
+ 4918 4968
= 5157 4986
spec 4978 70 4979
spec 5158 3949 5159
subst 5145 5147 5088 5156 5160
= 4933 4971
= 4932 0
* 4950 0
* 4952 8
= 5165 0
+ 65 248
+ 75 3976
= 5168 0
+ 70 248
+ 4298 3976
= 5171 4968
refl 5170
law 5173
subst 5172 248 3949 3990 5174
+ 0 3976
= 5168 5176
refl 5167
law 5178
subst 5177 65 70 5041 5179
subst 5169 5170 5141 5175 5180
spec 5059 0 5065
subst 5166 5167 5141 5181 5182
= 4932 70
refl 5135
law 5185
subst 5184 4922 4950 5080 5186
subst 5163 5164 5141 5183 5187
refl 5136
law 5189
subst 5162 5135 5141 5188 5190
subst 5140 5142 5088 5161 5191
refl 5137
law 5193
subst 5139 5136 5088 5192 5194
+ 0 4933
= 4934 5196
+ 264 5136
refl 5198
law 5199
subst 5197 264 3927 3939 5200
subst 4942 5137 5089 5195 5201
subst 4942 5089 4945 5134 5202
subst 4942 4945 4946 5086 5203
subst 4936 114 20 4941 5204
subst 4921 4922 128 4931 5205
mp 4916 4917 5206
intro 5207
mp 4912 302 5208
intro 5209
gen 5210
mp 117 302 5211
intro 5212
dne 5213
mp 4907 302 5214
intro 5215
gen 5216
mp 132 302 5217
intro 5218
dne 5219
intro 5220
intro 5221
gen 5222
gen 5223
gen 5224
gen 5225
mp 159 4902 5226
intro 5227
+ 241 113
+ 5229 0
= 5230 134
imp 5231 95
all 5232
imp 5233 95
+ 240 128
+ 5235 0
= 5236 5229
imp 5237 95
all 5238
imp 5239 95
+ 5229 11
= 5241 134
spec 5238 11 302
+ 5235 21
= 5244 4363
+ 4924 0
= 5244 5246
= 5244 0
+ 113 241
+ 8 5249
+ 0 5250
+ 4922 114
+ 4924 4458
= 0 5253
= 5253 0
+ 4950 4363
+ 4952 4953
= 5257 0
+ 0 5249
+ 8 5259
spec 4765 0 4766
spec 35 5249 5261
+ 241 4363
+ 8 5263
+ 240 4953
+ 20 5265
= 5266 28
= 5265 0
+ 0 5229
+ 8 5235
= 5270 11
spec 5078 113 5079
refl 5269
law 5273
subst 5271 5229 5249 5272 5274
+ 4041 11
+ 8 4189
= 5276 5277
all 5278
spec 37 241 302
spec 5279 0 5280
spec 4241 113 5281
subst 5268 5269 5259 5275 5282
refl 5264
law 5284
subst 5267 5263 5259 5283 5285
+ 4952 0
+ 20 4239
= 5287 5288
+ 136 0
= 5290 4762
all 5291
spec 26 8 302
spec 5292 241 5293
spec 5289 4363 5294
subst 5258 5264 5260 5286 5295
subst 5258 5260 5251 5262 5296
+ 4950 114
+ 4952 4458
= 5299 5287
refl 5298
law 5301
subst 5300 114 4363 4463 5302
+ 0 4458
= 5253 5304
refl 5252
law 5306
subst 5305 4922 4950 5080 5307
subst 5255 5298 5256 5303 5308
subst 5255 5256 5251 5297 5309
subst 5254 5252 5251 5310 5307
+ 5249 16
+ 128 240
+ 5313 4357
= 5314 0
+ 0 4950
+ 113 5316
+ 8 4952
+ 128 5318
= 5319 0
+ 113 4950
+ 0 5321
+ 128 4952
+ 8 5323
= 5324 11
+ 128 28
+ 20 129
= 5326 5327
spec 4473 8 4474
spec 5328 241 5329
refl 5322
law 5331
subst 5325 5321 5250 5330 5332
+ 128 11
+ 8 129
= 5334 5335
spec 4473 0 4474
spec 5336 4950 5337
subst 5320 5322 5251 5333 5338
+ 241 16
+ 113 5340
+ 240 4357
+ 128 5342
= 5343 129
= 5342 0
+ 0 4922
+ 8 4924
= 5347 11
refl 5346
law 5349
subst 5348 4922 4950 5080 5350
spec 4241 8 5281
subst 5345 5346 5316 5351 5352
refl 5341
law 5354
subst 5344 5340 5316 5353 5355
+ 5313 0
+ 128 4239
= 5357 5358
+ 4922 0
= 5360 4470
all 5361
spec 26 113 302
spec 5362 241 5363
spec 5359 16 5364
subst 5315 5341 5317 5356 5365
subst 5315 5317 5251 5339 5366
+ 5249 11
+ 5313 21
= 5369 5357
refl 5368
law 5371
subst 5370 11 16 4724 5372
+ 0 21
= 5244 5374
refl 5241
law 5376
subst 5375 5229 5249 5272 5377
subst 5248 5368 5312 5373 5378
subst 5248 5312 5251 5367 5379
subst 5248 5251 5252 5311 5380
subst 5247 114 20 4941 5381
subst 5245 4922 128 4931 5382
mp 5242 5243 5383
intro 5384
mp 5240 302 5385
intro 5386
gen 5387
mp 117 302 5388
intro 5389
dne 5390
mp 5234 302 5391
intro 5392
gen 5393
mp 132 302 5394
intro 5395
dne 5396
intro 5397
intro 5398
gen 5399
gen 5400
gen 5401
gen 5402
mp 146 5228 5403
intro 5404
= 129 20
imp 5406 95
all 5407
imp 5408 95
= 4140 113
imp 5410 95
all 5411
imp 5412 95
= 5334 20
spec 5411 11 302
+ 241 21
= 5416 0
= 5416 16
= 0 128
+ 241 20
= 0 5420
refl 4458
law 5422
subst 5421 4458 113 302 5423
refl 113
law 5425
subst 5419 113 4458 5424 5426
+ 0 4953
+ 4458 0
+ 5420 8
= 0 5430
= 5430 0
+ 4953 0
+ 20 241
+ 5434 8
= 5435 0
+ 8 4072
spec 35 128 5261
+ 20 4922
= 5439 28
spec 4142 0 4143
refl 5335
law 5442
subst 5440 129 4072 5441 5443
+ 5434 0
+ 20 4140
= 5445 5446
spec 5292 128 5293
spec 5447 0 5448
subst 5436 5335 5437 5444 5449
subst 5436 5437 5428 5438 5450
= 5430 16
spec 4142 8 4143
refl 5429
law 5454
subst 5452 4458 4953 5453 5455
subst 5432 5433 5428 5451 5456
subst 5431 5429 5428 5457 5455
+ 128 16
+ 241 4357
= 5460 0
+ 8 5420
= 5462 11
refl 5304
law 5464
subst 5463 4458 4953 5453 5465
spec 4242 0 4243
spec 4472 8 5467
subst 5461 5304 5428 5466 5468
= 5416 4140
refl 5334
law 5471
subst 5470 11 16 4724 5472
subst 5417 5459 5428 5469 5473
subst 5417 5428 5429 5458 5474
subst 5418 4458 113 5427 5475
subst 5417 114 20 4941 5476
mp 5414 5415 5477
intro 5478
mp 5413 302 5479
intro 5480
gen 5481
mp 117 302 5482
intro 5483
dne 5484
mp 5409 302 5485
intro 5486
gen 5487
mp 117 302 5488
intro 5489
dne 5490
intro 5491
intro 5492
gen 5493
gen 5494
gen 5495
mp 127 5405 5496
intro 5497
= 2058 0
spec 107 1 302
= 1282 0
subst 5501 8 0 302 2060
mp 5499 5500 5502
intro 5503
intro 5504
gen 5505
gen 5506
mp 112 5498 5507
intro 5508
spec 101 0 302
mp 6 5510 4320
intro 5511
gen 5512
mp 104 5509 5513
intro 5514
spec 96 1 302
mp 3 5516 1421
intro 5517
gen 5518
mp 99 5515 5519
intro 5520
* 75 177
* 8 177
* 20 5523
= 5522 5524
imp 90 5525
all 5526
* 65 1
* 8 51
= 5528 5529
ind 90
* 75 1
= 5532 0
= 1 0
* 8 1
* 20 1
= 5536 76
= 0 5535
mul0 0
law 5539
refl 51
law 5541
subst 5538 51 1 5540 5542
refl 5535
law 5544
subst 5537 1 51 5543 5545
= 0 5536
mul0 8
law 5548
subst 5547 5535 1 5549 5545
subst 5534 5535 5529 5546 5550
mul0 65
law 5552
subst 5533 1 5529 5551 5553
mp 5530 5531 5554
* 232 9
= 5556 0
+ 88 75
* 232 8
+ 5559 232
= 5560 0
+ 89 75
* 113 75
+ 5563 232
= 5564 0
+ 65 8
* 20 5566
+ 75 20
* 113 5568
= 5569 3251
* 20 9
= 0 5571
mulS 8 0
law 5573
refl 5523
law 5575
subst 5572 5523 5566 5574 5576
refl 5567
law 5578
subst 5570 5566 5523 5577 5579
= 0 5569
+ 75 0
* 113 5582
+ 5563 3251
= 5583 5584
* 128 11
+ 3845 266
= 5586 5587
all 5588
spec 80 20 302
spec 5589 65 5590
spec 5585 8 5591
subst 5581 5567 5562 5592 5579
subst 5565 5567 5524 5580 5593
+ 0 232
= 5560 5595
refl 5558
law 5597
subst 5596 88 89 302 5598
subst 5561 5562 5524 5594 5599
mulS 75 0
law 5601
subst 5557 5558 5524 5600 5602
intro 5603
gen 5604
mp 5527 5555 5605
gen 5606
gen 5607
mp 93 5521 5608
intro 5609
= 3752 0
* 8 214
= 5612 0
+ 5038 70
+ 4913 4298
= 5615 0
+ 76 70
+ 149 4298
= 5618 3914
spec 71 8 1462
refl 5617
law 5621
subst 5619 70 65 5620 5622
+ 0 4298
= 5615 5624
spec 71 20 1462
refl 5614
law 5627
subst 5625 5038 76 5626 5628
subst 5616 5617 83 5623 5629
* 8 114
+ 4913 65
= 5631 5632
spec 80 0 302
spec 79 20 5634
spec 5633 8 5635
subst 5613 5614 83 5630 5636
* 214 0
* 0 214
= 5638 5639
spec 72 21 302
spec 5640 0 5641
subst 5611 3068 83 5637 5642
gen 5643
gen 5644
gen 5645
mp 87 5610 5646
intro 5647
* 20 4693
* 20 177
+ 75 5650
= 5649 5651
imp 78 5652
all 5653
* 8 2
+ 65 5535
= 5655 5656
ind 78
* 20 2058
= 5659 0
= 75 0
+ 65 1
+ 75 1
= 5663 5582
refl 5662
law 5665
subst 5664 1 5535 5550 5666
= 0 5663
add0 65
law 5669
subst 5668 5662 65 5670 5666
subst 5661 5662 5656 5667 5671
= 5659 76
refl 5655
law 5674
subst 5673 2 0 1421 5675
subst 5660 65 5656 5672 5676
mp 5657 5658 5677
* 113 4707
= 5679 0
* 20 12
s 21
* 113 5682
= 5683 0
+ 74 20
* 113 21
+ 5686 113
= 5687 0
+ 77 20
+ 232 149
+ 5690 113
= 5691 0
+ 76 20
+ 75 5693
+ 149 113
+ 232 5695
= 5696 3816
* 113 9
= 0 5698
mulS 20 0
law 5700
refl 5650
law 5702
subst 5699 5650 5693 5701 5703
refl 5694
law 5705
subst 5697 5693 5650 5704 5706
+ 5690 0
+ 232 3914
= 5708 5709
+ 4296 8
+ 5711 0
+ 4296 11
= 5712 5713
all 5714
spec 26 75 302
spec 5715 76 5716
spec 5710 20 5717
subst 5692 5694 5651 5707 5718
= 5687 4363
refl 5685
law 5721
subst 5720 74 77 302 5722
subst 5688 5689 5651 5719 5723
mulS 20 11
law 5725
subst 5684 5685 5651 5724 5726
= 5679 3251
addS 8 0
law 5729
refl 5649
law 5731
subst 5728 4693 12 5730 5732
subst 5680 5681 5651 5727 5733
intro 5734
gen 5735
mp 5654 5678 5736
gen 5737
gen 5738
mp 81 5648 5739
intro 5740
* 177 8
= 5523 5742
imp 71 5743
all 5744
= 51 54
ind 71
= 5535 0
= 0 415
refl 54
law 5750
subst 5749 54 1 1307 5751
subst 5748 1 54 5752 5540
mp 5746 5747 5753
= 5571 0
= 5568 0
+ 70 8
* 9 20
= 0 5758
spec 68 0 302
spec 67 8 5760
refl 5742
law 5762
subst 5759 5742 5757 5761 5763
= 5568 45
refl 5566
law 5766
subst 5765 65 70 302 5767
subst 5756 5757 5742 5764 5768
subst 5755 5566 5742 5769 5574
intro 5770
gen 5771
mp 5745 5754 5772
gen 5773
mp 73 5741 5774
intro 5775
* 9 177
+ 5523 177
= 5777 5778
imp 67 5779
all 5780
* 177 1
+ 51 1
= 5782 5783
ind 67
* 9 1
= 5786 0
+ 5535 1
= 0 5788
add0 51
law 5790
refl 5783
law 5792
subst 5789 5783 51 5791 5793
subst 5534 51 5783 5794 5543
mul0 177
law 5796
subst 5787 1 5783 5795 5797
mp 5784 5785 5798
* 160 9
= 5800 0
+ 64 9
* 160 8
+ 5803 160
= 5804 0
+ 66 9
+ 75 8
+ 5807 160
= 5808 0
+ 66 8
s 5810
+ 5807 20
s 5812
= 5813 0
+ 5566 0
s 5815
+ 5568 8
s 5817
= 5818 0
+ 5566 177
+ 5568 9
= 5821 4695
refl 5820
law 5823
subst 5822 5566 5523 5577 5824
= 0 5821
addS 5566 0
law 5827
subst 5826 5820 5816 5828 5824
subst 5819 5820 5778 5825 5829
= 5813 177
+ 5807 0
+ 5582 8
= 5832 5833
+ 232 8
+ 5835 0
+ 3816 8
= 5836 5837
all 5838
spec 32 65 302
spec 5839 0 5840
spec 5834 8 5841
refl 5811
law 5843
subst 5831 5810 5815 5842 5844
subst 5814 5816 5778 5830 5845
addS 66 8
law 5847
subst 5809 5811 5778 5846 5848
= 5804 4699
refl 5802
law 5851
subst 5850 64 66 302 5852
subst 5805 5806 5778 5849 5853
mulS 9 0
law 5855
subst 5801 5802 5778 5854 5856
intro 5857
gen 5858
mp 5781 5799 5859
gen 5860
mp 69 5776 5861
intro 5862
* 57 177
= 5864 177
imp 62 5865
all 5866
* 57 1
= 5868 1
ind 62
mul0 57
law 5871
mp 5869 5870 5872
* 57 9
= 5874 0
+ 61 57
+ 1416 57
= 5877 0
s 1223
+ 1416 1
s 5880
= 5881 0
s 61
s 1416
= 5884 177
refl 5883
law 5886
subst 5885 61 0 302 5887
= 5881 177
add0 61
law 5890
refl 5879
law 5892
subst 5889 1223 61 5891 5893
subst 5882 5883 177 5888 5894
addS 61 1
law 5896
subst 5878 5879 177 5895 5897
mulS 57 0
law 5899
subst 5875 5876 177 5898 5900
intro 5901
gen 5902
mp 5867 5873 5903
mp 63 5863 5904
intro 5905
* 8 57
= 5907 0
+ 51 0
+ 5535 8
= 5910 0
= 5910 16
refl 5909
law 5913
subst 5912 51 1 5540 5914
subst 5911 5 0 4320 5915
mulS 0 1
law 5917
subst 5908 5909 0 5916 5918
gen 5919
mp 60 5906 5920
intro 5921
* 1 177
= 5923 1
imp 55 5924
all 5925
* 1 1
= 5927 1
ind 55
mul0 1
law 5930
mp 5928 5929 5931
* 1 9
= 5933 0
+ 415 1
= 5935 0
add0 54
law 5937
subst 5936 54 1 302 5938
mulS 1 0
law 5940
subst 5934 816 1 5939 5941
intro 5942
gen 5943
mp 5926 5932 5944
mp 56 5922 5945
intro 5946
gen 5540
mp 53 5947 5948
intro 5949
= 114 28
= 113 20
imp 5951 5952
= 129 11
imp 5954 3053
all 5955
spec 43 20 302
spec 5956 8 5957
spec 5953 0 5958
= 136 0
= 4808 0
spec 17 8 4335
subst 5961 16 11 5962 302
subst 5960 45 11 5963 4851
mp 39 5959 5964
intro 5965
gen 5966
gen 5967
gen 5968
mp 50 5950 5969
intro 5970
+ 20 177
= 5972 4693
imp 5973 40
imp 41 5974
all 5975
= 2058 2
imp 5977 105
ind 41
subst 5501 2 0 1421 302
subst 213 2058 0 5980 4714
intro 5981
mp 5978 5979 5982
= 4803 12
inj 28 11
law 5985
+ 113 9
= 5987 0
subst 5988 4693 12 5730 302
= 0 5987
addS 20 0
law 5991
refl 5972
law 5993
subst 5990 5972 4803 5992 5994
subst 4806 5972 12 5989 5995
mp 5984 5986 5996
mp 39 302 5997
intro 5998
intro 5999
gen 6000
mp 5976 5983 6001
gen 6002
gen 6003
mp 44 5971 6004
intro 6005
+ 113 21
= 6007 0
+ 214 8
= 6009 0
+ 4357 0
+ 4358 0
+ 20 114
= 6012 6013
spec 5292 20 5293
spec 6014 0 6015
= 6009 16
spec 4819 8 4820
refl 22
law 6019
subst 6017 21 4357 6018 6020
subst 6010 6011 34 6016 6021
= 0 6009
+ 214 0
+ 113 28
= 6024 6025
= 5429 5334
all 6027
spec 26 20 302
spec 6028 8 6029
spec 6026 0 6030
subst 6023 22 23 6031 6020
subst 6008 22 34 6022 6032
gen 6033
gen 6034
gen 6035
mp 38 6006 6036
intro 6037
+ 20 16
+ 136 20
= 0 6040
spec 6028 0 6029
spec 5291 8 6042
refl 29
law 6044
subst 6041 29 6039 6043 6045
= 6007 114
refl 23
law 6048
subst 6047 11 16 4724 6049
subst 6008 6039 29 6046 6050
subst 6010 23 29 6051 6031
gen 6052
gen 6053
gen 6054
mp 33 6038 6055
intro 6056
+ 21 177
+ 20 4693
= 6058 6059
imp 24 6060
all 6061
+ 11 1
+ 8 2
= 6063 6064
ind 24
+ 21 1
= 6067 0
= 21 28
= 0 2058
refl 2
law 6071
subst 6070 2 0 1421 6072
refl 11
law 6074
subst 6069 0 2 6073 6075
add0 11
law 6077
subst 6068 11 6064 6076 6078
mp 6065 6066 6079
+ 214 9
= 6081 0
s 22
s 6009
= 6084 0
s 23
s 6007
= 6087 0
+ 20 12
+ 113 5682
= 6090 114
= 0 4707
subst 6092 4693 12 5730 4772
refl 6089
law 6094
subst 6091 12 4693 6093 6095
= 0 6090
addS 20 11
law 6098
subst 6097 6089 6086 6099 6095
subst 6088 6089 6059 6096 6100
= 6084 177
refl 6083
law 6103
subst 6102 22 23 302 6104
subst 6085 6086 6059 6101 6105
addS 21 0
law 6107
subst 6082 6083 6059 6106 6108
intro 6109
gen 6110
mp 6062 6080 6111
gen 6112
gen 6113
mp 27 6057 6114
intro 6115
+ 177 8
= 4693 6117
imp 17 6118
all 6119
= 2 5
ind 17
= 0 2052
refl 5
law 6124
subst 6123 5 0 4320 6125
subst 5499 0 5 6126 1421
mp 6121 6122 6127
= 5682 0
s 16
+ 9 20
= 0 6131
spec 14 0 302
spec 13 8 6133
refl 6117
law 6135
subst 6132 6117 6130 6134 6136
= 5682 177
refl 12
law 6139
subst 6138 11 16 302 6140
subst 6129 6130 6117 6137 6141
subst 4708 12 6117 6142 5730
intro 6143
gen 6144
mp 6120 6128 6145
gen 6146
mp 19 6116 6147
intro 6148
+ 9 177
s 4693
= 6150 6151
imp 13 6152
all 6153
+ 177 1
= 6155 4340
ind 13
+ 9 1
= 6158 0
subst 4657 0 2 6073 4682
add0 177
law 6161
subst 6159 177 4340 6160 6162
mp 6156 6157 6163
+ 160 9
= 6165 0
s 10
s 4709
= 6168 0
s 12
s 5682
= 6171 177
refl 6170
law 6173
subst 6172 12 4693 6093 6174
= 6168 177
refl 6167
law 6177
subst 6176 10 12 302 6178
subst 6169 6170 6151 6175 6179
addS 9 0
law 6181
subst 6166 6167 6151 6180 6182
intro 6183
gen 6184
mp 6154 6164 6185
gen 6186
mp 15 6149 6187
intro 6188
+ 1 177
= 6190 177
imp 6 6191
all 6192
ind 6
mp 766 6194 1427
+ 1 9
= 6196 0
s 5
s 2052
= 6199 177
refl 6198
law 6201
subst 6200 5 0 302 6202
addS 1 0
law 6204
subst 6197 6198 177 6203 6205
intro 6206
gen 6207
mp 6193 6195 6208
mp 7 6189 6209
intro 6210
gen 1421
mp 4 6211 6212"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n3) = (n1 + n2)) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n3) = (n1 + n2))) → ((∃ n3 : Nat, ((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → (∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))))))) :=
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
