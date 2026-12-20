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
s 2
s 7
s 8
s 9
s 10
s 11
s 12
v n2
* 13 14
+ 15 7
= 6 16
bot
imp 17 18
all 19
imp 20 18
* 7 3
+ 22 5
s 13
s 24
s 25
s 26
s 27
s 28
s 29
* 30 14
+ 31 13
= 23 32
imp 33 18
all 34
imp 35 18
imp 21 36
all 37
all 38"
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
v n5
* 240 128
= 241 20
* 240 113
= 243 8
* 128 0
+ 245 113
* 240 246
+ 76 8
= 247 248
imp 244 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
v n6
+ 258 240
= 259 20
+ 128 113
= 261 8
* 258 0
+ 263 128
* 240 0
+ 265 113
+ 264 266
= 267 248
imp 262 268
imp 260 269
all 270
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
s 285
s 286
s 287
s 288
s 289
s 290
s 291
* 292 20
+ 293 285
s 294
+ 295 0
* 279 8
= 296 297
imp 298 95
all 299
imp 300 95
imp 301 95
* 292 113
+ 303 285
s 304
+ 305 0
= 306 8
imp 307 95
all 308
imp 309 95
imp 310 95
= 11 304
imp 312 95
all 313
imp 314 95
imp 311 315
* 279 0
* 292 8
+ 318 285
hyp
spec 210 319 320
spec 316 317 321
* 285 20
+ 323 279
* 324 279
* 297 278
+ 325 326
s 327
+ 328 0
= 329 327
imp 330 95
all 331
imp 332 95
* 285 8
+ 334 279
* 335 279
* 317 278
+ 336 337
spec 173 338 320
* 278 8
* 340 279
* 295 278
+ 341 342
+ 343 0
= 344 327
imp 345 95
all 346
imp 347 95
= 329 343
imp 349 95
all 350
imp 351 95
* 285 113
+ 353 279
* 354 279
* 279 20
* 356 278
+ 355 357
s 358
+ 359 0
* 278 20
* 361 279
* 305 278
+ 362 363
= 360 364
imp 365 95
all 366
imp 367 95
+ 364 0
= 369 8
imp 370 95
all 371
imp 372 95
= 360 8
imp 374 95
all 375
imp 376 95
imp 373 377
imp 368 378
* 285 128
+ 380 279
* 381 279
* 279 113
* 383 278
+ 382 384
s 385
+ 386 0
= 387 20
imp 388 95
all 389
imp 390 95
= 387 8
imp 392 95
all 393
imp 394 95
imp 109 395
imp 391 396
all 397
* 278 0
* 399 279
s 319
* 401 278
+ 400 402
s 338
spec 126 404 320
spec 398 403 405
spec 379 338 406
* 281 8
+ 286 408
+ 404 409
= 410 403
spec 350 409 320
* 281 20
+ 286 413
+ 328 414
= 415 0
* 282 0
s 292
s 418
s 419
s 420
s 421
s 422
s 423
s 424
s 425
s 426
s 427
s 428
s 429
s 430
s 431
s 432
* 433 8
+ 434 421
+ 417 435
= 0 343
= 343 0
* 1 8
+ 439 1
+ 417 440
+ 54 435
+ 441 442
+ 440 435
= 444 435
+ 282 1
= 446 282
+ 225 1
* 433 20
+ 449 421
+ 448 450
= 451 450
+ 417 448
+ 54 450
+ 453 454
+ 417 450
= 455 456
imp 452 457
imp 447 458
* 1 113
+ 460 1
* 433 113
+ 462 421
+ 461 463
= 464 8
+ 417 461
+ 54 463
+ 466 467
+ 417 8
= 468 469
imp 465 470
imp 447 471
all 472
= 446 20
* 1 128
+ 475 1
* 433 128
+ 477 421
+ 476 478
= 479 8
+ 417 476
+ 54 478
+ 481 482
= 483 248
imp 480 484
imp 474 485
all 486
all 487
* 1 240
+ 489 1
+ 490 113
= 491 8
+ 417 490
+ 54 113
+ 493 494
= 495 248
imp 492 496
imp 474 497
all 498
all 499
all 500
+ 417 128
+ 502 494
= 503 248
imp 262 504
imp 474 505
all 506
all 507
all 508
all 509
+ 282 240
= 511 20
+ 502 266
= 513 248
imp 262 514
imp 512 515
all 516
all 517
all 518
all 519
all 520
spec 276 282 320
spec 521 1 522
spec 510 440 523
spec 501 435 524
spec 488 282 525
spec 473 435 526
spec 459 0 527
spec 3 282 320
mp 447 528 529
+ 1 421
= 531 421
+ 1 433
= 533 433
+ 54 1
* 433 0
+ 536 421
+ 535 537
= 538 537
imp 532 539
imp 534 540
= 531 8
+ 536 8
= 538 543
imp 542 544
imp 534 545
all 546
= 533 20
= 538 248
imp 542 549
imp 548 550
all 551
all 552
+ 1 113
= 554 8
+ 536 113
+ 535 556
= 557 248
imp 555 558
imp 548 559
all 560
all 561
all 562
+ 54 128
+ 564 556
= 565 248
imp 262 566
imp 548 567
all 568
all 569
all 570
all 571
+ 1 240
= 573 20
+ 564 266
= 575 248
imp 262 576
imp 574 577
all 578
all 579
all 580
all 581
all 582
spec 276 1 320
spec 583 433 584
spec 572 1 585
spec 563 421 586
spec 553 433 587
spec 547 421 588
spec 541 8 589
spec 6 433 320
mp 534 590 591
spec 6 421 320
mp 532 592 593
mp 445 530 594
= 402 442
= 400 441
* 282 8
+ 598 448
= 341 599
= 342 0
+ 599 0
= 343 602
imp 601 603
imp 600 604
= 362 8
= 363 0
= 364 11
imp 607 608
imp 606 609
all 610
* 278 113
* 612 279
= 613 8
+ 613 20
= 615 11
imp 213 616
imp 614 617
all 618
all 619
spec 220 400 320
spec 620 402 621
spec 611 441 622
spec 605 442 623
= 341 0
* 279 399
* 279 340
= 627 0
+ 399 440
* 279 629
* 279 440
= 631 440
* 279 278
= 633 282
* 279 448
= 635 448
+ 399 448
* 279 637
= 638 453
imp 636 639
imp 634 640
* 279 461
= 642 8
+ 399 461
* 279 644
= 645 469
imp 643 646
imp 634 647
all 648
= 633 20
* 279 476
= 651 8
+ 399 476
* 279 653
= 654 248
imp 652 655
imp 650 656
all 657
all 658
= 383 8
+ 399 113
* 279 661
= 662 248
imp 660 663
imp 650 664
all 665
all 666
all 667
* 279 128
= 669 20
* 279 246
= 671 248
imp 660 672
imp 670 673
all 674
all 675
all 676
all 677
spec 256 279 320
spec 678 278 679
spec 668 440 680
spec 659 282 681
spec 649 440 682
spec 641 0 683
= 633 0
* 279 57
+ 686 279
= 687 0
+ 279 279
= 689 0
+ 279 278
s 691
= 692 177
= 691 0
+ 279 57
s 695
= 696 177
= 695 0
+ 279 1
s 699
= 700 177
spec 3 279 320
refl 700
law 703
subst 701 699 279 702 704
addS 279 1
law 706
subst 698 700 280 705 707
refl 696
law 709
subst 697 695 280 708 710
addS 279 57
law 712
subst 694 696 281 711 713
refl 692
law 715
subst 693 691 281 714 716
addS 279 278
law 718
subst 690 692 282 717 719
= 279 279
= 686 279
= 279 0
+ 279 0
= 687 724
imp 723 725
imp 722 726
= 686 8
= 687 11
imp 723 729
imp 728 730
all 731
+ 686 20
= 733 11
imp 213 734
imp 728 735
all 736
all 737
spec 220 686 320
spec 738 279 739
spec 732 279 740
spec 727 279 741
spec 59 279 320
mp 722 742 743
refl 279
law 745
mp 721 744 746
subst 688 689 282 720 747
mulS 279 57
law 749
subst 685 687 282 748 750
mp 634 684 751
* 279 1
= 753 1
* 279 535
= 755 535
imp 754 756
imp 754 757
= 753 8
+ 54 8
= 755 760
imp 759 761
imp 754 762
all 763
= 753 20
= 755 248
imp 759 766
imp 765 767
all 768
all 769
* 279 494
= 771 248
imp 660 772
imp 765 773
all 774
all 775
all 776
spec 678 1 679
spec 777 1 778
spec 770 1 779
spec 764 1 780
spec 758 8 781
spec 52 279 320
mp 754 782 783
mp 754 784 783
mp 632 752 785
= 399 629
= 340 0
= 627 317
imp 788 789
imp 721 790
= 279 8
= 361 0
* 279 361
= 794 65
imp 793 795
imp 792 796
all 797
= 356 65
imp 213 799
imp 792 800
all 801
all 802
spec 238 279 320
spec 803 399 804
spec 798 279 805
spec 791 629 806
mp 721 807 746
+ 61 440
* 278 809
* 278 440
= 811 440
* 278 57
= 813 278
* 278 448
= 815 448
+ 61 448
* 278 817
= 818 637
imp 816 819
imp 814 820
* 278 461
= 822 8
+ 61 461
* 278 824
+ 399 8
= 825 826
imp 823 827
imp 814 828
all 829
= 813 20
* 278 476
= 832 8
+ 61 476
* 278 834
= 835 248
imp 833 836
imp 831 837
all 838
all 839
= 612 8
+ 61 113
* 278 842
= 843 248
imp 841 844
imp 831 845
all 846
all 847
all 848
* 278 128
= 850 20
* 278 246
= 852 248
imp 841 853
imp 851 854
all 855
all 856
all 857
all 858
spec 256 278 320
spec 859 57 860
spec 849 440 861
spec 840 278 862
spec 830 440 863
spec 821 0 864
spec 59 278 320
mp 814 865 866
* 278 1
= 868 1
* 278 535
= 870 535
imp 869 871
imp 869 872
= 868 8
= 870 760
imp 874 875
imp 869 876
all 877
= 868 20
= 870 248
imp 874 880
imp 879 881
all 882
all 883
* 278 494
= 885 248
imp 841 886
imp 879 887
all 888
all 889
all 890
spec 859 1 860
spec 891 1 892
spec 884 1 893
spec 878 1 894
spec 873 8 895
spec 52 278 320
mp 869 896 897
mp 869 898 897
mp 812 867 899
= 0 809
= 278 278
= 340 399
imp 105 903
imp 902 904
= 278 8
= 361 65
imp 213 907
imp 906 908
all 909
all 910
spec 238 278 320
spec 911 0 912
spec 910 278 913
spec 905 809 914
refl 278
law 916
mp 902 915 917
* 57 8
+ 919 448
= 0 920
= 920 0
add0 0
law 923
+ 0 440
+ 8 448
= 926 11
= 448 0
+ 1 1
add0 1
law 930
= 448 2
spec 55 8 320
refl 440
law 934
subst 932 439 1 933 935
subst 928 929 1 931 936
refl 925
law 938
subst 927 440 1 937 939
+ 0 448
= 920 941
spec 62 0 320
refl 809
law 944
subst 942 61 0 943 945
subst 922 925 2 940 946
subst 922 2 0 924 947
subst 921 809 0 948 945
mp 901 918 949
subst 788 810 629 900 950
mp 787 808 951
subst 628 630 441 786 952
* 340 0
* 0 340
= 954 955
spec 72 399 320
spec 956 279 957
subst 625 626 441 953 958
mp 597 624 959
* 278 401
* 278 295
= 962 0
+ 318 286
+ 54 964
* 278 965
* 278 964
= 967 435
+ 293 286
* 278 969
= 970 450
+ 54 969
* 278 972
= 973 454
imp 971 974
imp 869 975
+ 303 286
* 278 977
= 978 8
+ 54 977
* 278 980
= 981 760
imp 979 982
imp 869 983
all 984
* 292 128
+ 986 286
* 278 987
= 988 8
+ 54 987
* 278 990
= 991 248
imp 989 992
imp 879 993
all 994
all 995
spec 891 964 892
spec 996 1 997
spec 985 435 998
spec 976 0 999
mp 869 1000 897
* 278 286
= 1002 421
* 278 292
= 1004 433
* 292 0
+ 1006 286
* 278 1007
= 1008 537
imp 1003 1009
imp 1005 1010
= 1002 8
= 1008 543
imp 1012 1013
imp 1005 1014
all 1015
= 1004 20
= 1008 248
imp 1012 1018
imp 1017 1019
all 1020
all 1021
+ 1006 113
* 278 1023
= 1024 248
imp 841 1025
imp 1017 1026
all 1027
all 1028
all 1029
spec 859 292 860
spec 1030 286 1031
spec 1022 433 1032
spec 1016 421 1033
spec 1011 8 1034
= 1004 0
* 292 278
= 1037 0
* 292 57
+ 1039 292
= 1040 0
+ 292 292
= 1042 0
+ 292 291
s 1044
= 1045 177
= 1044 0
+ 292 290
s 1048
= 1049 177
= 1048 0
+ 292 289
s 1052
= 1053 177
= 1052 0
+ 292 288
s 1056
= 1057 177
= 1056 0
+ 292 287
s 1060
= 1061 177
= 1060 0
+ 292 286
s 1064
= 1065 177
= 1064 0
+ 292 285
s 1068
= 1069 177
= 1068 0
+ 292 284
s 1072
= 1073 177
= 1072 0
+ 292 283
s 1076
= 1077 177
= 1076 0
+ 292 282
s 1080
= 1081 177
= 1080 0
+ 292 281
s 1084
= 1085 177
= 1084 0
+ 292 280
s 1088
= 1089 177
= 1088 0
+ 292 279
s 1092
= 1093 177
= 1092 0
+ 292 278
s 1096
= 1097 177
= 1096 0
+ 292 57
s 1100
= 1101 177
= 1100 0
+ 292 1
s 1104
= 1105 177
spec 3 292 320
refl 1105
law 1108
subst 1106 1104 292 1107 1109
addS 292 1
law 1111
subst 1103 1105 418 1110 1112
refl 1101
law 1114
subst 1102 1100 418 1113 1115
addS 292 57
law 1117
subst 1099 1101 419 1116 1118
refl 1097
law 1120
subst 1098 1096 419 1119 1121
addS 292 278
law 1123
subst 1095 1097 420 1122 1124
refl 1093
law 1126
subst 1094 1092 420 1125 1127
addS 292 279
law 1129
subst 1091 1093 421 1128 1130
refl 1089
law 1132
subst 1090 1088 421 1131 1133
addS 292 280
law 1135
subst 1087 1089 422 1134 1136
refl 1085
law 1138
subst 1086 1084 422 1137 1139
addS 292 281
law 1141
subst 1083 1085 423 1140 1142
refl 1081
law 1144
subst 1082 1080 423 1143 1145
addS 292 282
law 1147
subst 1079 1081 424 1146 1148
refl 1077
law 1150
subst 1078 1076 424 1149 1151
addS 292 283
law 1153
subst 1075 1077 425 1152 1154
refl 1073
law 1156
subst 1074 1072 425 1155 1157
addS 292 284
law 1159
subst 1071 1073 426 1158 1160
refl 1069
law 1162
subst 1070 1068 426 1161 1163
addS 292 285
law 1165
subst 1067 1069 427 1164 1166
refl 1065
law 1168
subst 1066 1064 427 1167 1169
addS 292 286
law 1171
subst 1063 1065 428 1170 1172
refl 1061
law 1174
subst 1062 1060 428 1173 1175
addS 292 287
law 1177
subst 1059 1061 429 1176 1178
refl 1057
law 1180
subst 1058 1056 429 1179 1181
addS 292 288
law 1183
subst 1055 1057 430 1182 1184
refl 1053
law 1186
subst 1054 1052 430 1185 1187
addS 292 289
law 1189
subst 1051 1053 431 1188 1190
refl 1049
law 1192
subst 1050 1048 431 1191 1193
addS 292 290
law 1195
subst 1047 1049 432 1194 1196
refl 1045
law 1198
subst 1046 1044 432 1197 1199
addS 292 291
law 1201
subst 1043 1045 433 1200 1202
= 292 292
= 1039 292
= 292 0
+ 292 0
= 1040 1207
imp 1206 1208
imp 1205 1209
= 1039 8
= 1040 11
imp 1206 1212
imp 1211 1213
all 1214
+ 1039 20
= 1216 11
imp 213 1217
imp 1211 1218
all 1219
all 1220
spec 220 1039 320
spec 1221 292 1222
spec 1215 292 1223
spec 1210 292 1224
spec 59 292 320
mp 1205 1225 1226
refl 292
law 1228
mp 1204 1227 1229
subst 1041 1042 433 1203 1230
mulS 292 57
law 1232
subst 1038 1040 433 1231 1233
* 0 278
= 399 1235
spec 72 278 320
spec 1236 292 1237
subst 1036 1037 433 1234 1238
mp 1005 1035 1239
= 1002 0
* 286 278
= 1242 0
* 286 57
+ 1244 286
= 1245 0
+ 286 286
= 1247 0
+ 286 285
s 1249
= 1250 177
= 1249 0
+ 286 284
s 1253
= 1254 177
= 1253 0
+ 286 283
s 1257
= 1258 177
= 1257 0
+ 286 282
s 1261
= 1262 177
= 1261 0
+ 286 281
s 1265
= 1266 177
= 1265 0
+ 286 280
s 1269
= 1270 177
= 1269 0
+ 286 279
s 1273
= 1274 177
= 1273 0
+ 286 278
s 1277
= 1278 177
= 1277 0
+ 286 57
s 1281
= 1282 177
= 1281 0
+ 286 1
s 1285
= 1286 177
spec 3 286 320
refl 1286
law 1289
subst 1287 1285 286 1288 1290
addS 286 1
law 1292
subst 1284 1286 287 1291 1293
refl 1282
law 1295
subst 1283 1281 287 1294 1296
addS 286 57
law 1298
subst 1280 1282 288 1297 1299
refl 1278
law 1301
subst 1279 1277 288 1300 1302
addS 286 278
law 1304
subst 1276 1278 289 1303 1305
refl 1274
law 1307
subst 1275 1273 289 1306 1308
addS 286 279
law 1310
subst 1272 1274 290 1309 1311
refl 1270
law 1313
subst 1271 1269 290 1312 1314
addS 286 280
law 1316
subst 1268 1270 291 1315 1317
refl 1266
law 1319
subst 1267 1265 291 1318 1320
addS 286 281
law 1322
subst 1264 1266 292 1321 1323
refl 1262
law 1325
subst 1263 1261 292 1324 1326
addS 286 282
law 1328
subst 1260 1262 418 1327 1329
refl 1258
law 1331
subst 1259 1257 418 1330 1332
addS 286 283
law 1334
subst 1256 1258 419 1333 1335
refl 1254
law 1337
subst 1255 1253 419 1336 1338
addS 286 284
law 1340
subst 1252 1254 420 1339 1341
refl 1250
law 1343
subst 1251 1249 420 1342 1344
addS 286 285
law 1346
subst 1248 1250 421 1345 1347
= 286 286
= 1244 286
= 286 0
+ 286 0
= 1245 1352
imp 1351 1353
imp 1350 1354
= 1244 8
= 1245 11
imp 1351 1357
imp 1356 1358
all 1359
+ 1244 20
= 1361 11
imp 213 1362
imp 1356 1363
all 1364
all 1365
spec 220 1244 320
spec 1366 286 1367
spec 1360 286 1368
spec 1355 286 1369
spec 59 286 320
mp 1350 1370 1371
refl 286
law 1373
mp 1349 1372 1374
subst 1246 1247 421 1348 1375
mulS 286 57
law 1377
subst 1243 1245 421 1376 1378
spec 1236 286 1237
subst 1241 1242 421 1379 1380
mp 1003 1240 1381
mp 968 1001 1382
= 401 965
= 295 0
= 962 399
imp 1385 1386
imp 902 1387
= 305 0
* 278 305
= 1390 65
imp 1389 1391
imp 906 1392
all 1393
spec 911 401 912
spec 1394 278 1395
spec 1388 965 1396
mp 902 1397 917
+ 57 319
+ 57 294
= 1400 0
+ 439 57
+ 54 1402
+ 54 319
+ 1403 1404
+ 1402 319
= 1406 964
= 929 1
+ 225 57
+ 1409 294
= 1410 969
+ 54 1409
+ 54 294
+ 1412 1413
= 1414 972
imp 1411 1415
imp 1408 1416
+ 460 57
+ 1418 304
= 1419 8
+ 54 1418
+ 54 304
+ 1421 1422
= 1423 760
imp 1420 1424
imp 1408 1425
all 1426
= 929 20
+ 475 57
+ 986 285
+ 1429 1430
= 1431 8
+ 54 1429
+ 54 1430
+ 1433 1434
= 1435 248
imp 1432 1436
imp 1428 1437
all 1438
all 1439
+ 489 57
+ 1441 113
= 1442 8
+ 54 1441
+ 1444 494
= 1445 248
imp 1443 1446
imp 1428 1447
all 1448
all 1449
all 1450
+ 564 494
= 1452 248
imp 262 1453
imp 1428 1454
all 1455
all 1456
all 1457
all 1458
spec 583 1 584
spec 1459 1402 1460
spec 1451 319 1461
spec 1440 1 1462
spec 1427 964 1463
spec 1417 0 1464
spec 3 1 320
mp 1408 1465 1466
+ 57 285
= 1468 286
+ 1 292
= 1470 292
+ 54 57
+ 1006 285
+ 1472 1473
= 1474 1007
imp 1469 1475
imp 1471 1476
= 1468 8
+ 1006 8
= 1474 1479
imp 1478 1480
imp 1471 1481
all 1482
= 1470 20
= 1474 248
imp 1478 1485
imp 1484 1486
all 1487
all 1488
+ 57 113
= 1490 8
+ 1472 1023
= 1492 248
imp 1491 1493
imp 1484 1494
all 1495
all 1496
all 1497
+ 564 1023
= 1499 248
imp 262 1500
imp 1484 1501
all 1502
all 1503
all 1504
all 1505
spec 583 292 584
spec 1506 57 1507
spec 1498 285 1508
spec 1489 292 1509
spec 1483 286 1510
spec 1477 8 1511
spec 6 292 320
mp 1471 1512 1513
= 1468 0
+ 285 57
= 1516 0
+ 285 1
s 1518
= 1519 177
spec 3 285 320
refl 1519
law 1522
subst 1520 1518 285 1521 1523
addS 285 1
law 1525
subst 1517 1519 286 1524 1526
+ 0 57
= 222 1528
spec 18 57 320
spec 1529 285 1530
subst 1515 1516 286 1527 1531
mp 1469 1514 1532
mp 1407 1467 1533
= 319 1404
= 57 1403
+ 439 1409
= 57 1537
= 294 0
+ 1537 0
= 1400 1540
imp 1539 1541
imp 1538 1542
= 57 8
= 304 0
+ 57 304
= 1546 11
imp 1545 1547
imp 1544 1548
all 1549
+ 57 20
= 1551 11
imp 213 1552
imp 1544 1553
all 1554
all 1555
spec 220 57 320
spec 1556 319 1557
spec 1550 1403 1558
spec 1543 1404 1559
= 57 1402
= 57 0
+ 439 0
= 57 1563
imp 1562 1564
spec 230 0 320
spec 229 57 1566
spec 1565 1402 1567
= 57 57
= 57 226
imp 1562 1570
+ 460 0
= 8 1572
imp 105 1573
all 1574
spec 230 8 320
spec 1575 57 1576
spec 1571 57 1577
refl 57
law 1579
mp 1569 1578 1580
mp 1561 1568 1581
mp 1536 1560 1582
+ 318 1
+ 54 1584
+ 439 285
+ 54 1586
+ 1585 1587
+ 1584 1586
= 1589 319
+ 293 1
+ 225 285
+ 1591 1592
= 1593 294
+ 54 1591
+ 54 1592
+ 1595 1596
= 1597 1413
imp 1594 1598
imp 1408 1599
+ 303 1
+ 460 285
+ 1601 1602
= 1603 8
+ 54 1601
+ 54 1602
+ 1605 1606
= 1607 760
imp 1604 1608
imp 1408 1609
all 1610
+ 986 1
+ 475 285
+ 1612 1613
= 1614 8
+ 54 1612
+ 54 1613
+ 1616 1617
= 1618 248
imp 1615 1619
imp 1428 1620
all 1621
all 1622
* 292 240
+ 1624 1
+ 1625 113
= 1626 8
+ 54 1625
+ 1628 494
= 1629 248
imp 1627 1630
imp 1428 1631
all 1632
all 1633
all 1634
spec 1459 1584 1460
spec 1635 1586 1636
spec 1623 1 1637
spec 1611 319 1638
spec 1600 0 1639
mp 1408 1640 1466
+ 1 285
= 1642 285
= 1104 292
+ 1006 1
+ 54 285
+ 1645 1646
= 1647 1473
imp 1643 1648
imp 1644 1649
= 1642 8
= 1647 1479
imp 1651 1652
imp 1644 1653
all 1654
= 1104 20
= 1647 248
imp 1651 1657
imp 1656 1658
all 1659
all 1660
+ 1645 494
= 1662 248
imp 555 1663
imp 1656 1664
all 1665
all 1666
all 1667
+ 1006 128
+ 1669 494
= 1670 248
imp 262 1671
imp 1656 1672
all 1673
all 1674
all 1675
all 1676
+ 292 240
= 1678 20
+ 1669 266
= 1680 248
imp 262 1681
imp 1679 1682
all 1683
all 1684
all 1685
all 1686
all 1687
spec 276 292 320
spec 1688 1 1689
spec 1677 1 1690
spec 1668 285 1691
spec 1661 292 1692
spec 1655 285 1693
spec 1650 8 1694
mp 1644 1695 1107
spec 6 285 320
mp 1643 1696 1697
mp 1590 1641 1698
= 285 1587
= 318 1585
+ 439 1591
= 293 1702
= 285 0
+ 1702 0
= 294 1705
imp 1704 1706
imp 1703 1707
= 303 8
= 304 11
imp 1704 1710
imp 1709 1711
all 1712
= 986 8
+ 986 20
= 1715 11
imp 213 1716
imp 1714 1717
all 1718
all 1719
spec 220 318 320
spec 1720 285 1721
spec 1713 1585 1722
spec 1708 1587 1723
= 293 0
+ 919 1
+ 54 1726
* 292 1727
* 292 1726
= 1729 1584
* 292 1
= 1731 1
* 57 20
+ 1733 1
* 292 1734
= 1735 1591
+ 54 1734
* 292 1737
= 1738 1595
imp 1736 1739
imp 1732 1740
* 57 113
+ 1742 1
* 292 1743
= 1744 8
+ 54 1743
* 292 1746
= 1747 760
imp 1745 1748
imp 1732 1749
all 1750
= 1731 20
* 57 128
+ 1753 1
* 292 1754
= 1755 8
+ 54 1754
* 292 1757
= 1758 248
imp 1756 1759
imp 1752 1760
all 1761
all 1762
* 292 494
= 1764 248
imp 1709 1765
imp 1752 1766
all 1767
all 1768
all 1769
= 986 20
* 292 246
= 1772 248
imp 1709 1773
imp 1771 1774
all 1775
all 1776
all 1777
all 1778
spec 256 292 320
spec 1779 1 1780
spec 1770 1726 1781
spec 1763 1 1782
spec 1751 1584 1783
spec 1741 0 1784
spec 52 292 320
mp 1732 1785 1786
+ 61 1
* 292 1788
= 1789 1645
imp 1732 1790
imp 1205 1791
= 1731 8
= 1789 1479
imp 1793 1794
imp 1205 1795
all 1796
= 1039 20
= 1789 248
imp 1793 1799
imp 1798 1800
all 1801
all 1802
* 292 842
= 1804 248
imp 1709 1805
imp 1798 1806
all 1807
all 1808
all 1809
spec 1779 57 1780
spec 1810 1 1811
spec 1803 292 1812
spec 1797 1 1813
spec 1792 8 1814
mp 1205 1815 1226
mp 1732 1816 1786
mp 1730 1787 1817
= 8 1727
= 293 1006
imp 213 1820
imp 1204 1821
= 292 8
= 113 0
= 303 65
imp 1824 1825
imp 1823 1826
all 1827
= 293 65
imp 213 1829
imp 1823 1830
all 1831
all 1832
spec 238 292 320
spec 1833 8 1834
spec 1828 292 1835
spec 1822 1727 1836
mp 1204 1837 1229
+ 439 1734
= 0 1839
= 1839 0
+ 1 8
spec 6 8 320
+ 1 1726
+ 1 1734
= 1845 5
= 1734 0
+ 8 1
add0 8
law 1849
= 1734 2
spec 62 8 320
refl 1726
law 1853
subst 1851 919 8 1852 1854
subst 1847 1848 8 1850 1855
refl 1844
law 1857
subst 1846 1726 8 1856 1858
+ 0 1734
= 1839 1860
spec 55 0 320
refl 1727
law 1863
subst 1861 54 1 1862 1864
subst 1841 1844 1842 1859 1865
subst 1841 1842 8 1843 1866
subst 1840 1727 8 1867 1864
mp 1819 1838 1868
subst 1725 1728 1585 1818 1869
mp 1701 1724 1870
= 285 1586
= 285 1563
imp 1704 1873
spec 229 285 1566
spec 1874 1586 1875
= 285 285
= 285 226
imp 1704 1878
spec 1575 285 1576
spec 1879 285 1880
refl 285
law 1882
mp 1877 1881 1883
mp 1872 1876 1884
mp 1700 1871 1885
subst 1539 1588 1404 1699 1886
mp 1535 1583 1887
subst 1401 1405 965 1534 1888
spec 223 319 320
subst 1385 1399 965 1889 1890
mp 1384 1398 1891
subst 963 966 442 1383 1892
* 295 0
* 0 295
= 1894 1895
spec 72 401 320
spec 1896 278 1897
subst 601 961 442 1893 1898
mp 596 960 1899
subst 438 443 436 595 1900
refl 403
law 1902
subst 437 403 436 1901 1903
* 428 8
+ 1905 286
+ 417 1906
+ 408 286
+ 54 1908
+ 1907 1909
+ 1906 1908
= 1911 435
* 428 20
+ 1913 286
+ 413 286
+ 1914 1915
= 1916 450
+ 417 1914
+ 54 1915
+ 1918 1919
= 1920 456
imp 1917 1921
imp 447 1922
* 428 113
+ 1924 286
* 281 113
+ 1926 286
+ 1925 1927
= 1928 8
+ 417 1925
+ 54 1927
+ 1930 1931
= 1932 469
imp 1929 1933
imp 447 1934
all 1935
* 428 128
+ 1937 286
* 281 128
+ 1939 286
+ 1938 1940
= 1941 8
+ 417 1938
+ 54 1940
+ 1943 1944
= 1945 248
imp 1942 1946
imp 474 1947
all 1948
all 1949
* 428 240
+ 1951 286
+ 1952 113
= 1953 8
+ 417 1952
+ 1955 494
= 1956 248
imp 1954 1957
imp 474 1958
all 1959
all 1960
all 1961
spec 510 1906 523
spec 1962 1908 1963
spec 1950 282 1964
spec 1936 435 1965
spec 1923 0 1966
mp 447 1967 529
= 1247 421
+ 428 281
= 1970 433
* 428 0
+ 1972 286
* 281 0
+ 1974 286
+ 1973 1975
= 1976 537
imp 1969 1977
imp 1971 1978
= 1247 8
= 1976 543
imp 1980 1981
imp 1971 1982
all 1983
= 1970 20
= 1976 248
imp 1980 1986
imp 1985 1987
all 1988
all 1989
+ 286 113
= 1991 8
+ 1974 113
+ 1973 1993
= 1994 248
imp 1992 1995
imp 1985 1996
all 1997
all 1998
all 1999
+ 1972 128
+ 2001 1993
= 2002 248
imp 262 2003
imp 1985 2004
all 2005
all 2006
all 2007
all 2008
+ 428 240
= 2010 20
+ 2001 266
= 2012 248
imp 262 2013
imp 2011 2014
all 2015
all 2016
all 2017
all 2018
all 2019
spec 276 428 320
spec 2020 281 2021
spec 2009 286 2022
spec 2000 286 2023
spec 1990 433 2024
spec 1984 421 2025
spec 1979 8 2026
= 1970 0
+ 428 280
s 2029
= 2030 177
= 2029 0
+ 428 279
s 2033
= 2034 177
= 2033 0
+ 428 278
s 2037
= 2038 177
= 2037 0
+ 428 57
s 2041
= 2042 177
= 2041 0
+ 428 1
s 2045
= 2046 177
spec 3 428 320
refl 2046
law 2049
subst 2047 2045 428 2048 2050
addS 428 1
law 2052
subst 2044 2046 429 2051 2053
refl 2042
law 2055
subst 2043 2041 429 2054 2056
addS 428 57
law 2058
subst 2040 2042 430 2057 2059
refl 2038
law 2061
subst 2039 2037 430 2060 2062
addS 428 278
law 2064
subst 2036 2038 431 2063 2065
refl 2034
law 2067
subst 2035 2033 431 2066 2068
addS 428 279
law 2070
subst 2032 2034 432 2069 2071
refl 2030
law 2073
subst 2031 2029 432 2072 2074
addS 428 280
law 2076
subst 2028 2030 433 2075 2077
mp 1971 2027 2078
mp 1969 2079 1348
mp 1912 1968 2080
= 409 1909
= 404 1907
+ 598 1914
= 328 2084
= 414 0
+ 2084 0
= 415 2087
imp 2086 2088
imp 2085 2089
= 359 8
+ 286 1926
= 2092 0
+ 359 2092
= 2094 11
imp 2093 2095
imp 2091 2096
all 2097
= 386 8
+ 386 20
= 2100 11
imp 213 2101
imp 2099 2102
all 2103
all 2104
spec 220 404 320
spec 2105 409 2106
spec 2098 1907 2107
spec 2090 1909 2108
= 328 0
+ 57 338
+ 57 327
= 2112 0
+ 1905 285
+ 417 2114
+ 1403 2115
+ 1402 2114
= 2117 1906
+ 1 282
= 2119 282
+ 1913 285
+ 1409 2121
= 2122 1914
+ 417 2121
+ 1412 2124
= 2125 1918
imp 2123 2126
imp 2120 2127
+ 1924 285
+ 1418 2129
= 2130 8
+ 417 2129
+ 1421 2132
= 2133 469
imp 2131 2134
imp 2120 2135
all 2136
= 2119 20
+ 1937 285
+ 1429 2139
= 2140 8
+ 417 2139
+ 1433 2142
= 2143 248
imp 2141 2144
imp 2138 2145
all 2146
all 2147
+ 417 113
+ 1444 2149
= 2150 248
imp 1443 2151
imp 2138 2152
all 2153
all 2154
all 2155
+ 564 2149
= 2157 248
imp 262 2158
imp 2138 2159
all 2160
all 2161
all 2162
all 2163
spec 583 282 584
spec 2164 1402 2165
spec 2156 2114 2166
spec 2148 282 2167
spec 2137 1906 2168
spec 2128 0 2169
spec 6 282 320
mp 2120 2170 2171
+ 1 428
= 2173 428
+ 1972 285
+ 1472 2175
= 2176 1973
imp 1469 2177
imp 2174 2178
+ 1972 8
= 2176 2180
imp 1478 2181
imp 2174 2182
all 2183
= 2173 20
= 2176 248
imp 1478 2186
imp 2185 2187
all 2188
all 2189
+ 1972 113
+ 1472 2191
= 2192 248
imp 1491 2193
imp 2185 2194
all 2195
all 2196
all 2197
+ 564 2191
= 2199 248
imp 262 2200
imp 2185 2201
all 2202
all 2203
all 2204
all 2205
spec 583 428 584
spec 2206 57 2207
spec 2198 285 2208
spec 2190 428 2209
spec 2184 286 2210
spec 2179 8 2211
spec 6 428 320
mp 2174 2212 2213
mp 1469 2214 1532
mp 2118 2172 2215
= 338 2115
= 327 0
= 2112 1540
imp 2218 2219
imp 1538 2220
= 358 0
+ 57 358
= 2223 11
imp 2222 2224
imp 1544 2225
all 2226
spec 1556 338 1557
spec 2227 1403 2228
spec 2221 2115 2229
mp 1536 2230 1582
+ 54 2114
+ 2232 441
+ 2114 440
= 2234 2114
+ 2121 448
= 2236 2121
+ 54 2121
+ 2238 453
= 2239 2124
imp 2237 2240
imp 2120 2241
+ 2129 461
= 2243 8
+ 54 2129
+ 2245 466
= 2246 469
imp 2244 2247
imp 2120 2248
all 2249
+ 2139 476
= 2251 8
+ 54 2139
+ 2253 481
= 2254 248
imp 2252 2255
imp 2138 2256
all 2257
all 2258
+ 1951 285
+ 2260 113
= 2261 8
+ 54 2260
+ 2263 2149
= 2264 248
imp 2262 2265
imp 2138 2266
all 2267
all 2268
all 2269
spec 2164 2114 2165
spec 2270 440 2271
spec 2259 282 2272
spec 2250 2114 2273
spec 2242 0 2274
mp 2120 2275 2171
= 1518 285
= 2045 428
+ 2175 535
= 2279 2175
imp 2277 2280
imp 2278 2281
= 1518 8
= 2279 2180
imp 2283 2284
imp 2278 2285
all 2286
= 2045 20
= 2279 248
imp 2283 2289
imp 2288 2290
all 2291
all 2292
+ 285 113
= 2294 8
+ 2175 494
= 2296 248
imp 2295 2297
imp 2288 2298
all 2299
all 2300
all 2301
+ 2001 494
= 2303 248
imp 262 2304
imp 2288 2305
all 2306
all 2307
all 2308
all 2309
spec 2020 1 2021
spec 2310 285 2311
spec 2302 1 2312
spec 2293 428 2313
spec 2287 285 2314
spec 2282 8 2315
mp 2278 2316 2048
mp 2277 2317 1521
mp 2235 2276 2318
= 337 441
= 336 2232
+ 439 2121
= 325 2322
= 326 0
+ 2322 0
= 327 2325
imp 2324 2326
imp 2323 2327
= 355 8
= 357 0
= 358 11
imp 2330 2331
imp 2329 2332
all 2333
= 382 8
+ 382 20
= 2336 11
imp 213 2337
imp 2335 2338
all 2339
all 2340
spec 220 336 320
spec 2341 337 2342
spec 2334 2232 2343
spec 2328 441 2344
= 325 0
* 279 335
* 279 324
= 2348 0
+ 54 335
* 279 2350
= 2347 2114
= 2348 2121
+ 54 324
* 279 2354
= 2355 2238
imp 2353 2356
imp 754 2357
* 279 354
= 2359 8
+ 54 354
* 279 2361
= 2362 760
imp 2360 2363
imp 754 2364
all 2365
* 279 381
= 2367 8
+ 54 381
* 279 2369
= 2370 248
imp 2368 2371
imp 765 2372
all 2373
all 2374
spec 777 335 778
spec 2375 1 2376
spec 2366 2114 2377
spec 2358 0 2378
mp 754 2379 783
* 279 279
= 2381 285
* 279 285
= 2383 428
* 285 0
+ 2385 279
* 279 2386
= 2387 2175
imp 2382 2388
imp 2384 2389
= 2381 8
= 2387 2180
imp 2391 2392
imp 2384 2393
all 2394
= 2383 20
= 2387 248
imp 2391 2397
imp 2396 2398
all 2399
all 2400
+ 2385 113
* 279 2402
= 2403 248
imp 660 2404
imp 2396 2405
all 2406
all 2407
all 2408
spec 678 285 679
spec 2409 279 2410
spec 2401 428 2411
spec 2395 285 2412
spec 2390 8 2413
= 2383 0
* 285 279
= 2416 0
* 285 278
+ 2418 285
= 2419 0
+ 419 285
= 2421 0
+ 419 284
s 2423
= 2424 177
= 2423 0
+ 419 283
s 2427
= 2428 177
= 2427 0
+ 419 282
s 2431
= 2432 177
= 2431 0
+ 419 281
s 2435
= 2436 177
= 2435 0
+ 419 280
s 2439
= 2440 177
= 2439 0
+ 419 279
s 2443
= 2444 177
= 2443 0
+ 419 278
s 2447
= 2448 177
= 2447 0
+ 419 57
s 2451
= 2452 177
= 2451 0
+ 419 1
s 2455
= 2456 177
spec 3 419 320
refl 2456
law 2459
subst 2457 2455 419 2458 2460
addS 419 1
law 2462
subst 2454 2456 420 2461 2463
refl 2452
law 2465
subst 2453 2451 420 2464 2466
addS 419 57
law 2468
subst 2450 2452 421 2467 2469
refl 2448
law 2471
subst 2449 2447 421 2470 2472
addS 419 278
law 2474
subst 2446 2448 422 2473 2475
refl 2444
law 2477
subst 2445 2443 422 2476 2478
addS 419 279
law 2480
subst 2442 2444 423 2479 2481
refl 2440
law 2483
subst 2441 2439 423 2482 2484
addS 419 280
law 2486
subst 2438 2440 424 2485 2487
refl 2436
law 2489
subst 2437 2435 424 2488 2490
addS 419 281
law 2492
subst 2434 2436 425 2491 2493
refl 2432
law 2495
subst 2433 2431 425 2494 2496
addS 419 282
law 2498
subst 2430 2432 426 2497 2499
refl 2428
law 2501
subst 2429 2427 426 2500 2502
addS 419 283
law 2504
subst 2426 2428 427 2503 2505
refl 2424
law 2507
subst 2425 2423 427 2506 2508
addS 419 284
law 2510
subst 2422 2424 428 2509 2511
= 2418 419
+ 419 0
= 2419 2514
imp 1704 2515
imp 2513 2516
= 2418 8
= 2419 11
imp 1704 2519
imp 2518 2520
all 2521
+ 2418 20
= 2523 11
imp 213 2524
imp 2518 2525
all 2526
all 2527
spec 220 2418 320
spec 2528 285 2529
spec 2522 419 2530
spec 2517 285 2531
= 2418 0
* 285 57
+ 2534 285
= 2535 0
+ 285 285
= 2537 0
+ 285 284
s 2539
= 2540 177
= 2539 0
+ 285 283
s 2543
= 2544 177
= 2543 0
+ 285 282
s 2547
= 2548 177
= 2547 0
+ 285 281
s 2551
= 2552 177
= 2551 0
+ 285 280
s 2555
= 2556 177
= 2555 0
+ 285 279
s 2559
= 2560 177
= 2559 0
+ 285 278
s 2563
= 2564 177
= 2563 0
s 1516
= 2567 177
refl 2567
law 2569
subst 2568 1516 286 1527 2570
addS 285 57
law 2572
subst 2566 2567 287 2571 2573
refl 2564
law 2575
subst 2565 2563 287 2574 2576
addS 285 278
law 2578
subst 2562 2564 288 2577 2579
refl 2560
law 2581
subst 2561 2559 288 2580 2582
addS 285 279
law 2584
subst 2558 2560 289 2583 2585
refl 2556
law 2587
subst 2557 2555 289 2586 2588
addS 285 280
law 2590
subst 2554 2556 290 2589 2591
refl 2552
law 2593
subst 2553 2551 290 2592 2594
addS 285 281
law 2596
subst 2550 2552 291 2595 2597
refl 2548
law 2599
subst 2549 2547 291 2598 2600
addS 285 282
law 2602
subst 2546 2548 292 2601 2603
refl 2544
law 2605
subst 2545 2543 292 2604 2606
addS 285 283
law 2608
subst 2542 2544 418 2607 2609
refl 2540
law 2611
subst 2541 2539 418 2610 2612
addS 285 284
law 2614
subst 2538 2540 419 2613 2615
= 2534 285
+ 285 0
= 2535 2618
imp 1704 2619
imp 2617 2620
= 2534 8
= 2535 11
imp 1704 2623
imp 2622 2624
all 2625
+ 2534 20
= 2627 11
imp 213 2628
imp 2622 2629
all 2630
all 2631
spec 220 2534 320
spec 2632 285 2633
spec 2626 285 2634
spec 2621 285 2635
spec 59 285 320
mp 2617 2636 2637
mp 1877 2638 1883
subst 2536 2537 419 2616 2639
mulS 285 57
law 2641
subst 2533 2535 419 2640 2642
mp 2513 2532 2643
mp 1877 2644 1883
subst 2420 2421 428 2512 2645
mulS 285 278
law 2647
subst 2417 2419 428 2646 2648
* 0 279
= 317 2650
spec 72 279 320
spec 2651 285 2652
subst 2415 2416 428 2649 2653
mp 2384 2414 2654
= 2381 0
+ 633 279
= 2657 0
+ 282 279
= 2659 0
+ 282 278
s 2661
= 2662 177
= 2661 0
+ 282 57
s 2665
= 2666 177
= 2665 0
s 446
= 2669 177
refl 2669
law 2671
subst 2670 446 282 529 2672
addS 282 1
law 2674
subst 2668 2669 283 2673 2675
refl 2666
law 2677
subst 2667 2665 283 2676 2678
addS 282 57
law 2680
subst 2664 2666 284 2679 2681
refl 2662
law 2683
subst 2663 2661 284 2682 2684
addS 282 278
law 2686
subst 2660 2662 285 2685 2687
+ 282 0
= 2657 2689
imp 723 2690
imp 634 2691
= 633 8
= 2657 11
imp 723 2694
imp 2693 2695
all 2696
+ 633 20
= 2698 11
imp 213 2699
imp 2693 2700
all 2701
all 2702
spec 220 633 320
spec 2703 279 2704
spec 2697 282 2705
spec 2692 279 2706
mp 634 2707 751
mp 721 2708 746
subst 2658 2659 285 2688 2709
mulS 279 278
law 2711
subst 2656 2657 285 2710 2712
mp 2382 2655 2713
mp 2352 2380 2714
= 335 2350
= 324 0
= 2348 317
imp 2717 2718
imp 721 2719
= 354 0
= 2359 65
imp 2721 2722
imp 792 2723
all 2724
spec 803 335 804
spec 2725 279 2726
spec 2720 2350 2727
mp 721 2728 746
+ 334 1
+ 54 2730
+ 439 279
+ 54 2732
+ 2731 2733
+ 2730 2732
= 2735 335
+ 323 1
+ 225 279
+ 2737 2738
= 2739 324
+ 54 2737
+ 54 2738
+ 2741 2742
= 2743 2354
imp 2740 2744
imp 1408 2745
+ 353 1
+ 460 279
+ 2747 2748
= 2749 8
+ 54 2747
+ 54 2748
+ 2751 2752
= 2753 760
imp 2750 2754
imp 1408 2755
all 2756
+ 380 1
+ 475 279
+ 2758 2759
= 2760 8
+ 54 2758
+ 54 2759
+ 2762 2763
= 2764 248
imp 2761 2765
imp 1428 2766
all 2767
all 2768
* 285 240
+ 2770 1
+ 2771 113
= 2772 8
+ 54 2771
+ 2774 494
= 2775 248
imp 2773 2776
imp 1428 2777
all 2778
all 2779
all 2780
spec 1459 2730 1460
spec 2781 2732 2782
spec 2769 1 2783
spec 2757 335 2784
spec 2746 0 2785
mp 1408 2786 1466
+ 1 279
= 2788 279
+ 2385 1
+ 54 279
+ 2790 2791
= 2792 2386
imp 2789 2793
imp 2277 2794
= 2788 8
+ 2385 8
= 2792 2797
imp 2796 2798
imp 2277 2799
all 2800
= 1518 20
= 2792 248
imp 2796 2803
imp 2802 2804
all 2805
all 2806
+ 2790 494
= 2808 248
imp 555 2809
imp 2802 2810
all 2811
all 2812
all 2813
+ 2385 128
+ 2815 494
= 2816 248
imp 262 2817
imp 2802 2818
all 2819
all 2820
all 2821
all 2822
+ 285 240
= 2824 20
+ 2815 266
= 2826 248
imp 262 2827
imp 2825 2828
all 2829
all 2830
all 2831
all 2832
all 2833
spec 276 285 320
spec 2834 1 2835
spec 2823 1 2836
spec 2814 279 2837
spec 2807 285 2838
spec 2801 279 2839
spec 2795 8 2840
mp 2277 2841 1521
spec 6 279 320
mp 2789 2842 2843
mp 2736 2787 2844
= 279 2733
= 334 2731
+ 439 2737
= 323 2848
+ 2848 0
= 324 2850
imp 723 2851
imp 2849 2852
= 353 8
= 354 11
imp 723 2855
imp 2854 2856
all 2857
= 380 8
+ 380 20
= 2860 11
imp 213 2861
imp 2859 2862
all 2863
all 2864
spec 220 334 320
spec 2865 279 2866
spec 2858 2731 2867
spec 2853 2733 2868
= 323 0
* 285 1727
* 285 1726
= 2872 2730
* 285 1
= 2874 1
* 285 1734
= 2876 2737
* 285 1737
= 2878 2741
imp 2877 2879
imp 2875 2880
* 285 1743
= 2882 8
* 285 1746
= 2884 760
imp 2883 2885
imp 2875 2886
all 2887
= 2874 20
* 285 1754
= 2890 8
* 285 1757
= 2892 248
imp 2891 2893
imp 2889 2894
all 2895
all 2896
* 285 494
= 2898 248
imp 2854 2899
imp 2889 2900
all 2901
all 2902
all 2903
= 380 20
* 285 246
= 2906 248
imp 2854 2907
imp 2905 2908
all 2909
all 2910
all 2911
all 2912
spec 256 285 320
spec 2913 1 2914
spec 2904 1726 2915
spec 2897 1 2916
spec 2888 2730 2917
spec 2881 0 2918
spec 52 285 320
mp 2875 2919 2920
* 285 1788
= 2922 2790
imp 2875 2923
imp 2617 2924
= 2874 8
= 2922 2797
imp 2926 2927
imp 2617 2928
all 2929
= 2534 20
= 2922 248
imp 2926 2932
imp 2931 2933
all 2934
all 2935
* 285 842
= 2937 248
imp 2854 2938
imp 2931 2939
all 2940
all 2941
all 2942
spec 2913 57 2914
spec 2943 1 2944
spec 2936 285 2945
spec 2930 1 2946
spec 2925 8 2947
mp 2617 2948 2637
mp 2875 2949 2920
mp 2873 2921 2950
= 323 2385
imp 213 2952
imp 1877 2953
= 285 8
= 353 65
imp 1824 2956
imp 2955 2957
all 2958
= 323 65
imp 213 2960
imp 2955 2961
all 2962
all 2963
spec 238 285 320
spec 2964 8 2965
spec 2959 285 2966
spec 2954 1727 2967
mp 1877 2968 1883
mp 1819 2969 1868
subst 2870 2871 2731 2951 2970
mp 2847 2869 2971
= 279 2732
= 279 1563
imp 723 2974
spec 229 279 1566
spec 2975 2732 2976
= 279 226
imp 723 2978
spec 1575 279 1576
spec 2979 279 2980
mp 721 2981 746
mp 2973 2977 2982
mp 2846 2972 2983
subst 2717 2734 2350 2845 2984
mp 2716 2729 2985
subst 2349 2351 2232 2715 2986
* 324 0
* 0 324
= 2988 2989
spec 72 335 320
spec 2990 279 2991
subst 2346 2347 2232 2987 2992
mp 2321 2345 2993
* 278 317
* 278 297
= 2996 0
+ 317 440
* 278 2998
* 278 279
= 3000 282
+ 317 448
* 278 3002
= 3003 453
imp 816 3004
imp 3001 3005
+ 317 461
* 278 3007
= 3008 469
imp 823 3009
imp 3001 3010
all 3011
= 3000 20
+ 317 476
* 278 3014
= 3015 248
imp 833 3016
imp 3013 3017
all 3018
all 3019
+ 317 113
* 278 3021
= 3022 248
imp 841 3023
imp 3013 3024
all 3025
all 3026
all 3027
spec 859 279 860
spec 3028 440 3029
spec 3020 282 3030
spec 3012 440 3031
spec 3006 0 3032
= 3000 0
spec 1236 279 1237
subst 3034 633 282 751 3035
mp 3001 3033 3036
mp 812 3037 899
= 317 2998
= 297 0
= 2996 399
imp 3040 3041
imp 902 3042
= 356 0
* 278 356
= 3045 65
imp 3044 3046
imp 906 3047
all 3048
spec 911 317 912
spec 3049 278 3050
spec 3043 2998 3051
mp 902 3052 917
* 279 809
* 279 817
= 3055 3002
imp 636 3056
imp 722 3057
* 279 824
+ 317 8
= 3059 3060
imp 643 3061
imp 722 3062
all 3063
= 686 20
* 279 834
= 3066 248
imp 652 3067
imp 3065 3068
all 3069
all 3070
* 279 842
= 3072 248
imp 660 3073
imp 3065 3074
all 3075
all 3076
all 3077
spec 678 57 679
spec 3078 440 3079
spec 3071 279 3080
spec 3064 440 3081
spec 3058 0 3082
mp 722 3083 743
mp 632 3084 785
= 297 317
imp 105 3086
imp 721 3087
spec 803 0 804
spec 802 279 3089
spec 3088 809 3090
mp 721 3091 746
mp 901 3092 949
subst 3040 3054 2998 3085 3093
mp 3039 3053 3094
subst 2997 2999 441 3038 3095
* 297 0
* 0 297
= 3097 3098
spec 72 317 320
spec 3099 278 3100
subst 2324 2995 441 3096 3101
mp 2320 2994 3102
subst 2218 2233 2115 2319 3103
mp 2217 2231 3104
subst 2113 2116 1907 2216 3105
spec 223 338 320
subst 2110 2111 1907 3106 3107
mp 2083 2109 3108
+ 439 286
+ 54 3110
+ 408 1
+ 54 3112
+ 3111 3113
+ 3110 3112
= 3115 1908
+ 225 286
+ 413 1
+ 3117 3118
= 3119 1915
+ 54 3117
+ 54 3118
+ 3121 3122
= 3123 1919
imp 3120 3124
imp 1408 3125
+ 460 286
+ 1926 1
+ 3127 3128
= 3129 8
+ 54 3127
+ 54 3128
+ 3131 3132
= 3133 760
imp 3130 3134
imp 1408 3135
all 3136
+ 475 286
+ 1939 1
+ 3138 3139
= 3140 8
+ 54 3138
+ 54 3139
+ 3142 3143
= 3144 248
imp 3141 3145
imp 1428 3146
all 3147
all 3148
+ 489 286
+ 3150 113
= 3151 8
+ 54 3150
+ 3153 494
= 3154 248
imp 3152 3155
imp 1428 3156
all 3157
all 3158
all 3159
spec 1459 3110 1460
spec 3160 3112 3161
spec 3149 1 3162
spec 3137 1908 3163
spec 3126 0 3164
mp 1408 3165 1466
= 1285 286
+ 1 281
= 3168 281
+ 54 286
+ 1974 1
+ 3170 3171
= 3172 1975
imp 3167 3173
imp 3169 3174
= 1285 8
+ 1974 8
= 3172 3177
imp 3176 3178
imp 3169 3179
all 3180
= 3168 20
= 3172 248
imp 3176 3183
imp 3182 3184
all 3185
all 3186
+ 3170 1993
= 3188 248
imp 1992 3189
imp 3182 3190
all 3191
all 3192
all 3193
+ 564 1993
= 3195 248
imp 262 3196
imp 3182 3197
all 3198
all 3199
all 3200
all 3201
spec 583 281 584
spec 3202 286 3203
spec 3194 1 3204
spec 3187 281 3205
spec 3181 286 3206
spec 3175 8 3207
spec 6 281 320
mp 3169 3208 3209
mp 3167 3210 1288
mp 3116 3166 3211
= 408 3113
= 286 3111
+ 439 3117
= 286 3215
= 413 0
+ 3215 0
= 414 3218
imp 3217 3219
imp 3216 3220
= 286 8
= 1926 0
= 2092 11
imp 3223 3224
imp 3222 3225
all 3226
+ 286 20
= 3228 11
imp 213 3229
imp 3222 3230
all 3231
all 3232
spec 220 286 320
spec 3233 408 3234
spec 3227 3111 3235
spec 3221 3113 3236
= 286 3110
= 286 1563
imp 1351 3239
spec 229 286 1566
spec 3240 3110 3241
= 286 226
imp 1351 3243
spec 1575 286 1576
spec 3244 286 3245
mp 1349 3246 1374
mp 3238 3242 3247
mp 3214 3237 3248
* 281 1727
* 281 1726
= 3251 3112
* 281 1
= 3253 1
* 281 1734
= 3255 3118
* 281 1737
= 3257 3122
imp 3256 3258
imp 3254 3259
* 281 1743
= 3261 8
* 281 1746
= 3263 760
imp 3262 3264
imp 3254 3265
all 3266
= 3253 20
* 281 1754
= 3269 8
* 281 1757
= 3271 248
imp 3270 3272
imp 3268 3273
all 3274
all 3275
= 1926 8
* 281 494
= 3278 248
imp 3277 3279
imp 3268 3280
all 3281
all 3282
all 3283
= 1939 20
* 281 246
= 3286 248
imp 3277 3287
imp 3285 3288
all 3289
all 3290
all 3291
all 3292
spec 256 281 320
spec 3293 1 3294
spec 3284 1726 3295
spec 3276 1 3296
spec 3267 3112 3297
spec 3260 0 3298
spec 52 281 320
mp 3254 3299 3300
* 281 57
= 3302 281
* 281 1788
= 3304 3171
imp 3254 3305
imp 3303 3306
= 3253 8
= 3304 3177
imp 3308 3309
imp 3303 3310
all 3311
= 3302 20
= 3304 248
imp 3308 3314
imp 3313 3315
all 3316
all 3317
* 281 842
= 3319 248
imp 3277 3320
imp 3313 3321
all 3322
all 3323
all 3324
spec 3293 57 3294
spec 3325 1 3326
spec 3318 281 3327
spec 3312 1 3328
spec 3307 8 3329
spec 59 281 320
mp 3303 3330 3331
mp 3254 3332 3300
mp 3252 3301 3333
= 281 281
= 413 1974
imp 213 3336
imp 3335 3337
= 281 8
= 1926 65
imp 1824 3340
imp 3339 3341
all 3342
= 413 65
imp 213 3344
imp 3339 3345
all 3346
all 3347
spec 238 281 320
spec 3348 8 3349
spec 3343 281 3350
spec 3338 1727 3351
refl 281
law 3353
mp 3335 3352 3354
mp 1819 3355 1868
subst 3217 3250 3113 3334 3356
mp 3213 3249 3357
subst 2086 3114 1909 3212 3358
mp 2082 3109 3359
subst 416 1910 436 2081 3360
subst 416 436 403 1904 3361
mp 411 412 3362
intro 3363
mp 352 407 3364
+ 342 0
= 3366 326
imp 3367 95
all 3368
imp 3369 95
+ 341 0
= 3371 325
imp 3372 95
all 3373
imp 3374 95
+ 362 0
= 3376 355
imp 3377 95
all 3378
imp 3379 95
+ 363 0
= 3381 8
imp 3382 95
all 3383
imp 3384 95
+ 355 8
= 369 3386
imp 3387 95
all 3388
imp 3389 95
imp 3385 3390
imp 3380 3391
+ 613 0
= 3393 382
imp 3394 95
all 3395
imp 3396 95
+ 615 0
+ 382 8
= 3398 3399
imp 3400 95
all 3401
imp 3402 95
imp 109 3403
imp 3397 3404
all 3405
* 850 279
+ 3407 0
= 3408 113
imp 3409 95
all 3410
imp 3411 95
+ 3407 20
+ 3413 0
= 3414 136
imp 3415 95
all 3416
imp 3417 95
imp 109 3418
imp 3412 3419
all 3420
all 3421
spec 145 400 320
spec 3422 336 3423
spec 3406 402 3424
spec 3392 337 3425
= 724 279
imp 3427 95
all 3428
imp 3429 95
+ 340 0
= 3431 324
imp 3432 95
all 3433
imp 3434 95
+ 361 0
= 3436 354
imp 3437 95
all 3438
imp 3439 95
= 724 8
imp 3441 95
all 3442
imp 3443 95
* 354 8
= 3376 3445
imp 3446 95
all 3447
imp 3448 95
imp 3444 3449
imp 3440 3450
+ 612 0
= 3452 381
imp 3453 95
all 3454
imp 3455 95
* 612 20
+ 3457 0
* 381 8
= 3458 3459
imp 3460 95
all 3461
imp 3462 95
imp 109 3463
imp 3456 3464
all 3465
+ 850 0
= 3467 113
imp 3468 95
all 3469
imp 3470 95
* 850 20
+ 3472 0
= 3473 149
imp 3474 95
all 3475
imp 3476 95
imp 109 3477
imp 3471 3478
all 3479
all 3480
spec 158 399 320
spec 3481 335 3482
spec 3466 279 3483
spec 3451 279 3484
mp 3435 3485 320
spec 98 279 320
mp 3430 3486 3487
mp 3375 3426 3488
+ 278 0
= 3490 278
imp 3491 95
all 3492
imp 3493 95
= 306 356
imp 3495 95
all 3496
imp 3497 95
= 3490 8
imp 3499 95
all 3500
imp 3501 95
* 356 8
= 3381 3503
imp 3504 95
all 3505
imp 3506 95
imp 3502 3507
imp 3498 3508
s 1430
+ 3510 0
= 3511 383
imp 3512 95
all 3513
imp 3514 95
* 3510 20
+ 3516 0
* 383 8
= 3517 3518
imp 3519 95
all 3520
imp 3521 95
imp 109 3522
imp 3515 3523
all 3524
+ 1624 285
s 3526
+ 3527 0
= 3528 113
imp 3529 95
all 3530
imp 3531 95
* 3527 20
+ 3533 0
= 3534 149
imp 3535 95
all 3536
imp 3537 95
imp 109 3538
imp 3532 3539
all 3540
all 3541
spec 158 401 320
spec 3542 317 3543
spec 3525 278 3544
spec 3509 278 3545
mp 301 3546 320
spec 98 278 320
mp 3494 3547 3548
mp 3370 3489 3549
mp 348 3365 3550
mp 333 339 3551
intro 3552
mp 302 322 3553
intro 3554
gen 3555
gen 3556
intro 3557
v n7
* 3559 8
+ 3560 240
* 258 8
+ 3562 128
+ 3561 3563
= 3564 0
* 259 0
+ 3566 261
+ 3559 258
* 3568 8
+ 240 128
+ 3569 3570
= 3571 0
+ 76 261
+ 149 3570
+ 149 0
= 3574 3575
refl 3573
law 3577
subst 3576 261 8 320 3578
+ 70 3570
= 3571 3580
refl 3567
law 3582
subst 3581 259 20 320 3583
subst 3572 3573 248 3579 3584
* 0 240
* 0 258
+ 113 128
+ 3587 3588
+ 3586 3589
= 0 3571
+ 3586 3587
+ 3592 3588
* 8 258
* 8 3559
+ 3594 3595
+ 3596 0
+ 3595 0
+ 3594 3598
= 3597 3599
* 20 3559
+ 3601 8
+ 3602 0
+ 3601 11
= 3603 3604
all 3605
spec 26 3586 320
spec 3606 3587 3607
spec 3600 3588 3608
+ 3592 261
+ 3596 3570
= 3611 3597
+ 240 0
+ 0 240
= 3613 3614
spec 18 128 320
spec 3615 113 3616
refl 3610
law 3618
subst 3612 261 3588 3617 3619
+ 0 3570
= 3571 3621
= 3569 0
+ 240 258
* 3624 0
+ 258 3559
* 3626 8
= 3627 0
+ 265 263
+ 3562 3560
= 3630 0
+ 3586 263
+ 3594 3560
+ 3594 0
= 3633 3634
* 3559 0
* 0 3559
= 3636 3637
spec 72 258 320
spec 3638 0 3639
refl 3632
law 3641
subst 3635 263 3587 3640 3642
+ 0 3560
= 3630 3644
= 263 3587
spec 72 240 320
spec 3646 0 3647
refl 3629
law 3649
subst 3645 265 3586 3648 3650
subst 3631 3632 3592 3643 3651
* 3626 0
+ 263 3636
= 3653 3654
+ 3559 8
* 3656 0
+ 3636 65
= 3657 3658
all 3659
spec 86 240 320
spec 3660 258 3661
spec 3655 0 3662
subst 3628 3629 3592 3652 3663
= 3569 70
+ 3559 0
+ 0 3559
= 3666 3667
spec 18 258 320
spec 3668 240 3669
refl 3566
law 3671
subst 3665 259 3624 3670 3672
subst 3623 3625 3592 3664 3673
subst 3622 3566 3592 3674 3583
subst 3572 3610 3593 3620 3675
subst 3572 3593 3590 3609 3676
subst 3591 3567 3590 3677 3583
+ 3587 128
+ 3586 113
+ 3679 3680
+ 3595 240
+ 3594 128
+ 3682 3683
= 3684 0
+ 3586 3588
+ 3587 3686
+ 3595 3634
= 3688 3599
v n8
* 20 3690
+ 3691 11
+ 3691 0
+ 8 3693
= 3692 3694
all 3695
spec 37 3587 320
spec 3696 3586 3697
spec 3689 3588 3698
+ 128 3680
+ 3587 3700
+ 240 3683
+ 3595 3702
= 3703 3598
= 3702 0
+ 3586 261
+ 3594 3570
= 3707 3634
refl 3706
law 3709
subst 3708 261 3588 3617 3710
+ 240 3634
+ 3594 3613
= 3712 3713
+ 258 11
+ 258 0
+ 8 3716
= 3715 3717
all 3718
spec 37 128 320
spec 3719 3586 3720
spec 3714 113 3721
subst 3705 3706 3686 3711 3722
refl 3701
law 3724
subst 3704 3700 3686 3723 3725
+ 3682 0
+ 3595 3613
= 3727 3728
+ 3691 8
+ 3730 0
= 3731 3692
all 3732
spec 26 3587 320
spec 3733 128 3734
spec 3729 3680 3735
subst 3685 3701 3687 3726 3736
subst 3685 3687 3590 3699 3737
+ 3679 266
+ 3682 3563
= 3740 3727
+ 0 128
= 3563 3742
refl 266
law 3744
subst 3743 265 3586 3648 3745
refl 3739
law 3747
subst 3741 266 3680 3746 3748
+ 0 3563
= 3564 3750
= 3561 3614
refl 264
law 3753
subst 3752 263 3587 3640 3754
refl 267
law 3756
subst 3751 264 3679 3755 3757
subst 3565 3739 3681 3749 3758
subst 3565 3681 3590 3738 3759
subst 3565 3590 3567 3678 3760
subst 3565 3567 248 3585 3761
intro 3762
intro 3763
gen 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
gen 3770
mp 277 3558 3771
intro 3772
* 240 8
+ 3774 128
* 258 3775
= 3776 0
* 241 0
+ 3778 243
* 258 240
* 3780 8
* 258 128
+ 3781 3782
= 3783 0
+ 76 243
+ 149 3782
= 3786 3575
refl 3785
law 3788
subst 3787 243 8 320 3789
+ 70 3782
= 3783 3791
refl 3779
law 3793
subst 3792 241 20 320 3794
subst 3784 3785 248 3790 3795
* 128 240
* 0 3797
* 113 240
+ 3798 3799
= 0 3783
+ 3798 243
* 240 258
* 8 3803
+ 3804 3782
+ 3804 0
= 3805 3806
spec 3646 113 3647
refl 3802
law 3809
subst 3807 243 3799 3808 3810
+ 0 3782
= 3783 3812
= 3781 0
* 3797 0
* 3803 8
= 3816 0
* 128 3586
* 240 3594
= 3819 0
* 0 128
* 3821 240
* 8 240
* 3823 0
* 8 265
= 3824 3825
spec 92 0 320
spec 91 128 3827
spec 3826 240 3828
* 245 240
* 3774 258
= 3831 3587
= 265 3586
spec 72 128 320
spec 3833 0 3834
refl 3830
law 3836
subst 3832 245 3821 3835 3837
= 0 3831
* 3774 0
* 240 65
= 3840 3841
* 3562 0
* 258 65
= 3843 3844
all 3845
spec 92 128 320
spec 3846 0 3847
spec 3842 240 3848
subst 3839 3830 3818 3849 3837
subst 3820 3830 3822 3838 3850
subst 3820 3822 3798 3829 3851
* 128 265
* 240 3562
= 3854 265
refl 3853
law 3856
subst 3855 265 3586 3648 3857
* 3803 0
* 240 263
= 3859 3860
spec 3846 240 3847
spec 3861 0 3862
subst 3817 3853 3818 3858 3863
subst 3817 3818 3798 3852 3864
= 3781 70
spec 3646 128 3647
refl 3778
law 3868
subst 3866 241 3797 3867 3869
subst 3814 3815 3798 3865 3870
subst 3813 3778 3798 3871 3794
subst 3784 3802 3800 3811 3872
subst 3801 3779 3800 3873 3794
+ 3821 113
* 240 3875
+ 3823 128
* 258 3877
= 3878 0
* 240 3821
+ 3880 243
* 258 3823
+ 3882 3782
= 3883 0
= 3883 3812
= 3882 0
* 0 241
* 8 3780
= 3888 65
refl 3887
law 3890
subst 3889 241 3797 3867 3891
* 3586 128
* 3594 0
* 8 263
= 3894 3895
spec 91 240 3827
spec 3896 128 3897
* 265 128
* 3562 240
= 3900 3586
refl 3899
law 3902
subst 3901 265 3586 3648 3903
= 0 3900
* 3560 0
* 3559 65
= 3906 3907
all 3908
spec 92 240 320
spec 3909 0 3910
spec 3845 128 3911
subst 3905 3899 3880 3912 3903
subst 3886 3899 3893 3904 3913
subst 3886 3893 3887 3898 3914
subst 3886 3887 3798 3892 3915
refl 3881
law 3917
subst 3885 3880 3798 3916 3918
subst 3884 3802 3800 3811 3919
+ 3823 0
* 258 3921
+ 3882 263
= 3922 3923
* 3559 11
+ 3560 3636
= 3925 3926
all 3927
spec 80 240 320
spec 3928 3821 3929
spec 3924 113 3930
subst 3879 3881 3800 3920 3931
= 3776 263
= 3775 3742
refl 246
law 3935
subst 3934 245 3821 3835 3936
refl 247
law 3938
subst 3933 246 3875 3937 3939
subst 3777 3876 3800 3932 3940
subst 3777 3800 3779 3874 3941
subst 3777 3779 248 3796 3942
intro 3943
intro 3944
gen 3945
gen 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 257 3773 3951
intro 3952
* 128 113
= 3954 0
* 8 20
* 20 113
= 3957 76
refl 3956
law 3959
subst 3958 20 0 320 3960
* 0 113
= 3954 3962
refl 232
law 3964
subst 3963 113 8 320 3965
subst 3955 3956 65 3961 3966
intro 3967
intro 3968
gen 3969
gen 3970
gen 3971
gen 3972
mp 239 3953 3973
intro 3974
+ 460 8
= 0 3976
= 3976 0
spec 6 0 320
= 3976 16
spec 55 20 320
refl 226
law 3982
subst 3980 225 1 3981 3983
subst 3978 5 0 3979 3984
subst 3977 226 0 3985 3983
subst 213 0 226 3986 320
intro 3987
gen 3988
gen 3989
gen 3990
mp 231 3975 3991
intro 3992
= 9 0
spec 18 0 320
spec 17 57 3995
+ 8 57
= 0 3997
= 3997 0
s 2
s 1848
= 4001 177
refl 4000
law 4003
subst 4002 2 0 924 4004
addS 0 1
law 4006
subst 3999 4000 177 4005 4007
refl 1528
law 4009
subst 3998 1528 177 4008 4010
subst 3994 1528 222 3996 4011
gen 4012
mp 224 3993 4013
intro 4014
= 261 0
+ 8 20
+ 20 113
= 4018 28
refl 4017
law 4020
subst 4019 20 0 320 4021
+ 0 113
= 261 4023
refl 214
law 4025
subst 4024 113 8 320 4026
subst 4016 4017 11 4022 4027
intro 4028
intro 4029
gen 4030
gen 4031
gen 4032
gen 4033
mp 221 4015 4034
intro 4035
imp 188 95
spec 206 0 320
spec 205 8 4038
mp 4037 4039 320
mp 196 320 4040
intro 4041
dne 4042
intro 4043
gen 4044
gen 4045
mp 211 4036 4046
intro 4047
= 0 8
imp 4049 95
spec 199 0 320
spec 198 8 4051
imp 122 95
= 11 113
imp 4054 95
all 4055
imp 4056 95
imp 4053 4057
spec 190 8 320
spec 4058 0 4059
mp 184 4060 320
mp 188 4052 4061
imp 213 122
spec 111 8 320
spec 4063 0 4064
refl 0
law 4066
subst 4049 0 8 320 4067
mp 105 4065 4068
mp 109 320 4069
intro 4070
mp 4050 4062 4071
intro 4072
gen 4073
gen 4074
mp 207 4048 4075
intro 4076
s 113
+ 4078 0
= 4079 20
imp 4080 95
all 4081
imp 4082 95
spec 182 0 320
mp 176 4084 320
s 128
+ 4086 0
= 4087 113
imp 4088 95
all 4089
imp 4090 95
spec 4089 0 320
+ 4086 8
= 4093 0
= 0 113
= 0 134
refl 136
law 4097
subst 4096 136 20 320 4098
refl 20
law 4100
subst 4095 20 136 4099 4101
= 4093 129
= 0 20
refl 8
law 4105
subst 4104 8 177 320 4106
+ 57 4023
+ 113 177
+ 128 9
= 0 4110
= 4110 0
+ 113 222
+ 57 8
+ 128 4114
= 4115 0
+ 57 114
+ 128 8
+ 57 4118
= 4119 222
= 129 3742
spec 18 113 320
spec 4121 0 4122
refl 4117
law 4124
subst 4120 114 4023 4123 4125
+ 128 222
+ 57 129
= 4127 4128
+ 240 11
+ 8 3613
= 4130 4131
all 4132
spec 37 113 320
spec 4133 57 4134
spec 4129 0 4135
subst 4116 4117 4108 4126 4136
= 4110 129
refl 4109
law 4139
subst 4138 177 222 4012 4140
subst 4112 4113 4108 4137 4141
subst 4111 4109 4108 4142 4140
+ 1490 0
+ 57 128
+ 4145 8
= 4146 0
+ 4145 0
= 4148 4128
+ 4114 0
+ 57 11
= 4150 4151
all 4152
spec 26 57 320
spec 4153 113 4154
spec 4149 0 4155
subst 4147 4117 4108 4126 4156
= 4093 16
= 4086 0
+ 113 57
spec 4121 57 4122
+ 128 57
= 0 4162
= 4162 0
+ 113 1
s 4165
+ 128 1
s 4167
= 4168 177
add0 113
law 4170
refl 4166
law 4172
subst 4169 4165 113 4171 4173
addS 113 1
law 4175
subst 4164 4166 4078 4174 4176
refl 4160
law 4178
subst 4163 4160 4078 4177 4179
subst 4159 4160 1490 4161 4180
refl 4079
law 4182
subst 4158 4078 1490 4181 4183
subst 4094 4144 4108 4157 4184
subst 4094 4108 4109 4143 4185
subst 4103 177 8 4107 4186
subst 4094 136 20 4102 4187
mp 4080 4092 4188
intro 4189
mp 4091 320 4190
intro 4191
gen 4192
mp 180 4085 4193
intro 4194
dne 4195
mp 4083 320 4196
intro 4197
= 113 114
subst 4049 0 1 320 4067
= 0 4165
+ 20 1
add0 20
law 4203
refl 4202
law 4205
subst 4201 4202 20 4204 4206
subst 4199 1 0 4200 4207
subst 1824 28 8 320 4208
mp 40 320 4209
intro 4210
dne 4211
mp 4083 320 4212
intro 4213
mp 176 4198 4214
intro 4215
dne 4216
mp 4083 320 4217
intro 4218
gen 4219
mp 108 320 4220
intro 4221
dne 4222
intro 4223
intro 4224
gen 4225
gen 4226
mp 200 4077 4227
intro 4228
= 11 160
imp 4230 95
all 4231
imp 4232 95
imp 208 4233
all 4234
imp 190 4235
all 4236
imp 103 95
= 11 1
imp 4239 95
all 4240
imp 4241 95
imp 4238 4242
all 4243
ind 190
spec 103 0 320
mp 103 320 4246
intro 4247
dne 4248
intro 4249
gen 4250
mp 4244 4245 4251
= 28 4078
imp 4253 95
all 4254
imp 4255 95
= 11 4086
imp 4257 95
all 4258
imp 4259 95
spec 167 0 320
spec 166 20 4261
= 129 8
imp 4263 95
all 4264
imp 4265 95
imp 4266 95
= 11 128
imp 4268 95
all 4269
imp 4270 95
imp 4267 4271
spec 4272 0 320
= 4087 8
imp 4274 95
all 4275
imp 4276 95
= 4087 9
imp 4278 95
all 4279
imp 4280 95
imp 4266 4281
spec 167 20 320
spec 4282 0 4283
mp 122 4284 320
subst 4277 177 8 4107 4285
mp 4083 320 4286
intro 4287
mp 4053 4273 4288
mp 4057 4262 4289
subst 4260 177 8 4107 4290
mp 4256 320 4291
intro 4292
gen 4293
mp 180 4085 4294
intro 4295
dne 4296
mp 4233 320 4297
intro 4298
= 11 4078
imp 4300 95
all 4301
imp 4302 95
spec 103 9 320
subst 4303 1 0 4200 4304
mp 4233 320 4305
intro 4306
mp 176 4299 4307
intro 4308
dne 4309
intro 4310
gen 4311
intro 4312
gen 4313
mp 4237 4252 4314
mp 191 4229 4315
intro 4316
= 177 1
imp 4318 95
= 9 177
imp 4320 95
all 4321
imp 4322 95
imp 4319 4323
imp 182 4324
all 4325
= 1 1
imp 4327 95
= 1 177
imp 4329 95
all 4330
imp 4331 95
imp 4328 4332
ind 182
refl 1
law 4335
mp 4327 320 4336
intro 4337
dne 4338
intro 4339
mp 4333 4334 4340
= 177 177
spec 4321 0 320
refl 177
law 4344
mp 4342 4343 4345
intro 4346
intro 4347
intro 4348
gen 4349
mp 4326 4341 4350
mp 183 4317 4351
intro 4352
nz 0
law 4354
+ 8 177
= 4356 1848
+ 0 9
= 4358 2
= 9 1
imp 4359 4360
+ 0 160
= 4362 16
= 160 8
imp 4363 4364
all 4365
spec 49 177 320
spec 4366 1 4367
spec 4361 8 4368
+ 20 9
= 4370 0
+ 160 8
= 4372 0
= 0 4202
refl 1848
law 4375
subst 4374 1848 8 1850 4376
subst 4373 8 1848 4377 320
+ 57 16
= 0 4372
+ 1551 8
= 4381 0
+ 57 21
= 4383 222
= 28 45
spec 18 8 320
spec 4385 0 4386
refl 4151
law 4388
subst 4384 11 16 4387 4389
+ 1551 0
+ 57 28
= 4391 4392
spec 4153 8 4154
spec 4393 0 4394
subst 4382 4151 4379 4390 4395
= 4372 16
= 160 0
spec 4385 57 4386
+ 20 57
= 0 4400
= 4400 0
s 4202
= 4403 177
refl 4001
law 4405
subst 4404 1848 8 1850 4406
addS 8 1
law 4408
subst 4402 4001 9 4407 4409
refl 3997
law 4411
subst 4401 3997 9 4410 4412
subst 4398 3997 4114 4399 4413
refl 10
law 4415
subst 4397 9 4114 4414 4416
subst 4373 4150 4379 4396 4417
subst 4380 10 4379 4418 4416
+ 8 222
+ 20 4114
= 4421 0
+ 20 222
= 4423 4392
+ 113 11
+ 8 114
= 4425 4426
all 4427
spec 37 8 320
spec 4428 57 4429
spec 4424 0 4430
subst 4422 4151 4379 4390 4431
= 4370 28
refl 4356
law 4434
subst 4433 177 222 4012 4435
subst 4371 4420 4379 4432 4436
subst 4371 4379 10 4419 4437
subst 4371 10 1848 4378 4438
mp 4357 4369 4439
mp 4318 4355 4440
mp 95 320 4441
intro 4442
gen 4443
mp 171 320 4444
intro 4445
dne 4446
intro 4447
gen 4448
mp 174 4353 4449
intro 4450
= 4079 160
imp 4452 95
all 4453
imp 4454 95
spec 4453 0 320
+ 4078 8
= 4457 177
= 0 136
refl 28
law 4460
subst 4459 28 8 320 4461
subst 4104 8 28 4462 4106
= 4457 0
+ 57 45
s 28
s 136
= 0 4467
= 4467 0
+ 45 57
+ 8 113
+ 4471 57
= 4472 0
+ 0 1551
= 4420 4151
spec 37 0 320
spec 36 57 4476
spec 4475 20 4477
+ 0 4400
+ 8 4160
= 4480 11
= 114 4023
spec 18 20 320
spec 4482 57 4483
refl 4479
law 4485
subst 4481 4400 1551 4484 4486
+ 4471 0
= 4488 4426
spec 26 0 320
spec 25 20 4490
spec 4489 57 4491
subst 4473 4479 4474 4487 4492
subst 4473 4474 4465 4478 4493
s 45
= 0 4472
+ 45 1
s 4497
+ 4471 1
s 4499
= 4500 177
add0 45
law 4502
refl 4498
law 4504
subst 4501 4497 45 4503 4505
addS 45 1
law 4507
subst 4473 4498 4495 4506 4508
refl 4470
law 4510
subst 4496 4470 4495 4509 4511
= 4467 177
spec 4482 0 4483
refl 4466
law 4515
subst 4513 28 45 4514 4516
subst 4469 4495 4470 4512 4517
subst 4469 4470 4465 4494 4518
subst 4468 4466 4465 4519 4516
+ 1490 8
= 4521 0
+ 57 136
= 4523 222
refl 4392
law 4525
subst 4524 28 45 4514 4526
= 4144 4117
spec 4153 20 4154
spec 4528 0 4529
subst 4522 4392 4465 4527 4530
= 4457 16
= 4078 0
= 0 4160
= 4160 0
= 4166 177
refl 4403
law 4537
subst 4536 4202 20 4204 4538
addS 20 1
law 4540
subst 4535 4403 160 4539 4541
refl 4400
law 4543
subst 4534 4400 160 4542 4544
subst 4533 4400 1551 4484 4545
refl 161
law 4547
subst 4532 160 1551 4546 4548
subst 4464 4391 4465 4531 4549
subst 4464 4465 4466 4520 4550
subst 4458 28 8 4463 4551
mp 162 4456 4552
intro 4553
mp 4455 320 4554
intro 4555
gen 4556
mp 108 320 4557
intro 4558
dne 4559
intro 4560
gen 4561
gen 4562
mp 168 4451 4563
intro 4564
+ 243 0
= 4566 147
imp 4567 95
all 4568
imp 4569 95
+ 3782 0
= 4571 243
imp 4572 95
all 4573
imp 4574 95
* 8 113
+ 4576 245
+ 243 4577
= 4578 147
spec 4573 4577 320
* 20 128
+ 4581 70
+ 3782 4582
= 4583 3962
+ 240 8
= 0 240
+ 258 20
= 0 4587
refl 4585
law 4589
subst 4588 4585 128 320 4590
refl 128
law 4592
subst 4586 128 4585 4591 4593
* 4587 8
+ 4581 4595
+ 3782 4596
* 4587 0
= 4597 4598
= 0 4118
refl 114
law 4601
subst 4600 114 20 320 4602
subst 4095 20 114 4603 4101
= 4597 0
+ 4576 3799
+ 3586 4606
+ 70 4607
* 4585 114
* 4587 4118
= 0 4610
= 4610 0
+ 8 240
* 4613 4023
+ 20 258
+ 8 128
* 4615 4616
= 4617 0
+ 70 4576
+ 3586 3799
+ 4619 4620
+ 3956 4581
* 128 258
+ 3594 4623
+ 4622 4624
= 4625 0
+ 4576 4620
+ 70 4627
+ 4581 4624
+ 3956 4629
+ 3956 0
= 4630 4631
+ 4581 3634
+ 4581 0
+ 3594 4634
= 4633 4635
+ 3799 11
+ 3799 0
+ 8 4638
= 4637 4639
all 4640
spec 37 4576 320
spec 4641 3586 4642
spec 4636 3799 4643
refl 4628
law 4645
subst 4632 4627 4607 4644 4646
+ 4622 0
+ 3956 4634
= 4648 4649
+ 3957 8
+ 4651 0
+ 3957 11
= 4652 4653
all 4654
spec 26 70 320
spec 4655 4576 4656
spec 4650 4620 4657
subst 4626 4628 4608 4647 4658
* 8 4023
* 240 4023
+ 4660 4661
* 20 4616
* 258 4616
+ 4663 4664
= 4665 0
+ 4619 4661
+ 4622 4664
= 4668 4648
= 4664 0
+ 265 243
+ 3562 3782
= 4672 0
+ 3586 243
+ 3594 3782
= 4675 3634
refl 4674
law 4677
subst 4676 243 3799 3808 4678
= 4672 3812
refl 4671
law 4681
subst 4680 265 3586 3648 4682
subst 4673 4674 4620 4679 4683
* 258 11
+ 3562 263
= 4685 4686
spec 3928 0 3929
spec 4687 113 4688
subst 4670 4671 4620 4684 4689
refl 4667
law 4691
subst 4669 4661 4620 4690 4692
+ 0 4664
= 4665 4694
= 4663 0
+ 65 4576
+ 75 4581
+ 0 4581
= 4698 4699
* 0 20
= 76 4701
spec 72 8 320
spec 4702 0 4703
refl 4697
law 4705
subst 4700 65 70 4704 4706
* 113 11
* 113 0
+ 149 4709
= 4708 4710
all 4711
spec 80 8 320
spec 4712 0 4713
spec 78 113 4714
subst 4696 4697 4619 4707 4715
refl 4662
law 4717
subst 4695 4660 4619 4716 4718
subst 4666 4667 4621 4693 4719
* 4615 0
+ 76 263
= 4721 4722
* 136 0
+ 4709 65
= 4724 4725
all 4726
spec 86 8 320
spec 4727 240 4728
spec 4723 4023 4729
subst 4618 4662 4621 4720 4730
subst 4618 4621 4608 4659 4731
* 4613 114
* 4615 4118
= 4734 4721
refl 4733
law 4736
subst 4735 114 4023 4123 4737
* 0 4118
= 4610 4739
+ 0 258
= 3716 4741
spec 18 240 320
spec 4742 8 4743
refl 4609
law 4745
subst 4740 4585 4613 4744 4746
subst 4612 4733 4614 4738 4747
subst 4612 4614 4608 4732 4748
subst 4611 4609 4608 4749 4746
+ 3586 4576
+ 70 4751
+ 3799 4752
+ 3594 4581
+ 3956 4754
+ 4623 4755
= 4756 0
+ 3799 4751
+ 70 4758
+ 4623 4754
+ 3956 4760
= 4761 4631
= 4760 0
+ 3799 4576
+ 3586 4764
+ 4623 4581
+ 3594 4766
= 4767 3634
+ 4623 0
+ 0 4623
= 4769 4770
spec 18 3799 320
spec 4771 4576 4772
refl 4765
law 4774
subst 4768 4764 4606 4773 4775
+ 4623 3634
+ 3594 4769
= 4777 4778
* 240 3559
+ 4780 11
+ 4780 0
+ 8 4782
= 4781 4783
all 4784
spec 37 3799 320
spec 4785 3586 4786
spec 4779 4576 4787
subst 4763 4765 4607 4776 4788
refl 4759
law 4790
subst 4762 4758 4607 4789 4791
+ 4623 4631
+ 3956 4769
= 4793 4794
spec 4785 70 4786
spec 4795 4751 4796
subst 4757 4759 4608 4792 4797
* 4585 0
+ 4576 4799
+ 3799 4800
+ 4623 4596
= 4802 4769
= 4596 0
+ 70 3586
+ 4576 4805
+ 3956 3594
+ 4581 4807
= 4808 0
+ 4576 3586
+ 70 4810
+ 4581 3594
+ 3956 4812
= 4813 4631
= 4634 4699
spec 18 4576 320
spec 4815 3586 4816
refl 4811
law 4818
subst 4814 4810 4751 4817 4819
+ 4581 4631
= 4821 4649
spec 4641 70 4642
spec 4822 3586 4823
subst 4809 4811 4752 4820 4824
= 4596 4634
= 4595 0
* 4613 0
* 4615 8
= 4829 0
+ 65 265
+ 75 3562
= 4832 0
+ 70 265
+ 3956 3562
= 4835 4631
refl 4834
law 4837
subst 4836 265 3586 3648 4838
+ 0 3562
= 4832 4840
refl 4831
law 4842
subst 4841 65 70 4704 4843
subst 4833 4834 4805 4839 4844
spec 4723 0 4729
subst 4830 4831 4805 4845 4846
= 4595 70
refl 4799
law 4849
subst 4848 4585 4613 4744 4850
subst 4827 4828 4805 4847 4851
refl 4800
law 4853
subst 4826 4799 4805 4852 4854
subst 4804 4806 4752 4825 4855
refl 4801
law 4857
subst 4803 4800 4752 4856 4858
+ 0 4596
= 4597 4860
+ 243 4800
refl 4862
law 4863
subst 4861 243 3799 3808 4864
subst 4605 4801 4753 4859 4865
subst 4605 4753 4608 4798 4866
subst 4605 4608 4609 4750 4867
subst 4599 114 20 4604 4868
subst 4584 4585 128 4594 4869
mp 4579 4580 4870
intro 4871
mp 4575 320 4872
intro 4873
gen 4874
mp 117 320 4875
intro 4876
dne 4877
mp 4570 320 4878
intro 4879
gen 4880
mp 132 320 4881
intro 4882
dne 4883
intro 4884
intro 4885
gen 4886
gen 4887
gen 4888
gen 4889
mp 159 4565 4890
intro 4891
+ 240 113
+ 4893 0
= 4894 134
imp 4895 95
all 4896
imp 4897 95
+ 258 128
+ 4899 0
= 4900 4893
imp 4901 95
all 4902
imp 4903 95
+ 4893 11
= 4905 134
spec 4902 11 320
+ 4899 21
= 4908 4023
+ 4587 0
= 4908 4910
= 4908 0
+ 113 240
+ 8 4913
+ 0 4914
+ 4585 114
+ 4587 4118
= 0 4917
= 4917 0
+ 4613 4023
+ 4615 4616
= 4921 0
+ 0 4913
+ 8 4923
spec 4428 0 4429
spec 35 4913 4925
+ 240 4023
+ 8 4927
+ 258 4616
+ 20 4929
= 4930 28
= 4929 0
+ 0 4893
+ 8 4899
= 4934 11
spec 4742 113 4743
refl 4933
law 4937
subst 4935 4893 4913 4936 4938
+ 3559 11
+ 8 3666
= 4940 4941
all 4942
spec 37 240 320
spec 4943 0 4944
spec 3718 113 4945
subst 4932 4933 4923 4939 4946
refl 4928
law 4948
subst 4931 4927 4923 4947 4949
+ 4615 0
+ 20 3716
= 4951 4952
+ 136 0
= 4954 4425
all 4955
spec 26 8 320
spec 4956 240 4957
spec 4953 4023 4958
subst 4922 4928 4924 4950 4959
subst 4922 4924 4915 4926 4960
+ 4613 114
+ 4615 4118
= 4963 4951
refl 4962
law 4965
subst 4964 114 4023 4123 4966
+ 0 4118
= 4917 4968
refl 4916
law 4970
subst 4969 4585 4613 4744 4971
subst 4919 4962 4920 4967 4972
subst 4919 4920 4915 4961 4973
subst 4918 4916 4915 4974 4971
+ 4913 16
+ 128 258
+ 4977 4017
= 4978 0
+ 0 4613
+ 113 4980
+ 8 4615
+ 128 4982
= 4983 0
+ 113 4613
+ 0 4985
+ 128 4615
+ 8 4987
= 4988 11
+ 128 28
+ 20 129
= 4990 4991
spec 4133 8 4134
spec 4992 240 4993
refl 4986
law 4995
subst 4989 4985 4914 4994 4996
+ 128 11
+ 8 129
= 4998 4999
spec 4133 0 4134
spec 5000 4613 5001
subst 4984 4986 4915 4997 5002
+ 240 16
+ 113 5004
+ 258 4017
+ 128 5006
= 5007 129
= 5006 0
+ 0 4585
+ 8 4587
= 5011 11
refl 5010
law 5013
subst 5012 4585 4613 4744 5014
spec 3718 8 4945
subst 5009 5010 4980 5015 5016
refl 5005
law 5018
subst 5008 5004 4980 5017 5019
+ 4977 0
+ 128 3716
= 5021 5022
+ 4585 0
= 5024 4130
all 5025
spec 26 113 320
spec 5026 240 5027
spec 5023 16 5028
subst 4979 5005 4981 5020 5029
subst 4979 4981 4915 5003 5030
+ 4913 11
+ 4977 21
= 5033 5021
refl 5032
law 5035
subst 5034 11 16 4387 5036
+ 0 21
= 4908 5038
refl 4905
law 5040
subst 5039 4893 4913 4936 5041
subst 4912 5032 4976 5037 5042
subst 4912 4976 4915 5031 5043
subst 4912 4915 4916 4975 5044
subst 4911 114 20 4604 5045
subst 4909 4585 128 4594 5046
mp 4906 4907 5047
intro 5048
mp 4904 320 5049
intro 5050
gen 5051
mp 117 320 5052
intro 5053
dne 5054
mp 4898 320 5055
intro 5056
gen 5057
mp 132 320 5058
intro 5059
dne 5060
intro 5061
intro 5062
gen 5063
gen 5064
gen 5065
gen 5066
mp 146 4892 5067
intro 5068
= 129 20
imp 5070 95
all 5071
imp 5072 95
= 3613 113
imp 5074 95
all 5075
imp 5076 95
= 4998 20
spec 5075 11 320
+ 240 21
= 5080 0
= 5080 16
= 0 128
+ 240 20
= 0 5084
refl 4118
law 5086
subst 5085 4118 113 320 5087
refl 113
law 5089
subst 5083 113 4118 5088 5090
+ 0 4616
+ 4118 0
+ 5084 8
= 0 5094
= 5094 0
+ 4616 0
+ 20 240
+ 5098 8
= 5099 0
+ 8 3742
spec 35 128 4925
+ 20 4585
= 5103 28
spec 3615 0 3616
refl 4999
law 5106
subst 5104 129 3742 5105 5107
+ 5098 0
+ 20 3613
= 5109 5110
spec 4956 128 4957
spec 5111 0 5112
subst 5100 4999 5101 5108 5113
subst 5100 5101 5092 5102 5114
= 5094 16
spec 3615 8 3616
refl 5093
law 5118
subst 5116 4118 4616 5117 5119
subst 5096 5097 5092 5115 5120
subst 5095 5093 5092 5121 5119
+ 128 16
+ 240 4017
= 5124 0
+ 8 5084
= 5126 11
refl 4968
law 5128
subst 5127 4118 4616 5117 5129
spec 3719 0 3720
spec 4132 8 5131
subst 5125 4968 5092 5130 5132
= 5080 3613
refl 4998
law 5135
subst 5134 11 16 4387 5136
subst 5081 5123 5092 5133 5137
subst 5081 5092 5093 5122 5138
subst 5082 4118 113 5091 5139
subst 5081 114 20 4604 5140
mp 5078 5079 5141
intro 5142
mp 5077 320 5143
intro 5144
gen 5145
mp 117 320 5146
intro 5147
dne 5148
mp 5073 320 5149
intro 5150
gen 5151
mp 117 320 5152
intro 5153
dne 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
mp 127 5069 5160
intro 5161
= 1848 0
spec 107 1 320
= 4202 0
subst 5165 8 0 320 1850
mp 5163 5164 5166
intro 5167
intro 5168
gen 5169
gen 5170
mp 112 5162 5171
intro 5172
spec 101 0 320
mp 6 5174 3979
intro 5175
gen 5176
mp 104 5173 5177
intro 5178
spec 96 1 320
mp 3 5180 924
intro 5181
gen 5182
mp 99 5179 5183
intro 5184
* 75 177
* 8 177
* 20 5187
= 5186 5188
imp 90 5189
all 5190
* 65 1
* 8 51
= 5192 5193
ind 90
* 75 1
= 5196 0
= 1 0
* 8 1
* 20 1
= 5200 76
= 0 5199
mul0 0
law 5203
refl 51
law 5205
subst 5202 51 1 5204 5206
refl 5199
law 5208
subst 5201 1 51 5207 5209
= 0 5200
mul0 8
law 5212
subst 5211 5199 1 5213 5209
subst 5198 5199 5193 5210 5214
mul0 65
law 5216
subst 5197 1 5193 5215 5217
mp 5194 5195 5218
* 232 9
= 5220 0
+ 88 75
* 232 8
+ 5223 232
= 5224 0
+ 89 75
* 113 75
+ 5227 232
= 5228 0
+ 65 8
* 20 5230
+ 75 20
* 113 5232
= 5233 4709
* 20 9
= 0 5235
mulS 8 0
law 5237
refl 5187
law 5239
subst 5236 5187 5230 5238 5240
refl 5231
law 5242
subst 5234 5230 5187 5241 5243
= 0 5233
+ 75 0
* 113 5246
+ 5227 4709
= 5247 5248
* 128 11
* 128 8
+ 5251 245
= 5250 5252
all 5253
spec 80 20 320
spec 5254 65 5255
spec 5249 8 5256
subst 5245 5231 5226 5257 5243
subst 5229 5231 5188 5244 5258
+ 0 232
= 5224 5260
refl 5222
law 5262
subst 5261 88 89 320 5263
subst 5225 5226 5188 5259 5264
mulS 75 0
law 5266
subst 5221 5222 5188 5265 5267
intro 5268
gen 5269
mp 5191 5219 5270
gen 5271
gen 5272
mp 93 5185 5273
intro 5274
* 214 8
= 5276 0
* 0 21
* 8 214
= 5279 0
+ 4701 70
+ 4576 3956
= 5282 0
+ 76 70
+ 149 3956
= 5285 3575
spec 72 0 320
spec 71 8 5287
refl 5284
law 5289
subst 5286 70 65 5288 5290
+ 0 3956
= 5282 5292
spec 71 20 5287
refl 5281
law 5295
subst 5293 4701 76 5294 5296
subst 5283 5284 83 5291 5297
* 8 114
+ 4576 65
= 5299 5300
spec 80 0 320
spec 79 20 5302
spec 5301 8 5303
subst 5280 5281 83 5298 5304
* 214 0
* 0 214
= 5306 5307
spec 72 21 320
spec 5308 0 5309
subst 5277 5278 83 5305 5310
gen 5311
gen 5312
gen 5313
mp 87 5275 5314
intro 5315
* 20 4356
* 20 177
+ 75 5318
= 5317 5319
imp 78 5320
all 5321
* 8 2
+ 65 5199
= 5323 5324
ind 78
* 20 1848
= 5327 0
= 75 0
+ 65 1
+ 75 1
= 5331 5246
refl 5330
law 5333
subst 5332 1 5199 5214 5334
= 0 5331
add0 65
law 5337
subst 5336 5330 65 5338 5334
subst 5329 5330 5324 5335 5339
= 5327 76
refl 5323
law 5342
subst 5341 2 0 924 5343
subst 5328 65 5324 5340 5344
mp 5325 5326 5345
* 113 4370
= 5347 0
* 20 12
s 21
* 113 5350
= 5351 0
+ 74 20
* 113 21
+ 5354 113
= 5355 0
+ 77 20
+ 232 149
+ 5358 113
= 5359 0
+ 76 20
+ 75 5361
+ 149 113
+ 232 5363
+ 232 0
= 5364 5365
* 113 9
= 0 5367
mulS 20 0
law 5369
refl 5318
law 5371
subst 5368 5318 5361 5370 5372
refl 5362
law 5374
subst 5366 5361 5318 5373 5375
+ 5358 0
+ 232 3575
= 5377 5378
+ 3954 8
+ 5380 0
+ 3954 11
= 5381 5382
all 5383
spec 26 75 320
spec 5384 76 5385
spec 5379 20 5386
subst 5360 5362 5319 5376 5387
= 5355 4023
refl 5353
law 5390
subst 5389 74 77 320 5391
subst 5356 5357 5319 5388 5392
mulS 20 11
law 5394
subst 5352 5353 5319 5393 5395
= 5347 4709
addS 8 0
law 5398
refl 5317
law 5400
subst 5397 4356 12 5399 5401
subst 5348 5349 5319 5396 5402
intro 5403
gen 5404
mp 5322 5346 5405
gen 5406
gen 5407
mp 81 5316 5408
intro 5409
* 177 8
= 5187 5411
imp 71 5412
all 5413
= 51 54
ind 71
= 5199 0
= 0 439
refl 54
law 5419
subst 5418 54 1 1862 5420
subst 5417 1 54 5421 5204
mp 5415 5416 5422
= 5235 0
= 5232 0
+ 70 8
* 9 20
= 0 5427
spec 68 0 320
spec 67 8 5429
refl 5411
law 5431
subst 5428 5411 5426 5430 5432
= 5232 45
refl 5230
law 5435
subst 5434 65 70 320 5436
subst 5425 5426 5411 5433 5437
subst 5424 5230 5411 5438 5238
intro 5439
gen 5440
mp 5414 5423 5441
gen 5442
mp 73 5410 5443
intro 5444
* 9 177
+ 5187 177
= 5446 5447
imp 67 5448
all 5449
* 177 1
+ 51 1
= 5451 5452
ind 67
* 9 1
= 5455 0
+ 5199 1
= 0 5457
add0 51
law 5459
refl 5452
law 5461
subst 5458 5452 51 5460 5462
subst 5198 51 5452 5463 5207
mul0 177
law 5465
subst 5456 1 5452 5464 5466
mp 5453 5454 5467
* 160 9
= 5469 0
+ 64 9
* 160 8
+ 5472 160
= 5473 0
+ 66 9
+ 75 8
+ 5476 160
= 5477 0
+ 66 8
s 5479
+ 5476 20
s 5481
= 5482 0
+ 5230 0
s 5484
+ 5232 8
s 5486
= 5487 0
+ 5230 177
+ 5232 9
= 5490 4358
refl 5489
law 5492
subst 5491 5230 5187 5241 5493
= 0 5490
addS 5230 0
law 5496
subst 5495 5489 5485 5497 5493
subst 5488 5489 5447 5494 5498
= 5482 177
+ 5476 0
+ 5246 8
= 5501 5502
+ 232 8
+ 5504 0
+ 5365 8
= 5505 5506
all 5507
spec 32 65 320
spec 5508 0 5509
spec 5503 8 5510
refl 5480
law 5512
subst 5500 5479 5484 5511 5513
subst 5483 5485 5447 5499 5514
addS 66 8
law 5516
subst 5478 5480 5447 5515 5517
= 5473 4362
refl 5471
law 5520
subst 5519 64 66 320 5521
subst 5474 5475 5447 5518 5522
mulS 9 0
law 5524
subst 5470 5471 5447 5523 5525
intro 5526
gen 5527
mp 5450 5468 5528
gen 5529
mp 69 5445 5530
intro 5531
* 57 177
= 5533 177
imp 62 5534
all 5535
* 57 1
= 5537 1
ind 62
mul0 57
law 5540
mp 5538 5539 5541
* 57 9
= 5543 0
+ 61 57
+ 919 57
= 5546 0
s 1788
s 1726
= 5549 0
s 61
s 919
= 5552 177
refl 5551
law 5554
subst 5553 61 0 320 5555
= 5549 177
add0 61
law 5558
refl 5548
law 5560
subst 5557 1788 61 5559 5561
subst 5550 5551 177 5556 5562
addS 61 1
law 5564
subst 5547 5548 177 5563 5565
mulS 57 0
law 5567
subst 5544 5545 177 5566 5568
intro 5569
gen 5570
mp 5536 5542 5571
mp 63 5532 5572
intro 5573
* 8 57
= 5575 0
+ 51 0
+ 5199 8
= 5578 0
= 5578 16
refl 5577
law 5581
subst 5580 51 1 5204 5582
subst 5579 5 0 3979 5583
mulS 0 1
law 5585
subst 5576 5577 0 5584 5586
gen 5587
mp 60 5574 5588
intro 5589
* 1 177
= 5591 1
imp 55 5592
all 5593
* 1 1
= 5595 1
ind 55
mul0 1
law 5598
mp 5596 5597 5599
* 1 9
= 5601 0
= 440 0
add0 54
law 5604
subst 5603 54 1 320 5605
mulS 1 0
law 5607
subst 5602 535 1 5606 5608
intro 5609
gen 5610
mp 5594 5600 5611
mp 56 5590 5612
intro 5613
gen 5204
mp 53 5614 5615
intro 5616
= 114 28
= 113 20
imp 5618 5619
= 129 11
= 128 8
imp 5621 5622
all 5623
spec 43 20 320
spec 5624 8 5625
spec 5620 0 5626
= 136 0
= 4471 0
spec 17 8 3995
subst 5629 16 11 5630 320
subst 5628 45 11 5631 4514
mp 39 5627 5632
intro 5633
gen 5634
gen 5635
gen 5636
mp 50 5617 5637
intro 5638
+ 20 177
= 5640 4356
imp 5641 40
imp 41 5642
all 5643
= 1848 2
imp 5645 105
ind 41
subst 5165 2 0 924 320
subst 213 1848 0 5648 4377
intro 5649
mp 5646 5647 5650
= 4466 12
inj 28 11
law 5653
+ 113 9
= 5655 0
subst 5656 4356 12 5399 320
= 0 5655
addS 20 0
law 5659
refl 5640
law 5661
subst 5658 5640 4466 5660 5662
subst 4469 5640 12 5657 5663
mp 5652 5654 5664
mp 39 320 5665
intro 5666
intro 5667
gen 5668
mp 5644 5651 5669
gen 5670
gen 5671
mp 44 5639 5672
intro 5673
+ 113 21
= 5675 0
+ 214 8
= 5677 0
+ 4017 0
+ 4018 0
+ 20 114
= 5680 5681
spec 4956 20 4957
spec 5682 0 5683
= 5677 16
spec 4482 8 4483
refl 22
law 5687
subst 5685 21 4017 5686 5688
subst 5678 5679 34 5684 5689
= 0 5677
+ 214 0
+ 113 28
= 5692 5693
= 5093 4998
all 5695
spec 26 20 320
spec 5696 8 5697
spec 5694 0 5698
subst 5691 22 23 5699 5688
subst 5676 22 34 5690 5700
gen 5701
gen 5702
gen 5703
mp 38 5674 5704
intro 5705
+ 20 16
+ 136 20
= 0 5708
spec 5696 0 5697
spec 4955 8 5710
refl 29
law 5712
subst 5709 29 5707 5711 5713
= 5675 114
refl 23
law 5716
subst 5715 11 16 4387 5717
subst 5676 5707 29 5714 5718
subst 5678 23 29 5719 5699
gen 5720
gen 5721
gen 5722
mp 33 5706 5723
intro 5724
+ 21 177
+ 20 4356
= 5726 5727
imp 24 5728
all 5729
+ 11 1
+ 8 2
= 5731 5732
ind 24
+ 21 1
= 5735 0
= 21 28
= 0 1848
refl 2
law 5739
subst 5738 2 0 924 5740
refl 11
law 5742
subst 5737 0 2 5741 5743
add0 11
law 5745
subst 5736 11 5732 5744 5746
mp 5733 5734 5747
+ 214 9
= 5749 0
s 22
s 5677
= 5752 0
s 23
s 5675
= 5755 0
+ 20 12
+ 113 5350
= 5758 114
= 0 4370
subst 5760 4356 12 5399 4435
refl 5757
law 5762
subst 5759 12 4356 5761 5763
= 0 5758
addS 20 11
law 5766
subst 5765 5757 5754 5767 5763
subst 5756 5757 5727 5764 5768
= 5752 177
refl 5751
law 5771
subst 5770 22 23 320 5772
subst 5753 5754 5727 5769 5773
addS 21 0
law 5775
subst 5750 5751 5727 5774 5776
intro 5777
gen 5778
mp 5730 5748 5779
gen 5780
gen 5781
mp 27 5725 5782
intro 5783
+ 177 8
= 4356 5785
imp 17 5786
all 5787
= 2 5
ind 17
= 0 1842
refl 5
law 5792
subst 5791 5 0 3979 5793
subst 5163 0 5 5794 924
mp 5789 5790 5795
= 5350 0
s 16
+ 9 20
= 0 5799
spec 14 0 320
spec 13 8 5801
refl 5785
law 5803
subst 5800 5785 5798 5802 5804
= 5350 177
refl 12
law 5807
subst 5806 11 16 320 5808
subst 5797 5798 5785 5805 5809
subst 4371 12 5785 5810 5399
intro 5811
gen 5812
mp 5788 5796 5813
gen 5814
mp 19 5784 5815
intro 5816
+ 9 177
s 4356
= 5818 5819
imp 13 5820
all 5821
+ 177 1
= 5823 4000
ind 13
+ 9 1
= 5826 0
subst 4320 0 2 5741 4345
add0 177
law 5829
subst 5827 177 4000 5828 5830
mp 5824 5825 5831
+ 160 9
= 5833 0
s 10
s 4372
= 5836 0
s 12
s 5350
= 5839 177
refl 5838
law 5841
subst 5840 12 4356 5761 5842
= 5836 177
refl 5835
law 5845
subst 5844 10 12 320 5846
subst 5837 5838 5819 5843 5847
addS 9 0
law 5849
subst 5834 5835 5819 5848 5850
intro 5851
gen 5852
mp 5822 5832 5853
gen 5854
mp 15 5817 5855
intro 5856
+ 1 177
= 5858 177
imp 6 5859
all 5860
ind 6
mp 1408 5862 931
+ 1 9
= 5864 0
s 5
s 1842
= 5867 177
refl 5866
law 5869
subst 5868 5 0 320 5870
addS 1 0
law 5872
subst 5865 5866 177 5871 5873
intro 5874
gen 5875
mp 5861 5863 5876
mp 7 5857 5877
intro 5878
gen 924
mp 4 5879 5880"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n2) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n2) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n2) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n2) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) :=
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
