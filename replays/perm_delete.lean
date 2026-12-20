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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
s 9
+ 15 1
s 0
v n4
* 17 18
s 19
= 16 20
imp 21 5
all 22
imp 23 5
v n5
* 1 20
+ 26 9
= 25 27
imp 28 5
all 29
imp 30 5
imp 31 5
imp 24 32
imp 33 5
+ 17 1
s 25
= 35 36
imp 37 5
all 38
imp 39 5
v n6
* 17 41
s 42
= 16 43
imp 44 5
all 45
imp 46 5
v n7
* 1 43
+ 49 9
= 48 50
imp 51 5
all 52
imp 53 5
imp 54 5
imp 47 55
imp 56 5
= 16 36
imp 58 5
all 59
imp 60 5
imp 57 61
imp 40 62
all 63
all 64
s 3
+ 66 1
s 41
= 67 68
imp 69 5
all 70
imp 71 5
= 35 68
imp 73 5
all 74
imp 75 5
* 66 48
s 77
= 16 78
imp 79 5
all 80
imp 81 5
v n8
* 1 78
+ 84 9
= 83 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 82 90
imp 91 5
* 17 48
s 93
= 16 94
imp 95 5
all 96
imp 97 5
* 1 94
+ 99 9
= 83 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
= 0 9
imp 107 108
imp 92 109
imp 76 110
imp 72 111
all 112
all 113
all 114
imp 115 5
imp 65 116
imp 117 5
= 35 48
imp 119 5
all 120
imp 121 5
* 17 3
s 123
= 16 124
imp 125 5
all 126
imp 127 5
* 1 124
+ 129 9
= 18 130
imp 131 5
all 132
imp 133 5
imp 134 5
imp 128 135
imp 136 5
= 16 48
imp 138 5
all 139
imp 140 5
imp 137 141
imp 122 142
all 143
all 144
= 67 83
imp 146 5
all 147
imp 148 5
= 35 83
imp 150 5
all 151
imp 152 5
* 66 18
s 154
= 16 155
imp 156 5
all 157
imp 158 5
* 1 155
+ 160 9
= 25 161
imp 162 5
all 163
imp 164 5
imp 165 5
imp 159 166
imp 167 5
imp 34 108
imp 168 169
imp 153 170
imp 149 171
all 172
all 173
all 174
imp 175 5
imp 145 176
imp 177 5
s 18
* 179 41
s 180
= 67 181
imp 182 5
all 183
imp 184 5
* 1 181
+ 186 3
= 48 187
imp 188 5
all 189
imp 190 5
imp 191 5
imp 185 192
imp 193 5
+ 179 1
v n9
= 195 196
imp 197 5
all 198
imp 199 5
* 179 25
s 201
= 67 202
imp 203 5
all 204
imp 205 5
* 1 202
+ 207 3
= 41 208
imp 209 5
all 210
imp 211 5
imp 212 5
imp 206 213
imp 214 5
= 195 83
imp 216 5
all 217
imp 218 5
= 9 3
imp 219 220
+ 83 1
= 222 18
imp 223 5
all 224
imp 225 5
= 9 66
imp 226 227
imp 228 5
imp 221 229
imp 230 5
v n10
* 17 232
s 233
= 16 234
imp 235 5
all 236
imp 237 5
v n11
* 1 234
+ 240 9
= 239 241
imp 242 5
all 243
imp 244 5
imp 245 5
imp 238 246
imp 247 5
= 67 48
imp 249 5
all 250
imp 251 5
= 1 0
imp 252 253
+ 48 1
= 255 3
imp 256 5
all 257
imp 258 5
= 1 17
imp 259 260
imp 261 5
imp 254 262
imp 263 5
imp 248 264
imp 231 265
imp 215 266
imp 200 267
all 268
all 269
all 270
all 271
imp 272 5
imp 194 273
imp 274 5
imp 275 5
imp 178 276
imp 277 5
imp 278 5
all 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 118 284
imp 34 285
imp 14 286
imp 8 287
all 288
all 289
all 290
all 291
all 292"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
= 562 519
imp 758 89
all 759
imp 760 89
= 5 112
imp 761 762
+ 519 1
= 764 127
imp 765 89
all 766
imp 767 89
= 5 283
imp 768 769
imp 770 89
imp 763 771
imp 772 89
= 665 512
imp 774 89
all 775
imp 776 89
= 1 17
imp 777 778
+ 512 1
= 780 112
imp 781 89
all 782
imp 783 89
= 1 168
imp 784 785
imp 786 89
imp 779 787
imp 788 89
imp 789 89
imp 732 790
imp 791 89
imp 792 89
imp 773 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 379 804
all 805
= 562 723
imp 807 89
all 808
imp 809 89
imp 810 762
+ 723 1
= 812 127
imp 813 89
all 814
imp 815 89
imp 816 769
imp 817 89
imp 811 818
imp 819 89
v n10
* 168 821
s 822
= 7 823
imp 824 89
all 825
imp 826 89
v n11
* 1 823
+ 829 5
= 828 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 827 835
imp 836 89
= 665 690
imp 838 89
all 839
imp 840 89
imp 841 778
+ 690 1
= 843 112
imp 844 89
all 845
imp 846 89
imp 847 785
imp 848 89
imp 842 849
imp 850 89
imp 851 89
imp 837 852
imp 853 89
imp 854 89
imp 820 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 325 863
imp 511 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 806 873
all 874
all 875
all 876
all 877
all 878
imp 186 89
imp 880 204
all 881
all 882
= 1 5
imp 740 884
= 1 6
imp 117 886
imp 887 89
imp 885 888
imp 889 89
imp 890 89
all 891
imp 892 89
all 893
all 894
imp 884 89
imp 423 104
imp 121 194
imp 898 89
imp 897 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 896 904
all 905
all 906
imp 778 89
imp 890 908
all 909
all 910
all 911
= 665 127
imp 913 89
all 914
imp 915 89
= 5 17
imp 916 917
= 5 168
imp 132 919
imp 920 89
imp 918 921
imp 922 89
= 665 5
imp 924 89
all 925
imp 926 89
imp 927 173
imp 173 927
imp 929 89
imp 928 930
imp 931 89
imp 923 932
imp 635 933
all 934
all 935
all 936
all 937
imp 916 778
imp 132 785
imp 940 89
imp 939 941
imp 942 89
imp 943 104
imp 923 944
all 945
all 946
all 947
all 948
imp 916 919
= 17 112
= 5 0
imp 951 952
= 562 112
imp 954 89
all 955
imp 956 89
imp 957 917
imp 958 89
imp 953 959
imp 960 89
imp 961 89
imp 950 962
imp 963 89
imp 916 785
imp 951 191
imp 957 778
imp 967 89
imp 966 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 104
imp 964 974
all 975
all 976
all 977
all 978
= 6 193
imp 423 980
= 6 0
imp 778 982
= 6 1
imp 927 984
imp 985 89
imp 983 986
imp 987 89
imp 988 89
imp 981 989
imp 990 89
imp 890 991
all 992
all 993
all 994
= 169 127
imp 996 89
all 997
imp 998 89
imp 999 884
= 128 17
imp 1001 89
all 1002
imp 1003 89
imp 1004 886
imp 1005 89
imp 1000 1006
imp 1007 89
imp 1008 37
imp 943 1009
all 1010
all 1011
all 1012
all 1013
* 561 690
s 1015
= 665 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 112
= 723 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
= 562 512
imp 1030 89
all 1031
imp 1032 89
imp 1033 762
= 780 127
imp 1035 89
all 1036
imp 1037 89
imp 1038 769
imp 1039 89
imp 1034 1040
imp 1041 89
= 665 364
imp 1043 89
all 1044
imp 1045 89
imp 1046 778
+ 364 1
= 1048 112
imp 1049 89
all 1050
imp 1051 89
imp 1052 785
imp 1053 89
imp 1047 1054
imp 1055 89
imp 837 1056
imp 1042 1057
imp 1029 1058
imp 761 1059
all 1060
all 1061
all 1062
all 1063
= 169 563
imp 1065 89
all 1066
imp 1067 89
= 7 563
imp 1069 89
all 1070
imp 1071 89
imp 732 1072
imp 1068 1073
all 1074
all 1075
s 512
= 665 1077
imp 1078 89
all 1079
imp 1080 89
= 169 1077
imp 1082 89
all 1083
imp 1084 89
* 283 723
s 1086
= 7 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 5
= 821 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
* 168 723
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 5
= 821 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 37
imp 1100 1116
imp 1085 1117
imp 1081 1118
all 1119
all 1120
all 1121
imp 1122 89
imp 1076 1123
imp 1124 89
= 7 364
imp 1126 89
all 1127
imp 1128 89
imp 528 1129
imp 511 1130
all 1131
all 1132
* 283 519
s 1134
= 7 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 5
= 690 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 699 37
imp 1148 1149
imp 683 1150
imp 777 1151
all 1152
all 1153
all 1154
imp 1155 89
imp 1133 1156
imp 1157 89
imp 1125 1158
imp 1064 1159
imp 264 1160
imp 375 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
imp 528 1072
imp 1068 1170
all 1171
all 1172
imp 1085 1150
imp 1081 1174
all 1175
all 1176
all 1177
imp 1178 89
imp 1173 1179
imp 1180 89
= 169 519
imp 1182 89
all 1183
imp 1184 89
= 562 690
imp 1186 89
all 1187
imp 1188 89
imp 1189 762
= 843 127
imp 1191 89
all 1192
imp 1193 89
imp 1194 769
imp 1195 89
imp 1190 1196
imp 1197 89
= 665 519
imp 1199 89
all 1200
imp 1201 89
imp 1202 778
= 764 112
imp 1204 89
all 1205
imp 1206 89
imp 1207 785
imp 1208 89
imp 1203 1209
imp 1210 89
imp 1211 89
imp 837 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 325 1223
imp 1185 1224
all 1225
all 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
= 7 127
imp 1233 89
all 1234
imp 1235 89
imp 1056 89
imp 732 1237
imp 1238 89
imp 1239 89
imp 1042 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1236 1251
all 1252
imp 1115 790
imp 1254 89
imp 1255 89
imp 773 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 379 1267
all 1268
* 168 828
s 1270
= 7 1271
imp 1272 89
all 1273
imp 1274 89
v n12
* 1 1271
+ 1277 5
= 1276 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1275 1283
imp 1284 89
imp 1285 852
imp 1286 89
imp 1287 89
imp 820 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 325 1296
imp 511 1297
all 1298
all 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1269 1306
imp 837 790
imp 1308 89
imp 1309 89
imp 1198 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 379 1321
all 1322
= 562 821
imp 1324 89
all 1325
imp 1326 89
imp 1327 762
+ 821 1
= 1329 127
imp 1330 89
all 1331
imp 1332 89
imp 1333 769
imp 1334 89
imp 1328 1335
imp 1336 89
* 168 1276
s 1338
= 7 1339
imp 1340 89
all 1341
imp 1342 89
v n13
* 1 1339
+ 1345 5
= 1344 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1343 1351
imp 1352 89
imp 1353 852
imp 1354 89
imp 1355 89
imp 1337 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 325 1364
imp 511 1365
all 1366
all 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1323 1374
all 1375
imp 1285 790
imp 1377 89
imp 1378 89
imp 773 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 379 1390
all 1391
* 168 1344
s 1393
= 7 1394
imp 1395 89
all 1396
imp 1397 89
v n14
* 1 1394
+ 1400 5
= 1399 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1398 1406
imp 1407 89
imp 1408 852
imp 1409 89
imp 1410 89
imp 820 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 325 1419
imp 511 1420
all 1421
all 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1392 1429
all 1430
all 1431
= 1344 725
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 722 1437
imp 1438 89
imp 1439 790
imp 1440 89
imp 1441 89
imp 773 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 379 1453
all 1454
v n15
= 1456 830
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 827 1461
imp 1462 89
imp 1463 852
imp 1464 89
imp 1465 89
imp 820 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 325 1474
imp 511 1475
all 1476
all 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1455 1484
all 1485
all 1486
all 1487
hyp
spec 878 127 1489
spec 1488 112 1490
spec 1432 5 1491
spec 1376 1 1492
spec 1307 17 1493
imp 1008 89
all 1495
imp 511 884
= 1048 17
imp 1498 89
all 1499
imp 1500 89
imp 1501 886
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
spec 894 17 1489
spec 1508 1 1509
+ 563 1
= 1511 519
imp 1512 89
all 1513
imp 1514 89
= 5 127
imp 1515 1516
= 764 364
imp 1518 89
all 1519
imp 1520 89
= 5 561
imp 1521 1522
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 1256
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 699 89
all 1538
imp 732 89
all 1540
imp 1541 89
= 821 318
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 307 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
all 1552
spec 335 512 1489
spec 1553 364 1554
spec 1542 1 1555
+ 1077 1
= 1557 690
imp 1558 89
all 1559
imp 1560 89
= 5 364
imp 1561 1562
= 843 512
imp 1564 89
all 1565
imp 1566 89
= 5 563
imp 1567 1568
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 1215
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1129 104
= 1048 5
imp 1585 89
all 1586
imp 1587 89
imp 1588 194
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1592 89
all 1593
= 1 112
imp 1595 89
= 1 127
imp 1597 89
= 7 512
imp 1599 89
all 1600
imp 1601 89
imp 1602 104
= 780 5
imp 1604 89
all 1605
imp 1606 89
imp 1607 194
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1598 1614
spec 906 112 1489
spec 1615 1 1616
imp 1046 917
imp 1052 919
imp 1619 89
imp 1618 1620
imp 1621 89
imp 1033 1595
= 1 283
imp 1038 1624
imp 1625 89
imp 1623 1626
imp 1627 89
= 1 364
imp 1629 89
imp 1628 1630
imp 1185 884
= 764 17
imp 1633 89
all 1634
imp 1635 89
imp 1636 886
imp 1637 89
imp 1632 1638
imp 1639 89
= 1 512
imp 1641 89
imp 1640 1642
all 1643
spec 911 127 1489
spec 1644 17 1645
spec 1631 5 1646
mp 1622 1647 1489
* 563 519
s 1649
= 562 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 127
= 690 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
= 562 685
imp 1664 89
all 1665
imp 1666 89
+ 691 127
= 690 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
= 1511 1077
imp 1676 89
all 1677
imp 1678 89
s 519
= 665 1680
imp 1681 89
all 1682
imp 1683 89
= 1557 1680
imp 1685 89
all 1686
imp 1687 89
* 283 690
s 1689
= 7 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 5
= 723 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
* 1077 690
s 1704
= 7 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 5
= 723 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
= 17 364
imp 1718 1719
imp 1703 1720
imp 1688 1721
imp 1684 1722
s 690
= 562 1724
imp 1725 89
all 1726
imp 1727 89
= 169 1724
imp 1729 89
all 1730
imp 1731 89
* 561 723
s 1733
= 7 1734
imp 1735 89
all 1736
imp 1737 89
* 1 1734
+ 1739 5
= 821 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1738 1745
imp 1746 89
= 112 5
imp 1115 1748
imp 1747 1749
imp 1732 1750
imp 1728 1751
all 1752
s 723
= 665 1754
imp 1755 89
all 1756
imp 1757 89
= 169 1754
imp 1759 89
all 1760
imp 1761 89
* 283 821
s 1763
= 7 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 5
= 828 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 837 37
imp 1777 1778
imp 1762 1779
imp 1758 1780
all 1781
all 1782
spec 1783 5 1489
spec 1753 127 1784
spec 1723 112 1785
imp 777 1085
imp 1085 777
imp 1788 89
imp 1787 1789
= 1048 512
imp 1791 89
all 1792
imp 1793 89
imp 1033 951
= 17 283
imp 1038 1796
imp 1797 89
imp 1795 1798
imp 1799 89
= 562 5
imp 1801 89
all 1802
imp 1803 89
= 665 6
imp 1805 89
all 1806
imp 1807 89
imp 1804 1808
imp 1808 1804
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1800 1813
imp 1607 1814
= 764 5
imp 1816 89
all 1817
imp 1818 89
= 1511 5
imp 1820 89
all 1821
imp 1822 89
imp 1823 173
imp 173 1823
imp 1825 89
imp 1824 1826
imp 1827 89
imp 1526 1828
imp 1819 1829
all 1830
= 843 5
imp 1832 89
all 1833
imp 1834 89
imp 841 917
imp 847 919
imp 1837 89
imp 1836 1838
imp 1839 89
imp 1840 932
imp 1835 1841
all 1842
all 1843
spec 937 127 1489
spec 1844 17 1845
spec 1831 5 1846
spec 1815 364 1847
mp 1794 1848 1489
mp 1622 1849 1489
mp 1787 1489 1489
intro 1851
intro 1852
mp 1790 1850 1853
intro 1854
dne 1855
mp 777 1856 1489
mp 1085 1786 1857
= 1557 6
imp 1859 89
all 1860
imp 1861 89
imp 1607 1862
spec 175 127 1489
spec 1863 364 1864
mp 1794 1865 1489
mp 1679 1858 1866
subst 1703 1 112 1489 1489
mp 1675 1867 1868
mp 1663 1869 1489
mp 1516 1648 1870
intro 1871
mp 1596 1617 1872
+ 1680 1
= 1874 723
imp 1875 89
all 1876
imp 1877 89
= 5 512
imp 1878 1879
= 812 519
imp 1881 89
all 1882
imp 1883 89
= 5 1077
imp 1884 1885
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 1288
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
spec 1898 1 1489
= 112 127
imp 1515 1902
= 112 561
imp 1521 1904
imp 1905 89
imp 1903 1906
imp 1907 89
imp 683 884
= 780 17
imp 1910 89
all 1911
imp 1912 89
imp 1913 886
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1747 1918
imp 1919 89
imp 1920 89
imp 1908 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
spec 1578 17 1489
= 169 1690
imp 1928 89
all 1929
imp 1930 89
+ 1695 17
= 723 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 1593
imp 1940 89
imp 1941 89
imp 1800 1942
imp 1943 89
spec 1924 5 1489
mp 1800 1489 1489
mp 1939 1489 1489
mp 1592 1947 1489
intro 1948
mp 1941 1946 1949
intro 1950
mp 1944 1945 1951
intro 1952
mp 1926 1927 1953
intro 1954
mp 1580 1901 1955
intro 1956
mp 1900 1489 1957
intro 1958
gen 1959
mp 1594 1873 1960
intro 1961
dne 1962
mp 1583 1489 1963
intro 1964
gen 1965
mp 1539 1556 1966
intro 1967
dne 1968
mp 1537 1489 1969
intro 1970
gen 1971
mp 1496 1510 1972
intro 1973
dne 1974
intro 1975
gen 1976
mp 1253 1494 1977
= 169 690
imp 1979 89
all 1980
imp 1981 89
= 7 690
imp 1983 89
all 1984
imp 1985 89
imp 325 1986
imp 1982 1987
all 1988
all 1989
= 665 723
imp 1991 89
all 1992
imp 1993 89
= 169 723
imp 1995 89
all 1996
imp 1997 89
imp 747 37
imp 624 1999
imp 1998 2000
imp 1994 2001
all 2002
all 2003
all 2004
imp 2005 89
imp 1990 2006
imp 2007 89
* 561 364
s 2009
= 665 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 112
= 512 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
imp 1285 851
imp 820 2024
imp 2023 2025
imp 1327 2026
all 2027
all 2028
all 2029
all 2030
imp 2031 89
imp 1663 2032
imp 2033 89
imp 2034 89
imp 2008 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
= 7 723
imp 2044 89
all 2045
imp 2046 89
imp 325 2047
imp 1998 2048
all 2049
all 2050
= 665 821
imp 2052 89
all 2053
imp 2054 89
= 169 821
imp 2056 89
all 2057
imp 2058 89
imp 2059 2000
imp 2055 2060
all 2061
all 2062
all 2063
imp 2064 89
imp 2051 2065
imp 2066 89
= 1511 1705
imp 2068 89
all 2069
imp 2070 89
+ 1710 364
= 723 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
= 562 828
imp 2080 89
all 2081
imp 2082 89
imp 1994 778
= 812 112
imp 2085 89
all 2086
imp 2087 89
imp 2088 785
imp 2089 89
imp 2084 2090
imp 2091 89
imp 1353 2092
imp 1337 2093
imp 2023 2094
imp 2083 2095
all 2096
all 2097
all 2098
all 2099
imp 2100 89
imp 2079 2101
imp 2102 89
imp 2103 89
imp 2067 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 837 1211
imp 1198 2113
imp 2023 2114
imp 810 2115
all 2116
all 2117
all 2118
all 2119
= 364 318
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 307 2125
imp 2126 89
imp 2127 1986
imp 1982 2128
all 2129
all 2130
= 512 617
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 616 2136
imp 2137 89
= 512 643
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 641 2143
imp 2144 89
imp 2145 37
imp 2138 2146
imp 1998 2147
imp 1994 2148
all 2149
all 2150
all 2151
imp 2152 89
imp 2131 2153
imp 2154 89
= 519 2016
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2014 2160
imp 2161 89
imp 2162 2025
imp 1327 2163
all 2164
all 2165
all 2166
all 2167
imp 2168 89
imp 1663 2169
imp 2170 89
imp 2171 89
imp 2155 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
spec 2110 5 1489
= 7 519
imp 2179 89
all 2180
imp 2181 89
imp 325 2182
imp 1185 2183
all 2184
all 2185
imp 1982 2000
imp 841 2187
all 2188
all 2189
all 2190
imp 2191 89
imp 2186 2192
imp 2193 89
* 561 512
s 2195
= 665 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 112
= 519 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2120 89
imp 2209 2210
imp 2211 89
imp 2212 89
imp 2194 2213
imp 2214 89
spec 2175 1 1489
= 169 1680
imp 2217 89
all 2218
imp 2219 89
= 7 1680
imp 2221 89
all 2222
imp 2223 89
imp 732 2224
imp 2220 2225
all 2226
all 2227
= 665 1724
imp 2229 89
all 2230
imp 2231 89
imp 1732 1117
imp 2232 2233
all 2234
all 2235
all 2236
imp 2237 89
imp 2228 2238
imp 2239 89
= 113 364
imp 2241 89
all 2242
imp 2243 89
= 128 364
imp 2245 89
all 2246
imp 2247 89
= 8 512
imp 2249 89
all 2250
imp 2251 89
imp 1285 1056
imp 820 2253
imp 2209 2254
imp 1327 2255
all 2256
all 2257
all 2258
all 2259
= 7 1724
imp 2261 89
all 2262
imp 2263 89
imp 1115 2264
imp 1732 2265
all 2266
all 2267
all 1783
imp 2269 89
imp 2268 2270
imp 2271 89
imp 747 1986
imp 1982 2273
all 2274
all 2275
= 7 384
imp 2277 89
all 2278
imp 2279 89
* 1 384
+ 2281 5
= 512 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
= 7 381
imp 2290 89
all 2291
imp 2292 89
* 1 381
+ 2294 5
= 512 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 37
imp 2289 2303
imp 1998 2304
imp 1994 2305
all 2306
all 2307
all 2308
imp 2309 89
imp 2276 2310
imp 2311 89
imp 2272 2312
imp 2260 2313
imp 2252 2314
imp 1794 2315
= 25 519
imp 2317 89
all 2318
imp 2319 89
= 8 519
imp 2321 89
all 2322
imp 2323 89
* 561 519
s 2325
= 665 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 112
= 690 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 1353 1056
imp 1042 2340
imp 2339 2341
imp 2083 2342
all 2343
all 2344
all 2345
all 2346
= 7 1754
imp 2348 89
all 2349
imp 2350 89
imp 837 2351
imp 1762 2352
all 2353
all 2354
s 821
= 665 2356
imp 2357 89
all 2358
imp 2359 89
= 169 2356
imp 2361 89
all 2362
imp 2363 89
* 283 828
s 2365
= 7 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 5
= 1276 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 1285 37
imp 2379 2380
imp 2364 2381
imp 2360 2382
all 2383
all 2384
all 2385
imp 2386 89
imp 2355 2387
imp 2388 89
imp 2302 2047
imp 1998 2390
all 2391
all 2392
* 283 512
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 519 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 528 37
imp 2408 2409
imp 2059 2410
imp 2055 2411
all 2412
all 2413
all 2414
imp 2415 89
imp 2393 2416
imp 2417 89
imp 2389 2418
imp 2347 2419
imp 2324 2420
imp 2320 2421
all 2422
imp 1408 1056
imp 1042 2424
imp 1029 2425
imp 761 2426
all 2427
all 2428
all 2429
all 2430
imp 1285 1072
imp 1068 2432
all 2433
all 2434
* 283 1276
s 2436
= 7 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 5
= 1344 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 1353 37
imp 2450 2451
imp 1085 2452
imp 1081 2453
all 2454
all 2455
all 2456
imp 2457 89
imp 2435 2458
imp 2459 89
imp 2460 1158
imp 2431 2461
imp 264 2462
imp 375 2463
all 2464
all 2465
= 821 1022
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1020 2471
imp 2472 89
* 168 1399
s 2474
= 7 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 5
= 1456 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
imp 2488 1056
imp 1042 2489
imp 2473 2490
imp 761 2491
all 2492
all 2493
all 2494
all 2495
imp 1353 1072
imp 1068 2497
all 2498
all 2499
* 283 1344
s 2501
= 7 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 5
= 1399 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
imp 1408 37
imp 2515 2516
imp 1085 2517
imp 1081 2518
all 2519
all 2520
all 2521
imp 2522 89
imp 2500 2523
imp 2524 89
= 690 521
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 518 2530
imp 2531 89
imp 2532 1129
imp 511 2533
all 2534
all 2535
= 723 1141
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 1139 2541
imp 2542 89
= 723 692
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 689 2548
imp 2549 89
imp 2550 37
imp 2543 2551
imp 683 2552
imp 777 2553
all 2554
all 2555
all 2556
imp 2557 89
imp 2536 2558
imp 2559 89
imp 2525 2560
imp 2496 2561
imp 264 2562
imp 375 2563
all 2564
all 2565
all 2566
* 168 1456
s 2568
= 7 2569
imp 2570 89
all 2571
imp 2572 89
v n16
* 1 2569
+ 2575 5
= 2574 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2573 2581
imp 2582 89
imp 2583 1056
imp 1042 2584
imp 1029 2585
imp 761 2586
all 2587
all 2588
all 2589
all 2590
imp 1408 1072
imp 1068 2592
all 2593
all 2594
* 283 1399
s 2596
= 7 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 5
= 1456 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2488 37
imp 2610 2611
imp 1085 2612
imp 1081 2613
all 2614
all 2615
all 2616
imp 2617 89
imp 2595 2618
imp 2619 89
imp 2620 1158
imp 2591 2621
imp 264 2622
imp 375 2623
all 2624
all 2625
all 2626
all 2627
v n17
= 2629 830
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 827 2634
imp 2635 89
imp 2636 1056
imp 1042 2637
imp 1029 2638
imp 761 2639
all 2640
all 2641
all 2642
all 2643
= 1456 725
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 722 2649
imp 2650 89
imp 2651 1072
imp 1068 2652
all 2653
all 2654
= 2574 1093
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 1091 2660
imp 2661 89
= 2574 1108
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 1106 2667
imp 2668 89
imp 2669 37
imp 2662 2670
imp 1085 2671
imp 1081 2672
all 2673
all 2674
all 2675
imp 2676 89
imp 2655 2677
imp 2678 89
imp 2679 1158
imp 2644 2680
imp 264 2681
imp 375 2682
all 2683
all 2684
all 2685
all 2686
all 2687
spec 1168 512 1489
spec 2688 364 2689
spec 2628 5 2690
spec 2567 1 2691
spec 2466 127 2692
spec 2423 112 2693
spec 2316 17 2694
mp 2248 2695 1489
mp 2244 2696 1489
mp 2120 2697 1489
mp 2240 2698 1489
mp 2194 1489 2699
mp 2209 1489 1489
mp 2120 2701 1489
intro 2702
mp 2212 2700 2703
intro 2704
mp 2215 2216 2705
intro 2706
mp 2177 2178 2707
intro 2708
intro 2709
= 1557 821
imp 2711 89
all 2712
imp 2713 89
imp 2714 1562
= 1329 512
imp 2716 89
all 2717
imp 2718 89
imp 2719 1568
imp 2720 89
imp 2715 2721
imp 2722 89
= 1511 723
imp 2724 89
all 2725
imp 2726 89
imp 2727 1597
= 812 364
imp 2729 89
all 2730
imp 2731 89
= 1 561
imp 2732 2733
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 1353 2738
imp 2739 89
imp 2740 89
imp 2723 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
= 1511 821
imp 2749 89
all 2750
imp 2751 89
* 563 512
s 2753
= 7 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 5
= 519 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
= 1874 828
imp 2768 89
all 2769
imp 2770 89
imp 2771 1879
+ 828 1
= 2773 519
imp 2774 89
all 2775
imp 2776 89
imp 2777 1885
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2055 778
= 1329 112
imp 2783 89
all 2784
imp 2785 89
imp 2786 785
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 1408 2791
imp 2792 89
imp 2793 89
imp 2781 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2767 2802
imp 2752 2803
= 169 828
imp 2805 89
all 2806
imp 2807 89
= 562 1276
imp 2809 89
all 2810
imp 2811 89
imp 2812 762
+ 1276 1
= 2814 127
imp 2815 89
all 2816
imp 2817 89
imp 2818 769
imp 2819 89
imp 2813 2820
imp 2821 89
= 665 828
imp 2823 89
all 2824
imp 2825 89
imp 2826 778
= 2773 112
imp 2828 89
all 2829
imp 2830 89
imp 2831 785
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2488 2836
imp 2837 89
imp 2838 89
imp 2822 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 699 2847
imp 2808 2848
all 2849
spec 2850 112 1489
spec 2804 17 2851
mp 810 2852 1489
mp 2023 2853 1489
= 17 127
imp 2727 2855
= 17 561
imp 2732 2857
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2714 1629
= 1 563
imp 2719 2863
imp 2864 89
imp 2862 2865
imp 2866 89
* 561 1276
s 2868
= 665 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 112
= 1344 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
= 7 2869
imp 2883 89
all 2884
imp 2885 89
+ 2874 5
= 1344 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
* 563 1344
s 2895
= 169 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 17
= 1399 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
= 7 2896
imp 2910 89
all 2911
imp 2912 89
+ 2901 5
= 1399 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 104
imp 2909 2922
* 1077 1399
s 2924
= 169 2925
imp 2926 89
all 2927
imp 2928 89
* 1 2925
+ 2930 17
= 1456 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2929 2936
imp 2937 89
= 7 2925
imp 2939 89
all 2940
imp 2941 89
+ 2930 5
= 1456 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 104
imp 2938 2951
all 2952
* 283 1456
s 2954
= 169 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 17
= 2574 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
= 7 2955
imp 2969 89
all 2970
imp 2971 89
+ 2960 5
= 2574 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2972 2978
imp 2979 89
imp 2980 104
imp 2968 2981
all 2982
all 2983
= 2629 462
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 460 2989
imp 2990 89
= 2629 617
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 616 2996
imp 2997 89
imp 2998 104
imp 2991 2999
all 3000
all 3001
all 3002
spec 630 1276 1489
spec 3003 828 3004
spec 2984 112 3005
spec 2953 1 3006
spec 2923 17 3007
* 6 1344
s 3009
= 169 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 17
= 1399 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
= 112 364
imp 2714 3024
= 112 563
imp 2719 3026
imp 3027 89
imp 3025 3028
imp 3029 89
= 127 512
imp 2771 3031
= 127 1077
imp 2777 3033
imp 3034 89
imp 3032 3035
imp 3036 89
imp 2771 1641
= 1 1077
imp 2777 3039
imp 3040 89
imp 3038 3041
imp 3042 89
= 127 1
imp 3043 3044
imp 3037 3045
+ 1724 1
= 3047 1276
imp 3048 89
all 3049
imp 3050 89
= 5 519
imp 3051 3052
= 2814 690
imp 3054 89
all 3055
imp 3056 89
= 5 1680
imp 3057 3058
imp 3059 89
imp 3053 3060
imp 3061 89
= 1 519
imp 3051 3063
= 1 1680
imp 3057 3065
imp 3066 89
imp 3064 3067
imp 3068 89
imp 3069 104
imp 3062 3070
all 3071
= 665 1344
imp 3073 89
all 3074
imp 3075 89
imp 3076 917
+ 1344 1
= 3078 112
imp 3079 89
all 3080
imp 3081 89
imp 3082 919
imp 3083 89
imp 3077 3084
imp 3085 89
imp 3076 778
imp 3082 785
imp 3088 89
imp 3087 3089
imp 3090 89
imp 3091 104
imp 3086 3092
all 3093
all 3094
spec 948 723 1489
spec 3095 364 3096
spec 3072 112 3097
spec 3046 5 3098
mp 3030 3099 1489
mp 2723 3100 1489
refl 112
law 3102
subst 1597 112 5 3101 3103
subst 3023 5 112 3104 1489
mp 2894 3008 3105
mp 2882 3106 1489
subst 2867 1 17 3107 1489
intro 3108
mp 2737 1489 1489
intro 3110
intro 3111
mp 2739 1489 3112
intro 3113
dne 3114
mp 2737 3109 3115
intro 3116
mp 1353 1489 1489
intro 3118
intro 3119
mp 2739 1489 3120
intro 3121
dne 3122
mp 1353 3117 3123
intro 3124
mp 2740 1489 1489
intro 3126
intro 3127
mp 2742 1489 3128
intro 3129
dne 3130
mp 2740 3125 3131
intro 3132
mp 2723 1489 1489
intro 3134
intro 3135
mp 2742 1489 3136
intro 3137
dne 3138
mp 2723 3133 3139
intro 3140
mp 2743 3141 1489
mp 2861 1489 3142
intro 3143
gen 3144
mp 2745 1489 3145
intro 3146
dne 3147
mp 1198 1489 3148
intro 3149
gen 3150
mp 2748 2854 3151
intro 3152
dne 3153
intro 3154
intro 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
gen 3161
mp 2120 2710 3162
mp 2112 1489 3163
intro 3164
gen 3165
mp 1229 1489 3166
intro 3167
dne 3168
mp 2043 1489 3169
intro 3170
gen 3171
mp 1232 1978 3172
intro 3173
dne 3174
intro 3175
mp 1178 1489 1489
intro 3177
intro 3178
mp 1180 1489 3179
intro 3180
dne 3181
mp 1178 3176 3182
intro 3183
mp 1173 1489 1489
intro 3185
intro 3186
mp 1180 1489 3187
intro 3188
dne 3189
mp 1173 3184 3190
intro 3191
mp 1181 3192 1489
intro 3193
intro 3194
intro 3195
intro 3196
gen 3197
gen 3198
gen 3199
gen 3200
gen 3201
intro 3202
all 1237
all 1918
imp 3205 89
spec 894 112 1489
spec 3206 5 3207
imp 837 89
all 3209
imp 1285 89
all 3211
imp 3212 89
= 1344 318
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 307 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
all 3223
spec 335 723 1489
spec 3224 690 3225
spec 3213 1 3226
imp 1202 2224
imp 2224 1202
imp 3229 89
imp 3228 3230
= 1048 519
imp 3232 89
all 3233
imp 3234 89
imp 1804 173
imp 173 1804
imp 3237 89
imp 3236 3238
imp 3239 89
imp 1042 3240
imp 1607 3241
spec 1831 1 1846
spec 3242 512 3243
mp 3235 3244 1489
= 1511 690
imp 3246 89
all 3247
imp 3248 89
* 563 723
s 3250
= 562 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 127
= 821 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 1515 2855
imp 1521 2857
imp 3266 89
imp 3265 3267
imp 3268 89
imp 2379 1628
imp 3269 3270
imp 3264 3271
imp 3249 3272
= 1557 723
imp 3274 89
all 3275
imp 3276 89
* 1077 821
s 3278
= 1511 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 364
= 828 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 1515 1597
imp 1521 2733
imp 3294 89
imp 3293 3295
imp 3296 89
imp 1353 3297
imp 1572 3298
imp 3292 3299
imp 3277 3300
all 3301
= 1874 821
imp 3303 89
all 3304
imp 3305 89
* 1680 828
s 3307
= 665 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 112
= 1276 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 1408 851
imp 1889 3322
imp 3321 3323
imp 3306 3324
all 3325
all 3326
imp 2488 2092
imp 1337 3328
imp 2882 3329
imp 2083 3330
all 3331
all 3332
all 3333
spec 3334 112 1489
spec 3327 17 3335
spec 3302 5 3336
spec 3273 1 3337
mp 761 3338 1489
mp 1029 3339 1489
mp 1042 3340 1489
mp 837 3341 1489
mp 1056 3245 3342
mp 3229 1489 1489
intro 3344
intro 3345
mp 3231 3343 3346
intro 3347
dne 3348
imp 2379 2264
imp 2232 3350
imp 1353 2351
imp 1762 3352
all 3353
spec 3354 5 1489
spec 3351 1 3355
imp 761 2220
imp 2220 761
imp 3358 89
imp 3357 3359
= 780 519
imp 3361 89
all 3362
imp 3363 89
imp 1823 1808
imp 1808 1823
imp 3366 89
imp 3365 3367
imp 3368 89
imp 3269 3369
imp 1819 3370
= 1557 5
imp 3372 89
all 3373
imp 3374 89
imp 3375 173
imp 173 3375
imp 3377 89
imp 3376 3378
imp 3379 89
imp 1572 3380
imp 1835 3381
all 3382
= 812 5
imp 3384 89
all 3385
imp 3386 89
imp 1994 917
imp 2088 919
imp 3389 89
imp 3388 3390
imp 3391 89
imp 3392 932
imp 3387 3393
all 3394
all 3395
spec 937 364 1489
spec 3396 112 3397
spec 3383 5 3398
spec 3371 512 3399
mp 3364 3400 1489
mp 1042 3401 1489
mp 3357 1489 1489
intro 3403
intro 3404
mp 3360 3402 3405
intro 3406
dne 3407
mp 761 3408 1489
mp 2220 3356 3409
mp 837 3410 1489
mp 2224 3349 3411
mp 1202 1489 3412
intro 3413
gen 3414
mp 3210 3227 3415
intro 3416
dne 3417
mp 683 1489 3418
intro 3419
gen 3420
mp 3204 3208 3421
intro 3422
dne 3423
intro 3424
intro 3425
gen 3426
gen 3427
mp 1133 1489 3428
imp 1628 89
all 3430
imp 1640 89
all 3432
imp 3433 89
spec 894 127 1489
spec 3434 17 3435
= 112 17
imp 761 1595
imp 768 1624
imp 3439 89
imp 3438 3440
imp 3441 89
imp 3442 89
all 3443
imp 1982 884
= 843 17
imp 3446 89
all 3447
imp 3448 89
imp 3449 886
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
spec 894 364 1489
spec 3456 17 3457
= 127 112
imp 2450 89
all 3460
imp 1408 89
all 3462
imp 3463 89
= 1456 318
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 307 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
all 3474
spec 335 828 1489
spec 3475 821 3476
spec 3464 5 3477
= 364 127
imp 2515 89
all 3480
imp 2488 89
all 3482
imp 3483 89
= 2574 318
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 307 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
all 3494
spec 335 1276 1489
spec 3495 828 3496
spec 3484 5 3497
= 512 364
imp 3277 3024
= 812 512
imp 3501 89
all 3502
imp 3503 89
imp 3504 3026
imp 3505 89
imp 3500 3506
imp 3507 89
= 112 512
imp 1878 3509
= 112 1077
imp 1884 3511
imp 3512 89
imp 3510 3513
imp 3514 89
= 3047 821
imp 3516 89
all 3517
imp 3518 89
imp 3519 3063
= 1329 690
imp 3521 89
all 3522
imp 3523 89
imp 3524 3065
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3306 1641
= 1329 519
imp 3530 89
all 3531
imp 3532 89
imp 3533 3039
imp 3534 89
imp 3529 3535
imp 3536 89
= 519 512
imp 3537 3538
imp 3528 3539
+ 1754 1
= 3541 828
imp 3542 89
all 3543
imp 3544 89
= 1 690
imp 3545 3546
= 2773 723
imp 3548 89
all 3549
imp 3550 89
= 1 1724
imp 3551 3552
imp 3553 89
imp 3547 3554
imp 3555 89
imp 2808 884
= 2773 17
imp 3558 89
all 3559
imp 3560 89
imp 3561 886
imp 3562 89
imp 3557 3563
imp 3564 89
= 690 5
imp 3565 3566
imp 3556 3567
all 3568
= 665 1276
imp 3570 89
all 3571
imp 3572 89
imp 3573 778
= 2814 112
imp 3575 89
all 3576
imp 3577 89
imp 3578 785
imp 3579 89
imp 3574 3580
imp 3581 89
= 169 1276
imp 3583 89
all 3584
imp 3585 89
imp 3586 884
= 2814 17
imp 3588 89
all 3589
imp 3590 89
imp 3591 886
imp 3592 89
imp 3587 3593
imp 3594 89
imp 3595 37
imp 3582 3596
all 3597
all 3598
spec 1013 690 1489
spec 3599 512 3600
spec 3569 364 3601
spec 3540 112 3602
mp 3515 3603 1489
= 169 2502
imp 3605 89
all 3606
imp 3607 89
+ 2507 17
= 1399 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
* 561 1344
s 3617
= 169 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 17
= 1399 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
= 562 2356
imp 3632 89
all 3633
imp 3634 89
s 828
= 1511 3636
imp 3637 89
all 3638
imp 3639 89
= 562 3636
imp 3641 89
all 3642
imp 3643 89
* 563 1399
s 3645
= 7 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 5
= 1456 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
* 561 1399
s 3660
= 7 3661
imp 3662 89
all 3663
imp 3664 89
* 1 3661
+ 3666 5
= 1456 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3665 3672
imp 3673 89
imp 3674 3459
imp 3659 3675
imp 3644 3676
imp 3640 3677
s 1276
= 1557 3679
imp 3680 89
all 3681
imp 3682 89
= 169 3679
imp 3684 89
all 3685
imp 3686 89
* 1077 1456
s 3688
= 7 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 5
= 2574 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
= 364 5
imp 2583 3703
imp 3702 3704
imp 3687 3705
imp 3683 3706
all 3707
s 1344
= 665 3709
imp 3710 89
all 3711
imp 3712 89
= 169 3709
imp 3714 89
all 3715
imp 3716 89
* 283 2574
s 3718
= 7 3719
imp 3720 89
all 3721
imp 3722 89
* 1 3719
+ 3724 5
= 2629 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3723 3730
imp 3731 89
* 168 2574
s 3733
= 7 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 5
= 2629 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 37
imp 3732 3748
imp 3717 3749
imp 3713 3750
all 3751
all 3752
spec 3753 112 1489
spec 3708 17 3754
spec 3678 5 3755
imp 3306 3635
imp 3635 3306
imp 3758 89
imp 3757 3759
= 812 821
imp 3761 89
all 3762
imp 3763 89
= 1329 5
imp 3765 89
all 3766
imp 3767 89
= 127 519
imp 3519 3769
= 127 1680
imp 3524 3771
imp 3772 89
imp 3770 3773
imp 3774 89
= 3047 5
imp 3776 89
all 3777
imp 3778 89
= 1511 6
imp 3780 89
all 3781
imp 3782 89
imp 3779 3783
imp 3783 3779
imp 3785 89
imp 3784 3786
imp 3787 89
imp 3775 3788
imp 3768 3789
= 2773 5
imp 3791 89
all 3792
imp 3793 89
= 5 690
imp 3545 3795
= 5 1724
imp 3551 3797
imp 3798 89
imp 3796 3799
imp 3800 89
= 3541 5
imp 3802 89
all 3803
imp 3804 89
imp 3805 173
imp 173 3805
imp 3807 89
imp 3806 3808
imp 3809 89
imp 3801 3810
imp 3794 3811
all 3812
= 2814 5
imp 3814 89
all 3815
imp 3816 89
imp 3573 917
imp 3578 919
imp 3819 89
imp 3818 3820
imp 3821 89
imp 3822 932
imp 3817 3823
all 3824
all 3825
spec 937 690 1489
spec 3826 512 3827
spec 3813 112 3828
spec 3790 723 3829
mp 3764 3830 1489
mp 3515 3831 1489
mp 3757 1489 1489
intro 3833
intro 3834
mp 3760 3832 3835
intro 3836
dne 3837
mp 3306 3838 1489
mp 3635 3756 3839
imp 2714 2360
imp 2360 2714
imp 3842 89
imp 3841 3843
imp 3277 1719
= 17 563
imp 3504 3846
imp 3847 89
imp 3845 3848
imp 3849 89
imp 3306 3509
imp 3533 3511
imp 3852 89
imp 3851 3853
imp 3854 89
= 1874 5
imp 3856 89
all 3857
imp 3858 89
= 562 6
imp 3860 89
all 3861
imp 3862 89
imp 3859 3863
imp 3863 3859
imp 3865 89
imp 3864 3866
imp 3867 89
imp 3855 3868
imp 3768 3869
= 3047 828
imp 3871 89
all 3872
imp 3873 89
imp 3874 3052
= 2773 690
imp 3876 89
all 3877
imp 3878 89
imp 3879 3058
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3779 173
imp 173 3779
imp 3885 89
imp 3884 3886
imp 3887 89
imp 3883 3888
imp 3794 3889
all 3890
spec 3826 364 3827
spec 3891 17 3892
spec 3870 723 3893
mp 3764 3894 1489
mp 3850 3895 1489
mp 3841 1489 1489
intro 3897
intro 3898
mp 3844 3896 3899
intro 3900
dne 3901
mp 2714 3902 1489
mp 2360 3840 3903
mp 3631 3904 1489
imp 3249 1597
= 843 364
imp 3907 89
all 3908
imp 3909 89
imp 3910 2733
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3249 1516
imp 3910 1522
imp 3916 89
imp 3915 3917
imp 3918 89
imp 3277 1629
imp 3504 2863
imp 3921 89
imp 3920 3922
imp 3923 89
= 17 1
imp 3924 3925
imp 3850 3926
imp 3306 1879
imp 3533 1885
imp 3929 89
imp 3928 3930
imp 3931 89
imp 3537 104
imp 3932 3933
all 3934
imp 2826 917
imp 2831 919
imp 3937 89
imp 3936 3938
imp 3939 89
imp 2835 104
imp 3940 3941
all 3942
all 3943
spec 948 519 1489
spec 3944 127 3945
spec 3935 5 3946
spec 3927 1 3947
= 1511 3308
imp 3949 89
all 3950
imp 3951 89
+ 3313 364
= 1276 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
* 1724 1276
s 3961
= 1557 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 512
= 1344 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3659 3924
imp 3775 3976
imp 3975 3977
imp 3874 3978
= 3541 1276
imp 3980 89
all 3981
imp 3982 89
* 1754 1344
s 3984
= 1874 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 519
= 1399 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
imp 2583 3537
imp 3801 3999
imp 3998 4000
imp 3983 4001
all 4002
+ 2356 1
= 4004 1344
imp 4005 89
all 4006
imp 4007 89
* 2356 1399
s 4009
= 665 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 112
= 1456 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
= 4004 1276
imp 4024 89
all 4025
imp 4026 89
= 5 723
imp 4027 4028
= 2814 821
imp 4030 89
all 4031
imp 4032 89
= 5 1754
imp 4033 4034
imp 4035 89
imp 4029 4036
imp 4037 89
imp 3747 2835
imp 4038 4039
imp 4023 4040
imp 4008 4041
all 4042
all 4043
= 562 1399
imp 4045 89
all 4046
imp 4047 89
* 561 1456
s 4049
= 665 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 112
= 2574 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
= 562 1344
imp 4064 89
all 4065
imp 4066 89
imp 4067 762
= 3078 127
imp 4069 89
all 4070
imp 4071 89
imp 4072 769
imp 4073 89
imp 4068 4074
imp 4075 89
* 168 2629
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
v n18
* 1 4078
+ 4084 5
= 4083 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4082 4090
imp 4091 89
imp 4092 3582
imp 4076 4093
imp 4063 4094
imp 4048 4095
all 4096
all 4097
all 4098
spec 4099 512 1489
spec 4044 127 4100
spec 4003 112 4101
spec 3979 5 4102
mp 3306 4103 1489
mp 3960 4104 1489
mp 3515 4105 1489
mp 3631 4106 1489
mp 3919 3948 4107
* 1077 828
s 4109
= 1511 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 364
= 1276 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
* 1680 1276
s 4124
= 1557 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 512
= 1344 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
imp 3674 3924
imp 3855 4139
imp 4138 4140
imp 2771 4141
* 1724 1344
s 4143
= 1874 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 519
= 1399 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
imp 3883 3999
imp 4157 4158
imp 3051 4159
all 4160
= 3541 1344
imp 4162 89
all 4163
imp 4164 89
* 1754 1399
s 4166
= 665 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 112
= 1456 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 3983 3795
= 2814 723
imp 4182 89
all 4183
imp 4184 89
imp 4185 3797
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 4039
imp 4180 4190
imp 4165 4191
all 4192
all 4193
spec 4099 364 1489
spec 4194 127 4195
spec 4161 17 4196
spec 4142 1 4197
mp 2714 4198 1489
mp 4123 4199 1489
mp 3850 4200 1489
mp 2515 4201 1489
mp 3914 4108 4202
refl 5
law 4204
subst 778 5 1 4203 4205
subst 3674 1 5 4206 1489
mp 3616 3905 4207
subst 1597 112 17 4208 3103
subst 3537 17 112 4209 1489
mp 3508 3604 4210
mp 3499 1489 4211
intro 4212
gen 4213
mp 3481 3498 4214
intro 4215
dne 4216
mp 3479 1489 4217
intro 4218
gen 4219
mp 3461 3478 4220
intro 4221
dne 4222
mp 3459 1489 4223
intro 4224
gen 4225
mp 3444 3458 4226
intro 4227
dne 4228
mp 3437 1489 4229
intro 4230
gen 4231
mp 3431 3436 4232
intro 4233
dne 4234
intro 4235
intro 4236
intro 4237
intro 4238
gen 4239
gen 4240
gen 4241
mp 1155 3429 4242
intro 4243
intro 4244
mp 1122 1489 1489
intro 4246
intro 4247
mp 1124 1489 4248
intro 4249
dne 4250
mp 1122 4245 4251
intro 4252
mp 1076 1489 1489
intro 4254
intro 4255
mp 1124 1489 4256
intro 4257
dne 4258
mp 1076 4253 4259
intro 4260
mp 1125 4261 1489
intro 4262
intro 4263
intro 4264
intro 4265
gen 4266
gen 4267
gen 4268
gen 4269
gen 4270
gen 4271
gen 4272
mp 1169 3203 4273
intro 4274
= 168 6
inj 17 5
law 4277
imp 1236 980
imp 1595 982
imp 1804 984
imp 4281 89
imp 4280 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
= 168 193
imp 1236 4288
= 168 0
imp 1595 4290
= 168 1
imp 1804 4292
imp 4293 89
imp 4291 4294
imp 4295 89
imp 4296 89
imp 4289 4297
imp 4298 89
= 283 6
imp 511 4300
= 283 0
imp 1516 4302
= 1511 17
imp 4304 89
all 4305
imp 4306 89
= 283 5
imp 4307 4308
imp 4309 89
imp 4303 4310
imp 4311 89
imp 4312 89
imp 4301 4313
imp 4314 89
imp 511 886
imp 1516 191
imp 4307 884
imp 4318 89
imp 4317 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
= 283 1
imp 4324 4325
imp 4315 4326
imp 777 919
imp 1719 952
= 1557 112
imp 4330 89
all 4331
imp 4332 89
imp 4333 917
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 4328 4338
imp 4339 89
imp 777 785
imp 1719 191
imp 4333 778
imp 4343 89
imp 4342 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 4349 104
imp 4340 4350
all 4351
imp 1202 919
= 17 512
imp 4354 952
= 1874 112
imp 4356 89
all 4357
imp 4358 89
imp 4359 917
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 4353 4364
imp 4365 89
imp 1202 785
imp 4354 191
imp 4359 778
imp 4369 89
imp 4368 4370
imp 4371 89
imp 4372 89
imp 4367 4373
imp 4374 89
imp 4375 104
imp 4366 4376
all 4377
all 4378
spec 978 112 1489
spec 4379 1 4380
spec 4352 168 4381
spec 4327 6 4382
= 562 364
imp 4384 89
all 4385
imp 4386 89
imp 4387 1595
= 1048 127
imp 4389 89
all 4390
imp 4391 89
imp 4392 1624
imp 4393 89
imp 4388 4394
imp 4395 89
= 283 193
imp 1129 4397
imp 1597 4302
imp 1823 4325
imp 4400 89
imp 4399 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4396 4406
imp 1602 980
imp 1629 982
imp 3375 984
imp 4410 89
imp 4409 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 1917 4416
all 4417
spec 994 112 1489
spec 4418 17 4419
spec 4407 1 4420
mp 943 4421 1489
mp 4299 4383 4422
imp 1129 4288
imp 1597 4290
imp 1823 4292
imp 4426 89
imp 4425 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 1056 4432
spec 4418 5 4419
spec 4433 1 4434
mp 1008 4435 1489
mp 4287 4423 4436
mp 4276 4278 4437
intro 4438
intro 4439
gen 4440
gen 4441
gen 4442
gen 4443
mp 1014 4275 4444
intro 4445
imp 740 89
= 665 168
imp 4448 89
all 4449
imp 4450 89
mp 887 1489 1489
intro 4452
intro 4453
mp 889 1489 4454
intro 4455
dne 4456
mp 117 4457 1489
refl 1
law 4459
subst 884 1 6 4458 4460
= 6 17
imp 4462 982
= 6 6
imp 4451 4464
imp 4465 89
imp 4463 4466
imp 4467 89
s 168
+ 4469 1
= 4470 112
imp 4471 89
all 4472
imp 4473 89
s 6
= 6 4475
imp 4474 4476
= 665 112
imp 4478 89
all 4479
imp 4480 89
spec 181 17 1489
= 562 283
imp 4483 89
all 4484
imp 4485 89
imp 927 1804
imp 4486 4487
imp 108 1823
imp 4307 4489
all 4490
spec 125 168 1489
spec 4491 6 4492
spec 4488 17 4493
mp 4451 4494 1489
= 169 4469
imp 4496 89
all 4497
imp 4498 89
s 283
= 665 4500
imp 4501 89
all 4502
imp 4503 89
+ 4500 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 927
imp 4504 4510
= 562 17
imp 4512 89
all 4513
imp 4514 89
imp 108 1804
imp 4515 4516
all 4517
spec 125 6 1489
spec 4518 4475 4519
spec 4511 17 4520
spec 102 6 1489
mp 4499 4521 4522
mp 4474 4523 1489
mp 740 4495 4524
mp 4481 4482 4525
intro 4526
dne 4527
intro 4528
mp 4477 1489 4529
= 17 6
= 112 1
imp 4532 89
imp 1804 4533
spec 189 17 1489
spec 4534 6 4535
mp 4451 4536 1489
refl 6
law 4538
subst 785 6 17 1489 4539
mp 4531 4537 4540
intro 4541
dne 4542
intro 4543
mp 4463 1489 4544
intro 4539
mp 4465 4545 4546
intro 4547
mp 4468 4530 4548
intro 4549
subst 4299 6 1 4461 4550
intro 4551
imp 635 3863
spec 175 17 1489
spec 4553 5 4554
mp 117 4555 1489
mp 4451 4552 4556
intro 4557
imp 927 89
imp 4559 264
spec 882 5 1489
spec 4560 17 4561
mp 4447 4562 1489
mp 117 4558 4563
mp 991 1489 4564
intro 4565
mp 885 1489 1489
intro 4567
intro 4568
mp 889 1489 4569
intro 4570
dne 4571
mp 740 4572 1489
subst 884 1 5 4573 4460
imp 917 982
= 665 17
imp 4576 89
all 4577
imp 4578 89
= 6 5
imp 4579 4580
imp 4581 89
imp 4575 4582
imp 4583 89
imp 740 4464
mp 4585 1489 4546
imp 3925 89
imp 927 4587
spec 189 5 1489
spec 4588 17 4589
mp 740 4590 1489
mp 917 4591 1489
intro 4592
dne 4593
intro 4594
mp 4575 1489 4595
= 169 17
imp 4597 89
all 4598
imp 4599 89
spec 181 5 1489
imp 635 927
imp 916 4602
spec 4518 17 4519
spec 4603 5 4604
mp 740 4605 1489
= 113 283
imp 4607 89
all 4608
imp 4609 89
= 128 561
imp 4611 89
all 4612
imp 4613 89
imp 1804 635
imp 4614 4615
imp 108 1588
imp 1501 4617
all 4618
spec 125 17 1489
spec 4619 168 4620
spec 4616 5 4621
spec 102 17 1489
mp 4610 4622 4623
mp 4579 4624 1489
mp 117 4606 4625
mp 4600 4601 4626
intro 4627
dne 4628
intro 4629
mp 4581 4596 4630
intro 4631
mp 4584 4586 4632
intro 4633
subst 4299 5 1 4574 4634
mp 991 1489 4635
intro 4636
mp 4447 4566 4637
intro 4638
dne 4639
intro 4640
gen 4641
gen 4642
gen 4643
mp 995 4446 4644
intro 4645
imp 916 89
imp 951 89
mp 957 1489 1489
subst 884 1 17 4649 4460
subst 3925 17 1 4650 4649
intro 4651
imp 3437 89
imp 3044 89
imp 4654 1823
imp 1588 4655
spec 210 112 1489
spec 4656 17 4657
imp 1804 89
imp 4659 363
spec 882 17 1489
spec 4660 112 4661
mp 4647 4662 1489
mp 132 4658 4663
subst 1597 112 17 1489 3103
mp 951 1489 4665
intro 4666
mp 4653 4664 4667
mp 957 4652 4668
mp 104 1489 4669
intro 4670
mp 951 1489 1489
subst 884 1 0 4672 4460
subst 3925 0 1 4673 4672
mp 104 1489 4674
intro 4675
mp 4648 4671 4676
intro 4677
dne 4678
mp 104 1489 4679
intro 4680
mp 916 1489 1489
subst 884 1 168 4682 4460
subst 3925 168 1 4683 4682
mp 104 1489 4684
intro 4685
mp 4647 4681 4686
intro 4687
dne 4688
intro 4689
mp 967 1489 1489
intro 4691
intro 4692
mp 969 1489 4693
intro 4694
dne 4695
mp 967 4690 4696
intro 4697
mp 966 1489 1489
intro 4699
intro 4700
mp 969 1489 4701
intro 4702
dne 4703
mp 966 4698 4704
intro 4705
mp 970 1489 1489
intro 4707
intro 4708
mp 972 1489 4709
intro 4710
dne 4711
mp 970 4706 4712
intro 4713
mp 965 1489 1489
intro 4715
intro 4716
mp 972 1489 4717
intro 4718
dne 4719
mp 965 4714 4720
intro 4721
mp 973 4722 1489
intro 4723
mp 958 1489 1489
intro 4725
intro 4726
mp 960 1489 4727
intro 4728
dne 4729
mp 958 4724 4730
intro 4731
mp 953 1489 1489
intro 4733
intro 4734
mp 960 1489 4735
intro 4736
dne 4737
mp 953 4732 4738
intro 4739
mp 961 1489 1489
intro 4741
intro 4742
mp 963 1489 4743
intro 4744
dne 4745
mp 961 4740 4746
intro 4747
mp 950 1489 1489
intro 4749
intro 4750
mp 963 1489 4751
intro 4752
dne 4753
mp 950 4748 4754
intro 4755
mp 964 4756 1489
intro 4757
intro 4758
gen 4759
gen 4760
gen 4761
gen 4762
mp 979 4646 4763
intro 4764
mp 940 1489 1489
intro 4766
intro 4767
mp 942 1489 4768
intro 4769
dne 4770
mp 132 4771 1489
subst 884 1 168 4772 4460
mp 920 1489 1489
intro 4774
intro 4775
mp 922 1489 4776
intro 4777
dne 4778
mp 132 4779 1489
subst 3925 168 1 4773 4780
intro 4781
mp 132 4782 4663
mp 104 1489 4783
intro 4784
mp 939 1489 1489
intro 4786
intro 4787
mp 942 1489 4788
intro 4789
dne 4790
mp 916 4791 1489
subst 884 1 17 4792 4460
mp 918 1489 1489
intro 4794
intro 4795
mp 922 1489 4796
intro 4797
dne 4798
mp 916 4799 1489
subst 3925 17 1 4793 4800
mp 104 1489 4801
intro 4802
mp 4647 4785 4803
intro 4804
dne 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
gen 4811
mp 949 4765 4812
intro 4813
= 7 168
imp 4815 89
all 4816
imp 4817 89
subst 778 5 168 4780 4205
s 561
+ 4820 1
= 4821 6
imp 4822 89
all 4823
imp 4824 89
imp 1804 4825
spec 175 168 1489
spec 4826 1 4827
mp 927 4828 1489
subst 4818 168 5 4819 4829
intro 4830
mp 928 1489 4831
= 4505 6
imp 4833 89
all 4834
imp 4835 89
imp 4825 1804
spec 252 168 1489
spec 4837 1 4838
subst 4818 5 168 4780 1489
mp 4836 4839 4840
intro 4841
mp 929 4832 4842
intro 4843
intro 4844
mp 132 4845 4663
mp 932 1489 4846
intro 4847
subst 778 5 17 4800 4205
spec 4491 1 4492
spec 4517 193 4850
mp 927 4851 1489
spec 102 1 1489
mp 102 4852 4853
subst 4818 17 5 4849 4854
intro 4855
mp 928 1489 4856
imp 1588 1804
imp 4387 4858
spec 4491 112 4492
spec 4859 1 4860
mp 916 4861 1489
mp 635 4862 1489
intro 4863
mp 929 4857 4864
intro 4865
mp 932 1489 4866
intro 4867
mp 4647 4848 4868
intro 4869
dne 4870
intro 4871
intro 4872
gen 4873
gen 4874
gen 4875
gen 4876
mp 938 4814 4877
intro 4878
mp 4451 4536 4556
subst 884 1 17 1489 4460
subst 4532 1 6 4458 4881
mp 4531 4880 4882
intro 4883
intro 4884
mp 117 4885 4563
mp 908 1489 4886
intro 4887
subst 1596 5 1 4574 4591
mp 908 1489 4889
intro 4890
mp 4447 4888 4891
intro 4892
dne 4893
intro 4894
gen 4895
gen 4896
gen 4897
mp 912 4879 4898
intro 4899
imp 379 89
spec 337 1 1489
= 216 168
imp 4903 89
all 4904
imp 4905 89
= 216 283
imp 4907 89
all 4908
imp 4909 89
imp 927 229
imp 4910 4911
imp 108 229
imp 225 4913
all 4914
spec 125 51 1489
spec 4915 6 4916
spec 4912 1 4917
= 2 17
imp 4919 89
all 4920
imp 4921 89
imp 97 220
spec 175 0 1489
spec 4923 5 4924
spec 97 5 1489
mp 4922 4925 4926
mp 4906 4918 4927
mp 186 4928 1489
mp 229 4902 4929
imp 1236 3925
= 17 193
imp 635 4932
imp 4933 89
imp 4931 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
spec 4937 1 1489
subst 778 5 193 1489 4205
= 193 193
imp 121 4942
= 193 1
imp 423 4944
spec 181 1 1489
imp 635 186
imp 999 4947
imp 108 927
imp 4579 4949
all 4950
spec 125 193 1489
spec 4951 17 4952
spec 4948 1 4953
mp 423 4954 1489
mp 121 4955 1489
mp 180 4946 4956
intro 4957
dne 4958
intro 4959
mp 4945 1489 4960
refl 193
law 4962
intro 4963
mp 4943 4961 4964
intro 4965
subst 1008 193 5 4941 4966
mp 901 4940 4967
intro 4968
intro 4969
imp 3863 635
spec 252 17 1489
spec 4971 1 4972
subst 1804 5 193 1489 1489
mp 1808 4973 4974
mp 121 4970 4975
mp 4939 1489 4976
intro 4977
gen 4978
mp 196 4930 4979
intro 4980
dne 4981
intro 4982
imp 4587 927
imp 121 4984
spec 210 5 1489
spec 4985 1 4986
spec 882 1 1489
spec 881 5 4988
mp 4901 4989 1489
mp 108 4987 4990
subst 778 5 1 1489 4205
mp 884 1489 4992
intro 4993
mp 187 4991 4994
mp 186 4983 4995
mp 904 1489 4996
intro 4997
= 1 1
imp 379 4999
= 1 193
imp 108 5001
imp 5002 89
imp 5000 5003
imp 5004 89
spec 902 1 1489
intro 4460
mp 5000 1489 5007
imp 121 186
imp 740 5009
spec 4951 5 4952
spec 5010 1 5011
mp 379 5012 1489
mp 108 5013 1489
mp 180 4946 5014
intro 5015
dne 5016
intro 5017
mp 5002 5008 5018
intro 5019
mp 5005 5006 5020
intro 5021
mp 904 1489 5022
intro 5023
mp 4901 4998 5024
intro 5025
dne 5026
intro 5027
gen 5028
gen 5029
mp 907 4900 5030
intro 5031
imp 379 4944
imp 108 4942
imp 5034 89
imp 5033 5035
imp 5036 89
spec 891 193 1489
mp 5033 1489 5018
mp 5034 5039 4964
intro 5040
mp 5037 5038 5041
intro 5042
intro 5043
mp 108 5044 4990
mp 893 1489 5045
intro 5046
spec 891 1 1489
mp 5005 5048 5020
intro 5049
mp 893 1489 5050
intro 5051
mp 4901 5047 5052
intro 5053
dne 5054
gen 5055
gen 5056
mp 895 5032 5057
intro 5058
imp 204 89
spec 559 1 1489
spec 558 5 5061
mp 5060 5062 1489
mp 186 1489 5063
intro 5064
dne 5065
intro 5066
gen 5067
gen 5068
mp 883 5059 5069
intro 5070
imp 4818 804
all 5072
imp 1068 864
all 5074
all 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5073 5082
imp 874 5083
all 5084
= 7 0
imp 5086 89
all 5087
imp 5088 89
imp 699 1237
imp 5090 89
imp 5091 89
imp 1042 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5089 5103
all 5104
= 169 0
imp 5106 89
all 5107
imp 5108 89
imp 1115 1212
imp 5110 89
imp 5111 89
imp 1198 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 325 5120
imp 5109 5121
all 5122
all 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5105 5130
ind 874
= 0 318
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 307 5137
imp 5138 89
imp 5139 801
imp 5109 5140
all 5141
all 5142
imp 5143 89
all 5144
imp 5145 89
spec 5128 0 1489
* 168 0
s 5148
= 7 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 5
= 0 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 5100
imp 5109 5163
all 5164
all 5165
spec 5144 0 1489
= 665 0
imp 5168 89
all 5169
imp 5170 89
imp 97 927
imp 5171 5172
spec 4518 0 4519
spec 5173 5 5174
mp 5109 5175 1489
mp 4922 5176 4926
mp 4600 4601 5177
intro 5178
dne 5179
intro 5180
intro 5181
gen 5182
gen 5183
mp 5166 5167 5184
intro 5185
mp 5146 5147 5186
intro 5187
intro 5188
mp 5131 5132 5189
imp 5120 89
all 5191
imp 5192 89
imp 287 5193
spec 5194 1 1489
= 25 168
imp 5196 89
all 5197
imp 5198 89
spec 5010 6 5011
mp 379 5200 1489
spec 102 5 1489
mp 5199 5201 5202
mp 4818 5195 5203
intro 5204
gen 5205
mp 806 1489 5206
imp 2092 89
imp 1285 5208
imp 5209 89
imp 5210 89
imp 1337 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 325 5219
imp 1085 5220
all 5221
all 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 2083 762
= 2773 127
imp 5231 89
all 5232
imp 5233 89
imp 5234 769
imp 5235 89
imp 5230 5236
imp 5237 89
imp 1353 2791
imp 5239 89
imp 5240 89
imp 5238 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 325 5249
imp 2220 5250
all 5251
all 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 1572 5112
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
= 665 283
imp 5270 89
all 5271
imp 5272 89
= 7 561
imp 5274 89
all 5275
imp 5276 89
imp 863 89
all 5278
imp 5279 89
imp 5277 5280
spec 5281 17 1489
spec 92 168 1489
mp 5273 5282 5283
imp 1408 2836
imp 5285 89
imp 5286 89
imp 2822 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 325 5295
imp 1732 5296
all 5297
all 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
* 1077 5
s 5306
= 665 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 112
= 17 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
imp 528 325
imp 1982 5321
all 5322
all 5323
imp 5324 89
imp 5320 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
* 1680 5
s 5333
= 665 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 112
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
imp 1998 700
all 5348
all 5349
imp 5350 89
imp 5347 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 732 325
imp 683 5360
all 5361
all 5362
imp 5363 89
imp 679 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
all 5372
= 821 692
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 689 5378
imp 5379 89
imp 5380 325
imp 683 5381
all 5382
all 5383
imp 5384 89
imp 679 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
all 5393
all 5394
spec 715 17 1489
spec 5395 5 5396
spec 5373 112 5397
spec 5359 1 5398
imp 3582 89
imp 2488 5400
imp 5401 89
imp 5402 89
imp 4076 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 325 5411
imp 1762 5412
all 5413
all 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 4048 762
+ 1399 1
= 5423 127
imp 5424 89
all 5425
imp 5426 89
imp 5427 769
imp 5428 89
imp 5422 5429
imp 5430 89
imp 3091 89
imp 2583 5432
imp 5433 89
imp 5434 89
imp 5431 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 325 5443
imp 2364 5444
all 5445
all 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 2127 5411
imp 1762 5454
all 5455
all 5456
imp 5457 89
all 5458
imp 5459 89
spec 5451 5 1489
spec 5458 1 1489
imp 3052 89
= 1511 1344
imp 5464 89
all 5465
imp 5466 89
imp 5467 1516
= 3078 364
imp 5469 89
all 5470
imp 5471 89
imp 5472 1522
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 5403
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 1148 5484
imp 1994 5485
imp 732 5443
imp 2059 5487
all 5488
spec 5489 5 1489
spec 5486 1 5490
mp 1982 5491 1489
imp 732 2302
imp 2059 5493
all 5494
all 5495
imp 1115 528
imp 2808 5497
all 5498
all 5499
imp 624 1148
imp 1994 5501
imp 5500 5502
imp 837 699
imp 3586 5504
all 5505
all 5506
imp 2302 732
imp 2059 5508
imp 5507 5509
all 5510
imp 1285 732
imp 511 5512
all 5513
all 5514
imp 528 1115
imp 740 5516
imp 5515 5517
all 5518
all 5519
= 821 521
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 518 5525
imp 5526 89
imp 1353 5527
imp 511 5528
all 5529
all 5530
= 690 643
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 641 5536
imp 5537 89
imp 5538 837
imp 740 5539
imp 5531 5540
all 5541
all 5542
all 5543
imp 1408 528
imp 511 5545
all 5546
all 5547
imp 747 1285
imp 740 5549
imp 5548 5550
all 5551
all 5552
all 5553
all 5554
imp 2651 528
imp 511 5556
all 5557
all 5558
= 1344 521
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 518 5564
imp 5565 89
imp 747 5566
imp 740 5567
imp 5559 5568
all 5569
all 5570
all 5571
all 5572
all 5573
spec 756 512 1489
spec 5574 364 5575
spec 5555 112 5576
spec 5544 17 5577
spec 5520 519 5578
spec 5511 5 5579
spec 5503 1 5580
mp 5496 5581 1489
mp 1982 5582 1489
mp 325 5583 1489
mp 528 5492 5584
intro 5585
= 25 690
imp 5587 89
all 5588
imp 5589 89
spec 4985 519 4986
imp 1808 121
spec 252 5 1489
spec 5592 519 5593
mp 1732 5594 1489
mp 5590 5591 5595
mp 5463 5596 1489
mp 1982 5586 5597
mp 5295 1489 5598
intro 5599
imp 2812 1595
imp 2818 1624
imp 5602 89
imp 5601 5603
imp 5604 89
imp 5605 89
imp 2488 5606
imp 5607 89
imp 5608 89
imp 3086 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
subst 778 5 519 1489 4205
+ 3636 1
= 5619 1344
imp 5620 89
all 5621
imp 5622 89
= 5 821
imp 5623 5624
= 3078 828
imp 5626 89
all 5627
imp 5628 89
= 5 2356
imp 5629 5630
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 5403
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
* 1724 112
s 5643
= 7 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 5
= 127 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
= 1511 5644
imp 5658 89
all 5659
imp 5660 89
+ 5649 364
= 127 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5661 5667
imp 5668 89
* 1754 127
s 5670
= 1557 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 512
= 364 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
= 7 5671
imp 5685 89
all 5686
imp 5687 89
+ 5676 5
= 364 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
= 364 1
imp 5696 5697
imp 5684 5698
* 2356 364
s 5700
= 169 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 17
= 512 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
= 7 5701
imp 5715 89
all 5716
imp 5717 89
+ 5706 5
= 512 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 104
imp 5714 5727
all 5728
= 169 2395
imp 5730 89
all 5731
imp 5732 89
+ 2400 17
= 519 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 2408 104
imp 5741 5742
all 5743
all 5744
= 690 462
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 460 5750
imp 5751 89
= 690 617
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 616 5757
imp 5758 89
imp 5759 104
imp 5752 5760
all 5761
all 5762
all 5763
spec 630 112 1489
spec 5764 17 5765
spec 5745 519 5766
spec 5729 127 5767
spec 5699 1 5768
mp 5669 5769 1489
= 169 425
imp 5771 89
all 5772
imp 5773 89
* 1 425
+ 5775 17
= 364 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5774 5781
imp 5782 89
subst 5783 5 519 1489 1489
mp 5657 5770 5784
subst 5642 127 1 5785 1489
subst 5617 519 5 5618 5786
mp 5295 1489 5787
intro 5788
mp 5463 5600 5789
intro 5790
dne 5791
intro 5792
intro 5793
gen 5794
gen 5795
mp 5299 5462 5796
intro 5797
mp 5460 5461 5798
intro 5799
intro 5800
mp 5324 1489 1489
intro 5802
intro 5803
mp 5326 1489 5804
intro 5805
dne 5806
mp 5324 5801 5807
intro 5808
mp 5320 1489 1489
intro 5810
intro 5811
mp 5326 1489 5812
intro 5813
dne 5814
mp 5320 5809 5815
intro 5816
mp 5327 5817 1489
mp 5453 1489 5818
intro 5819
gen 5820
mp 5329 1489 5821
intro 5822
dne 5823
mp 5421 1489 5824
intro 5825
gen 5826
mp 5332 5399 5827
intro 5828
dne 5829
mp 5305 1489 5830
intro 5831
gen 5832
mp 5269 5284 5833
intro 5834
dne 5835
mp 5259 1489 5836
intro 5837
gen 5838
mp 869 1489 5839
intro 5840
dne 5841
mp 5229 1489 5842
intro 5843
gen 5844
mp 872 5207 5845
intro 5846
dne 5847
intro 5848
intro 5849
gen 5850
mp 5085 5190 5851
gen 5852
gen 5853
gen 5854
gen 5855
mp 879 5071 5856
intro 5857
imp 1148 89
all 5859
spec 1542 5 1555
= 169 1135
imp 5862 89
all 5863
imp 5864 89
+ 1140 17
= 690 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
= 7 1016
imp 5874 89
all 5875
imp 5876 89
+ 1021 5
= 723 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
= 169 384
imp 5886 89
all 5887
imp 5888 89
+ 2281 17
= 512 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
= 169 2196
imp 5898 89
all 5899
imp 5900 89
+ 2201 17
= 519 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
= 7 2196
imp 5910 89
all 5911
imp 5912 89
+ 2201 5
= 519 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 104
imp 5909 5922
= 169 1650
imp 5924 89
all 5925
imp 5926 89
+ 1655 17
= 690 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
= 7 1650
imp 5936 89
all 5937
imp 5938 89
+ 1655 5
= 690 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 104
imp 5935 5948
all 5949
imp 1703 104
imp 1939 5951
all 5952
all 5953
= 821 462
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 460 5959
imp 5960 89
= 821 617
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 616 5966
imp 5967 89
imp 5968 104
imp 5961 5969
all 5970
all 5971
all 5972
spec 630 364 1489
spec 5973 127 5974
spec 5954 17 5975
spec 5950 1 5976
spec 5923 5 5977
imp 5885 5921
imp 4387 5979
imp 1115 699
imp 683 5981
all 5982
spec 5983 17 1489
spec 5980 1 5984
mp 916 5985 1489
mp 1148 5986 1489
mp 2289 5978 5987
mp 5897 5988 1489
subst 5885 1 5 5989 1489
mp 5873 1489 5990
intro 5991
gen 5992
mp 5860 5861 5993
intro 5994
dne 5995
intro 5996
intro 5997
intro 5998
gen 5999
gen 6000
gen 6001
gen 6002
gen 6003
gen 6004
gen 6005
mp 757 5858 6006
intro 6007
imp 363 268
imp 229 6009
all 6010
+ 364 17
+ 6012 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 89
imp 229 6021
imp 6022 89
imp 6023 89
all 6024
+ 512 112
+ 6026 1
= 6027 5
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 271 6032
imp 6033 89
imp 6034 89
imp 229 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
spec 281 113 1489
spec 6040 5 6041
* 563 5
s 6043
= 562 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 127
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
imp 1185 5360
all 6058
all 6059
imp 6060 89
imp 6057 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 699 650
imp 683 6070
all 6071
all 6072
imp 6073 89
all 6074
= 8 364
imp 6076 89
all 6077
imp 6078 89
imp 6079 268
imp 229 6080
all 6081
imp 732 650
imp 1185 6083
all 6084
all 6085
imp 6086 89
all 6087
imp 6088 89
imp 1607 6089
imp 6082 6090
imp 229 6091
imp 1115 650
imp 511 6093
all 6094
all 6095
imp 6096 89
all 6097
imp 6098 89
imp 1819 6099
imp 271 6100
imp 229 6101
all 6102
= 828 521
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 518 6108
imp 6109 89
imp 6110 650
imp 511 6111
all 6112
all 6113
imp 6114 89
all 6115
imp 6116 89
imp 1835 6117
imp 271 6118
imp 229 6119
all 6120
all 6121
spec 663 127 1489
spec 6122 112 6123
spec 6103 17 6124
spec 6092 1 6125
mp 229 6126 1489
mp 6011 6127 1489
= 1048 6012
imp 6129 89
all 6130
imp 6131 89
= 780 6026
imp 6133 89
all 6134
imp 6135 89
imp 6031 1607
imp 6136 6137
imp 108 1819
imp 1636 6139
all 6140
+ 127 5
spec 125 127 1489
spec 6141 6142 6143
spec 6138 1 6144
= 6142 6142
spec 6130 5 1489
refl 6142
law 6148
mp 6146 6147 6149
intro 6150
mp 6132 6145 6151
mp 6017 6152 1489
mp 1588 6128 6153
= 1511 5307
imp 6155 89
all 6156
imp 6157 89
+ 5312 364
= 17 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 1115 325
imp 1982 6167
all 6168
all 6169
imp 6170 89
imp 6166 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
* 563 112
s 6180
= 562 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 127
= 5 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
= 127 2295
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 2293 6199
imp 6200 89
= 112 2295
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 2293 6206
imp 6207 89
imp 6201 6208
imp 1185 6209
all 6210
all 6211
imp 6212 89
imp 6194 6213
imp 6214 89
imp 6215 89
all 6216
imp 6079 416
imp 229 6218
all 6219
imp 2252 497
imp 229 6221
all 6222
* 1077 127
s 6224
= 169 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 17
= 5 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
= 364 521
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 518 6243
imp 6244 89
imp 6245 535
imp 1982 6246
all 6247
all 6248
imp 6249 89
imp 6238 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 264 6255
imp 6223 6256
imp 493 6257
imp 264 368
imp 229 6259
all 6260
= 5 5890
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 5889 6266
imp 6267 89
= 512 692
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 689 6273
imp 6274 89
= 112 692
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 689 6280
imp 6281 89
imp 6275 6282
imp 511 6283
all 6284
all 6285
imp 6286 89
imp 6268 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 363 6292
imp 6261 6293
imp 359 6294
all 6295
spec 551 1 1489
spec 550 5 6297
spec 6296 112 6298
spec 6258 17 6299
mp 225 6300 1489
mp 6220 6301 1489
= 6027 17
imp 6303 89
all 6304
imp 6305 89
= 113 6026
imp 6307 89
all 6308
imp 6309 89
+ 519 127
= 128 6311
imp 6312 89
all 6313
imp 6314 89
+ 6311 1
= 6316 5
imp 6317 89
all 6318
imp 6319 89
imp 6320 635
imp 6315 6321
spec 4619 6012 4620
spec 6322 5 6323
+ 17 364
= 6325 6012
spec 6308 364 1489
+ 1 112
= 113 6328
spec 15 17 1489
spec 6329 364 6330
mp 6326 6327 6331
intro 6332
mp 6310 6324 6333
mp 6306 6334 1489
mp 117 6302 6335
= 1557 5334
imp 6337 89
all 6338
imp 6339 89
+ 5339 512
= 17 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
imp 837 325
imp 1998 6349
all 6350
all 6351
imp 6352 89
imp 6348 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
spec 6359 1 1489
imp 732 6208
imp 1185 6363
all 6364
all 6365
imp 6366 89
imp 6194 6367
imp 6368 89
spec 6174 17 1489
mp 6194 1489 1489
= 364 2401
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 2399 6376
imp 6377 89
= 127 2401
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 2399 6383
imp 6384 89
imp 6378 6385
imp 841 6386
= 364 692
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 689 6392
imp 6393 89
imp 6275 6394
imp 1998 6395
all 6396
spec 6397 5 1489
spec 6387 1 6398
mp 1185 6399 1489
imp 1100 6378
imp 841 6401
imp 837 6275
imp 1998 6403
all 6404
spec 6405 5 1489
spec 6402 1 6406
mp 1185 6407 1489
mp 732 6408 1489
mp 6201 6400 6409
intro 6410
intro 6411
gen 6412
gen 6413
mp 6366 6371 6414
intro 6415
mp 6369 6370 6416
intro 6417
mp 6176 6362 6418
intro 6419
intro 6420
mp 6212 1489 1489
intro 6422
intro 6423
mp 6214 1489 6424
intro 6425
dne 6426
mp 6212 6421 6427
intro 6428
intro 6371
intro 6430
mp 6214 1489 6431
intro 6432
dne 6433
mp 6194 6429 6434
intro 6435
mp 6215 6436 1489
mp 6361 1489 6437
intro 6438
gen 6439
mp 6217 6336 6440
intro 6441
dne 6442
mp 6179 1489 6443
intro 6444
gen 6445
mp 6075 6154 6446
intro 6447
dne 6448
intro 6449
mp 6017 1489 1489
intro 6451
intro 6452
mp 6019 1489 6453
intro 6454
dne 6455
mp 6017 6450 6456
intro 6457
mp 6011 1489 1489
intro 6459
intro 6460
mp 6019 1489 6461
intro 6462
dne 6463
mp 6011 6458 6464
intro 6465
mp 6020 1489 1489
intro 6467
intro 6468
mp 6022 1489 6469
intro 6470
dne 6471
mp 6020 6466 6472
intro 6473
mp 229 1489 1489
intro 6475
intro 6476
mp 6022 1489 6477
intro 6478
dne 6479
mp 229 6474 6480
intro 6481
mp 6023 6482 1489
mp 6069 1489 6483
intro 6484
gen 6485
mp 6025 6042 6486
intro 6487
dne 6488
gen 6489
gen 6490
gen 6491
gen 6492
mp 716 6008 6493
intro 6494
imp 699 6208
imp 999 6496
all 6497
all 6498
imp 6499 89
all 6500
imp 6501 89
imp 264 6502
all 6503
= 25 17
imp 6505 89
all 6506
imp 6507 89
spec 6503 5 1489
spec 92 5 1489
mp 6508 6509 6510
intro 6511
= 169 561
imp 6513 89
all 6514
imp 6515 89
imp 6516 6496
all 6517
all 6518
imp 6519 89
all 6520
imp 6521 89
imp 423 6522
imp 6503 6523
all 6524
imp 5109 651
all 6526
all 6527
imp 6528 89
all 6529
imp 6530 89
imp 4922 6531
ind 6503
imp 2302 5139
imp 5109 6534
all 6535
all 6536
spec 6529 0 1489
mp 6537 6538 5184
intro 6539
intro 6540
mp 6532 6533 6541
mp 264 1489 1489
imp 732 535
imp 1068 6544
all 6545
all 6546
imp 6547 89
all 6548
imp 6549 89
imp 2408 89
all 6551
imp 1539 89
= 723 318
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 307 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
all 6563
spec 335 364 1489
spec 6564 127 6565
spec 6553 5 6566
imp 1115 6282
imp 1085 6568
all 6569
all 6570
imp 6571 89
all 6572
imp 6573 89
= 169 2010
imp 6575 89
all 6576
imp 6577 89
+ 2015 17
= 5 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6394 6282
imp 683 6587
all 6588
all 6589
imp 6590 89
imp 6586 6591
imp 6592 89
imp 6593 89
all 6594
= 216 364
imp 6596 89
all 6597
imp 6598 89
= 59 512
imp 6600 89
all 6601
imp 6602 89
imp 6079 6603
imp 229 6604
all 6605
= 169 2754
imp 6607 89
all 6608
imp 6609 89
+ 2759 17
= 5 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
= 512 725
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 722 6623
imp 6624 89
= 112 725
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 722 6630
imp 6631 89
imp 6625 6632
imp 1185 6633
all 6634
all 6635
imp 6636 89
imp 6618 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6079 6642
imp 6606 6643
imp 6599 6644
= 216 512
imp 6646 89
all 6647
imp 6648 89
= 59 519
imp 6650 89
all 6651
imp 6652 89
imp 264 6653
imp 229 6654
all 6655
= 5 5866
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 5865 6661
imp 6662 89
= 519 1108
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 1106 6668
imp 6669 89
= 112 1108
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 1106 6675
imp 6676 89
imp 6670 6677
imp 511 6678
all 6679
all 6680
imp 6681 89
imp 6663 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 2252 6687
imp 6656 6688
imp 6649 6689
all 6690
imp 2532 535
imp 511 6692
all 6693
all 6694
imp 6695 89
imp 507 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 264 6701
imp 500 6702
imp 493 6703
all 6704
all 6705
spec 551 5 1489
spec 6706 112 6707
spec 6691 17 6708
spec 6645 1 6709
mp 359 6710 1489
imp 2324 6603
imp 229 6712
spec 6713 1 1489
mp 229 6714 1489
= 128 512
imp 6716 89
all 6717
imp 6718 89
= 25 364
imp 6720 89
all 6721
imp 6722 89
imp 1588 108
imp 6723 6724
spec 125 1 1489
spec 124 112 6726
spec 6725 364 6727
mp 363 6728 1489
mp 6719 6729 1489
mp 2252 6715 6730
intro 6731
intro 6732
gen 6733
mp 371 6711 6734
imp 1835 108
imp 5590 6736
spec 124 512 6726
spec 6737 112 6738
= 7 2326
imp 6740 89
all 6741
imp 6742 89
+ 2331 5
= 690 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
= 8 690
imp 6752 89
all 6753
imp 6754 89
imp 6751 6755
= 8 723
imp 6757 89
all 6758
imp 6759 89
imp 732 6760
all 6761
= 8 821
imp 6763 89
all 6764
imp 6765 89
imp 1549 6766
all 6767
all 6768
spec 556 512 1489
spec 6769 364 6770
spec 6762 17 6771
spec 6756 1 6772
mp 2408 6773 1489
mp 2324 6739 6774
mp 768 6775 1489
mp 363 6735 6776
imp 837 6632
imp 2220 6778
all 6779
all 6780
imp 6781 89
all 6782
imp 6783 89
spec 6782 1 1489
imp 1562 89
= 512 1696
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 1694 6791
imp 6792 89
= 127 1696
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 1694 6798
imp 6799 89
imp 6793 6800
imp 1202 6801
= 364 1108
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 1106 6807
imp 6808 89
imp 6670 6809
imp 1982 6810
all 6811
spec 6812 5 1489
spec 6802 1 6813
mp 683 6814 1489
imp 1777 6793
imp 1202 6816
imp 1285 6670
imp 1982 6818
all 6819
spec 6820 5 1489
spec 6817 1 6821
mp 683 6822 1489
mp 1115 6823 1489
mp 6394 6815 6824
intro 6825
= 25 512
imp 6827 89
all 6828
imp 6829 89
spec 4985 364 4986
spec 5592 364 5593
mp 1085 6832 1489
mp 6830 6831 6833
mp 6786 6834 1489
mp 683 6826 6835
mp 6282 1489 6836
intro 6837
* 6 690
s 6839
= 169 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 17
= 127 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
subst 778 5 364 1489 4205
* 1077 723
s 6855
= 7 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 5
= 821 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
* 1680 690
s 6870
= 7 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 5
= 127 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 562 6856
imp 6885 89
all 6886
imp 6887 89
+ 6861 127
= 821 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
* 1680 821
s 6897
= 1511 6898
imp 6899 89
all 6900
imp 6901 89
* 1 6898
+ 6903 364
= 828 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6902 6909
imp 6910 89
= 7 6898
imp 6912 89
all 6913
imp 6914 89
+ 6903 5
= 828 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 3044
imp 6911 6924
* 1724 828
s 6926
= 169 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 17
= 1276 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
= 7 6927
imp 6941 89
all 6942
imp 6943 89
+ 6932 5
= 1276 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
imp 6952 104
imp 6940 6953
all 6954
= 169 2437
imp 6956 89
all 6957
imp 6958 89
+ 2442 17
= 1344 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6959 6965
imp 6966 89
imp 2450 104
imp 6967 6968
all 6969
all 6970
= 1399 462
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 460 6976
imp 6977 89
= 1399 617
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 616 6983
imp 6984 89
imp 6985 104
imp 6978 6986
all 6987
all 6988
all 6989
spec 630 723 1489
spec 6990 690 6991
spec 6971 364 6992
spec 6955 112 6993
spec 6925 1 6994
mp 6896 6995 1489
mp 6869 6996 1489
subst 6884 112 1 6997 1489
intro 6998
* 6 821
s 7000
= 169 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 17
= 828 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
refl 364
law 7015
subst 1641 364 5 6854 7016
subst 7014 5 364 7017 1489
mp 6869 6999 7018
subst 6853 364 5 6854 7019
mp 6282 1489 7020
intro 7021
mp 6786 6838 7022
intro 7023
dne 7024
intro 7025
intro 7026
gen 7027
gen 7028
mp 6571 6785 7029
intro 7030
intro 7031
mp 6590 1489 1489
intro 7033
intro 7034
mp 6592 1489 7035
intro 7036
dne 7037
mp 6590 7032 7038
intro 7039
mp 6586 1489 1489
intro 7041
intro 7042
mp 6592 1489 7043
intro 7044
dne 7045
mp 6586 7040 7046
intro 7047
mp 6593 7048 1489
mp 6784 1489 7049
intro 7050
gen 7051
mp 6595 6777 7052
intro 7053
dne 7054
mp 6574 1489 7055
intro 7056
gen 7057
mp 6552 6567 7058
intro 7059
dne 7060
mp 6550 1489 7061
intro 7062
gen 7063
mp 6501 6543 7064
intro 7065
dne 7066
intro 7067
imp 186 108
imp 5199 7069
spec 124 193 6726
spec 7070 17 7071
mp 102 7072 4853
mp 423 7073 1489
mp 264 7068 7074
intro 7075
intro 7076
gen 7077
mp 6525 6542 7078
mp 6504 6512 7079
intro 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
gen 7086
mp 664 6495 7087
intro 7088
+ 470 5
= 7090 364
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 616 7095
imp 7096 89
+ 470 17
= 7098 364
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 460 7103
imp 7104 89
* 2010 1
+ 7106 112
= 7107 512
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 2014 7112
imp 7113 89
= 7 2010
imp 7115 89
all 7116
imp 7117 89
+ 7106 5
= 7119 512
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 3925
imp 7114 7127
* 2754 1
+ 7129 17
= 7130 519
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 6610 7135
imp 7136 89
+ 7129 5
= 7138 519
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 2758 7143
imp 7144 89
imp 7145 104
imp 7137 7146
all 7147
= 587 690
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 586 7153
imp 7154 89
= 289 690
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 287 7160
imp 7161 89
imp 7162 104
imp 7155 7163
all 7164
all 7165
spec 606 127 1489
spec 7166 302 7167
spec 7148 5 7168
spec 7128 1 7169
+ 2015 5
= 512 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7118 7176
imp 7177 89
imp 7178 7126
* 514 1
+ 7180 5
= 7181 519
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 518 7186
imp 7187 89
imp 528 7188
all 7189
= 690 318
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 307 7195
imp 7196 89
= 309 690
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 307 7202
imp 7203 89
imp 7197 7204
all 7205
all 7206
spec 611 127 1489
spec 7207 112 7208
spec 7190 17 7209
spec 7179 5 7210
mp 469 7211 1489
mp 7105 7170 7212
spec 7179 1 7210
mp 624 7214 1489
mp 7097 7213 7215
intro 7216
intro 7217
gen 7218
gen 7219
gen 7220
gen 7221
gen 7222
mp 631 7089 7223
intro 7224
mp 307 1489 1489
intro 7226
intro 7227
mp 324 1489 7228
intro 7229
dne 7230
mp 307 1489 7231
mp 322 1489 1489
intro 7233
intro 7234
mp 324 1489 7235
intro 7236
dne 7237
spec 7100 1 1489
* 428 5
+ 7240 17
= 7241 1
refl 127
law 7243
subst 1629 127 318 1489 7244
= 7241 42
= 470 461
spec 66 303 1489
spec 7247 1 7248
refl 309
law 7250
subst 7246 308 317 7249 7251
subst 7242 318 127 7245 7252
mp 310 7239 7253
intro 7254
mp 7102 1489 7255
intro 7256
gen 7257
mp 321 7238 7258
intro 7259
dne 7260
mp 313 7232 7261
intro 7262
intro 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 612 7225 7268
intro 7269
imp 573 89
all 7271
+ 568 17
= 569 7273
+ 1 127
= 7275 6328
imp 7276 3459
+ 1 364
= 7278 13
imp 7279 3703
all 7280
spec 46 112 1489
spec 7281 17 7282
spec 7277 568 7283
* 563 17
+ 7285 127
= 7286 1
= 512 1
* 563 1
+ 7289 112
+ 7285 112
= 7290 7291
imp 264 3925
imp 121 7293
spec 214 5 1489
spec 7294 1 7295
= 665 563
imp 7297 89
all 7298
imp 7299 89
= 562 1077
imp 7301 89
all 7302
imp 7303 89
+ 6043 112
= 7305 512
+ 7289 127
= 7307 512
imp 7308 204
imp 7306 7309
imp 7304 7310
= 1511 1680
imp 7312 89
all 7313
imp 7314 89
+ 5306 127
= 7316 519
* 1077 1
+ 7318 364
= 7319 519
imp 7320 204
imp 7317 7321
imp 7315 7322
all 7323
= 1557 1724
imp 7325 89
all 7326
imp 7327 89
+ 5333 364
= 7329 690
* 1680 1
+ 7331 17
= 7332 690
imp 7333 204
imp 7330 7334
imp 7328 7335
all 7336
all 7337
= 562 1754
imp 7339 89
all 7340
imp 7341 89
* 1724 5
+ 7343 112
= 7344 723
* 1724 1
+ 7346 17
= 7347 723
imp 7348 204
imp 7345 7349
imp 7342 7350
all 7351
all 7352
all 7353
= 569 821
= 572 821
imp 7356 204
imp 7355 7357
imp 567 7358
all 7359
all 7360
all 7361
all 7362
spec 581 364 1489
spec 7363 127 7364
spec 7354 17 7365
spec 7338 112 7366
spec 7324 1 7367
spec 7311 5 7368
mp 7300 7369 1489
mp 573 7370 1489
mp 570 7371 1489
mp 108 7296 7372
= 7286 512
= 7290 512
imp 7375 264
imp 7374 7376
imp 1679 7377
+ 5306 364
= 7379 519
+ 7318 127
= 7381 519
imp 7382 204
imp 7380 7383
imp 1688 7384
all 7385
= 1874 1724
imp 7387 89
all 7388
imp 7389 89
+ 5333 512
= 7391 690
imp 7392 7334
imp 7390 7393
all 7394
all 7395
spec 7354 112 7365
spec 7396 17 7397
spec 7386 5 7398
spec 7378 1 7399
mp 567 7400 1489
mp 570 7401 1489
mp 573 7402 1489
mp 204 7373 7403
subst 778 5 1 7404 4205
subst 884 1 5 7405 4460
refl 7273
law 7407
subst 7292 5 1 7406 7408
= 1 7305
refl 572
law 7411
subst 7410 572 364 1489 7412
subst 7288 572 7273 7409 7413
subst 7287 364 7273 7414 1489
mp 7274 7284 7415
mp 3437 1489 7416
intro 7417
gen 7418
mp 7272 1489 7419
intro 7420
dne 7421
mp 37 1489 7422
intro 7423
gen 7424
mp 590 1489 7425
intro 7426
dne 7427
intro 7428
mp 598 1489 1489
intro 7430
intro 7431
mp 600 1489 7432
intro 7433
dne 7434
mp 598 7429 7435
intro 7436
mp 287 1489 1489
intro 7438
intro 7439
mp 600 1489 7440
intro 7441
dne 7442
mp 287 7437 7443
intro 7444
mp 601 7445 1489
intro 7446
mp 591 1489 1489
intro 7448
intro 7449
mp 593 1489 7450
intro 7451
dne 7452
mp 591 7447 7453
intro 7454
mp 586 1489 1489
intro 7456
intro 7457
mp 593 1489 7458
intro 7459
dne 7460
mp 586 7455 7461
intro 7462
mp 594 7463 1489
intro 7464
intro 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 607 7270 7470
intro 7471
s 7286
+ 7473 1
= 7474 7286
imp 7475 89
all 7476
imp 7477 89
spec 181 569 1489
+ 7305 1
= 7480 7286
imp 7481 89
all 7482
imp 7483 89
= 7474 7305
imp 7485 89
all 7486
imp 7487 89
* 1077 112
+ 7489 364
s 7490
+ 7491 1
* 1077 17
+ 7493 127
= 7492 7494
imp 7495 89
all 7496
imp 7497 89
+ 7494 1
= 7499 5
imp 7500 89
all 7501
imp 7502 89
= 7492 5
imp 7504 89
all 7505
imp 7506 89
imp 7503 7507
imp 7498 7508
* 1680 127
+ 7510 512
s 7511
+ 7512 1
= 7513 17
imp 7514 89
all 7515
imp 7516 89
= 7513 5
imp 7518 89
all 7519
imp 7520 89
imp 108 7521
imp 7517 7522
all 7523
s 569
spec 125 7525 1489
spec 7524 572 7526
spec 7509 569 7527
+ 7285 563
+ 7529 1
= 7530 7305
imp 7531 89
all 7532
imp 7533 89
= 7474 7529
imp 7535 89
all 7536
imp 7537 89
+ 7489 1077
= 7492 7539
imp 7540 89
all 7541
imp 7542 89
+ 7539 1
= 7544 5
imp 7545 89
all 7546
imp 7547 89
imp 7548 7507
imp 7543 7549
+ 568 561
spec 7524 7551 7526
spec 7550 572 7552
+ 7285 561
+ 7554 1
= 7555 7529
imp 7556 89
all 7557
imp 7558 89
= 7474 7554
imp 7560 89
all 7561
imp 7562 89
+ 7489 563
= 7492 7564
imp 7565 89
all 7566
imp 7567 89
+ 7564 1
= 7569 5
imp 7570 89
all 7571
imp 7572 89
imp 7573 7507
imp 7568 7574
+ 568 283
spec 7524 7576 7526
spec 7575 7551 7577
= 7525 7576
= 7473 1
imp 7580 7507
spec 110 7525 1489
spec 7581 7576 7582
= 1 7554
addS 568 112
law 7585
refl 7576
law 7587
subst 7584 7576 7525 7586 7588
mp 7579 7583 7589
mp 7563 7578 7590
+ 7285 1
= 7592 7285
imp 7593 89
all 7594
imp 7595 89
+ 7489 1
= 7597 7489
imp 7598 89
all 7599
imp 7600 89
+ 7489 5
= 7569 7602
imp 7603 89
all 7604
imp 7605 89
imp 1823 7606
imp 7601 7607
+ 7510 1
= 7609 7510
imp 7610 89
all 7611
imp 7612 89
+ 7510 17
+ 7614 1
+ 7510 5
= 7615 7616
imp 7617 89
all 7618
imp 7619 89
imp 108 7620
imp 7613 7621
all 7622
* 1724 364
+ 7624 1
= 7625 112
imp 7626 89
all 7627
imp 7628 89
+ 7624 17
+ 7630 1
= 7631 135
imp 7632 89
all 7633
imp 7634 89
imp 108 7635
imp 7629 7636
all 7637
all 7638
spec 144 568 1489
spec 7639 568 7640
spec 7623 283 7641
spec 7608 561 7642
spec 92 568 1489
mp 7596 7643 7644
mp 567 7645 1489
mp 7559 7591 7646
mp 7538 7553 7647
+ 6043 1
= 7649 7305
imp 7650 89
all 7651
imp 7652 89
= 7530 6043
imp 7654 89
all 7655
imp 7656 89
= 7544 7493
imp 7658 89
all 7659
imp 7660 89
+ 7493 1
= 7662 5
imp 7663 89
all 7664
imp 7665 89
imp 7666 7548
imp 7661 7667
+ 7510 1680
+ 7669 1
= 7670 17
imp 7671 89
all 7672
imp 7673 89
= 7670 5
imp 7675 89
all 7676
imp 7677 89
imp 108 7678
imp 7674 7679
all 7680
spec 125 7551 1489
spec 7681 571 7682
spec 7668 572 7683
* 563 168
+ 7685 1
= 7686 6043
imp 7687 89
all 7688
imp 7689 89
= 7530 7685
imp 7691 89
all 7692
imp 7693 89
* 1077 283
= 7544 7695
imp 7696 89
all 7697
imp 7698 89
+ 7695 1
= 7700 5
imp 7701 89
all 7702
imp 7703 89
imp 7704 7548
imp 7699 7705
* 561 6
spec 7681 7707 7682
spec 7706 571 7708
= 7551 7707
= 7529 1
imp 7711 7548
spec 110 7551 1489
spec 7712 7707 7713
= 1 7685
mulS 561 5
law 7716
refl 7707
law 7718
subst 7715 7707 7551 7717 7719
mp 7710 7714 7720
mp 7694 7709 7721
= 1511 563
imp 7723 89
all 7724
imp 7725 89
= 1557 1077
imp 7727 89
all 7728
imp 7729 89
= 7700 5306
imp 7731 89
all 7732
imp 7733 89
imp 927 7734
imp 7730 7735
= 1874 1680
imp 7737 89
all 7738
imp 7739 89
* 1680 17
+ 7741 1
= 7742 5333
imp 7743 89
all 7744
imp 7745 89
imp 108 7746
imp 7740 7747
all 7748
= 3047 112
imp 7750 89
all 7751
imp 7752 89
* 1724 17
+ 7754 1
= 7755 148
imp 7756 89
all 7757
imp 7758 89
imp 108 7759
imp 7753 7760
all 7761
all 7762
spec 157 561 1489
spec 7763 561 7764
spec 7749 6 7765
spec 7736 1 7766
spec 92 561 1489
mp 7726 7767 7768
mp 186 7769 1489
mp 7690 7722 7770
mp 7657 7684 7771
= 572 572
spec 7651 17 1489
mp 7773 7774 7412
intro 7775
mp 7653 7772 7776
mp 7534 7648 7777
mp 7488 7528 7778
= 572 569
= 7305 1
imp 7781 7503
spec 110 572 1489
spec 7782 569 7783
= 1 7286
refl 569
law 7786
subst 7785 569 364 1489 7787
subst 7781 364 569 7788 1489
mp 7780 7784 7789
mp 7484 7779 7790
mp 7478 7479 7791
intro 7792
mp 186 7793 5063
intro 7794
dne 7795
intro 7796
intro 7797
intro 7798
gen 7799
gen 7800
gen 7801
gen 7802
gen 7803
gen 7804
mp 582 7472 7805
intro 7806
spec 210 1 1489
spec 209 5 7808
imp 272 264
spec 206 5 1489
spec 7810 1 7811
mp 200 7812 1489
mp 204 7809 7813
imp 3925 121
spec 110 5 1489
spec 7815 1 7816
subst 884 1 5 1489 4460
mp 104 7817 7818
mp 108 1489 7819
intro 7820
mp 896 7814 7821
intro 7822
gen 7823
gen 7824
mp 560 7807 7825
intro 7826
+ 5 317
= 7828 127
spec 6721 317 1489
* 5 428
+ 17 7831
= 7832 1
= 25 42
spec 15 5 1489
spec 7834 317 7835
subst 7833 318 127 7245 7836
mp 7829 7830 7837
intro 7838
mp 6723 1489 7839
intro 7840
gen 7841
mp 321 7238 7842
intro 7843
dne 7844
intro 7845
gen 7846
gen 7847
gen 7848
gen 7849
mp 557 7827 7850
intro 7851
* 6 364
s 7853
* 7854 1
* 2010 17
s 7856
= 7855 7857
imp 7858 89
all 7859
imp 7860 89
imp 1236 7861
all 7862
imp 7863 89
all 7864
imp 204 368
imp 229 7866
all 7867
* 6 512
s 7869
* 7870 1
* 2395 17
s 7872
= 7871 7873
imp 7874 89
all 7875
imp 7876 89
imp 423 7877
all 7878
imp 7879 89
all 7880
imp 7881 89
imp 7868 7882
imp 359 7883
spec 442 17 1489
spec 7884 5 7885
mp 493 7886 1489
mp 500 7887 1489
= 5 2016
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 2014 7893
imp 7894 89
imp 699 6282
imp 683 7896
all 7897
all 7898
imp 7899 89
imp 7895 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
s 7240
* 427 364
+ 7907 17
* 7906 7908
+ 364 7909
= 7910 462
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 460 7915
imp 7916 89
* 2754 112
s 7918
* 2753 519
+ 7920 127
* 7919 7921
+ 519 7922
= 7923 521
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 518 7928
imp 7929 89
imp 528 7930
imp 511 7931
all 7932
all 7933
imp 7934 89
imp 7917 7935
imp 7936 89
s 308
* 302 127
+ 7939 5
* 7938 7940
+ 127 7941
spec 7903 7942 1489
= 25 427
imp 7944 89
all 7945
imp 7946 89
imp 121 1808
spec 175 5 1489
spec 7948 302 7949
= 128 427
imp 7951 89
all 7952
imp 7953 89
= 25 127
imp 7955 89
all 7956
imp 7957 89
imp 1588 121
imp 2244 7959
imp 108 635
imp 1004 7961
all 7962
spec 125 5 1489
spec 7963 112 7964
spec 7960 302 7965
mp 7958 7966 1489
* 51 127
+ 7968 1
= 7969 427
imp 7970 89
all 7971
imp 7972 89
= 128 7968
imp 7974 89
all 7975
imp 7976 89
* 51 364
= 1048 7978
imp 7979 89
all 7980
imp 7981 89
+ 7978 1
= 7983 5
imp 7984 89
all 7985
imp 7986 89
imp 7987 1588
imp 7982 7988
imp 108 1607
imp 1913 7990
all 7991
* 51 112
spec 125 112 1489
spec 7992 7993 7994
spec 7989 302 7995
= 112 7993
imp 3044 1588
spec 110 112 1489
spec 7998 7993 7999
= 1 7968
spec 56 112 1489
refl 7993
law 8003
subst 8001 7993 112 8002 8004
mp 7997 8000 8005
mp 7977 7996 8006
= 128 127
imp 8008 89
all 8009
imp 8010 89
= 216 561
imp 8012 89
all 8013
imp 8014 89
= 7983 568
imp 8016 89
all 8017
imp 8018 89
imp 1588 8019
imp 8015 8020
= 216 563
imp 8022 89
all 8023
imp 8024 89
* 51 17
+ 8026 1
= 8027 6043
imp 8028 89
all 8029
imp 8030 89
imp 108 8031
imp 8025 8032
all 8033
= 8027 148
imp 8035 89
all 8036
imp 8037 89
imp 108 8038
imp 493 8039
all 8040
all 8041
spec 157 51 1489
spec 8042 168 8043
spec 8034 112 8044
spec 8021 112 8045
spec 220 17 1489
mp 4910 8046 8047
spec 92 112 1489
mp 8011 8048 8049
mp 7973 8007 8050
mp 7954 7967 8051
mp 7947 7950 8052
mp 460 1489 8053
* 1 7940
+ 8055 127
* 8056 303
+ 8057 5
= 7942 8058
spec 7912 8056 1489
s 470
* 8061 7908
+ 364 8062
* 1 7908
+ 8064 364
* 8065 428
+ 8066 17
= 8063 8067
s 7106
* 2009 512
+ 8070 5
* 8069 8071
+ 512 8072
* 1 8071
+ 8074 512
* 8075 2010
+ 8076 5
= 8073 8077
all 8078
s 7129
* 2753 17
+ 8081 5
* 8080 8082
+ 17 8083
* 1 8082
+ 8085 17
* 8086 2754
+ 8087 5
= 8084 8088
all 8089
all 8090
spec 455 302 1489
spec 8091 127 8092
spec 8079 5 8093
spec 8068 1 8094
mp 8059 8060 8095
intro 8096
mp 7914 8054 8097
intro 8098
mp 7917 1489 8099
= 7180 7922
imp 8101 89
all 8102
imp 8103 89
* 1135 1
= 8105 5
imp 8106 89
all 8107
imp 8108 89
+ 690 5
= 8110 5866
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 5865 8115
imp 8116 89
imp 8109 8117
imp 5873 8118
+ 8070 112
* 7857 8120
= 169 1016
imp 8122 89
all 8123
imp 8124 89
+ 1021 17
= 723 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
* 1016 1
= 8134 5
imp 8135 89
all 8136
imp 8137 89
+ 723 5
= 8139 8126
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8125 8144
imp 8145 89
imp 8138 8146
imp 8133 8147
all 8148
= 169 1087
imp 8150 89
all 8151
imp 8152 89
+ 1092 17
= 821 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
* 1087 1
= 8162 5
imp 8163 89
all 8164
imp 8165 89
+ 821 5
= 8167 8154
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8153 8172
imp 8173 89
imp 8166 8174
imp 8161 8175
all 8176
all 8177
= 828 462
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 460 8183
imp 8184 89
+ 828 5
= 8186 462
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 460 8191
imp 8192 89
imp 474 8193
imp 8185 8194
all 8195
all 8196
all 8197
spec 488 512 1489
spec 8198 364 8199
spec 8178 5 8200
spec 8149 1 8201
spec 8119 8121 8202
mp 528 8203 1489
= 7180 7919
imp 8205 89
all 8206
imp 8207 89
* 1077 519
s 8209
* 8210 127
s 8211
= 8105 8212
imp 8213 89
all 8214
imp 8215 89
* 8212 5
= 8105 8217
imp 8218 89
all 8219
imp 8220 89
imp 8216 8221
= 8134 17
imp 8223 89
all 8224
imp 8225 89
= 8134 69
imp 8227 89
all 8228
imp 8229 89
imp 8226 8230
all 8231
spec 249 7854 1489
spec 8232 7857 8233
spec 8222 8120 8234
* 6 519
s 8236
* 8237 1
= 8238 8212
imp 8239 89
all 8240
imp 8241 89
imp 1602 8242
spec 8243 5 1489
mp 511 8244 1489
mp 8208 8235 8245
mp 8104 8204 8246
intro 8247
intro 8248
gen 8249
gen 8250
mp 7934 8100 8251
intro 8252
mp 7937 7943 8253
intro 8254
mp 7905 1489 8255
intro 8256
gen 8257
mp 7865 7888 8258
intro 8259
dne 8260
intro 8261
intro 8262
intro 8263
gen 8264
gen 8265
gen 8266
gen 8267
mp 552 7852 8268
intro 8269
mp 460 1489 1489
intro 8271
intro 8272
mp 468 1489 8273
intro 8274
dne 8275
mp 460 1489 8276
mp 466 1489 1489
intro 8278
intro 8279
mp 468 1489 8280
intro 8281
dne 8282
+ 512 17
= 8284 2016
imp 8285 89
all 8286
imp 8287 89
= 7106 17
imp 8289 89
all 8290
+ 519 112
+ 2759 127
= 8292 8293
imp 8294 89
all 8295
imp 8296 89
* 8 2010
+ 8298 112
= 8284 8299
spec 8295 8 1489
* 18 2754
+ 8302 127
= 6328 8303
* 5 2010
+ 8305 112
refl 512
law 8307
subst 3063 512 8306 1489 8308
* 17 2754
+ 8310 127
+ 8311 1
= 8312 8303
* 2754 5
= 1 8314
refl 7106
law 8316
subst 8315 7106 17 1489 8317
refl 17
law 8319
subst 1595 17 7106 8318 8320
+ 8311 8314
= 8322 1
* 127 364
* 1 8324
* 1 364
* 5 8324
* 5 364
+ 8328 112
+ 8327 8329
+ 5 8330
+ 8326 8331
+ 8325 8332
+ 1 8333
= 1 8303
= 8303 1
+ 8327 8328
+ 5 8337
+ 8326 8338
+ 8325 8339
+ 1 8340
+ 8341 112
* 364 512
* 5 8343
* 5 512
* 17 8343
* 17 512
+ 8346 8347
+ 17 8348
+ 8345 8349
+ 8344 8350
+ 5 8351
+ 8352 127
= 8353 1
+ 8340 112
+ 1 8355
+ 8351 127
+ 5 8357
= 8358 8
= 8357 1
+ 8339 112
+ 8325 8361
+ 8350 127
+ 8344 8363
+ 8344 1
= 8364 8365
= 8363 1
+ 8338 112
+ 8326 8368
+ 8349 127
+ 8345 8370
+ 8345 1
= 8371 8372
= 8370 1
+ 8337 112
+ 5 8375
+ 8348 127
+ 17 8377
= 8378 25
+ 8348 1
+ 8347 1
+ 8346 8381
= 8380 8382
* 512 519
* 112 8384
+ 8385 5
+ 8386 1
+ 8385 8
= 8387 8388
all 8389
spec 23 8327 1489
spec 8390 8328 8391
spec 8383 112 8392
refl 8376
law 8394
subst 8379 8375 8330 8393 8395
+ 8349 1
+ 17 8380
= 8397 8398
+ 112 8
= 159 8400
all 8401
spec 23 5 1489
spec 8402 8337 8403
spec 8399 112 8404
subst 8374 8376 8331 8396 8405
refl 8369
law 8407
subst 8373 8368 8331 8406 8408
+ 8350 1
+ 8345 8397
= 8410 8411
* 17 519
+ 8413 5
+ 8414 1
+ 8413 8
= 8415 8416
all 8417
spec 23 8326 1489
spec 8418 8338 8419
spec 8412 112 8420
subst 8367 8369 8332 8409 8421
refl 8362
law 8423
subst 8366 8361 8332 8422 8424
+ 8351 1
+ 8344 8410
= 8426 8427
* 17 8384
+ 8429 5
+ 8430 1
+ 8429 8
= 8431 8432
all 8433
spec 23 8325 1489
spec 8434 8339 8435
spec 8428 112 8436
subst 8360 8362 8333 8425 8437
refl 8356
law 8439
subst 8359 8355 8333 8438 8440
+ 8352 1
+ 5 8426
= 8442 8443
spec 23 1 1489
spec 22 8340 8445
spec 8444 112 8446
subst 8354 8356 8334 8441 8447
= 8303 7275
= 8302 1
+ 8324 364
+ 51 8451
* 13 8452
+ 5 17
+ 8343 512
+ 51 8455
* 8454 8456
= 8457 1
+ 8325 8326
+ 1 8459
+ 8460 8338
+ 8344 8345
+ 5 8462
+ 8463 8349
= 8464 1
+ 8459 8338
+ 1 8466
+ 8462 8349
+ 5 8468
= 8469 8
+ 8462 1
+ 8344 8372
= 8471 8472
spec 8434 8326 8435
spec 8473 8338 8474
refl 8467
law 8476
subst 8470 8466 8340 8475 8477
+ 8463 1
+ 5 8471
= 8479 8480
spec 22 8459 8445
spec 8481 8338 8482
subst 8465 8467 8341 8478 8483
* 1 8452
* 5 8452
+ 8485 8486
* 5 8456
* 17 8456
+ 8488 8489
= 8490 1
+ 8460 8486
+ 8463 8489
= 8493 8479
= 8489 1
* 5 51
* 5 8451
+ 8496 8497
* 17 51
* 17 8455
+ 8499 8500
= 8501 1
+ 5 8497
+ 17 8500
= 8504 25
+ 8343 1
* 17 8506
+ 8346 70
= 8507 8508
* 112 8
+ 148 238
= 8510 8511
all 8512
spec 74 5 1489
spec 8513 8324 8514
spec 8509 364 8515
refl 8503
law 8517
subst 8505 8497 8337 8516 8518
+ 1 8500
= 8501 8520
spec 53 5 1489
refl 8498
law 8523
subst 8521 8496 5 8522 8524
subst 8502 8503 8338 8519 8525
* 17 216
+ 8499 70
= 8527 8528
spec 8513 51 8514
spec 8529 8451 8530
subst 8495 8498 8338 8526 8531
refl 8492
law 8533
subst 8494 8486 8338 8532 8534
+ 1 8489
= 8490 8536
= 8488 1
* 1 8451
+ 52 8539
* 5 8455
+ 8496 8541
= 8542 1
+ 1 8539
+ 5 8541
= 8545 8
* 5 8506
+ 8344 59
= 8547 8548
spec 74 1 1489
spec 73 8324 8550
spec 8549 364 8551
refl 8544
law 8553
subst 8546 8539 8459 8552 8554
+ 1 8541
= 8542 8556
spec 53 1 1489
refl 8540
law 8559
subst 8557 52 1 8558 8560
subst 8543 8544 8460 8555 8561
* 5 216
+ 8496 59
= 8563 8564
spec 73 51 8550
spec 8565 8451 8566
subst 8538 8540 8460 8562 8567
refl 8487
law 8569
subst 8537 8485 8460 8568 8570
subst 8491 8492 8461 8535 8571
* 8454 1
+ 59 70
= 8573 8574
spec 80 1 1489
spec 79 5 8576
spec 8575 8452 8577
subst 8458 8487 8461 8572 8578
subst 8458 8461 8341 8484 8579
* 13 2010
* 8454 2754
= 8582 8573
= 2754 1
+ 8451 51
+ 8455 51
= 8586 1
+ 51 364
+ 8324 8588
+ 8343 216
+ 51 8506
= 8590 8591
+ 8384 8
+ 8384 1
+ 5 8594
= 8593 8595
all 8596
spec 34 8324 1489
spec 8597 51 8598
spec 8592 364 8599
+ 364 51
+ 8324 8601
+ 512 51
+ 8343 8603
= 8604 8506
+ 1 512
= 780 8606
spec 15 364 1489
spec 8607 51 8608
refl 8602
law 8610
subst 8605 8601 8588 8609 8611
+ 8455 1
+ 8343 780
= 8613 8614
+ 8384 5
+ 8616 1
= 8617 8593
all 8618
spec 23 8324 1489
spec 8619 364 8620
spec 8615 51 8621
subst 8587 8602 8589 8612 8622
subst 8587 8589 8452 8600 8623
s 8451
= 1 8586
+ 8451 0
s 8627
+ 8455 0
s 8629
= 8630 193
add0 8451
law 8632
refl 8628
law 8634
subst 8631 8627 8451 8633 8635
addS 8451 0
law 8637
subst 8587 8628 8625 8636 8638
refl 8585
law 8640
subst 8626 8585 8625 8639 8641
= 2754 193
= 2753 1
+ 51 127
* 8645 364
* 8588 512
= 8647 1
+ 364 8324
spec 8607 8324 8608
+ 7978 8324
* 51 512
+ 8652 8343
+ 1 8343
= 8653 8654
spec 56 364 1489
refl 8651
law 8657
subst 8655 7978 364 8656 8658
* 8588 1
* 364 1
+ 55 8661
= 8660 8662
+ 51 5
* 8664 1
+ 55 59
= 8665 8666
all 8667
spec 80 51 1489
spec 8668 127 8669
spec 8663 364 8670
subst 8648 8651 8649 8659 8671
subst 8648 8649 8451 8650 8672
* 1 512
= 2753 8674
= 563 1
+ 127 51
= 1048 7278
spec 15 127 1489
spec 8678 51 8679
= 1 8601
= 8601 1
+ 127 0
s 8683
+ 364 0
s 8685
= 8686 193
add0 127
law 8688
refl 8684
law 8690
subst 8687 8683 127 8689 8691
addS 127 0
law 8693
subst 8682 8684 561 8692 8694
refl 8677
law 8696
subst 8681 8677 561 8695 8697
subst 8676 8677 8645 8680 8698
refl 2009
law 8700
subst 8675 561 8645 8699 8701
subst 8644 8646 8451 8673 8702
refl 2010
law 8704
subst 8643 2009 8451 8703 8705
subst 8584 8625 8585 8642 8706
subst 8584 8585 8452 8624 8707
refl 8581
law 8709
subst 8583 2010 8452 8708 8710
= 8302 2759
spec 7834 1 7835
refl 8298
law 8714
subst 8712 8 13 8713 8715
subst 8450 8581 8453 8711 8716
subst 8450 8453 8341 8580 8717
refl 8299
law 8719
subst 8449 8298 8341 8718 8720
subst 8336 8342 8334 8448 8721
subst 8335 8299 8334 8722 8720
+ 8331 8460
+ 8347 127
+ 8346 8725
+ 17 8726
+ 8727 8463
= 8728 1
+ 8326 8330
+ 8325 8730
+ 1 8731
+ 5 8732
+ 8345 8726
+ 8344 8734
+ 5 8735
+ 17 8736
= 8737 1
+ 5 8731
+ 1 8739
+ 17 8735
+ 5 8741
= 8742 8
= 8741 1
+ 5 8730
+ 8325 8745
+ 17 8734
+ 8344 8747
= 8748 8365
+ 17 8372
+ 8345 25
= 8750 8751
+ 5 113
= 8400 8753
all 8754
spec 34 5 1489
spec 8755 8326 8756
spec 8752 8330 8757
refl 8746
law 8759
subst 8749 8745 8332 8758 8760
+ 17 8365
+ 8344 25
= 8762 8763
spec 8755 8325 8756
spec 8764 8730 8765
subst 8744 8746 8333 8761 8766
refl 8740
law 8768
subst 8743 8739 8333 8767 8769
spec 8755 1 8756
spec 32 8731 8771
subst 8738 8740 8334 8770 8772
+ 8330 8460
+ 5 8774
+ 8726 8463
+ 17 8776
= 8777 25
= 8776 1
+ 8326 8329
+ 8325 8780
+ 1 8781
+ 8327 8782
+ 8345 8725
+ 8344 8784
+ 5 8785
+ 8346 8786
= 8787 1
+ 8327 8781
+ 1 8789
+ 8346 8785
+ 5 8791
= 8792 8
= 8791 1
+ 8327 8780
+ 8325 8795
+ 8346 8784
+ 8344 8797
= 8798 8365
+ 8346 8372
+ 8346 1
+ 8345 8801
= 8800 8802
+ 8385 1
+ 5 8804
= 8388 8805
all 8806
spec 34 8327 1489
spec 8807 8326 8808
spec 8803 8329 8809
refl 8796
law 8811
subst 8799 8795 8730 8810 8812
+ 8346 8365
+ 8344 8801
= 8814 8815
spec 8807 8325 8808
spec 8816 8780 8817
subst 8794 8796 8731 8813 8818
refl 8790
law 8820
subst 8793 8789 8731 8819 8821
+ 8346 8
+ 5 8801
= 8823 8824
spec 8807 1 8808
spec 8825 8781 8826
subst 8788 8790 8732 8822 8827
+ 8329 8460
+ 8327 8829
+ 8725 8463
+ 8346 8831
= 8832 8801
= 8831 1
+ 8326 112
+ 8325 8835
+ 1 8836
+ 8328 8837
+ 8345 127
+ 8344 8839
+ 5 8840
+ 8347 8841
= 8842 1
+ 8328 8836
+ 1 8844
+ 8347 8840
+ 5 8846
= 8847 8
= 8846 1
+ 8328 8835
+ 8325 8850
+ 8347 8839
+ 8344 8852
= 8853 8365
+ 8347 8372
+ 8345 8381
= 8855 8856
* 112 519
+ 8858 8
+ 8858 1
+ 5 8860
= 8859 8861
all 8862
spec 34 8328 1489
spec 8863 8326 8864
spec 8857 112 8865
refl 8851
law 8867
subst 8854 8850 8780 8866 8868
+ 8347 8365
+ 8344 8381
= 8870 8871
spec 8863 8325 8864
spec 8872 8835 8873
subst 8849 8851 8781 8869 8874
refl 8845
law 8876
subst 8848 8844 8781 8875 8877
+ 8347 8
+ 5 8381
= 8879 8880
spec 8863 1 8864
spec 8881 8836 8882
subst 8843 8845 8782 8878 8883
+ 112 8460
+ 8328 8885
+ 127 8463
+ 8347 8887
= 8888 8381
= 8887 1
+ 112 8459
+ 1 8891
+ 127 8462
+ 5 8893
= 8894 8
= 8893 1
+ 112 8326
+ 8325 8897
+ 127 8345
+ 8344 8899
= 8900 8365
= 128 7275
spec 15 112 1489
spec 8902 8326 8903
refl 8898
law 8905
subst 8901 8897 8835 8904 8906
+ 127 8365
+ 8344 128
= 8908 8909
+ 364 8
+ 5 1048
= 8911 8912
all 8913
spec 34 112 1489
spec 8914 8325 8915
spec 8910 8326 8916
subst 8896 8898 8836 8907 8917
refl 8892
law 8919
subst 8895 8891 8836 8918 8920
+ 127 8
+ 5 128
= 8922 8923
spec 8914 1 8915
spec 8924 8459 8925
subst 8890 8892 8837 8921 8926
refl 8886
law 8928
subst 8889 8885 8837 8927 8929
+ 8725 1
+ 8347 128
= 8931 8932
+ 8858 5
+ 8934 1
= 8935 8859
all 8936
spec 23 8328 1489
spec 8937 112 8938
spec 8933 8460 8939
subst 8834 8886 8838 8930 8940
subst 8834 8838 8782 8884 8941
refl 8830
law 8943
subst 8833 8829 8782 8942 8944
+ 8726 1
+ 8346 8931
= 8946 8947
spec 8390 8329 8391
spec 8948 8460 8949
subst 8779 8830 8783 8945 8950
subst 8779 8783 8732 8828 8951
refl 8775
law 8953
subst 8778 8774 8732 8952 8954
+ 8727 1
+ 17 8946
= 8956 8957
spec 8402 8330 8403
spec 8958 8460 8959
subst 8729 8775 8733 8955 8960
subst 8729 8733 8334 8773 8961
+ 8331 7106
+ 8727 8314
= 8964 8956
= 8314 1
* 8452 1
* 8456 5
= 8968 1
* 8451 1
+ 55 8970
* 51 5
* 8455 5
+ 8972 8973
= 8974 1
+ 1 8970
+ 5 8973
= 8977 8
= 8973 1
* 8324 1
+ 8980 8661
* 8343 5
* 512 5
+ 8982 8983
= 8984 1
+ 8325 8661
+ 8344 8983
= 8987 8365
* 512 1
= 8989 8674
spec 66 364 1489
spec 8990 1 8991
refl 8986
law 8993
subst 8988 8661 8326 8992 8994
+ 1 8983
= 8984 8996
= 8982 1
* 127 8326
* 364 8345
= 9000 1
* 1 127
* 9002 364
* 8328 1
* 5 8661
= 9004 9005
spec 86 1 1489
spec 85 127 9007
spec 9006 364 9008
* 127 1
* 9010 364
* 364 5
* 9012 512
= 9013 8674
= 8661 8326
spec 66 127 1489
spec 9015 1 9016
refl 9011
law 9018
subst 9014 9010 9002 9017 9019
= 1 9013
* 9012 1
* 364 59
= 9022 9023
* 8983 1
* 512 59
= 9025 9026
all 9027
spec 86 127 1489
spec 9028 1 9029
spec 9024 364 9030
subst 9021 9011 8999 9031 9019
subst 9001 9011 9003 9020 9032
subst 9001 9003 8325 9009 9033
* 127 8661
* 364 8983
= 9036 8661
refl 9035
law 9038
subst 9037 8661 8326 8992 9039
* 8343 1
* 364 8989
= 9041 9042
spec 9028 364 9029
spec 9043 1 9044
subst 8998 9035 8999 9040 9045
subst 8998 8999 8325 9034 9046
refl 8981
law 9048
subst 8997 8980 8325 9047 9049
subst 8985 8986 8459 8995 9050
* 8455 1
+ 9041 8989
= 9052 9053
* 8616 1
* 8384 1
+ 9056 59
= 9055 9057
all 9058
spec 80 8324 1489
spec 9059 364 9060
spec 9054 1 9061
subst 8979 8981 8459 9051 9062
refl 8976
law 9064
subst 8978 8970 8459 9063 9065
+ 1 8973
= 8974 9067
spec 56 1 1489
refl 8971
law 9070
subst 9068 55 1 9069 9071
subst 8975 8976 8460 9066 9072
* 8456 1
+ 55 9052
= 9074 9075
spec 8668 8451 8669
spec 9076 1 9077
subst 8969 8971 8460 9073 9078
= 8314 64
subst 9080 2010 8452 8708 8317
subst 8966 8967 8460 9079 9081
refl 8963
law 9083
subst 8965 7106 8460 9082 9084
+ 1 8314
= 8322 9086
= 8311 1
= 8311 7275
= 8310 1
= 8310 70
refl 8305
law 9092
subst 9091 2010 8452 8708 9093
subst 9090 8486 8338 8532 9094
refl 8306
law 9096
subst 9089 8305 8338 9095 9097
subst 9088 8368 8331 8406 9098
+ 8306 7106
refl 9100
law 9101
subst 9087 8306 8331 9099 9102
subst 8323 8963 8724 9085 9103
subst 8323 8724 8334 8962 9104
subst 8323 8334 8299 8723 9105
subst 8313 7106 17 8321 9106
subst 8304 8306 512 8309 9107
mp 8300 8301 9108
intro 9109
mp 8297 1489 9110
intro 9111
gen 9112
mp 8291 1489 9113
intro 9114
dne 9115
mp 8288 1489 9116
intro 9117
gen 9118
mp 465 8283 9119
intro 9120
dne 9121
mp 479 8277 9122
intro 9123
intro 9124
intro 9125
gen 9126
gen 9127
gen 9128
gen 9129
gen 9130
mp 489 8270 9131
intro 9132
* 127 112
+ 9134 17
* 666 9135
+ 112 9136
= 9137 1
* 5 112
* 1 9139
* 17 112
* 1 9141
* 112 112
* 17 9143
* 1 9144
+ 17 9141
+ 5 9146
+ 9145 9147
+ 9142 9148
+ 9140 9149
+ 64 9150
* 5 9135
+ 9152 112
* 9153 561
+ 9154 17
= 1 9155
= 9155 1
+ 9145 9146
+ 9142 9158
+ 9140 9159
+ 64 9160
+ 9161 5
* 5 17
* 17 127
* 5 9164
* 112 127
* 5 9166
* 127 127
* 112 9168
* 5 9169
+ 112 9166
+ 9170 9171
+ 9167 9172
+ 9165 9173
+ 9163 9174
+ 9175 17
= 9176 1
+ 9160 5
+ 64 9178
+ 9174 17
+ 9163 9180
+ 9163 1
= 9181 9182
= 9180 1
+ 9159 5
+ 9140 9185
+ 9173 17
+ 9165 9187
+ 9165 1
= 9188 9189
= 9187 1
+ 9158 5
+ 9142 9192
+ 9172 17
+ 9167 9194
+ 9167 1
= 9195 9196
= 9194 1
+ 9146 5
+ 9145 9199
+ 9171 17
+ 9170 9201
+ 9170 1
= 9202 9203
= 9201 1
+ 5 9141
+ 17 9206
+ 112 25
+ 17 113
= 9208 9209
all 8924
spec 34 17 1489
spec 9211 5 9212
spec 9210 9141 9213
+ 9141 5
+ 17 9215
+ 9166 17
+ 112 9217
= 9218 113
+ 9166 1
+ 1 9166
= 9220 9221
spec 15 9141 1489
spec 9222 5 9223
refl 9216
law 9225
subst 9219 9215 9206 9224 9226
+ 9171 1
+ 112 9220
= 9228 9229
+ 6142 1
= 9231 8922
all 9232
spec 23 17 1489
spec 9233 9141 9234
spec 9230 5 9235
subst 9205 9216 9207 9227 9236
subst 9205 9207 9147 9214 9237
refl 9200
law 9239
subst 9204 9199 9147 9238 9240
+ 9172 1
+ 9170 9228
= 9242 9243
* 364 364
* 127 9245
* 17 9246
+ 9247 5
+ 9248 1
+ 9247 8
= 9249 9250
all 9251
spec 23 9145 1489
spec 9252 9146 9253
spec 9244 5 9254
subst 9198 9200 9148 9241 9255
refl 9193
law 9257
subst 9197 9192 9148 9256 9258
+ 9173 1
+ 9167 9242
= 9260 9261
* 17 8324
+ 9263 5
+ 9264 1
+ 9263 8
= 9265 9266
all 9267
spec 23 9142 1489
spec 9268 9158 9269
spec 9262 5 9270
subst 9191 9193 9149 9259 9271
refl 9186
law 9273
subst 9190 9185 9149 9272 9274
+ 9174 1
+ 9165 9260
= 9276 9277
* 112 364
* 17 9279
+ 9280 5
+ 9281 1
+ 9280 8
= 9282 9283
all 9284
spec 23 9140 1489
spec 9285 9159 9286
spec 9278 5 9287
subst 9184 9186 9150 9275 9288
refl 9179
law 9290
subst 9183 9178 9150 9289 9291
+ 9175 1
+ 9163 9276
= 9293 9294
+ 9215 1
+ 9141 8
= 9296 9297
all 9298
spec 23 64 1489
spec 9299 9160 9300
spec 9295 5 9301
subst 9177 9179 9151 9292 9302
= 9155 42
= 9154 1
+ 9142 17
+ 64 9306
+ 51 112
* 9307 9308
+ 9167 112
+ 9163 9310
* 9311 8645
= 9312 1
+ 64 9140
+ 9314 9159
+ 9163 9165
+ 9316 1
+ 9163 9189
= 9317 9318
spec 9299 9140 9300
spec 9319 9159 9320
* 64 9308
* 9306 9308
+ 9322 9323
* 9163 8645
* 9310 8645
+ 9325 9326
= 9327 1
+ 9314 9323
+ 9316 9326
= 9330 9317
= 9326 1
+ 9142 9145
+ 9333 9146
+ 9167 9170
+ 9335 1
+ 9167 9203
= 9336 9337
spec 9268 9145 9269
spec 9338 9146 9339
* 9142 9308
* 17 9308
+ 9341 9342
* 9167 8645
* 112 8645
+ 9344 9345
= 9346 1
+ 9333 9342
+ 9335 9345
= 9349 9336
= 9345 1
+ 8499 9141
* 112 51
+ 9353 9166
= 9354 9221
spec 53 17 1489
refl 9352
law 9357
subst 9355 8499 17 9356 9358
* 112 216
+ 9353 238
= 9360 9361
* 127 8
* 127 5
+ 9364 9010
= 9363 9365
all 9366
spec 74 17 1489
spec 9367 51 9368
spec 9362 112 9369
subst 9351 9352 9146 9359 9370
refl 9348
law 9372
subst 9350 9342 9146 9371 9373
+ 1 9345
= 9346 9375
= 9344 1
* 9142 51
* 9142 112
+ 9378 9379
* 9167 51
* 9167 127
+ 9381 9382
= 9383 1
+ 9142 9379
+ 9167 9382
= 9386 9196
= 9382 1
* 9141 112
* 1 9389
* 9166 127
* 5 9391
= 9392 59
* 9166 1
* 112 9010
= 9394 9395
* 9364 1
* 127 59
= 9397 9398
all 9399
spec 86 17 1489
spec 9400 112 9401
spec 9396 112 9402
refl 9390
law 9404
subst 9393 9389 9144 9403 9405
* 9167 1
* 5 9394
= 9407 9408
spec 85 9141 9007
spec 9409 112 9410
subst 9388 9390 9145 9406 9411
refl 9385
law 9413
subst 9387 9379 9145 9412 9414
+ 1 9382
= 9383 9416
spec 53 9142 1489
refl 9380
law 9419
subst 9417 9378 9142 9418 9420
subst 9384 9385 9333 9415 9421
* 9167 216
+ 9381 9407
= 9423 9424
* 9263 8
* 9263 5
* 9263 1
+ 9427 9428
= 9426 9429
all 9430
spec 74 9142 1489
spec 9431 51 9432
spec 9425 112 9433
subst 9377 9380 9333 9422 9434
refl 9343
law 9436
subst 9376 9341 9333 9435 9437
subst 9347 9348 9334 9374 9438
* 9310 1
+ 9407 238
= 9440 9441
* 9264 1
+ 9428 59
= 9443 9444
all 9445
spec 80 9142 1489
spec 9446 17 9447
spec 9442 9308 9448
subst 9332 9343 9334 9439 9449
subst 9332 9334 9159 9340 9450
refl 9329
law 9452
subst 9331 9323 9159 9451 9453
+ 1 9326
= 9327 9455
= 9325 1
* 64 51
* 64 112
+ 9458 9459
* 9163 51
* 9163 127
+ 9461 9462
= 9463 1
+ 64 9459
+ 9163 9462
= 9466 9182
* 9163 1
* 5 70
= 9468 9469
spec 85 5 9007
spec 9470 112 9471
refl 9465
law 9473
subst 9467 9459 9140 9472 9474
+ 1 9462
= 9463 9476
spec 53 64 1489
refl 9460
law 9479
subst 9477 9458 64 9478 9480
subst 9464 9465 9314 9475 9481
* 9163 216
+ 9461 9468
= 9483 9484
* 9141 8
* 9141 5
* 9141 1
+ 9487 9488
= 9486 9489
all 9490
spec 74 64 1489
spec 9491 51 9492
spec 9485 112 9493
subst 9457 9460 9314 9482 9494
refl 9324
law 9496
subst 9456 9322 9314 9495 9497
subst 9328 9329 9315 9454 9498
* 9311 1
+ 9468 9440
= 9500 9501
* 9215 1
+ 9488 59
= 9503 9504
all 9505
spec 80 64 1489
spec 9506 9306 9507
spec 9502 9308 9508
subst 9313 9324 9315 9499 9509
subst 9313 9315 9161 9321 9510
* 9307 283
* 9311 561
= 9513 9500
= 561 1
+ 112 51
spec 8902 51 8903
= 1 8677
= 8677 1
+ 112 0
s 9520
= 8684 193
add0 112
law 9523
refl 9521
law 9525
subst 9522 9520 112 9524 9526
addS 112 0
law 9528
subst 9519 9521 283 9527 9529
refl 9516
law 9531
subst 9518 9516 283 9530 9532
subst 9515 9516 9308 9517 9533
refl 9512
law 9535
subst 9514 283 9308 9534 9536
* 1 561
= 9154 9538
= 9153 1
+ 64 9142
+ 9541 17
+ 9163 9167
+ 9543 1
+ 9163 9196
= 9544 9545
spec 9299 9142 9300
spec 9546 17 9547
= 9153 6328
= 9152 1
* 1 9206
* 5 25
+ 9163 59
= 9552 9553
spec 73 5 8550
spec 9554 9141 9555
= 9152 59
= 9135 1
= 9135 42
= 9010 9002
spec 66 112 1489
spec 9560 17 9561
refl 445
law 9563
subst 9559 348 9141 9562 9564
subst 9558 9215 9206 9224 9565
refl 448
law 9567
subst 9557 445 9206 9566 9568
subst 9550 9551 9541 9556 9569
refl 449
law 9571
subst 9549 448 9541 9570 9572
subst 9540 9542 9307 9548 9573
refl 450
law 9575
subst 9539 449 9307 9574 9576
subst 9305 9512 9309 9537 9577
subst 9305 9309 9161 9511 9578
refl 451
law 9580
subst 9304 450 9161 9579 9581
subst 9157 9162 9151 9303 9582
subst 9156 451 9151 9583 9581
+ 9145 9206
+ 9142 9585
+ 9140 9586
+ 64 9587
+ 17 9588
+ 17 9166
+ 9170 9590
+ 9167 9591
+ 9165 9592
+ 9163 9593
+ 112 9594
= 9595 1
+ 17 9587
+ 64 9597
+ 112 9593
+ 9163 9599
= 9600 9182
= 9599 1
+ 17 9586
+ 9140 9603
+ 112 9592
+ 9165 9605
= 9606 9189
= 9605 1
+ 17 9585
+ 9142 9609
+ 112 9591
+ 9167 9611
= 9612 9196
= 9611 1
+ 9145 9207
+ 112 9590
+ 9170 9616
= 9617 9203
refl 9615
law 9619
subst 9618 9207 9147 9214 9620
+ 112 9203
+ 9170 113
= 9622 9623
spec 9211 9145 9212
spec 9624 9206 9625
subst 9614 9615 9148 9621 9626
refl 9610
law 9628
subst 9613 9609 9148 9627 9629
+ 112 9196
+ 9167 113
= 9631 9632
spec 9211 9142 9212
spec 9633 9585 9634
subst 9608 9610 9149 9630 9635
refl 9604
law 9637
subst 9607 9603 9149 9636 9638
+ 112 9189
+ 9165 113
= 9640 9641
spec 9211 9140 9212
spec 9642 9586 9643
subst 9602 9604 9150 9639 9644
refl 9598
law 9646
subst 9601 9597 9150 9645 9647
+ 112 9182
+ 9163 113
= 9649 9650
spec 9211 64 9212
spec 9651 9587 9652
subst 9596 9598 9151 9648 9653
= 9137 113
= 9136 1
* 1 112
+ 1 9657
+ 51 9658
* 9659 9206
* 5 127
+ 5 9661
+ 51 9662
* 9663 9590
= 9664 1
+ 9140 9333
+ 64 9666
+ 9206 9667
+ 9165 9335
+ 9163 9669
+ 9590 9670
= 9671 1
+ 9145 9141
+ 9142 9673
+ 9140 9674
+ 64 9675
+ 5 9676
+ 9170 9166
+ 9167 9678
+ 9165 9679
+ 9163 9680
+ 17 9681
= 9682 1
+ 5 9675
+ 64 9684
+ 17 9680
+ 9163 9686
= 9687 9182
= 9686 1
+ 5 9674
+ 9140 9690
+ 17 9679
+ 9165 9692
= 9693 9189
= 9692 1
+ 5 9673
+ 9142 9696
+ 17 9678
+ 9167 9698
= 9699 9196
+ 17 9203
+ 9170 25
= 9701 9702
spec 8755 9145 8756
spec 9703 9141 9704
refl 9697
law 9706
subst 9700 9696 9585 9705 9707
+ 17 9196
+ 9167 25
= 9709 9710
spec 8755 9142 8756
spec 9711 9673 9712
subst 9695 9697 9586 9708 9713
refl 9691
law 9715
subst 9694 9690 9586 9714 9716
+ 17 9189
+ 9165 25
= 9718 9719
spec 8755 9140 8756
spec 9720 9674 9721
subst 9689 9691 9587 9717 9722
refl 9685
law 9724
subst 9688 9684 9587 9723 9725
+ 17 9182
+ 9163 25
= 9727 9728
spec 8755 64 8756
spec 9729 9675 9730
subst 9683 9685 9588 9726 9731
+ 9141 9667
+ 5 9733
+ 9166 9670
+ 17 9735
= 9736 25
= 9735 1
+ 9141 9666
+ 64 9739
+ 9166 9669
+ 9163 9741
= 9742 9182
= 9741 1
+ 9141 9333
+ 9140 9745
+ 9166 9335
+ 9165 9747
= 9748 9189
= 9747 1
+ 9141 9145
+ 9142 9751
+ 9166 9170
+ 9167 9753
= 9754 9196
spec 9222 9145 9223
refl 9752
law 9757
subst 9755 9751 9673 9756 9758
+ 9166 9196
+ 9167 9220
= 9760 9761
+ 8324 8
+ 8324 1
+ 5 9764
= 9763 9765
all 9766
spec 34 9141 1489
spec 9767 9142 9768
spec 9762 9145 9769
subst 9750 9752 9674 9759 9770
refl 9746
law 9772
subst 9749 9745 9674 9771 9773
+ 9166 9189
+ 9165 9220
= 9775 9776
spec 9767 9140 9768
spec 9777 9333 9778
subst 9744 9746 9675 9774 9779
refl 9740
law 9781
subst 9743 9739 9675 9780 9782
+ 9166 9182
+ 9163 9220
= 9784 9785
spec 9767 64 9768
spec 9786 9666 9787
subst 9738 9740 9676 9783 9788
refl 9734
law 9790
subst 9737 9733 9676 9789 9791
+ 9590 1
+ 17 9220
= 9793 9794
spec 8402 9141 8403
spec 9795 9667 9796
subst 9672 9734 9677 9792 9797
subst 9672 9677 9588 9732 9798
* 51 9206
* 9658 9206
+ 9800 9801
* 51 9590
* 9662 9590
+ 9803 9804
= 9805 1
+ 9206 9801
+ 9590 9804
= 9808 9793
= 9804 1
+ 9140 9145
+ 9541 9811
+ 9165 9170
+ 9543 9813
= 9814 1
+ 9142 9811
+ 64 9816
+ 9167 9813
+ 9163 9818
= 9819 9182
+ 9167 9189
+ 9165 9196
= 9821 9822
+ 9263 1
+ 5 9824
= 9266 9825
all 9826
spec 34 9142 1489
spec 9827 9140 9828
spec 9823 9145 9829
refl 9817
law 9831
subst 9820 9816 9666 9830 9832
spec 9546 9811 9547
subst 9815 9817 9667 9833 9834
* 9657 9206
+ 9551 9836
* 5 9590
* 9661 9590
+ 9838 9839
= 9840 1
+ 9541 9836
+ 9543 9839
= 9843 9544
= 9839 1
* 9657 5
* 9657 9141
+ 9846 9847
* 9661 17
* 9661 9166
+ 9849 9850
= 9851 1
+ 9140 9847
+ 9165 9850
= 9854 9189
= 9850 1
* 112 9141
* 1 9857
* 127 9166
* 5 9859
= 9860 59
= 9859 1
* 348 112
* 9134 127
= 9864 9002
refl 9863
law 9866
subst 9865 348 9141 9562 9867
= 1 9864
* 9134 1
* 127 238
= 9870 9871
all 9024
spec 86 112 1489
spec 9873 17 9874
spec 9872 112 9875
subst 9869 9863 9857 9876 9867
subst 9862 9863 9389 9868 9877
subst 9862 9389 9144 9403 9878
refl 9858
law 9880
subst 9861 9857 9144 9879 9881
* 9661 1
* 5 9010
= 9883 9884
spec 85 112 9007
spec 9885 9141 9886
subst 9856 9858 9145 9882 9887
refl 9853
law 9889
subst 9855 9847 9145 9888 9890
+ 1 9850
= 9851 9892
= 9849 1
* 1 148
* 5 146
= 9896 59
spec 9560 5 9561
refl 9895
law 9899
subst 9897 148 9139 9898 9900
spec 9885 5 9886
subst 9894 9895 9140 9901 9902
refl 9848
law 9904
subst 9893 9846 9140 9903 9905
subst 9852 9853 9811 9891 9906
* 9661 25
+ 9849 9883
= 9908 9909
* 17 364
* 9911 8
* 9911 5
* 9911 1
+ 9913 9914
= 9912 9915
all 9916
spec 74 9657 1489
spec 9917 5 9918
spec 9910 9141 9919
subst 9845 9848 9811 9907 9920
refl 9842
law 9922
subst 9844 9836 9811 9921 9923
+ 1 9839
= 9840 9925
refl 9837
law 9927
subst 9926 9551 9541 9556 9928
subst 9841 9842 9812 9924 9929
* 9662 1
+ 59 9883
= 9931 9932
spec 79 9657 8576
spec 9933 9206 9934
subst 9810 9837 9812 9930 9935
subst 9810 9812 9667 9835 9936
refl 9807
law 9938
subst 9809 9801 9667 9937 9939
+ 1 9804
= 9805 9941
= 9803 1
* 51 9141
+ 8972 9944
* 51 9166
+ 8026 9946
= 9947 1
+ 5 9944
+ 17 9946
= 9950 25
spec 56 9141 1489
refl 9949
law 9953
subst 9951 9944 9141 9952 9954
+ 1 9946
= 9947 9956
spec 56 5 1489
refl 9945
law 9959
subst 9957 8972 5 9958 9960
subst 9948 9949 9206 9955 9961
* 51 25
+ 8026 55
= 9963 9964
* 51 8
+ 8972 55
= 9966 9967
all 9968
spec 74 51 1489
spec 9969 5 9970
spec 9965 9141 9971
subst 9943 9945 9206 9962 9972
refl 9802
law 9974
subst 9942 9800 9206 9973 9975
subst 9806 9807 9668 9940 9976
* 9663 1
+ 55 9931
= 9978 9979
spec 8668 9658 8669
spec 9980 9206 9981
subst 9665 9802 9668 9977 9982
subst 9665 9668 9588 9799 9983
* 9659 445
* 9663 9135
= 9986 9978
refl 9985
law 9988
subst 9987 445 9206 9566 9989
* 1 9135
= 9136 9991
= 666 1
+ 9658 51
+ 9662 51
= 9995 1
+ 51 9657
+ 1 9997
+ 5 216
+ 51 8
= 9999 10000
spec 34 1 1489
spec 33 51 10002
spec 10001 9657 10003
+ 9657 51
+ 1 10005
+ 9661 51
+ 5 10007
= 10008 8
+ 9661 1
+ 1 9661
= 10010 10011
spec 15 9657 1489
spec 10012 51 10013
refl 10006
law 10015
subst 10009 10005 9997 10014 10016
+ 9662 1
+ 5 10010
= 10018 10019
spec 22 9657 8445
spec 10020 51 10021
subst 9996 10006 9998 10017 10022
subst 9996 9998 9659 10004 10023
s 9658
= 1 9995
+ 9658 0
s 10027
+ 9662 0
s 10029
= 10030 193
add0 9658
law 10032
refl 10028
law 10034
subst 10031 10027 9658 10033 10035
addS 9658 0
law 10037
subst 9996 10028 10025 10036 10038
refl 9994
law 10040
subst 10026 9994 10025 10039 10041
= 666 193
= 568 1
* 9308 1
* 8645 5
= 10046 1
+ 55 238
+ 8972 9364
= 10049 1
+ 1 238
+ 5 9364
= 10052 8
spec 9560 1 9561
refl 10051
law 10055
subst 10053 238 9657 10054 10056
+ 1 9364
= 10049 10058
refl 10048
law 10060
subst 10059 55 1 9069 10061
subst 10050 10051 9658 10057 10062
* 8645 1
+ 55 9010
= 10064 10065
spec 8668 112 8669
spec 10066 1 10067
subst 10047 10048 9658 10063 10068
= 568 64
refl 288
law 10071
subst 10070 283 9308 9534 10072
subst 10044 10045 9658 10069 10073
refl 444
law 10075
subst 10043 288 9658 10074 10076
subst 9993 10025 9994 10042 10077
subst 9993 9994 9659 10024 10078
refl 446
law 10080
subst 9992 444 9659 10079 10081
subst 9656 9985 9660 9990 10082
subst 9656 9660 9588 9984 10083
refl 447
law 10085
subst 9655 446 9588 10084 10086
subst 9138 9589 9151 9654 10087
subst 9138 9151 451 9584 10088
gen 10089
gen 10090
gen 10091
gen 10092
mp 456 9133 10093
intro 10094
imp 423 7861
all 10096
imp 10097 89
all 10098
imp 10099 89
imp 204 10100
all 10101
spec 10101 1 1489
spec 92 1 1489
mp 92 10103 10104
intro 10105
imp 287 7861
all 10107
imp 10108 89
all 10109
imp 10110 89
imp 379 10111
imp 10101 10112
all 10113
imp 5089 434
all 10115
imp 10116 89
all 10117
imp 10118 89
imp 97 10119
ind 10101
* 6 112
s 10122
* 10123 1
* 303 0
s 10125
= 10124 10126
imp 10127 89
all 10128
imp 10129 89
imp 5089 10130
all 10131
spec 10117 0 1489
imp 97 186
imp 5109 10134
spec 4951 0 4952
spec 10135 1 10136
mp 5089 10137 1489
spec 97 1 1489
mp 97 10138 10139
mp 180 4946 10140
intro 10141
dne 10142
intro 10143
gen 10144
mp 10132 10133 10145
intro 10146
intro 10147
mp 10120 10121 10148
spec 7070 5 7071
mp 102 10150 4853
mp 379 10151 1489
mp 204 1489 10152
* 2754 17
s 10154
= 7871 10155
imp 10156 89
all 10157
imp 10158 89
imp 5277 10159
all 10160
imp 10161 89
all 10162
imp 10163 89
* 384 5
= 10165 8069
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
= 113 112
imp 10172 89
all 10173
imp 10174 89
* 514 5
= 10176 8080
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 1236 10183
imp 8011 10184
imp 6606 10185
imp 6599 10186
imp 2252 6653
imp 229 10188
all 10189
* 685 5
s 8105
= 10191 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 379 10199
imp 6723 10200
imp 10190 10201
imp 6649 10202
all 10203
= 216 519
imp 10205 89
all 10206
imp 10207 89
= 59 690
imp 10209 89
all 10210
imp 10211 89
imp 363 10212
imp 229 10213
all 10214
* 718 5
* 1690 1
s 10217
= 10216 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 379 10225
imp 375 10226
imp 10215 10227
imp 10208 10228
all 10229
all 10230
spec 400 112 1489
spec 10231 17 10232
spec 10204 17 10233
spec 10187 5 10234
mp 359 10235 1489
mp 371 10236 1489
spec 92 17 1489
mp 10175 10237 10238
mp 740 10239 1489
* 8210 17
s 10241
= 8238 10242
imp 10243 89
all 10244
imp 10245 89
imp 1072 10246
all 10247
imp 10248 89
all 10249
imp 10250 89
= 7 1077
imp 10252 89
all 10253
imp 10254 89
* 6840 1
* 6871 17
s 10257
= 10256 10258
imp 10259 89
all 10260
imp 10261 89
imp 10255 10262
all 10263
imp 10264 89
all 10265
imp 10266 89
* 127 10242
+ 10268 17
* 8210 10269
s 10270
= 8238 10271
imp 10272 89
all 10273
imp 10274 89
imp 1072 10275
all 10276
* 17 8069
+ 10278 1
spec 10265 10279 1489
* 718 1
= 10281 5
imp 10282 89
all 10283
imp 10284 89
s 8314
* 7919 10286
* 112 10286
+ 10288 5
* 2754 10289
s 10290
= 1 10271
* 8210 1
s 10293
* 127 10294
+ 10295 1
* 8210 10296
s 10297
* 8212 10294
= 10298 10299
* 6871 1
s 10301
* 5 10302
+ 10303 1
* 6871 10304
s 10305
* 6871 5
s 10307
* 10308 10302
= 10306 10309
all 10310
spec 411 2754 1489
spec 10311 112 10312
spec 10300 5 10313
refl 10291
law 10315
subst 10292 10291 10287 10314 10316
* 8212 10242
= 8238 10318
imp 10319 89
all 10320
imp 10321 89
* 6871 364
s 10323
= 10281 10324
imp 10325 89
all 10326
imp 10327 89
* 10324 5
= 10281 10329
imp 10330 89
all 10331
imp 10332 89
imp 10328 10333
= 8162 17
imp 10335 89
all 10336
imp 10337 89
= 8162 69
imp 10339 89
all 10340
imp 10341 89
imp 10338 10342
all 10343
* 193 512
s 10345
spec 249 10346 1489
spec 10344 7919 10347
spec 10334 10286 10348
= 10256 10324
imp 10350 89
all 10351
imp 10352 89
imp 1602 10353
spec 10354 1 1489
spec 209 127 7808
spec 252 1 1489
spec 251 127 10357
mp 1072 10358 1489
mp 6079 10356 10359
mp 1598 10360 1489
mp 1129 10355 10361
mp 8242 10349 10362
mp 10322 1489 10363
intro 10364
* 6871 112
s 10366
* 10324 10367
= 10256 10368
imp 10369 89
all 10370
imp 10371 89
subst 884 1 127 1489 4460
* 1705 1
= 10374 5
imp 10375 89
all 10376
imp 10377 89
* 10286 7919
= 1 10318
* 8212 1
* 1 8212
= 10381 10382
spec 66 7919 1489
spec 10383 10286 10384
refl 10287
law 10386
subst 10380 10287 10379 10385 10387
* 1650 1
= 10389 10242
imp 10390 89
all 10391
imp 10392 89
= 10374 10367
imp 10394 89
all 10395
imp 10396 89
* 10367 5
= 10374 10398
imp 10399 89
all 10400
imp 10401 89
imp 10397 10402
* 1680 723
s 10404
* 10405 1
= 10406 17
imp 10407 89
all 10408
imp 10409 89
= 10406 69
imp 10411 89
all 10412
imp 10413 89
imp 10410 10414
all 10415
spec 249 2196 1489
spec 10416 10286 10417
spec 10403 7919 10418
* 2196 17
= 10420 10286
spec 10391 17 1489
mp 10421 10422 1489
intro 10423
mp 10393 10419 10424
subst 10378 10379 10287 10388 10425
subst 10372 127 1 10373 10426
mp 10322 1489 10427
intro 10428
mp 1598 10365 10429
intro 10430
dne 10431
subst 10285 10287 10291 10317 10432
intro 10433
gen 10434
mp 10277 10280 10435
intro 10436
mp 10267 1489 10437
intro 10438
gen 10439
mp 10168 1489 10440
intro 10441
dne 10442
mp 10251 1489 10443
intro 10444
gen 10445
mp 10171 10240 10446
intro 10447
dne 10448
mp 10164 1489 10449
intro 10450
gen 10451
mp 10099 10153 10452
intro 10453
dne 10454
intro 10455
intro 10456
gen 10457
mp 10114 10149 10458
mp 10102 10106 10459
intro 10460
intro 10461
gen 10462
gen 10463
mp 443 10095 10464
intro 10465
s 148
* 17 10467
+ 10468 5
* 112 10469
s 10470
= 10471 1
* 17 17
* 5 10473
* 1 10474
* 1 17
+ 10476 9163
+ 10475 10477
+ 51 10478
s 348
* 10480 10467
= 1 10481
= 10481 1
+ 51 9163
+ 51 10476
* 10484 10485
+ 51 9141
+ 51 9139
* 10487 10488
= 10489 1
+ 10475 9163
+ 10485 10491
* 5 9144
+ 10493 9141
+ 10488 10494
= 10495 1
+ 10476 10491
+ 51 10497
+ 9139 10494
+ 51 10499
= 10500 216
+ 10493 1
+ 9139 10502
+ 9139 1
+ 10493 10504
= 10503 10505
+ 9164 8
+ 9164 1
+ 5 10508
= 10507 10509
all 10510
spec 34 10476 1489
spec 10511 10475 10512
spec 10506 9163 10513
refl 10498
law 10515
subst 10501 10497 10478 10514 10516
+ 10488 1
+ 51 10504
= 10518 10519
+ 8664 1
= 10521 10000
all 10522
spec 23 51 1489
spec 10523 10476 10524
spec 10520 10491 10525
subst 10496 10498 10479 10517 10526
* 51 10485
* 9163 10485
+ 10528 10529
* 51 10488
* 9141 10488
+ 10531 10532
= 10533 1
+ 10485 10529
+ 10488 10532
= 10536 10518
= 10532 1
+ 9163 10475
+ 9141 1
+ 1 9141
= 10540 10541
spec 15 9163 1489
spec 10542 10475 10543
* 9163 10476
+ 9461 10545
* 9141 51
* 9141 9139
+ 10547 10548
= 10549 1
+ 9163 10545
+ 9141 10548
= 10552 10540
= 10548 1
* 1 10473
* 5 10555
* 5 9143
* 17 10557
= 10558 1
* 64 10473
spec 9470 10473 9471
* 59 10473
* 69 9143
* 1 9143
= 10563 10564
= 70 10476
spec 66 5 1489
spec 10566 1 10567
refl 10562
law 10569
subst 10565 59 64 10568 10570
= 1 10563
* 148 1
* 112 59
= 10573 10574
all 10575
spec 86 5 1489
spec 10576 1 10577
spec 84 10473 10578
subst 10572 10562 10556 10579 10570
subst 10559 10562 10560 10571 10580
subst 10559 10560 10475 10561 10581
* 17 10476
* 5 10583
* 112 9139
* 17 10585
= 10586 70
= 10585 1
* 10476 17
* 9139 1
* 5 238
= 10590 10591
spec 85 17 9007
spec 10592 17 10593
* 70 17
* 148 112
= 10596 9657
= 238 9657
spec 66 17 1489
spec 10598 1 10599
refl 10595
law 10601
subst 10597 70 10476 10600 10602
= 1 10596
spec 9400 1 9401
spec 10575 17 10605
subst 10604 10595 10583 10606 10602
subst 10588 10595 10589 10603 10607
subst 10588 10589 10555 10594 10608
refl 10584
law 10610
subst 10587 10583 10555 10609 10611
* 17 238
= 9488 10613
spec 10576 17 10577
spec 10614 10476 10615
subst 10554 10584 10556 10612 10616
subst 10554 10556 10475 10582 10617
refl 10551
law 10619
subst 10553 10545 10475 10618 10620
+ 1 10548
= 10549 10622
spec 53 9163 1489
refl 10546
law 10625
subst 10623 9461 9163 10624 10626
subst 10550 10551 10539 10621 10627
* 9141 216
+ 10547 9488
= 10629 10630
* 9166 8
* 9166 5
+ 10633 9394
= 10632 10634
all 10635
spec 74 9163 1489
spec 10636 51 10637
spec 10631 10476 10638
subst 10538 10546 10539 10628 10639
subst 10538 10539 10491 10544 10640
refl 10535
law 10642
subst 10537 10529 10491 10641 10643
+ 1 10532
= 10533 10645
= 10531 1
* 51 51
* 51 10476
+ 10648 10649
* 51 9139
+ 10648 10651
= 10652 1
+ 51 10649
+ 51 10651
= 10655 216
spec 56 10476 1489
refl 10654
law 10658
subst 10656 10649 10476 10657 10659
+ 1 10651
= 10652 10661
spec 56 51 1489
refl 10650
law 10664
subst 10662 10648 51 10663 10665
subst 10653 10654 10485 10660 10666
* 51 216
+ 10648 55
= 10668 10669
spec 9969 51 9970
spec 10670 10476 10671
subst 10647 10650 10485 10667 10672
refl 10530
law 10674
subst 10646 10528 10485 10673 10675
subst 10534 10535 10492 10644 10676
* 10487 1
+ 55 9488
= 10678 10679
spec 8668 9163 8669
spec 10680 10485 10681
subst 10490 10530 10492 10677 10682
subst 10490 10492 10479 10527 10683
* 10484 402
* 10487 10467
= 10686 10678
= 10467 1
+ 10476 51
+ 1 9139
= 10504 10690
spec 15 10476 1489
spec 10691 51 10692
s 10476
+ 9139 51
= 1 10695
= 10695 1
+ 10476 0
s 10698
+ 9139 0
s 10700
= 10701 193
add0 10476
law 10703
refl 10699
law 10705
subst 10702 10698 10476 10704 10706
addS 10476 0
law 10708
subst 10697 10699 10694 10707 10709
refl 10689
law 10711
subst 10696 10689 10694 10710 10712
= 10467 193
refl 402
law 10715
subst 10714 70 10476 10600 10716
subst 10688 10694 10689 10713 10717
subst 10688 10689 10485 10693 10718
refl 10685
law 10720
subst 10687 402 10485 10719 10721
* 1 10467
= 10481 10723
= 10480 1
+ 9163 51
spec 10542 51 10543
s 9163
+ 9141 51
= 1 10729
= 10729 1
+ 9163 0
s 10732
+ 9141 0
s 10734
= 10735 193
add0 9163
law 10737
refl 10733
law 10739
subst 10736 10732 9163 10738 10740
addS 9163 0
law 10742
subst 10731 10733 10728 10741 10743
refl 10726
law 10745
subst 10730 10726 10728 10744 10746
= 10480 193
spec 10598 5 10599
refl 407
law 10750
subst 10748 69 9163 10749 10751
subst 10725 10728 10726 10747 10752
subst 10725 10726 10484 10727 10753
refl 408
law 10755
subst 10724 407 10484 10754 10756
subst 10483 10685 10486 10722 10757
subst 10483 10486 10479 10684 10758
subst 10482 408 10479 10759 10756
+ 10478 51
+ 9139 9141
+ 10493 10762
+ 10763 51
= 10764 1
+ 51 10477
+ 10475 10766
+ 10493 216
+ 51 10502
= 10768 10769
* 17 9169
+ 10771 8
+ 10771 1
+ 5 10773
= 10772 10774
all 10775
spec 34 10475 1489
spec 10776 51 10777
spec 10770 10477 10778
+ 10477 51
+ 10475 10780
+ 10762 51
+ 10493 10782
= 10783 10502
= 10782 1
+ 10476 10484
+ 9139 216
= 10787 10519
spec 10511 51 10512
spec 10788 9163 10789
+ 10476 10726
+ 9139 10729
= 10792 10504
refl 10791
law 10794
subst 10793 10726 10484 10727 10795
+ 10762 1
+ 9139 10540
= 10797 10798
+ 9164 5
+ 10800 1
= 10801 10507
all 10802
spec 23 10476 1489
spec 10803 9163 10804
spec 10799 51 10805
subst 10785 10791 10786 10796 10806
subst 10785 10786 10766 10790 10807
refl 10781
law 10809
subst 10784 10780 10766 10808 10810
+ 10763 1
+ 10493 10797
= 10812 10813
+ 10771 5
+ 10815 1
= 10816 10772
all 10817
spec 23 10475 1489
spec 10818 10477 10819
spec 10814 51 10820
subst 10765 10781 10767 10811 10821
subst 10765 10767 10479 10779 10822
s 10478
= 1 10764
+ 10478 0
s 10826
+ 10763 0
s 10828
= 10829 193
add0 10478
law 10831
refl 10827
law 10833
subst 10830 10826 10478 10832 10834
addS 10478 0
law 10836
subst 10765 10827 10824 10835 10837
refl 10761
law 10839
subst 10825 10761 10824 10838 10840
= 10471 193
= 10470 1
* 1 9163
+ 10844 5
+ 1 10845
* 17 10846
* 5 9141
+ 10848 17
+ 5 10849
* 112 10850
= 10851 1
* 17 10845
+ 70 10853
* 112 10849
+ 148 10855
= 10856 1
+ 10476 10853
+ 9139 10855
= 10859 10504
= 10855 1
* 17 10844
+ 10862 69
* 112 10848
+ 10864 348
= 10865 1
+ 10475 69
+ 10493 348
= 10868 10502
refl 10867
law 10870
subst 10869 69 9163 10749 10871
+ 1 348
= 10865 10873
= 10864 1
* 17 9163
* 1 10876
* 5 9857
= 10878 59
= 9857 1
* 9163 17
spec 10614 17 10615
* 69 17
= 9863 9657
refl 10883
law 10885
subst 10884 69 9163 10749 10886
= 1 9863
* 348 1
* 112 70
= 10889 10890
spec 9400 5 9401
spec 10891 17 10892
subst 10888 10883 10876 10893 10886
subst 10880 10883 10881 10887 10894
subst 10880 10881 10474 10882 10895
refl 10877
law 10897
subst 10879 10876 10474 10896 10898
* 10476 9163
spec 10592 9163 10593
* 70 9163
* 148 9141
= 10903 9142
refl 10902
law 10905
subst 10904 70 10476 10600 10906
= 1 10903
spec 10575 9163 10605
subst 10908 10902 10862 10909 10906
subst 10875 10902 10900 10907 10910
subst 10875 10900 10877 10901 10911
subst 10875 10877 10475 10899 10912
refl 10863
law 10914
subst 10874 10862 10475 10913 10915
subst 10866 10867 10491 10872 10916
+ 10848 1
* 112 10918
+ 10864 238
= 10919 10920
spec 9367 10844 9368
spec 10921 5 10922
subst 10861 10863 10491 10917 10923
refl 10858
law 10925
subst 10860 10853 10491 10924 10926
+ 1 10855
= 10856 10928
refl 10854
law 10930
subst 10929 70 10476 10600 10931
subst 10857 10858 10497 10927 10932
spec 9367 1 9368
spec 8512 10845 10934
subst 10852 10854 10497 10933 10935
subst 10852 10497 10478 10514 10936
= 10470 238
= 10469 1
+ 10845 1
+ 10849 5
= 10941 1
+ 10844 13
+ 10848 8
+ 5 10918
= 10944 10945
* 17 9166
+ 10947 8
+ 10947 1
+ 5 10949
= 10948 10950
all 10951
spec 34 10844 1489
spec 10952 1 10953
spec 10946 5 10954
+ 10844 8
+ 10848 18
= 10957 10918
refl 10956
law 10959
subst 10958 8 13 8713 10960
+ 10849 1
+ 10848 25
= 10962 10963
+ 10947 5
+ 10965 1
= 10966 10948
all 10967
spec 23 10844 1489
spec 10968 5 10969
spec 10964 1 10970
subst 10942 10956 10943 10961 10971
subst 10942 10943 10846 10955 10972
= 10469 13
= 10468 1
* 5 10485
* 17 10488
= 10977 1
+ 5 10844
spec 7834 10844 7835
* 5 10476
+ 8496 10981
* 17 9139
+ 8499 10983
= 10984 1
+ 5 10981
+ 17 10983
= 10987 25
= 10983 1
* 64 17
spec 9470 17 9471
* 59 17
* 69 112
= 10993 9657
refl 10992
law 10995
subst 10994 59 64 10568 10996
= 1 10993
spec 84 17 10578
subst 10998 10992 10981 10999 10996
subst 10989 10992 10990 10997 11000
subst 10989 10990 10844 10991 11001
refl 10986
law 11003
subst 10988 10981 10844 11002 11004
+ 1 10983
= 10984 11006
refl 10982
law 11008
subst 11007 8496 5 8522 11009
subst 10985 10986 10979 11005 11010
spec 8529 10476 8530
subst 10978 10982 10979 11011 11012
subst 10978 10979 10845 10980 11013
= 10468 70
refl 403
law 11016
subst 11015 402 10485 10719 11017
subst 10975 10976 10845 11014 11018
refl 404
law 11020
subst 10974 403 10845 11019 11021
subst 10939 10940 10846 10973 11022
refl 405
law 11024
subst 10938 404 10846 11023 11025
subst 10843 10847 10478 10937 11026
refl 406
law 11028
subst 10842 405 10478 11027 11029
subst 10472 10824 10761 10841 11030
subst 10472 10761 10479 10823 11031
subst 10472 10479 408 10760 11032
gen 11033
gen 11034
gen 11035
mp 412 10466 11036
intro 11037
* 2395 5
* 2196 1
s 11040
= 11039 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
= 58 364
imp 11049 89
all 11050
spec 6605 193 1489
spec 220 1 1489
mp 220 11052 11053
= 113 127
imp 11055 89
all 11056
imp 11057 89
spec 4948 112 4953
+ 193 5
= 11060 17
spec 421 5 1489
+ 6 17
= 11063 1
+ 51 13
+ 168 5
= 1 11066
= 11066 1
+ 51 17
+ 11069 5
= 11070 1
+ 51 18
= 11072 216
refl 10000
law 11074
subst 11073 8 13 8713 11075
+ 11069 1
+ 51 25
= 11077 11078
spec 10523 5 10524
spec 11079 1 11080
subst 11071 10000 11065 11076 11081
= 11066 13
+ 5 51
spec 7834 51 7835
+ 17 51
= 1 11086
= 11086 1
+ 5 0
s 11089
+ 17 0
s 11091
= 11092 193
add0 5
law 11094
refl 11090
law 11096
subst 11093 11089 5 11095 11097
addS 5 0
law 11099
subst 11088 11090 6 11098 11100
refl 11084
law 11102
subst 11087 11084 6 11101 11103
subst 4292 11084 8664 11085 11104
refl 7
law 11106
subst 11083 6 8664 11105 11107
subst 11068 10521 11065 11082 11108
subst 11067 7 11065 11109 11107
+ 216 5
spec 10523 1 10524
spec 10522 5 11112
= 11063 42
+ 1 51
spec 15 1 1489
spec 14 51 11116
= 1 11084
= 11084 1
+ 1 0
s 11120
= 11090 193
add0 1
law 11123
refl 11121
law 11125
subst 11122 11120 1 11124 11126
addS 1 0
law 11128
subst 11119 11121 193 11127 11129
refl 11115
law 11131
subst 11118 11115 193 11130 11132
subst 984 11115 216 11117 11133
refl 11060
law 11135
subst 11114 193 216 11134 11136
subst 11064 11111 11065 11113 11137
subst 11064 11065 7 11110 11138
subst 11064 7 17 1489 11139
mp 11061 11062 11140
intro 11141
mp 423 11059 11142
mp 11058 11143 1489
mp 1236 11054 11144
* 2326 5
s 10389
= 11146 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
* 2395 1
* 2394 2394
* 2394 11156
s 11157
= 11155 11158
imp 11159 89
all 11160
= 216 2394
imp 11162 89
all 11163
imp 11164 89
spec 346 380 1489
= 216 568
imp 11167 89
all 11168
imp 11169 89
imp 229 11170
imp 8015 11171
spec 236 168 1489
spec 11172 364 11173
mp 4910 11174 8047
mp 6649 11175 1489
mp 11165 11166 11176
* 563 690
s 11178
* 11179 5
s 10374
= 11180 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
* 561 17
* 561 2325
* 11189 11190
+ 11191 5
* 2326 11192
= 11193 11147
imp 11194 89
all 11195
imp 11196 89
* 283 5
* 283 2394
* 11198 11199
+ 11200 1
spec 11186 11201 1489
* 2395 11201
* 2196 11200
s 11204
= 11203 11205
spec 11195 11200 1489
= 11193 1
* 2395 11200
+ 11209 11155
* 2326 11191
+ 11211 11146
= 11212 1
+ 11209 11158
* 2325 2325
* 2325 11215
s 11216
+ 11211 11217
= 11218 1
* 513 11200
s 11220
+ 11209 11221
* 1134 11191
s 11223
+ 11211 11224
= 11225 1
+ 2395 513
* 11227 11200
s 11228
+ 2326 1134
* 11230 11191
s 11231
* 1 11191
s 11233
= 11232 11234
= 1 1650
= 1650 1
+ 283 168
* 11238 512
s 11239
+ 561 283
* 11241 519
s 11242
= 11243 1
+ 2394 513
s 11245
= 1 11230
+ 2326 1
+ 2325 1
s 11249
= 11248 11250
spec 11 2394 1489
spec 11251 513 11252
refl 11227
law 11254
subst 11247 11227 11246 11253 11255
= 11243 193
* 11241 1
+ 571 288
= 11258 11259
+ 563 5
* 11261 1
+ 7289 59
= 11262 11263
all 11264
spec 80 283 1489
spec 11265 168 11266
spec 11260 512 11267
refl 11240
law 11269
subst 11257 11239 11245 11268 11270
subst 11244 11246 11227 11256 11271
* 1 519
s 11273
= 1650 11274
+ 283 17
s 11276
= 1 11241
addS 283 17
law 11279
refl 11238
law 11281
subst 11278 11238 11277 11280 11282
= 563 193
+ 561 112
= 1 11285
refl 11276
law 11287
subst 11286 11276 127 1489 11288
refl 561
law 11290
subst 11284 127 11276 11289 11291
subst 8676 11277 11238 11283 11292
refl 2196
law 11294
subst 11275 561 11238 11293 11295
subst 11237 11240 11227 11272 11296
subst 11236 2196 11227 11297 11295
refl 11229
law 11299
subst 11235 11227 2196 11298 11300
+ 11209 11220
s 11302
+ 11211 11223
s 11304
= 11305 193
= 1 11231
* 11230 1
* 2326 1
* 1134 1
+ 11309 11310
= 11308 11311
+ 11179 5
* 11313 1
* 11179 1
+ 11315 59
= 11314 11316
all 11317
spec 80 2395 1489
spec 11318 513 11319
spec 11312 11200 11320
refl 11228
law 11322
subst 11307 11228 11302 11321 11323
refl 11303
law 11325
subst 11306 11302 11228 11324 11326
addS 11209 11220
law 11328
subst 11226 11303 11229 11327 11329
subst 11226 11229 11205 11301 11330
+ 11211 193
= 11218 11332
= 1 11223
= 11223 1
* 168 11198
* 512 11199
* 11336 11337
* 519 11190
* 1 11339
= 11340 11216
* 283 11189
= 1 11342
= 11342 1
* 168 5
* 283 11345
* 283 17
* 561 11347
= 11348 571
refl 11346
law 11350
subst 11349 11345 512 1489 11351
+ 10848 9139
+ 9163 11353
+ 5 11354
= 1 11348
= 11348 1
+ 5 9163
* 9308 11358
* 8645 9146
= 11360 1
+ 11358 11353
+ 9146 1
+ 17 10540
= 11363 11364
spec 8402 9163 8403
spec 11365 11353 11366
* 51 11358
* 112 11358
+ 11368 11369
* 51 9146
* 127 9146
+ 11371 11372
= 11373 1
+ 11358 11369
+ 9146 11372
= 11376 11363
= 11372 1
+ 9139 10848
+ 1 9164
= 10508 11380
spec 15 9139 1489
spec 11381 10848 11382
* 112 9163
+ 148 11384
* 127 9141
+ 146 11386
= 11387 1
+ 9139 11384
+ 9164 11386
= 11390 10508
= 11386 1
* 5 348
* 17 9134
= 11394 70
refl 11393
law 11396
subst 11395 348 9141 9562 11397
* 9139 17
* 9164 1
* 17 9010
= 11400 11401
spec 10576 112 10577
spec 11402 17 11403
* 148 17
* 146 112
= 11406 9657
refl 11405
law 11408
subst 11407 148 9139 9898 11409
= 1 11406
* 146 1
* 127 70
= 11412 11413
spec 9873 5 9874
spec 11414 17 11415
subst 11411 11405 11384 11416 11409
subst 11392 11405 11399 11410 11417
subst 11392 11399 11393 11404 11418
subst 11392 11393 10848 11398 11419
refl 11389
law 11421
subst 11391 11384 10848 11420 11422
+ 1 11386
= 11387 11424
refl 11385
law 11426
subst 11425 148 9139 9898 11427
subst 11388 11389 11379 11423 11428
* 127 25
+ 146 9010
= 11430 11431
* 364 8
+ 9012 8661
= 11433 11434
all 11435
spec 74 112 1489
spec 11436 5 11437
spec 11432 9163 11438
subst 11378 11385 11379 11429 11439
subst 11378 11379 11353 11383 11440
refl 11375
law 11442
subst 11377 11369 11353 11441 11443
+ 1 11372
= 11373 11445
= 11371 1
* 51 9163
+ 8972 11448
+ 8026 9944
= 11450 1
+ 5 11448
+ 17 9944
= 11453 25
spec 56 9163 1489
refl 11452
law 11456
subst 11454 11448 9163 11455 11457
+ 1 9944
= 11450 11459
refl 11449
law 11461
subst 11460 8972 5 9958 11462
subst 11451 11452 11358 11458 11463
spec 9965 9163 9971
subst 11447 11449 11358 11464 11465
refl 11370
law 11467
subst 11446 11368 11358 11466 11468
subst 11374 11375 11362 11444 11469
spec 10066 11358 10067
subst 11361 11370 11362 11470 11471
subst 11361 11362 11355 11367 11472
* 9308 11345
* 8645 11347
= 11475 10064
= 11347 1
* 11069 5
* 9308 17
= 11479 1
+ 8972 69
+ 8026 348
= 11482 1
+ 5 69
+ 17 348
= 11485 25
refl 11484
law 11487
subst 11486 69 9163 10749 11488
= 11482 10873
refl 11481
law 11491
subst 11490 8972 5 9958 11492
subst 11483 11484 11358 11489 11493
= 10045 10048
spec 8668 17 8669
spec 11495 5 11496
subst 11480 11481 11358 11494 11497
= 11347 10476
spec 6329 51 6330
= 1 9516
= 9516 1
= 9521 193
add0 17
law 11504
refl 11092
law 11506
subst 11503 11091 17 11505 11507
addS 17 0
law 11509
subst 11502 11092 168 11508 11510
refl 11086
law 11512
subst 11501 11086 168 11511 11513
subst 4325 11086 11069 11500 11514
refl 11345
law 11516
subst 11499 168 11069 11515 11517
subst 11477 11478 11358 11498 11518
refl 11474
law 11520
subst 11476 11345 11358 11519 11521
* 1 11347
= 11348 11523
subst 11524 283 9308 9534 11351
subst 11357 11474 11359 11522 11525
subst 11357 11359 11355 11473 11526
subst 11356 11346 11355 11527 11351
+ 5 9139
* 11069 11529
+ 17 9164
* 9308 11531
= 11532 1
+ 9163 10848
+ 11529 11534
+ 9141 10947
+ 11531 11536
= 11537 1
+ 9139 11534
+ 5 11539
+ 9164 11536
+ 17 11541
= 11542 25
= 11541 1
+ 9163 11379
+ 9164 10947
+ 9141 11546
= 11547 10540
refl 11545
law 11549
subst 11548 11379 11353 11383 11550
+ 9164 10540
+ 9141 10508
= 11552 11553
+ 9279 8
+ 9279 1
+ 5 11556
= 11555 11557
all 11558
spec 34 9139 1489
spec 11559 9163 11560
spec 11554 10848 11561
subst 11544 11545 11354 11551 11562
refl 11540
law 11564
subst 11543 11539 11354 11563 11565
+ 11531 1
+ 17 10508
= 11567 11568
spec 8402 9139 8403
spec 11569 11534 11570
subst 11538 11540 11355 11566 11571
* 51 11529
* 17 11529
+ 11573 11574
* 51 11531
* 112 11531
+ 11576 11577
= 11578 1
+ 11529 11574
+ 11531 11577
= 11581 11567
= 11577 1
+ 69 10983
* 112 9164
+ 348 11585
= 11586 1
+ 9163 10983
+ 9141 11585
= 11589 10540
= 11585 1
* 9163 112
spec 10614 112 10615
* 348 127
= 11594 9002
refl 10993
law 11596
subst 11595 69 9163 10749 11597
= 1 11594
spec 10891 112 10892
subst 11599 10993 10983 11600 11597
subst 11591 10993 11592 11598 11601
subst 11591 11592 10848 11593 11602
refl 11588
law 11604
subst 11590 10983 10848 11603 11605
+ 1 11585
= 11586 11607
refl 11584
law 11609
subst 11608 69 9163 10749 11610
subst 11587 11588 11534 11606 11611
* 112 25
+ 348 238
= 11613 11614
spec 9367 5 9368
spec 11615 9139 11616
subst 11583 11584 11534 11612 11617
refl 11580
law 11619
subst 11582 11574 11534 11618 11620
+ 1 11577
= 11578 11622
= 11576 1
+ 8972 10651
* 51 9164
+ 8026 11626
= 11627 1
+ 5 10651
+ 17 11626
= 11630 25
spec 56 9139 1489
refl 11629
law 11633
subst 11631 10651 9139 11632 11634
+ 1 11626
= 11627 11636
refl 11625
law 11638
subst 11637 8972 5 9958 11639
subst 11628 11629 11529 11635 11640
spec 9965 9139 9971
subst 11624 11625 11529 11641 11642
refl 11575
law 11644
subst 11623 11573 11529 11643 11645
subst 11579 11580 11535 11621 11646
spec 11495 11529 11496
subst 11533 11575 11535 11647 11648
subst 11533 11535 11355 11572 11649
* 11069 11198
* 9308 11189
= 11652 10045
= 11189 1
* 9308 5
* 8645 17
= 11656 1
+ 8972 148
+ 8026 146
= 11659 1
+ 5 148
+ 17 146
= 11662 25
refl 11661
law 11664
subst 11663 148 9139 9898 11665
+ 1 146
= 11659 11667
refl 11658
law 11669
subst 11668 8972 5 9958 11670
subst 11660 11661 11529 11666 11671
spec 10066 5 10067
subst 11657 11658 11529 11672 11673
= 11189 10476
refl 11198
law 11676
subst 11675 283 9308 9534 11677
subst 11654 11655 11529 11674 11678
refl 11651
law 11680
subst 11653 11198 11529 11679 11681
* 1 11189
= 11342 11683
refl 11336
law 11685
subst 11684 168 11069 11515 11686
subst 11344 11651 11530 11682 11687
subst 11344 11530 11355 11650 11688
subst 11344 11355 11346 11528 11689
subst 11344 11346 2394 11352 11690
subst 11343 11336 2394 11691 11686
* 2325 1
= 11693 11216
= 1 11339
= 11339 1
* 512 283
* 11697 2394
* 519 561
* 11699 2325
* 1 2325
= 11700 11701
* 519 1
= 11703 11273
spec 66 512 1489
spec 11704 283 11705
refl 11698
law 11707
subst 11702 11697 2394 11706 11708
= 1 11700
* 11699 1
* 519 571
= 11711 11712
* 690 5
* 11714 1
* 690 59
= 11715 11716
all 11717
spec 86 512 1489
spec 11718 283 11719
spec 11713 2394 11720
subst 11710 11698 11337 11721 11708
subst 11696 11698 11156 11709 11722
refl 11337
law 11724
subst 11695 11337 11156 11723 11725
refl 11157
law 11727
subst 11694 11156 11337 11726 11728
subst 11341 2394 11336 11692 11729
* 11189 1
* 1134 11731
* 11342 11703
= 11732 11733
* 1015 59
* 690 1
* 568 11736
= 11735 11737
all 11738
* 7285 59
* 6043 70
= 11740 11741
all 11742
all 11743
spec 354 168 1489
spec 11744 512 11745
spec 11739 11198 11746
spec 11734 11199 11747
subst 11335 11338 11157 11730 11748
refl 11220
law 11750
subst 11334 11220 11157 11749 11751
refl 11214
law 11753
subst 11333 11157 11220 11752 11754
subst 11219 11222 11205 11331 11755
+ 11211 1
= 11212 11757
refl 11210
law 11759
subst 11758 11155 11158 1489 11760
subst 11213 11214 11205 11756 11761
+ 11191 1
* 2326 11763
+ 11211 11309
= 11764 11765
* 11179 8
+ 11180 11315
= 11767 11768
all 11769
spec 74 2395 1489
spec 11770 11200 11771
spec 11766 1 11772
subst 11208 11210 11205 11762 11773
mp 11206 11207 11774
intro 11775
mp 11197 11202 11776
intro 11777
mp 11188 1489 11778
intro 11779
gen 11780
mp 11161 11177 11781
intro 11782
dne 11783
mp 11154 1489 11784
intro 11785
gen 11786
mp 11051 11145 11787
intro 11788
dne 11789
mp 11048 1489 11790
intro 11791
gen 11792
mp 378 1489 11793
intro 11794
dne 11795
intro 11796
intro 11797
intro 11798
intro 11799
gen 11800
gen 11801
gen 11802
gen 11803
mp 401 11038 11804
intro 11805
* 9134 69
= 11807 1
* 112 83
* 112 69
* 127 11810
= 11811 1
* 112 9469
* 146 148
= 1 11814
spec 11414 70 11415
refl 350
law 11817
subst 11815 350 11813 11816 11818
= 11811 9010
= 11810 1
* 17 148
= 1 11822
= 11822 1
= 11822 70
refl 9469
law 11826
subst 11825 70 10476 10600 11827
subst 11824 10981 10844 11002 11828
subst 11823 9469 10844 11829 11827
* 17 64
= 11384 1
* 1 69
= 11393 59
refl 11833
law 11835
subst 11834 69 9163 10749 11836
* 10476 5
spec 10592 5 10593
* 70 5
= 11405 10476
refl 11840
law 11842
subst 11841 70 10476 10600 11843
= 1 11405
spec 10575 5 10605
subst 11845 11840 11831 11846 11843
subst 11832 11840 11838 11844 11847
subst 11832 11838 11833 11839 11848
subst 11832 11833 10844 11837 11849
= 11810 238
refl 83
law 11852
subst 11851 59 64 10568 11853
subst 11821 11831 10844 11850 11854
subst 11821 10844 9469 11830 11855
refl 11809
law 11857
subst 11820 83 9469 11856 11858
subst 11812 11813 350 11819 11859
spec 9872 59 9875
subst 11808 11809 350 11860 11861
gen 11862
gen 11863
gen 11864
gen 11865
mp 355 11806 11866
intro 11867
mp 229 4902 1489
* 168 1
* 17 10473
s 11871
= 11870 11872
imp 11873 89
all 11874
imp 11875 89
s 59
* 6 11877
= 11878 341
spec 11874 11877 1489
s 64
* 193 11881
* 1 1
* 1 11883
s 11884
= 11882 11885
* 6 5
s 11887
* 4475 11888
= 11889 1
+ 11883 11884
+ 11883 11891
+ 11883 11892
+ 1 11893
+ 1 11894
+ 1 11895
+ 51 11896
+ 51 11897
* 193 193
* 193 11899
s 11900
* 6 6
* 6 11902
s 11903
= 1 11904
= 11904 1
+ 11897 51
+ 339 340
+ 339 11908
+ 339 11909
+ 5 11910
+ 5 11911
+ 5 11912
+ 51 11913
+ 11914 51
= 11915 1
+ 11896 51
+ 51 11917
+ 11913 51
+ 51 11919
= 11920 216
= 11919 1
+ 51 11895
+ 1 11923
spec 10001 11895 10003
+ 11895 51
+ 1 11926
+ 11912 51
+ 5 11928
= 11929 8
= 11928 1
+ 51 11894
+ 1 11932
spec 10001 11894 10003
+ 11894 51
+ 1 11935
+ 11911 51
+ 5 11937
= 11938 8
= 11937 1
+ 51 11893
+ 1 11941
spec 10001 11893 10003
+ 11893 51
+ 1 11944
+ 11910 51
+ 5 11946
= 11947 8
= 11946 1
+ 51 11892
+ 11883 11950
+ 339 216
+ 339 1
+ 51 11953
= 11952 11954
+ 10473 8
+ 10473 1
+ 5 11957
= 11956 11958
all 11959
spec 34 11883 1489
spec 11960 51 11961
spec 11955 11892 11962
+ 11892 51
+ 11883 11964
+ 11909 51
+ 339 11966
= 11967 11953
= 11966 1
+ 51 11891
+ 11883 11970
spec 11955 11891 11962
+ 11891 51
+ 11883 11973
+ 11908 51
+ 339 11975
= 11976 11953
= 11975 1
+ 51 11884
+ 11883 11979
spec 11955 11884 11962
+ 11884 51
+ 11883 11982
+ 340 51
+ 339 11984
= 11985 11953
+ 340 1
+ 1 340
= 11987 11988
spec 15 11884 1489
spec 11989 51 11990
refl 11983
law 11992
subst 11986 11982 11979 11991 11993
+ 11908 1
+ 339 11987
= 11995 11996
+ 10473 5
+ 11998 1
= 11999 11956
all 12000
spec 23 11883 1489
spec 12001 11884 12002
spec 11997 51 12003
subst 11978 11983 11980 11994 12004
subst 11978 11980 11970 11981 12005
refl 11974
law 12007
subst 11977 11973 11970 12006 12008
+ 11909 1
+ 339 11995
= 12010 12011
spec 12001 11891 12002
spec 12012 51 12013
subst 11969 11974 11971 12009 12014
subst 11969 11971 11950 11972 12015
refl 11965
law 12017
subst 11968 11964 11950 12016 12018
+ 11910 1
+ 339 12010
= 12020 12021
spec 12001 11892 12002
spec 12022 51 12023
subst 11949 11965 11951 12019 12024
subst 11949 11951 11941 11963 12025
refl 11945
law 12027
subst 11948 11944 11941 12026 12028
+ 11911 1
+ 5 12020
= 12030 12031
spec 22 11893 8445
spec 12032 51 12033
subst 11940 11945 11942 12029 12034
subst 11940 11942 11932 11943 12035
refl 11936
law 12037
subst 11939 11935 11932 12036 12038
+ 11912 1
+ 5 12030
= 12040 12041
spec 22 11894 8445
spec 12042 51 12043
subst 11931 11936 11933 12039 12044
subst 11931 11933 11923 11934 12045
refl 11927
law 12047
subst 11930 11926 11923 12046 12048
+ 11913 1
+ 5 12040
= 12050 12051
spec 22 11895 8445
spec 12052 51 12053
subst 11922 11927 11924 12049 12054
subst 11922 11924 11897 11925 12055
refl 11918
law 12057
subst 11921 11917 11897 12056 12058
+ 11914 1
+ 51 12050
= 12060 12061
spec 10523 11896 10524
spec 12062 51 12063
subst 11916 11918 11898 12059 12064
s 11897
= 1 11915
+ 11897 0
s 12068
+ 11914 0
s 12070
= 12071 193
add0 11897
law 12073
refl 12069
law 12075
subst 12072 12068 11897 12074 12076
addS 11897 0
law 12078
subst 11916 12069 12066 12077 12079
refl 11907
law 12081
subst 12067 11907 12066 12080 12082
= 11904 193
= 11903 1
+ 1 11883
+ 1 12086
+ 51 12087
* 216 12088
+ 5 339
+ 5 12090
+ 51 12091
* 8664 12092
= 12093 1
+ 1 11892
+ 12088 12095
+ 5 11909
+ 12092 12097
= 12098 1
+ 12087 12095
+ 51 12100
+ 12091 12097
+ 51 12102
= 12103 216
= 12102 1
+ 12086 12095
+ 1 12106
+ 12090 12097
+ 5 12108
= 12109 8
= 12108 1
+ 11883 12095
+ 1 12112
+ 339 12097
+ 5 12114
= 12115 8
+ 339 8
+ 5 11953
= 12117 12118
spec 11960 1 11961
spec 12119 11892 12120
refl 12113
law 12122
subst 12116 12112 11894 12121 12123
+ 12090 1
= 12125 12118
spec 22 11883 8445
spec 12126 12095 12127
subst 12111 12113 11895 12124 12128
refl 12107
law 12130
subst 12110 12106 11895 12129 12131
+ 12091 1
+ 5 12125
= 12133 12134
spec 22 12086 8445
spec 12135 12095 12136
subst 12105 12107 11896 12132 12137
refl 12101
law 12139
subst 12104 12100 11896 12138 12140
+ 12092 1
+ 51 12133
= 12142 12143
spec 10523 12087 10524
spec 12144 12095 12145
subst 12099 12101 11897 12141 12146
* 51 12088
* 1 12088
+ 12148 12149
* 51 12092
* 5 12092
+ 12151 12152
= 12153 1
+ 12088 12149
+ 12092 12152
= 12156 12142
= 12152 1
* 1 12087
+ 52 12159
* 5 12091
+ 8496 12161
= 12162 1
+ 1 12159
+ 5 12161
= 12165 8
= 12161 1
* 1 12086
+ 11883 12168
* 5 12090
+ 339 12170
= 12171 11953
* 5 8
+ 339 59
= 12173 12174
spec 73 1 8550
spec 12175 11883 12176
refl 12169
law 12178
subst 12172 12168 11891 12177 12179
spec 12175 12086 12176
subst 12167 12169 11892 12180 12181
refl 12164
law 12183
subst 12166 12159 11892 12182 12184
+ 1 12161
= 12162 12186
refl 12160
law 12188
subst 12187 52 1 8558 12189
subst 12163 12164 12095 12185 12190
spec 8565 12087 8566
subst 12158 12160 12095 12191 12192
refl 12155
law 12194
subst 12157 12149 12095 12193 12195
+ 1 12152
= 12153 12197
= 12151 1
* 51 12087
+ 10648 12200
* 51 12091
+ 10648 12202
= 12203 1
+ 51 12200
+ 51 12202
= 12206 216
= 12202 1
* 51 12086
+ 55 12209
* 51 12090
+ 8972 12211
= 12212 1
+ 1 12209
+ 5 12211
= 12215 8
= 12211 1
* 51 11883
+ 55 12218
* 51 339
+ 8972 12220
= 12221 1
+ 1 12218
+ 5 12220
= 12224 8
spec 56 11883 1489
refl 12223
law 12227
subst 12225 12218 11883 12226 12228
+ 1 12220
= 12221 12230
refl 12219
law 12232
subst 12231 55 1 9069 12233
subst 12222 12223 12086 12229 12234
spec 9969 1 9970
spec 9968 11883 12236
subst 12217 12219 12086 12235 12237
refl 12214
law 12239
subst 12216 12209 12086 12238 12240
+ 1 12211
= 12212 12242
refl 12210
law 12244
subst 12243 55 1 9069 12245
subst 12213 12214 12087 12241 12246
spec 9968 12086 12236
subst 12208 12210 12087 12247 12248
refl 12205
law 12250
subst 12207 12200 12087 12249 12251
+ 1 12202
= 12203 12253
refl 12201
law 12255
subst 12254 10648 51 10663 12256
subst 12204 12205 12088 12252 12257
spec 10670 12087 10671
subst 12199 12201 12088 12258 12259
refl 12150
law 12261
subst 12198 12148 12088 12260 12262
subst 12154 12155 12096 12196 12263
spec 8668 1 8669
spec 8667 12088 12265
subst 12094 12150 12096 12264 12266
subst 12094 12096 11897 12147 12267
* 216 11899
* 8664 11902
= 12270 8665
= 11902 1
* 216 216
* 8664 8664
= 12274 1
+ 216 12086
spec 10522 12086 11112
* 1 216
+ 10668 12278
* 51 8664
* 5 8664
+ 12280 12281
= 12282 1
+ 216 12278
+ 8664 12281
= 12285 10521
= 12281 1
+ 52 11883
+ 8496 339
+ 1 339
= 12289 12290
refl 12288
law 12292
subst 12291 52 1 8558 12293
spec 8565 1 8566
subst 12287 12288 12086 12294 12295
refl 12284
law 12297
subst 12286 12278 12086 12296 12298
+ 1 12281
= 12282 12300
= 12280 1
+ 10648 8972
= 12303 1
+ 51 55
+ 51 8972
= 12306 216
refl 12305
law 12308
subst 12307 55 1 9069 12309
+ 1 8972
= 12303 12311
refl 10669
law 12313
subst 12312 10648 51 10663 12314
subst 12304 12305 216 12310 12315
spec 10670 1 10671
subst 12302 10669 216 12316 12317
refl 12279
law 12319
subst 12301 10668 216 12318 12320
subst 12283 12284 12276 12299 12321
spec 8667 216 12265
subst 12275 12279 12276 12322 12323
subst 12275 12276 12088 12277 12324
* 216 193
* 8664 6
= 12327 8665
refl 12326
law 12329
subst 12328 193 216 11134 12330
* 1 6
= 11902 12332
refl 11899
law 12334
subst 12333 193 216 11134 12335
subst 12272 12326 12273 12331 12336
subst 12272 12273 12088 12325 12337
refl 12269
law 12339
subst 12271 11899 12088 12338 12340
* 1 11902
= 11903 12342
refl 11900
law 12344
subst 12343 193 216 11134 12345
subst 12085 12269 12089 12341 12346
subst 12085 12089 11897 12268 12347
refl 11901
law 12349
subst 12084 11900 11897 12348 12350
subst 11906 12066 11907 12083 12351
subst 11906 11907 11898 12065 12352
subst 11905 11901 11898 12353 12350
+ 51 216
+ 51 12086
* 12355 12356
+ 51 8664
+ 51 12090
* 12358 12359
= 12360 1
+ 1 12095
+ 51 12362
+ 12356 12363
+ 5 12097
+ 51 12365
+ 12359 12366
= 12367 1
+ 12086 12363
+ 51 12369
+ 12090 12366
+ 51 12371
= 12372 216
= 12371 1
+ 11883 12363
+ 1 12375
+ 339 12366
+ 5 12377
= 12378 8
= 12377 1
+ 11883 12362
+ 51 12381
+ 339 12365
+ 51 12383
= 12384 216
= 12383 1
spec 12119 12095 12120
subst 12386 12113 11895 12124 12387
refl 12382
law 12389
subst 12385 12381 11895 12388 12390
spec 11955 12362 11962
subst 12380 12382 11923 12391 12392
refl 12376
law 12394
subst 12379 12375 11923 12393 12395
spec 12126 12363 12127
subst 12374 12376 11924 12396 12397
subst 12374 11924 11897 11925 12398
refl 12370
law 12400
subst 12373 12369 11897 12399 12401
+ 12359 1
+ 51 12125
= 12403 12404
spec 10523 12086 10524
spec 12405 12363 12406
subst 12368 12370 11898 12402 12407
* 51 12356
* 216 12356
+ 12409 12410
* 51 12359
* 8664 12359
+ 12412 12413
= 12414 1
+ 12356 12410
+ 12359 12413
= 12417 12403
= 12413 1
+ 1 11891
+ 12356 12420
+ 5 11908
+ 12359 12422
= 12423 1
+ 12086 12420
+ 51 12425
+ 12090 12422
+ 51 12427
= 12428 216
= 12427 1
+ 11883 12420
+ 1 12431
+ 339 12422
+ 5 12433
= 12434 8
spec 12119 11891 12120
refl 12432
law 12437
subst 12435 12431 12095 12436 12438
spec 12126 12420 12127
subst 12430 12432 12362 12439 12440
refl 12426
law 12442
subst 12429 12425 12362 12441 12443
spec 12405 12420 12406
subst 12424 12426 12363 12444 12445
* 1 12356
+ 12409 12447
* 5 12359
+ 12412 12449
= 12450 1
+ 12356 12447
+ 12359 12449
= 12453 12403
= 12449 1
+ 52 12168
+ 8496 12170
= 12457 1
+ 1 12168
+ 5 12170
= 12460 8
refl 12459
law 12462
subst 12461 12168 11891 12177 12463
+ 1 12170
= 12457 12465
refl 12456
law 12467
subst 12466 52 1 8558 12468
subst 12458 12459 12420 12464 12469
spec 8565 12086 8566
subst 12455 12456 12420 12470 12471
refl 12452
law 12473
subst 12454 12447 12420 12472 12474
+ 1 12449
= 12450 12476
= 12412 1
+ 10648 12209
+ 10648 12211
= 12480 1
+ 51 12209
+ 51 12211
= 12483 216
refl 12482
law 12485
subst 12484 12209 12086 12238 12486
= 12480 12242
refl 12479
law 12489
subst 12488 10648 51 10663 12490
subst 12481 12482 12356 12487 12491
spec 10670 12086 10671
subst 12478 12479 12356 12492 12493
refl 12448
law 12495
subst 12477 12409 12356 12494 12496
subst 12451 12452 12421 12475 12497
spec 8667 12356 12265
subst 12419 12448 12421 12498 12499
subst 12419 12421 12363 12446 12500
refl 12416
law 12502
subst 12418 12410 12363 12501 12503
+ 1 12413
= 12414 12505
refl 12411
law 12507
subst 12506 12409 12356 12494 12508
subst 12415 12416 12364 12504 12509
* 12358 1
+ 55 8665
= 12511 12512
spec 8668 216 8669
spec 12513 12356 12514
subst 12361 12411 12364 12510 12515
subst 12361 12364 11898 12408 12516
* 193 1
s 12518
* 12355 12519
* 12358 11888
= 12521 12511
= 11888 1
+ 12086 51
+ 12090 51
= 12525 1
+ 51 11883
+ 1 12527
spec 10001 11883 10003
+ 11883 51
+ 1 12530
+ 339 51
+ 5 12532
= 12533 8
= 11953 12290
spec 15 11883 1489
spec 12535 51 12536
refl 12531
law 12538
subst 12534 12530 12527 12537 12539
spec 12126 51 12127
subst 12526 12531 12528 12540 12541
subst 12526 12528 12356 12529 12542
s 12086
= 1 12525
+ 12086 0
s 12546
+ 12090 0
s 12548
= 12549 193
add0 12086
law 12551
refl 12547
law 12553
subst 12550 12546 12086 12552 12554
addS 12086 0
law 12556
subst 12526 12547 12544 12555 12557
refl 12524
law 12559
subst 12545 12524 12544 12558 12560
= 11888 193
= 11887 1
* 216 1
* 8664 5
= 12565 1
+ 55 11883
+ 8972 339
= 12568 12290
refl 12567
law 12570
subst 12569 55 1 9069 12571
spec 8667 1 12265
subst 12566 12567 12086 12572 12573
= 11887 64
refl 12518
law 12576
subst 12575 193 216 11134 12577
subst 12563 12564 12086 12574 12578
refl 12519
law 12580
subst 12562 12518 12086 12579 12581
subst 12523 12544 12524 12561 12582
subst 12523 12524 12356 12543 12583
refl 12520
law 12585
subst 12522 12519 12356 12584 12586
* 1 11888
= 11889 12588
s 193
= 4475 1
+ 216 51
+ 8664 51
= 12593 1
+ 51 11115
+ 51 11084
= 12596 216
refl 12595
law 12598
subst 12597 11115 216 11117 12599
spec 10522 51 11112
subst 12594 12595 12355 12600 12601
s 216
= 1 12593
+ 216 0
s 12605
+ 8664 0
s 12607
= 12608 193
add0 216
law 12610
refl 12606
law 12612
subst 12609 12605 216 12611 12613
addS 216 0
law 12615
subst 12594 12606 12603 12614 12616
refl 12592
law 12618
subst 12604 12592 12603 12617 12619
= 4475 193
refl 12590
law 12622
subst 12621 193 216 11134 12623
subst 12591 12603 12592 12620 12624
subst 12591 12592 12355 12602 12625
* 12590 12519
refl 12627
law 12628
subst 12589 12590 12355 12626 12629
subst 11890 12520 12357 12587 12630
subst 11890 12357 11898 12517 12631
subst 11890 11898 11901 12354 12632
subst 11886 193 5 4941 12633
mp 11879 11880 12634
intro 12635
mp 11876 1489 12636
intro 12637
gen 12638
mp 196 11869 12639
intro 12640
dne 12641
intro 12642
gen 12643
mp 347 11868 12644
intro 12645
spec 198 1 1489
= 0 1
imp 12648 89
imp 229 12649
spec 189 0 1489
spec 12650 1 12651
mp 229 12652 1489
subst 884 1 0 1489 4460
mp 12648 12653 12654
intro 12655
mp 192 12647 12656
intro 12657
gen 12658
mp 338 12646 12659
intro 12660
imp 316 89
all 12662
= 7090 17
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 616 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
* 193 5
spec 300 12674 1489
spec 12673 17 12675
imp 624 89
all 12677
imp 12678 89
spec 12677 1 1489
imp 7097 624
* 381 1
+ 12682 5
= 12683 512
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 2293 12688
imp 12689 89
imp 12690 2302
all 12691
= 309 519
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 307 12697
imp 12698 89
= 519 318
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 307 12704
imp 12705 89
imp 12699 12706
all 12707
all 12708
spec 329 112 1489
spec 12709 17 12710
spec 12692 5 12711
spec 12681 1 12712
mp 316 12713 1489
mp 325 12680 12714
intro 12715
mp 12679 1489 12716
intro 12717
gen 12718
mp 12663 12676 12719
intro 12720
dne 12721
gen 12722
gen 12723
gen 12724
mp 336 12661 12725
intro 12726
mp 315 1489 7228
intro 12728
dne 12729
mp 307 1489 12730
mp 313 1489 1489
intro 12732
intro 12733
mp 315 1489 12734
intro 12735
dne 12736
spec 464 1 1489
= 1 7241
subst 12739 309 127 1489 7251
subst 5697 309 318 7252 12740
mp 319 12738 12741
intro 12742
mp 466 1489 12743
intro 12744
gen 12745
mp 312 12737 12746
intro 12747
dne 12748
mp 322 12731 12749
intro 12750
intro 12751
gen 12752
gen 12753
gen 12754
gen 12755
mp 330 12727 12756
intro 12757
= 289 168
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 287 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 299 12768
all 12769
+ 11870 5
= 12771 0
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
imp 4818 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
ind 299
+ 58 0
= 12783 0
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 220 12788
imp 12789 89
spec 12779 0 1489
mp 220 1489 11053
* 193 0
+ 12793 0
= 12794 0
spec 12785 0 1489
* 6 0
+ 12797 0
= 12798 1
mul0 193
law 12800
add0 12793
law 12802
subst 12799 12793 0 12801 12803
mp 12795 12796 12804
intro 12805
mp 12787 12792 12806
intro 12807
mp 12790 12791 12808
intro 12809
mp 12781 12782 12810
+ 571 5
= 12812 283
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 5277 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
mp 293 1489 1489
intro 12823
intro 12824
mp 295 1489 12825
intro 12826
dne 12827
+ 7289 5
= 12829 561
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 1072 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
= 6 283
imp 12840 89
= 4470 561
imp 12842 89
all 12843
imp 12844 89
+ 571 168
= 12846 283
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 12845 12851
imp 12852 89
spec 12837 6 1489
imp 4292 89
imp 12855 4509
imp 927 12856
spec 210 6 1489
spec 12857 283 12858
mp 6516 12859 1489
mp 12841 12860 1489
mp 12845 1489 12861
+ 288 6
= 12863 168
spec 12848 1 1489
+ 568 168
= 12866 1
s 289
s 7273
= 12869 193
refl 12868
law 12871
subst 12870 289 17 1489 12872
addS 288 5
law 12874
subst 12867 12868 168 12873 12875
mp 12864 12865 12876
intro 12877
mp 12850 12862 12878
intro 12879
mp 12853 12854 12880
intro 12881
mp 12839 1489 12882
intro 12883
+ 571 0
= 12885 283
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 8015 12890
imp 12891 89
spec 12837 0 1489
spec 220 112 1489
mp 8015 1489 12894
* 283 193
+ 12896 0
= 12897 168
spec 12887 193 1489
+ 7707 0
= 12900 1
+ 288 283
= 7551 1
+ 64 1
+ 64 168
= 12904 12905
subst 785 6 283 1489 4539
refl 283
law 12908
subst 2733 283 6 12907 12909
+ 58 6
refl 12911
law 12912
subst 12906 6 283 12910 12913
subst 12903 12863 168 12876 12914
mulS 283 1
law 12916
add0 12896
law 12918
subst 12901 12896 12902 12917 12919
subst 12901 12902 168 12915 12920
mp 12898 12899 12921
intro 12922
mp 12889 12895 12923
intro 12924
mp 12892 12893 12925
intro 12926
mp 12839 1489 12927
intro 12928
mp 12841 12884 12929
intro 12930
dne 12931
mp 12839 1489 12932
intro 12933
gen 12934
mp 292 12828 12935
intro 12936
dne 12937
intro 12938
mp 295 1489 7440
intro 12940
dne 12941
mp 287 12939 12942
mp 12822 1489 12943
intro 12944
gen 12945
mp 298 1489 12946
intro 12947
dne 12948
intro 12949
gen 12950
mp 12770 12811 12951
gen 12952
mp 301 12758 12953
intro 12954
= 8 283
imp 12956 89
all 12957
imp 12958 89
imp 12959 268
imp 229 12960
all 12961
imp 12962 272
imp 12963 89
imp 12964 89
imp 229 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 280 12970
all 12971
= 8 0
imp 12973 89
all 12974
imp 12975 89
imp 12976 268
imp 229 12977
all 12978
imp 12979 200
imp 12980 89
imp 12981 89
imp 229 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
ind 280
= 59 168
imp 12989 89
all 12990
imp 12991 89
imp 12976 12992
imp 229 12993
all 12994
imp 102 89
imp 12995 12996
imp 12997 89
imp 12998 89
imp 220 12999
imp 13000 89
spec 12985 193 1489
= 216 0
imp 13003 89
all 13004
imp 13005 89
spec 181 0 1489
spec 4915 1 4916
spec 4914 0 13008
mp 229 13009 1489
mp 12976 13010 1489
mp 13006 13007 13011
intro 13012
dne 13013
intro 13014
intro 13015
gen 13016
mp 12995 1489 13017
mp 102 13018 4853
intro 13019
mp 12998 12792 13020
intro 13021
mp 13001 13002 13022
intro 13023
mp 12987 12988 13024
= 8 561
imp 13026 89
all 13027
imp 13028 89
imp 13029 268
imp 229 13030
all 13031
imp 635 89
imp 13032 13033
imp 13034 89
imp 13035 89
imp 229 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
* 5 168
= 216 13042
imp 13043 89
all 13044
imp 13045 89
* 17 283
= 59 13047
imp 13048 89
all 13049
imp 13050 89
imp 12959 13051
imp 229 13052
all 13053
= 113 13042
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13054 13059
imp 13060 89
imp 13061 89
imp 13046 13062
imp 13063 89
spec 13039 12332 1489
spec 236 1 1489
spec 235 6 13066
mp 229 13067 1489
spec 220 5 1489
mp 4906 13068 13069
mp 13046 1489 13070
imp 785 89
= 70 112
imp 13073 89
all 13074
imp 13075 89
= 70 148
imp 13077 89
all 13078
imp 13079 89
imp 13076 13080
spec 249 1 1489
spec 248 5 13082
spec 13081 168 13083
imp 363 416
imp 229 13085
spec 13086 1 1489
mp 229 13087 1489
spec 251 17 10357
spec 209 168 7808
mp 12959 13090 1489
mp 13072 13091 1489
mp 287 13089 13092
mp 264 13088 13093
mp 268 13084 13094
mp 13051 1489 13095
intro 13096
= 64 13042
spec 13049 5 1489
= 10476 13047
subst 884 1 168 1489 4460
* 1 283
= 288 13102
spec 66 168 1489
spec 13103 5 13104
subst 13100 168 1 13101 13105
mp 13098 13099 13106
intro 13107
mp 13051 1489 13108
intro 13109
mp 13072 13097 13110
intro 13111
dne 13112
intro 13113
intro 13114
gen 13115
mp 13054 1489 13116
= 8 13042
imp 13118 89
all 13119
imp 13120 89
spec 4619 1 4620
spec 7962 12332 13122
mp 121 13123 1489
spec 259 1 1489
spec 258 6 13125
mp 4906 13126 13069
mp 13121 13124 13127
mp 13058 13117 13128
intro 13129
mp 13061 13071 13130
intro 13131
mp 13064 13065 13132
intro 13133
intro 13134
mp 121 1489 1489
intro 13136
intro 13137
mp 273 1489 13138
intro 13139
dne 13140
mp 121 13135 13141
intro 13142
mp 271 1489 1489
intro 13144
intro 13145
mp 273 1489 13146
intro 13147
dne 13148
mp 271 13143 13149
intro 13150
mp 274 1489 1489
intro 13152
intro 13153
mp 276 1489 13154
intro 13155
dne 13156
mp 274 13151 13157
intro 13158
mp 276 1489 6477
intro 13160
dne 13161
mp 229 13159 13162
intro 13163
mp 277 13164 1489
mp 13041 1489 13165
intro 13166
gen 13167
mp 279 1489 13168
intro 13169
dne 13170
intro 13171
gen 13172
mp 12972 13025 13173
gen 13174
mp 282 12955 13175
intro 13176
+ 8499 1
= 13178 69
imp 13179 89
all 13180
imp 13181 89
= 25 8499
imp 13183 89
all 13184
imp 13185 89
= 113 9353
imp 13187 89
all 13188
imp 13189 89
+ 9353 1
= 13191 5
imp 13192 89
all 13193
imp 13194 89
imp 13195 121
imp 13190 13196
spec 7963 8496 7964
spec 13197 59 13198
= 5 8496
spec 7815 8496 7816
= 1 8499
refl 8496
law 13203
subst 13202 8496 5 8522 13204
mp 13200 13201 13205
mp 13186 13199 13206
= 13191 148
imp 13208 89
all 13209
imp 13210 89
imp 229 13211
imp 10175 13212
= 147 9364
imp 13214 89
all 13215
imp 13216 89
imp 108 13217
imp 8011 13218
all 13219
* 364 17
+ 13221 1
= 13222 148
imp 13223 89
all 13224
imp 13225 89
imp 108 13226
imp 1052 13227
all 13228
all 13229
spec 157 5 1489
spec 13230 5 13231
spec 13220 51 13232
spec 13213 1 13233
mp 6508 13234 6510
mp 229 13235 1489
mp 13182 13207 13236
intro 13237
gen 13238
gen 13239
mp 260 13177 13240
intro 13241
+ 11086 1
= 13243 11084
imp 13244 89
all 13245
imp 13246 89
= 9231 18
imp 13248 89
all 13249
imp 13250 89
imp 13251 1004
all 13252
spec 166 5 1489
spec 13253 1 13254
spec 164 51 13255
= 169 11084
imp 13257 89
all 13258
imp 13259 89
= 13243 168
imp 13261 89
all 13262
imp 13263 89
+ 9516 1
= 13265 283
imp 13266 89
all 13267
imp 13268 89
= 13265 5
imp 13270 89
all 13271
imp 13272 89
imp 927 13273
imp 13269 13274
+ 8677 1
= 13276 17
imp 13277 89
all 13278
imp 13279 89
= 13276 5
imp 13281 89
all 13282
imp 13283 89
imp 108 13284
imp 13280 13285
all 13286
spec 125 11084 1489
spec 13287 6 13288
spec 13275 11115 13289
= 11084 6
imp 11088 13273
spec 110 11084 1489
spec 13292 6 13293
subst 785 6 8664 11105 4539
subst 11088 8664 6 13295 11085
mp 13291 13294 13296
mp 13264 13290 13297
= 7 11084
imp 13299 89
all 13300
imp 13301 89
imp 186 927
imp 4451 13303
spec 4518 193 4519
spec 13304 11115 13305
mp 173 13306 1489
= 193 11115
imp 984 186
spec 110 193 1489
spec 13309 11115 13310
subst 11118 11115 216 11117 11132
subst 984 216 11115 13312 11134
mp 13308 13311 13313
mp 13302 13307 13314
mp 13260 13298 13315
mp 13247 13256 13316
intro 13317
gen 13318
gen 13319
mp 253 13242 13320
intro 13321
= 9010 348
imp 13323 89
all 13324
imp 13325 89
* 112 64
= 13327 69
spec 13324 64 1489
* 127 9163
= 13330 1
* 238 5
* 9364 17
= 13333 10476
refl 13332
law 13335
subst 13334 238 17 1489 13336
= 1 13333
spec 9873 1 9874
spec 9399 5 13339
subst 13338 13332 13327 13340 13336
subst 13331 13332 69 13337 13341
mp 13328 13329 13342
intro 13343
mp 13326 1489 13344
intro 13345
gen 13346
mp 241 1489 13347
intro 13348
dne 13349
intro 13350
gen 13351
gen 13352
gen 13353
mp 250 13322 13354
intro 13355
+ 10648 1
= 13357 69
imp 13358 89
all 13359
imp 13360 89
= 216 10648
imp 13362 89
all 13363
imp 13364 89
= 13357 5
imp 13366 89
all 13367
imp 13368 89
imp 13369 229
imp 13365 13370
spec 4915 10648 4916
spec 13371 59 13372
= 51 10648
= 51 1
imp 13375 229
spec 110 51 1489
spec 13376 10648 13377
= 1 10648
refl 10648
law 13380
subst 13379 10648 51 10663 13381
mp 13374 13378 13382
mp 13365 13373 13383
= 13357 148
imp 13385 89
all 13386
imp 13387 89
imp 229 13388
imp 493 13389
= 8027 9364
imp 13391 89
all 13392
imp 13393 89
imp 108 13394
imp 359 13395
all 13396
spec 8042 5 8043
spec 13397 51 13398
spec 13390 1 13399
mp 225 13400 1489
mp 229 13401 1489
mp 13361 13384 13402
intro 13403
intro 13404
gen 13405
gen 13406
mp 237 13356 13407
intro 13408
spec 4923 1 4924
mp 97 13410 10139
gen 13411
mp 221 13409 13412
intro 13413
spec 4518 1 4519
spec 4950 5 13415
mp 108 4987 1489
mp 187 13417 1489
mp 186 13416 13418
mp 204 13419 1489
mp 4600 4601 13420
intro 13421
dne 13422
intro 13423
intro 13424
gen 13425
gen 13426
mp 215 13414 13427
intro 13428
mp 192 12647 1489
spec 955 1 1489
+ 561 5
= 13432 1
= 1 133
refl 135
law 13435
subst 13434 135 17 1489 13436
subst 1595 17 135 13437 8320
= 13432 128
+ 51 6328
+ 112 193
+ 127 6
= 1 13442
= 13442 1
+ 112 216
+ 127 8664
= 13446 1
+ 51 113
+ 51 6142
= 13449 216
spec 8902 1 8903
refl 13448
law 13452
subst 13450 113 6328 13451 13453
+ 127 216
+ 51 128
= 13455 13456
spec 8914 51 8915
spec 13457 1 13458
subst 13447 13448 13440 13454 13459
= 13442 128
refl 13441
law 13462
subst 13461 193 216 11134 13463
subst 13444 13445 13440 13460 13464
subst 13443 13441 13440 13465 13463
+ 9308 1
+ 8645 5
= 13468 1
+ 8645 1
= 13470 13456
spec 10523 112 10524
spec 13471 1 13472
subst 13469 13448 13440 13454 13473
= 13432 13
refl 665
law 13476
subst 13475 283 9308 9534 13477
subst 13433 13467 13440 13474 13478
subst 13433 13440 13441 13466 13479
subst 13439 193 5 4941 13480
subst 13433 135 17 13438 13481
mp 4576 13431 13482
intro 13483
mp 957 1489 13484
intro 13485
gen 13486
mp 196 13430 13487
intro 13488
dne 13489
mp 4579 1489 13490
intro 13491
= 112 113
= 1 9520
refl 11091
law 13495
subst 13494 11091 17 11505 13496
subst 13493 0 1 12654 13497
subst 4532 25 5 1489 13498
mp 37 1489 13499
intro 13500
dne 13501
mp 4579 1489 13502
intro 13503
mp 192 13492 13504
intro 13505
dne 13506
mp 4579 1489 13507
intro 13508
gen 13509
mp 107 1489 13510
intro 13511
dne 13512
intro 13513
intro 13514
gen 13515
gen 13516
mp 211 13429 13517
intro 13518
= 8 168
imp 13520 89
all 13521
imp 13522 89
imp 880 13523
all 13524
imp 206 13525
all 13526
imp 97 89
imp 13528 12976
all 13529
ind 206
mp 97 1489 10139
intro 13532
dne 13533
intro 13534
gen 13535
mp 13530 13531 13536
= 25 283
imp 13538 89
all 13539
imp 13540 89
spec 175 1 1489
spec 174 17 13542
imp 13033 363
spec 13544 1 1489
spec 4553 1 4554
mp 121 13546 1489
subst 1804 193 5 4941 13547
mp 4579 1489 13548
intro 13549
mp 272 13545 13550
mp 264 13543 13551
subst 13029 193 5 4941 13552
mp 13541 1489 13553
intro 13554
gen 13555
mp 196 13430 13556
intro 13557
dne 13558
mp 13523 1489 13559
intro 13560
spec 97 6 1489
subst 12959 0 1 12654 13562
mp 13523 1489 13563
intro 13564
mp 192 13561 13565
intro 13566
dne 13567
intro 13568
gen 13569
intro 13570
gen 13571
mp 13527 13537 13572
mp 207 13519 13573
intro 13574
= 193 0
imp 13576 89
imp 980 89
all 13578
imp 13579 89
imp 13577 13580
imp 198 13581
all 13582
= 0 0
imp 13584 89
= 0 193
imp 13586 89
all 13587
imp 13588 89
imp 13585 13589
ind 198
refl 0
law 13592
mp 13584 1489 13593
intro 13594
dne 13595
intro 13596
mp 13590 13591 13597
spec 13578 1 1489
mp 4942 13599 4963
intro 13600
intro 13601
intro 13602
gen 13603
mp 13583 13598 13604
mp 199 13575 13605
intro 13606
mp 186 13416 1489
spec 110 1 1489
spec 109 5 13609
mp 884 13610 4992
mp 204 13608 13611
mp 4600 4601 13612
intro 13613
intro 13614
gen 13615
gen 13616
mp 190 13607 13617
intro 13618
nz 1
law 13620
+ 5 193
= 13622 11089
+ 1 6
= 13624 11120
imp 13625 982
+ 1 168
= 13627 13
= 168 5
imp 13628 13629
all 13630
spec 46 193 1489
spec 13631 0 13632
spec 13626 5 13633
+ 17 6
= 13635 1
= 1 11091
refl 11089
law 13638
subst 13637 11089 5 11095 13639
subst 11068 5 11089 13640 1489
+ 17 8664
= 13642 1
+ 17 216
= 13644 11078
spec 8755 51 8756
spec 13645 1 13646
subst 13643 10000 11065 11076 13647
= 13635 25
refl 13622
law 13650
subst 13649 193 216 11134 13651
subst 13636 9999 11065 13648 13652
subst 13636 11065 7 11110 13653
subst 13636 7 11089 13641 13654
mp 13623 13634 13655
mp 13576 13621 13656
mp 89 1489 13657
intro 13658
gen 13659
mp 179 1489 13660
intro 13661
dne 13662
intro 13663
gen 13664
mp 182 13619 13665
intro 13666
spec 4449 1 1489
+ 283 5
= 13669 193
= 1 135
refl 25
law 13672
subst 13671 25 5 1489 13673
subst 778 5 25 13674 4205
= 13669 1
+ 51 42
s 25
s 135
= 1 13679
= 13679 1
+ 42 51
+ 5 112
+ 13683 51
= 13684 1
+ 1 11069
spec 10001 17 10003
+ 1 11086
+ 5 9516
= 13689 8
refl 13688
law 13691
subst 13690 11086 11069 11500 13692
+ 13683 1
= 13694 8753
spec 22 17 8445
spec 13695 51 13696
subst 13685 13688 13686 13693 13697
subst 13685 13686 13677 13687 13698
s 42
= 1 13684
+ 42 0
s 13702
+ 13683 0
s 13704
= 13705 193
add0 42
law 13707
refl 13703
law 13709
subst 13706 13702 42 13708 13710
addS 42 0
law 13712
subst 13685 13703 13700 13711 13713
refl 13682
law 13715
subst 13701 13682 13700 13714 13716
= 13679 193
spec 6329 1 6330
refl 13678
law 13720
subst 13718 25 42 13719 13721
subst 13681 13700 13682 13717 13722
subst 13681 13682 13677 13699 13723
subst 13680 13678 13677 13724 13721
+ 9308 5
= 13726 1
+ 51 135
= 13728 216
refl 11078
law 13730
subst 13729 25 42 13719 13731
= 13467 13448
spec 10523 17 10524
spec 13733 1 13734
subst 13727 11078 13677 13732 13735
= 13669 13
refl 169
law 13738
subst 13737 168 11069 11515 13739
subst 13676 11077 13677 13736 13740
subst 13676 13677 13678 13725 13741
subst 13670 25 5 13675 13742
mp 170 13668 13743
intro 13744
mp 4451 1489 13745
intro 13746
gen 13747
mp 107 1489 13748
intro 13749
dne 13750
intro 13751
gen 13752
gen 13753
mp 176 13667 13754
intro 13755
spec 130 1 1489
+ 113 5
= 13758 18
= 9231 113
= 6142 112
imp 13760 13761
= 6013 8
= 6012 5
imp 13763 13764
all 13765
spec 40 113 1489
spec 13766 17 13767
spec 13762 5 13768
+ 6142 17
= 13770 1
+ 1 13683
+ 133 5
= 1 13773
= 13773 1
+ 17 127
+ 13776 5
= 13777 1
+ 5 6328
spec 32 112 8771
+ 17 6142
= 13781 25
refl 8753
law 13783
subst 13782 113 6328 13451 13784
+ 13776 1
+ 17 128
= 13786 13787
spec 8402 112 8403
spec 13788 1 13789
subst 13778 8753 13779 13785 13790
subst 13778 13779 13772 13780 13791
= 13773 13
spec 8902 5 8903
refl 159
law 13795
subst 13793 135 13683 13794 13796
subst 13775 13694 13772 13792 13797
subst 13774 159 13772 13798 13796
+ 6328 5
+ 5 127
+ 13801 17
= 13802 1
+ 1 135
+ 5 133
= 13805 8
refl 13804
law 13807
subst 13806 135 13683 13794 13808
+ 13801 1
= 13810 8923
spec 22 112 8445
spec 13811 5 13812
subst 13803 13804 13772 13809 13813
= 13770 42
refl 13758
law 13816
subst 13815 113 6328 13451 13817
subst 13771 13800 13772 13814 13818
subst 13771 13772 159 13799 13819
subst 13771 159 18 1489 13820
mp 13759 13769 13821
mp 114 13757 13822
intro 13823
mp 132 1489 13824
intro 13825
gen 13826
mp 162 1489 13827
intro 13828
dne 13829
intro 13830
gen 13831
gen 13832
gen 13833
mp 167 13756 13834
intro 13835
* 364 112
+ 13837 1
= 13838 146
imp 13839 89
all 13840
imp 13841 89
* 512 127
+ 13843 1
= 13844 13837
imp 13845 89
all 13846
imp 13847 89
+ 9139 9010
+ 13837 13849
= 13850 146
spec 13846 13849 1489
+ 9164 64
+ 13843 13853
= 13854 9657
= 1 8284
refl 475
law 13857
subst 13856 475 127 1489 13858
subst 1629 127 475 13859 7244
* 8284 5
+ 9164 13861
+ 13843 13862
* 8284 1
= 13863 13864
= 1 6142
refl 113
law 13867
subst 13866 113 17 1489 13868
subst 1595 17 113 13869 8320
= 13863 1
+ 9139 9279
+ 8326 13872
+ 64 13873
* 475 113
* 8284 6142
= 1 13876
= 13876 1
+ 5 364
* 13879 6328
+ 17 512
* 13881 13801
= 13882 1
+ 64 9139
+ 8326 9279
+ 13884 13885
+ 9163 9164
* 127 512
+ 8345 13888
+ 13887 13889
= 13890 1
+ 9139 13885
+ 64 13892
+ 9164 13889
+ 9163 13894
= 13895 9182
+ 9164 8372
+ 8345 10508
= 13897 13898
spec 11559 8326 11560
spec 13899 9279 13900
refl 13893
law 13902
subst 13896 13892 13873 13901 13903
+ 13887 1
+ 9163 10508
= 13905 13906
spec 9299 9139 9300
spec 13907 13885 13908
subst 13891 13893 13874 13904 13909
* 5 6328
* 364 6328
+ 13911 13912
* 17 13801
* 512 13801
+ 13914 13915
= 13916 1
+ 13884 13912
+ 13887 13915
= 13919 13905
= 13915 1
+ 8661 13837
+ 8983 13843
= 13923 1
+ 8326 13837
+ 8345 13843
= 13926 8372
spec 8990 112 8991
refl 13925
law 13929
subst 13927 13837 9279 13928 13930
+ 1 13843
= 13923 13932
refl 13922
law 13934
subst 13933 8661 8326 8992 13935
subst 13924 13925 13885 13931 13936
* 512 8
+ 8983 8989
= 13938 13939
* 519 8
* 519 5
+ 13942 11703
= 13941 13943
all 13944
spec 74 364 1489
spec 13945 1 13946
spec 13940 112 13947
subst 13921 13922 13885 13937 13948
refl 13918
law 13950
subst 13920 13912 13885 13949 13951
+ 1 13915
= 13916 13953
= 13914 1
+ 59 9139
+ 69 9164
= 13957 11380
refl 13956
law 13959
subst 13958 59 64 10568 13960
spec 8513 1 8514
spec 72 112 13962
subst 13955 13956 13884 13961 13963
refl 13913
law 13965
subst 13954 13911 13884 13964 13966
subst 13917 13918 13886 13952 13967
* 13881 1
+ 70 8989
= 13969 13970
* 135 1
+ 238 59
= 13972 13973
all 13974
spec 80 5 1489
spec 13975 364 13976
spec 13971 6328 13977
subst 13883 13913 13886 13968 13978
subst 13883 13886 13874 13910 13979
* 13879 113
* 13881 6142
= 13982 13969
refl 13981
law 13984
subst 13983 113 6328 13451 13985
* 1 6142
= 13876 13987
spec 8607 5 8608
refl 13875
law 13990
subst 13988 475 13879 13989 13991
subst 13878 13981 13880 13986 13992
subst 13878 13880 13874 13980 13993
subst 13877 13875 13874 13994 13991
+ 8326 9139
+ 64 13996
+ 9279 13997
+ 8345 9164
+ 9163 13999
+ 13888 14000
= 14001 1
+ 9279 13996
+ 64 14003
+ 13888 13999
+ 9163 14005
= 14006 9182
= 14005 1
+ 9279 9139
+ 8326 14009
+ 13888 9164
+ 8345 14011
= 14012 8372
+ 13888 1
+ 1 13888
= 14014 14015
spec 15 9279 1489
spec 14016 9139 14017
refl 14010
law 14019
subst 14013 14009 13872 14018 14020
+ 13888 8372
+ 8345 14014
= 14022 14023
* 364 519
+ 14025 8
+ 14025 1
+ 5 14027
= 14026 14028
all 14029
spec 34 9279 1489
spec 14030 8326 14031
spec 14024 9139 14032
subst 14008 14010 13873 14021 14033
refl 14004
law 14035
subst 14007 14003 13873 14034 14036
+ 13888 9182
+ 9163 14014
= 14038 14039
spec 14030 64 14031
spec 14040 13996 14041
subst 14002 14004 13874 14037 14042
* 475 1
+ 9139 14044
+ 9279 14045
+ 13888 13862
= 14047 14014
= 13862 1
+ 64 8326
+ 9139 14050
+ 9163 8345
+ 9164 14052
= 14053 1
+ 9139 8326
+ 64 14055
+ 9164 8345
+ 9163 14057
= 14058 9182
spec 11381 8326 11382
refl 14056
law 14061
subst 14059 14055 13996 14060 14062
+ 9164 9182
= 14064 13906
spec 11559 64 11560
spec 14065 8326 14066
subst 14054 14056 13997 14063 14067
= 13862 10508
= 13861 1
* 13879 1
* 13881 5
= 14072 1
+ 59 8661
+ 69 8983
= 14075 1
+ 64 8661
+ 9163 8983
= 14078 9182
refl 14077
law 14080
subst 14079 8661 8326 8992 14081
= 14075 8996
refl 14074
law 14084
subst 14083 59 64 10568 14085
subst 14076 14077 14050 14082 14086
spec 13971 1 13977
subst 14073 14074 14050 14087 14088
= 13861 64
refl 14044
law 14091
subst 14090 475 13879 13989 14092
subst 14070 14071 14050 14089 14093
refl 14045
law 14095
subst 14069 14044 14050 14094 14096
subst 14049 14051 13997 14068 14097
refl 14046
law 14099
subst 14048 14045 13997 14098 14100
+ 1 13862
= 13863 14102
+ 13837 14045
refl 14104
law 14105
subst 14103 13837 9279 13928 14106
subst 13871 14046 13998 14101 14107
subst 13871 13998 13874 14043 14108
subst 13871 13874 13875 13995 14109
subst 13865 113 17 13870 14110
subst 13855 475 127 13860 14111
mp 13851 13852 14112
intro 14113
mp 13848 1489 14114
intro 14115
gen 14116
mp 116 1489 14117
intro 14118
dne 14119
mp 13842 1489 14120
intro 14121
gen 14122
mp 131 1489 14123
intro 14124
dne 14125
intro 14126
intro 14127
gen 14128
gen 14129
gen 14130
gen 14131
mp 158 13836 14132
intro 14133
+ 364 112
+ 14135 1
= 14136 133
imp 14137 89
all 14138
imp 14139 89
+ 512 127
+ 14141 1
= 14142 14135
imp 14143 89
all 14144
imp 14145 89
+ 14135 8
= 14147 133
spec 14144 8 1489
+ 14141 18
= 14150 6328
+ 8284 1
= 14150 14152
= 14150 1
+ 112 364
+ 5 14155
+ 1 14156
+ 475 113
+ 8284 6142
= 1 14159
= 14159 1
+ 13879 6328
+ 13881 13801
= 14163 1
+ 1 14155
+ 5 14165
spec 32 14155 8771
+ 364 6328
+ 5 14168
+ 512 13801
+ 17 14170
= 14171 25
= 14170 1
+ 1 14135
+ 5 14141
= 14175 8
spec 8607 112 8608
refl 14174
law 14178
subst 14176 14135 14155 14177 14179
+ 512 8
+ 5 780
= 14181 14182
+ 519 8
+ 5 764
= 14184 14185
all 14186
spec 34 364 1489
spec 14187 1 14188
spec 14183 112 14189
subst 14173 14174 14165 14180 14190
refl 14169
law 14192
subst 14172 14168 14165 14191 14193
+ 13881 1
+ 17 780
= 14195 14196
spec 8402 364 8403
spec 14197 6328 14198
subst 14164 14169 14166 14194 14199
subst 14164 14166 14157 14167 14200
+ 13879 113
+ 13881 6142
= 14203 14195
refl 14202
law 14205
subst 14204 113 6328 13451 14206
+ 1 6142
= 14159 14208
refl 14158
law 14210
subst 14209 475 13879 13989 14211
subst 14161 14202 14162 14207 14212
subst 14161 14162 14157 14201 14213
subst 14160 14158 14157 14214 14211
+ 14155 13
+ 127 512
+ 14217 8454
= 14218 1
+ 1 13879
+ 112 14220
+ 5 13881
+ 127 14222
= 14223 1
+ 112 13879
+ 1 14225
+ 127 13881
+ 5 14227
= 14228 8
+ 127 25
= 14230 13787
spec 8914 5 8915
spec 14231 364 14232
refl 14226
law 14234
subst 14229 14225 14156 14233 14235
spec 8924 13879 8925
subst 14224 14226 14157 14236 14237
+ 364 13
+ 112 14239
+ 512 8454
+ 127 14241
= 14242 128
= 14241 1
+ 1 475
+ 5 8284
= 14246 8
refl 14245
law 14248
subst 14247 475 13879 13989 14249
spec 14183 5 14189
subst 14244 14245 14220 14250 14251
refl 14240
law 14253
subst 14243 14239 14220 14252 14254
+ 14217 1
+ 127 780
= 14256 14257
+ 475 1
= 14259 8911
all 14260
spec 23 112 1489
spec 14261 364 14262
spec 14258 13 14263
subst 14219 14240 14221 14255 14264
subst 14219 14221 14157 14238 14265
+ 14155 8
+ 14217 18
= 14268 14256
refl 14267
law 14270
subst 14269 8 13 8713 14271
+ 1 18
= 14150 14273
refl 14147
law 14275
subst 14274 14135 14155 14177 14276
subst 14154 14267 14216 14272 14277
subst 14154 14216 14157 14266 14278
subst 14154 14157 14158 14215 14279
subst 14153 113 17 13870 14280
subst 14151 475 127 13860 14281
mp 14148 14149 14282
intro 14283
mp 14146 1489 14284
intro 14285
gen 14286
mp 116 1489 14287
intro 14288
dne 14289
mp 14140 1489 14290
intro 14291
gen 14292
mp 131 1489 14293
intro 14294
dne 14295
intro 14296
intro 14297
gen 14298
gen 14299
gen 14300
gen 14301
mp 145 14134 14302
intro 14303
= 8922 17
spec 1050 8 1489
+ 364 18
= 14307 1
= 14307 13
= 1 6012
subst 14310 6142 112 1489 6149
subst 1597 112 6142 14311 3103
+ 1 13801
+ 6012 5
= 1 14314
= 14314 1
+ 6325 5
= 14317 1
+ 5 7275
spec 32 127 8771
+ 17 475
= 14321 25
spec 8678 1 8679
refl 8923
law 14324
subst 14322 128 7275 14323 14325
+ 6325 1
+ 17 1048
= 14327 14328
spec 8402 127 8403
spec 14329 1 14330
subst 14318 8923 14319 14326 14331
subst 14318 14319 14313 14320 14332
= 14314 13
spec 8678 5 8679
refl 9231
law 14336
subst 14334 6142 13801 14335 14337
subst 14316 13810 14313 14333 14338
subst 14315 9231 14313 14339 14337
+ 127 13
+ 364 8454
= 14342 1
+ 5 6012
= 14344 8
refl 14208
law 14346
subst 14345 6142 13801 14335 14347
all 14183
spec 34 127 1489
spec 14349 1 14350
spec 8913 5 14351
subst 14343 14208 14313 14348 14352
= 14307 1048
refl 8922
law 14355
subst 14354 8 13 8713 14356
subst 14308 14341 14313 14353 14357
subst 14308 14313 9231 14340 14358
subst 14309 6142 112 14312 14359
subst 14308 113 17 13870 14360
mp 14305 14306 14361
intro 14362
mp 1052 1489 14363
intro 14364
gen 14365
mp 116 1489 14366
intro 14367
dne 14368
mp 1004 1489 14369
intro 14370
gen 14371
mp 116 1489 14372
intro 14373
dne 14374
intro 14375
intro 14376
gen 14377
gen 14378
gen 14379
mp 126 14304 14380
intro 14381
= 11089 1
spec 106 0 1489
= 11091 1
subst 14385 5 1 1489 11095
mp 14383 14384 14386
intro 14387
intro 14388
gen 14389
gen 14390
mp 111 14382 14391
intro 14392
= 11115 193
spec 100 51 1489
subst 886 193 216 11134 4963
subst 11119 216 193 14396 11117
mp 14394 14395 14397
intro 14398
gen 14399
mp 103 14393 14400
intro 14401
spec 95 1 1489
spec 3 1 1489
mp 3 14403 14404
intro 14405
gen 14406
mp 98 14402 14407
intro 14408
= 11120 1
spec 90 0 1489
mp 14410 14411 11124
intro 14412
gen 14413
mp 93 14409 14414
intro 14415
* 69 193
* 5 193
* 17 14418
= 14417 14419
imp 84 14420
all 14421
* 59 0
* 1 0
* 5 14424
= 14423 14425
ind 84
* 69 0
= 14428 1
* 5 0
* 17 0
= 14431 70
= 1 14430
mul0 1
law 14434
refl 14424
law 14436
subst 14433 14424 0 14435 14437
refl 14430
law 14439
subst 14432 0 14424 14438 14440
= 1 14431
mul0 5
law 14443
subst 14442 14430 0 14444 14440
subst 12648 14430 14425 14441 14445
mul0 59
law 14447
subst 14429 0 14425 14446 14448
mp 14426 14427 14449
* 348 6
= 14451 1
+ 82 69
* 348 5
+ 14454 348
= 14455 1
+ 83 69
+ 11810 348
= 14458 1
+ 59 5
* 17 14460
+ 69 17
* 112 14462
= 14463 238
* 17 6
= 1 14465
mulS 5 1
law 14467
refl 14418
law 14469
subst 14466 14418 14460 14468 14470
refl 14461
law 14472
subst 14464 14460 14418 14471 14473
= 1 14463
+ 69 1
* 112 14476
+ 11810 238
= 14477 14478
spec 9367 59 9368
spec 14479 5 14480
subst 14475 14461 14457 14481 14473
subst 14459 14461 14419 14474 14482
= 14455 10873
refl 14453
law 14485
subst 14484 82 83 1489 14486
subst 14456 14457 14419 14483 14487
mulS 69 1
law 14489
subst 14452 14453 14419 14488 14490
intro 14491
gen 14492
mp 14422 14450 14493
gen 14494
gen 14495
mp 87 14416 14496
intro 14497
+ 112 17
* 14499 5
= 14500 1
* 1 18
* 5 14499
= 14503 1
+ 10476 64
+ 9139 9163
= 14506 1
+ 70 64
+ 148 9163
+ 148 1
= 14509 14510
spec 66 1 1489
spec 65 5 14512
refl 14508
law 14514
subst 14511 64 59 14513 14515
+ 1 9163
= 14506 14517
spec 65 17 14512
refl 14505
law 14520
subst 14518 10476 70 14519 14521
subst 14507 14508 77 14516 14522
* 5 113
+ 9139 59
= 14524 14525
spec 73 17 8550
spec 14526 5 14527
subst 14504 14505 77 14523 14528
* 14499 1
* 1 14499
= 14530 14531
spec 66 18 1489
spec 14532 1 14533
subst 14501 14502 77 14529 14534
gen 14535
gen 14536
gen 14537
mp 81 14498 14538
intro 14539
* 17 13622
* 17 193
+ 69 14542
= 14541 14543
imp 72 14544
all 14545
* 5 11120
+ 59 14430
= 14547 14548
ind 72
* 17 11089
= 14551 1
= 69 1
+ 59 0
+ 69 0
= 14555 14476
refl 14554
law 14557
subst 14556 0 14430 14445 14558
= 1 14555
add0 59
law 14561
subst 14560 14554 59 14562 14558
subst 14553 14554 14548 14559 14563
= 14551 70
refl 14547
law 14566
subst 14565 11120 1 11124 14567
subst 14552 59 14548 14564 14568
mp 14549 14550 14569
* 112 13635
= 14571 1
* 17 9
s 18
* 112 14574
= 14575 1
+ 68 17
* 112 18
+ 14578 112
= 14579 1
+ 71 17
+ 348 148
+ 14582 112
= 14583 1
+ 70 17
+ 69 14585
+ 148 112
+ 348 14587
+ 348 1
= 14588 14589
* 112 6
= 1 14591
mulS 17 1
law 14593
refl 14542
law 14595
subst 14592 14542 14585 14594 14596
refl 14586
law 14598
subst 14590 14585 14542 14597 14599
+ 14582 1
+ 348 14510
= 14601 14602
+ 9134 5
+ 14604 1
+ 9134 8
= 14605 14606
all 14607
spec 23 69 1489
spec 14608 70 14609
spec 14603 17 14610
subst 14584 14586 14543 14600 14611
= 14579 6328
refl 14577
law 14614
subst 14613 68 71 1489 14615
subst 14580 14581 14543 14612 14616
mulS 17 8
law 14618
subst 14576 14577 14543 14617 14619
= 14571 238
addS 5 1
law 14622
refl 14541
law 14624
subst 14621 13622 9 14623 14625
subst 14572 14573 14543 14620 14626
intro 14627
gen 14628
mp 14546 14570 14629
gen 14630
gen 14631
mp 75 14540 14632
intro 14633
= 14418 12674
imp 65 14635
all 14636
= 14424 48
ind 65
= 14430 1
* 0 5
= 1 14641
spec 49 1 1489
refl 48
law 14644
subst 14642 48 0 14643 14645
subst 14640 0 48 14646 14435
mp 14638 14639 14647
= 14465 1
= 14462 1
+ 64 5
* 6 17
= 1 14652
spec 62 1 1489
spec 61 5 14654
refl 12674
law 14656
subst 14653 12674 14651 14655 14657
= 14462 42
refl 14460
law 14660
subst 14659 59 64 1489 14661
subst 14650 14651 12674 14658 14662
subst 14649 14460 12674 14663 14468
intro 14664
gen 14665
mp 14637 14648 14666
gen 14667
mp 67 14634 14668
intro 14669
* 6 193
+ 14418 193
= 14671 14672
imp 61 14673
all 14674
+ 14424 0
= 12793 14676
ind 61
= 12797 1
+ 14430 0
= 1 14680
add0 14424
law 14682
refl 14676
law 14684
subst 14681 14676 14424 14683 14685
subst 12648 14424 14676 14686 14438
subst 14679 0 14676 14687 12801
mp 14677 14678 14688
* 168 6
= 14690 1
+ 11345 168
= 14692 1
+ 60 6
+ 69 5
+ 14695 168
= 14696 1
+ 60 5
s 14698
+ 14695 17
s 14700
= 14701 1
+ 14460 1
s 14703
+ 14462 5
s 14705
= 14706 1
+ 14460 193
+ 14462 6
= 14709 13624
refl 14708
law 14711
subst 14710 14460 14418 14471 14712
= 1 14709
addS 14460 1
law 14715
subst 14714 14708 14704 14716 14712
subst 14707 14708 14672 14713 14717
= 14701 193
+ 14695 1
+ 14476 5
= 14720 14721
+ 445 1
+ 14589 5
= 14723 14724
all 14725
spec 29 59 1489
spec 14726 1 14727
spec 14722 5 14728
refl 14699
law 14730
subst 14719 14698 14703 14729 14731
subst 14702 14704 14672 14718 14732
addS 60 5
law 14734
subst 14697 14699 14672 14733 14735
= 14692 13627
subst 14737 58 60 1489 12913
subst 14693 14694 14672 14736 14738
mulS 6 1
law 14740
subst 14691 12911 14672 14739 14741
intro 14742
gen 14743
mp 14675 14689 14744
gen 14745
mp 63 14670 14746
intro 14747
* 51 193
= 14749 193
imp 56 14750
all 14751
* 51 0
= 14753 0
ind 56
mul0 51
law 14756
mp 14754 14755 14757
* 51 6
= 14759 1
+ 55 51
+ 8972 51
= 14762 1
+ 55 0
s 14764
+ 8972 0
s 14766
= 14767 1
s 55
s 8972
= 14770 193
refl 14769
law 14772
subst 14771 55 1 1489 14773
= 14767 193
add0 55
law 14776
refl 14765
law 14778
subst 14775 14764 55 14777 14779
subst 14768 14769 193 14774 14780
addS 55 0
law 14782
subst 14763 14765 193 14781 14783
mulS 51 1
law 14785
subst 14760 14761 193 14784 14786
intro 14787
gen 14788
mp 14752 14758 14789
mp 57 14748 14790
intro 14791
= 8496 1
+ 14424 1
+ 14430 5
= 14795 1
= 14795 13
refl 14794
law 14798
subst 14797 14424 0 14435 14799
subst 14796 2 1 14404 14800
mulS 1 0
law 14802
subst 14793 14794 1 14801 14803
gen 14804
mp 54 14792 14805
intro 14806
* 0 193
= 14808 0
imp 49 14809
all 14810
* 0 0
= 14812 0
ind 49
mul0 0
law 14815
mp 14813 14814 14816
* 0 6
= 14818 1
+ 48 0
+ 14641 0
= 14821 1
add0 48
law 14823
subst 14822 48 0 1489 14824
mulS 0 1
law 14826
subst 14819 14820 0 14825 14827
intro 14828
gen 14829
mp 14811 14817 14830
mp 50 14807 14831
intro 14832
= 113 25
imp 14834 3437
= 128 8
= 127 5
imp 14836 14837
all 14838
spec 40 17 1489
spec 14839 5 14840
spec 14835 1 14841
= 135 1
= 13683 1
spec 14 5 11116
subst 14844 13 8 14845 1489
subst 14843 42 8 14846 13719
mp 36 14842 14847
intro 14848
gen 14849
gen 14850
gen 14851
mp 47 14833 14852
intro 14853
+ 17 193
= 14855 13622
imp 14856 37
imp 38 14857
all 14858
= 11089 11120
imp 14860 104
ind 38
subst 14385 11120 1 11124 1489
subst 3925 11089 1 14863 13640
intro 14864
mp 14861 14862 14865
= 13678 9
inj 25 8
law 14868
+ 112 6
= 14870 1
subst 14871 13622 9 14623 1489
= 1 14870
addS 17 1
law 14874
refl 14855
law 14876
subst 14873 14855 13678 14875 14877
subst 13681 14855 9 14872 14878
mp 14867 14869 14879
mp 36 1489 14880
intro 14881
intro 14882
gen 14883
mp 14859 14866 14884
gen 14885
gen 14886
mp 41 14854 14887
intro 14888
+ 112 18
= 14890 1
+ 14499 5
= 14892 1
+ 8454 1
+ 17 112
+ 14895 1
= 14896 9209
spec 8402 17 8403
spec 14897 1 14898
= 14892 13
spec 6329 5 6330
refl 19
law 14902
subst 14900 18 8454 14901 14903
subst 14893 14894 31 14899 14904
= 1 14892
+ 14499 1
= 14907 9208
spec 9233 5 9234
spec 14908 1 14909
subst 14906 19 20 14910 14903
subst 14891 19 31 14905 14911
gen 14912
gen 14913
gen 14914
mp 35 14889 14915
intro 14916
+ 17 13
+ 135 17
= 1 14919
spec 9233 1 9234
spec 8401 5 14921
refl 26
law 14923
subst 14920 26 14918 14922 14924
= 14890 113
refl 20
law 14927
subst 14926 8 13 8713 14928
subst 14891 14918 26 14925 14929
subst 14893 20 26 14930 14910
gen 14931
gen 14932
gen 14933
mp 30 14917 14934
intro 14935
+ 18 193
+ 17 13622
= 14937 14938
imp 21 14939
all 14940
+ 8 0
+ 5 11120
= 14942 14943
ind 21
+ 18 0
= 14946 1
= 18 25
= 1 11089
refl 11120
law 14950
subst 14949 11120 1 11124 14951
refl 8
law 14953
subst 14948 1 11120 14952 14954
add0 8
law 14956
subst 14947 8 14943 14955 14957
mp 14944 14945 14958
+ 14499 6
= 14960 1
s 19
s 14892
= 14963 1
s 20
s 14890
= 14966 1
+ 17 9
+ 112 14574
= 14969 113
= 1 13635
subst 14971 13622 9 14623 13651
refl 14968
law 14973
subst 14970 9 13622 14972 14974
= 1 14969
addS 17 8
law 14977
subst 14976 14968 14965 14978 14974
subst 14967 14968 14938 14975 14979
= 14963 193
refl 14962
law 14982
subst 14981 19 20 1489 14983
subst 14964 14965 14938 14980 14984
addS 18 1
law 14986
subst 14961 14962 14938 14985 14987
intro 14988
gen 14989
mp 14941 14959 14990
gen 14991
gen 14992
mp 24 14936 14993
intro 14994
= 13622 11060
imp 14 14996
all 14997
= 11120 2
ind 14
+ 0 5
= 1 15001
refl 2
law 15003
subst 15002 2 1 14404 15004
subst 14383 1 2 15005 11124
mp 14999 15000 15006
= 14574 1
s 13
= 1 11063
spec 11 1 1489
spec 10 5 15011
subst 15010 11060 15009 15012 11136
= 14574 193
refl 9
law 15015
subst 15014 8 13 1489 15016
subst 15008 15009 11060 15013 15017
subst 13636 9 11060 15018 14623
intro 15019
gen 15020
mp 14998 15007 15021
gen 15022
mp 16 14995 15023
intro 15024
+ 6 193
s 13622
= 15026 15027
imp 10 15028
all 15029
+ 193 0
= 15031 11121
ind 10
+ 6 0
= 15034 1
subst 980 1 11120 14952 4963
add0 193
law 15037
subst 15035 193 11121 15036 15038
mp 15032 15033 15039
+ 168 6
= 15041 1
s 7
s 11066
= 15044 1
s 9
s 14574
= 15047 193
refl 15046
law 15049
subst 15048 9 13622 14972 15050
= 15044 193
refl 15043
law 15053
subst 15052 7 9 1489 15054
subst 15045 15046 15027 15051 15055
addS 6 1
law 15057
subst 15042 15043 15027 15056 15058
intro 15059
gen 15060
mp 15030 15040 15061
gen 15062
mp 12 15025 15063
intro 15064
+ 0 193
= 15066 193
imp 3 15067
all 15068
+ 0 0
= 15070 0
ind 3
add0 0
law 15073
mp 15071 15072 15074
+ 0 6
= 15076 1
s 2
s 15001
= 15079 193
refl 15078
law 15081
subst 15080 2 1 1489 15082
addS 0 1
law 15084
subst 15077 15078 193 15083 15085
intro 15086
gen 15087
mp 15069 15075 15088
mp 4 15065 15089"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n2)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ n2)) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ n2)) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n3) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n3 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n4 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → (((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n2))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ n2))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ n2))) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)))) → (n7 = n8))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n3)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n3 + n11) = n7)) → (n9 = (Nat.succ n7)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n4 + n11) = n8)) → (n10 = (Nat.succ n8))))))))))))))))))))))))) :=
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
