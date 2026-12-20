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
s 0
+ 15 1
v n5
= 16 17
imp 18 5
all 19
imp 20 5
s 9
+ 22 1
v n6
* 15 24
s 25
= 23 26
imp 27 5
all 28
imp 29 5
v n7
* 1 26
+ 32 9
= 31 33
imp 34 5
all 35
imp 36 5
imp 37 5
imp 30 38
imp 39 5
= 23 17
imp 41 5
all 42
imp 43 5
imp 40 44
imp 21 45
all 46
all 47
s 3
+ 49 1
= 50 24
imp 51 5
all 52
imp 53 5
= 16 24
imp 55 5
all 56
imp 57 5
* 49 31
s 59
= 23 60
imp 61 5
all 62
imp 63 5
v n8
* 1 60
+ 66 9
= 65 67
imp 68 5
all 69
imp 70 5
imp 71 5
imp 64 72
imp 73 5
* 15 31
s 75
= 23 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 9
= 65 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
= 0 9
imp 89 90
imp 74 91
imp 58 92
imp 54 93
all 94
all 95
all 96
imp 97 5
imp 48 98
imp 99 5
s 31
= 16 101
imp 102 5
all 103
imp 104 5
* 15 3
s 106
= 23 107
imp 108 5
all 109
imp 110 5
v n4
* 1 107
+ 113 9
= 112 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 111 119
imp 120 5
= 23 101
imp 122 5
all 123
imp 124 5
imp 121 125
imp 105 126
all 127
all 128
s 65
= 50 130
imp 131 5
all 132
imp 133 5
= 16 130
imp 135 5
all 136
imp 137 5
* 49 112
s 139
= 23 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 9
= 17 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
* 15 112
s 154
= 23 155
imp 156 5
all 157
imp 158 5
* 1 155
+ 160 9
= 17 161
imp 162 5
all 163
imp 164 5
imp 165 5
imp 159 166
imp 167 5
imp 168 90
imp 153 169
imp 138 170
imp 134 171
all 172
all 173
all 174
imp 175 5
imp 129 176
imp 177 5
s 112
* 179 9
s 180
= 50 181
imp 182 5
all 183
imp 184 5
* 1 181
+ 186 3
= 0 187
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
v n10
* 179 201
s 202
= 50 203
imp 204 5
all 205
imp 206 5
v n11
* 1 203
+ 209 3
= 208 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 207 215
imp 216 5
= 195 65
imp 218 5
all 219
imp 220 5
= 9 3
imp 221 222
+ 65 1
= 224 112
imp 225 5
all 226
imp 227 5
= 9 49
imp 228 229
imp 230 5
imp 223 231
imp 232 5
* 15 17
s 234
= 23 235
imp 236 5
all 237
imp 238 5
* 1 235
+ 240 9
= 24 241
imp 242 5
all 243
imp 244 5
imp 245 5
imp 239 246
imp 247 5
= 50 31
imp 249 5
all 250
imp 251 5
= 1 0
imp 252 253
+ 31 1
= 255 3
imp 256 5
all 257
imp 258 5
= 1 15
imp 259 260
imp 261 5
imp 254 262
imp 263 5
imp 248 264
imp 233 265
imp 217 266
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
imp 100 284
imp 14 285
imp 8 286
all 287
all 288
all 289
all 290
all 291"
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
= 5 127
= 1 112
imp 758 759
imp 758 89
= 169 519
imp 762 89
all 763
imp 764 89
= 112 5
imp 765 766
+ 519 1
= 768 17
imp 769 89
all 770
imp 771 89
= 112 6
imp 772 773
imp 774 89
imp 767 775
imp 776 89
= 7 512
imp 778 89
all 779
imp 780 89
= 17 1
imp 781 782
+ 512 1
= 784 5
imp 785 89
all 786
imp 787 89
= 17 193
imp 788 789
imp 790 89
imp 783 791
imp 792 89
imp 793 89
imp 732 794
imp 795 89
imp 796 89
imp 777 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 761 805
imp 806 89
imp 760 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 379 812
all 813
= 5 512
= 1 364
imp 815 816
imp 815 89
= 169 723
imp 819 89
all 820
imp 821 89
imp 822 766
+ 723 1
= 824 17
imp 825 89
all 826
imp 827 89
imp 828 773
imp 829 89
imp 823 830
imp 831 89
v n10
* 168 833
s 834
= 7 835
imp 836 89
all 837
imp 838 89
v n11
* 1 835
+ 841 5
= 840 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 839 847
imp 848 89
= 7 690
imp 850 89
all 851
imp 852 89
imp 853 782
+ 690 1
= 855 5
imp 856 89
all 857
imp 858 89
imp 859 789
imp 860 89
imp 854 861
imp 862 89
imp 863 89
imp 849 864
imp 865 89
imp 866 89
imp 832 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 818 875
imp 876 89
imp 817 877
imp 878 89
imp 325 879
imp 511 880
all 881
all 882
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 814 889
all 890
all 891
all 892
all 893
all 894
imp 186 89
imp 896 204
all 897
all 898
= 1 5
imp 900 89
imp 423 104
imp 121 194
imp 903 89
imp 902 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 901 909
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
imp 740 900
= 1 6
imp 117 940
imp 941 89
imp 939 942
imp 943 89
imp 944 89
all 945
imp 946 89
all 947
all 948
= 1 17
imp 950 89
imp 944 951
all 952
all 953
all 954
imp 916 919
= 17 112
= 5 0
imp 957 958
= 562 112
imp 960 89
all 961
imp 962 89
imp 963 917
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 956 968
imp 969 89
= 1 168
imp 916 971
imp 957 191
imp 963 950
imp 974 89
imp 973 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 104
imp 970 981
all 982
all 983
all 984
all 985
= 6 193
imp 423 987
= 6 0
imp 950 989
= 6 1
imp 927 991
imp 992 89
imp 990 993
imp 994 89
imp 995 89
imp 988 996
imp 997 89
imp 944 998
all 999
all 1000
all 1001
imp 916 950
imp 132 971
imp 1004 89
imp 1003 1005
imp 1006 89
= 169 127
imp 1008 89
all 1009
imp 1010 89
imp 1011 900
= 128 17
imp 1013 89
all 1014
imp 1015 89
imp 1016 940
imp 1017 89
imp 1012 1018
imp 1019 89
imp 1020 37
imp 1007 1021
all 1022
all 1023
all 1024
all 1025
imp 1007 104
imp 923 1027
all 1028
all 1029
all 1030
all 1031
= 562 519
imp 1033 89
all 1034
imp 1035 89
* 561 690
s 1037
= 665 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 112
= 723 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
= 562 512
imp 1052 89
all 1053
imp 1054 89
= 5 112
imp 1055 1056
= 784 127
imp 1058 89
all 1059
imp 1060 89
= 5 283
imp 1061 1062
imp 1063 89
imp 1057 1064
imp 1065 89
= 665 364
imp 1067 89
all 1068
imp 1069 89
imp 1070 950
+ 364 1
= 1072 112
imp 1073 89
all 1074
imp 1075 89
imp 1076 971
imp 1077 89
imp 1071 1078
imp 1079 89
imp 849 1080
imp 1066 1081
imp 1051 1082
imp 1036 1083
all 1084
all 1085
all 1086
all 1087
imp 1088 89
imp 528 1089
imp 1090 89
= 7 364
imp 1092 89
all 1093
imp 1094 89
imp 528 1095
imp 511 1096
all 1097
all 1098
= 665 512
imp 1100 89
all 1101
imp 1102 89
* 283 519
s 1104
= 7 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 5
= 690 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 699 37
imp 1118 1119
imp 683 1120
imp 1103 1121
all 1122
all 1123
all 1124
imp 1125 89
imp 1099 1126
imp 1127 89
= 169 563
imp 1129 89
all 1130
imp 1131 89
= 7 563
imp 1133 89
all 1134
imp 1135 89
imp 732 1136
imp 1132 1137
all 1138
all 1139
s 512
= 665 1141
imp 1142 89
all 1143
imp 1144 89
= 169 1141
imp 1146 89
all 1147
imp 1148 89
* 283 723
s 1150
= 7 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 5
= 833 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
* 168 723
s 1165
= 7 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 5
= 833 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 37
imp 1164 1180
imp 1149 1181
imp 1145 1182
all 1183
all 1184
all 1185
imp 1186 89
imp 1140 1187
imp 1188 89
imp 1128 1189
imp 1091 1190
imp 264 1191
imp 375 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
s 519
= 169 1201
imp 1202 89
all 1203
imp 1204 89
= 5 364
= 1 127
imp 1206 1207
imp 1206 89
= 169 690
imp 1210 89
all 1211
imp 1212 89
imp 1213 766
= 855 17
imp 1215 89
all 1216
imp 1217 89
imp 1218 773
imp 1219 89
imp 1214 1220
imp 1221 89
= 7 519
imp 1223 89
all 1224
imp 1225 89
imp 1226 782
= 768 5
imp 1228 89
all 1229
imp 1230 89
imp 1231 789
imp 1232 89
imp 1227 1233
imp 1234 89
imp 1235 89
imp 849 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1209 1247
imp 1248 89
imp 1208 1249
imp 1250 89
imp 325 1251
imp 1205 1252
all 1253
all 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
= 7 561
imp 1261 89
all 1262
imp 1263 89
imp 1056 950
imp 1056 89
imp 683 766
= 784 17
imp 1268 89
all 1269
imp 1270 89
imp 1271 773
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1095 782
= 1072 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 789
imp 1281 89
imp 1276 1282
imp 1283 89
imp 1284 89
imp 732 1285
imp 1286 89
imp 1287 89
imp 1275 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1266 1296
imp 1297 89
imp 1265 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1264 1303
all 1304
imp 1179 794
imp 1306 89
imp 1307 89
imp 777 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 761 1316
imp 1317 89
imp 760 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 379 1323
all 1324
* 168 840
s 1326
= 7 1327
imp 1328 89
all 1329
imp 1330 89
v n12
* 1 1327
+ 1333 5
= 1332 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1331 1339
imp 1340 89
imp 1341 864
imp 1342 89
imp 1343 89
imp 832 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 818 1352
imp 1353 89
imp 817 1354
imp 1355 89
imp 325 1356
imp 511 1357
all 1358
all 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1325 1366
imp 1206 759
imp 849 794
imp 1369 89
imp 1370 89
imp 1222 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1209 1379
imp 1380 89
imp 1368 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 379 1386
all 1387
= 5 519
imp 1389 816
imp 1389 89
= 169 833
imp 1392 89
all 1393
imp 1394 89
imp 1395 766
+ 833 1
= 1397 17
imp 1398 89
all 1399
imp 1400 89
imp 1401 773
imp 1402 89
imp 1396 1403
imp 1404 89
* 168 1332
s 1406
= 7 1407
imp 1408 89
all 1409
imp 1410 89
v n13
* 1 1407
+ 1413 5
= 1412 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1411 1419
imp 1420 89
imp 1421 864
imp 1422 89
imp 1423 89
imp 1405 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1391 1432
imp 1433 89
imp 1390 1434
imp 1435 89
imp 325 1436
imp 511 1437
all 1438
all 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1388 1446
all 1447
imp 1341 794
imp 1449 89
imp 1450 89
imp 777 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 761 1459
imp 1460 89
imp 760 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 379 1466
all 1467
* 168 1412
s 1469
= 7 1470
imp 1471 89
all 1472
imp 1473 89
v n14
* 1 1470
+ 1476 5
= 1475 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1474 1482
imp 1483 89
imp 1484 864
imp 1485 89
imp 1486 89
imp 832 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 818 1495
imp 1496 89
imp 817 1497
imp 1498 89
imp 325 1499
imp 511 1500
all 1501
all 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1468 1509
all 1510
all 1511
= 1412 725
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 722 1517
imp 1518 89
imp 1519 794
imp 1520 89
imp 1521 89
imp 777 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 761 1530
imp 1531 89
imp 760 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 379 1537
all 1538
v n15
= 1540 842
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 839 1545
imp 1546 89
imp 1547 864
imp 1548 89
imp 1549 89
imp 832 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 818 1558
imp 1559 89
imp 817 1560
imp 1561 89
imp 325 1562
imp 511 1563
all 1564
all 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1539 1572
all 1573
all 1574
all 1575
hyp
spec 894 127 1577
spec 1576 112 1578
spec 1512 5 1579
spec 1448 1 1580
spec 1367 168 1581
= 7 127
imp 1583 89
all 1584
imp 1585 89
imp 1586 104
imp 635 194
imp 1588 89
imp 1587 1589
imp 1590 89
imp 1591 89
all 1592
imp 759 89
imp 1095 104
imp 1280 194
imp 1596 89
imp 1595 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1594 1602
spec 911 17 1577
spec 1603 1 1604
mp 951 1605 1577
= 17 127
imp 1607 759
imp 1607 89
= 127 5
imp 765 1610
= 127 6
imp 772 1612
imp 1613 89
imp 1611 1614
imp 1615 89
imp 1616 1308
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1609 1624
imp 1625 89
imp 1608 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 699 89
all 1632
imp 732 89
all 1634
imp 1635 89
= 833 318
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 307 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
all 1646
spec 335 512 1577
spec 1647 364 1648
spec 1636 1 1649
= 112 364
imp 1651 1207
imp 1651 89
= 364 5
imp 1213 1654
= 364 6
imp 1218 1656
imp 1657 89
imp 1655 1658
imp 1659 89
imp 1660 1239
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1653 1668
imp 1669 89
imp 1652 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 511 900
= 1072 17
imp 1677 89
all 1678
imp 1679 89
imp 1680 940
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
all 1685
imp 683 900
imp 1271 940
imp 1688 89
imp 1687 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
spec 948 112 1577
spec 1694 1 1695
= 127 512
imp 1697 816
imp 1697 89
= 512 5
imp 822 1700
= 512 6
imp 828 1702
imp 1703 89
imp 1701 1704
imp 1705 89
imp 1706 1344
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1699 1714
imp 1715 89
imp 1698 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
spec 1719 1 1577
mp 1651 1577 1577
intro 1723
dne 1724
intro 1725
mp 1652 1577 1726
= 127 112
imp 1036 1728
= 768 127
imp 1730 89
all 1731
imp 1732 89
= 127 283
imp 1733 1734
imp 1735 89
imp 1729 1736
imp 1737 89
* 561 723
s 1739
= 7 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 5
= 833 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 781 104
imp 788 194
imp 1755 89
imp 1754 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1761 89
imp 1738 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
spec 1666 17 1577
= 112 17
imp 1103 1769
= 784 112
imp 1771 89
all 1772
imp 1773 89
= 112 168
imp 1774 1775
imp 1776 89
imp 1770 1777
imp 1778 89
* 283 690
s 1780
= 169 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 17
= 723 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 1685
imp 1795 89
imp 1796 89
imp 1779 1797
imp 1798 89
spec 1765 5 1577
mp 1779 1577 1577
mp 1794 1577 1577
mp 1684 1802 1577
intro 1803
mp 1796 1801 1804
intro 1805
mp 1799 1800 1806
intro 1807
mp 1767 1768 1808
intro 1809
intro 1810
mp 1669 1727 1811
intro 1812
mp 1672 1722 1813
intro 1814
mp 1721 1577 1815
intro 1816
gen 1817
mp 1686 1696 1818
intro 1819
dne 1820
mp 1675 1577 1821
intro 1822
gen 1823
mp 1633 1650 1824
intro 1825
dne 1826
intro 1827
imp 1095 1132
imp 1132 1095
imp 1830 89
imp 1829 1831
= 128 364
imp 1833 89
all 1834
imp 1835 89
imp 511 37
= 17 6
imp 1680 1838
imp 1839 89
imp 1837 1840
imp 1841 89
= 665 6
imp 1843 89
all 1844
imp 1845 89
imp 186 1846
imp 1846 186
imp 1848 89
imp 1847 1849
imp 1850 89
imp 1842 1851
imp 1280 1852
imp 1103 917
imp 1774 919
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1858 932
imp 788 1859
all 1860
= 665 519
imp 1862 89
all 1863
imp 1864 89
imp 1865 917
= 768 112
imp 1867 89
all 1868
imp 1869 89
imp 1870 919
imp 1871 89
imp 1866 1872
imp 1873 89
imp 1874 932
imp 1231 1875
all 1876
all 1877
spec 937 112 1577
spec 1878 1 1879
spec 1861 5 1880
spec 1853 127 1881
mp 1836 1882 1577
mp 1591 1883 1577
mp 1830 1577 1577
intro 1885
intro 1886
mp 1832 1884 1887
intro 1888
dne 1889
mp 1132 1890 1577
mp 1095 1828 1891
mp 1631 1577 1892
intro 1893
gen 1894
mp 1593 1606 1895
intro 1896
dne 1897
mp 1303 1577 1898
intro 1899
= 5 5
imp 950 1901
= 112 1
imp 1586 1903
= 112 193
imp 635 1905
imp 1906 89
imp 1904 1907
imp 1908 89
imp 1909 89
imp 699 1910
imp 1911 89
imp 1912 89
imp 1842 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 951 1921
imp 1922 89
imp 1902 1923
imp 1924 89
spec 1301 5 1577
refl 5
law 1927
intro 1928
mp 1902 1577 1929
mp 950 1577 1577
intro 1931
dne 1932
intro 1933
mp 1922 1930 1934
intro 1935
mp 1925 1926 1936
intro 1937
mp 1303 1577 1938
intro 1939
mp 951 1900 1940
intro 1941
dne 1942
intro 1943
gen 1944
mp 1305 1582 1945
s 690
= 169 1947
imp 1948 89
all 1949
imp 1950 89
= 7 1947
imp 1952 89
all 1953
imp 1954 89
imp 325 1955
imp 1951 1956
all 1957
all 1958
s 723
= 665 1960
imp 1961 89
all 1962
imp 1963 89
= 169 1960
imp 1965 89
all 1966
imp 1967 89
imp 747 37
imp 624 1969
imp 1968 1970
imp 1964 1971
all 1972
all 1973
all 1974
imp 1975 89
imp 1959 1976
imp 1977 89
* 563 5
s 1979
= 562 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 127
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
= 562 833
imp 1994 89
all 1995
imp 1996 89
* 561 840
s 1998
= 665 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 112
= 1332 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
= 562 723
imp 2013 89
all 2014
imp 2015 89
imp 2016 1056
= 824 127
imp 2018 89
all 2019
imp 2020 89
imp 2021 1062
imp 2022 89
imp 2017 2023
imp 2024 89
= 7 381
imp 2026 89
all 2027
imp 2028 89
* 1 381
+ 2030 5
= 512 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
= 665 690
imp 2039 89
all 2040
imp 2041 89
imp 2042 950
= 855 112
imp 2044 89
all 2045
imp 2046 89
imp 2047 971
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2038 2051
imp 2025 2052
imp 2012 2053
imp 1997 2054
all 2055
all 2056
all 2057
all 2058
imp 2059 89
imp 1993 2060
imp 2061 89
imp 2062 89
imp 1978 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 7 1960
imp 2072 89
all 2073
imp 2074 89
imp 325 2075
imp 1968 2076
all 2077
all 2078
s 833
= 665 2080
imp 2081 89
all 2082
imp 2083 89
= 169 2080
imp 2085 89
all 2086
imp 2087 89
imp 2088 1970
imp 2084 2089
all 2090
all 2091
all 2092
imp 2093 89
imp 2079 2094
imp 2095 89
+ 563 1
* 1141 5
s 2098
= 2097 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 364
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
= 562 840
imp 2113 89
all 2114
imp 2115 89
* 561 1332
s 2117
= 665 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 112
= 1412 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 1997 1056
= 1397 127
imp 2133 89
all 2134
imp 2135 89
imp 2136 1062
imp 2137 89
imp 2132 2138
imp 2139 89
= 665 723
imp 2141 89
all 2142
imp 2143 89
imp 2144 950
= 824 112
imp 2146 89
all 2147
imp 2148 89
imp 2149 971
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2038 2153
imp 2140 2154
imp 2131 2155
imp 2116 2156
all 2157
all 2158
all 2159
all 2160
imp 2161 89
imp 2112 2162
imp 2163 89
imp 2164 89
imp 2096 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
* 561 833
s 2174
= 665 2175
imp 2176 89
all 2177
imp 2178 89
* 1 2175
+ 2180 112
= 840 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
= 562 690
imp 2189 89
all 2190
imp 2191 89
imp 2192 1056
= 855 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 1062
imp 2198 89
imp 2193 2199
imp 2200 89
imp 1865 950
imp 1870 971
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2038 2206
imp 2201 2207
imp 2188 2208
imp 2016 2209
all 2210
all 2211
all 2212
all 2213
imp 2214 89
imp 679 2215
imp 2216 89
= 364 318
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 307 2222
imp 2223 89
imp 2224 1955
imp 1951 2225
all 2226
all 2227
= 512 617
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 616 2233
imp 2234 89
= 512 643
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 641 2240
imp 2241 89
imp 2242 37
imp 2235 2243
imp 1968 2244
imp 1964 2245
all 2246
all 2247
all 2248
imp 2249 89
imp 2228 2250
imp 2251 89
= 112 1986
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 1984 2257
imp 2258 89
= 519 2031
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2029 2264
imp 2265 89
imp 2266 2051
imp 2025 2267
imp 2012 2268
imp 1997 2269
all 2270
all 2271
all 2272
all 2273
imp 2274 89
imp 2259 2275
imp 2276 89
imp 2277 89
imp 2252 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
spec 2171 5 1577
= 7 1201
imp 2285 89
all 2286
imp 2287 89
imp 325 2288
imp 1205 2289
all 2290
all 2291
= 665 1947
imp 2293 89
all 2294
imp 2295 89
imp 1951 1970
imp 2296 2297
all 2298
all 2299
all 2300
imp 2301 89
imp 2292 2302
imp 2303 89
imp 2217 89
imp 2304 2305
imp 2306 89
spec 2281 1 1577
imp 732 1226
imp 765 2309
all 2310
all 2311
imp 1213 1181
imp 2042 2313
all 2314
all 2315
all 2316
imp 2317 89
imp 2312 2318
imp 2319 89
= 113 364
imp 2321 89
all 2322
imp 2323 89
= 1072 512
imp 2325 89
all 2326
imp 2327 89
= 8 512
imp 2329 89
all 2330
imp 2331 89
* 563 17
s 2333
= 7 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 5
= 112 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 528 1080
imp 2025 2348
imp 2012 2349
imp 1997 2350
all 2351
all 2352
all 2353
all 2354
imp 2355 89
imp 2347 2356
imp 2357 89
imp 1179 853
imp 1213 2359
all 2360
all 2361
* 283 833
s 2363
= 7 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 5
= 840 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 849 37
imp 2377 2378
imp 822 2379
imp 2144 2380
all 2381
all 2382
all 2383
imp 2384 89
imp 2362 2385
imp 2386 89
imp 747 1955
imp 1951 2388
all 2389
all 2390
= 7 384
imp 2392 89
all 2393
imp 2394 89
* 1 384
+ 2396 5
= 512 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2038 37
imp 2404 2405
imp 1968 2406
imp 1964 2407
all 2408
all 2409
all 2410
imp 2411 89
imp 2391 2412
imp 2413 89
imp 2387 2414
imp 2358 2415
imp 2332 2416
imp 2328 2417
= 25 519
imp 2419 89
all 2420
imp 2421 89
= 8 519
imp 2423 89
all 2424
imp 2425 89
imp 699 1080
imp 1066 2427
imp 2131 2428
imp 2116 2429
all 2430
all 2431
all 2432
all 2433
imp 2434 89
imp 325 2435
imp 2436 89
= 7 723
imp 2438 89
all 2439
imp 2440 89
imp 849 2441
imp 822 2442
all 2443
all 2444
= 665 833
imp 2446 89
all 2447
imp 2448 89
* 283 840
s 2450
= 7 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 5
= 1332 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 1341 37
imp 2464 2465
imp 1395 2466
imp 2449 2467
all 2468
all 2469
all 2470
imp 2471 89
imp 2445 2472
imp 2473 89
imp 2038 2075
imp 1968 2475
all 2476
all 2477
* 283 512
s 2479
= 7 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 5
= 519 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
imp 528 37
imp 2493 2494
imp 2088 2495
imp 2084 2496
all 2497
all 2498
all 2499
imp 2500 89
imp 2478 2501
imp 2502 89
imp 2474 2503
imp 2437 2504
imp 2426 2505
imp 2422 2506
all 2507
* 561 1412
s 2509
= 665 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 112
= 1475 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 732 1080
imp 1066 2524
imp 2523 2525
imp 1036 2526
all 2527
all 2528
all 2529
all 2530
imp 2531 89
imp 747 2532
imp 2533 89
imp 1341 1095
imp 511 2535
all 2536
all 2537
* 283 1332
s 2539
= 7 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 5
= 1412 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
imp 1421 37
imp 2553 2554
imp 683 2555
imp 1103 2556
all 2557
all 2558
all 2559
imp 2560 89
imp 2538 2561
imp 2562 89
imp 528 1136
imp 1132 2564
all 2565
all 2566
imp 1149 1120
imp 1145 2568
all 2569
all 2570
all 2571
imp 2572 89
imp 2567 2573
imp 2574 89
imp 2563 2575
imp 2534 2576
imp 264 2577
imp 375 2578
all 2579
all 2580
= 1540 1044
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 1042 2586
imp 2587 89
imp 1179 1080
imp 1066 2589
imp 2588 2590
imp 1036 2591
all 2592
all 2593
all 2594
all 2595
imp 2596 89
imp 2038 2597
imp 2598 89
= 1412 521
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 518 2604
imp 2605 89
imp 2606 1095
imp 511 2607
all 2608
all 2609
= 1475 1111
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 1109 2615
imp 2616 89
= 1475 692
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 689 2622
imp 2623 89
imp 2624 37
imp 2617 2625
imp 683 2626
imp 1103 2627
all 2628
all 2629
all 2630
imp 2631 89
imp 2610 2632
imp 2633 89
imp 699 1136
imp 1132 2635
all 2636
all 2637
= 7 1781
imp 2639 89
all 2640
imp 2641 89
+ 1786 5
= 723 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 732 37
imp 2650 2651
imp 1149 2652
imp 1145 2653
all 2654
all 2655
all 2656
imp 2657 89
imp 2638 2658
imp 2659 89
imp 2634 2660
imp 2599 2661
imp 264 2662
imp 375 2663
all 2664
all 2665
all 2666
= 690 521
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 518 2672
imp 2673 89
= 1332 842
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 839 2679
imp 2680 89
imp 2681 1080
imp 1066 2682
imp 1051 2683
imp 1036 2684
all 2685
all 2686
all 2687
all 2688
imp 2689 89
imp 2674 2690
imp 2691 89
= 833 725
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 722 2697
imp 2698 89
imp 2699 1136
imp 1132 2700
all 2701
all 2702
= 840 1157
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 1155 2708
imp 2709 89
= 840 1172
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 1170 2715
imp 2716 89
imp 2717 37
imp 2710 2718
imp 1149 2719
imp 1145 2720
all 2721
all 2722
all 2723
imp 2724 89
imp 2703 2725
imp 2726 89
imp 1128 2727
imp 2692 2728
imp 264 2729
imp 375 2730
all 2731
all 2732
all 2733
all 2734
all 2735
spec 1199 5 1577
spec 2736 1 2737
spec 1197 512 2738
spec 2667 364 2739
spec 2581 127 2740
spec 2508 112 2741
spec 2418 17 2742
mp 1836 2743 1577
mp 2324 2744 1577
mp 2217 2745 1577
mp 2320 2746 1577
mp 2304 1577 2747
mp 2217 2748 1577
intro 2749
mp 2307 2308 2750
intro 2751
mp 2283 2284 2752
intro 2753
intro 2754
imp 2347 89
all 2756
imp 2224 89
all 2758
imp 2759 89
all 2760
spec 335 5 1577
spec 2761 1 2762
spec 333 112 2763
= 562 2334
imp 2765 89
all 2766
imp 2767 89
+ 2339 127
= 112 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
* 1141 112
s 2777
= 7 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 5
= 127 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
= 127 127
imp 2792 759
imp 2792 89
imp 765 1700
imp 772 1702
imp 2796 89
imp 2795 2797
imp 2798 89
imp 2799 1308
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2794 2807
imp 2808 89
imp 2793 2809
= 2097 1141
imp 2811 89
all 2812
imp 2813 89
+ 1141 1
= 2815 1201
imp 2816 89
all 2817
imp 2818 89
= 364 364
imp 2820 1207
imp 2820 89
= 519 5
imp 1213 2823
= 519 6
imp 1218 2825
imp 2826 89
imp 2824 2827
imp 2828 89
imp 2829 1239
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2822 2837
imp 2838 89
imp 2821 2839
imp 2840 89
imp 2791 2841
imp 2819 2842
imp 747 1356
imp 1951 2844
all 2845
spec 2846 127 1577
spec 2843 1 2847
= 2815 6
imp 2849 89
all 2850
imp 2851 89
imp 788 2852
spec 175 127 1577
spec 2853 364 2854
mp 2328 2855 1577
mp 2814 2848 2856
mp 2347 2857 1577
mp 2793 1577 1577
intro 2859
intro 2860
mp 2810 2858 2861
intro 2862
dne 2863
refl 127
law 2865
mp 2792 2864 2866
subst 2791 1 112 2867 1577
mp 2776 1577 2868
intro 2869
gen 2870
mp 2757 2764 2871
intro 2872
dne 2873
mp 679 1577 2874
imp 2441 782
= 824 5
imp 2877 89
all 2878
imp 2879 89
imp 2880 789
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1421 2885
imp 2886 89
imp 2887 89
imp 1405 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
= 1 512
imp 1389 2896
imp 2895 89
imp 1391 2898
imp 2899 89
imp 2897 2900
= 17 690
= 1 519
imp 2902 2903
imp 2902 89
= 169 840
imp 2906 89
all 2907
imp 2908 89
imp 2909 1610
+ 840 1
= 2911 17
imp 2912 89
all 2913
imp 2914 89
imp 2915 1612
imp 2916 89
imp 2910 2917
imp 2918 89
= 7 833
imp 2920 89
all 2921
imp 2922 89
imp 2923 782
= 1397 5
imp 2925 89
all 2926
imp 2927 89
imp 2928 789
imp 2929 89
imp 2924 2930
imp 2931 89
imp 2932 89
imp 1484 2933
imp 2934 89
imp 2935 89
imp 2919 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2905 2944
imp 2945 89
imp 2904 2946
imp 2947 89
imp 2493 2948
imp 2084 2949
s 840
= 169 2951
imp 2952 89
all 2953
imp 2954 89
= 5 723
= 1 690
imp 2956 2957
imp 2956 89
= 169 1332
imp 2960 89
all 2961
imp 2962 89
imp 2963 766
+ 1332 1
= 2965 17
imp 2966 89
all 2967
imp 2968 89
imp 2969 773
imp 2970 89
imp 2964 2971
imp 2972 89
* 168 1475
s 2974
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 5
= 1540 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
= 7 840
imp 2989 89
all 2990
imp 2991 89
imp 2992 782
= 2911 5
imp 2994 89
all 2995
imp 2996 89
imp 2997 789
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 2988 3002
imp 3003 89
imp 3004 89
imp 2973 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2959 3013
imp 3014 89
imp 2958 3015
imp 3016 89
imp 699 3017
imp 2955 3018
all 3019
spec 3020 5 1577
spec 2950 1 3021
imp 2016 1968
imp 1968 2016
imp 3024 89
imp 3023 3025
= 855 723
imp 3027 89
all 3028
imp 3029 89
= 2097 723
imp 3031 89
all 3032
imp 3033 89
imp 3034 1607
= 824 364
imp 3036 89
all 3037
imp 3038 89
= 17 561
imp 3039 3040
imp 3041 89
imp 3035 3042
imp 3043 89
= 2097 5
imp 3045 89
all 3046
imp 3047 89
imp 3048 1846
imp 1846 3048
imp 3050 89
imp 3049 3051
imp 3052 89
imp 3044 3053
imp 2880 3054
= 2815 833
imp 3056 89
all 3057
imp 3058 89
imp 3059 1206
= 1397 512
imp 3061 89
all 3062
imp 3063 89
= 5 563
imp 3064 3065
imp 3066 89
imp 3060 3067
imp 3068 89
= 2815 5
imp 3070 89
all 3071
imp 3072 89
imp 3073 173
imp 173 3073
imp 3075 89
imp 3074 3076
imp 3077 89
imp 3069 3078
imp 2928 3079
all 3080
= 665 840
imp 3082 89
all 3083
imp 3084 89
imp 3085 917
= 2911 112
imp 3087 89
all 3088
imp 3089 89
imp 3090 919
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 932
imp 2997 3095
all 3096
all 3097
spec 937 519 1577
spec 3098 112 3099
spec 3081 5 3100
spec 3055 690 3101
mp 3030 3102 1577
mp 2201 3103 1577
mp 3023 1577 1577
intro 3105
intro 3106
mp 3026 3104 3107
intro 3108
dne 3109
mp 2016 3110 1577
mp 1968 3022 3111
mp 2038 3112 1577
mp 2899 1577 1577
intro 3114
intro 3115
mp 2901 3113 3116
intro 3117
dne 3118
imp 3034 1207
= 1 561
imp 3039 3121
imp 3122 89
imp 3120 3123
imp 3124 89
imp 2957 89
imp 3125 3126
imp 1395 900
imp 1401 940
imp 3129 89
imp 3128 3130
imp 3131 89
= 1 723
imp 3133 89
imp 3132 3134
all 3135
spec 954 519 1577
spec 3136 112 3137
spec 3127 5 3138
mp 2201 3139 1577
mp 1391 3119 3140
imp 2923 1903
imp 2928 1905
imp 3143 89
imp 3142 3144
imp 3145 89
* 1141 1332
s 3147
= 2097 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 364
= 1412 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
= 7 3148
imp 3162 89
all 3163
imp 3164 89
+ 3153 5
= 1412 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
* 1201 1412
s 3174
= 169 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 17
= 1475 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
= 7 3175
imp 3189 89
all 3190
imp 3191 89
+ 3180 5
= 1475 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 3200 104
imp 3188 3201
* 1947 1475
s 3203
= 169 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 17
= 1540 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
= 7 3204
imp 3218 89
all 3219
imp 3220 89
+ 3209 5
= 1540 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3229 104
imp 3217 3230
all 3231
* 283 1540
s 3233
= 169 3234
imp 3235 89
all 3236
imp 3237 89
v n16
* 1 3234
+ 3240 17
= 3239 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3238 3246
imp 3247 89
= 7 3234
imp 3249 89
all 3250
imp 3251 89
+ 3240 5
= 3239 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
imp 3260 104
imp 3248 3261
all 3262
all 3263
v n17
= 3265 462
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 460 3270
imp 3271 89
= 3265 617
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 616 3277
imp 3278 89
imp 3279 104
imp 3272 3280
all 3281
all 3282
all 3283
spec 630 1332 1577
spec 3284 840 3285
spec 3264 364 3286
spec 3232 1 3287
spec 3202 127 3288
* 6 1412
s 3290
= 169 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 17
= 1475 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3059 1651
= 112 563
imp 3064 3306
imp 3307 89
imp 3305 3308
imp 3309 89
+ 1201 1
= 3311 840
imp 3312 89
all 3313
imp 3314 89
imp 3315 2896
= 2911 519
imp 3317 89
all 3318
imp 3319 89
= 1 1141
imp 3320 3321
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3085 950
imp 3090 971
imp 3327 89
imp 3326 3328
imp 3329 89
= 512 17
imp 3330 3331
imp 3325 3332
+ 1947 1
= 3334 1332
imp 3335 89
all 3336
imp 3337 89
imp 3338 2903
= 2965 690
imp 3340 89
all 3341
imp 3342 89
= 1 1201
imp 3343 3344
imp 3345 89
imp 3339 3346
imp 3347 89
imp 2963 900
imp 2969 940
imp 3350 89
imp 3349 3351
imp 3352 89
imp 3353 2823
imp 3348 3354
all 3355
= 665 1412
imp 3357 89
all 3358
imp 3359 89
imp 3360 950
+ 1412 1
= 3362 112
imp 3363 89
all 3364
imp 3365 89
imp 3366 971
imp 3367 89
imp 3361 3368
imp 3369 89
= 169 1412
imp 3371 89
all 3372
imp 3373 89
imp 3374 900
= 3362 17
imp 3376 89
all 3377
imp 3378 89
imp 3379 940
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 37
imp 3370 3384
all 3385
all 3386
spec 1025 723 1577
spec 3387 364 3388
spec 3356 5 3389
spec 3333 112 3390
mp 3310 3391 1577
mp 1405 3392 1577
refl 364
law 3394
subst 2896 364 5 3393 3395
subst 3304 5 364 3396 1577
mp 3173 3289 3397
mp 3161 3398 1577
subst 3146 1 127 3399 1577
intro 3400
mp 2884 1577 1577
intro 3402
intro 3403
mp 2886 1577 3404
intro 3405
dne 3406
mp 2884 3401 3407
intro 3408
mp 1421 1577 1577
intro 3410
intro 3411
mp 2886 1577 3412
intro 3413
dne 3414
mp 1421 3409 3415
intro 3416
mp 2887 1577 1577
intro 3418
intro 3419
mp 2889 1577 3420
intro 3421
dne 3422
mp 2887 3417 3423
intro 3424
mp 1405 1577 1577
intro 3426
intro 3427
mp 2889 1577 3428
intro 3429
dne 3430
mp 1405 3425 3431
intro 3432
mp 2890 3433 1577
mp 3044 1577 3434
intro 3435
gen 3436
mp 2892 1577 3437
intro 3438
dne 3439
mp 2201 1577 3440
intro 3441
gen 3442
mp 2895 3141 3443
intro 3444
dne 3445
intro 3446
intro 3447
intro 3448
intro 3449
gen 3450
gen 3451
gen 3452
gen 3453
mp 2214 2875 3454
intro 3455
mp 2217 2755 3456
mp 2173 1577 3457
intro 3458
gen 3459
mp 1257 1577 3460
intro 3461
dne 3462
mp 2071 1577 3463
intro 3464
gen 3465
mp 1260 1946 3466
intro 3467
dne 3468
intro 3469
intro 3470
intro 3471
gen 3472
gen 3473
gen 3474
gen 3475
gen 3476
intro 3477
all 1285
imp 1207 89
all 1759
imp 3481 89
imp 3480 3482
spec 911 112 1577
spec 3483 5 3484
mp 1266 3485 1577
imp 1179 89
all 3487
imp 3488 89
= 840 318
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 307 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
all 3499
spec 335 519 1577
spec 3500 512 3501
spec 3489 1 3502
= 665 1201
imp 3504 89
all 3505
imp 3506 89
imp 1226 3507
imp 3507 1226
imp 3509 89
imp 3508 3510
= 1072 519
imp 3512 89
all 3513
imp 3514 89
= 562 6
imp 3516 89
all 3517
imp 3518 89
imp 186 3519
imp 3519 186
imp 3521 89
imp 3520 3522
imp 3523 89
imp 1275 3524
imp 788 3525
imp 2042 917
imp 2047 919
imp 3528 89
imp 3527 3529
imp 3530 89
imp 3531 932
imp 859 3532
all 3533
all 3534
spec 937 127 1577
spec 3535 1 3536
spec 1877 17 3537
spec 3526 512 3538
mp 3515 3539 1577
= 169 1151
imp 3541 89
all 3542
imp 3543 89
+ 1156 17
= 833 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
= 127 17
imp 1865 3553
= 127 168
imp 1870 3555
imp 3556 89
imp 3554 3557
imp 3558 89
* 563 840
s 3560
= 7 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 5
= 1332 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 1691
imp 3559 3575
imp 3552 3576
imp 2042 3577
imp 1421 2206
imp 2201 3579
imp 2188 3580
imp 2016 3581
all 3582
= 2097 833
imp 3584 89
all 3585
imp 3586 89
= 665 3561
imp 3588 89
all 3589
imp 3590 89
+ 3566 112
= 1332 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3034 758
= 5 561
imp 3039 3601
imp 3602 89
imp 3600 3603
imp 3604 89
imp 1484 2051
imp 3605 3606
imp 3599 3607
imp 3587 3608
all 3609
all 3610
imp 2988 2153
imp 2140 3612
imp 2131 3613
imp 2116 3614
all 3615
all 3616
all 3617
spec 3618 5 1577
spec 3611 1 3619
spec 3583 112 3620
spec 3578 17 3621
mp 765 3622 1577
mp 732 3623 1577
mp 1275 3624 1577
mp 2188 3625 1577
mp 1284 3540 3626
mp 3508 1577 1577
intro 3628
intro 3629
mp 3511 3627 3630
intro 3631
dne 3632
imp 1164 853
imp 2042 3634
spec 2444 5 1577
spec 3635 1 3636
mp 765 3637 1577
mp 732 3638 1577
mp 1226 3633 3639
mp 3507 1577 3640
intro 3641
gen 3642
mp 1635 3503 3643
intro 3644
dne 3645
intro 3646
imp 781 1145
imp 1145 781
imp 3649 89
imp 3648 3650
spec 3526 364 3538
mp 2328 3652 1577
mp 1284 3653 1577
mp 3649 1577 1577
intro 3655
intro 3656
mp 3651 3654 3657
intro 3658
dne 3659
mp 1145 3660 1577
mp 781 3647 3661
mp 1149 1577 3662
intro 3663
gen 3664
mp 3479 3486 3665
intro 3666
dne 3667
mp 1136 1577 3668
intro 3669
= 7 1141
imp 3671 89
all 3672
imp 3673 89
= 7 1038
imp 3675 89
all 3676
imp 3677 89
+ 1043 5
= 723 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
* 563 723
s 3687
= 169 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 17
= 833 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
= 7 3688
imp 3702 89
all 3703
imp 3704 89
+ 3693 5
= 833 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 3713 104
imp 3701 3714
* 1141 833
s 3716
= 169 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 17
= 840 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
= 7 3717
imp 3731 89
all 3732
imp 3733 89
+ 3722 5
= 840 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
imp 3742 104
imp 3730 3743
all 3744
= 169 2451
imp 3746 89
all 3747
imp 3748 89
+ 2456 17
= 1332 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
imp 2464 104
imp 3757 3758
all 3759
all 3760
= 1412 462
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 460 3766
imp 3767 89
= 1412 617
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 616 3773
imp 3774 89
imp 3775 104
imp 3768 3776
all 3777
all 3778
all 3779
spec 630 690 1577
spec 3780 519 3781
spec 3761 112 3782
spec 3745 1 3783
spec 3715 17 3784
* 6 723
s 3786
= 169 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 17
= 833 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
subst 3800 5 112 1577 1577
mp 3686 3785 3801
mp 1051 3802 1577
refl 1
law 3804
subst 900 1 17 3803 3805
imp 635 3519
spec 175 17 1577
spec 3807 127 3808
mp 2324 3809 1577
subst 3674 17 1 3806 3810
mp 1136 1577 3811
intro 3812
mp 1266 3670 3813
intro 3814
dne 3815
intro 3816
intro 3817
gen 3818
gen 3819
mp 1140 1577 3820
imp 781 1903
imp 788 1905
imp 3823 89
imp 3822 3824
imp 3825 89
imp 3826 89
all 3827
imp 816 89
imp 1226 104
imp 1231 194
imp 3831 89
imp 3830 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3829 3837
spec 911 127 1577
spec 3838 17 3839
mp 1609 3840 1577
imp 1226 1903
imp 1231 1905
imp 3843 89
imp 3842 3844
imp 3845 89
imp 3846 89
all 3847
= 17 364
imp 3849 89
imp 2896 89
imp 853 104
imp 859 194
imp 3853 89
imp 3852 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3851 3859
spec 911 364 1577
spec 3860 17 3861
mp 3850 3862 1577
imp 2377 89
all 3864
imp 1341 89
all 3866
imp 3867 89
= 1412 318
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 307 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
all 3878
spec 335 723 1577
spec 3879 690 3880
spec 3868 5 3881
= 364 127
imp 2464 89
all 3884
imp 1421 89
all 3886
imp 3887 89
= 1475 318
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 307 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
all 3898
spec 335 833 1577
spec 3899 723 3900
spec 3888 5 3901
= 512 364
= 364 112
imp 2016 3904
= 364 283
imp 2021 3906
imp 3907 89
imp 3905 3908
imp 3909 89
= 512 112
imp 2016 3911
= 512 283
imp 2021 3913
imp 3914 89
imp 3912 3915
imp 3916 89
= 519 127
imp 3587 3918
= 1397 364
imp 3920 89
all 3921
imp 3922 89
= 519 561
imp 3923 3924
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3587 1207
imp 3923 3121
imp 3930 89
imp 3929 3931
imp 3932 89
= 519 1
imp 3933 3934
imp 3928 3935
= 2815 840
imp 3937 89
all 3938
imp 3939 89
imp 3940 1206
= 2911 512
imp 3942 89
all 3943
imp 3944 89
imp 3945 3065
imp 3946 89
imp 3941 3947
imp 3948 89
imp 3940 816
= 1 563
imp 3945 3951
imp 3952 89
imp 3950 3953
imp 3954 89
imp 3955 104
imp 3949 3956
all 3957
= 665 1332
imp 3959 89
all 3960
imp 3961 89
imp 3962 917
= 2965 112
imp 3964 89
all 3965
imp 3966 89
imp 3967 919
imp 3968 89
imp 3963 3969
imp 3970 89
imp 3962 950
imp 3967 971
imp 3973 89
imp 3972 3974
imp 3975 89
imp 3976 104
imp 3971 3977
all 3978
all 3979
spec 1031 690 1577
spec 3980 112 3981
spec 3958 512 3982
spec 3936 364 3983
mp 3917 3984 1577
= 512 1
imp 2923 3986
= 512 193
imp 2928 3988
imp 3989 89
imp 3987 3990
imp 3991 89
= 169 1999
imp 3993 89
all 3994
imp 3995 89
+ 2004 17
= 1332 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
= 2097 840
imp 4005 89
all 4006
imp 4007 89
* 563 1332
s 4009
= 7 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 5
= 1412 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
= 7 2118
imp 4024 89
all 4025
imp 4026 89
+ 2123 5
= 1412 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 1728
imp 4023 4036
imp 2116 4037
imp 4008 4038
= 2815 1332
imp 4040 89
all 4041
imp 4042 89
* 1141 1412
s 4044
= 7 4045
imp 4046 89
all 4047
imp 4048 89
* 1 4045
+ 4050 5
= 1475 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
imp 1484 1654
imp 4058 4059
imp 2963 4060
imp 4043 4061
all 4062
* 283 1475
s 4064
= 7 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 5
= 1540 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 2988 37
imp 4078 4079
imp 3374 4080
imp 3360 4081
all 4082
all 4083
spec 4084 112 1577
spec 4063 17 4085
spec 4039 5 4086
mp 1997 4087 1577
mp 2449 4088 1577
mp 4004 4089 1577
= 127 1
imp 853 4091
= 127 193
imp 859 4093
imp 4094 89
imp 4092 4095
imp 4096 89
imp 1213 1610
imp 1218 1612
imp 4099 89
imp 4098 4100
imp 4101 89
imp 822 900
imp 828 940
imp 4104 89
imp 4103 4105
imp 4106 89
imp 4107 37
imp 2153 4108
imp 1997 759
= 1 283
imp 2136 4111
imp 4112 89
imp 4110 4113
imp 4114 89
imp 3132 766
imp 4115 4116
all 4117
imp 2909 900
imp 2915 940
imp 4120 89
imp 4119 4121
imp 4122 89
imp 4123 37
imp 3330 4124
all 4125
all 4126
spec 1025 519 1577
spec 4127 5 4128
spec 4118 1 4129
spec 4109 127 4130
= 2097 3175
imp 4132 89
all 4133
imp 4134 89
+ 3180 364
= 1475 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
= 665 4010
imp 4144 89
all 4145
imp 4146 89
+ 4015 112
= 1412 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4147 4153
imp 4154 89
imp 3229 2153
imp 3928 4156
imp 4155 4157
imp 4008 4158
= 562 4045
imp 4160 89
all 4161
imp 4162 89
+ 4050 127
= 1475 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
* 168 1540
s 4172
= 7 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 5
= 3239 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
imp 4186 4115
imp 3949 4187
imp 4171 4188
imp 4043 4189
all 4190
= 3311 1412
imp 4192 89
all 4193
imp 4194 89
* 1201 1475
s 4196
= 665 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 112
= 1540 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
= 3311 1332
imp 4211 89
all 4212
imp 4213 89
imp 4214 815
= 2965 519
imp 4216 89
all 4217
imp 4218 89
= 5 1141
imp 4219 4220
imp 4221 89
imp 4215 4222
imp 4223 89
* 168 3239
s 4225
= 7 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 5
= 3265 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 3330
imp 4224 4240
imp 4210 4241
imp 4195 4242
all 4243
all 4244
= 562 1475
imp 4246 89
all 4247
imp 4248 89
* 561 1540
s 4250
= 665 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 112
= 3239 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 562 1412
imp 4265 89
all 4266
imp 4267 89
imp 4268 1056
= 3362 127
imp 4270 89
all 4271
imp 4272 89
imp 4273 1062
imp 4274 89
imp 4269 4275
imp 4276 89
* 168 3265
s 4278
= 7 4279
imp 4280 89
all 4281
imp 4282 89
v n18
* 1 4279
+ 4285 5
= 4284 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4283 4291
imp 4292 89
imp 4293 3976
imp 4277 4294
imp 4264 4295
imp 4249 4296
all 4297
all 4298
all 4299
spec 4300 112 1577
spec 4245 5 4301
spec 4191 512 4302
spec 4159 127 4303
mp 1997 4304 1577
mp 4004 4305 1577
mp 3917 4306 1577
mp 4143 4307 1577
mp 4102 4131 4308
= 2097 4045
imp 4310 89
all 4311
imp 4312 89
+ 4050 364
= 1475 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4313 4319
imp 4320 89
= 364 17
imp 2144 4322
= 364 168
imp 2149 4324
imp 4325 89
imp 4323 4326
imp 4327 89
= 169 2118
imp 4329 89
all 4330
imp 4331 89
+ 2123 17
= 1412 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 1997 3911
imp 2136 3913
imp 4342 89
imp 4341 4343
imp 4344 89
= 7 4197
imp 4346 89
all 4347
imp 4348 89
+ 4202 5
= 1540 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 4107
imp 4345 4358
imp 4340 4359
imp 2116 4360
= 2097 1332
imp 4362 89
all 4363
imp 4364 89
* 563 1412
s 4366
= 665 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 112
= 1475 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4008 758
= 2911 364
imp 4382 89
all 4383
imp 4384 89
imp 4385 3601
imp 4386 89
imp 4381 4387
imp 4388 89
imp 2449 950
= 1397 112
imp 4391 89
all 4392
imp 4393 89
imp 4394 971
imp 4395 89
imp 4390 4396
imp 4397 89
imp 4186 4398
imp 4389 4399
imp 4380 4400
imp 4365 4401
all 4402
= 2815 1412
imp 4404 89
all 4405
imp 4406 89
* 1141 1475
s 4408
= 665 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 112
= 1540 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
imp 4043 1206
= 2965 512
imp 4424 89
all 4425
imp 4426 89
imp 4427 3065
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 4240
imp 4422 4432
imp 4407 4433
all 4434
all 4435
spec 4300 17 1577
spec 4436 1 4437
spec 4403 364 4438
spec 4361 127 4439
mp 2449 4440 1577
mp 2464 4441 1577
mp 4328 4442 1577
mp 4321 4443 1577
mp 4097 4309 4444
subst 950 5 1 4445 1928
subst 4035 1 5 4446 1577
mp 3757 4090 4447
refl 112
law 4449
subst 1207 112 17 4448 4450
subst 3992 17 112 4451 1577
mp 3910 3985 4452
mp 3903 1577 4453
intro 4454
gen 4455
mp 3885 3902 4456
intro 4457
dne 4458
mp 3883 1577 4459
intro 4460
gen 4461
mp 3865 3882 4462
intro 4463
dne 4464
intro 4465
= 562 1947
imp 4467 89
all 4468
imp 4469 89
imp 853 4470
imp 4470 853
imp 4472 89
imp 4471 4473
= 768 690
imp 4475 89
all 4476
imp 4477 89
= 2097 6
imp 4479 89
all 4480
imp 4481 89
imp 186 4482
imp 4482 186
imp 4484 89
imp 4483 4485
imp 4486 89
imp 4102 4487
imp 859 4488
imp 2144 917
imp 2149 919
imp 4491 89
imp 4490 4492
imp 4493 89
imp 4494 932
imp 2880 4495
all 4496
imp 2449 917
imp 4394 919
imp 4499 89
imp 4498 4500
imp 4501 89
imp 4502 932
imp 2928 4503
all 4504
all 4505
spec 937 512 1577
spec 4506 1 4507
spec 4497 112 4508
spec 4489 519 4509
mp 4478 4510 1577
mp 3846 4511 1577
mp 4472 1577 1577
intro 4513
intro 4514
mp 4474 4512 4515
intro 4516
dne 4517
mp 4470 4518 1577
mp 853 4466 4519
mp 1728 1577 4520
intro 4521
gen 4522
mp 3848 3863 4523
intro 4524
dne 4525
intro 4526
= 562 1201
imp 4528 89
all 4529
imp 4530 89
imp 1226 4531
imp 4531 1226
imp 4533 89
imp 4532 4534
= 784 519
imp 4536 89
all 4537
imp 4538 89
imp 1616 4487
imp 1231 4540
all 4497
spec 937 364 1577
spec 4542 1 4543
spec 3534 112 4544
spec 4541 512 4545
mp 4539 4546 1577
mp 3826 4547 1577
mp 4533 1577 1577
intro 4549
intro 4550
mp 4535 4548 4551
intro 4552
dne 4553
mp 4531 4554 1577
mp 1226 4527 4555
mp 1769 1577 4556
intro 4557
gen 4558
mp 3828 3841 4559
intro 4560
dne 4561
mp 37 1577 4562
intro 4563
imp 849 89
all 4565
imp 4566 89
= 1332 318
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 307 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
all 4577
spec 335 690 1577
spec 4578 519 4579
spec 4567 1 4580
imp 765 900
imp 772 940
imp 4583 89
imp 4582 4584
imp 4585 89
imp 4586 3851
imp 1213 900
imp 1218 940
imp 4589 89
imp 4588 4590
imp 4591 89
imp 2903 89
imp 4592 4593
all 4594
spec 954 364 1577
spec 4595 1 4596
spec 4587 17 4597
= 169 2364
imp 4599 89
all 4600
imp 4601 89
+ 2369 17
= 840 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 2042 4322
imp 2047 4324
imp 4612 89
imp 4611 4613
imp 4614 89
imp 3173 4586
imp 4615 4616
imp 4610 4617
imp 2144 4618
imp 2025 3606
imp 2012 4620
imp 1997 4621
all 4622
imp 3587 758
imp 3923 3601
imp 4625 89
imp 4624 4626
imp 4627 89
imp 4628 3612
imp 4155 4629
imp 4008 4630
all 4631
all 4632
= 562 1332
imp 4634 89
all 4635
imp 4636 89
imp 2116 1056
= 2911 127
imp 4639 89
all 4640
imp 4641 89
imp 4642 1062
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 4399
imp 2523 4647
imp 4637 4648
all 4649
all 4650
all 4651
spec 4652 5 1577
spec 4633 1 4653
spec 4623 127 4654
spec 4619 17 4655
mp 1213 4656 1577
mp 1179 4657 1577
mp 1616 4658 1577
mp 3599 4659 1577
mp 793 4598 4660
* 1201 840
s 4662
= 2815 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 512
= 1332 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
= 665 4663
imp 4677 89
all 4678
imp 4679 89
+ 4668 112
= 1332 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
* 1947 1332
s 4689
= 562 4690
imp 4691 89
all 4692
imp 4693 89
* 1 4690
+ 4695 127
= 1412 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4694 4701
imp 4702 89
= 7 4690
imp 4704 89
all 4705
imp 4706 89
+ 4695 5
= 1412 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4715 1903
imp 4703 4716
* 1960 1412
s 4718
= 169 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 17
= 1475 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
= 7 4719
imp 4733 89
all 4734
imp 4735 89
+ 4724 5
= 1475 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 104
imp 4732 4745
all 4746
= 169 4065
imp 4748 89
all 4749
imp 4750 89
+ 4070 17
= 1540 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4078 104
imp 4759 4760
all 4761
all 4762
= 3239 462
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 460 4768
imp 4769 89
= 3239 617
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 616 4775
imp 4776 89
imp 4777 104
imp 4770 4778
all 4779
all 4780
all 4781
spec 630 840 1577
spec 4782 833 4783
spec 4763 512 4784
spec 4747 17 4785
spec 4717 364 4786
* 6 1332
s 4788
= 562 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 127
= 1412 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
subst 4802 112 512 1577 1577
mp 4688 4787 4803
mp 4676 4804 1577
mp 3849 4661 4805
intro 4806
dne 4807
mp 1728 1577 4808
intro 4809
gen 4810
mp 3488 4581 4811
intro 4812
dne 4813
intro 4814
mp 1226 4815 4555
mp 1769 1577 4816
intro 4817
gen 4818
mp 3828 3841 4819
intro 4820
dne 4821
mp 37 1577 4822
intro 4823
mp 761 4564 4824
intro 4825
dne 4826
mp 37 1577 4827
intro 4828
all 794
spec 3838 5 3839
mp 761 4831 1577
imp 2042 3553
imp 2047 3555
imp 4834 89
imp 4833 4835
imp 4836 89
imp 4023 4586
imp 4837 4838
imp 4610 4839
imp 2144 4840
spec 4623 112 4654
spec 4841 17 4842
mp 1213 4843 1577
mp 1179 4844 1577
mp 777 4845 1577
mp 2012 4846 1577
mp 793 4598 4847
subst 4802 127 512 1577 1577
mp 4688 4787 4849
mp 4676 4850 1577
mp 3849 4848 4851
intro 4852
dne 4853
mp 1728 1577 4854
intro 4855
gen 4856
mp 3488 4581 4857
intro 4858
dne 4859
intro 4860
imp 777 3524
imp 1231 4862
spec 3534 17 4544
spec 4863 512 4864
mp 4539 4865 1577
mp 793 4866 1577
mp 3509 1577 1577
intro 4868
intro 4869
mp 3511 4867 4870
intro 4871
dne 4872
mp 3507 4873 1577
mp 1226 4861 4874
mp 1769 1577 4875
intro 4876
gen 4877
mp 4830 4832 4878
intro 4879
dne 4880
mp 37 1577 4881
intro 4882
subst 950 5 127 1577 1928
subst 1903 127 5 4884 1577
mp 37 1577 4885
intro 4886
mp 761 4883 4887
intro 4888
dne 4889
mp 37 1577 4890
intro 4891
mp 1609 4829 4892
intro 4893
dne 4894
intro 4895
intro 4896
intro 4897
intro 4898
gen 4899
gen 4900
gen 4901
mp 1186 3821 4902
intro 4903
intro 4904
mp 1125 1577 1577
intro 4906
intro 4907
mp 1127 1577 4908
intro 4909
dne 4910
mp 1125 4905 4911
intro 4912
mp 1099 1577 1577
intro 4914
intro 4915
mp 1127 1577 4916
intro 4917
dne 4918
mp 1099 4913 4919
intro 4920
mp 1128 4921 1577
intro 4922
mp 1088 1577 1577
intro 4924
intro 4925
mp 1090 1577 4926
intro 4927
dne 4928
mp 1088 4923 4929
intro 4930
mp 528 1577 1577
intro 4932
intro 4933
mp 1090 1577 4934
intro 4935
dne 4936
mp 528 4931 4937
intro 4938
mp 1091 4939 1577
intro 4940
intro 4941
intro 4942
intro 4943
gen 4944
gen 4945
gen 4946
gen 4947
gen 4948
gen 4949
gen 4950
mp 1200 3478 4951
intro 4952
imp 916 89
mp 1004 1577 1577
intro 4955
intro 4956
mp 1006 1577 4957
intro 4958
dne 4959
mp 132 4960 1577
subst 900 1 168 4961 3805
mp 920 1577 1577
intro 4963
intro 4964
mp 922 1577 4965
intro 4966
dne 4967
mp 132 4968 1577
subst 782 168 1 4962 4969
intro 4970
= 562 5
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4976 363
spec 898 17 1577
spec 4977 112 4978
mp 4954 4979 1577
mp 132 4971 4980
mp 104 1577 4981
intro 4982
mp 1003 1577 1577
intro 4984
intro 4985
mp 1006 1577 4986
intro 4987
dne 4988
mp 916 4989 1577
subst 900 1 17 4990 3805
mp 918 1577 1577
intro 4992
intro 4993
mp 922 1577 4994
intro 4995
dne 4996
mp 916 4997 1577
subst 782 17 1 4991 4998
mp 104 1577 4999
intro 5000
mp 4954 4983 5001
intro 5002
dne 5003
intro 5004
intro 5005
gen 5006
gen 5007
gen 5008
gen 5009
mp 1032 4953 5010
intro 5011
= 168 6
inj 17 5
law 5014
imp 1586 987
imp 759 989
imp 4975 991
imp 5018 89
imp 5017 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
= 168 193
imp 1586 5025
= 168 0
imp 759 5027
= 168 1
imp 4975 5029
imp 5030 89
imp 5028 5031
imp 5032 89
imp 5033 89
imp 5026 5034
imp 5035 89
= 283 6
imp 511 5037
= 283 0
imp 758 5039
= 2097 17
imp 5041 89
all 5042
imp 5043 89
= 283 5
imp 5044 5045
imp 5046 89
imp 5040 5047
imp 5048 89
imp 5049 89
imp 5038 5050
imp 5051 89
imp 511 940
imp 758 191
imp 5044 900
imp 5055 89
imp 5054 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
= 283 1
imp 5061 5062
imp 5052 5063
imp 1103 919
imp 3849 958
= 2815 112
imp 5067 89
all 5068
imp 5069 89
imp 5070 917
imp 5071 89
imp 5066 5072
imp 5073 89
imp 5074 89
imp 5065 5075
imp 5076 89
imp 1103 971
imp 3849 191
imp 5070 950
imp 5080 89
imp 5079 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 5086 104
imp 5077 5087
all 5088
imp 1865 919
= 17 512
imp 5091 958
= 3311 112
imp 5093 89
all 5094
imp 5095 89
imp 5096 917
imp 5097 89
imp 5092 5098
imp 5099 89
imp 5100 89
imp 5090 5101
imp 5102 89
imp 1865 971
imp 5091 191
imp 5096 950
imp 5106 89
imp 5105 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
imp 5112 104
imp 5103 5113
all 5114
all 5115
spec 985 112 1577
spec 5116 1 5117
spec 5089 168 5118
spec 5064 6 5119
= 562 364
imp 5121 89
all 5122
imp 5123 89
imp 5124 759
= 1072 127
imp 5126 89
all 5127
imp 5128 89
imp 5129 4111
imp 5130 89
imp 5125 5131
imp 5132 89
= 283 193
imp 1095 5134
imp 1207 5039
imp 3048 5062
imp 5137 89
imp 5136 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5133 5143
imp 781 987
imp 816 989
imp 3073 991
imp 5147 89
imp 5146 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 1691 5153
all 5154
spec 1001 112 1577
spec 5155 17 5156
spec 5144 1 5157
mp 1007 5158 1577
mp 5036 5120 5159
imp 1095 5025
imp 1207 5027
imp 3048 5029
imp 5163 89
imp 5162 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 1080 5169
spec 5155 5 5156
spec 5170 1 5171
mp 1020 5172 1577
mp 5024 5160 5173
mp 5013 5015 5174
intro 5175
intro 5176
gen 5177
gen 5178
gen 5179
gen 5180
mp 1026 5012 5181
intro 5182
imp 740 89
= 665 168
imp 5185 89
all 5186
imp 5187 89
mp 941 1577 1577
intro 5189
intro 5190
mp 943 1577 5191
intro 5192
dne 5193
mp 117 5194 1577
subst 900 1 6 5195 3805
= 6 17
imp 5197 989
= 6 6
imp 5188 5199
imp 5200 89
imp 5198 5201
imp 5202 89
s 168
+ 5204 1
= 5205 112
imp 5206 89
all 5207
imp 5208 89
s 6
= 6 5210
imp 5209 5211
= 665 112
imp 5213 89
all 5214
imp 5215 89
spec 181 17 1577
= 562 283
imp 5218 89
all 5219
imp 5220 89
imp 927 4975
imp 5221 5222
imp 108 3048
imp 5044 5224
all 5225
spec 125 168 1577
spec 5226 6 5227
spec 5223 17 5228
mp 5188 5229 1577
= 169 5204
imp 5231 89
all 5232
imp 5233 89
s 283
= 665 5235
imp 5236 89
all 5237
imp 5238 89
+ 5235 1
= 5240 5
imp 5241 89
all 5242
imp 5243 89
imp 5244 927
imp 5239 5245
= 562 17
imp 5247 89
all 5248
imp 5249 89
imp 108 4975
imp 5250 5251
all 5252
spec 125 6 1577
spec 5253 5210 5254
spec 5246 17 5255
spec 102 6 1577
mp 5234 5256 5257
mp 5209 5258 1577
mp 740 5230 5259
mp 5216 5217 5260
intro 5261
dne 5262
intro 5263
mp 5212 1577 5264
imp 1903 89
imp 4975 5266
spec 189 17 1577
spec 5267 6 5268
mp 5188 5269 1577
refl 6
law 5271
subst 971 6 17 1577 5272
mp 1838 5270 5273
intro 5274
dne 5275
intro 5276
mp 5198 1577 5277
intro 5272
mp 5200 5278 5279
intro 5280
mp 5203 5265 5281
intro 5282
subst 5036 6 1 5196 5283
intro 5284
spec 3807 5 3808
mp 117 5286 1577
mp 5188 5285 5287
intro 5288
imp 927 89
imp 5290 264
spec 898 5 1577
spec 5291 17 5292
mp 5184 5293 1577
mp 117 5289 5294
mp 998 1577 5295
intro 5296
mp 939 1577 1577
intro 5298
intro 5299
mp 943 1577 5300
intro 5301
dne 5302
mp 740 5303 1577
subst 900 1 5 5304 3805
imp 917 989
= 665 17
imp 5307 89
all 5308
imp 5309 89
= 6 5
imp 5310 5311
imp 5312 89
imp 5306 5313
imp 5314 89
imp 740 5199
mp 5316 1577 5279
imp 782 89
imp 927 5318
spec 189 5 1577
spec 5319 17 5320
mp 740 5321 1577
mp 917 5322 1577
intro 5323
dne 5324
intro 5325
mp 5306 1577 5326
= 169 17
imp 5328 89
all 5329
imp 5330 89
spec 181 5 1577
imp 635 927
imp 916 5333
spec 5253 17 5254
spec 5334 5 5335
mp 740 5336 1577
= 113 283
imp 5338 89
all 5339
imp 5340 89
= 128 561
imp 5342 89
all 5343
imp 5344 89
imp 4975 635
imp 5345 5346
imp 108 1280
imp 1680 5348
all 5349
spec 125 17 1577
spec 5350 168 5351
spec 5347 5 5352
spec 102 17 1577
mp 5341 5353 5354
mp 5310 5355 1577
mp 117 5337 5356
mp 5331 5332 5357
intro 5358
dne 5359
intro 5360
mp 5312 5327 5361
intro 5362
mp 5315 5317 5363
intro 5364
subst 5036 5 1 5305 5365
mp 998 1577 5366
intro 5367
mp 5184 5297 5368
intro 5369
dne 5370
intro 5371
gen 5372
gen 5373
gen 5374
mp 1002 5183 5375
intro 5376
imp 957 89
mp 963 1577 1577
subst 900 1 17 5379 3805
subst 782 17 1 5380 5379
intro 5381
imp 1769 89
imp 4091 89
imp 5384 3048
imp 1280 5385
spec 210 112 1577
spec 5386 17 5387
mp 132 5388 4980
subst 1207 112 17 1577 4450
mp 957 1577 5390
intro 5391
mp 5383 5389 5392
mp 963 5382 5393
mp 104 1577 5394
intro 5395
mp 957 1577 1577
subst 900 1 0 5397 3805
subst 782 0 1 5398 5397
mp 104 1577 5399
intro 5400
mp 5378 5396 5401
intro 5402
dne 5403
mp 104 1577 5404
intro 5405
mp 916 1577 1577
subst 900 1 168 5407 3805
subst 782 168 1 5408 5407
mp 104 1577 5409
intro 5410
mp 4954 5406 5411
intro 5412
dne 5413
intro 5414
mp 974 1577 1577
intro 5416
intro 5417
mp 976 1577 5418
intro 5419
dne 5420
mp 974 5415 5421
intro 5422
mp 973 1577 1577
intro 5424
intro 5425
mp 976 1577 5426
intro 5427
dne 5428
mp 973 5423 5429
intro 5430
mp 977 1577 1577
intro 5432
intro 5433
mp 979 1577 5434
intro 5435
dne 5436
mp 977 5431 5437
intro 5438
mp 972 1577 1577
intro 5440
intro 5441
mp 979 1577 5442
intro 5443
dne 5444
mp 972 5439 5445
intro 5446
mp 980 5447 1577
intro 5448
mp 964 1577 1577
intro 5450
intro 5451
mp 966 1577 5452
intro 5453
dne 5454
mp 964 5449 5455
intro 5456
mp 959 1577 1577
intro 5458
intro 5459
mp 966 1577 5460
intro 5461
dne 5462
mp 959 5457 5463
intro 5464
mp 967 1577 1577
intro 5466
intro 5467
mp 969 1577 5468
intro 5469
dne 5470
mp 967 5465 5471
intro 5472
mp 956 1577 1577
intro 5474
intro 5475
mp 969 1577 5476
intro 5477
dne 5478
mp 956 5473 5479
intro 5480
mp 970 5481 1577
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
gen 5487
mp 986 5377 5488
intro 5489
mp 5188 5269 5287
subst 900 1 17 1577 3805
subst 1903 1 6 5195 5492
mp 1838 5491 5493
intro 5494
intro 5495
mp 117 5496 5294
mp 951 1577 5497
intro 5498
subst 1594 5 1 5305 5322
mp 951 1577 5500
intro 5501
mp 5184 5499 5502
intro 5503
dne 5504
intro 5505
gen 5506
gen 5507
gen 5508
mp 955 5490 5509
intro 5510
imp 379 89
= 193 1
imp 379 5513
= 193 193
imp 108 5515
imp 5516 89
imp 5514 5517
imp 5518 89
spec 945 193 1577
spec 181 1 1577
imp 121 186
imp 740 5522
imp 108 927
imp 5310 5524
all 5525
spec 125 193 1577
spec 5526 5 5527
spec 5523 1 5528
mp 379 5529 1577
mp 108 5530 1577
mp 180 5521 5531
intro 5532
dne 5533
intro 5534
mp 5514 1577 5535
refl 193
law 5537
intro 5538
mp 5516 5536 5539
intro 5540
mp 5519 5520 5541
intro 5542
intro 5543
spec 898 1 1577
spec 897 5 5545
mp 5512 5546 1577
mp 108 5544 5547
mp 947 1577 5548
intro 5549
= 1 1
imp 379 5551
= 1 193
imp 108 5553
imp 5554 89
imp 5552 5555
imp 5556 89
spec 945 1 1577
intro 3805
mp 5552 1577 5559
mp 5554 5560 5535
intro 5561
mp 5557 5558 5562
intro 5563
mp 947 1577 5564
intro 5565
mp 5512 5550 5566
intro 5567
dne 5568
gen 5569
gen 5570
mp 949 5511 5571
intro 5572
= 7 168
imp 5574 89
all 5575
imp 5576 89
subst 950 5 168 4969 1928
s 561
+ 5579 1
= 5580 6
imp 5581 89
all 5582
imp 5583 89
imp 4975 5584
spec 175 168 1577
spec 5585 1 5586
mp 927 5587 1577
subst 5577 168 5 5578 5588
intro 5589
mp 928 1577 5590
= 5240 6
imp 5592 89
all 5593
imp 5594 89
imp 5584 4975
spec 252 168 1577
spec 5596 1 5597
subst 5577 5 168 4969 1577
mp 5595 5598 5599
intro 5600
mp 929 5591 5601
intro 5602
intro 5603
mp 132 5604 4980
mp 932 1577 5605
intro 5606
subst 950 5 17 4998 1928
spec 5226 1 5227
spec 5252 193 5609
mp 927 5610 1577
spec 102 1 1577
mp 102 5611 5612
subst 5577 17 5 5608 5613
intro 5614
mp 928 1577 5615
imp 1280 4975
imp 5124 5617
spec 5226 112 5227
spec 5618 1 5619
mp 916 5620 1577
mp 635 5621 1577
intro 5622
mp 929 5616 5623
intro 5624
mp 932 1577 5625
intro 5626
mp 4954 5607 5627
intro 5628
dne 5629
intro 5630
intro 5631
gen 5632
gen 5633
gen 5634
gen 5635
mp 938 5573 5636
intro 5637
spec 337 1 1577
= 216 168
imp 5640 89
all 5641
imp 5642 89
= 216 283
imp 5644 89
all 5645
imp 5646 89
imp 927 229
imp 5647 5648
imp 108 229
imp 225 5650
all 5651
spec 125 51 1577
spec 5652 6 5653
spec 5649 1 5654
= 2 17
imp 5656 89
all 5657
imp 5658 89
imp 97 220
spec 175 0 1577
spec 5660 5 5661
spec 97 5 1577
mp 5659 5662 5663
mp 5643 5655 5664
mp 186 5665 1577
mp 229 5639 5666
imp 1586 782
imp 635 789
imp 5669 89
imp 5668 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
spec 5673 1 1577
subst 950 5 193 1577 1928
imp 121 5515
imp 423 5513
imp 635 186
imp 1011 5680
spec 5526 17 5527
spec 5681 1 5682
mp 423 5683 1577
mp 121 5684 1577
mp 180 5521 5685
intro 5686
dne 5687
intro 5688
mp 5679 1577 5689
mp 5678 5690 5539
intro 5691
subst 1020 193 5 5677 5692
mp 906 5676 5693
intro 5694
intro 5695
imp 3519 635
spec 252 17 1577
spec 5697 1 5698
subst 4975 5 193 1577 1577
mp 1846 5699 5700
mp 121 5696 5701
mp 5675 1577 5702
intro 5703
gen 5704
mp 196 5667 5705
intro 5706
dne 5707
intro 5708
imp 5318 927
imp 121 5710
spec 210 5 1577
spec 5711 1 5712
mp 108 5713 5547
subst 950 5 1 1577 1928
mp 900 1577 5715
intro 5716
mp 187 5714 5717
mp 186 5709 5718
mp 909 1577 5719
intro 5720
spec 907 1 1577
mp 5557 5722 5562
intro 5723
mp 909 1577 5724
intro 5725
mp 5512 5721 5726
intro 5727
dne 5728
intro 5729
gen 5730
gen 5731
mp 912 5638 5732
intro 5733
imp 204 89
spec 559 1 1577
spec 558 5 5736
mp 5735 5737 1577
mp 186 1577 5738
intro 5739
dne 5740
intro 5741
gen 5742
gen 5743
mp 899 5734 5744
intro 5745
imp 5577 812
all 5747
imp 1132 880
all 5749
all 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5748 5757
imp 890 5758
all 5759
= 7 0
imp 5761 89
all 5762
imp 5763 89
imp 699 1285
imp 5765 89
imp 5766 89
imp 1275 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 1266 5775
imp 5776 89
imp 1265 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5764 5782
all 5783
= 169 0
imp 5785 89
all 5786
imp 5787 89
imp 1179 1236
imp 5789 89
imp 5790 89
imp 1222 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 1209 5799
imp 5800 89
imp 1208 5801
imp 5802 89
imp 325 5803
imp 5788 5804
all 5805
all 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5784 5813
ind 890
= 0 318
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 307 5820
imp 5821 89
imp 5822 809
imp 5788 5823
all 5824
all 5825
imp 5826 89
all 5827
imp 5828 89
spec 5811 0 1577
* 168 0
s 5831
= 7 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 5
= 0 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 5779
imp 5788 5846
all 5847
all 5848
spec 5827 0 1577
= 665 0
imp 5851 89
all 5852
imp 5853 89
imp 97 927
imp 5854 5855
spec 5253 0 5254
spec 5856 5 5857
mp 5788 5858 1577
mp 5659 5859 5663
mp 5331 5332 5860
intro 5861
dne 5862
intro 5863
intro 5864
gen 5865
gen 5866
mp 5849 5850 5867
intro 5868
mp 5829 5830 5869
intro 5870
intro 5871
mp 5814 5815 5872
imp 5803 89
all 5874
imp 5875 89
imp 287 5876
spec 5877 1 1577
= 25 168
imp 5879 89
all 5880
imp 5881 89
spec 5523 6 5528
mp 379 5883 1577
spec 102 5 1577
mp 5882 5884 5885
mp 5577 5878 5886
intro 5887
gen 5888
mp 814 1577 5889
imp 1341 2885
imp 5891 89
imp 5892 89
imp 1405 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 1391 5901
imp 5902 89
imp 2897 5903
imp 5904 89
imp 325 5905
imp 1149 5906
all 5907
all 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 5 690
imp 5916 2903
imp 5916 89
imp 2909 766
imp 2915 773
imp 5920 89
imp 5919 5921
imp 5922 89
imp 1421 2933
imp 5924 89
imp 5925 89
imp 5923 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5918 5934
imp 5935 89
imp 5917 5936
imp 5937 89
imp 325 5938
imp 1205 5939
all 5940
all 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 1660 5791
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 1653 5956
imp 5957 89
imp 1652 5958
imp 5959 89
imp 5960 89
all 5961
= 665 283
imp 5963 89
all 5964
imp 5965 89
imp 879 89
all 5967
imp 5968 89
imp 1264 5969
spec 5970 17 1577
spec 92 168 1577
mp 5966 5971 5972
imp 1484 3002
imp 5974 89
imp 5975 89
imp 2973 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 2959 5984
imp 5985 89
imp 2958 5986
imp 5987 89
imp 325 5988
imp 1951 5989
all 5990
all 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
= 665 2099
imp 5999 89
all 6000
imp 6001 89
+ 2104 112
= 17 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 528 325
imp 1213 6011
all 6012
all 6013
imp 6014 89
imp 6010 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
* 1201 5
s 6023
= 665 6024
imp 6025 89
all 6026
imp 6027 89
* 1 6024
+ 6029 112
= 17 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6028 6035
imp 6036 89
imp 822 700
all 6038
all 6039
imp 6040 89
imp 6037 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 732 325
imp 683 6050
all 6051
all 6052
imp 6053 89
imp 679 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
all 6062
= 833 692
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 689 6068
imp 6069 89
imp 6070 325
imp 683 6071
all 6072
all 6073
imp 6074 89
imp 679 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
all 6083
all 6084
spec 715 17 1577
spec 6085 5 6086
spec 6063 112 6087
spec 6049 1 6088
= 5 833
imp 6090 3133
imp 6090 89
imp 3374 766
imp 3379 773
imp 6094 89
imp 6093 6095
imp 6096 89
= 7 1332
imp 6098 89
all 6099
imp 6100 89
imp 6101 782
= 2965 5
imp 6103 89
all 6104
imp 6105 89
imp 6106 789
imp 6107 89
imp 6102 6108
imp 6109 89
imp 6110 89
imp 2988 6111
imp 6112 89
imp 6113 89
imp 6097 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6092 6122
imp 6123 89
imp 6091 6124
imp 6125 89
imp 325 6126
imp 1968 6127
all 6128
all 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
= 5 840
= 1 833
imp 6137 6138
imp 6137 89
= 169 1475
imp 6141 89
all 6142
imp 6143 89
imp 6144 766
+ 1475 1
= 6146 17
imp 6147 89
all 6148
imp 6149 89
imp 6150 773
imp 6151 89
imp 6145 6152
imp 6153 89
= 7 1412
imp 6155 89
all 6156
imp 6157 89
imp 6158 782
= 3362 5
imp 6160 89
all 6161
imp 6162 89
imp 6163 789
imp 6164 89
imp 6159 6165
imp 6166 89
imp 6167 89
imp 4186 6168
imp 6169 89
imp 6170 89
imp 6154 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6140 6179
imp 6180 89
imp 6139 6181
imp 6182 89
imp 325 6183
imp 2088 6184
all 6185
all 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 2224 6126
imp 1968 6194
all 6195
all 6196
imp 6197 89
all 6198
imp 6199 89
spec 6191 5 1577
spec 6198 1 1577
= 17 833
imp 6203 3133
imp 6203 89
imp 3374 1610
imp 3379 1612
imp 6207 89
imp 6206 6208
imp 6209 89
imp 6210 6114
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6205 6218
imp 6219 89
imp 6204 6220
imp 6221 89
imp 1118 6222
imp 2144 6223
imp 732 6183
imp 1395 6225
all 6226
spec 6227 5 1577
spec 6224 1 6228
mp 1213 6229 1577
imp 732 2038
imp 1395 6231
all 6232
all 6233
imp 1179 528
imp 2909 6235
all 6236
all 6237
imp 624 1118
imp 2144 6239
imp 6238 6240
imp 849 699
imp 2963 6242
all 6243
all 6244
imp 2038 732
imp 1395 6246
imp 6245 6247
all 6248
imp 1341 732
imp 511 6250
all 6251
all 6252
imp 528 1179
imp 740 6254
imp 6253 6255
all 6256
all 6257
= 833 521
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 518 6263
imp 6264 89
imp 1421 6265
imp 511 6266
all 6267
all 6268
= 690 643
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 641 6274
imp 6275 89
imp 6276 849
imp 740 6277
imp 6269 6278
all 6279
all 6280
all 6281
imp 1484 528
imp 511 6283
all 6284
all 6285
imp 747 1341
imp 740 6287
imp 6286 6288
all 6289
all 6290
all 6291
all 6292
= 1540 725
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 722 6298
imp 6299 89
imp 6300 528
imp 511 6301
all 6302
all 6303
imp 747 2606
imp 740 6305
imp 6304 6306
all 6307
all 6308
all 6309
all 6310
all 6311
spec 756 512 1577
spec 6312 364 6313
spec 6293 112 6314
spec 6282 17 6315
spec 6258 519 6316
spec 6249 5 6317
spec 6241 1 6318
mp 6234 6319 1577
mp 1213 6320 1577
mp 325 6321 1577
mp 528 6230 6322
intro 6323
= 25 690
imp 6325 89
all 6326
imp 6327 89
spec 5711 519 5712
imp 1846 121
spec 252 5 1577
spec 6330 519 6331
mp 1951 6332 1577
mp 6328 6329 6333
mp 1391 6334 1577
mp 1213 6324 6335
mp 5988 1577 6336
intro 6337
imp 6138 2956
imp 6138 89
imp 3374 37
imp 3379 1838
imp 6342 89
imp 6341 6343
imp 6344 89
imp 6101 1903
imp 6106 1905
imp 6347 89
imp 6346 6348
imp 6349 89
imp 6350 89
imp 2988 6351
imp 6352 89
imp 6353 89
imp 6345 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6340 6362
imp 6363 89
imp 6339 6364
imp 6365 89
subst 950 5 519 1577 1928
= 690 833
imp 6368 3133
imp 6368 89
= 833 5
imp 3374 6371
= 833 6
imp 3379 6373
imp 6374 89
imp 6372 6375
imp 6376 89
imp 6377 6114
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6370 6385
imp 6386 89
imp 6369 6387
imp 6388 89
* 1947 112
s 6390
= 7 6391
imp 6392 89
all 6393
imp 6394 89
* 1 6391
+ 6396 5
= 127 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6395 6402
imp 6403 89
= 2097 6391
imp 6405 89
all 6406
imp 6407 89
+ 6396 364
= 127 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
* 1960 127
s 6417
= 2815 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 512
= 364 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
= 7 6418
imp 6432 89
all 6433
imp 6434 89
+ 6423 5
= 364 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
= 364 1
imp 6443 6444
imp 6431 6445
* 2080 364
s 6447
= 169 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 17
= 512 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
= 7 6448
imp 6462 89
all 6463
imp 6464 89
+ 6453 5
= 512 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 104
imp 6461 6474
all 6475
= 169 2480
imp 6477 89
all 6478
imp 6479 89
+ 2485 17
= 519 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 2493 104
imp 6488 6489
all 6490
all 6491
= 690 462
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 460 6497
imp 6498 89
= 690 617
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 616 6504
imp 6505 89
imp 6506 104
imp 6499 6507
all 6508
all 6509
all 6510
spec 630 112 1577
spec 6511 17 6512
spec 6492 519 6513
spec 6476 127 6514
spec 6446 1 6515
mp 6416 6516 1577
= 169 425
imp 6518 89
all 6519
imp 6520 89
* 1 425
+ 6522 17
= 364 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
subst 6530 5 519 1577 1577
mp 6404 6517 6531
subst 6389 127 1 6532 1577
subst 6366 519 5 6367 6533
mp 5988 1577 6534
intro 6535
mp 1391 6338 6536
intro 6537
dne 6538
intro 6539
intro 6540
gen 6541
gen 6542
mp 5992 6202 6543
intro 6544
mp 6200 6201 6545
intro 6546
intro 6547
mp 6014 1577 1577
intro 6549
intro 6550
mp 6016 1577 6551
intro 6552
dne 6553
mp 6014 6548 6554
intro 6555
mp 6010 1577 1577
intro 6557
intro 6558
mp 6016 1577 6559
intro 6560
dne 6561
mp 6010 6556 6562
intro 6563
mp 6017 6564 1577
mp 6193 1577 6565
intro 6566
gen 6567
mp 6019 1577 6568
intro 6569
dne 6570
mp 6136 1577 6571
intro 6572
gen 6573
mp 6022 6089 6574
intro 6575
dne 6576
mp 5998 1577 6577
intro 6578
gen 6579
mp 5962 5973 6580
intro 6581
dne 6582
mp 5948 1577 6583
intro 6584
gen 6585
mp 885 1577 6586
intro 6587
dne 6588
mp 5915 1577 6589
intro 6590
gen 6591
mp 888 5890 6592
intro 6593
dne 6594
intro 6595
intro 6596
gen 6597
mp 5760 5873 6598
gen 6599
gen 6600
gen 6601
gen 6602
mp 895 5746 6603
intro 6604
imp 1118 89
all 6606
spec 1636 5 1649
= 169 1105
imp 6609 89
all 6610
imp 6611 89
+ 1110 17
= 690 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
= 169 384
imp 6621 89
all 6622
imp 6623 89
+ 2396 17
= 512 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
* 561 512
s 6633
= 169 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 519 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 7 6634
imp 6648 89
all 6649
imp 6650 89
+ 6639 5
= 519 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6651 6657
imp 6658 89
imp 6659 104
imp 6647 6660
* 563 519
s 6662
= 169 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 17
= 690 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
= 7 6663
imp 6677 89
all 6678
imp 6679 89
+ 6668 5
= 690 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6688 104
imp 6676 6689
all 6690
imp 2650 104
imp 1794 6692
all 6693
all 6694
= 833 462
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 460 6700
imp 6701 89
= 833 617
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 616 6707
imp 6708 89
imp 6709 104
imp 6702 6710
all 6711
all 6712
all 6713
spec 630 364 1577
spec 6714 127 6715
spec 6695 17 6716
spec 6691 1 6717
spec 6661 5 6718
imp 3686 6659
imp 5124 6720
imp 1179 699
imp 683 6722
all 6723
spec 6724 17 1577
spec 6721 1 6725
mp 916 6726 1577
mp 1118 6727 1577
mp 2404 6719 6728
mp 6632 6729 1577
subst 3686 1 5 6730 1577
mp 6620 1577 6731
intro 6732
gen 6733
mp 6607 6608 6734
intro 6735
dne 6736
intro 6737
intro 6738
intro 6739
gen 6740
gen 6741
gen 6742
gen 6743
gen 6744
gen 6745
gen 6746
mp 757 6605 6747
intro 6748
imp 363 268
imp 229 6750
all 6751
+ 364 17
+ 6753 1
= 6754 5
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
imp 6761 89
imp 229 6762
imp 6763 89
imp 6764 89
all 6765
+ 512 112
+ 6767 1
= 6768 5
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 271 6773
imp 6774 89
imp 6775 89
imp 229 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
spec 281 113 1577
spec 6781 5 6782
imp 765 6050
all 6784
all 6785
imp 6786 89
imp 1993 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 699 650
imp 683 6796
all 6797
all 6798
imp 6799 89
all 6800
= 8 364
imp 6802 89
all 6803
imp 6804 89
imp 6805 268
imp 229 6806
all 6807
imp 732 650
imp 765 6809
all 6810
all 6811
imp 6812 89
all 6813
imp 6814 89
imp 788 6815
imp 6808 6816
imp 229 6817
imp 1179 650
imp 511 6819
all 6820
all 6821
imp 6822 89
all 6823
imp 6824 89
imp 1231 6825
imp 271 6826
imp 229 6827
all 6828
= 840 521
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 518 6834
imp 6835 89
imp 6836 650
imp 511 6837
all 6838
all 6839
imp 6840 89
all 6841
imp 6842 89
imp 859 6843
imp 271 6844
imp 229 6845
all 6846
all 6847
spec 663 127 1577
spec 6848 112 6849
spec 6829 17 6850
spec 6818 1 6851
mp 229 6852 1577
mp 6752 6853 1577
= 1072 6753
imp 6855 89
all 6856
imp 6857 89
= 784 6767
imp 6859 89
all 6860
imp 6861 89
imp 6772 788
imp 6862 6863
imp 108 1231
imp 772 6865
all 6866
+ 127 5
spec 125 127 1577
spec 6867 6868 6869
spec 6864 1 6870
= 6868 6868
spec 6856 5 1577
refl 6868
law 6874
mp 6872 6873 6875
intro 6876
mp 6858 6871 6877
mp 6758 6878 1577
mp 1280 6854 6879
imp 1179 325
imp 1213 6881
all 6882
all 6883
imp 6884 89
imp 2112 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
* 563 112
s 6894
= 562 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 127
= 5 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
= 127 2031
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 2029 6913
imp 6914 89
= 112 2031
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 2029 6920
imp 6921 89
imp 6915 6922
imp 765 6923
all 6924
all 6925
imp 6926 89
imp 6908 6927
imp 6928 89
imp 6929 89
all 6930
imp 6805 416
imp 229 6932
all 6933
imp 2332 497
imp 229 6935
all 6936
* 1141 127
s 6938
= 169 6939
imp 6940 89
all 6941
imp 6942 89
* 1 6939
+ 6944 17
= 5 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6943 6950
imp 6951 89
= 364 521
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 518 6957
imp 6958 89
imp 6959 535
imp 1213 6960
all 6961
all 6962
imp 6963 89
imp 6952 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 264 6969
imp 6937 6970
imp 493 6971
imp 264 368
imp 229 6973
all 6974
= 5 6625
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6624 6980
imp 6981 89
= 512 692
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 689 6987
imp 6988 89
= 112 692
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 689 6994
imp 6995 89
imp 6989 6996
imp 511 6997
all 6998
all 6999
imp 7000 89
imp 6982 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 363 7006
imp 6975 7007
imp 359 7008
all 7009
spec 551 1 1577
spec 550 5 7011
spec 7010 112 7012
spec 6972 17 7013
mp 225 7014 1577
mp 6934 7015 1577
= 6768 17
imp 7017 89
all 7018
imp 7019 89
= 113 6767
imp 7021 89
all 7022
imp 7023 89
+ 519 127
= 128 7025
imp 7026 89
all 7027
imp 7028 89
+ 7025 1
= 7030 5
imp 7031 89
all 7032
imp 7033 89
imp 7034 635
imp 7029 7035
spec 5350 6753 5351
spec 7036 5 7037
+ 17 364
= 7039 6753
spec 7022 364 1577
+ 1 112
= 113 7042
spec 15 17 1577
spec 7043 364 7044
mp 7040 7041 7045
intro 7046
mp 7024 7038 7047
mp 7020 7048 1577
mp 117 7016 7049
= 2815 6024
imp 7051 89
all 7052
imp 7053 89
+ 6029 512
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 849 325
imp 822 7063
all 7064
all 7065
imp 7066 89
imp 7062 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
spec 7073 1 1577
imp 732 6922
imp 765 7077
all 7078
all 7079
imp 7080 89
imp 6908 7081
imp 7082 89
spec 6888 17 1577
mp 6908 1577 1577
= 364 2486
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 2484 7090
imp 7091 89
= 127 2486
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 2484 7097
imp 7098 89
imp 7092 7099
imp 2042 7100
= 364 692
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 689 7106
imp 7107 89
imp 6989 7108
imp 822 7109
all 7110
spec 7111 5 1577
spec 7101 1 7112
mp 765 7113 1577
imp 1164 7092
imp 2042 7115
imp 849 6989
imp 822 7117
all 7118
spec 7119 5 1577
spec 7116 1 7120
mp 765 7121 1577
mp 732 7122 1577
mp 6915 7114 7123
intro 7124
intro 7125
gen 7126
gen 7127
mp 7080 7085 7128
intro 7129
mp 7083 7084 7130
intro 7131
mp 6890 7076 7132
intro 7133
intro 7134
mp 6926 1577 1577
intro 7136
intro 7137
mp 6928 1577 7138
intro 7139
dne 7140
mp 6926 7135 7141
intro 7142
intro 7085
intro 7144
mp 6928 1577 7145
intro 7146
dne 7147
mp 6908 7143 7148
intro 7149
mp 6929 7150 1577
mp 7075 1577 7151
intro 7152
gen 7153
mp 6931 7050 7154
intro 7155
dne 7156
mp 6893 1577 7157
intro 7158
gen 7159
mp 6801 6880 7160
intro 7161
dne 7162
intro 7163
mp 6758 1577 1577
intro 7165
intro 7166
mp 6760 1577 7167
intro 7168
dne 7169
mp 6758 7164 7170
intro 7171
mp 6752 1577 1577
intro 7173
intro 7174
mp 6760 1577 7175
intro 7176
dne 7177
mp 6752 7172 7178
intro 7179
mp 6761 1577 1577
intro 7181
intro 7182
mp 6763 1577 7183
intro 7184
dne 7185
mp 6761 7180 7186
intro 7187
mp 229 1577 1577
intro 7189
intro 7190
mp 6763 1577 7191
intro 7192
dne 7193
mp 229 7188 7194
intro 7195
mp 6764 7196 1577
mp 6795 1577 7197
intro 7198
gen 7199
mp 6766 6783 7200
intro 7201
dne 7202
gen 7203
gen 7204
gen 7205
gen 7206
mp 716 6749 7207
intro 7208
imp 699 6922
imp 1011 7210
all 7211
all 7212
imp 7213 89
all 7214
imp 7215 89
imp 264 7216
all 7217
= 25 17
imp 7219 89
all 7220
imp 7221 89
spec 7217 5 1577
spec 92 5 1577
mp 7222 7223 7224
intro 7225
= 169 561
imp 7227 89
all 7228
imp 7229 89
imp 7230 7210
all 7231
all 7232
imp 7233 89
all 7234
imp 7235 89
imp 423 7236
imp 7217 7237
all 7238
imp 5788 651
all 7240
all 7241
imp 7242 89
all 7243
imp 7244 89
imp 5659 7245
ind 7217
imp 2038 5822
imp 5788 7248
all 7249
all 7250
spec 7243 0 1577
mp 7251 7252 5867
intro 7253
intro 7254
mp 7246 7247 7255
mp 264 1577 1577
imp 732 535
imp 1132 7258
all 7259
all 7260
imp 7261 89
all 7262
imp 7263 89
imp 2493 89
all 7265
imp 1633 89
= 723 318
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 307 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
all 7277
spec 335 364 1577
spec 7278 127 7279
spec 7267 5 7280
imp 1179 6996
imp 1149 7282
all 7283
all 7284
imp 7285 89
all 7286
imp 7287 89
* 561 364
s 7289
= 169 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 17
= 5 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
imp 7108 6996
imp 683 7304
all 7305
all 7306
imp 7307 89
imp 7303 7308
imp 7309 89
imp 7310 89
all 7311
= 216 364
imp 7313 89
all 7314
imp 7315 89
= 59 512
imp 7317 89
all 7318
imp 7319 89
imp 6805 7320
imp 229 7321
all 7322
* 563 512
s 7324
= 169 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 17
= 5 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
= 512 725
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 722 7343
imp 7344 89
= 112 725
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 722 7350
imp 7351 89
imp 7345 7352
imp 765 7353
all 7354
all 7355
imp 7356 89
imp 7338 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 6805 7362
imp 7323 7363
imp 7316 7364
= 216 512
imp 7366 89
all 7367
imp 7368 89
= 59 519
imp 7370 89
all 7371
imp 7372 89
imp 264 7373
imp 229 7374
all 7375
= 5 6613
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 6612 7381
imp 7382 89
= 519 1172
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 1170 7388
imp 7389 89
= 112 1172
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 1170 7395
imp 7396 89
imp 7390 7397
imp 511 7398
all 7399
all 7400
imp 7401 89
imp 7383 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 2332 7407
imp 7376 7408
imp 7369 7409
all 7410
imp 2674 535
imp 511 7412
all 7413
all 7414
imp 7415 89
imp 507 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 264 7421
imp 500 7422
imp 493 7423
all 7424
all 7425
spec 551 5 1577
spec 7426 112 7427
spec 7411 17 7428
spec 7365 1 7429
mp 359 7430 1577
imp 2426 7320
imp 229 7432
spec 7433 1 1577
mp 229 7434 1577
= 128 512
imp 7436 89
all 7437
imp 7438 89
= 25 364
imp 7440 89
all 7441
imp 7442 89
imp 1280 108
imp 7443 7444
spec 125 1 1577
spec 124 112 7446
spec 7445 364 7447
mp 363 7448 1577
mp 7439 7449 1577
mp 2332 7435 7450
intro 7451
intro 7452
gen 7453
mp 371 7431 7454
imp 859 108
imp 6328 7456
spec 124 512 7446
spec 7457 112 7458
* 561 519
s 7460
= 7 7461
imp 7462 89
all 7463
imp 7464 89
* 1 7461
+ 7466 5
= 690 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7465 7472
imp 7473 89
= 8 690
imp 7475 89
all 7476
imp 7477 89
imp 7474 7478
= 8 723
imp 7480 89
all 7481
imp 7482 89
imp 732 7483
all 7484
= 8 833
imp 7486 89
all 7487
imp 7488 89
imp 1643 7489
all 7490
all 7491
spec 556 512 1577
spec 7492 364 7493
spec 7485 17 7494
spec 7479 1 7495
mp 2493 7496 1577
mp 2426 7459 7497
mp 1733 7498 1577
mp 363 7455 7499
imp 849 7352
imp 1205 7501
all 7502
all 7503
imp 7504 89
all 7505
imp 7506 89
spec 7505 1 1577
= 512 2643
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 2642 7513
imp 7514 89
= 127 2643
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 2642 7520
imp 7521 89
imp 7515 7522
imp 1865 7523
= 364 1172
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 1170 7529
imp 7530 89
imp 7390 7531
imp 1213 7532
all 7533
spec 7534 5 1577
spec 7524 1 7535
mp 683 7536 1577
imp 2377 7515
imp 1865 7538
imp 1341 7390
imp 1213 7540
all 7541
spec 7542 5 1577
spec 7539 1 7543
mp 683 7544 1577
mp 1179 7545 1577
mp 7108 7537 7546
intro 7547
= 25 512
imp 7549 89
all 7550
imp 7551 89
spec 5711 364 5712
spec 6330 364 6331
mp 1149 7554 1577
mp 7552 7553 7555
mp 1209 7556 1577
mp 683 7548 7557
mp 6996 1577 7558
intro 7559
* 6 690
s 7561
= 169 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 17
= 127 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
subst 950 5 364 1577 1928
* 1141 723
s 7577
= 7 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 5
= 833 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
* 1201 690
s 7592
= 7 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 5
= 127 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
= 562 7578
imp 7607 89
all 7608
imp 7609 89
+ 7583 127
= 833 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
* 1201 833
s 7619
= 2097 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 364
= 840 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
= 7 7620
imp 7634 89
all 7635
imp 7636 89
+ 7625 5
= 840 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 4091
imp 7633 7646
* 1947 840
s 7648
= 169 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 17
= 1332 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
= 7 7649
imp 7663 89
all 7664
imp 7665 89
+ 7654 5
= 1332 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 104
imp 7662 7675
all 7676
= 169 2540
imp 7678 89
all 7679
imp 7680 89
+ 2545 17
= 1412 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 2553 104
imp 7689 7690
all 7691
all 7692
= 1475 462
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 460 7698
imp 7699 89
= 1475 617
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 616 7705
imp 7706 89
imp 7707 104
imp 7700 7708
all 7709
all 7710
all 7711
spec 630 723 1577
spec 7712 690 7713
spec 7693 364 7714
spec 7677 112 7715
spec 7647 1 7716
mp 7618 7717 1577
mp 7591 7718 1577
subst 7606 112 1 7719 1577
intro 7720
* 6 833
s 7722
= 169 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 17
= 840 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
subst 2896 364 5 7576 3395
subst 7736 5 364 7737 1577
mp 7591 7721 7738
subst 7575 364 5 7576 7739
mp 6996 1577 7740
intro 7741
mp 1209 7560 7742
intro 7743
dne 7744
intro 7745
intro 7746
gen 7747
gen 7748
mp 7285 7508 7749
intro 7750
intro 7751
mp 7307 1577 1577
intro 7753
intro 7754
mp 7309 1577 7755
intro 7756
dne 7757
mp 7307 7752 7758
intro 7759
mp 7303 1577 1577
intro 7761
intro 7762
mp 7309 1577 7763
intro 7764
dne 7765
mp 7303 7760 7766
intro 7767
mp 7310 7768 1577
mp 7507 1577 7769
intro 7770
gen 7771
mp 7312 7500 7772
intro 7773
dne 7774
mp 7288 1577 7775
intro 7776
gen 7777
mp 7266 7281 7778
intro 7779
dne 7780
mp 7264 1577 7781
intro 7782
gen 7783
mp 7215 7257 7784
intro 7785
dne 7786
intro 7787
imp 186 108
imp 5882 7789
spec 124 193 7446
spec 7790 17 7791
mp 102 7792 5612
mp 423 7793 1577
mp 264 7788 7794
intro 7795
intro 7796
gen 7797
mp 7239 7256 7798
mp 7218 7226 7799
intro 7800
intro 7801
intro 7802
gen 7803
gen 7804
gen 7805
gen 7806
mp 664 7209 7807
intro 7808
+ 470 5
= 7810 364
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 616 7815
imp 7816 89
+ 470 17
= 7818 364
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 460 7823
imp 7824 89
= 665 7290
imp 7826 89
all 7827
imp 7828 89
* 7290 1
+ 7830 112
= 7831 512
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
= 7 7290
imp 7839 89
all 7840
imp 7841 89
+ 7830 5
= 7843 512
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 782
imp 7838 7851
* 7325 1
+ 7853 17
= 7854 519
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7329 7859
imp 7860 89
= 7 7325
imp 7862 89
all 7863
imp 7864 89
+ 7853 5
= 7866 519
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 104
imp 7861 7874
all 7875
= 587 690
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 586 7881
imp 7882 89
= 289 690
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 287 7888
imp 7889 89
imp 7890 104
imp 7883 7891
all 7892
all 7893
spec 606 127 1577
spec 7894 302 7895
spec 7876 5 7896
spec 7852 1 7897
+ 7295 5
= 512 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7842 7904
imp 7905 89
imp 7906 7850
* 514 1
+ 7908 5
= 7909 519
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 518 7914
imp 7915 89
imp 528 7916
all 7917
= 690 318
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 307 7923
imp 7924 89
= 309 690
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 307 7930
imp 7931 89
imp 7925 7932
all 7933
all 7934
spec 611 127 1577
spec 7935 112 7936
spec 7918 17 7937
spec 7907 5 7938
mp 469 7939 1577
mp 7825 7898 7940
spec 7907 1 7938
mp 624 7942 1577
mp 7817 7941 7943
intro 7944
intro 7945
gen 7946
gen 7947
gen 7948
gen 7949
gen 7950
mp 631 7809 7951
intro 7952
mp 307 1577 1577
intro 7954
intro 7955
mp 324 1577 7956
intro 7957
dne 7958
mp 307 1577 7959
mp 322 1577 1577
intro 7961
intro 7962
mp 324 1577 7963
intro 7964
dne 7965
spec 7820 1 1577
* 428 5
+ 7968 17
= 7969 1
subst 816 127 318 1577 2866
= 7969 42
= 470 461
spec 66 303 1577
spec 7973 1 7974
refl 309
law 7976
subst 7972 308 317 7975 7977
subst 7970 318 127 7971 7978
mp 310 7967 7979
intro 7980
mp 7822 1577 7981
intro 7982
gen 7983
mp 321 7966 7984
intro 7985
dne 7986
mp 313 7960 7987
intro 7988
intro 7989
gen 7990
gen 7991
gen 7992
gen 7993
mp 612 7953 7994
intro 7995
imp 573 89
all 7997
+ 568 17
= 569 7999
+ 1 127
= 8001 7042
imp 8002 1728
+ 1 364
= 8004 13
imp 8005 1654
all 8006
spec 46 112 1577
spec 8007 17 8008
spec 8003 568 8009
+ 2333 127
= 8011 1
* 563 1
+ 8013 112
+ 2333 112
= 8014 8015
imp 264 782
imp 121 8017
spec 214 5 1577
spec 8018 1 8019
= 665 563
imp 8021 89
all 8022
imp 8023 89
= 562 1141
imp 8025 89
all 8026
imp 8027 89
+ 1979 112
= 8029 512
+ 8013 127
= 8031 512
imp 8032 204
imp 8030 8033
imp 8028 8034
= 2097 1201
imp 8036 89
all 8037
imp 8038 89
+ 2098 127
= 8040 519
* 1141 1
+ 8042 364
= 8043 519
imp 8044 204
imp 8041 8045
imp 8039 8046
all 8047
= 2815 1947
imp 8049 89
all 8050
imp 8051 89
+ 6023 364
= 8053 690
* 1201 1
+ 8055 17
= 8056 690
imp 8057 204
imp 8054 8058
imp 8052 8059
all 8060
all 8061
= 562 1960
imp 8063 89
all 8064
imp 8065 89
* 1947 5
+ 8067 112
= 8068 723
* 1947 1
+ 8070 17
= 8071 723
imp 8072 204
imp 8069 8073
imp 8066 8074
all 8075
all 8076
all 8077
= 569 833
= 572 833
imp 8080 204
imp 8079 8081
imp 567 8082
all 8083
all 8084
all 8085
all 8086
spec 581 364 1577
spec 8087 127 8088
spec 8078 17 8089
spec 8062 112 8090
spec 8048 1 8091
spec 8035 5 8092
mp 8024 8093 1577
mp 573 8094 1577
mp 570 8095 1577
mp 108 8020 8096
= 8011 512
= 8014 512
imp 8099 264
imp 8098 8100
imp 2814 8101
+ 2098 364
= 8103 519
+ 8042 127
= 8105 519
imp 8106 204
imp 8104 8107
imp 2819 8108
all 8109
= 3311 1947
imp 8111 89
all 8112
imp 8113 89
+ 6023 512
= 8115 690
imp 8116 8058
imp 8114 8117
all 8118
all 8119
spec 8078 112 8089
spec 8120 17 8121
spec 8110 5 8122
spec 8102 1 8123
mp 567 8124 1577
mp 570 8125 1577
mp 573 8126 1577
mp 204 8097 8127
subst 950 5 1 8128 1928
subst 900 1 5 8129 3805
refl 7999
law 8131
subst 8016 5 1 8130 8132
= 1 8029
refl 572
law 8135
subst 8134 572 364 1577 8136
subst 3986 572 7999 8133 8137
subst 8012 364 7999 8138 1577
mp 8000 8010 8139
mp 1769 1577 8140
intro 8141
gen 8142
mp 7998 1577 8143
intro 8144
dne 8145
mp 37 1577 8146
intro 8147
gen 8148
mp 590 1577 8149
intro 8150
dne 8151
intro 8152
mp 598 1577 1577
intro 8154
intro 8155
mp 600 1577 8156
intro 8157
dne 8158
mp 598 8153 8159
intro 8160
mp 287 1577 1577
intro 8162
intro 8163
mp 600 1577 8164
intro 8165
dne 8166
mp 287 8161 8167
intro 8168
mp 601 8169 1577
intro 8170
mp 591 1577 1577
intro 8172
intro 8173
mp 593 1577 8174
intro 8175
dne 8176
mp 591 8171 8177
intro 8178
mp 586 1577 1577
intro 8180
intro 8181
mp 593 1577 8182
intro 8183
dne 8184
mp 586 8179 8185
intro 8186
mp 594 8187 1577
intro 8188
intro 8189
gen 8190
gen 8191
gen 8192
gen 8193
mp 607 7996 8194
intro 8195
s 8011
+ 8197 1
= 8198 8011
imp 8199 89
all 8200
imp 8201 89
spec 181 569 1577
+ 8029 1
= 8204 8011
imp 8205 89
all 8206
imp 8207 89
= 8198 8029
imp 8209 89
all 8210
imp 8211 89
+ 2777 364
s 8213
+ 8214 1
* 1141 17
+ 8216 127
= 8215 8217
imp 8218 89
all 8219
imp 8220 89
+ 8217 1
= 8222 5
imp 8223 89
all 8224
imp 8225 89
= 8215 5
imp 8227 89
all 8228
imp 8229 89
imp 8226 8230
imp 8221 8231
* 1201 127
+ 8233 512
s 8234
+ 8235 1
= 8236 17
imp 8237 89
all 8238
imp 8239 89
= 8236 5
imp 8241 89
all 8242
imp 8243 89
imp 108 8244
imp 8240 8245
all 8246
s 569
spec 125 8248 1577
spec 8247 572 8249
spec 8232 569 8250
+ 2333 563
+ 8252 1
= 8253 8029
imp 8254 89
all 8255
imp 8256 89
= 8198 8252
imp 8258 89
all 8259
imp 8260 89
+ 2777 1141
= 8215 8262
imp 8263 89
all 8264
imp 8265 89
+ 8262 1
= 8267 5
imp 8268 89
all 8269
imp 8270 89
imp 8271 8230
imp 8266 8272
+ 568 561
spec 8247 8274 8249
spec 8273 572 8275
+ 2333 561
+ 8277 1
= 8278 8252
imp 8279 89
all 8280
imp 8281 89
= 8198 8277
imp 8283 89
all 8284
imp 8285 89
+ 2777 563
= 8215 8287
imp 8288 89
all 8289
imp 8290 89
+ 8287 1
= 8292 5
imp 8293 89
all 8294
imp 8295 89
imp 8296 8230
imp 8291 8297
+ 568 283
spec 8247 8299 8249
spec 8298 8274 8300
= 8248 8299
= 8197 1
imp 8303 8230
spec 110 8248 1577
spec 8304 8299 8305
= 1 8277
addS 568 112
law 8308
refl 8299
law 8310
subst 8307 8299 8248 8309 8311
mp 8302 8306 8312
mp 8286 8301 8313
+ 2333 1
= 8315 2333
imp 8316 89
all 8317
imp 8318 89
+ 2777 1
= 8320 2777
imp 8321 89
all 8322
imp 8323 89
+ 2777 5
= 8292 8325
imp 8326 89
all 8327
imp 8328 89
imp 3048 8329
imp 8324 8330
+ 8233 1
= 8332 8233
imp 8333 89
all 8334
imp 8335 89
+ 8233 17
+ 8337 1
+ 8233 5
= 8338 8339
imp 8340 89
all 8341
imp 8342 89
imp 108 8343
imp 8336 8344
all 8345
* 1947 364
+ 8347 1
= 8348 112
imp 8349 89
all 8350
imp 8351 89
+ 8347 17
+ 8353 1
= 8354 135
imp 8355 89
all 8356
imp 8357 89
imp 108 8358
imp 8352 8359
all 8360
all 8361
spec 144 568 1577
spec 8362 568 8363
spec 8346 283 8364
spec 8331 561 8365
spec 92 568 1577
mp 8319 8366 8367
mp 567 8368 1577
mp 8282 8314 8369
mp 8261 8276 8370
+ 1979 1
= 8372 8029
imp 8373 89
all 8374
imp 8375 89
= 8253 1979
imp 8377 89
all 8378
imp 8379 89
= 8267 8216
imp 8381 89
all 8382
imp 8383 89
+ 8216 1
= 8385 5
imp 8386 89
all 8387
imp 8388 89
imp 8389 8271
imp 8384 8390
+ 8233 1201
+ 8392 1
= 8393 17
imp 8394 89
all 8395
imp 8396 89
= 8393 5
imp 8398 89
all 8399
imp 8400 89
imp 108 8401
imp 8397 8402
all 8403
spec 125 8274 1577
spec 8404 571 8405
spec 8391 572 8406
* 563 168
+ 8408 1
= 8409 1979
imp 8410 89
all 8411
imp 8412 89
= 8253 8408
imp 8414 89
all 8415
imp 8416 89
* 1141 283
= 8267 8418
imp 8419 89
all 8420
imp 8421 89
+ 8418 1
= 8423 5
imp 8424 89
all 8425
imp 8426 89
imp 8427 8271
imp 8422 8428
* 561 6
spec 8404 8430 8405
spec 8429 571 8431
= 8274 8430
= 8252 1
imp 8434 8271
spec 110 8274 1577
spec 8435 8430 8436
= 1 8408
mulS 561 5
law 8439
refl 8430
law 8441
subst 8438 8430 8274 8440 8442
mp 8433 8437 8443
mp 8417 8432 8444
= 2097 563
imp 8446 89
all 8447
imp 8448 89
= 2815 1141
imp 8450 89
all 8451
imp 8452 89
= 8423 2098
imp 8454 89
all 8455
imp 8456 89
imp 927 8457
imp 8453 8458
= 3311 1201
imp 8460 89
all 8461
imp 8462 89
* 1201 17
+ 8464 1
= 8465 6023
imp 8466 89
all 8467
imp 8468 89
imp 108 8469
imp 8463 8470
all 8471
= 3334 112
imp 8473 89
all 8474
imp 8475 89
* 1947 17
+ 8477 1
= 8478 148
imp 8479 89
all 8480
imp 8481 89
imp 108 8482
imp 8476 8483
all 8484
all 8485
spec 157 561 1577
spec 8486 561 8487
spec 8472 6 8488
spec 8459 1 8489
spec 92 561 1577
mp 8449 8490 8491
mp 186 8492 1577
mp 8413 8445 8493
mp 8380 8407 8494
= 572 572
spec 8374 17 1577
mp 8496 8497 8136
intro 8498
mp 8376 8495 8499
mp 8257 8371 8500
mp 8212 8251 8501
= 572 569
= 8029 1
imp 8504 8226
spec 110 572 1577
spec 8505 569 8506
= 1 8011
refl 569
law 8509
subst 8508 569 364 1577 8510
subst 8504 364 569 8511 1577
mp 8503 8507 8512
mp 8208 8502 8513
mp 8202 8203 8514
intro 8515
mp 186 8516 5738
intro 8517
dne 8518
intro 8519
intro 8520
intro 8521
gen 8522
gen 8523
gen 8524
gen 8525
gen 8526
gen 8527
mp 582 8196 8528
intro 8529
spec 210 1 1577
spec 209 5 8531
imp 272 264
spec 206 5 1577
spec 8533 1 8534
mp 200 8535 1577
mp 204 8532 8536
imp 782 121
spec 110 5 1577
spec 8538 1 8539
subst 900 1 5 1577 3805
mp 104 8540 8541
mp 108 1577 8542
intro 8543
mp 901 8537 8544
intro 8545
gen 8546
gen 8547
mp 560 8530 8548
intro 8549
+ 5 317
= 8551 127
spec 7441 317 1577
* 5 428
+ 17 8554
= 8555 1
= 25 42
spec 15 5 1577
spec 8557 317 8558
subst 8556 318 127 7971 8559
mp 8552 8553 8560
intro 8561
mp 7443 1577 8562
intro 8563
gen 8564
mp 321 7966 8565
intro 8566
dne 8567
intro 8568
gen 8569
gen 8570
gen 8571
gen 8572
mp 557 8550 8573
intro 8574
* 6 364
s 8576
* 8577 1
* 7290 17
s 8579
= 8578 8580
imp 8581 89
all 8582
imp 8583 89
imp 1586 8584
all 8585
imp 8586 89
all 8587
imp 204 368
imp 229 8589
all 8590
* 6 512
s 8592
* 8593 1
* 2480 17
s 8595
= 8594 8596
imp 8597 89
all 8598
imp 8599 89
imp 423 8600
all 8601
imp 8602 89
all 8603
imp 8604 89
imp 8591 8605
imp 359 8606
spec 442 17 1577
spec 8607 5 8608
mp 493 8609 1577
mp 500 8610 1577
+ 7295 112
= 5 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 7829 8617
imp 8618 89
imp 699 6996
imp 683 8620
all 8621
all 8622
imp 8623 89
imp 8619 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
s 7968
* 427 364
+ 8631 17
* 8630 8632
+ 364 8633
= 8634 462
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 460 8639
imp 8640 89
* 7325 112
s 8642
* 7324 519
+ 8644 127
* 8643 8645
+ 519 8646
= 8647 521
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 518 8652
imp 8653 89
imp 528 8654
imp 511 8655
all 8656
all 8657
imp 8658 89
imp 8641 8659
imp 8660 89
s 308
* 302 127
+ 8663 5
* 8662 8664
+ 127 8665
spec 8627 8666 1577
= 25 427
imp 8668 89
all 8669
imp 8670 89
imp 121 1846
spec 175 5 1577
spec 8672 302 8673
= 128 427
imp 8675 89
all 8676
imp 8677 89
= 25 127
imp 8679 89
all 8680
imp 8681 89
imp 1280 121
imp 2324 8683
imp 108 635
imp 1016 8685
all 8686
spec 125 5 1577
spec 8687 112 8688
spec 8684 302 8689
mp 8682 8690 1577
* 51 127
+ 8692 1
= 8693 427
imp 8694 89
all 8695
imp 8696 89
= 128 8692
imp 8698 89
all 8699
imp 8700 89
* 51 364
= 1072 8702
imp 8703 89
all 8704
imp 8705 89
+ 8702 1
= 8707 5
imp 8708 89
all 8709
imp 8710 89
imp 8711 1280
imp 8706 8712
imp 108 788
imp 1271 8714
all 8715
* 51 112
spec 125 112 1577
spec 8716 8717 8718
spec 8713 302 8719
= 112 8717
imp 4091 1280
spec 110 112 1577
spec 8722 8717 8723
= 1 8692
spec 56 112 1577
refl 8717
law 8727
subst 8725 8717 112 8726 8728
mp 8721 8724 8729
mp 8701 8720 8730
= 128 127
imp 8732 89
all 8733
imp 8734 89
= 216 561
imp 8736 89
all 8737
imp 8738 89
= 8707 568
imp 8740 89
all 8741
imp 8742 89
imp 1280 8743
imp 8739 8744
= 216 563
imp 8746 89
all 8747
imp 8748 89
* 51 17
+ 8750 1
= 8751 1979
imp 8752 89
all 8753
imp 8754 89
imp 108 8755
imp 8749 8756
all 8757
= 8751 148
imp 8759 89
all 8760
imp 8761 89
imp 108 8762
imp 493 8763
all 8764
all 8765
spec 157 51 1577
spec 8766 168 8767
spec 8758 112 8768
spec 8745 112 8769
spec 220 17 1577
mp 5647 8770 8771
spec 92 112 1577
mp 8735 8772 8773
mp 8697 8731 8774
mp 8678 8691 8775
mp 8671 8674 8776
mp 460 1577 8777
* 1 8664
+ 8779 127
* 8780 303
+ 8781 5
= 8666 8782
spec 8636 8780 1577
s 470
* 8785 8632
+ 364 8786
* 1 8632
+ 8788 364
* 8789 428
+ 8790 17
= 8787 8791
s 7830
* 7289 512
+ 8794 5
* 8793 8795
+ 512 8796
* 1 8795
+ 8798 512
* 8799 7290
+ 8800 5
= 8797 8801
all 8802
s 7853
* 7324 17
+ 8805 5
* 8804 8806
+ 17 8807
* 1 8806
+ 8809 17
* 8810 7325
+ 8811 5
= 8808 8812
all 8813
all 8814
spec 455 302 1577
spec 8815 127 8816
spec 8803 5 8817
spec 8792 1 8818
mp 8783 8784 8819
intro 8820
mp 8638 8778 8821
intro 8822
mp 8641 1577 8823
= 7908 8646
imp 8825 89
all 8826
imp 8827 89
* 1105 1
= 8829 5
imp 8830 89
all 8831
imp 8832 89
+ 690 5
= 8834 6613
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 6612 8839
imp 8840 89
imp 8833 8841
imp 6620 8842
+ 8794 112
* 8580 8844
= 169 1038
imp 8846 89
all 8847
imp 8848 89
+ 1043 17
= 723 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8849 8855
imp 8856 89
* 1038 1
= 8858 5
imp 8859 89
all 8860
imp 8861 89
+ 723 5
= 8863 8850
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8849 8868
imp 8869 89
imp 8862 8870
imp 8857 8871
all 8872
* 1151 1
= 8874 5
imp 8875 89
all 8876
imp 8877 89
+ 833 5
= 8879 3545
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 3544 8884
imp 8885 89
imp 8878 8886
imp 3552 8887
all 8888
all 8889
= 840 462
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 460 8895
imp 8896 89
+ 840 5
= 8898 462
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 460 8903
imp 8904 89
imp 474 8905
imp 8897 8906
all 8907
all 8908
all 8909
spec 488 512 1577
spec 8910 364 8911
spec 8890 5 8912
spec 8873 1 8913
spec 8843 8845 8914
mp 528 8915 1577
= 7908 8643
imp 8917 89
all 8918
imp 8919 89
* 1141 519
s 8921
* 8922 127
s 8923
= 8829 8924
imp 8925 89
all 8926
imp 8927 89
* 8924 5
= 8829 8929
imp 8930 89
all 8931
imp 8932 89
imp 8928 8933
= 8858 17
imp 8935 89
all 8936
imp 8937 89
= 8858 69
imp 8939 89
all 8940
imp 8941 89
imp 8938 8942
all 8943
spec 249 8577 1577
spec 8944 8580 8945
spec 8934 8844 8946
* 6 519
s 8948
* 8949 1
= 8950 8924
imp 8951 89
all 8952
imp 8953 89
imp 781 8954
spec 8955 5 1577
mp 511 8956 1577
mp 8920 8947 8957
mp 8828 8916 8958
intro 8959
intro 8960
gen 8961
gen 8962
mp 8658 8824 8963
intro 8964
mp 8661 8667 8965
intro 8966
mp 8629 1577 8967
intro 8968
gen 8969
mp 8588 8611 8970
intro 8971
dne 8972
intro 8973
intro 8974
intro 8975
gen 8976
gen 8977
gen 8978
gen 8979
mp 552 8575 8980
intro 8981
mp 460 1577 1577
intro 8983
intro 8984
mp 468 1577 8985
intro 8986
dne 8987
mp 460 1577 8988
mp 466 1577 1577
intro 8990
intro 8991
mp 468 1577 8992
intro 8993
dne 8994
+ 512 17
= 8996 8612
imp 8997 89
all 8998
imp 8999 89
= 7830 17
imp 9001 89
all 9002
+ 519 112
+ 7330 127
= 9004 9005
imp 9006 89
all 9007
imp 9008 89
* 8 7290
+ 9010 112
= 8996 9011
spec 9007 8 1577
* 18 7325
+ 9014 127
= 7042 9015
* 5 7290
+ 9017 112
refl 512
law 9019
subst 2903 512 9018 1577 9020
* 17 7325
+ 9022 127
+ 9023 1
= 9024 9015
* 7325 5
= 1 9026
refl 7830
law 9028
subst 9027 7830 17 1577 9029
refl 17
law 9031
subst 759 17 7830 9030 9032
+ 9023 9026
= 9034 1
* 127 364
* 1 9036
* 1 364
* 5 9036
* 5 364
+ 9040 112
+ 9039 9041
+ 5 9042
+ 9038 9043
+ 9037 9044
+ 1 9045
= 1 9015
= 9015 1
+ 9039 9040
+ 5 9049
+ 9038 9050
+ 9037 9051
+ 1 9052
+ 9053 112
* 364 512
* 5 9055
* 5 512
* 17 9055
* 17 512
+ 9058 9059
+ 17 9060
+ 9057 9061
+ 9056 9062
+ 5 9063
+ 9064 127
= 9065 1
+ 9052 112
+ 1 9067
+ 9063 127
+ 5 9069
= 9070 8
= 9069 1
+ 9051 112
+ 9037 9073
+ 9062 127
+ 9056 9075
+ 9056 1
= 9076 9077
= 9075 1
+ 9050 112
+ 9038 9080
+ 9061 127
+ 9057 9082
+ 9057 1
= 9083 9084
= 9082 1
+ 9049 112
+ 5 9087
+ 9060 127
+ 17 9089
= 9090 25
+ 9060 1
+ 9059 1
+ 9058 9093
= 9092 9094
* 512 519
* 112 9096
+ 9097 5
+ 9098 1
+ 9097 8
= 9099 9100
all 9101
spec 23 9039 1577
spec 9102 9040 9103
spec 9095 112 9104
refl 9088
law 9106
subst 9091 9087 9042 9105 9107
+ 9061 1
+ 17 9092
= 9109 9110
+ 112 8
= 159 9112
all 9113
spec 23 5 1577
spec 9114 9049 9115
spec 9111 112 9116
subst 9086 9088 9043 9108 9117
refl 9081
law 9119
subst 9085 9080 9043 9118 9120
+ 9062 1
+ 9057 9109
= 9122 9123
* 17 519
+ 9125 5
+ 9126 1
+ 9125 8
= 9127 9128
all 9129
spec 23 9038 1577
spec 9130 9050 9131
spec 9124 112 9132
subst 9079 9081 9044 9121 9133
refl 9074
law 9135
subst 9078 9073 9044 9134 9136
+ 9063 1
+ 9056 9122
= 9138 9139
* 17 9096
+ 9141 5
+ 9142 1
+ 9141 8
= 9143 9144
all 9145
spec 23 9037 1577
spec 9146 9051 9147
spec 9140 112 9148
subst 9072 9074 9045 9137 9149
refl 9068
law 9151
subst 9071 9067 9045 9150 9152
+ 9064 1
+ 5 9138
= 9154 9155
spec 23 1 1577
spec 22 9052 9157
spec 9156 112 9158
subst 9066 9068 9046 9153 9159
= 9015 8001
= 9014 1
+ 9036 364
+ 51 9163
* 13 9164
+ 5 17
+ 9055 512
+ 51 9167
* 9166 9168
= 9169 1
+ 9037 9038
+ 1 9171
+ 9172 9050
+ 9056 9057
+ 5 9174
+ 9175 9061
= 9176 1
+ 9171 9050
+ 1 9178
+ 9174 9061
+ 5 9180
= 9181 8
+ 9174 1
+ 9056 9084
= 9183 9184
spec 9146 9038 9147
spec 9185 9050 9186
refl 9179
law 9188
subst 9182 9178 9052 9187 9189
+ 9175 1
+ 5 9183
= 9191 9192
spec 22 9171 9157
spec 9193 9050 9194
subst 9177 9179 9053 9190 9195
* 1 9164
* 5 9164
+ 9197 9198
* 5 9168
* 17 9168
+ 9200 9201
= 9202 1
+ 9172 9198
+ 9175 9201
= 9205 9191
= 9201 1
* 5 51
* 5 9163
+ 9208 9209
* 17 51
* 17 9167
+ 9211 9212
= 9213 1
+ 5 9209
+ 17 9212
= 9216 25
+ 9055 1
* 17 9218
+ 9058 70
= 9219 9220
* 112 8
+ 148 238
= 9222 9223
all 9224
spec 74 5 1577
spec 9225 9036 9226
spec 9221 364 9227
refl 9215
law 9229
subst 9217 9209 9049 9228 9230
+ 1 9212
= 9213 9232
spec 53 5 1577
refl 9210
law 9235
subst 9233 9208 5 9234 9236
subst 9214 9215 9050 9231 9237
* 17 216
+ 9211 70
= 9239 9240
spec 9225 51 9226
spec 9241 9163 9242
subst 9207 9210 9050 9238 9243
refl 9204
law 9245
subst 9206 9198 9050 9244 9246
+ 1 9201
= 9202 9248
= 9200 1
* 1 9163
+ 52 9251
* 5 9167
+ 9208 9253
= 9254 1
+ 1 9251
+ 5 9253
= 9257 8
* 5 9218
+ 9056 59
= 9259 9260
spec 74 1 1577
spec 73 9036 9262
spec 9261 364 9263
refl 9256
law 9265
subst 9258 9251 9171 9264 9266
+ 1 9253
= 9254 9268
spec 53 1 1577
refl 9252
law 9271
subst 9269 52 1 9270 9272
subst 9255 9256 9172 9267 9273
* 5 216
+ 9208 59
= 9275 9276
spec 73 51 9262
spec 9277 9163 9278
subst 9250 9252 9172 9274 9279
refl 9199
law 9281
subst 9249 9197 9172 9280 9282
subst 9203 9204 9173 9247 9283
* 9166 1
+ 59 70
= 9285 9286
spec 80 1 1577
spec 79 5 9288
spec 9287 9164 9289
subst 9170 9199 9173 9284 9290
subst 9170 9173 9053 9196 9291
* 13 7290
* 9166 7325
= 9294 9285
= 7325 1
+ 9163 51
+ 9167 51
= 9298 1
+ 51 364
+ 9036 9300
+ 9055 216
+ 51 9218
= 9302 9303
+ 9096 8
+ 9096 1
+ 5 9306
= 9305 9307
all 9308
spec 34 9036 1577
spec 9309 51 9310
spec 9304 364 9311
+ 364 51
+ 9036 9313
+ 512 51
+ 9055 9315
= 9316 9218
+ 1 512
= 784 9318
spec 15 364 1577
spec 9319 51 9320
refl 9314
law 9322
subst 9317 9313 9300 9321 9323
+ 9167 1
+ 9055 784
= 9325 9326
+ 9096 5
+ 9328 1
= 9329 9305
all 9330
spec 23 9036 1577
spec 9331 364 9332
spec 9327 51 9333
subst 9299 9314 9301 9324 9334
subst 9299 9301 9164 9312 9335
s 9163
= 1 9298
+ 9163 0
s 9339
+ 9167 0
s 9341
= 9342 193
add0 9163
law 9344
refl 9340
law 9346
subst 9343 9339 9163 9345 9347
addS 9163 0
law 9349
subst 9299 9340 9337 9348 9350
refl 9297
law 9352
subst 9338 9297 9337 9351 9353
= 7325 193
= 7324 1
+ 51 127
* 9357 364
* 9300 512
= 9359 1
+ 364 9036
spec 9319 9036 9320
+ 8702 9036
* 51 512
+ 9364 9055
+ 1 9055
= 9365 9366
spec 56 364 1577
refl 9363
law 9369
subst 9367 8702 364 9368 9370
* 9300 1
* 364 1
+ 55 9373
= 9372 9374
+ 51 5
* 9376 1
+ 55 59
= 9377 9378
all 9379
spec 80 51 1577
spec 9380 127 9381
spec 9375 364 9382
subst 9360 9363 9361 9371 9383
subst 9360 9361 9163 9362 9384
* 1 512
= 7324 9386
= 563 1
+ 127 51
= 1072 8004
spec 15 127 1577
spec 9390 51 9391
= 1 9313
= 9313 1
+ 127 0
s 9395
+ 364 0
s 9397
= 9398 193
add0 127
law 9400
refl 9396
law 9402
subst 9399 9395 127 9401 9403
addS 127 0
law 9405
subst 9394 9396 561 9404 9406
refl 9389
law 9408
subst 9393 9389 561 9407 9409
subst 9388 9389 9357 9392 9410
refl 7289
law 9412
subst 9387 561 9357 9411 9413
subst 9356 9358 9163 9385 9414
refl 7290
law 9416
subst 9355 7289 9163 9415 9417
subst 9296 9337 9297 9354 9418
subst 9296 9297 9164 9336 9419
refl 9293
law 9421
subst 9295 7290 9164 9420 9422
= 9014 7330
spec 8557 1 8558
refl 9010
law 9426
subst 9424 8 13 9425 9427
subst 9162 9293 9165 9423 9428
subst 9162 9165 9053 9292 9429
refl 9011
law 9431
subst 9161 9010 9053 9430 9432
subst 9048 9054 9046 9160 9433
subst 9047 9011 9046 9434 9432
+ 9043 9172
+ 9059 127
+ 9058 9437
+ 17 9438
+ 9439 9175
= 9440 1
+ 9038 9042
+ 9037 9442
+ 1 9443
+ 5 9444
+ 9057 9438
+ 9056 9446
+ 5 9447
+ 17 9448
= 9449 1
+ 5 9443
+ 1 9451
+ 17 9447
+ 5 9453
= 9454 8
= 9453 1
+ 5 9442
+ 9037 9457
+ 17 9446
+ 9056 9459
= 9460 9077
+ 17 9084
+ 9057 25
= 9462 9463
+ 5 113
= 9112 9465
all 9466
spec 34 5 1577
spec 9467 9038 9468
spec 9464 9042 9469
refl 9458
law 9471
subst 9461 9457 9044 9470 9472
+ 17 9077
+ 9056 25
= 9474 9475
spec 9467 9037 9468
spec 9476 9442 9477
subst 9456 9458 9045 9473 9478
refl 9452
law 9480
subst 9455 9451 9045 9479 9481
spec 9467 1 9468
spec 32 9443 9483
subst 9450 9452 9046 9482 9484
+ 9042 9172
+ 5 9486
+ 9438 9175
+ 17 9488
= 9489 25
= 9488 1
+ 9038 9041
+ 9037 9492
+ 1 9493
+ 9039 9494
+ 9057 9437
+ 9056 9496
+ 5 9497
+ 9058 9498
= 9499 1
+ 9039 9493
+ 1 9501
+ 9058 9497
+ 5 9503
= 9504 8
= 9503 1
+ 9039 9492
+ 9037 9507
+ 9058 9496
+ 9056 9509
= 9510 9077
+ 9058 9084
+ 9058 1
+ 9057 9513
= 9512 9514
+ 9097 1
+ 5 9516
= 9100 9517
all 9518
spec 34 9039 1577
spec 9519 9038 9520
spec 9515 9041 9521
refl 9508
law 9523
subst 9511 9507 9442 9522 9524
+ 9058 9077
+ 9056 9513
= 9526 9527
spec 9519 9037 9520
spec 9528 9492 9529
subst 9506 9508 9443 9525 9530
refl 9502
law 9532
subst 9505 9501 9443 9531 9533
+ 9058 8
+ 5 9513
= 9535 9536
spec 9519 1 9520
spec 9537 9493 9538
subst 9500 9502 9444 9534 9539
+ 9041 9172
+ 9039 9541
+ 9437 9175
+ 9058 9543
= 9544 9513
= 9543 1
+ 9038 112
+ 9037 9547
+ 1 9548
+ 9040 9549
+ 9057 127
+ 9056 9551
+ 5 9552
+ 9059 9553
= 9554 1
+ 9040 9548
+ 1 9556
+ 9059 9552
+ 5 9558
= 9559 8
= 9558 1
+ 9040 9547
+ 9037 9562
+ 9059 9551
+ 9056 9564
= 9565 9077
+ 9059 9084
+ 9057 9093
= 9567 9568
* 112 519
+ 9570 8
+ 9570 1
+ 5 9572
= 9571 9573
all 9574
spec 34 9040 1577
spec 9575 9038 9576
spec 9569 112 9577
refl 9563
law 9579
subst 9566 9562 9492 9578 9580
+ 9059 9077
+ 9056 9093
= 9582 9583
spec 9575 9037 9576
spec 9584 9547 9585
subst 9561 9563 9493 9581 9586
refl 9557
law 9588
subst 9560 9556 9493 9587 9589
+ 9059 8
+ 5 9093
= 9591 9592
spec 9575 1 9576
spec 9593 9548 9594
subst 9555 9557 9494 9590 9595
+ 112 9172
+ 9040 9597
+ 127 9175
+ 9059 9599
= 9600 9093
= 9599 1
+ 112 9171
+ 1 9603
+ 127 9174
+ 5 9605
= 9606 8
= 9605 1
+ 112 9038
+ 9037 9609
+ 127 9057
+ 9056 9611
= 9612 9077
= 128 8001
spec 15 112 1577
spec 9614 9038 9615
refl 9610
law 9617
subst 9613 9609 9547 9616 9618
+ 127 9077
+ 9056 128
= 9620 9621
+ 364 8
+ 5 1072
= 9623 9624
all 9625
spec 34 112 1577
spec 9626 9037 9627
spec 9622 9038 9628
subst 9608 9610 9548 9619 9629
refl 9604
law 9631
subst 9607 9603 9548 9630 9632
+ 127 8
+ 5 128
= 9634 9635
spec 9626 1 9627
spec 9636 9171 9637
subst 9602 9604 9549 9633 9638
refl 9598
law 9640
subst 9601 9597 9549 9639 9641
+ 9437 1
+ 9059 128
= 9643 9644
+ 9570 5
+ 9646 1
= 9647 9571
all 9648
spec 23 9040 1577
spec 9649 112 9650
spec 9645 9172 9651
subst 9546 9598 9550 9642 9652
subst 9546 9550 9494 9596 9653
refl 9542
law 9655
subst 9545 9541 9494 9654 9656
+ 9438 1
+ 9058 9643
= 9658 9659
spec 9102 9041 9103
spec 9660 9172 9661
subst 9491 9542 9495 9657 9662
subst 9491 9495 9444 9540 9663
refl 9487
law 9665
subst 9490 9486 9444 9664 9666
+ 9439 1
+ 17 9658
= 9668 9669
spec 9114 9042 9115
spec 9670 9172 9671
subst 9441 9487 9445 9667 9672
subst 9441 9445 9046 9485 9673
+ 9043 7830
+ 9439 9026
= 9676 9668
= 9026 1
* 9164 1
* 9168 5
= 9680 1
* 9163 1
+ 55 9682
* 51 5
* 9167 5
+ 9684 9685
= 9686 1
+ 1 9682
+ 5 9685
= 9689 8
= 9685 1
* 9036 1
+ 9692 9373
* 9055 5
* 512 5
+ 9694 9695
= 9696 1
+ 9037 9373
+ 9056 9695
= 9699 9077
* 512 1
= 9701 9386
spec 66 364 1577
spec 9702 1 9703
refl 9698
law 9705
subst 9700 9373 9038 9704 9706
+ 1 9695
= 9696 9708
= 9694 1
* 127 9038
* 364 9057
= 9712 1
* 1 127
* 9714 364
* 9040 1
* 5 9373
= 9716 9717
spec 86 1 1577
spec 85 127 9719
spec 9718 364 9720
* 127 1
* 9722 364
* 364 5
* 9724 512
= 9725 9386
= 9373 9038
spec 66 127 1577
spec 9727 1 9728
refl 9723
law 9730
subst 9726 9722 9714 9729 9731
= 1 9725
* 9724 1
* 364 59
= 9734 9735
* 9695 1
* 512 59
= 9737 9738
all 9739
spec 86 127 1577
spec 9740 1 9741
spec 9736 364 9742
subst 9733 9723 9711 9743 9731
subst 9713 9723 9715 9732 9744
subst 9713 9715 9037 9721 9745
* 127 9373
* 364 9695
= 9748 9373
refl 9747
law 9750
subst 9749 9373 9038 9704 9751
* 9055 1
* 364 9701
= 9753 9754
spec 9740 364 9741
spec 9755 1 9756
subst 9710 9747 9711 9752 9757
subst 9710 9711 9037 9746 9758
refl 9693
law 9760
subst 9709 9692 9037 9759 9761
subst 9697 9698 9171 9707 9762
* 9167 1
+ 9753 9701
= 9764 9765
* 9328 1
* 9096 1
+ 9768 59
= 9767 9769
all 9770
spec 80 9036 1577
spec 9771 364 9772
spec 9766 1 9773
subst 9691 9693 9171 9763 9774
refl 9688
law 9776
subst 9690 9682 9171 9775 9777
+ 1 9685
= 9686 9779
spec 56 1 1577
refl 9683
law 9782
subst 9780 55 1 9781 9783
subst 9687 9688 9172 9778 9784
* 9168 1
+ 55 9764
= 9786 9787
spec 9380 9163 9381
spec 9788 1 9789
subst 9681 9683 9172 9785 9790
= 9026 64
subst 9792 7290 9164 9420 9029
subst 9678 9679 9172 9791 9793
refl 9675
law 9795
subst 9677 7830 9172 9794 9796
+ 1 9026
= 9034 9798
= 9023 1
= 9023 8001
= 9022 1
= 9022 70
refl 9017
law 9804
subst 9803 7290 9164 9420 9805
subst 9802 9198 9050 9244 9806
refl 9018
law 9808
subst 9801 9017 9050 9807 9809
subst 9800 9080 9043 9118 9810
+ 9018 7830
refl 9812
law 9813
subst 9799 9018 9043 9811 9814
subst 9035 9675 9436 9797 9815
subst 9035 9436 9046 9674 9816
subst 9035 9046 9011 9435 9817
subst 9025 7830 17 9033 9818
subst 9016 9018 512 9021 9819
mp 9012 9013 9820
intro 9821
mp 9009 1577 9822
intro 9823
gen 9824
mp 9003 1577 9825
intro 9826
dne 9827
mp 9000 1577 9828
intro 9829
gen 9830
mp 465 8995 9831
intro 9832
dne 9833
mp 479 8989 9834
intro 9835
intro 9836
intro 9837
gen 9838
gen 9839
gen 9840
gen 9841
gen 9842
mp 489 8982 9843
intro 9844
* 127 112
+ 9846 17
* 666 9847
+ 112 9848
= 9849 1
* 5 112
* 1 9851
* 17 112
* 1 9853
* 112 112
* 17 9855
* 1 9856
+ 17 9853
+ 5 9858
+ 9857 9859
+ 9854 9860
+ 9852 9861
+ 64 9862
* 5 9847
+ 9864 112
* 9865 561
+ 9866 17
= 1 9867
= 9867 1
+ 9857 9858
+ 9854 9870
+ 9852 9871
+ 64 9872
+ 9873 5
* 5 17
* 17 127
* 5 9876
* 112 127
* 5 9878
* 127 127
* 112 9880
* 5 9881
+ 112 9878
+ 9882 9883
+ 9879 9884
+ 9877 9885
+ 9875 9886
+ 9887 17
= 9888 1
+ 9872 5
+ 64 9890
+ 9886 17
+ 9875 9892
+ 9875 1
= 9893 9894
= 9892 1
+ 9871 5
+ 9852 9897
+ 9885 17
+ 9877 9899
+ 9877 1
= 9900 9901
= 9899 1
+ 9870 5
+ 9854 9904
+ 9884 17
+ 9879 9906
+ 9879 1
= 9907 9908
= 9906 1
+ 9858 5
+ 9857 9911
+ 9883 17
+ 9882 9913
+ 9882 1
= 9914 9915
= 9913 1
+ 5 9853
+ 17 9918
+ 112 25
+ 17 113
= 9920 9921
all 9636
spec 34 17 1577
spec 9923 5 9924
spec 9922 9853 9925
+ 9853 5
+ 17 9927
+ 9878 17
+ 112 9929
= 9930 113
+ 9878 1
+ 1 9878
= 9932 9933
spec 15 9853 1577
spec 9934 5 9935
refl 9928
law 9937
subst 9931 9927 9918 9936 9938
+ 9883 1
+ 112 9932
= 9940 9941
+ 6868 1
= 9943 9634
all 9944
spec 23 17 1577
spec 9945 9853 9946
spec 9942 5 9947
subst 9917 9928 9919 9939 9948
subst 9917 9919 9859 9926 9949
refl 9912
law 9951
subst 9916 9911 9859 9950 9952
+ 9884 1
+ 9882 9940
= 9954 9955
* 364 364
* 127 9957
* 17 9958
+ 9959 5
+ 9960 1
+ 9959 8
= 9961 9962
all 9963
spec 23 9857 1577
spec 9964 9858 9965
spec 9956 5 9966
subst 9910 9912 9860 9953 9967
refl 9905
law 9969
subst 9909 9904 9860 9968 9970
+ 9885 1
+ 9879 9954
= 9972 9973
* 17 9036
+ 9975 5
+ 9976 1
+ 9975 8
= 9977 9978
all 9979
spec 23 9854 1577
spec 9980 9870 9981
spec 9974 5 9982
subst 9903 9905 9861 9971 9983
refl 9898
law 9985
subst 9902 9897 9861 9984 9986
+ 9886 1
+ 9877 9972
= 9988 9989
* 112 364
* 17 9991
+ 9992 5
+ 9993 1
+ 9992 8
= 9994 9995
all 9996
spec 23 9852 1577
spec 9997 9871 9998
spec 9990 5 9999
subst 9896 9898 9862 9987 10000
refl 9891
law 10002
subst 9895 9890 9862 10001 10003
+ 9887 1
+ 9875 9988
= 10005 10006
+ 9927 1
+ 9853 8
= 10008 10009
all 10010
spec 23 64 1577
spec 10011 9872 10012
spec 10007 5 10013
subst 9889 9891 9863 10004 10014
= 9867 42
= 9866 1
+ 9854 17
+ 64 10018
+ 51 112
* 10019 10020
+ 9879 112
+ 9875 10022
* 10023 9357
= 10024 1
+ 64 9852
+ 10026 9871
+ 9875 9877
+ 10028 1
+ 9875 9901
= 10029 10030
spec 10011 9852 10012
spec 10031 9871 10032
* 64 10020
* 10018 10020
+ 10034 10035
* 9875 9357
* 10022 9357
+ 10037 10038
= 10039 1
+ 10026 10035
+ 10028 10038
= 10042 10029
= 10038 1
+ 9854 9857
+ 10045 9858
+ 9879 9882
+ 10047 1
+ 9879 9915
= 10048 10049
spec 9980 9857 9981
spec 10050 9858 10051
* 9854 10020
* 17 10020
+ 10053 10054
* 9879 9357
* 112 9357
+ 10056 10057
= 10058 1
+ 10045 10054
+ 10047 10057
= 10061 10048
= 10057 1
+ 9211 9853
* 112 51
+ 10065 9878
= 10066 9933
spec 53 17 1577
refl 10064
law 10069
subst 10067 9211 17 10068 10070
* 112 216
+ 10065 238
= 10072 10073
* 127 8
* 127 5
+ 10076 9722
= 10075 10077
all 10078
spec 74 17 1577
spec 10079 51 10080
spec 10074 112 10081
subst 10063 10064 9858 10071 10082
refl 10060
law 10084
subst 10062 10054 9858 10083 10085
+ 1 10057
= 10058 10087
= 10056 1
* 9854 51
* 9854 112
+ 10090 10091
* 9879 51
* 9879 127
+ 10093 10094
= 10095 1
+ 9854 10091
+ 9879 10094
= 10098 9908
= 10094 1
* 9853 112
* 1 10101
* 9878 127
* 5 10103
= 10104 59
* 9878 1
* 112 9722
= 10106 10107
* 10076 1
* 127 59
= 10109 10110
all 10111
spec 86 17 1577
spec 10112 112 10113
spec 10108 112 10114
refl 10102
law 10116
subst 10105 10101 9856 10115 10117
* 9879 1
* 5 10106
= 10119 10120
spec 85 9853 9719
spec 10121 112 10122
subst 10100 10102 9857 10118 10123
refl 10097
law 10125
subst 10099 10091 9857 10124 10126
+ 1 10094
= 10095 10128
spec 53 9854 1577
refl 10092
law 10131
subst 10129 10090 9854 10130 10132
subst 10096 10097 10045 10127 10133
* 9879 216
+ 10093 10119
= 10135 10136
* 9975 8
* 9975 5
* 9975 1
+ 10139 10140
= 10138 10141
all 10142
spec 74 9854 1577
spec 10143 51 10144
spec 10137 112 10145
subst 10089 10092 10045 10134 10146
refl 10055
law 10148
subst 10088 10053 10045 10147 10149
subst 10059 10060 10046 10086 10150
* 10022 1
+ 10119 238
= 10152 10153
* 9976 1
+ 10140 59
= 10155 10156
all 10157
spec 80 9854 1577
spec 10158 17 10159
spec 10154 10020 10160
subst 10044 10055 10046 10151 10161
subst 10044 10046 9871 10052 10162
refl 10041
law 10164
subst 10043 10035 9871 10163 10165
+ 1 10038
= 10039 10167
= 10037 1
* 64 51
* 64 112
+ 10170 10171
* 9875 51
* 9875 127
+ 10173 10174
= 10175 1
+ 64 10171
+ 9875 10174
= 10178 9894
* 9875 1
* 5 70
= 10180 10181
spec 85 5 9719
spec 10182 112 10183
refl 10177
law 10185
subst 10179 10171 9852 10184 10186
+ 1 10174
= 10175 10188
spec 53 64 1577
refl 10172
law 10191
subst 10189 10170 64 10190 10192
subst 10176 10177 10026 10187 10193
* 9875 216
+ 10173 10180
= 10195 10196
* 9853 8
* 9853 5
* 9853 1
+ 10199 10200
= 10198 10201
all 10202
spec 74 64 1577
spec 10203 51 10204
spec 10197 112 10205
subst 10169 10172 10026 10194 10206
refl 10036
law 10208
subst 10168 10034 10026 10207 10209
subst 10040 10041 10027 10166 10210
* 10023 1
+ 10180 10152
= 10212 10213
* 9927 1
+ 10200 59
= 10215 10216
all 10217
spec 80 64 1577
spec 10218 10018 10219
spec 10214 10020 10220
subst 10025 10036 10027 10211 10221
subst 10025 10027 9873 10033 10222
* 10019 283
* 10023 561
= 10225 10212
= 561 1
+ 112 51
spec 9614 51 9615
= 1 9389
= 9389 1
+ 112 0
s 10232
= 9396 193
add0 112
law 10235
refl 10233
law 10237
subst 10234 10232 112 10236 10238
addS 112 0
law 10240
subst 10231 10233 283 10239 10241
refl 10228
law 10243
subst 10230 10228 283 10242 10244
subst 10227 10228 10020 10229 10245
refl 10224
law 10247
subst 10226 283 10020 10246 10248
* 1 561
= 9866 10250
= 9865 1
+ 64 9854
+ 10253 17
+ 9875 9879
+ 10255 1
+ 9875 9908
= 10256 10257
spec 10011 9854 10012
spec 10258 17 10259
= 9865 7042
= 9864 1
* 1 9918
* 5 25
+ 9875 59
= 10264 10265
spec 73 5 9262
spec 10266 9853 10267
= 9864 59
= 9847 1
= 9847 42
= 9722 9714
spec 66 112 1577
spec 10272 17 10273
refl 445
law 10275
subst 10271 348 9853 10274 10276
subst 10270 9927 9918 9936 10277
refl 448
law 10279
subst 10269 445 9918 10278 10280
subst 10262 10263 10253 10268 10281
refl 449
law 10283
subst 10261 448 10253 10282 10284
subst 10252 10254 10019 10260 10285
refl 450
law 10287
subst 10251 449 10019 10286 10288
subst 10017 10224 10021 10249 10289
subst 10017 10021 9873 10223 10290
refl 451
law 10292
subst 10016 450 9873 10291 10293
subst 9869 9874 9863 10015 10294
subst 9868 451 9863 10295 10293
+ 9857 9918
+ 9854 10297
+ 9852 10298
+ 64 10299
+ 17 10300
+ 17 9878
+ 9882 10302
+ 9879 10303
+ 9877 10304
+ 9875 10305
+ 112 10306
= 10307 1
+ 17 10299
+ 64 10309
+ 112 10305
+ 9875 10311
= 10312 9894
= 10311 1
+ 17 10298
+ 9852 10315
+ 112 10304
+ 9877 10317
= 10318 9901
= 10317 1
+ 17 10297
+ 9854 10321
+ 112 10303
+ 9879 10323
= 10324 9908
= 10323 1
+ 9857 9919
+ 112 10302
+ 9882 10328
= 10329 9915
refl 10327
law 10331
subst 10330 9919 9859 9926 10332
+ 112 9915
+ 9882 113
= 10334 10335
spec 9923 9857 9924
spec 10336 9918 10337
subst 10326 10327 9860 10333 10338
refl 10322
law 10340
subst 10325 10321 9860 10339 10341
+ 112 9908
+ 9879 113
= 10343 10344
spec 9923 9854 9924
spec 10345 10297 10346
subst 10320 10322 9861 10342 10347
refl 10316
law 10349
subst 10319 10315 9861 10348 10350
+ 112 9901
+ 9877 113
= 10352 10353
spec 9923 9852 9924
spec 10354 10298 10355
subst 10314 10316 9862 10351 10356
refl 10310
law 10358
subst 10313 10309 9862 10357 10359
+ 112 9894
+ 9875 113
= 10361 10362
spec 9923 64 9924
spec 10363 10299 10364
subst 10308 10310 9863 10360 10365
= 9849 113
= 9848 1
* 1 112
+ 1 10369
+ 51 10370
* 10371 9918
* 5 127
+ 5 10373
+ 51 10374
* 10375 10302
= 10376 1
+ 9852 10045
+ 64 10378
+ 9918 10379
+ 9877 10047
+ 9875 10381
+ 10302 10382
= 10383 1
+ 9857 9853
+ 9854 10385
+ 9852 10386
+ 64 10387
+ 5 10388
+ 9882 9878
+ 9879 10390
+ 9877 10391
+ 9875 10392
+ 17 10393
= 10394 1
+ 5 10387
+ 64 10396
+ 17 10392
+ 9875 10398
= 10399 9894
= 10398 1
+ 5 10386
+ 9852 10402
+ 17 10391
+ 9877 10404
= 10405 9901
= 10404 1
+ 5 10385
+ 9854 10408
+ 17 10390
+ 9879 10410
= 10411 9908
+ 17 9915
+ 9882 25
= 10413 10414
spec 9467 9857 9468
spec 10415 9853 10416
refl 10409
law 10418
subst 10412 10408 10297 10417 10419
+ 17 9908
+ 9879 25
= 10421 10422
spec 9467 9854 9468
spec 10423 10385 10424
subst 10407 10409 10298 10420 10425
refl 10403
law 10427
subst 10406 10402 10298 10426 10428
+ 17 9901
+ 9877 25
= 10430 10431
spec 9467 9852 9468
spec 10432 10386 10433
subst 10401 10403 10299 10429 10434
refl 10397
law 10436
subst 10400 10396 10299 10435 10437
+ 17 9894
+ 9875 25
= 10439 10440
spec 9467 64 9468
spec 10441 10387 10442
subst 10395 10397 10300 10438 10443
+ 9853 10379
+ 5 10445
+ 9878 10382
+ 17 10447
= 10448 25
= 10447 1
+ 9853 10378
+ 64 10451
+ 9878 10381
+ 9875 10453
= 10454 9894
= 10453 1
+ 9853 10045
+ 9852 10457
+ 9878 10047
+ 9877 10459
= 10460 9901
= 10459 1
+ 9853 9857
+ 9854 10463
+ 9878 9882
+ 9879 10465
= 10466 9908
spec 9934 9857 9935
refl 10464
law 10469
subst 10467 10463 10385 10468 10470
+ 9878 9908
+ 9879 9932
= 10472 10473
+ 9036 8
+ 9036 1
+ 5 10476
= 10475 10477
all 10478
spec 34 9853 1577
spec 10479 9854 10480
spec 10474 9857 10481
subst 10462 10464 10386 10471 10482
refl 10458
law 10484
subst 10461 10457 10386 10483 10485
+ 9878 9901
+ 9877 9932
= 10487 10488
spec 10479 9852 10480
spec 10489 10045 10490
subst 10456 10458 10387 10486 10491
refl 10452
law 10493
subst 10455 10451 10387 10492 10494
+ 9878 9894
+ 9875 9932
= 10496 10497
spec 10479 64 10480
spec 10498 10378 10499
subst 10450 10452 10388 10495 10500
refl 10446
law 10502
subst 10449 10445 10388 10501 10503
+ 10302 1
+ 17 9932
= 10505 10506
spec 9114 9853 9115
spec 10507 10379 10508
subst 10384 10446 10389 10504 10509
subst 10384 10389 10300 10444 10510
* 51 9918
* 10370 9918
+ 10512 10513
* 51 10302
* 10374 10302
+ 10515 10516
= 10517 1
+ 9918 10513
+ 10302 10516
= 10520 10505
= 10516 1
+ 9852 9857
+ 10253 10523
+ 9877 9882
+ 10255 10525
= 10526 1
+ 9854 10523
+ 64 10528
+ 9879 10525
+ 9875 10530
= 10531 9894
+ 9879 9901
+ 9877 9908
= 10533 10534
+ 9975 1
+ 5 10536
= 9978 10537
all 10538
spec 34 9854 1577
spec 10539 9852 10540
spec 10535 9857 10541
refl 10529
law 10543
subst 10532 10528 10378 10542 10544
spec 10258 10523 10259
subst 10527 10529 10379 10545 10546
* 10369 9918
+ 10263 10548
* 5 10302
* 10373 10302
+ 10550 10551
= 10552 1
+ 10253 10548
+ 10255 10551
= 10555 10256
= 10551 1
* 10369 5
* 10369 9853
+ 10558 10559
* 10373 17
* 10373 9878
+ 10561 10562
= 10563 1
+ 9852 10559
+ 9877 10562
= 10566 9901
= 10562 1
* 112 9853
* 1 10569
* 127 9878
* 5 10571
= 10572 59
= 10571 1
* 348 112
* 9846 127
= 10576 9714
refl 10575
law 10578
subst 10577 348 9853 10274 10579
= 1 10576
* 9846 1
* 127 238
= 10582 10583
all 9736
spec 86 112 1577
spec 10585 17 10586
spec 10584 112 10587
subst 10581 10575 10569 10588 10579
subst 10574 10575 10101 10580 10589
subst 10574 10101 9856 10115 10590
refl 10570
law 10592
subst 10573 10569 9856 10591 10593
* 10373 1
* 5 9722
= 10595 10596
spec 85 112 9719
spec 10597 9853 10598
subst 10568 10570 9857 10594 10599
refl 10565
law 10601
subst 10567 10559 9857 10600 10602
+ 1 10562
= 10563 10604
= 10561 1
* 1 148
* 5 146
= 10608 59
spec 10272 5 10273
refl 10607
law 10611
subst 10609 148 9851 10610 10612
spec 10597 5 10598
subst 10606 10607 9852 10613 10614
refl 10560
law 10616
subst 10605 10558 9852 10615 10617
subst 10564 10565 10523 10603 10618
* 10373 25
+ 10561 10595
= 10620 10621
* 17 364
* 10623 8
* 10623 5
* 10623 1
+ 10625 10626
= 10624 10627
all 10628
spec 74 10369 1577
spec 10629 5 10630
spec 10622 9853 10631
subst 10557 10560 10523 10619 10632
refl 10554
law 10634
subst 10556 10548 10523 10633 10635
+ 1 10551
= 10552 10637
refl 10549
law 10639
subst 10638 10263 10253 10268 10640
subst 10553 10554 10524 10636 10641
* 10374 1
+ 59 10595
= 10643 10644
spec 79 10369 9288
spec 10645 9918 10646
subst 10522 10549 10524 10642 10647
subst 10522 10524 10379 10547 10648
refl 10519
law 10650
subst 10521 10513 10379 10649 10651
+ 1 10516
= 10517 10653
= 10515 1
* 51 9853
+ 9684 10656
* 51 9878
+ 8750 10658
= 10659 1
+ 5 10656
+ 17 10658
= 10662 25
spec 56 9853 1577
refl 10661
law 10665
subst 10663 10656 9853 10664 10666
+ 1 10658
= 10659 10668
spec 56 5 1577
refl 10657
law 10671
subst 10669 9684 5 10670 10672
subst 10660 10661 9918 10667 10673
* 51 25
+ 8750 55
= 10675 10676
* 51 8
+ 9684 55
= 10678 10679
all 10680
spec 74 51 1577
spec 10681 5 10682
spec 10677 9853 10683
subst 10655 10657 9918 10674 10684
refl 10514
law 10686
subst 10654 10512 9918 10685 10687
subst 10518 10519 10380 10652 10688
* 10375 1
+ 55 10643
= 10690 10691
spec 9380 10370 9381
spec 10692 9918 10693
subst 10377 10514 10380 10689 10694
subst 10377 10380 10300 10511 10695
* 10371 445
* 10375 9847
= 10698 10690
refl 10697
law 10700
subst 10699 445 9918 10278 10701
* 1 9847
= 9848 10703
= 666 1
+ 10370 51
+ 10374 51
= 10707 1
+ 51 10369
+ 1 10709
+ 5 216
+ 51 8
= 10711 10712
spec 34 1 1577
spec 33 51 10714
spec 10713 10369 10715
+ 10369 51
+ 1 10717
+ 10373 51
+ 5 10719
= 10720 8
+ 10373 1
+ 1 10373
= 10722 10723
spec 15 10369 1577
spec 10724 51 10725
refl 10718
law 10727
subst 10721 10717 10709 10726 10728
+ 10374 1
+ 5 10722
= 10730 10731
spec 22 10369 9157
spec 10732 51 10733
subst 10708 10718 10710 10729 10734
subst 10708 10710 10371 10716 10735
s 10370
= 1 10707
+ 10370 0
s 10739
+ 10374 0
s 10741
= 10742 193
add0 10370
law 10744
refl 10740
law 10746
subst 10743 10739 10370 10745 10747
addS 10370 0
law 10749
subst 10708 10740 10737 10748 10750
refl 10706
law 10752
subst 10738 10706 10737 10751 10753
= 666 193
= 568 1
* 10020 1
* 9357 5
= 10758 1
+ 55 238
+ 9684 10076
= 10761 1
+ 1 238
+ 5 10076
= 10764 8
spec 10272 1 10273
refl 10763
law 10767
subst 10765 238 10369 10766 10768
+ 1 10076
= 10761 10770
refl 10760
law 10772
subst 10771 55 1 9781 10773
subst 10762 10763 10370 10769 10774
* 9357 1
+ 55 9722
= 10776 10777
spec 9380 112 9381
spec 10778 1 10779
subst 10759 10760 10370 10775 10780
= 568 64
refl 288
law 10783
subst 10782 283 10020 10246 10784
subst 10756 10757 10370 10781 10785
refl 444
law 10787
subst 10755 288 10370 10786 10788
subst 10705 10737 10706 10754 10789
subst 10705 10706 10371 10736 10790
refl 446
law 10792
subst 10704 444 10371 10791 10793
subst 10368 10697 10372 10702 10794
subst 10368 10372 10300 10696 10795
refl 447
law 10797
subst 10367 446 10300 10796 10798
subst 9850 10301 9863 10366 10799
subst 9850 9863 451 10296 10800
gen 10801
gen 10802
gen 10803
gen 10804
mp 456 9845 10805
intro 10806
imp 423 8584
all 10808
imp 10809 89
all 10810
imp 10811 89
imp 204 10812
all 10813
spec 10813 1 1577
spec 92 1 1577
mp 92 10815 10816
intro 10817
imp 287 8584
all 10819
imp 10820 89
all 10821
imp 10822 89
imp 379 10823
imp 10813 10824
all 10825
imp 5764 434
all 10827
imp 10828 89
all 10829
imp 10830 89
imp 97 10831
ind 10813
* 6 112
s 10834
* 10835 1
* 303 0
s 10837
= 10836 10838
imp 10839 89
all 10840
imp 10841 89
imp 5764 10842
all 10843
spec 10829 0 1577
imp 97 186
imp 5788 10846
spec 5526 0 5527
spec 10847 1 10848
mp 5764 10849 1577
spec 97 1 1577
mp 97 10850 10851
mp 180 5521 10852
intro 10853
dne 10854
intro 10855
gen 10856
mp 10844 10845 10857
intro 10858
intro 10859
mp 10832 10833 10860
spec 7790 5 7791
mp 102 10862 5612
mp 379 10863 1577
mp 204 1577 10864
* 7325 17
s 10866
= 8594 10867
imp 10868 89
all 10869
imp 10870 89
imp 1264 10871
all 10872
imp 10873 89
all 10874
imp 10875 89
* 384 5
= 10877 8793
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
= 113 112
imp 10884 89
all 10885
imp 10886 89
* 514 5
= 10888 8804
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 1586 10895
imp 8735 10896
imp 7323 10897
imp 7316 10898
imp 2332 7373
imp 229 10900
all 10901
* 685 5
s 8829
= 10903 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 379 10911
imp 7443 10912
imp 10902 10913
imp 7369 10914
all 10915
= 216 519
imp 10917 89
all 10918
imp 10919 89
= 59 690
imp 10921 89
all 10922
imp 10923 89
imp 363 10924
imp 229 10925
all 10926
* 718 5
* 1781 1
s 10929
= 10928 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 379 10937
imp 375 10938
imp 10927 10939
imp 10920 10940
all 10941
all 10942
spec 400 112 1577
spec 10943 17 10944
spec 10916 17 10945
spec 10899 5 10946
mp 359 10947 1577
mp 371 10948 1577
spec 92 17 1577
mp 10887 10949 10950
mp 740 10951 1577
* 8922 17
s 10953
= 8950 10954
imp 10955 89
all 10956
imp 10957 89
imp 1136 10958
all 10959
imp 10960 89
all 10961
imp 10962 89
* 7562 1
* 7593 17
s 10965
= 10964 10966
imp 10967 89
all 10968
imp 10969 89
imp 3674 10970
all 10971
imp 10972 89
all 10973
imp 10974 89
* 127 10954
+ 10976 17
* 8922 10977
s 10978
= 8950 10979
imp 10980 89
all 10981
imp 10982 89
imp 1136 10983
all 10984
* 17 8793
+ 10986 1
spec 10973 10987 1577
* 718 1
= 10989 5
imp 10990 89
all 10991
imp 10992 89
s 9026
* 8643 10994
* 112 10994
+ 10996 5
* 7325 10997
s 10998
= 1 10979
* 8922 1
s 11001
* 127 11002
+ 11003 1
* 8922 11004
s 11005
* 8924 11002
= 11006 11007
* 7593 1
s 11009
* 5 11010
+ 11011 1
* 7593 11012
s 11013
* 7593 5
s 11015
* 11016 11010
= 11014 11017
all 11018
spec 411 7325 1577
spec 11019 112 11020
spec 11008 5 11021
refl 10999
law 11023
subst 11000 10999 10995 11022 11024
* 8924 10954
= 8950 11026
imp 11027 89
all 11028
imp 11029 89
* 7593 364
s 11031
= 10989 11032
imp 11033 89
all 11034
imp 11035 89
* 11032 5
= 10989 11037
imp 11038 89
all 11039
imp 11040 89
imp 11036 11041
= 8874 17
imp 11043 89
all 11044
imp 11045 89
= 8874 69
imp 11047 89
all 11048
imp 11049 89
imp 11046 11050
all 11051
* 193 512
s 11053
spec 249 11054 1577
spec 11052 8643 11055
spec 11042 10994 11056
= 10964 11032
imp 11058 89
all 11059
imp 11060 89
imp 781 11061
spec 11062 1 1577
spec 209 127 8531
spec 252 1 1577
spec 251 127 11065
mp 1136 11066 1577
mp 6805 11064 11067
mp 3480 11068 1577
mp 1095 11063 11069
mp 8954 11057 11070
mp 11030 1577 11071
intro 11072
* 7593 112
s 11074
* 11032 11075
= 10964 11076
imp 11077 89
all 11078
imp 11079 89
subst 900 1 127 1577 3805
* 1141 690
s 11082
* 11083 1
= 11084 5
imp 11085 89
all 11086
imp 11087 89
* 10994 8643
= 1 11026
* 8924 1
* 1 8924
= 11091 11092
spec 66 8643 1577
spec 11093 10994 11094
refl 10995
law 11096
subst 11090 10995 11089 11095 11097
* 6663 1
= 11099 10954
imp 11100 89
all 11101
imp 11102 89
= 11084 11075
imp 11104 89
all 11105
imp 11106 89
* 11075 5
= 11084 11108
imp 11109 89
all 11110
imp 11111 89
imp 11107 11112
* 1201 723
s 11114
* 11115 1
= 11116 17
imp 11117 89
all 11118
imp 11119 89
= 11116 69
imp 11121 89
all 11122
imp 11123 89
imp 11120 11124
all 11125
spec 249 6634 1577
spec 11126 10994 11127
spec 11113 8643 11128
* 6634 17
= 11130 10994
spec 11101 17 1577
mp 11131 11132 1577
intro 11133
mp 11103 11129 11134
subst 11088 11089 10995 11098 11135
subst 11080 127 1 11081 11136
mp 11030 1577 11137
intro 11138
mp 3480 11073 11139
intro 11140
dne 11141
subst 10993 10995 10999 11025 11142
intro 11143
gen 11144
mp 10985 10988 11145
intro 11146
mp 10975 1577 11147
intro 11148
gen 11149
mp 10880 1577 11150
intro 11151
dne 11152
mp 10963 1577 11153
intro 11154
gen 11155
mp 10883 10952 11156
intro 11157
dne 11158
mp 10876 1577 11159
intro 11160
gen 11161
mp 10811 10865 11162
intro 11163
dne 11164
intro 11165
intro 11166
gen 11167
mp 10826 10861 11168
mp 10814 10818 11169
intro 11170
intro 11171
gen 11172
gen 11173
mp 443 10807 11174
intro 11175
s 148
* 17 11177
+ 11178 5
* 112 11179
s 11180
= 11181 1
* 17 17
* 5 11183
* 1 11184
* 1 17
+ 11186 9875
+ 11185 11187
+ 51 11188
s 348
* 11190 11177
= 1 11191
= 11191 1
+ 51 9875
+ 51 11186
* 11194 11195
+ 51 9853
+ 51 9851
* 11197 11198
= 11199 1
+ 11185 9875
+ 11195 11201
* 5 9856
+ 11203 9853
+ 11198 11204
= 11205 1
+ 11186 11201
+ 51 11207
+ 9851 11204
+ 51 11209
= 11210 216
+ 11203 1
+ 9851 11212
+ 9851 1
+ 11203 11214
= 11213 11215
+ 9876 8
+ 9876 1
+ 5 11218
= 11217 11219
all 11220
spec 34 11186 1577
spec 11221 11185 11222
spec 11216 9875 11223
refl 11208
law 11225
subst 11211 11207 11188 11224 11226
+ 11198 1
+ 51 11214
= 11228 11229
+ 9376 1
= 11231 10712
all 11232
spec 23 51 1577
spec 11233 11186 11234
spec 11230 11201 11235
subst 11206 11208 11189 11227 11236
* 51 11195
* 9875 11195
+ 11238 11239
* 51 11198
* 9853 11198
+ 11241 11242
= 11243 1
+ 11195 11239
+ 11198 11242
= 11246 11228
= 11242 1
+ 9875 11185
+ 9853 1
+ 1 9853
= 11250 11251
spec 15 9875 1577
spec 11252 11185 11253
* 9875 11186
+ 10173 11255
* 9853 51
* 9853 9851
+ 11257 11258
= 11259 1
+ 9875 11255
+ 9853 11258
= 11262 11250
= 11258 1
* 1 11183
* 5 11265
* 5 9855
* 17 11267
= 11268 1
* 64 11183
spec 10182 11183 10183
* 59 11183
* 69 9855
* 1 9855
= 11273 11274
= 70 11186
spec 66 5 1577
spec 11276 1 11277
refl 11272
law 11279
subst 11275 59 64 11278 11280
= 1 11273
* 148 1
* 112 59
= 11283 11284
all 11285
spec 86 5 1577
spec 11286 1 11287
spec 84 11183 11288
subst 11282 11272 11266 11289 11280
subst 11269 11272 11270 11281 11290
subst 11269 11270 11185 11271 11291
* 17 11186
* 5 11293
* 112 9851
* 17 11295
= 11296 70
= 11295 1
* 11186 17
* 9851 1
* 5 238
= 11300 11301
spec 85 17 9719
spec 11302 17 11303
* 70 17
* 148 112
= 11306 10369
= 238 10369
spec 66 17 1577
spec 11308 1 11309
refl 11305
law 11311
subst 11307 70 11186 11310 11312
= 1 11306
spec 10112 1 10113
spec 11285 17 11315
subst 11314 11305 11293 11316 11312
subst 11298 11305 11299 11313 11317
subst 11298 11299 11265 11304 11318
refl 11294
law 11320
subst 11297 11293 11265 11319 11321
* 17 238
= 10200 11323
spec 11286 17 11287
spec 11324 11186 11325
subst 11264 11294 11266 11322 11326
subst 11264 11266 11185 11292 11327
refl 11261
law 11329
subst 11263 11255 11185 11328 11330
+ 1 11258
= 11259 11332
spec 53 9875 1577
refl 11256
law 11335
subst 11333 10173 9875 11334 11336
subst 11260 11261 11249 11331 11337
* 9853 216
+ 11257 10200
= 11339 11340
* 9878 8
* 9878 5
+ 11343 10106
= 11342 11344
all 11345
spec 74 9875 1577
spec 11346 51 11347
spec 11341 11186 11348
subst 11248 11256 11249 11338 11349
subst 11248 11249 11201 11254 11350
refl 11245
law 11352
subst 11247 11239 11201 11351 11353
+ 1 11242
= 11243 11355
= 11241 1
* 51 51
* 51 11186
+ 11358 11359
* 51 9851
+ 11358 11361
= 11362 1
+ 51 11359
+ 51 11361
= 11365 216
spec 56 11186 1577
refl 11364
law 11368
subst 11366 11359 11186 11367 11369
+ 1 11361
= 11362 11371
spec 56 51 1577
refl 11360
law 11374
subst 11372 11358 51 11373 11375
subst 11363 11364 11195 11370 11376
* 51 216
+ 11358 55
= 11378 11379
spec 10681 51 10682
spec 11380 11186 11381
subst 11357 11360 11195 11377 11382
refl 11240
law 11384
subst 11356 11238 11195 11383 11385
subst 11244 11245 11202 11354 11386
* 11197 1
+ 55 10200
= 11388 11389
spec 9380 9875 9381
spec 11390 11195 11391
subst 11200 11240 11202 11387 11392
subst 11200 11202 11189 11237 11393
* 11194 402
* 11197 11177
= 11396 11388
= 11177 1
+ 11186 51
+ 1 9851
= 11214 11400
spec 15 11186 1577
spec 11401 51 11402
s 11186
+ 9851 51
= 1 11405
= 11405 1
+ 11186 0
s 11408
+ 9851 0
s 11410
= 11411 193
add0 11186
law 11413
refl 11409
law 11415
subst 11412 11408 11186 11414 11416
addS 11186 0
law 11418
subst 11407 11409 11404 11417 11419
refl 11399
law 11421
subst 11406 11399 11404 11420 11422
= 11177 193
refl 402
law 11425
subst 11424 70 11186 11310 11426
subst 11398 11404 11399 11423 11427
subst 11398 11399 11195 11403 11428
refl 11395
law 11430
subst 11397 402 11195 11429 11431
* 1 11177
= 11191 11433
= 11190 1
+ 9875 51
spec 11252 51 11253
s 9875
+ 9853 51
= 1 11439
= 11439 1
+ 9875 0
s 11442
+ 9853 0
s 11444
= 11445 193
add0 9875
law 11447
refl 11443
law 11449
subst 11446 11442 9875 11448 11450
addS 9875 0
law 11452
subst 11441 11443 11438 11451 11453
refl 11436
law 11455
subst 11440 11436 11438 11454 11456
= 11190 193
spec 11308 5 11309
refl 407
law 11460
subst 11458 69 9875 11459 11461
subst 11435 11438 11436 11457 11462
subst 11435 11436 11194 11437 11463
refl 408
law 11465
subst 11434 407 11194 11464 11466
subst 11193 11395 11196 11432 11467
subst 11193 11196 11189 11394 11468
subst 11192 408 11189 11469 11466
+ 11188 51
+ 9851 9853
+ 11203 11472
+ 11473 51
= 11474 1
+ 51 11187
+ 11185 11476
+ 11203 216
+ 51 11212
= 11478 11479
* 17 9881
+ 11481 8
+ 11481 1
+ 5 11483
= 11482 11484
all 11485
spec 34 11185 1577
spec 11486 51 11487
spec 11480 11187 11488
+ 11187 51
+ 11185 11490
+ 11472 51
+ 11203 11492
= 11493 11212
= 11492 1
+ 11186 11194
+ 9851 216
= 11497 11229
spec 11221 51 11222
spec 11498 9875 11499
+ 11186 11436
+ 9851 11439
= 11502 11214
refl 11501
law 11504
subst 11503 11436 11194 11437 11505
+ 11472 1
+ 9851 11250
= 11507 11508
+ 9876 5
+ 11510 1
= 11511 11217
all 11512
spec 23 11186 1577
spec 11513 9875 11514
spec 11509 51 11515
subst 11495 11501 11496 11506 11516
subst 11495 11496 11476 11500 11517
refl 11491
law 11519
subst 11494 11490 11476 11518 11520
+ 11473 1
+ 11203 11507
= 11522 11523
+ 11481 5
+ 11525 1
= 11526 11482
all 11527
spec 23 11185 1577
spec 11528 11187 11529
spec 11524 51 11530
subst 11475 11491 11477 11521 11531
subst 11475 11477 11189 11489 11532
s 11188
= 1 11474
+ 11188 0
s 11536
+ 11473 0
s 11538
= 11539 193
add0 11188
law 11541
refl 11537
law 11543
subst 11540 11536 11188 11542 11544
addS 11188 0
law 11546
subst 11475 11537 11534 11545 11547
refl 11471
law 11549
subst 11535 11471 11534 11548 11550
= 11181 193
= 11180 1
* 1 9875
+ 11554 5
+ 1 11555
* 17 11556
* 5 9853
+ 11558 17
+ 5 11559
* 112 11560
= 11561 1
* 17 11555
+ 70 11563
* 112 11559
+ 148 11565
= 11566 1
+ 11186 11563
+ 9851 11565
= 11569 11214
= 11565 1
* 17 11554
+ 11572 69
* 112 11558
+ 11574 348
= 11575 1
+ 11185 69
+ 11203 348
= 11578 11212
refl 11577
law 11580
subst 11579 69 9875 11459 11581
+ 1 348
= 11575 11583
= 11574 1
* 17 9875
* 1 11586
* 5 10569
= 11588 59
= 10569 1
* 9875 17
spec 11324 17 11325
* 69 17
= 10575 10369
refl 11593
law 11595
subst 11594 69 9875 11459 11596
= 1 10575
* 348 1
* 112 70
= 11599 11600
spec 10112 5 10113
spec 11601 17 11602
subst 11598 11593 11586 11603 11596
subst 11590 11593 11591 11597 11604
subst 11590 11591 11184 11592 11605
refl 11587
law 11607
subst 11589 11586 11184 11606 11608
* 11186 9875
spec 11302 9875 11303
* 70 9875
* 148 9853
= 11613 9854
refl 11612
law 11615
subst 11614 70 11186 11310 11616
= 1 11613
spec 11285 9875 11315
subst 11618 11612 11572 11619 11616
subst 11585 11612 11610 11617 11620
subst 11585 11610 11587 11611 11621
subst 11585 11587 11185 11609 11622
refl 11573
law 11624
subst 11584 11572 11185 11623 11625
subst 11576 11577 11201 11582 11626
+ 11558 1
* 112 11628
+ 11574 238
= 11629 11630
spec 10079 11554 10080
spec 11631 5 11632
subst 11571 11573 11201 11627 11633
refl 11568
law 11635
subst 11570 11563 11201 11634 11636
+ 1 11565
= 11566 11638
refl 11564
law 11640
subst 11639 70 11186 11310 11641
subst 11567 11568 11207 11637 11642
spec 10079 1 10080
spec 9224 11555 11644
subst 11562 11564 11207 11643 11645
subst 11562 11207 11188 11224 11646
= 11180 238
= 11179 1
+ 11555 1
+ 11559 5
= 11651 1
+ 11554 13
+ 11558 8
+ 5 11628
= 11654 11655
* 17 9878
+ 11657 8
+ 11657 1
+ 5 11659
= 11658 11660
all 11661
spec 34 11554 1577
spec 11662 1 11663
spec 11656 5 11664
+ 11554 8
+ 11558 18
= 11667 11628
refl 11666
law 11669
subst 11668 8 13 9425 11670
+ 11559 1
+ 11558 25
= 11672 11673
+ 11657 5
+ 11675 1
= 11676 11658
all 11677
spec 23 11554 1577
spec 11678 5 11679
spec 11674 1 11680
subst 11652 11666 11653 11671 11681
subst 11652 11653 11556 11665 11682
= 11179 13
= 11178 1
* 5 11195
* 17 11198
= 11687 1
+ 5 11554
spec 8557 11554 8558
* 5 11186
+ 9208 11691
* 17 9851
+ 9211 11693
= 11694 1
+ 5 11691
+ 17 11693
= 11697 25
= 11693 1
* 64 17
spec 10182 17 10183
* 59 17
* 69 112
= 11703 10369
refl 11702
law 11705
subst 11704 59 64 11278 11706
= 1 11703
spec 84 17 11288
subst 11708 11702 11691 11709 11706
subst 11699 11702 11700 11707 11710
subst 11699 11700 11554 11701 11711
refl 11696
law 11713
subst 11698 11691 11554 11712 11714
+ 1 11693
= 11694 11716
refl 11692
law 11718
subst 11717 9208 5 9234 11719
subst 11695 11696 11689 11715 11720
spec 9241 11186 9242
subst 11688 11692 11689 11721 11722
subst 11688 11689 11555 11690 11723
= 11178 70
refl 403
law 11726
subst 11725 402 11195 11429 11727
subst 11685 11686 11555 11724 11728
refl 404
law 11730
subst 11684 403 11555 11729 11731
subst 11649 11650 11556 11683 11732
refl 405
law 11734
subst 11648 404 11556 11733 11735
subst 11553 11557 11188 11647 11736
refl 406
law 11738
subst 11552 405 11188 11737 11739
subst 11182 11534 11471 11551 11740
subst 11182 11471 11189 11533 11741
subst 11182 11189 408 11470 11742
gen 11743
gen 11744
gen 11745
mp 412 11176 11746
intro 11747
* 2480 5
* 6634 1
s 11750
= 11749 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
= 58 364
imp 11759 89
all 11760
spec 7322 193 1577
spec 220 1 1577
mp 220 11762 11763
= 113 127
imp 11765 89
all 11766
imp 11767 89
spec 5681 112 5682
+ 193 5
= 11770 17
spec 421 5 1577
+ 6 17
= 11773 1
+ 51 13
+ 168 5
= 1 11776
= 11776 1
+ 51 17
+ 11779 5
= 11780 1
+ 51 18
= 11782 216
refl 10712
law 11784
subst 11783 8 13 9425 11785
+ 11779 1
+ 51 25
= 11787 11788
spec 11233 5 11234
spec 11789 1 11790
subst 11781 10712 11775 11786 11791
= 11776 13
+ 5 51
spec 8557 51 8558
+ 17 51
= 1 11796
= 11796 1
+ 5 0
s 11799
+ 17 0
s 11801
= 11802 193
add0 5
law 11804
refl 11800
law 11806
subst 11803 11799 5 11805 11807
addS 5 0
law 11809
subst 11798 11800 6 11808 11810
refl 11794
law 11812
subst 11797 11794 6 11811 11813
subst 5029 11794 9376 11795 11814
refl 7
law 11816
subst 11793 6 9376 11815 11817
subst 11778 11231 11775 11792 11818
subst 11777 7 11775 11819 11817
+ 216 5
spec 11233 1 11234
spec 11232 5 11822
= 11773 42
+ 1 51
spec 15 1 1577
spec 14 51 11826
= 1 11794
= 11794 1
+ 1 0
s 11830
= 11800 193
add0 1
law 11833
refl 11831
law 11835
subst 11832 11830 1 11834 11836
addS 1 0
law 11838
subst 11829 11831 193 11837 11839
refl 11825
law 11841
subst 11828 11825 193 11840 11842
subst 991 11825 216 11827 11843
refl 11770
law 11845
subst 11824 193 216 11844 11846
subst 11774 11821 11775 11823 11847
subst 11774 11775 7 11820 11848
subst 11774 7 17 1577 11849
mp 11771 11772 11850
intro 11851
mp 423 11769 11852
mp 11768 11853 1577
mp 1586 11764 11854
* 7461 5
s 11099
= 11856 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
* 2480 1
* 2479 2479
* 2479 11866
s 11867
= 11865 11868
imp 11869 89
all 11870
= 216 2479
imp 11872 89
all 11873
imp 11874 89
spec 346 380 1577
= 216 568
imp 11877 89
all 11878
imp 11879 89
imp 229 11880
imp 8739 11881
spec 236 168 1577
spec 11882 364 11883
mp 5647 11884 8771
mp 7369 11885 1577
mp 11875 11876 11886
* 563 690
s 11888
* 11889 5
s 11084
= 11890 11891
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
* 561 17
* 561 7460
* 11899 11900
+ 11901 5
* 7461 11902
= 11903 11857
imp 11904 89
all 11905
imp 11906 89
* 283 5
* 283 2479
* 11908 11909
+ 11910 1
spec 11896 11911 1577
* 2480 11911
* 6634 11910
s 11914
= 11913 11915
spec 11905 11910 1577
= 11903 1
* 2480 11910
+ 11919 11865
* 7461 11901
+ 11921 11856
= 11922 1
+ 11919 11868
* 7460 7460
* 7460 11925
s 11926
+ 11921 11927
= 11928 1
* 513 11910
s 11930
+ 11919 11931
* 1104 11901
s 11933
+ 11921 11934
= 11935 1
+ 2480 513
* 11937 11910
s 11938
+ 7461 1104
* 11940 11901
s 11941
* 1 11901
s 11943
= 11942 11944
= 1 6663
= 6663 1
+ 283 168
* 11948 512
s 11949
+ 561 283
* 11951 519
s 11952
= 11953 1
+ 2479 513
s 11955
= 1 11940
+ 7461 1
+ 7460 1
s 11959
= 11958 11960
spec 11 2479 1577
spec 11961 513 11962
refl 11937
law 11964
subst 11957 11937 11956 11963 11965
= 11953 193
* 11951 1
+ 571 288
= 11968 11969
+ 563 5
* 11971 1
+ 8013 59
= 11972 11973
all 11974
spec 80 283 1577
spec 11975 168 11976
spec 11970 512 11977
refl 11950
law 11979
subst 11967 11949 11955 11978 11980
subst 11954 11956 11937 11966 11981
* 1 519
s 11983
= 6663 11984
+ 283 17
s 11986
= 1 11951
addS 283 17
law 11989
refl 11948
law 11991
subst 11988 11948 11987 11990 11992
= 563 193
+ 561 112
= 1 11995
refl 11986
law 11997
subst 11996 11986 127 1577 11998
refl 561
law 12000
subst 11994 127 11986 11999 12001
subst 9388 11987 11948 11993 12002
refl 6634
law 12004
subst 11985 561 11948 12003 12005
subst 11947 11950 11937 11982 12006
subst 11946 6634 11937 12007 12005
refl 11939
law 12009
subst 11945 11937 6634 12008 12010
+ 11919 11930
s 12012
+ 11921 11933
s 12014
= 12015 193
= 1 11941
* 11940 1
* 7461 1
* 1104 1
+ 12019 12020
= 12018 12021
+ 11889 5
* 12023 1
* 11889 1
+ 12025 59
= 12024 12026
all 12027
spec 80 2480 1577
spec 12028 513 12029
spec 12022 11910 12030
refl 11938
law 12032
subst 12017 11938 12012 12031 12033
refl 12013
law 12035
subst 12016 12012 11938 12034 12036
addS 11919 11930
law 12038
subst 11936 12013 11939 12037 12039
subst 11936 11939 11915 12011 12040
+ 11921 193
= 11928 12042
= 1 11933
= 11933 1
* 168 11908
* 512 11909
* 12046 12047
* 519 11900
* 1 12049
= 12050 11926
* 283 11899
= 1 12052
= 12052 1
* 168 5
* 283 12055
* 283 17
* 561 12057
= 12058 571
refl 12056
law 12060
subst 12059 12055 512 1577 12061
+ 11558 9851
+ 9875 12063
+ 5 12064
= 1 12058
= 12058 1
+ 5 9875
* 10020 12068
* 9357 9858
= 12070 1
+ 12068 12063
+ 9858 1
+ 17 11250
= 12073 12074
spec 9114 9875 9115
spec 12075 12063 12076
* 51 12068
* 112 12068
+ 12078 12079
* 51 9858
* 127 9858
+ 12081 12082
= 12083 1
+ 12068 12079
+ 9858 12082
= 12086 12073
= 12082 1
+ 9851 11558
+ 1 9876
= 11218 12090
spec 15 9851 1577
spec 12091 11558 12092
* 112 9875
+ 148 12094
* 127 9853
+ 146 12096
= 12097 1
+ 9851 12094
+ 9876 12096
= 12100 11218
= 12096 1
* 5 348
* 17 9846
= 12104 70
refl 12103
law 12106
subst 12105 348 9853 10274 12107
* 9851 17
* 9876 1
* 17 9722
= 12110 12111
spec 11286 112 11287
spec 12112 17 12113
* 148 17
* 146 112
= 12116 10369
refl 12115
law 12118
subst 12117 148 9851 10610 12119
= 1 12116
* 146 1
* 127 70
= 12122 12123
spec 10585 5 10586
spec 12124 17 12125
subst 12121 12115 12094 12126 12119
subst 12102 12115 12109 12120 12127
subst 12102 12109 12103 12114 12128
subst 12102 12103 11558 12108 12129
refl 12099
law 12131
subst 12101 12094 11558 12130 12132
+ 1 12096
= 12097 12134
refl 12095
law 12136
subst 12135 148 9851 10610 12137
subst 12098 12099 12089 12133 12138
* 127 25
+ 146 9722
= 12140 12141
* 364 8
+ 9724 9373
= 12143 12144
all 12145
spec 74 112 1577
spec 12146 5 12147
spec 12142 9875 12148
subst 12088 12095 12089 12139 12149
subst 12088 12089 12063 12093 12150
refl 12085
law 12152
subst 12087 12079 12063 12151 12153
+ 1 12082
= 12083 12155
= 12081 1
* 51 9875
+ 9684 12158
+ 8750 10656
= 12160 1
+ 5 12158
+ 17 10656
= 12163 25
spec 56 9875 1577
refl 12162
law 12166
subst 12164 12158 9875 12165 12167
+ 1 10656
= 12160 12169
refl 12159
law 12171
subst 12170 9684 5 10670 12172
subst 12161 12162 12068 12168 12173
spec 10677 9875 10683
subst 12157 12159 12068 12174 12175
refl 12080
law 12177
subst 12156 12078 12068 12176 12178
subst 12084 12085 12072 12154 12179
spec 10778 12068 10779
subst 12071 12080 12072 12180 12181
subst 12071 12072 12065 12077 12182
* 10020 12055
* 9357 12057
= 12185 10776
= 12057 1
* 11779 5
* 10020 17
= 12189 1
+ 9684 69
+ 8750 348
= 12192 1
+ 5 69
+ 17 348
= 12195 25
refl 12194
law 12197
subst 12196 69 9875 11459 12198
= 12192 11583
refl 12191
law 12201
subst 12200 9684 5 10670 12202
subst 12193 12194 12068 12199 12203
= 10757 10760
spec 9380 17 9381
spec 12205 5 12206
subst 12190 12191 12068 12204 12207
= 12057 11186
spec 7043 51 7044
= 1 10228
= 10228 1
= 10233 193
add0 17
law 12214
refl 11802
law 12216
subst 12213 11801 17 12215 12217
addS 17 0
law 12219
subst 12212 11802 168 12218 12220
refl 11796
law 12222
subst 12211 11796 168 12221 12223
subst 5062 11796 11779 12210 12224
refl 12055
law 12226
subst 12209 168 11779 12225 12227
subst 12187 12188 12068 12208 12228
refl 12184
law 12230
subst 12186 12055 12068 12229 12231
* 1 12057
= 12058 12233
subst 12234 283 10020 10246 12061
subst 12067 12184 12069 12232 12235
subst 12067 12069 12065 12183 12236
subst 12066 12056 12065 12237 12061
+ 5 9851
* 11779 12239
+ 17 9876
* 10020 12241
= 12242 1
+ 9875 11558
+ 12239 12244
+ 9853 11657
+ 12241 12246
= 12247 1
+ 9851 12244
+ 5 12249
+ 9876 12246
+ 17 12251
= 12252 25
= 12251 1
+ 9875 12089
+ 9876 11657
+ 9853 12256
= 12257 11250
refl 12255
law 12259
subst 12258 12089 12063 12093 12260
+ 9876 11250
+ 9853 11218
= 12262 12263
+ 9991 8
+ 9991 1
+ 5 12266
= 12265 12267
all 12268
spec 34 9851 1577
spec 12269 9875 12270
spec 12264 11558 12271
subst 12254 12255 12064 12261 12272
refl 12250
law 12274
subst 12253 12249 12064 12273 12275
+ 12241 1
+ 17 11218
= 12277 12278
spec 9114 9851 9115
spec 12279 12244 12280
subst 12248 12250 12065 12276 12281
* 51 12239
* 17 12239
+ 12283 12284
* 51 12241
* 112 12241
+ 12286 12287
= 12288 1
+ 12239 12284
+ 12241 12287
= 12291 12277
= 12287 1
+ 69 11693
* 112 9876
+ 348 12295
= 12296 1
+ 9875 11693
+ 9853 12295
= 12299 11250
= 12295 1
* 9875 112
spec 11324 112 11325
* 348 127
= 12304 9714
refl 11703
law 12306
subst 12305 69 9875 11459 12307
= 1 12304
spec 11601 112 11602
subst 12309 11703 11693 12310 12307
subst 12301 11703 12302 12308 12311
subst 12301 12302 11558 12303 12312
refl 12298
law 12314
subst 12300 11693 11558 12313 12315
+ 1 12295
= 12296 12317
refl 12294
law 12319
subst 12318 69 9875 11459 12320
subst 12297 12298 12244 12316 12321
* 112 25
+ 348 238
= 12323 12324
spec 10079 5 10080
spec 12325 9851 12326
subst 12293 12294 12244 12322 12327
refl 12290
law 12329
subst 12292 12284 12244 12328 12330
+ 1 12287
= 12288 12332
= 12286 1
+ 9684 11361
* 51 9876
+ 8750 12336
= 12337 1
+ 5 11361
+ 17 12336
= 12340 25
spec 56 9851 1577
refl 12339
law 12343
subst 12341 11361 9851 12342 12344
+ 1 12336
= 12337 12346
refl 12335
law 12348
subst 12347 9684 5 10670 12349
subst 12338 12339 12239 12345 12350
spec 10677 9851 10683
subst 12334 12335 12239 12351 12352
refl 12285
law 12354
subst 12333 12283 12239 12353 12355
subst 12289 12290 12245 12331 12356
spec 12205 12239 12206
subst 12243 12285 12245 12357 12358
subst 12243 12245 12065 12282 12359
* 11779 11908
* 10020 11899
= 12362 10757
= 11899 1
* 10020 5
* 9357 17
= 12366 1
+ 9684 148
+ 8750 146
= 12369 1
+ 5 148
+ 17 146
= 12372 25
refl 12371
law 12374
subst 12373 148 9851 10610 12375
+ 1 146
= 12369 12377
refl 12368
law 12379
subst 12378 9684 5 10670 12380
subst 12370 12371 12239 12376 12381
spec 10778 5 10779
subst 12367 12368 12239 12382 12383
= 11899 11186
refl 11908
law 12386
subst 12385 283 10020 10246 12387
subst 12364 12365 12239 12384 12388
refl 12361
law 12390
subst 12363 11908 12239 12389 12391
* 1 11899
= 12052 12393
refl 12046
law 12395
subst 12394 168 11779 12225 12396
subst 12054 12361 12240 12392 12397
subst 12054 12240 12065 12360 12398
subst 12054 12065 12056 12238 12399
subst 12054 12056 2479 12062 12400
subst 12053 12046 2479 12401 12396
* 7460 1
= 12403 11926
= 1 12049
= 12049 1
* 512 283
* 12407 2479
* 519 561
* 12409 7460
* 1 7460
= 12410 12411
* 519 1
= 12413 11983
spec 66 512 1577
spec 12414 283 12415
refl 12408
law 12417
subst 12412 12407 2479 12416 12418
= 1 12410
* 12409 1
* 519 571
= 12421 12422
* 690 5
* 12424 1
* 690 59
= 12425 12426
all 12427
spec 86 512 1577
spec 12428 283 12429
spec 12423 2479 12430
subst 12420 12408 12047 12431 12418
subst 12406 12408 11866 12419 12432
refl 12047
law 12434
subst 12405 12047 11866 12433 12435
refl 11867
law 12437
subst 12404 11866 12047 12436 12438
subst 12051 2479 12046 12402 12439
* 11899 1
* 1104 12441
* 12052 12413
= 12442 12443
* 1037 59
* 690 1
* 568 12446
= 12445 12447
all 12448
* 2333 59
* 1979 70
= 12450 12451
all 12452
all 12453
spec 354 168 1577
spec 12454 512 12455
spec 12449 11908 12456
spec 12444 11909 12457
subst 12045 12048 11867 12440 12458
refl 11930
law 12460
subst 12044 11930 11867 12459 12461
refl 11924
law 12463
subst 12043 11867 11930 12462 12464
subst 11929 11932 11915 12041 12465
+ 11921 1
= 11922 12467
refl 11920
law 12469
subst 12468 11865 11868 1577 12470
subst 11923 11924 11915 12466 12471
+ 11901 1
* 7461 12473
+ 11921 12019
= 12474 12475
* 11889 8
+ 11890 12025
= 12477 12478
all 12479
spec 74 2480 1577
spec 12480 11910 12481
spec 12476 1 12482
subst 11918 11920 11915 12472 12483
mp 11916 11917 12484
intro 12485
mp 11907 11912 12486
intro 12487
mp 11898 1577 12488
intro 12489
gen 12490
mp 11871 11887 12491
intro 12492
dne 12493
mp 11864 1577 12494
intro 12495
gen 12496
mp 11761 11855 12497
intro 12498
dne 12499
mp 11758 1577 12500
intro 12501
gen 12502
mp 378 1577 12503
intro 12504
dne 12505
intro 12506
intro 12507
intro 12508
intro 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 401 11748 12514
intro 12515
* 9846 69
= 12517 1
* 112 83
* 112 69
* 127 12520
= 12521 1
* 112 10181
* 146 148
= 1 12524
spec 12124 70 12125
refl 350
law 12527
subst 12525 350 12523 12526 12528
= 12521 9722
= 12520 1
* 17 148
= 1 12532
= 12532 1
= 12532 70
refl 10181
law 12536
subst 12535 70 11186 11310 12537
subst 12534 11691 11554 11712 12538
subst 12533 10181 11554 12539 12537
* 17 64
= 12094 1
* 1 69
= 12103 59
refl 12543
law 12545
subst 12544 69 9875 11459 12546
* 11186 5
spec 11302 5 11303
* 70 5
= 12115 11186
refl 12550
law 12552
subst 12551 70 11186 11310 12553
= 1 12115
spec 11285 5 11315
subst 12555 12550 12541 12556 12553
subst 12542 12550 12548 12554 12557
subst 12542 12548 12543 12549 12558
subst 12542 12543 11554 12547 12559
= 12520 238
refl 83
law 12562
subst 12561 59 64 11278 12563
subst 12531 12541 11554 12560 12564
subst 12531 11554 10181 12540 12565
refl 12519
law 12567
subst 12530 83 10181 12566 12568
subst 12522 12523 350 12529 12569
spec 10584 59 10587
subst 12518 12519 350 12570 12571
gen 12572
gen 12573
gen 12574
gen 12575
mp 355 12516 12576
intro 12577
mp 229 5639 1577
* 168 1
* 17 11183
s 12581
= 12580 12582
imp 12583 89
all 12584
imp 12585 89
s 59
* 6 12587
= 12588 341
spec 12584 12587 1577
s 64
* 193 12591
* 1 1
* 1 12593
s 12594
= 12592 12595
* 6 5
s 12597
* 5210 12598
= 12599 1
+ 12593 12594
+ 12593 12601
+ 12593 12602
+ 1 12603
+ 1 12604
+ 1 12605
+ 51 12606
+ 51 12607
* 193 193
* 193 12609
s 12610
* 6 6
* 6 12612
s 12613
= 1 12614
= 12614 1
+ 12607 51
+ 339 340
+ 339 12618
+ 339 12619
+ 5 12620
+ 5 12621
+ 5 12622
+ 51 12623
+ 12624 51
= 12625 1
+ 12606 51
+ 51 12627
+ 12623 51
+ 51 12629
= 12630 216
= 12629 1
+ 51 12605
+ 1 12633
spec 10713 12605 10715
+ 12605 51
+ 1 12636
+ 12622 51
+ 5 12638
= 12639 8
= 12638 1
+ 51 12604
+ 1 12642
spec 10713 12604 10715
+ 12604 51
+ 1 12645
+ 12621 51
+ 5 12647
= 12648 8
= 12647 1
+ 51 12603
+ 1 12651
spec 10713 12603 10715
+ 12603 51
+ 1 12654
+ 12620 51
+ 5 12656
= 12657 8
= 12656 1
+ 51 12602
+ 12593 12660
+ 339 216
+ 339 1
+ 51 12663
= 12662 12664
+ 11183 8
+ 11183 1
+ 5 12667
= 12666 12668
all 12669
spec 34 12593 1577
spec 12670 51 12671
spec 12665 12602 12672
+ 12602 51
+ 12593 12674
+ 12619 51
+ 339 12676
= 12677 12663
= 12676 1
+ 51 12601
+ 12593 12680
spec 12665 12601 12672
+ 12601 51
+ 12593 12683
+ 12618 51
+ 339 12685
= 12686 12663
= 12685 1
+ 51 12594
+ 12593 12689
spec 12665 12594 12672
+ 12594 51
+ 12593 12692
+ 340 51
+ 339 12694
= 12695 12663
+ 340 1
+ 1 340
= 12697 12698
spec 15 12594 1577
spec 12699 51 12700
refl 12693
law 12702
subst 12696 12692 12689 12701 12703
+ 12618 1
+ 339 12697
= 12705 12706
+ 11183 5
+ 12708 1
= 12709 12666
all 12710
spec 23 12593 1577
spec 12711 12594 12712
spec 12707 51 12713
subst 12688 12693 12690 12704 12714
subst 12688 12690 12680 12691 12715
refl 12684
law 12717
subst 12687 12683 12680 12716 12718
+ 12619 1
+ 339 12705
= 12720 12721
spec 12711 12601 12712
spec 12722 51 12723
subst 12679 12684 12681 12719 12724
subst 12679 12681 12660 12682 12725
refl 12675
law 12727
subst 12678 12674 12660 12726 12728
+ 12620 1
+ 339 12720
= 12730 12731
spec 12711 12602 12712
spec 12732 51 12733
subst 12659 12675 12661 12729 12734
subst 12659 12661 12651 12673 12735
refl 12655
law 12737
subst 12658 12654 12651 12736 12738
+ 12621 1
+ 5 12730
= 12740 12741
spec 22 12603 9157
spec 12742 51 12743
subst 12650 12655 12652 12739 12744
subst 12650 12652 12642 12653 12745
refl 12646
law 12747
subst 12649 12645 12642 12746 12748
+ 12622 1
+ 5 12740
= 12750 12751
spec 22 12604 9157
spec 12752 51 12753
subst 12641 12646 12643 12749 12754
subst 12641 12643 12633 12644 12755
refl 12637
law 12757
subst 12640 12636 12633 12756 12758
+ 12623 1
+ 5 12750
= 12760 12761
spec 22 12605 9157
spec 12762 51 12763
subst 12632 12637 12634 12759 12764
subst 12632 12634 12607 12635 12765
refl 12628
law 12767
subst 12631 12627 12607 12766 12768
+ 12624 1
+ 51 12760
= 12770 12771
spec 11233 12606 11234
spec 12772 51 12773
subst 12626 12628 12608 12769 12774
s 12607
= 1 12625
+ 12607 0
s 12778
+ 12624 0
s 12780
= 12781 193
add0 12607
law 12783
refl 12779
law 12785
subst 12782 12778 12607 12784 12786
addS 12607 0
law 12788
subst 12626 12779 12776 12787 12789
refl 12617
law 12791
subst 12777 12617 12776 12790 12792
= 12614 193
= 12613 1
+ 1 12593
+ 1 12796
+ 51 12797
* 216 12798
+ 5 339
+ 5 12800
+ 51 12801
* 9376 12802
= 12803 1
+ 1 12602
+ 12798 12805
+ 5 12619
+ 12802 12807
= 12808 1
+ 12797 12805
+ 51 12810
+ 12801 12807
+ 51 12812
= 12813 216
= 12812 1
+ 12796 12805
+ 1 12816
+ 12800 12807
+ 5 12818
= 12819 8
= 12818 1
+ 12593 12805
+ 1 12822
+ 339 12807
+ 5 12824
= 12825 8
+ 339 8
+ 5 12663
= 12827 12828
spec 12670 1 12671
spec 12829 12602 12830
refl 12823
law 12832
subst 12826 12822 12604 12831 12833
+ 12800 1
= 12835 12828
spec 22 12593 9157
spec 12836 12805 12837
subst 12821 12823 12605 12834 12838
refl 12817
law 12840
subst 12820 12816 12605 12839 12841
+ 12801 1
+ 5 12835
= 12843 12844
spec 22 12796 9157
spec 12845 12805 12846
subst 12815 12817 12606 12842 12847
refl 12811
law 12849
subst 12814 12810 12606 12848 12850
+ 12802 1
+ 51 12843
= 12852 12853
spec 11233 12797 11234
spec 12854 12805 12855
subst 12809 12811 12607 12851 12856
* 51 12798
* 1 12798
+ 12858 12859
* 51 12802
* 5 12802
+ 12861 12862
= 12863 1
+ 12798 12859
+ 12802 12862
= 12866 12852
= 12862 1
* 1 12797
+ 52 12869
* 5 12801
+ 9208 12871
= 12872 1
+ 1 12869
+ 5 12871
= 12875 8
= 12871 1
* 1 12796
+ 12593 12878
* 5 12800
+ 339 12880
= 12881 12663
* 5 8
+ 339 59
= 12883 12884
spec 73 1 9262
spec 12885 12593 12886
refl 12879
law 12888
subst 12882 12878 12601 12887 12889
spec 12885 12796 12886
subst 12877 12879 12602 12890 12891
refl 12874
law 12893
subst 12876 12869 12602 12892 12894
+ 1 12871
= 12872 12896
refl 12870
law 12898
subst 12897 52 1 9270 12899
subst 12873 12874 12805 12895 12900
spec 9277 12797 9278
subst 12868 12870 12805 12901 12902
refl 12865
law 12904
subst 12867 12859 12805 12903 12905
+ 1 12862
= 12863 12907
= 12861 1
* 51 12797
+ 11358 12910
* 51 12801
+ 11358 12912
= 12913 1
+ 51 12910
+ 51 12912
= 12916 216
= 12912 1
* 51 12796
+ 55 12919
* 51 12800
+ 9684 12921
= 12922 1
+ 1 12919
+ 5 12921
= 12925 8
= 12921 1
* 51 12593
+ 55 12928
* 51 339
+ 9684 12930
= 12931 1
+ 1 12928
+ 5 12930
= 12934 8
spec 56 12593 1577
refl 12933
law 12937
subst 12935 12928 12593 12936 12938
+ 1 12930
= 12931 12940
refl 12929
law 12942
subst 12941 55 1 9781 12943
subst 12932 12933 12796 12939 12944
spec 10681 1 10682
spec 10680 12593 12946
subst 12927 12929 12796 12945 12947
refl 12924
law 12949
subst 12926 12919 12796 12948 12950
+ 1 12921
= 12922 12952
refl 12920
law 12954
subst 12953 55 1 9781 12955
subst 12923 12924 12797 12951 12956
spec 10680 12796 12946
subst 12918 12920 12797 12957 12958
refl 12915
law 12960
subst 12917 12910 12797 12959 12961
+ 1 12912
= 12913 12963
refl 12911
law 12965
subst 12964 11358 51 11373 12966
subst 12914 12915 12798 12962 12967
spec 11380 12797 11381
subst 12909 12911 12798 12968 12969
refl 12860
law 12971
subst 12908 12858 12798 12970 12972
subst 12864 12865 12806 12906 12973
spec 9380 1 9381
spec 9379 12798 12975
subst 12804 12860 12806 12974 12976
subst 12804 12806 12607 12857 12977
* 216 12609
* 9376 12612
= 12980 9377
= 12612 1
* 216 216
* 9376 9376
= 12984 1
+ 216 12796
spec 11232 12796 11822
* 1 216
+ 11378 12988
* 51 9376
* 5 9376
+ 12990 12991
= 12992 1
+ 216 12988
+ 9376 12991
= 12995 11231
= 12991 1
+ 52 12593
+ 9208 339
+ 1 339
= 12999 13000
refl 12998
law 13002
subst 13001 52 1 9270 13003
spec 9277 1 9278
subst 12997 12998 12796 13004 13005
refl 12994
law 13007
subst 12996 12988 12796 13006 13008
+ 1 12991
= 12992 13010
= 12990 1
+ 11358 9684
= 13013 1
+ 51 55
+ 51 9684
= 13016 216
refl 13015
law 13018
subst 13017 55 1 9781 13019
+ 1 9684
= 13013 13021
refl 11379
law 13023
subst 13022 11358 51 11373 13024
subst 13014 13015 216 13020 13025
spec 11380 1 11381
subst 13012 11379 216 13026 13027
refl 12989
law 13029
subst 13011 11378 216 13028 13030
subst 12993 12994 12986 13009 13031
spec 9379 216 12975
subst 12985 12989 12986 13032 13033
subst 12985 12986 12798 12987 13034
* 216 193
* 9376 6
= 13037 9377
refl 13036
law 13039
subst 13038 193 216 11844 13040
* 1 6
= 12612 13042
refl 12609
law 13044
subst 13043 193 216 11844 13045
subst 12982 13036 12983 13041 13046
subst 12982 12983 12798 13035 13047
refl 12979
law 13049
subst 12981 12609 12798 13048 13050
* 1 12612
= 12613 13052
refl 12610
law 13054
subst 13053 193 216 11844 13055
subst 12795 12979 12799 13051 13056
subst 12795 12799 12607 12978 13057
refl 12611
law 13059
subst 12794 12610 12607 13058 13060
subst 12616 12776 12617 12793 13061
subst 12616 12617 12608 12775 13062
subst 12615 12611 12608 13063 13060
+ 51 216
+ 51 12796
* 13065 13066
+ 51 9376
+ 51 12800
* 13068 13069
= 13070 1
+ 1 12805
+ 51 13072
+ 13066 13073
+ 5 12807
+ 51 13075
+ 13069 13076
= 13077 1
+ 12796 13073
+ 51 13079
+ 12800 13076
+ 51 13081
= 13082 216
= 13081 1
+ 12593 13073
+ 1 13085
+ 339 13076
+ 5 13087
= 13088 8
= 13087 1
+ 12593 13072
+ 51 13091
+ 339 13075
+ 51 13093
= 13094 216
= 13093 1
spec 12829 12805 12830
subst 13096 12823 12605 12834 13097
refl 13092
law 13099
subst 13095 13091 12605 13098 13100
spec 12665 13072 12672
subst 13090 13092 12633 13101 13102
refl 13086
law 13104
subst 13089 13085 12633 13103 13105
spec 12836 13073 12837
subst 13084 13086 12634 13106 13107
subst 13084 12634 12607 12635 13108
refl 13080
law 13110
subst 13083 13079 12607 13109 13111
+ 13069 1
+ 51 12835
= 13113 13114
spec 11233 12796 11234
spec 13115 13073 13116
subst 13078 13080 12608 13112 13117
* 51 13066
* 216 13066
+ 13119 13120
* 51 13069
* 9376 13069
+ 13122 13123
= 13124 1
+ 13066 13120
+ 13069 13123
= 13127 13113
= 13123 1
+ 1 12601
+ 13066 13130
+ 5 12618
+ 13069 13132
= 13133 1
+ 12796 13130
+ 51 13135
+ 12800 13132
+ 51 13137
= 13138 216
= 13137 1
+ 12593 13130
+ 1 13141
+ 339 13132
+ 5 13143
= 13144 8
spec 12829 12601 12830
refl 13142
law 13147
subst 13145 13141 12805 13146 13148
spec 12836 13130 12837
subst 13140 13142 13072 13149 13150
refl 13136
law 13152
subst 13139 13135 13072 13151 13153
spec 13115 13130 13116
subst 13134 13136 13073 13154 13155
* 1 13066
+ 13119 13157
* 5 13069
+ 13122 13159
= 13160 1
+ 13066 13157
+ 13069 13159
= 13163 13113
= 13159 1
+ 52 12878
+ 9208 12880
= 13167 1
+ 1 12878
+ 5 12880
= 13170 8
refl 13169
law 13172
subst 13171 12878 12601 12887 13173
+ 1 12880
= 13167 13175
refl 13166
law 13177
subst 13176 52 1 9270 13178
subst 13168 13169 13130 13174 13179
spec 9277 12796 9278
subst 13165 13166 13130 13180 13181
refl 13162
law 13183
subst 13164 13157 13130 13182 13184
+ 1 13159
= 13160 13186
= 13122 1
+ 11358 12919
+ 11358 12921
= 13190 1
+ 51 12919
+ 51 12921
= 13193 216
refl 13192
law 13195
subst 13194 12919 12796 12948 13196
= 13190 12952
refl 13189
law 13199
subst 13198 11358 51 11373 13200
subst 13191 13192 13066 13197 13201
spec 11380 12796 11381
subst 13188 13189 13066 13202 13203
refl 13158
law 13205
subst 13187 13119 13066 13204 13206
subst 13161 13162 13131 13185 13207
spec 9379 13066 12975
subst 13129 13158 13131 13208 13209
subst 13129 13131 13073 13156 13210
refl 13126
law 13212
subst 13128 13120 13073 13211 13213
+ 1 13123
= 13124 13215
refl 13121
law 13217
subst 13216 13119 13066 13204 13218
subst 13125 13126 13074 13214 13219
* 13068 1
+ 55 9377
= 13221 13222
spec 9380 216 9381
spec 13223 13066 13224
subst 13071 13121 13074 13220 13225
subst 13071 13074 12608 13118 13226
* 193 1
s 13228
* 13065 13229
* 13068 12598
= 13231 13221
= 12598 1
+ 12796 51
+ 12800 51
= 13235 1
+ 51 12593
+ 1 13237
spec 10713 12593 10715
+ 12593 51
+ 1 13240
+ 339 51
+ 5 13242
= 13243 8
= 12663 13000
spec 15 12593 1577
spec 13245 51 13246
refl 13241
law 13248
subst 13244 13240 13237 13247 13249
spec 12836 51 12837
subst 13236 13241 13238 13250 13251
subst 13236 13238 13066 13239 13252
s 12796
= 1 13235
+ 12796 0
s 13256
+ 12800 0
s 13258
= 13259 193
add0 12796
law 13261
refl 13257
law 13263
subst 13260 13256 12796 13262 13264
addS 12796 0
law 13266
subst 13236 13257 13254 13265 13267
refl 13234
law 13269
subst 13255 13234 13254 13268 13270
= 12598 193
= 12597 1
* 216 1
* 9376 5
= 13275 1
+ 55 12593
+ 9684 339
= 13278 13000
refl 13277
law 13280
subst 13279 55 1 9781 13281
spec 9379 1 12975
subst 13276 13277 12796 13282 13283
= 12597 64
refl 13228
law 13286
subst 13285 193 216 11844 13287
subst 13273 13274 12796 13284 13288
refl 13229
law 13290
subst 13272 13228 12796 13289 13291
subst 13233 13254 13234 13271 13292
subst 13233 13234 13066 13253 13293
refl 13230
law 13295
subst 13232 13229 13066 13294 13296
* 1 12598
= 12599 13298
s 193
= 5210 1
+ 216 51
+ 9376 51
= 13303 1
+ 51 11825
+ 51 11794
= 13306 216
refl 13305
law 13308
subst 13307 11825 216 11827 13309
spec 11232 51 11822
subst 13304 13305 13065 13310 13311
s 216
= 1 13303
+ 216 0
s 13315
+ 9376 0
s 13317
= 13318 193
add0 216
law 13320
refl 13316
law 13322
subst 13319 13315 216 13321 13323
addS 216 0
law 13325
subst 13304 13316 13313 13324 13326
refl 13302
law 13328
subst 13314 13302 13313 13327 13329
= 5210 193
refl 13300
law 13332
subst 13331 193 216 11844 13333
subst 13301 13313 13302 13330 13334
subst 13301 13302 13065 13312 13335
* 13300 13229
refl 13337
law 13338
subst 13299 13300 13065 13336 13339
subst 12600 13230 13067 13297 13340
subst 12600 13067 12608 13227 13341
subst 12600 12608 12611 13064 13342
subst 12596 193 5 5677 13343
mp 12589 12590 13344
intro 13345
mp 12586 1577 13346
intro 13347
gen 13348
mp 196 12579 13349
intro 13350
dne 13351
intro 13352
gen 13353
mp 347 12578 13354
intro 13355
spec 198 1 1577
= 0 1
imp 13358 89
imp 229 13359
spec 189 0 1577
spec 13360 1 13361
mp 229 13362 1577
subst 900 1 0 1577 3805
mp 13358 13363 13364
intro 13365
mp 192 13357 13366
intro 13367
gen 13368
mp 338 13356 13369
intro 13370
imp 316 89
all 13372
= 7810 17
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 616 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
* 193 5
spec 300 13384 1577
spec 13383 17 13385
imp 624 89
all 13387
imp 13388 89
spec 13387 1 1577
imp 7817 624
* 381 1
+ 13392 5
= 13393 512
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 2029 13398
imp 13399 89
imp 13400 2038
all 13401
= 309 519
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 307 13407
imp 13408 89
= 519 318
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 307 13414
imp 13415 89
imp 13409 13416
all 13417
all 13418
spec 329 112 1577
spec 13419 17 13420
spec 13402 5 13421
spec 13391 1 13422
mp 316 13423 1577
mp 325 13390 13424
intro 13425
mp 13389 1577 13426
intro 13427
gen 13428
mp 13373 13386 13429
intro 13430
dne 13431
gen 13432
gen 13433
gen 13434
mp 336 13371 13435
intro 13436
mp 315 1577 7956
intro 13438
dne 13439
mp 307 1577 13440
mp 313 1577 1577
intro 13442
intro 13443
mp 315 1577 13444
intro 13445
dne 13446
spec 464 1 1577
= 1 7969
subst 13449 309 127 1577 7977
subst 6444 309 318 7978 13450
mp 319 13448 13451
intro 13452
mp 466 1577 13453
intro 13454
gen 13455
mp 312 13447 13456
intro 13457
dne 13458
mp 322 13441 13459
intro 13460
intro 13461
gen 13462
gen 13463
gen 13464
gen 13465
mp 330 13437 13466
intro 13467
= 289 168
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 287 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 299 13478
all 13479
+ 12580 5
= 13481 0
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 5577 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
ind 299
+ 58 0
= 13493 0
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 220 13498
imp 13499 89
spec 13489 0 1577
mp 220 1577 11763
* 193 0
+ 13503 0
= 13504 0
spec 13495 0 1577
* 6 0
+ 13507 0
= 13508 1
mul0 193
law 13510
add0 13503
law 13512
subst 13509 13503 0 13511 13513
mp 13505 13506 13514
intro 13515
mp 13497 13502 13516
intro 13517
mp 13500 13501 13518
intro 13519
mp 13491 13492 13520
+ 571 5
= 13522 283
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 1264 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
mp 293 1577 1577
intro 13533
intro 13534
mp 295 1577 13535
intro 13536
dne 13537
+ 8013 5
= 13539 561
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 1136 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
= 6 283
imp 13550 89
= 5205 561
imp 13552 89
all 13553
imp 13554 89
+ 571 168
= 13556 283
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13555 13561
imp 13562 89
spec 13547 6 1577
imp 5029 89
imp 13565 5244
imp 927 13566
spec 210 6 1577
spec 13567 283 13568
mp 7230 13569 1577
mp 13551 13570 1577
mp 13555 1577 13571
+ 288 6
= 13573 168
spec 13558 1 1577
+ 568 168
= 13576 1
s 289
s 7999
= 13579 193
refl 13578
law 13581
subst 13580 289 17 1577 13582
addS 288 5
law 13584
subst 13577 13578 168 13583 13585
mp 13574 13575 13586
intro 13587
mp 13560 13572 13588
intro 13589
mp 13563 13564 13590
intro 13591
mp 13549 1577 13592
intro 13593
+ 571 0
= 13595 283
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 8739 13600
imp 13601 89
spec 13547 0 1577
spec 220 112 1577
mp 8739 1577 13604
* 283 193
+ 13606 0
= 13607 168
spec 13597 193 1577
+ 8430 0
= 13610 1
+ 288 283
= 8274 1
+ 64 1
+ 64 168
= 13614 13615
subst 971 6 283 1577 5272
refl 283
law 13618
subst 3121 283 6 13617 13619
+ 58 6
refl 13621
law 13622
subst 13616 6 283 13620 13623
subst 13613 13573 168 13586 13624
mulS 283 1
law 13626
add0 13606
law 13628
subst 13611 13606 13612 13627 13629
subst 13611 13612 168 13625 13630
mp 13608 13609 13631
intro 13632
mp 13599 13605 13633
intro 13634
mp 13602 13603 13635
intro 13636
mp 13549 1577 13637
intro 13638
mp 13551 13594 13639
intro 13640
dne 13641
mp 13549 1577 13642
intro 13643
gen 13644
mp 292 13538 13645
intro 13646
dne 13647
intro 13648
mp 295 1577 8164
intro 13650
dne 13651
mp 287 13649 13652
mp 13532 1577 13653
intro 13654
gen 13655
mp 298 1577 13656
intro 13657
dne 13658
intro 13659
gen 13660
mp 13480 13521 13661
gen 13662
mp 301 13468 13663
intro 13664
= 8 283
imp 13666 89
all 13667
imp 13668 89
imp 13669 268
imp 229 13670
all 13671
imp 13672 272
imp 13673 89
imp 13674 89
imp 229 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 280 13680
all 13681
= 8 0
imp 13683 89
all 13684
imp 13685 89
imp 13686 268
imp 229 13687
all 13688
imp 13689 200
imp 13690 89
imp 13691 89
imp 229 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
ind 280
= 59 168
imp 13699 89
all 13700
imp 13701 89
imp 13686 13702
imp 229 13703
all 13704
imp 102 89
imp 13705 13706
imp 13707 89
imp 13708 89
imp 220 13709
imp 13710 89
spec 13695 193 1577
= 216 0
imp 13713 89
all 13714
imp 13715 89
spec 181 0 1577
spec 5652 1 5653
spec 5651 0 13718
mp 229 13719 1577
mp 13686 13720 1577
mp 13716 13717 13721
intro 13722
dne 13723
intro 13724
intro 13725
gen 13726
mp 13705 1577 13727
mp 102 13728 5612
intro 13729
mp 13708 13502 13730
intro 13731
mp 13711 13712 13732
intro 13733
mp 13697 13698 13734
= 8 561
imp 13736 89
all 13737
imp 13738 89
imp 13739 268
imp 229 13740
all 13741
imp 635 89
imp 13742 13743
imp 13744 89
imp 13745 89
imp 229 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
* 5 168
= 216 13752
imp 13753 89
all 13754
imp 13755 89
* 17 283
= 59 13757
imp 13758 89
all 13759
imp 13760 89
imp 13669 13761
imp 229 13762
all 13763
= 113 13752
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13764 13769
imp 13770 89
imp 13771 89
imp 13756 13772
imp 13773 89
spec 13749 13042 1577
spec 236 1 1577
spec 235 6 13776
mp 229 13777 1577
spec 220 5 1577
mp 5643 13778 13779
mp 13756 1577 13780
imp 971 89
= 70 112
imp 13783 89
all 13784
imp 13785 89
= 70 148
imp 13787 89
all 13788
imp 13789 89
imp 13786 13790
spec 249 1 1577
spec 248 5 13792
spec 13791 168 13793
imp 363 416
imp 229 13795
spec 13796 1 1577
mp 229 13797 1577
spec 251 17 11065
spec 209 168 8531
mp 13669 13800 1577
mp 13782 13801 1577
mp 287 13799 13802
mp 264 13798 13803
mp 268 13794 13804
mp 13761 1577 13805
intro 13806
= 64 13752
spec 13759 5 1577
= 11186 13757
subst 900 1 168 1577 3805
* 1 283
= 288 13812
spec 66 168 1577
spec 13813 5 13814
subst 13810 168 1 13811 13815
mp 13808 13809 13816
intro 13817
mp 13761 1577 13818
intro 13819
mp 13782 13807 13820
intro 13821
dne 13822
intro 13823
intro 13824
gen 13825
mp 13764 1577 13826
= 8 13752
imp 13828 89
all 13829
imp 13830 89
spec 5350 1 5351
spec 8686 13042 13832
mp 121 13833 1577
spec 259 1 1577
spec 258 6 13835
mp 5643 13836 13779
mp 13831 13834 13837
mp 13768 13827 13838
intro 13839
mp 13771 13781 13840
intro 13841
mp 13774 13775 13842
intro 13843
intro 13844
mp 121 1577 1577
intro 13846
intro 13847
mp 273 1577 13848
intro 13849
dne 13850
mp 121 13845 13851
intro 13852
mp 271 1577 1577
intro 13854
intro 13855
mp 273 1577 13856
intro 13857
dne 13858
mp 271 13853 13859
intro 13860
mp 274 1577 1577
intro 13862
intro 13863
mp 276 1577 13864
intro 13865
dne 13866
mp 274 13861 13867
intro 13868
mp 276 1577 7191
intro 13870
dne 13871
mp 229 13869 13872
intro 13873
mp 277 13874 1577
mp 13751 1577 13875
intro 13876
gen 13877
mp 279 1577 13878
intro 13879
dne 13880
intro 13881
gen 13882
mp 13682 13735 13883
gen 13884
mp 282 13665 13885
intro 13886
+ 9211 1
= 13888 69
imp 13889 89
all 13890
imp 13891 89
= 25 9211
imp 13893 89
all 13894
imp 13895 89
= 113 10065
imp 13897 89
all 13898
imp 13899 89
+ 10065 1
= 13901 5
imp 13902 89
all 13903
imp 13904 89
imp 13905 121
imp 13900 13906
spec 8687 9208 8688
spec 13907 59 13908
= 5 9208
spec 8538 9208 8539
= 1 9211
refl 9208
law 13913
subst 13912 9208 5 9234 13914
mp 13910 13911 13915
mp 13896 13909 13916
= 13901 148
imp 13918 89
all 13919
imp 13920 89
imp 229 13921
imp 10887 13922
= 147 10076
imp 13924 89
all 13925
imp 13926 89
imp 108 13927
imp 8735 13928
all 13929
* 364 17
+ 13931 1
= 13932 148
imp 13933 89
all 13934
imp 13935 89
imp 108 13936
imp 1076 13937
all 13938
all 13939
spec 157 5 1577
spec 13940 5 13941
spec 13930 51 13942
spec 13923 1 13943
mp 7222 13944 7224
mp 229 13945 1577
mp 13892 13917 13946
intro 13947
gen 13948
gen 13949
mp 260 13887 13950
intro 13951
+ 11796 1
= 13953 11794
imp 13954 89
all 13955
imp 13956 89
= 9943 18
imp 13958 89
all 13959
imp 13960 89
imp 13961 1016
all 13962
spec 166 5 1577
spec 13963 1 13964
spec 164 51 13965
= 169 11794
imp 13967 89
all 13968
imp 13969 89
= 13953 168
imp 13971 89
all 13972
imp 13973 89
+ 10228 1
= 13975 283
imp 13976 89
all 13977
imp 13978 89
= 13975 5
imp 13980 89
all 13981
imp 13982 89
imp 927 13983
imp 13979 13984
+ 9389 1
= 13986 17
imp 13987 89
all 13988
imp 13989 89
= 13986 5
imp 13991 89
all 13992
imp 13993 89
imp 108 13994
imp 13990 13995
all 13996
spec 125 11794 1577
spec 13997 6 13998
spec 13985 11825 13999
= 11794 6
imp 11798 13983
spec 110 11794 1577
spec 14002 6 14003
subst 971 6 9376 11815 5272
subst 11798 9376 6 14005 11795
mp 14001 14004 14006
mp 13974 14000 14007
= 7 11794
imp 14009 89
all 14010
imp 14011 89
imp 186 927
imp 5188 14013
spec 5253 193 5254
spec 14014 11825 14015
mp 173 14016 1577
= 193 11825
imp 991 186
spec 110 193 1577
spec 14019 11825 14020
subst 11828 11825 216 11827 11842
subst 991 216 11825 14022 11844
mp 14018 14021 14023
mp 14012 14017 14024
mp 13970 14008 14025
mp 13957 13966 14026
intro 14027
gen 14028
gen 14029
mp 253 13952 14030
intro 14031
= 9722 348
imp 14033 89
all 14034
imp 14035 89
* 112 64
= 14037 69
spec 14034 64 1577
* 127 9875
= 14040 1
* 238 5
* 10076 17
= 14043 11186
refl 14042
law 14045
subst 14044 238 17 1577 14046
= 1 14043
spec 10585 1 10586
spec 10111 5 14049
subst 14048 14042 14037 14050 14046
subst 14041 14042 69 14047 14051
mp 14038 14039 14052
intro 14053
mp 14036 1577 14054
intro 14055
gen 14056
mp 241 1577 14057
intro 14058
dne 14059
intro 14060
gen 14061
gen 14062
gen 14063
mp 250 14032 14064
intro 14065
+ 11358 1
= 14067 69
imp 14068 89
all 14069
imp 14070 89
= 216 11358
imp 14072 89
all 14073
imp 14074 89
= 14067 5
imp 14076 89
all 14077
imp 14078 89
imp 14079 229
imp 14075 14080
spec 5652 11358 5653
spec 14081 59 14082
= 51 11358
= 51 1
imp 14085 229
spec 110 51 1577
spec 14086 11358 14087
= 1 11358
refl 11358
law 14090
subst 14089 11358 51 11373 14091
mp 14084 14088 14092
mp 14075 14083 14093
= 14067 148
imp 14095 89
all 14096
imp 14097 89
imp 229 14098
imp 493 14099
= 8751 10076
imp 14101 89
all 14102
imp 14103 89
imp 108 14104
imp 359 14105
all 14106
spec 8766 5 8767
spec 14107 51 14108
spec 14100 1 14109
mp 225 14110 1577
mp 229 14111 1577
mp 14071 14094 14112
intro 14113
intro 14114
gen 14115
gen 14116
mp 237 14066 14117
intro 14118
spec 5660 1 5661
mp 97 14120 10851
gen 14121
mp 221 14119 14122
intro 14123
spec 5253 1 5254
spec 5525 5 14125
mp 108 5713 1577
mp 187 14127 1577
mp 186 14126 14128
mp 204 14129 1577
mp 5331 5332 14130
intro 14131
dne 14132
intro 14133
intro 14134
gen 14135
gen 14136
mp 215 14124 14137
intro 14138
mp 192 13357 1577
spec 961 1 1577
+ 561 5
= 14142 1
= 1 133
refl 135
law 14145
subst 14144 135 17 1577 14146
subst 759 17 135 14147 9032
= 14142 128
+ 51 7042
+ 112 193
+ 127 6
= 1 14152
= 14152 1
+ 112 216
+ 127 9376
= 14156 1
+ 51 113
+ 51 6868
= 14159 216
spec 9614 1 9615
refl 14158
law 14162
subst 14160 113 7042 14161 14163
+ 127 216
+ 51 128
= 14165 14166
spec 9626 51 9627
spec 14167 1 14168
subst 14157 14158 14150 14164 14169
= 14152 128
refl 14151
law 14172
subst 14171 193 216 11844 14173
subst 14154 14155 14150 14170 14174
subst 14153 14151 14150 14175 14173
+ 10020 1
+ 9357 5
= 14178 1
+ 9357 1
= 14180 14166
spec 11233 112 11234
spec 14181 1 14182
subst 14179 14158 14150 14164 14183
= 14142 13
refl 665
law 14186
subst 14185 283 10020 10246 14187
subst 14143 14177 14150 14184 14188
subst 14143 14150 14151 14176 14189
subst 14149 193 5 5677 14190
subst 14143 135 17 14148 14191
mp 5307 14141 14192
intro 14193
mp 963 1577 14194
intro 14195
gen 14196
mp 196 14140 14197
intro 14198
dne 14199
mp 5310 1577 14200
intro 14201
= 112 113
= 1 10232
refl 11801
law 14205
subst 14204 11801 17 12215 14206
subst 14203 0 1 13364 14207
subst 1903 25 5 1577 14208
mp 37 1577 14209
intro 14210
dne 14211
mp 5310 1577 14212
intro 14213
mp 192 14202 14214
intro 14215
dne 14216
mp 5310 1577 14217
intro 14218
gen 14219
mp 107 1577 14220
intro 14221
dne 14222
intro 14223
intro 14224
gen 14225
gen 14226
mp 211 14139 14227
intro 14228
= 8 168
imp 14230 89
all 14231
imp 14232 89
imp 896 14233
all 14234
imp 206 14235
all 14236
imp 97 89
imp 14238 13686
all 14239
ind 206
mp 97 1577 10851
intro 14242
dne 14243
intro 14244
gen 14245
mp 14240 14241 14246
= 25 283
imp 14248 89
all 14249
imp 14250 89
spec 175 1 1577
spec 174 17 14252
imp 13743 363
spec 14254 1 1577
spec 3807 1 3808
mp 121 14256 1577
subst 4975 193 5 5677 14257
mp 5310 1577 14258
intro 14259
mp 272 14255 14260
mp 264 14253 14261
subst 13739 193 5 5677 14262
mp 14251 1577 14263
intro 14264
gen 14265
mp 196 14140 14266
intro 14267
dne 14268
mp 14233 1577 14269
intro 14270
spec 97 6 1577
subst 13669 0 1 13364 14272
mp 14233 1577 14273
intro 14274
mp 192 14271 14275
intro 14276
dne 14277
intro 14278
gen 14279
intro 14280
gen 14281
mp 14237 14247 14282
mp 207 14229 14283
intro 14284
= 193 0
imp 14286 89
imp 987 89
all 14288
imp 14289 89
imp 14287 14290
imp 198 14291
all 14292
= 0 0
imp 14294 89
= 0 193
imp 14296 89
all 14297
imp 14298 89
imp 14295 14299
ind 198
refl 0
law 14302
mp 14294 1577 14303
intro 14304
dne 14305
intro 14306
mp 14300 14301 14307
spec 14288 1 1577
mp 5515 14309 5538
intro 14310
intro 14311
intro 14312
gen 14313
mp 14293 14308 14314
mp 199 14285 14315
intro 14316
mp 186 14126 1577
spec 110 1 1577
spec 109 5 14319
mp 900 14320 5715
mp 204 14318 14321
mp 5331 5332 14322
intro 14323
intro 14324
gen 14325
gen 14326
mp 190 14317 14327
intro 14328
nz 1
law 14330
+ 5 193
= 14332 11799
+ 1 6
= 14334 11830
imp 14335 989
+ 1 168
= 14337 13
= 168 5
imp 14338 14339
all 14340
spec 46 193 1577
spec 14341 0 14342
spec 14336 5 14343
+ 17 6
= 14345 1
= 1 11801
refl 11799
law 14348
subst 14347 11799 5 11805 14349
subst 11778 5 11799 14350 1577
+ 17 9376
= 14352 1
+ 17 216
= 14354 11788
spec 9467 51 9468
spec 14355 1 14356
subst 14353 10712 11775 11786 14357
= 14345 25
refl 14332
law 14360
subst 14359 193 216 11844 14361
subst 14346 10711 11775 14358 14362
subst 14346 11775 7 11820 14363
subst 14346 7 11799 14351 14364
mp 14333 14344 14365
mp 14286 14331 14366
mp 89 1577 14367
intro 14368
gen 14369
mp 179 1577 14370
intro 14371
dne 14372
intro 14373
gen 14374
mp 182 14329 14375
intro 14376
spec 5186 1 1577
+ 283 5
= 14379 193
= 1 135
refl 25
law 14382
subst 14381 25 5 1577 14383
subst 950 5 25 14384 1928
= 14379 1
+ 51 42
s 25
s 135
= 1 14389
= 14389 1
+ 42 51
+ 5 112
+ 14393 51
= 14394 1
+ 1 11779
spec 10713 17 10715
+ 1 11796
+ 5 10228
= 14399 8
refl 14398
law 14401
subst 14400 11796 11779 12210 14402
+ 14393 1
= 14404 9465
spec 22 17 9157
spec 14405 51 14406
subst 14395 14398 14396 14403 14407
subst 14395 14396 14387 14397 14408
s 42
= 1 14394
+ 42 0
s 14412
+ 14393 0
s 14414
= 14415 193
add0 42
law 14417
refl 14413
law 14419
subst 14416 14412 42 14418 14420
addS 42 0
law 14422
subst 14395 14413 14410 14421 14423
refl 14392
law 14425
subst 14411 14392 14410 14424 14426
= 14389 193
spec 7043 1 7044
refl 14388
law 14430
subst 14428 25 42 14429 14431
subst 14391 14410 14392 14427 14432
subst 14391 14392 14387 14409 14433
subst 14390 14388 14387 14434 14431
+ 10020 5
= 14436 1
+ 51 135
= 14438 216
refl 11788
law 14440
subst 14439 25 42 14429 14441
= 14177 14158
spec 11233 17 11234
spec 14443 1 14444
subst 14437 11788 14387 14442 14445
= 14379 13
refl 169
law 14448
subst 14447 168 11779 12225 14449
subst 14386 11787 14387 14446 14450
subst 14386 14387 14388 14435 14451
subst 14380 25 5 14385 14452
mp 170 14378 14453
intro 14454
mp 5188 1577 14455
intro 14456
gen 14457
mp 107 1577 14458
intro 14459
dne 14460
intro 14461
gen 14462
gen 14463
mp 176 14377 14464
intro 14465
spec 130 1 1577
+ 113 5
= 14468 18
= 9943 113
= 6868 112
imp 14470 14471
= 6754 8
= 6753 5
imp 14473 14474
all 14475
spec 40 113 1577
spec 14476 17 14477
spec 14472 5 14478
+ 6868 17
= 14480 1
+ 1 14393
+ 133 5
= 1 14483
= 14483 1
+ 17 127
+ 14486 5
= 14487 1
+ 5 7042
spec 32 112 9483
+ 17 6868
= 14491 25
refl 9465
law 14493
subst 14492 113 7042 14161 14494
+ 14486 1
+ 17 128
= 14496 14497
spec 9114 112 9115
spec 14498 1 14499
subst 14488 9465 14489 14495 14500
subst 14488 14489 14482 14490 14501
= 14483 13
spec 9614 5 9615
refl 159
law 14505
subst 14503 135 14393 14504 14506
subst 14485 14404 14482 14502 14507
subst 14484 159 14482 14508 14506
+ 7042 5
+ 5 127
+ 14511 17
= 14512 1
+ 1 135
+ 5 133
= 14515 8
refl 14514
law 14517
subst 14516 135 14393 14504 14518
+ 14511 1
= 14520 9635
spec 22 112 9157
spec 14521 5 14522
subst 14513 14514 14482 14519 14523
= 14480 42
refl 14468
law 14526
subst 14525 113 7042 14161 14527
subst 14481 14510 14482 14524 14528
subst 14481 14482 159 14509 14529
subst 14481 159 18 1577 14530
mp 14469 14479 14531
mp 114 14467 14532
intro 14533
mp 132 1577 14534
intro 14535
gen 14536
mp 162 1577 14537
intro 14538
dne 14539
intro 14540
gen 14541
gen 14542
gen 14543
mp 167 14466 14544
intro 14545
* 364 112
+ 14547 1
= 14548 146
imp 14549 89
all 14550
imp 14551 89
* 512 127
+ 14553 1
= 14554 14547
imp 14555 89
all 14556
imp 14557 89
+ 9851 9722
+ 14547 14559
= 14560 146
spec 14556 14559 1577
+ 9876 64
+ 14553 14563
= 14564 10369
= 1 8996
refl 475
law 14567
subst 14566 475 127 1577 14568
subst 816 127 475 14569 2866
* 8996 5
+ 9876 14571
+ 14553 14572
* 8996 1
= 14573 14574
= 1 6868
refl 113
law 14577
subst 14576 113 17 1577 14578
subst 759 17 113 14579 9032
= 14573 1
+ 9851 9991
+ 9038 14582
+ 64 14583
* 475 113
* 8996 6868
= 1 14586
= 14586 1
+ 5 364
* 14589 7042
+ 17 512
* 14591 14511
= 14592 1
+ 64 9851
+ 9038 9991
+ 14594 14595
+ 9875 9876
* 127 512
+ 9057 14598
+ 14597 14599
= 14600 1
+ 9851 14595
+ 64 14602
+ 9876 14599
+ 9875 14604
= 14605 9894
+ 9876 9084
+ 9057 11218
= 14607 14608
spec 12269 9038 12270
spec 14609 9991 14610
refl 14603
law 14612
subst 14606 14602 14583 14611 14613
+ 14597 1
+ 9875 11218
= 14615 14616
spec 10011 9851 10012
spec 14617 14595 14618
subst 14601 14603 14584 14614 14619
* 5 7042
* 364 7042
+ 14621 14622
* 17 14511
* 512 14511
+ 14624 14625
= 14626 1
+ 14594 14622
+ 14597 14625
= 14629 14615
= 14625 1
+ 9373 14547
+ 9695 14553
= 14633 1
+ 9038 14547
+ 9057 14553
= 14636 9084
spec 9702 112 9703
refl 14635
law 14639
subst 14637 14547 9991 14638 14640
+ 1 14553
= 14633 14642
refl 14632
law 14644
subst 14643 9373 9038 9704 14645
subst 14634 14635 14595 14641 14646
* 512 8
+ 9695 9701
= 14648 14649
* 519 8
* 519 5
+ 14652 12413
= 14651 14653
all 14654
spec 74 364 1577
spec 14655 1 14656
spec 14650 112 14657
subst 14631 14632 14595 14647 14658
refl 14628
law 14660
subst 14630 14622 14595 14659 14661
+ 1 14625
= 14626 14663
= 14624 1
+ 59 9851
+ 69 9876
= 14667 12090
refl 14666
law 14669
subst 14668 59 64 11278 14670
spec 9225 1 9226
spec 72 112 14672
subst 14665 14666 14594 14671 14673
refl 14623
law 14675
subst 14664 14621 14594 14674 14676
subst 14627 14628 14596 14662 14677
* 14591 1
+ 70 9701
= 14679 14680
* 135 1
+ 238 59
= 14682 14683
all 14684
spec 80 5 1577
spec 14685 364 14686
spec 14681 7042 14687
subst 14593 14623 14596 14678 14688
subst 14593 14596 14584 14620 14689
* 14589 113
* 14591 6868
= 14692 14679
refl 14691
law 14694
subst 14693 113 7042 14161 14695
* 1 6868
= 14586 14697
spec 9319 5 9320
refl 14585
law 14700
subst 14698 475 14589 14699 14701
subst 14588 14691 14590 14696 14702
subst 14588 14590 14584 14690 14703
subst 14587 14585 14584 14704 14701
+ 9038 9851
+ 64 14706
+ 9991 14707
+ 9057 9876
+ 9875 14709
+ 14598 14710
= 14711 1
+ 9991 14706
+ 64 14713
+ 14598 14709
+ 9875 14715
= 14716 9894
= 14715 1
+ 9991 9851
+ 9038 14719
+ 14598 9876
+ 9057 14721
= 14722 9084
+ 14598 1
+ 1 14598
= 14724 14725
spec 15 9991 1577
spec 14726 9851 14727
refl 14720
law 14729
subst 14723 14719 14582 14728 14730
+ 14598 9084
+ 9057 14724
= 14732 14733
* 364 519
+ 14735 8
+ 14735 1
+ 5 14737
= 14736 14738
all 14739
spec 34 9991 1577
spec 14740 9038 14741
spec 14734 9851 14742
subst 14718 14720 14583 14731 14743
refl 14714
law 14745
subst 14717 14713 14583 14744 14746
+ 14598 9894
+ 9875 14724
= 14748 14749
spec 14740 64 14741
spec 14750 14706 14751
subst 14712 14714 14584 14747 14752
* 475 1
+ 9851 14754
+ 9991 14755
+ 14598 14572
= 14757 14724
= 14572 1
+ 64 9038
+ 9851 14760
+ 9875 9057
+ 9876 14762
= 14763 1
+ 9851 9038
+ 64 14765
+ 9876 9057
+ 9875 14767
= 14768 9894
spec 12091 9038 12092
refl 14766
law 14771
subst 14769 14765 14706 14770 14772
+ 9876 9894
= 14774 14616
spec 12269 64 12270
spec 14775 9038 14776
subst 14764 14766 14707 14773 14777
= 14572 11218
= 14571 1
* 14589 1
* 14591 5
= 14782 1
+ 59 9373
+ 69 9695
= 14785 1
+ 64 9373
+ 9875 9695
= 14788 9894
refl 14787
law 14790
subst 14789 9373 9038 9704 14791
= 14785 9708
refl 14784
law 14794
subst 14793 59 64 11278 14795
subst 14786 14787 14760 14792 14796
spec 14681 1 14687
subst 14783 14784 14760 14797 14798
= 14571 64
refl 14754
law 14801
subst 14800 475 14589 14699 14802
subst 14780 14781 14760 14799 14803
refl 14755
law 14805
subst 14779 14754 14760 14804 14806
subst 14759 14761 14707 14778 14807
refl 14756
law 14809
subst 14758 14755 14707 14808 14810
+ 1 14572
= 14573 14812
+ 14547 14755
refl 14814
law 14815
subst 14813 14547 9991 14638 14816
subst 14581 14756 14708 14811 14817
subst 14581 14708 14584 14753 14818
subst 14581 14584 14585 14705 14819
subst 14575 113 17 14580 14820
subst 14565 475 127 14570 14821
mp 14561 14562 14822
intro 14823
mp 14558 1577 14824
intro 14825
gen 14826
mp 116 1577 14827
intro 14828
dne 14829
mp 14552 1577 14830
intro 14831
gen 14832
mp 131 1577 14833
intro 14834
dne 14835
intro 14836
intro 14837
gen 14838
gen 14839
gen 14840
gen 14841
mp 158 14546 14842
intro 14843
+ 364 112
+ 14845 1
= 14846 133
imp 14847 89
all 14848
imp 14849 89
+ 512 127
+ 14851 1
= 14852 14845
imp 14853 89
all 14854
imp 14855 89
+ 14845 8
= 14857 133
spec 14854 8 1577
+ 14851 18
= 14860 7042
+ 8996 1
= 14860 14862
= 14860 1
+ 112 364
+ 5 14865
+ 1 14866
+ 475 113
+ 8996 6868
= 1 14869
= 14869 1
+ 14589 7042
+ 14591 14511
= 14873 1
+ 1 14865
+ 5 14875
spec 32 14865 9483
+ 364 7042
+ 5 14878
+ 512 14511
+ 17 14880
= 14881 25
= 14880 1
+ 1 14845
+ 5 14851
= 14885 8
spec 9319 112 9320
refl 14884
law 14888
subst 14886 14845 14865 14887 14889
+ 512 8
+ 5 784
= 14891 14892
+ 519 8
+ 5 768
= 14894 14895
all 14896
spec 34 364 1577
spec 14897 1 14898
spec 14893 112 14899
subst 14883 14884 14875 14890 14900
refl 14879
law 14902
subst 14882 14878 14875 14901 14903
+ 14591 1
+ 17 784
= 14905 14906
spec 9114 364 9115
spec 14907 7042 14908
subst 14874 14879 14876 14904 14909
subst 14874 14876 14867 14877 14910
+ 14589 113
+ 14591 6868
= 14913 14905
refl 14912
law 14915
subst 14914 113 7042 14161 14916
+ 1 6868
= 14869 14918
refl 14868
law 14920
subst 14919 475 14589 14699 14921
subst 14871 14912 14872 14917 14922
subst 14871 14872 14867 14911 14923
subst 14870 14868 14867 14924 14921
+ 14865 13
+ 127 512
+ 14927 9166
= 14928 1
+ 1 14589
+ 112 14930
+ 5 14591
+ 127 14932
= 14933 1
+ 112 14589
+ 1 14935
+ 127 14591
+ 5 14937
= 14938 8
+ 127 25
= 14940 14497
spec 9626 5 9627
spec 14941 364 14942
refl 14936
law 14944
subst 14939 14935 14866 14943 14945
spec 9636 14589 9637
subst 14934 14936 14867 14946 14947
+ 364 13
+ 112 14949
+ 512 9166
+ 127 14951
= 14952 128
= 14951 1
+ 1 475
+ 5 8996
= 14956 8
refl 14955
law 14958
subst 14957 475 14589 14699 14959
spec 14893 5 14899
subst 14954 14955 14930 14960 14961
refl 14950
law 14963
subst 14953 14949 14930 14962 14964
+ 14927 1
+ 127 784
= 14966 14967
+ 475 1
= 14969 9623
all 14970
spec 23 112 1577
spec 14971 364 14972
spec 14968 13 14973
subst 14929 14950 14931 14965 14974
subst 14929 14931 14867 14948 14975
+ 14865 8
+ 14927 18
= 14978 14966
refl 14977
law 14980
subst 14979 8 13 9425 14981
+ 1 18
= 14860 14983
refl 14857
law 14985
subst 14984 14845 14865 14887 14986
subst 14864 14977 14926 14982 14987
subst 14864 14926 14867 14976 14988
subst 14864 14867 14868 14925 14989
subst 14863 113 17 14580 14990
subst 14861 475 127 14570 14991
mp 14858 14859 14992
intro 14993
mp 14856 1577 14994
intro 14995
gen 14996
mp 116 1577 14997
intro 14998
dne 14999
mp 14850 1577 15000
intro 15001
gen 15002
mp 131 1577 15003
intro 15004
dne 15005
intro 15006
intro 15007
gen 15008
gen 15009
gen 15010
gen 15011
mp 145 14844 15012
intro 15013
= 9634 17
spec 1074 8 1577
+ 364 18
= 15017 1
= 15017 13
= 1 6753
subst 15020 6868 112 1577 6875
subst 1207 112 6868 15021 4450
+ 1 14511
+ 6753 5
= 1 15024
= 15024 1
+ 7039 5
= 15027 1
+ 5 8001
spec 32 127 9483
+ 17 475
= 15031 25
spec 9390 1 9391
refl 9635
law 15034
subst 15032 128 8001 15033 15035
+ 7039 1
+ 17 1072
= 15037 15038
spec 9114 127 9115
spec 15039 1 15040
subst 15028 9635 15029 15036 15041
subst 15028 15029 15023 15030 15042
= 15024 13
spec 9390 5 9391
refl 9943
law 15046
subst 15044 6868 14511 15045 15047
subst 15026 14520 15023 15043 15048
subst 15025 9943 15023 15049 15047
+ 127 13
+ 364 9166
= 15052 1
+ 5 6753
= 15054 8
refl 14918
law 15056
subst 15055 6868 14511 15045 15057
all 14893
spec 34 127 1577
spec 15059 1 15060
spec 9625 5 15061
subst 15053 14918 15023 15058 15062
= 15017 1072
refl 9634
law 15065
subst 15064 8 13 9425 15066
subst 15018 15051 15023 15063 15067
subst 15018 15023 9943 15050 15068
subst 15019 6868 112 15022 15069
subst 15018 113 17 14580 15070
mp 15015 15016 15071
intro 15072
mp 1076 1577 15073
intro 15074
gen 15075
mp 116 1577 15076
intro 15077
dne 15078
mp 1016 1577 15079
intro 15080
gen 15081
mp 116 1577 15082
intro 15083
dne 15084
intro 15085
intro 15086
gen 15087
gen 15088
gen 15089
mp 126 15014 15090
intro 15091
= 11799 1
spec 106 0 1577
= 11801 1
subst 15095 5 1 1577 11805
mp 15093 15094 15096
intro 15097
intro 15098
gen 15099
gen 15100
mp 111 15092 15101
intro 15102
= 11825 193
spec 100 51 1577
subst 940 193 216 11844 5538
subst 11829 216 193 15106 11827
mp 15104 15105 15107
intro 15108
gen 15109
mp 103 15103 15110
intro 15111
spec 95 1 1577
spec 3 1 1577
mp 3 15113 15114
intro 15115
gen 15116
mp 98 15112 15117
intro 15118
= 11830 1
spec 90 0 1577
mp 15120 15121 11834
intro 15122
gen 15123
mp 93 15119 15124
intro 15125
* 69 193
* 5 193
* 17 15128
= 15127 15129
imp 84 15130
all 15131
* 59 0
* 1 0
* 5 15134
= 15133 15135
ind 84
* 69 0
= 15138 1
* 5 0
* 17 0
= 15141 70
= 1 15140
mul0 1
law 15144
refl 15134
law 15146
subst 15143 15134 0 15145 15147
refl 15140
law 15149
subst 15142 0 15134 15148 15150
= 1 15141
mul0 5
law 15153
subst 15152 15140 0 15154 15150
subst 13358 15140 15135 15151 15155
mul0 59
law 15157
subst 15139 0 15135 15156 15158
mp 15136 15137 15159
* 348 6
= 15161 1
+ 82 69
* 348 5
+ 15164 348
= 15165 1
+ 83 69
+ 12520 348
= 15168 1
+ 59 5
* 17 15170
+ 69 17
* 112 15172
= 15173 238
* 17 6
= 1 15175
mulS 5 1
law 15177
refl 15128
law 15179
subst 15176 15128 15170 15178 15180
refl 15171
law 15182
subst 15174 15170 15128 15181 15183
= 1 15173
+ 69 1
* 112 15186
+ 12520 238
= 15187 15188
spec 10079 59 10080
spec 15189 5 15190
subst 15185 15171 15167 15191 15183
subst 15169 15171 15129 15184 15192
= 15165 11583
refl 15163
law 15195
subst 15194 82 83 1577 15196
subst 15166 15167 15129 15193 15197
mulS 69 1
law 15199
subst 15162 15163 15129 15198 15200
intro 15201
gen 15202
mp 15132 15160 15203
gen 15204
gen 15205
mp 87 15126 15206
intro 15207
+ 112 17
* 15209 5
= 15210 1
* 1 18
* 5 15209
= 15213 1
+ 11186 64
+ 9851 9875
= 15216 1
+ 70 64
+ 148 9875
+ 148 1
= 15219 15220
spec 66 1 1577
spec 65 5 15222
refl 15218
law 15224
subst 15221 64 59 15223 15225
+ 1 9875
= 15216 15227
spec 65 17 15222
refl 15215
law 15230
subst 15228 11186 70 15229 15231
subst 15217 15218 77 15226 15232
* 5 113
+ 9851 59
= 15234 15235
spec 73 17 9262
spec 15236 5 15237
subst 15214 15215 77 15233 15238
* 15209 1
* 1 15209
= 15240 15241
spec 66 18 1577
spec 15242 1 15243
subst 15211 15212 77 15239 15244
gen 15245
gen 15246
gen 15247
mp 81 15208 15248
intro 15249
* 17 14332
* 17 193
+ 69 15252
= 15251 15253
imp 72 15254
all 15255
* 5 11830
+ 59 15140
= 15257 15258
ind 72
* 17 11799
= 15261 1
= 69 1
+ 59 0
+ 69 0
= 15265 15186
refl 15264
law 15267
subst 15266 0 15140 15155 15268
= 1 15265
add0 59
law 15271
subst 15270 15264 59 15272 15268
subst 15263 15264 15258 15269 15273
= 15261 70
refl 15257
law 15276
subst 15275 11830 1 11834 15277
subst 15262 59 15258 15274 15278
mp 15259 15260 15279
* 112 14345
= 15281 1
* 17 9
s 18
* 112 15284
= 15285 1
+ 68 17
* 112 18
+ 15288 112
= 15289 1
+ 71 17
+ 348 148
+ 15292 112
= 15293 1
+ 70 17
+ 69 15295
+ 148 112
+ 348 15297
+ 348 1
= 15298 15299
* 112 6
= 1 15301
mulS 17 1
law 15303
refl 15252
law 15305
subst 15302 15252 15295 15304 15306
refl 15296
law 15308
subst 15300 15295 15252 15307 15309
+ 15292 1
+ 348 15220
= 15311 15312
+ 9846 5
+ 15314 1
+ 9846 8
= 15315 15316
all 15317
spec 23 69 1577
spec 15318 70 15319
spec 15313 17 15320
subst 15294 15296 15253 15310 15321
= 15289 7042
refl 15287
law 15324
subst 15323 68 71 1577 15325
subst 15290 15291 15253 15322 15326
mulS 17 8
law 15328
subst 15286 15287 15253 15327 15329
= 15281 238
addS 5 1
law 15332
refl 15251
law 15334
subst 15331 14332 9 15333 15335
subst 15282 15283 15253 15330 15336
intro 15337
gen 15338
mp 15256 15280 15339
gen 15340
gen 15341
mp 75 15250 15342
intro 15343
= 15128 13384
imp 65 15345
all 15346
= 15134 48
ind 65
= 15140 1
* 0 5
= 1 15351
spec 49 1 1577
refl 48
law 15354
subst 15352 48 0 15353 15355
subst 15350 0 48 15356 15145
mp 15348 15349 15357
= 15175 1
= 15172 1
+ 64 5
* 6 17
= 1 15362
spec 62 1 1577
spec 61 5 15364
refl 13384
law 15366
subst 15363 13384 15361 15365 15367
= 15172 42
refl 15170
law 15370
subst 15369 59 64 1577 15371
subst 15360 15361 13384 15368 15372
subst 15359 15170 13384 15373 15178
intro 15374
gen 15375
mp 15347 15358 15376
gen 15377
mp 67 15344 15378
intro 15379
* 6 193
+ 15128 193
= 15381 15382
imp 61 15383
all 15384
+ 15134 0
= 13503 15386
ind 61
= 13507 1
+ 15140 0
= 1 15390
add0 15134
law 15392
refl 15386
law 15394
subst 15391 15386 15134 15393 15395
subst 13358 15134 15386 15396 15148
subst 15389 0 15386 15397 13511
mp 15387 15388 15398
* 168 6
= 15400 1
+ 12055 168
= 15402 1
+ 60 6
+ 69 5
+ 15405 168
= 15406 1
+ 60 5
s 15408
+ 15405 17
s 15410
= 15411 1
+ 15170 1
s 15413
+ 15172 5
s 15415
= 15416 1
+ 15170 193
+ 15172 6
= 15419 14334
refl 15418
law 15421
subst 15420 15170 15128 15181 15422
= 1 15419
addS 15170 1
law 15425
subst 15424 15418 15414 15426 15422
subst 15417 15418 15382 15423 15427
= 15411 193
+ 15405 1
+ 15186 5
= 15430 15431
+ 445 1
+ 15299 5
= 15433 15434
all 15435
spec 29 59 1577
spec 15436 1 15437
spec 15432 5 15438
refl 15409
law 15440
subst 15429 15408 15413 15439 15441
subst 15412 15414 15382 15428 15442
addS 60 5
law 15444
subst 15407 15409 15382 15443 15445
= 15402 14337
subst 15447 58 60 1577 13623
subst 15403 15404 15382 15446 15448
mulS 6 1
law 15450
subst 15401 13621 15382 15449 15451
intro 15452
gen 15453
mp 15385 15399 15454
gen 15455
mp 63 15380 15456
intro 15457
* 51 193
= 15459 193
imp 56 15460
all 15461
* 51 0
= 15463 0
ind 56
mul0 51
law 15466
mp 15464 15465 15467
* 51 6
= 15469 1
+ 55 51
+ 9684 51
= 15472 1
+ 55 0
s 15474
+ 9684 0
s 15476
= 15477 1
s 55
s 9684
= 15480 193
refl 15479
law 15482
subst 15481 55 1 1577 15483
= 15477 193
add0 55
law 15486
refl 15475
law 15488
subst 15485 15474 55 15487 15489
subst 15478 15479 193 15484 15490
addS 55 0
law 15492
subst 15473 15475 193 15491 15493
mulS 51 1
law 15495
subst 15470 15471 193 15494 15496
intro 15497
gen 15498
mp 15462 15468 15499
mp 57 15458 15500
intro 15501
= 9208 1
+ 15134 1
+ 15140 5
= 15505 1
= 15505 13
refl 15504
law 15508
subst 15507 15134 0 15145 15509
subst 15506 2 1 15114 15510
mulS 1 0
law 15512
subst 15503 15504 1 15511 15513
gen 15514
mp 54 15502 15515
intro 15516
* 0 193
= 15518 0
imp 49 15519
all 15520
* 0 0
= 15522 0
ind 49
mul0 0
law 15525
mp 15523 15524 15526
* 0 6
= 15528 1
+ 48 0
+ 15351 0
= 15531 1
add0 48
law 15533
subst 15532 48 0 1577 15534
mulS 0 1
law 15536
subst 15529 15530 0 15535 15537
intro 15538
gen 15539
mp 15521 15527 15540
mp 50 15517 15541
intro 15542
= 113 25
imp 15544 1769
= 128 8
imp 15546 1610
all 15547
spec 40 17 1577
spec 15548 5 15549
spec 15545 1 15550
= 135 1
= 14393 1
spec 14 5 11826
subst 15553 13 8 15554 1577
subst 15552 42 8 15555 14429
mp 36 15551 15556
intro 15557
gen 15558
gen 15559
gen 15560
mp 47 15543 15561
intro 15562
+ 17 193
= 15564 14332
imp 15565 37
imp 38 15566
all 15567
= 11799 11830
imp 15569 104
ind 38
subst 15095 11830 1 11834 1577
subst 782 11799 1 15572 14350
intro 15573
mp 15570 15571 15574
= 14388 9
inj 25 8
law 15577
+ 112 6
= 15579 1
subst 15580 14332 9 15333 1577
= 1 15579
addS 17 1
law 15583
refl 15564
law 15585
subst 15582 15564 14388 15584 15586
subst 14391 15564 9 15581 15587
mp 15576 15578 15588
mp 36 1577 15589
intro 15590
intro 15591
gen 15592
mp 15568 15575 15593
gen 15594
gen 15595
mp 41 15563 15596
intro 15597
+ 112 18
= 15599 1
+ 15209 5
= 15601 1
+ 9166 1
+ 17 112
+ 15604 1
= 15605 9921
spec 9114 17 9115
spec 15606 1 15607
= 15601 13
spec 7043 5 7044
refl 19
law 15611
subst 15609 18 9166 15610 15612
subst 15602 15603 31 15608 15613
= 1 15601
+ 15209 1
= 15616 9920
spec 9945 5 9946
spec 15617 1 15618
subst 15615 19 20 15619 15612
subst 15600 19 31 15614 15620
gen 15621
gen 15622
gen 15623
mp 35 15598 15624
intro 15625
+ 17 13
+ 135 17
= 1 15628
spec 9945 1 9946
spec 9113 5 15630
refl 26
law 15632
subst 15629 26 15627 15631 15633
= 15599 113
refl 20
law 15636
subst 15635 8 13 9425 15637
subst 15600 15627 26 15634 15638
subst 15602 20 26 15639 15619
gen 15640
gen 15641
gen 15642
mp 30 15626 15643
intro 15644
+ 18 193
+ 17 14332
= 15646 15647
imp 21 15648
all 15649
+ 8 0
+ 5 11830
= 15651 15652
ind 21
+ 18 0
= 15655 1
= 18 25
= 1 11799
refl 11830
law 15659
subst 15658 11830 1 11834 15660
refl 8
law 15662
subst 15657 1 11830 15661 15663
add0 8
law 15665
subst 15656 8 15652 15664 15666
mp 15653 15654 15667
+ 15209 6
= 15669 1
s 19
s 15601
= 15672 1
s 20
s 15599
= 15675 1
+ 17 9
+ 112 15284
= 15678 113
= 1 14345
subst 15680 14332 9 15333 14361
refl 15677
law 15682
subst 15679 9 14332 15681 15683
= 1 15678
addS 17 8
law 15686
subst 15685 15677 15674 15687 15683
subst 15676 15677 15647 15684 15688
= 15672 193
refl 15671
law 15691
subst 15690 19 20 1577 15692
subst 15673 15674 15647 15689 15693
addS 18 1
law 15695
subst 15670 15671 15647 15694 15696
intro 15697
gen 15698
mp 15650 15668 15699
gen 15700
gen 15701
mp 24 15645 15702
intro 15703
= 14332 11770
imp 14 15705
all 15706
= 11830 2
ind 14
+ 0 5
= 1 15710
refl 2
law 15712
subst 15711 2 1 15114 15713
subst 15093 1 2 15714 11834
mp 15708 15709 15715
= 15284 1
s 13
= 1 11773
spec 11 1 1577
spec 10 5 15720
subst 15719 11770 15718 15721 11846
= 15284 193
refl 9
law 15724
subst 15723 8 13 1577 15725
subst 15717 15718 11770 15722 15726
subst 14346 9 11770 15727 15333
intro 15728
gen 15729
mp 15707 15716 15730
gen 15731
mp 16 15704 15732
intro 15733
+ 6 193
s 14332
= 15735 15736
imp 10 15737
all 15738
+ 193 0
= 15740 11831
ind 10
+ 6 0
= 15743 1
subst 987 1 11830 15661 5538
add0 193
law 15746
subst 15744 193 11831 15745 15747
mp 15741 15742 15748
+ 168 6
= 15750 1
s 7
s 11776
= 15753 1
s 9
s 15284
= 15756 193
refl 15755
law 15758
subst 15757 9 14332 15681 15759
= 15753 193
refl 15752
law 15762
subst 15761 7 9 1577 15763
subst 15754 15755 15736 15760 15764
addS 6 1
law 15766
subst 15751 15752 15736 15765 15767
intro 15768
gen 15769
mp 15739 15749 15770
gen 15771
mp 12 15734 15772
intro 15773
+ 0 193
= 15775 193
imp 3 15776
all 15777
+ 0 0
= 15779 0
ind 3
add0 0
law 15782
mp 15780 15781 15783
+ 0 6
= 15785 1
s 2
s 15710
= 15788 193
refl 15787
law 15790
subst 15789 2 1 1577 15791
addS 0 1
law 15793
subst 15786 15787 193 15792 15794
intro 15795
gen 15796
mp 15778 15784 15797
mp 4 15774 15798"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n2)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n2)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n3) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n3 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n4 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n2))))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n2))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)))) → (n7 = n8))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n3)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n3 + n11) = n7)) → (n9 = (Nat.succ n7)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n4 + n11) = n8)) → (n10 = (Nat.succ n8)))))))))))))))))))))))) :=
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
