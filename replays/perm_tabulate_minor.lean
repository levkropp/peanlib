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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
+ 11 2
v n7
= 12 13
imp 14 6
all 15
imp 16 6
v n3
= 0 18
imp 17 19
+ 13 2
= 21 10
imp 22 6
all 23
imp 24 6
s 18
= 0 26
imp 25 27
imp 28 6
imp 20 29
imp 30 6
s 4
v n8
* 32 33
s 34
= 3 35
imp 36 6
all 37
imp 38 6
v n9
* 2 35
+ 41 0
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
+ 26 2
v n6
= 50 51
imp 52 6
all 53
imp 54 6
= 2 4
imp 55 56
+ 51 2
= 58 18
imp 59 6
all 60
imp 61 6
= 2 32
imp 62 63
imp 64 6
imp 57 65
imp 66 6
imp 67 6
imp 49 68
imp 69 6
imp 70 6
imp 31 71
imp 72 6
imp 73 6
all 74
imp 75 6
imp 76 6
all 77
imp 78 6
imp 79 6
all 80
imp 81 6
imp 9 82
all 83
+ 32 2
v n5
= 85 86
imp 87 6
all 88
imp 89 6
* 32 18
s 91
= 3 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 0
= 10 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
= 12 40
imp 106 6
all 107
imp 108 6
imp 109 19
+ 40 2
= 111 10
imp 112 6
all 113
imp 114 6
imp 115 27
imp 116 6
imp 110 117
imp 118 6
v n10
* 32 120
s 121
= 3 122
imp 123 6
all 124
imp 125 6
v n11
* 2 122
+ 128 0
= 127 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 126 134
imp 135 6
= 50 33
imp 137 6
all 138
imp 139 6
imp 140 56
+ 33 2
= 142 18
imp 143 6
all 144
imp 145 6
imp 146 63
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 136 151
imp 152 6
imp 153 6
imp 119 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
imp 105 162
imp 90 163
all 164
all 165
imp 166 6
all 167
imp 168 6
imp 169 6
all 170
imp 171 6
imp 84 172
all 173
all 174
all 175
all 176
all 177"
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
= 7 168
imp 875 89
all 876
imp 877 89
imp 878 804
all 879
= 169 563
imp 881 89
all 882
imp 883 89
imp 884 864
all 885
all 886
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 880 893
imp 874 894
all 895
= 7 0
imp 897 89
all 898
imp 899 89
= 562 512
imp 901 89
all 902
imp 903 89
imp 904 762
= 780 127
imp 906 89
all 907
imp 908 89
imp 909 769
imp 910 89
imp 905 911
imp 912 89
= 665 364
imp 914 89
all 915
imp 916 89
imp 917 778
+ 364 1
= 919 112
imp 920 89
all 921
imp 922 89
imp 923 785
imp 924 89
imp 918 925
imp 926 89
imp 927 89
imp 699 928
imp 929 89
imp 930 89
imp 913 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 900 942
all 943
= 169 0
imp 945 89
all 946
imp 947 89
= 562 690
imp 949 89
all 950
imp 951 89
imp 952 762
= 843 127
imp 954 89
all 955
imp 956 89
imp 957 769
imp 958 89
imp 953 959
imp 960 89
* 168 723
s 962
= 7 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 5
= 821 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
= 665 519
imp 977 89
all 978
imp 979 89
imp 980 778
= 764 112
imp 982 89
all 983
imp 984 89
imp 985 785
imp 986 89
imp 981 987
imp 988 89
imp 989 89
imp 976 990
imp 991 89
imp 992 89
imp 961 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 325 1001
imp 948 1002
all 1003
all 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 944 1011
ind 874
= 0 318
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 307 1018
imp 1019 89
imp 1020 801
imp 948 1021
all 1022
all 1023
imp 1024 89
all 1025
imp 1026 89
hyp
spec 1009 0 1028
* 168 0
s 1030
= 7 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 5
= 0 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 939
imp 948 1045
all 1046
all 1047
spec 1025 0 1028
= 169 17
imp 1050 89
all 1051
imp 1052 89
spec 181 5 1028
= 2 17
imp 1055 89
all 1056
imp 1057 89
= 665 0
imp 1059 89
all 1060
imp 1061 89
= 665 5
imp 1063 89
all 1064
imp 1065 89
imp 97 1066
imp 1062 1067
= 562 17
imp 1069 89
all 1070
imp 1071 89
= 562 5
imp 1073 89
all 1074
imp 1075 89
imp 108 1076
imp 1072 1077
all 1078
spec 125 6 1028
spec 1079 0 1080
spec 1068 5 1081
mp 948 1082 1028
spec 97 5 1028
mp 1058 1083 1084
mp 1053 1054 1085
intro 1086
dne 1087
intro 1088
intro 1089
gen 1090
gen 1091
mp 1048 1049 1092
intro 1093
mp 1027 1029 1094
intro 1095
intro 1096
mp 1012 1013 1097
imp 1001 89
all 1099
imp 1100 89
imp 287 1101
spec 1102 1 1028
= 25 168
imp 1104 89
all 1105
imp 1106 89
imp 121 186
imp 740 1108
= 665 17
imp 1110 89
all 1111
imp 1112 89
imp 108 1066
imp 1113 1114
all 1115
spec 125 193 1028
spec 1116 5 1117
spec 1109 6 1118
mp 379 1119 1028
spec 102 5 1028
mp 1107 1120 1121
mp 878 1103 1122
intro 1123
gen 1124
mp 806 1028 1125
s 512
= 169 1127
imp 1128 89
all 1129
imp 1130 89
= 562 821
imp 1132 89
all 1133
imp 1134 89
imp 1135 762
+ 821 1
= 1137 127
imp 1138 89
all 1139
imp 1140 89
imp 1141 769
imp 1142 89
imp 1136 1143
imp 1144 89
* 168 828
s 1146
= 7 1147
imp 1148 89
all 1149
imp 1150 89
v n12
* 1 1147
+ 1153 5
= 1152 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1151 1159
imp 1160 89
= 665 723
imp 1162 89
all 1163
imp 1164 89
imp 1165 778
= 812 112
imp 1167 89
all 1168
imp 1169 89
imp 1170 785
imp 1171 89
imp 1166 1172
imp 1173 89
imp 1174 89
imp 1161 1175
imp 1176 89
imp 1177 89
imp 1145 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 325 1186
imp 1131 1187
all 1188
all 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
s 519
= 169 1197
imp 1198 89
all 1199
imp 1200 89
= 562 828
imp 1202 89
all 1203
imp 1204 89
imp 1205 762
+ 828 1
= 1207 127
imp 1208 89
all 1209
imp 1210 89
imp 1211 769
imp 1212 89
imp 1206 1213
imp 1214 89
* 168 1152
s 1216
= 7 1217
imp 1218 89
all 1219
imp 1220 89
v n13
* 1 1217
+ 1223 5
= 1222 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1221 1229
imp 1230 89
= 665 821
imp 1232 89
all 1233
imp 1234 89
imp 1235 778
= 1137 112
imp 1237 89
all 1238
imp 1239 89
imp 1240 785
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 1231 1245
imp 1246 89
imp 1247 89
imp 1215 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 325 1256
imp 1201 1257
all 1258
all 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
+ 1127 1
= 1267 690
imp 1268 89
all 1269
imp 1270 89
= 5 364
imp 1271 1272
= 843 512
imp 1274 89
all 1275
imp 1276 89
= 5 563
imp 1277 1278
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 993
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
= 665 283
imp 1293 89
all 1294
imp 1295 89
= 7 561
imp 1297 89
all 1298
imp 1299 89
imp 863 89
all 1301
imp 1302 89
imp 1300 1303
spec 1304 17 1028
spec 92 168 1028
mp 1296 1305 1306
s 690
= 169 1308
imp 1309 89
all 1310
imp 1311 89
= 562 1152
imp 1313 89
all 1314
imp 1315 89
imp 1316 762
+ 1152 1
= 1318 127
imp 1319 89
all 1320
imp 1321 89
imp 1322 769
imp 1323 89
imp 1317 1324
imp 1325 89
* 168 1222
s 1327
= 7 1328
imp 1329 89
all 1330
imp 1331 89
v n14
* 1 1328
+ 1334 5
= 1333 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1332 1340
imp 1341 89
= 665 828
imp 1343 89
all 1344
imp 1345 89
imp 1346 778
= 1207 112
imp 1348 89
all 1349
imp 1350 89
imp 1351 785
imp 1352 89
imp 1347 1353
imp 1354 89
imp 1355 89
imp 1342 1356
imp 1357 89
imp 1358 89
imp 1326 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 325 1367
imp 1312 1368
all 1369
all 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
* 1127 5
s 1378
= 665 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 112
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
= 169 690
imp 1393 89
all 1394
imp 1395 89
imp 528 325
imp 1396 1397
all 1398
all 1399
imp 1400 89
imp 1392 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
* 1197 5
s 1409
= 665 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 112
= 17 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
= 169 723
imp 1424 89
all 1425
imp 1426 89
imp 1427 700
all 1428
all 1429
imp 1430 89
imp 1423 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 732 325
imp 683 1440
all 1441
all 1442
imp 1443 89
imp 679 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
all 1452
= 821 692
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 689 1458
imp 1459 89
imp 1460 325
imp 683 1461
all 1462
all 1463
imp 1464 89
imp 679 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
all 1473
all 1474
spec 715 17 1028
spec 1475 5 1476
spec 1453 112 1477
spec 1439 1 1478
s 723
= 169 1480
imp 1481 89
all 1482
imp 1483 89
= 562 1222
imp 1485 89
all 1486
imp 1487 89
imp 1488 762
+ 1222 1
= 1490 127
imp 1491 89
all 1492
imp 1493 89
imp 1494 769
imp 1495 89
imp 1489 1496
imp 1497 89
* 168 1333
s 1499
= 7 1500
imp 1501 89
all 1502
imp 1503 89
v n15
* 1 1500
+ 1506 5
= 1505 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1504 1512
imp 1513 89
= 665 1152
imp 1515 89
all 1516
imp 1517 89
imp 1518 778
= 1318 112
imp 1520 89
all 1521
imp 1522 89
imp 1523 785
imp 1524 89
imp 1519 1525
imp 1526 89
imp 1527 89
imp 1514 1528
imp 1529 89
imp 1530 89
imp 1498 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 325 1539
imp 1484 1540
all 1541
all 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
s 821
= 169 1550
imp 1551 89
all 1552
imp 1553 89
= 562 1333
imp 1555 89
all 1556
imp 1557 89
imp 1558 762
+ 1333 1
= 1560 127
imp 1561 89
all 1562
imp 1563 89
imp 1564 769
imp 1565 89
imp 1559 1566
imp 1567 89
* 168 1505
s 1569
= 7 1570
imp 1571 89
all 1572
imp 1573 89
v n16
* 1 1570
+ 1576 5
= 1575 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1574 1582
imp 1583 89
= 665 1222
imp 1585 89
all 1586
imp 1587 89
imp 1588 778
= 1490 112
imp 1590 89
all 1591
imp 1592 89
imp 1593 785
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1584 1598
imp 1599 89
imp 1600 89
imp 1568 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 325 1609
imp 1554 1610
all 1611
all 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
= 364 318
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 307 1624
imp 1625 89
imp 1626 1539
imp 1484 1627
all 1628
all 1629
imp 1630 89
all 1631
imp 1632 89
spec 1617 5 1028
spec 1631 1 1028
= 5 519
imp 1636 89
* 283 519
s 1638
= 7 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 5
= 690 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
+ 563 1
= 1653 1222
imp 1654 89
all 1655
imp 1656 89
= 5 127
imp 1657 1658
= 1490 364
imp 1660 89
all 1661
imp 1662 89
= 5 561
imp 1663 1664
imp 1665 89
imp 1659 1666
imp 1667 89
imp 1668 1531
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1652 1676
imp 1165 1677
= 169 821
imp 1679 89
all 1680
imp 1681 89
imp 732 1609
imp 1682 1683
all 1684
spec 1685 5 1028
spec 1678 1 1686
mp 1396 1687 1028
= 7 381
imp 1689 89
all 1690
imp 1691 89
* 1 381
+ 1693 5
= 512 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
imp 732 1701
imp 1682 1702
all 1703
all 1704
= 169 828
imp 1706 89
all 1707
imp 1708 89
imp 976 528
imp 1709 1710
all 1711
all 1712
imp 624 1652
imp 1165 1714
imp 1713 1715
= 169 1152
imp 1717 89
all 1718
imp 1719 89
imp 837 699
imp 1720 1721
all 1722
all 1723
imp 1701 732
imp 1682 1725
imp 1724 1726
all 1727
imp 1161 732
imp 511 1729
all 1730
all 1731
imp 528 976
imp 740 1733
imp 1732 1734
all 1735
all 1736
= 821 521
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 518 1742
imp 1743 89
imp 1231 1744
imp 511 1745
all 1746
all 1747
= 690 643
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 641 1753
imp 1754 89
imp 1755 837
imp 740 1756
imp 1748 1757
all 1758
all 1759
all 1760
imp 1342 528
imp 511 1762
all 1763
all 1764
imp 747 1161
imp 740 1766
imp 1765 1767
all 1768
all 1769
all 1770
all 1771
= 1505 725
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 722 1777
imp 1778 89
imp 1779 528
imp 511 1780
all 1781
all 1782
= 1222 521
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 518 1788
imp 1789 89
imp 747 1790
imp 740 1791
imp 1783 1792
all 1793
all 1794
all 1795
all 1796
all 1797
spec 756 512 1028
spec 1798 364 1799
spec 1772 112 1800
spec 1761 17 1801
spec 1737 519 1802
spec 1728 5 1803
spec 1716 1 1804
mp 1705 1805 1028
mp 1396 1806 1028
mp 325 1807 1028
mp 528 1688 1808
intro 1809
= 25 690
imp 1811 89
all 1812
imp 1813 89
= 17 1
imp 1815 89
imp 1816 1066
imp 121 1817
spec 210 5 1028
spec 1818 519 1819
= 665 6
imp 1821 89
all 1822
imp 1823 89
imp 1824 121
spec 252 5 1028
spec 1825 519 1826
mp 1312 1827 1028
mp 1814 1820 1828
mp 1637 1829 1028
mp 1396 1810 1830
mp 1367 1028 1831
intro 1832
= 5 17
imp 1588 1834
= 5 168
imp 1593 1836
imp 1837 89
imp 1835 1838
imp 1839 89
= 1 112
imp 1316 1841
= 1 283
imp 1322 1843
imp 1844 89
imp 1842 1845
imp 1846 89
imp 1847 89
imp 1514 1848
imp 1849 89
imp 1850 89
imp 1840 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
refl 5
law 1860
subst 778 5 519 1028 1861
s 828
+ 1863 1
= 1864 1222
imp 1865 89
all 1866
imp 1867 89
= 5 821
imp 1868 1869
= 1490 828
imp 1871 89
all 1872
imp 1873 89
= 5 1550
imp 1874 1875
imp 1876 89
imp 1870 1877
imp 1878 89
imp 1879 1531
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
* 1308 112
s 1888
= 7 1889
imp 1890 89
all 1891
imp 1892 89
* 1 1889
+ 1894 5
= 127 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
= 1653 1889
imp 1903 89
all 1904
imp 1905 89
+ 1894 364
= 127 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
* 1480 127
s 1915
= 1267 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 512
= 364 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
= 7 1916
imp 1930 89
all 1931
imp 1932 89
+ 1921 5
= 364 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
= 364 1
imp 1941 1942
imp 1929 1943
* 1550 364
s 1945
= 169 1946
imp 1947 89
all 1948
imp 1949 89
* 1 1946
+ 1951 17
= 512 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1950 1957
imp 1958 89
= 7 1946
imp 1960 89
all 1961
imp 1962 89
+ 1951 5
= 512 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 104
imp 1959 1972
all 1973
* 283 512
s 1975
= 169 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 17
= 519 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
= 7 1976
imp 1990 89
all 1991
imp 1992 89
+ 1981 5
= 519 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 2001 104
imp 1989 2002
all 2003
all 2004
= 690 462
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 460 2010
imp 2011 89
= 690 617
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 616 2017
imp 2018 89
imp 2019 104
imp 2012 2020
all 2021
all 2022
all 2023
spec 630 112 1028
spec 2024 17 2025
spec 2005 519 2026
spec 1974 127 2027
spec 1944 1 2028
mp 1914 2029 1028
= 169 425
imp 2031 89
all 2032
imp 2033 89
* 1 425
+ 2035 17
= 364 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
subst 2043 5 519 1028 1028
mp 1902 2030 2044
subst 1887 127 1 2045 1028
subst 1859 519 5 1862 2046
mp 1367 1028 2047
intro 2048
mp 1637 1833 2049
intro 2050
dne 2051
intro 2052
intro 2053
gen 2054
gen 2055
mp 1371 1635 2056
intro 2057
mp 1633 1634 2058
intro 2059
intro 2060
mp 1400 1028 1028
intro 2062
intro 2063
mp 1402 1028 2064
intro 2065
dne 2066
mp 1400 2061 2067
intro 2068
mp 1392 1028 1028
intro 2070
intro 2071
mp 1402 1028 2072
intro 2073
dne 2074
mp 1392 2069 2075
intro 2076
mp 1403 2077 1028
mp 1619 1028 2078
intro 2079
gen 2080
mp 1405 1028 2081
intro 2082
dne 2083
mp 1549 1028 2084
intro 2085
gen 2086
mp 1408 1479 2087
intro 2088
dne 2089
mp 1377 1028 2090
intro 2091
gen 2092
mp 1292 1307 2093
intro 2094
dne 2095
mp 1266 1028 2096
intro 2097
gen 2098
mp 869 1028 2099
intro 2100
dne 2101
mp 1196 1028 2102
intro 2103
gen 2104
mp 872 1126 2105
intro 2106
dne 2107
intro 2108
intro 2109
gen 2110
mp 896 1098 2111
gen 2112
gen 2113
gen 2114
gen 2115
intro 2116
imp 1652 89
all 2118
imp 732 89
all 2120
imp 2121 89
= 821 318
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 307 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
all 2132
spec 335 512 1028
spec 2133 364 2134
spec 2122 5 2135
= 169 1639
imp 2137 89
all 2138
imp 2139 89
+ 1644 17
= 690 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
* 561 690
s 2149
= 7 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 5
= 723 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
= 169 384
imp 2164 89
all 2165
imp 2166 89
* 1 384
+ 2168 17
= 512 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
= 7 384
imp 2177 89
all 2178
imp 2179 89
+ 2168 5
= 512 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
* 561 512
s 2189
= 169 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 17
= 519 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
= 7 2190
imp 2204 89
all 2205
imp 2206 89
+ 2195 5
= 519 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
imp 2215 104
imp 2203 2216
* 563 519
s 2218
= 169 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 17
= 690 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
= 7 2219
imp 2233 89
all 2234
imp 2235 89
+ 2224 5
= 690 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 2244 104
imp 2232 2245
all 2246
* 283 690
s 2248
= 169 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 17
= 723 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
= 7 2249
imp 2263 89
all 2264
imp 2265 89
+ 2254 5
= 723 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 104
imp 2262 2275
all 2276
all 2277
= 821 462
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 460 2283
imp 2284 89
= 821 617
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 616 2290
imp 2291 89
imp 2292 104
imp 2285 2293
all 2294
all 2295
all 2296
spec 630 364 1028
spec 2297 127 2298
spec 2278 17 2299
spec 2247 1 2300
spec 2217 5 2301
= 665 127
imp 2303 89
all 2304
imp 2305 89
= 562 364
imp 2307 89
all 2308
imp 2309 89
imp 2163 2215
imp 2310 2311
imp 976 699
imp 683 2313
all 2314
spec 2315 17 1028
spec 2312 1 2316
mp 2306 2317 1028
mp 1652 2318 1028
mp 2188 2302 2319
mp 2176 2320 1028
subst 2163 1 5 2321 1028
mp 2148 1028 2322
intro 2323
gen 2324
mp 2119 2136 2325
intro 2326
dne 2327
intro 2328
intro 2329
intro 2330
gen 2331
gen 2332
gen 2333
gen 2334
gen 2335
gen 2336
gen 2337
mp 757 2117 2338
intro 2339
imp 363 268
imp 229 2341
all 2342
+ 364 17
+ 2344 1
= 2345 5
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
imp 2352 89
imp 229 2353
imp 2354 89
imp 2355 89
all 2356
+ 512 112
+ 2358 1
= 2359 5
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 271 2364
imp 2365 89
imp 2366 89
imp 229 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
spec 281 113 1028
spec 2372 5 2373
* 563 5
s 2375
= 562 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 127
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 169 519
imp 2390 89
all 2391
imp 2392 89
imp 2393 1440
all 2394
all 2395
imp 2396 89
imp 2389 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 699 650
imp 683 2406
all 2407
all 2408
imp 2409 89
all 2410
= 919 5
imp 2412 89
all 2413
imp 2414 89
= 8 364
imp 2416 89
all 2417
imp 2418 89
imp 2419 268
imp 229 2420
all 2421
= 780 5
imp 2423 89
all 2424
imp 2425 89
imp 732 650
imp 2393 2427
all 2428
all 2429
imp 2430 89
all 2431
imp 2432 89
imp 2426 2433
imp 2422 2434
imp 229 2435
= 764 5
imp 2437 89
all 2438
imp 2439 89
imp 976 650
imp 511 2441
all 2442
all 2443
imp 2444 89
all 2445
imp 2446 89
imp 2440 2447
imp 271 2448
imp 229 2449
all 2450
= 843 5
imp 2452 89
all 2453
imp 2454 89
= 828 521
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 518 2460
imp 2461 89
imp 2462 650
imp 511 2463
all 2464
all 2465
imp 2466 89
all 2467
imp 2468 89
imp 2455 2469
imp 271 2470
imp 229 2471
all 2472
all 2473
spec 663 127 1028
spec 2474 112 2475
spec 2451 17 2476
spec 2436 1 2477
mp 229 2478 1028
mp 2343 2479 1028
= 919 2344
imp 2481 89
all 2482
imp 2483 89
= 780 2358
imp 2485 89
all 2486
imp 2487 89
imp 2363 2426
imp 2488 2489
= 764 17
imp 2491 89
all 2492
imp 2493 89
imp 108 2440
imp 2494 2495
all 2496
+ 127 5
spec 125 127 1028
spec 2497 2498 2499
spec 2490 1 2500
= 2498 2498
spec 2482 5 1028
refl 2498
law 2504
mp 2502 2503 2505
intro 2506
mp 2484 2501 2507
mp 2349 2508 1028
mp 2415 2480 2509
= 1653 1379
imp 2511 89
all 2512
imp 2513 89
+ 1384 364
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 976 325
imp 1396 2523
all 2524
all 2525
imp 2526 89
imp 2522 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
* 563 112
s 2536
= 562 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 127
= 5 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
= 127 1694
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 1692 2555
imp 2556 89
= 112 1694
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 1692 2562
imp 2563 89
imp 2557 2564
imp 2393 2565
all 2566
all 2567
imp 2568 89
imp 2550 2569
imp 2570 89
imp 2571 89
all 2572
imp 2419 416
imp 229 2574
all 2575
= 8 512
imp 2577 89
all 2578
imp 2579 89
imp 2580 497
imp 229 2581
all 2582
* 1127 127
s 2584
= 169 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 17
= 5 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
= 364 521
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 518 2603
imp 2604 89
imp 2605 535
imp 1396 2606
all 2607
all 2608
imp 2609 89
imp 2598 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 264 2615
imp 2583 2616
imp 493 2617
imp 264 368
imp 229 2619
all 2620
= 5 2169
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2167 2626
imp 2627 89
= 512 692
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 689 2633
imp 2634 89
= 112 692
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 689 2640
imp 2641 89
imp 2635 2642
imp 511 2643
all 2644
all 2645
imp 2646 89
imp 2628 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 363 2652
imp 2621 2653
imp 359 2654
all 2655
spec 551 1 1028
spec 550 5 2657
spec 2656 112 2658
spec 2618 17 2659
mp 225 2660 1028
mp 2576 2661 1028
= 2359 17
imp 2663 89
all 2664
imp 2665 89
= 113 2358
imp 2667 89
all 2668
imp 2669 89
+ 519 127
= 128 2671
imp 2672 89
all 2673
imp 2674 89
+ 2671 1
= 2676 5
imp 2677 89
all 2678
imp 2679 89
imp 2680 635
imp 2675 2681
= 919 17
imp 2683 89
all 2684
imp 2685 89
imp 108 2415
imp 2686 2687
all 2688
spec 125 17 1028
spec 2689 2344 2690
spec 2682 5 2691
+ 17 364
= 2693 2344
spec 2668 364 1028
+ 1 112
= 113 2696
spec 15 17 1028
spec 2697 364 2698
mp 2694 2695 2699
intro 2700
mp 2670 2692 2701
mp 2666 2702 1028
mp 117 2662 2703
= 1267 1410
imp 2705 89
all 2706
imp 2707 89
+ 1415 512
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 837 325
imp 1427 2717
all 2718
all 2719
imp 2720 89
imp 2716 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
spec 2727 1 1028
imp 732 2564
imp 2393 2731
all 2732
all 2733
imp 2734 89
imp 2550 2735
imp 2736 89
spec 2530 17 1028
mp 2550 1028 1028
= 364 1994
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 1993 2744
imp 2745 89
= 127 1994
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 1993 2751
imp 2752 89
imp 2746 2753
imp 841 2754
= 364 692
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 689 2760
imp 2761 89
imp 2635 2762
imp 1427 2763
all 2764
spec 2765 5 1028
spec 2755 1 2766
mp 2393 2767 1028
* 283 723
s 2769
= 7 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 5
= 821 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 2746
imp 841 2784
imp 837 2635
imp 1427 2786
all 2787
spec 2788 5 1028
spec 2785 1 2789
mp 2393 2790 1028
mp 732 2791 1028
mp 2557 2768 2792
intro 2793
intro 2794
gen 2795
gen 2796
mp 2734 2739 2797
intro 2798
mp 2737 2738 2799
intro 2800
mp 2532 2730 2801
intro 2802
intro 2803
mp 2568 1028 1028
intro 2805
intro 2806
mp 2570 1028 2807
intro 2808
dne 2809
mp 2568 2804 2810
intro 2811
intro 2739
intro 2813
mp 2570 1028 2814
intro 2815
dne 2816
mp 2550 2812 2817
intro 2818
mp 2571 2819 1028
mp 2729 1028 2820
intro 2821
gen 2822
mp 2573 2704 2823
intro 2824
dne 2825
mp 2535 1028 2826
intro 2827
gen 2828
mp 2411 2510 2829
intro 2830
dne 2831
intro 2832
mp 2349 1028 1028
intro 2834
intro 2835
mp 2351 1028 2836
intro 2837
dne 2838
mp 2349 2833 2839
intro 2840
mp 2343 1028 1028
intro 2842
intro 2843
mp 2351 1028 2844
intro 2845
dne 2846
mp 2343 2841 2847
intro 2848
mp 2352 1028 1028
intro 2850
intro 2851
mp 2354 1028 2852
intro 2853
dne 2854
mp 2352 2849 2855
intro 2856
mp 229 1028 1028
intro 2858
intro 2859
mp 2354 1028 2860
intro 2861
dne 2862
mp 229 2857 2863
intro 2864
mp 2355 2865 1028
mp 2405 1028 2866
intro 2867
gen 2868
mp 2357 2374 2869
intro 2870
dne 2871
gen 2872
gen 2873
gen 2874
gen 2875
mp 716 2340 2876
intro 2877
= 169 127
imp 2879 89
all 2880
imp 2881 89
imp 699 2564
imp 2882 2883
all 2884
all 2885
imp 2886 89
all 2887
imp 2888 89
imp 264 2889
all 2890
= 25 17
imp 2892 89
all 2893
imp 2894 89
spec 2890 5 1028
spec 92 5 1028
mp 2895 2896 2897
intro 2898
= 169 561
imp 2900 89
all 2901
imp 2902 89
imp 2903 2883
all 2904
all 2905
imp 2906 89
all 2907
imp 2908 89
imp 423 2909
imp 2890 2910
all 2911
imp 948 651
all 2913
all 2914
imp 2915 89
all 2916
imp 2917 89
imp 1058 2918
ind 2890
imp 1701 1020
imp 948 2921
all 2922
all 2923
spec 2916 0 1028
mp 2924 2925 1092
intro 2926
intro 2927
mp 2919 2920 2928
mp 264 1028 1028
imp 732 535
imp 884 2931
all 2932
all 2933
imp 2934 89
all 2935
imp 2936 89
imp 2001 89
all 2938
imp 699 89
all 2940
imp 2941 89
= 723 318
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 307 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
all 2952
spec 335 364 1028
spec 2953 127 2954
spec 2942 5 2955
imp 976 2642
imp 1131 2957
all 2958
all 2959
imp 2960 89
all 2961
imp 2962 89
* 561 364
s 2964
= 169 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 17
= 5 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
imp 2762 2642
imp 683 2979
all 2980
all 2981
imp 2982 89
imp 2978 2983
imp 2984 89
imp 2985 89
all 2986
= 216 364
imp 2988 89
all 2989
imp 2990 89
= 59 512
imp 2992 89
all 2993
imp 2994 89
imp 2419 2995
imp 229 2996
all 2997
* 563 512
s 2999
= 169 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 17
= 5 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
= 512 725
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 722 3018
imp 3019 89
= 112 725
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 722 3025
imp 3026 89
imp 3020 3027
imp 2393 3028
all 3029
all 3030
imp 3031 89
imp 3013 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 2419 3037
imp 2998 3038
imp 2991 3039
= 216 512
imp 3041 89
all 3042
imp 3043 89
= 59 519
imp 3045 89
all 3046
imp 3047 89
imp 264 3048
imp 229 3049
all 3050
= 5 2141
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 2140 3056
imp 3057 89
= 519 969
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 967 3063
imp 3064 89
= 112 969
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 967 3070
imp 3071 89
imp 3065 3072
imp 511 3073
all 3074
all 3075
imp 3076 89
imp 3058 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 2580 3082
imp 3051 3083
imp 3044 3084
all 3085
= 690 521
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 518 3091
imp 3092 89
imp 3093 535
imp 511 3094
all 3095
all 3096
imp 3097 89
imp 507 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 264 3103
imp 500 3104
imp 493 3105
all 3106
all 3107
spec 551 5 1028
spec 3108 112 3109
spec 3086 17 3110
spec 3040 1 3111
mp 359 3112 1028
= 8 519
imp 3114 89
all 3115
imp 3116 89
imp 3117 2995
imp 229 3118
spec 3119 1 1028
mp 229 3120 1028
= 128 512
imp 3122 89
all 3123
imp 3124 89
= 25 364
imp 3126 89
all 3127
imp 3128 89
imp 2415 108
imp 3129 3130
spec 125 1 1028
spec 124 112 3132
spec 3131 364 3133
mp 363 3134 1028
mp 3125 3135 1028
mp 2580 3121 3136
intro 3137
intro 3138
gen 3139
mp 371 3113 3140
imp 2455 108
imp 1814 3142
spec 124 512 3132
spec 3143 112 3144
* 561 519
s 3146
= 7 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 5
= 690 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
= 8 690
imp 3161 89
all 3162
imp 3163 89
imp 3160 3164
= 8 723
imp 3166 89
all 3167
imp 3168 89
imp 732 3169
all 3170
= 8 821
imp 3172 89
all 3173
imp 3174 89
imp 2129 3175
all 3176
all 3177
spec 556 512 1028
spec 3178 364 3179
spec 3171 17 3180
spec 3165 1 3181
mp 2001 3182 1028
mp 3117 3145 3183
mp 768 3184 1028
mp 363 3141 3185
imp 837 3027
imp 1201 3187
all 3188
all 3189
imp 3190 89
all 3191
imp 3192 89
spec 3191 1 1028
imp 1272 89
= 512 2267
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 2266 3200
imp 3201 89
= 127 2267
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 2266 3207
imp 3208 89
imp 3202 3209
imp 980 3210
= 364 969
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 967 3216
imp 3217 89
imp 3065 3218
imp 1396 3219
all 3220
spec 3221 5 1028
spec 3211 1 3222
mp 683 3223 1028
* 283 821
s 3225
= 7 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 5
= 828 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 3202
imp 980 3240
imp 1161 3065
imp 1396 3242
all 3243
spec 3244 5 1028
spec 3241 1 3245
mp 683 3246 1028
mp 976 3247 1028
mp 2762 3224 3248
intro 3249
= 25 512
imp 3251 89
all 3252
imp 3253 89
spec 1818 364 1819
spec 1825 364 1826
mp 1131 3256 1028
mp 3254 3255 3257
mp 3195 3258 1028
mp 683 3250 3259
mp 2642 1028 3260
intro 3261
* 6 690
s 3263
= 169 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 17
= 127 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
subst 778 5 364 1028 1861
* 1127 723
s 3279
= 7 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 5
= 821 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
* 1197 690
s 3294
= 7 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 5
= 127 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
= 562 3280
imp 3309 89
all 3310
imp 3311 89
+ 3285 127
= 821 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
* 1197 821
s 3321
= 1653 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 364
= 828 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
= 7 3322
imp 3336 89
all 3337
imp 3338 89
+ 3327 5
= 828 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
= 127 1
imp 3347 3348
imp 3335 3349
* 1308 828
s 3351
= 169 3352
imp 3353 89
all 3354
imp 3355 89
* 1 3352
+ 3357 17
= 1152 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3356 3363
imp 3364 89
= 7 3352
imp 3366 89
all 3367
imp 3368 89
+ 3357 5
= 1152 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 104
imp 3365 3378
all 3379
* 283 1152
s 3381
= 169 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 17
= 1222 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
= 7 3382
imp 3396 89
all 3397
imp 3398 89
+ 3387 5
= 1222 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 104
imp 3395 3408
all 3409
all 3410
= 1333 462
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 460 3416
imp 3417 89
= 1333 617
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 616 3423
imp 3424 89
imp 3425 104
imp 3418 3426
all 3427
all 3428
all 3429
spec 630 723 1028
spec 3430 690 3431
spec 3411 364 3432
spec 3380 112 3433
spec 3350 1 3434
mp 3320 3435 1028
mp 3293 3436 1028
subst 3308 112 1 3437 1028
intro 3438
* 6 821
s 3440
= 169 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 17
= 828 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
= 1 512
refl 364
law 3456
subst 3455 364 5 3278 3457
subst 3454 5 364 3458 1028
mp 3293 3439 3459
subst 3277 364 5 3278 3460
mp 2642 1028 3461
intro 3462
mp 3195 3262 3463
intro 3464
dne 3465
intro 3466
intro 3467
gen 3468
gen 3469
mp 2960 3194 3470
intro 3471
intro 3472
mp 2982 1028 1028
intro 3474
intro 3475
mp 2984 1028 3476
intro 3477
dne 3478
mp 2982 3473 3479
intro 3480
mp 2978 1028 1028
intro 3482
intro 3483
mp 2984 1028 3484
intro 3485
dne 3486
mp 2978 3481 3487
intro 3488
mp 2985 3489 1028
mp 3193 1028 3490
intro 3491
gen 3492
mp 2987 3186 3493
intro 3494
dne 3495
mp 2963 1028 3496
intro 3497
gen 3498
mp 2939 2956 3499
intro 3500
dne 3501
mp 2937 1028 3502
intro 3503
gen 3504
mp 2888 2930 3505
intro 3506
dne 3507
intro 3508
imp 186 108
imp 1107 3510
spec 124 193 3132
spec 3511 17 3512
spec 102 1 1028
mp 102 3513 3514
mp 423 3515 1028
mp 264 3509 3516
intro 3517
intro 3518
gen 3519
mp 2912 2929 3520
mp 2891 2899 3521
intro 3522
intro 3523
intro 3524
gen 3525
gen 3526
gen 3527
gen 3528
mp 664 2878 3529
intro 3530
+ 470 5
= 3532 364
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 616 3537
imp 3538 89
+ 470 17
= 3540 364
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 460 3545
imp 3546 89
= 665 2965
imp 3548 89
all 3549
imp 3550 89
* 2965 1
+ 3552 112
= 3553 512
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
= 7 2965
imp 3561 89
all 3562
imp 3563 89
+ 3552 5
= 3565 512
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 1815
imp 3560 3573
* 3000 1
+ 3575 17
= 3576 519
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3004 3581
imp 3582 89
= 7 3000
imp 3584 89
all 3585
imp 3586 89
+ 3575 5
= 3588 519
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3587 3593
imp 3594 89
imp 3595 104
imp 3583 3596
all 3597
= 587 690
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 586 3603
imp 3604 89
= 289 690
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 287 3610
imp 3611 89
imp 3612 104
imp 3605 3613
all 3614
all 3615
spec 606 127 1028
spec 3616 302 3617
spec 3598 5 3618
spec 3574 1 3619
+ 2970 5
= 512 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3564 3626
imp 3627 89
imp 3628 3572
* 514 1
+ 3630 5
= 3631 519
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 518 3636
imp 3637 89
imp 528 3638
all 3639
= 690 318
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 307 3645
imp 3646 89
= 309 690
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 307 3652
imp 3653 89
imp 3647 3654
all 3655
all 3656
spec 611 127 1028
spec 3657 112 3658
spec 3640 17 3659
spec 3629 5 3660
mp 469 3661 1028
mp 3547 3620 3662
spec 3629 1 3660
mp 624 3664 1028
mp 3539 3663 3665
intro 3666
intro 3667
gen 3668
gen 3669
gen 3670
gen 3671
gen 3672
mp 631 3531 3673
intro 3674
mp 307 1028 1028
intro 3676
intro 3677
mp 324 1028 3678
intro 3679
dne 3680
mp 307 1028 3681
mp 322 1028 1028
intro 3683
intro 3684
mp 324 1028 3685
intro 3686
dne 3687
spec 3542 1 1028
* 428 5
+ 3690 17
= 3691 1
= 1 364
refl 127
law 3694
subst 3693 127 318 1028 3695
= 3691 42
= 470 461
spec 66 303 1028
spec 3698 1 3699
refl 309
law 3701
subst 3697 308 317 3700 3702
subst 3692 318 127 3696 3703
mp 310 3689 3704
intro 3705
mp 3544 1028 3706
intro 3707
gen 3708
mp 321 3688 3709
intro 3710
dne 3711
mp 313 3682 3712
intro 3713
intro 3714
gen 3715
gen 3716
gen 3717
gen 3718
mp 612 3675 3719
intro 3720
imp 573 89
all 3722
= 112 17
+ 568 17
= 569 3725
+ 1 127
= 3727 2696
= 127 112
imp 3728 3729
+ 1 364
= 3731 13
= 364 5
imp 3732 3733
all 3734
spec 46 112 1028
spec 3735 17 3736
spec 3730 568 3737
* 563 17
+ 3739 127
= 3740 1
= 512 1
* 563 1
+ 3743 112
+ 3739 112
= 3744 3745
= 1 5
imp 264 1815
imp 121 3748
spec 214 5 1028
spec 3749 1 3750
= 665 563
imp 3752 89
all 3753
imp 3754 89
= 562 1127
imp 3756 89
all 3757
imp 3758 89
+ 2375 112
= 3760 512
+ 3743 127
= 3762 512
imp 3763 204
imp 3761 3764
imp 3759 3765
= 1653 1197
imp 3767 89
all 3768
imp 3769 89
+ 1378 127
= 3771 519
* 1127 1
+ 3773 364
= 3774 519
imp 3775 204
imp 3772 3776
imp 3770 3777
all 3778
= 1267 1308
imp 3780 89
all 3781
imp 3782 89
+ 1409 364
= 3784 690
* 1197 1
+ 3786 17
= 3787 690
imp 3788 204
imp 3785 3789
imp 3783 3790
all 3791
all 3792
= 562 1480
imp 3794 89
all 3795
imp 3796 89
* 1308 5
+ 3798 112
= 3799 723
* 1308 1
+ 3801 17
= 3802 723
imp 3803 204
imp 3800 3804
imp 3797 3805
all 3806
all 3807
all 3808
= 569 821
= 572 821
imp 3811 204
imp 3810 3812
imp 567 3813
all 3814
all 3815
all 3816
all 3817
spec 581 364 1028
spec 3818 127 3819
spec 3809 17 3820
spec 3793 112 3821
spec 3779 1 3822
spec 3766 5 3823
mp 3755 3824 1028
mp 573 3825 1028
mp 570 3826 1028
mp 108 3751 3827
= 1653 1127
imp 3829 89
all 3830
imp 3831 89
= 3740 512
= 3744 512
imp 3834 264
imp 3833 3835
imp 3832 3836
= 1267 1197
imp 3838 89
all 3839
imp 3840 89
+ 1378 364
= 3842 519
+ 3773 127
= 3844 519
imp 3845 204
imp 3843 3846
imp 3841 3847
all 3848
+ 1197 1
= 3850 1308
imp 3851 89
all 3852
imp 3853 89
+ 1409 512
= 3855 690
imp 3856 3789
imp 3854 3857
all 3858
all 3859
spec 3809 112 3820
spec 3860 17 3861
spec 3849 5 3862
spec 3837 1 3863
mp 567 3864 1028
mp 570 3865 1028
mp 573 3866 1028
mp 204 3828 3867
subst 778 5 1 3868 1861
refl 1
law 3870
subst 3747 1 5 3869 3871
refl 3725
law 3873
subst 3746 5 1 3872 3874
= 1 3760
refl 572
law 3877
subst 3876 572 364 1028 3878
subst 3742 572 3725 3875 3879
subst 3741 364 3725 3880 1028
mp 3726 3738 3881
mp 3724 1028 3882
intro 3883
gen 3884
mp 3723 1028 3885
intro 3886
dne 3887
mp 37 1028 3888
intro 3889
gen 3890
mp 590 1028 3891
intro 3892
dne 3893
intro 3894
mp 598 1028 1028
intro 3896
intro 3897
mp 600 1028 3898
intro 3899
dne 3900
mp 598 3895 3901
intro 3902
mp 287 1028 1028
intro 3904
intro 3905
mp 600 1028 3906
intro 3907
dne 3908
mp 287 3903 3909
intro 3910
mp 601 3911 1028
intro 3912
mp 591 1028 1028
intro 3914
intro 3915
mp 593 1028 3916
intro 3917
dne 3918
mp 591 3913 3919
intro 3920
mp 586 1028 1028
intro 3922
intro 3923
mp 593 1028 3924
intro 3925
dne 3926
mp 586 3921 3927
intro 3928
mp 594 3929 1028
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
gen 3935
mp 607 3721 3936
intro 3937
s 3740
+ 3939 1
= 3940 3740
imp 3941 89
all 3942
imp 3943 89
spec 181 569 1028
+ 3760 1
= 3946 3740
imp 3947 89
all 3948
imp 3949 89
= 3940 3760
imp 3951 89
all 3952
imp 3953 89
* 1127 112
+ 3955 364
s 3956
+ 3957 1
* 1127 17
+ 3959 127
= 3958 3960
imp 3961 89
all 3962
imp 3963 89
+ 3960 1
= 3965 5
imp 3966 89
all 3967
imp 3968 89
= 3958 5
imp 3970 89
all 3971
imp 3972 89
imp 3969 3973
imp 3964 3974
* 1197 127
+ 3976 512
s 3977
+ 3978 1
= 3979 17
imp 3980 89
all 3981
imp 3982 89
= 3979 5
imp 3984 89
all 3985
imp 3986 89
imp 108 3987
imp 3983 3988
all 3989
s 569
spec 125 3991 1028
spec 3990 572 3992
spec 3975 569 3993
+ 3739 563
+ 3995 1
= 3996 3760
imp 3997 89
all 3998
imp 3999 89
= 3940 3995
imp 4001 89
all 4002
imp 4003 89
+ 3955 1127
= 3958 4005
imp 4006 89
all 4007
imp 4008 89
+ 4005 1
= 4010 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 3973
imp 4009 4015
+ 568 561
spec 3990 4017 3992
spec 4016 572 4018
+ 3739 561
+ 4020 1
= 4021 3995
imp 4022 89
all 4023
imp 4024 89
= 3940 4020
imp 4026 89
all 4027
imp 4028 89
+ 3955 563
= 3958 4030
imp 4031 89
all 4032
imp 4033 89
+ 4030 1
= 4035 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 3973
imp 4034 4040
+ 568 283
spec 3990 4042 3992
spec 4041 4017 4043
= 3991 4042
= 3939 1
imp 4046 3973
spec 110 3991 1028
spec 4047 4042 4048
= 1 4020
addS 568 112
law 4051
refl 4042
law 4053
subst 4050 4042 3991 4052 4054
mp 4045 4049 4055
mp 4029 4044 4056
+ 3739 1
= 4058 3739
imp 4059 89
all 4060
imp 4061 89
+ 3955 1
= 4063 3955
imp 4064 89
all 4065
imp 4066 89
= 1653 5
imp 4068 89
all 4069
imp 4070 89
+ 3955 5
= 4035 4072
imp 4073 89
all 4074
imp 4075 89
imp 4071 4076
imp 4067 4077
+ 3976 1
= 4079 3976
imp 4080 89
all 4081
imp 4082 89
+ 3976 17
+ 4084 1
+ 3976 5
= 4085 4086
imp 4087 89
all 4088
imp 4089 89
imp 108 4090
imp 4083 4091
all 4092
* 1308 364
+ 4094 1
= 4095 112
imp 4096 89
all 4097
imp 4098 89
+ 4094 17
+ 4100 1
= 4101 135
imp 4102 89
all 4103
imp 4104 89
imp 108 4105
imp 4099 4106
all 4107
all 4108
spec 144 568 1028
spec 4109 568 4110
spec 4093 283 4111
spec 4078 561 4112
spec 92 568 1028
mp 4062 4113 4114
mp 567 4115 1028
mp 4025 4057 4116
mp 4004 4019 4117
+ 2375 1
= 4119 3760
imp 4120 89
all 4121
imp 4122 89
= 3996 2375
imp 4124 89
all 4125
imp 4126 89
= 4010 3959
imp 4128 89
all 4129
imp 4130 89
+ 3959 1
= 4132 5
imp 4133 89
all 4134
imp 4135 89
imp 4136 4014
imp 4131 4137
+ 3976 1197
+ 4139 1
= 4140 17
imp 4141 89
all 4142
imp 4143 89
= 4140 5
imp 4145 89
all 4146
imp 4147 89
imp 108 4148
imp 4144 4149
all 4150
spec 125 4017 1028
spec 4151 571 4152
spec 4138 572 4153
* 563 168
+ 4155 1
= 4156 2375
imp 4157 89
all 4158
imp 4159 89
= 3996 4155
imp 4161 89
all 4162
imp 4163 89
* 1127 283
= 4010 4165
imp 4166 89
all 4167
imp 4168 89
+ 4165 1
= 4170 5
imp 4171 89
all 4172
imp 4173 89
imp 4174 4014
imp 4169 4175
* 561 6
spec 4151 4177 4152
spec 4176 571 4178
= 4017 4177
= 3995 1
imp 4181 4014
spec 110 4017 1028
spec 4182 4177 4183
= 1 4155
mulS 561 5
law 4186
refl 4177
law 4188
subst 4185 4177 4017 4187 4189
mp 4180 4184 4190
mp 4164 4179 4191
= 1653 563
imp 4193 89
all 4194
imp 4195 89
= 1267 1127
imp 4197 89
all 4198
imp 4199 89
= 4170 1378
imp 4201 89
all 4202
imp 4203 89
imp 1066 4204
imp 4200 4205
= 3850 1197
imp 4207 89
all 4208
imp 4209 89
* 1197 17
+ 4211 1
= 4212 1409
imp 4213 89
all 4214
imp 4215 89
imp 108 4216
imp 4210 4217
all 4218
+ 1308 1
= 4220 112
imp 4221 89
all 4222
imp 4223 89
* 1308 17
+ 4225 1
= 4226 148
imp 4227 89
all 4228
imp 4229 89
imp 108 4230
imp 4224 4231
all 4232
all 4233
spec 157 561 1028
spec 4234 561 4235
spec 4219 6 4236
spec 4206 1 4237
spec 92 561 1028
mp 4196 4238 4239
mp 186 4240 1028
mp 4160 4192 4241
mp 4127 4154 4242
= 572 572
spec 4121 17 1028
mp 4244 4245 3878
intro 4246
mp 4123 4243 4247
mp 4000 4118 4248
mp 3954 3994 4249
= 572 569
= 3760 1
imp 4252 3969
spec 110 572 1028
spec 4253 569 4254
= 1 3740
refl 569
law 4257
subst 4256 569 364 1028 4258
subst 4252 364 569 4259 1028
mp 4251 4255 4260
mp 3950 4250 4261
mp 3944 3945 4262
intro 4263
imp 204 89
spec 559 1 1028
spec 558 5 4266
mp 4265 4267 1028
mp 186 4264 4268
intro 4269
dne 4270
intro 4271
intro 4272
intro 4273
gen 4274
gen 4275
gen 4276
gen 4277
gen 4278
gen 4279
mp 582 3938 4280
intro 4281
imp 3747 89
spec 210 1 1028
spec 209 5 4284
imp 272 264
spec 206 5 1028
spec 4286 1 4287
mp 200 4288 1028
mp 204 4285 4289
imp 1815 121
spec 110 5 1028
spec 4291 1 4292
subst 3747 1 5 1028 3871
mp 104 4293 4294
mp 108 1028 4295
intro 4296
mp 4283 4290 4297
intro 4298
gen 4299
gen 4300
mp 560 4282 4301
intro 4302
+ 5 317
= 4304 127
spec 3127 317 1028
* 5 428
+ 17 4307
= 4308 1
= 25 42
spec 15 5 1028
spec 4310 317 4311
subst 4309 318 127 3696 4312
mp 4305 4306 4313
intro 4314
mp 3129 1028 4315
intro 4316
gen 4317
mp 321 3688 4318
intro 4319
dne 4320
intro 4321
gen 4322
gen 4323
gen 4324
gen 4325
mp 557 4303 4326
intro 4327
= 7 127
imp 4329 89
all 4330
imp 4331 89
* 6 364
s 4333
* 4334 1
* 2965 17
s 4336
= 4335 4337
imp 4338 89
all 4339
imp 4340 89
imp 4332 4341
all 4342
imp 4343 89
all 4344
imp 204 368
imp 229 4346
all 4347
* 6 512
s 4349
* 4350 1
* 1976 17
s 4352
= 4351 4353
imp 4354 89
all 4355
imp 4356 89
imp 423 4357
all 4358
imp 4359 89
all 4360
imp 4361 89
imp 4348 4362
imp 359 4363
spec 442 17 1028
spec 4364 5 4365
mp 493 4366 1028
mp 500 4367 1028
+ 2970 112
= 5 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 3551 4374
imp 4375 89
imp 699 2642
imp 683 4377
all 4378
all 4379
imp 4380 89
imp 4376 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
s 3690
* 427 364
+ 4388 17
* 4387 4389
+ 364 4390
= 4391 462
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 460 4396
imp 4397 89
* 3000 112
s 4399
* 2999 519
+ 4401 127
* 4400 4402
+ 519 4403
= 4404 521
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 518 4409
imp 4410 89
imp 528 4411
imp 511 4412
all 4413
all 4414
imp 4415 89
imp 4398 4416
imp 4417 89
s 308
* 302 127
+ 4420 5
* 4419 4421
+ 127 4422
spec 4384 4423 1028
= 25 427
imp 4425 89
all 4426
imp 4427 89
imp 121 1824
spec 175 5 1028
spec 4429 302 4430
= 128 427
imp 4432 89
all 4433
imp 4434 89
= 25 127
imp 4436 89
all 4437
imp 4438 89
= 113 364
imp 4440 89
all 4441
imp 4442 89
imp 2415 121
imp 4443 4444
= 128 17
imp 4446 89
all 4447
imp 4448 89
imp 108 635
imp 4449 4450
all 4451
spec 125 5 1028
spec 4452 112 4453
spec 4445 302 4454
mp 4439 4455 1028
* 51 127
+ 4457 1
= 4458 427
imp 4459 89
all 4460
imp 4461 89
= 128 4457
imp 4463 89
all 4464
imp 4465 89
* 51 364
= 919 4467
imp 4468 89
all 4469
imp 4470 89
+ 4467 1
= 4472 5
imp 4473 89
all 4474
imp 4475 89
imp 4476 2415
imp 4471 4477
= 780 17
imp 4479 89
all 4480
imp 4481 89
imp 108 2426
imp 4482 4483
all 4484
* 51 112
spec 125 112 1028
spec 4485 4486 4487
spec 4478 302 4488
= 112 4486
imp 3348 2415
spec 110 112 1028
spec 4491 4486 4492
= 1 4457
spec 56 112 1028
refl 4486
law 4496
subst 4494 4486 112 4495 4497
mp 4490 4493 4498
mp 4466 4489 4499
= 128 127
imp 4501 89
all 4502
imp 4503 89
= 216 283
imp 4505 89
all 4506
imp 4507 89
= 216 561
imp 4509 89
all 4510
imp 4511 89
= 4472 568
imp 4513 89
all 4514
imp 4515 89
imp 2415 4516
imp 4512 4517
= 216 563
imp 4519 89
all 4520
imp 4521 89
* 51 17
+ 4523 1
= 4524 2375
imp 4525 89
all 4526
imp 4527 89
imp 108 4528
imp 4522 4529
all 4530
= 4524 148
imp 4532 89
all 4533
imp 4534 89
imp 108 4535
imp 493 4536
all 4537
all 4538
spec 157 51 1028
spec 4539 168 4540
spec 4531 112 4541
spec 4518 112 4542
spec 220 17 1028
mp 4508 4543 4544
spec 92 112 1028
mp 4504 4545 4546
mp 4462 4500 4547
mp 4435 4456 4548
mp 4428 4431 4549
mp 460 1028 4550
* 1 4421
+ 4552 127
* 4553 303
+ 4554 5
= 4423 4555
spec 4393 4553 1028
s 470
* 4558 4389
+ 364 4559
* 1 4389
+ 4561 364
* 4562 428
+ 4563 17
= 4560 4564
s 3552
* 2964 512
+ 4567 5
* 4566 4568
+ 512 4569
* 1 4568
+ 4571 512
* 4572 2965
+ 4573 5
= 4570 4574
all 4575
s 3575
* 2999 17
+ 4578 5
* 4577 4579
+ 17 4580
* 1 4579
+ 4582 17
* 4583 3000
+ 4584 5
= 4581 4585
all 4586
all 4587
spec 455 302 1028
spec 4588 127 4589
spec 4576 5 4590
spec 4565 1 4591
mp 4556 4557 4592
intro 4593
mp 4395 4551 4594
intro 4595
mp 4398 1028 4596
= 3630 4403
imp 4598 89
all 4599
imp 4600 89
* 1639 1
= 4602 5
imp 4603 89
all 4604
imp 4605 89
+ 690 5
= 4607 2141
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 2140 4612
imp 4613 89
imp 4606 4614
imp 2148 4615
+ 4567 112
* 4337 4617
= 169 2150
imp 4619 89
all 4620
imp 4621 89
+ 2155 17
= 723 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
* 2150 1
= 4631 5
imp 4632 89
all 4633
imp 4634 89
+ 723 5
= 4636 4623
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4622 4641
imp 4642 89
imp 4635 4643
imp 4630 4644
all 4645
= 169 2770
imp 4647 89
all 4648
imp 4649 89
+ 2775 17
= 821 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
* 2770 1
= 4659 5
imp 4660 89
all 4661
imp 4662 89
+ 821 5
= 4664 4651
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4650 4669
imp 4670 89
imp 4663 4671
imp 4658 4672
all 4673
all 4674
= 828 462
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 460 4680
imp 4681 89
+ 828 5
= 4683 462
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 460 4688
imp 4689 89
imp 474 4690
imp 4682 4691
all 4692
all 4693
all 4694
spec 488 512 1028
spec 4695 364 4696
spec 4675 5 4697
spec 4646 1 4698
spec 4616 4618 4699
mp 528 4700 1028
= 3630 4400
imp 4702 89
all 4703
imp 4704 89
* 1127 519
s 4706
* 4707 127
s 4708
= 4602 4709
imp 4710 89
all 4711
imp 4712 89
* 4709 5
= 4602 4714
imp 4715 89
all 4716
imp 4717 89
imp 4713 4718
= 4631 17
imp 4720 89
all 4721
imp 4722 89
= 4631 69
imp 4724 89
all 4725
imp 4726 89
imp 4723 4727
all 4728
spec 249 4334 1028
spec 4729 4337 4730
spec 4719 4617 4731
= 7 512
imp 4733 89
all 4734
imp 4735 89
* 6 519
s 4737
* 4738 1
= 4739 4709
imp 4740 89
all 4741
imp 4742 89
imp 4736 4743
spec 4744 5 1028
mp 511 4745 1028
mp 4705 4732 4746
mp 4601 4701 4747
intro 4748
intro 4749
gen 4750
gen 4751
mp 4415 4597 4752
intro 4753
mp 4418 4424 4754
intro 4755
mp 4386 1028 4756
intro 4757
gen 4758
mp 4345 4368 4759
intro 4760
dne 4761
intro 4762
intro 4763
intro 4764
gen 4765
gen 4766
gen 4767
gen 4768
mp 552 4328 4769
intro 4770
mp 460 1028 1028
intro 4772
intro 4773
mp 468 1028 4774
intro 4775
dne 4776
mp 460 1028 4777
mp 466 1028 1028
intro 4779
intro 4780
mp 468 1028 4781
intro 4782
dne 4783
+ 512 17
= 4785 4369
imp 4786 89
all 4787
imp 4788 89
= 3552 17
imp 4790 89
all 4791
+ 519 112
+ 3005 127
= 4793 4794
imp 4795 89
all 4796
imp 4797 89
* 8 2965
+ 4799 112
= 4785 4800
spec 4796 8 1028
* 18 3000
+ 4803 127
= 2696 4804
* 5 2965
+ 4806 112
= 1 519
refl 512
law 4809
subst 4808 512 4807 1028 4810
* 17 3000
+ 4812 127
+ 4813 1
= 4814 4804
* 3000 5
= 1 4816
refl 3552
law 4818
subst 4817 3552 17 1028 4819
refl 17
law 4821
subst 1841 17 3552 4820 4822
+ 4813 4816
= 4824 1
* 127 364
* 1 4826
* 1 364
* 5 4826
* 5 364
+ 4830 112
+ 4829 4831
+ 5 4832
+ 4828 4833
+ 4827 4834
+ 1 4835
= 1 4804
= 4804 1
+ 4829 4830
+ 5 4839
+ 4828 4840
+ 4827 4841
+ 1 4842
+ 4843 112
* 364 512
* 5 4845
* 5 512
* 17 4845
* 17 512
+ 4848 4849
+ 17 4850
+ 4847 4851
+ 4846 4852
+ 5 4853
+ 4854 127
= 4855 1
+ 4842 112
+ 1 4857
+ 4853 127
+ 5 4859
= 4860 8
= 4859 1
+ 4841 112
+ 4827 4863
+ 4852 127
+ 4846 4865
+ 4846 1
= 4866 4867
= 4865 1
+ 4840 112
+ 4828 4870
+ 4851 127
+ 4847 4872
+ 4847 1
= 4873 4874
= 4872 1
+ 4839 112
+ 5 4877
+ 4850 127
+ 17 4879
= 4880 25
+ 4850 1
+ 4849 1
+ 4848 4883
= 4882 4884
* 512 519
* 112 4886
+ 4887 5
+ 4888 1
+ 4887 8
= 4889 4890
all 4891
spec 23 4829 1028
spec 4892 4830 4893
spec 4885 112 4894
refl 4878
law 4896
subst 4881 4877 4832 4895 4897
+ 4851 1
+ 17 4882
= 4899 4900
+ 112 8
= 159 4902
all 4903
spec 23 5 1028
spec 4904 4839 4905
spec 4901 112 4906
subst 4876 4878 4833 4898 4907
refl 4871
law 4909
subst 4875 4870 4833 4908 4910
+ 4852 1
+ 4847 4899
= 4912 4913
* 17 519
+ 4915 5
+ 4916 1
+ 4915 8
= 4917 4918
all 4919
spec 23 4828 1028
spec 4920 4840 4921
spec 4914 112 4922
subst 4869 4871 4834 4911 4923
refl 4864
law 4925
subst 4868 4863 4834 4924 4926
+ 4853 1
+ 4846 4912
= 4928 4929
* 17 4886
+ 4931 5
+ 4932 1
+ 4931 8
= 4933 4934
all 4935
spec 23 4827 1028
spec 4936 4841 4937
spec 4930 112 4938
subst 4862 4864 4835 4927 4939
refl 4858
law 4941
subst 4861 4857 4835 4940 4942
+ 4854 1
+ 5 4928
= 4944 4945
spec 23 1 1028
spec 22 4842 4947
spec 4946 112 4948
subst 4856 4858 4836 4943 4949
= 4804 3727
= 4803 1
+ 4826 364
+ 51 4953
* 13 4954
+ 5 17
+ 4845 512
+ 51 4957
* 4956 4958
= 4959 1
+ 4827 4828
+ 1 4961
+ 4962 4840
+ 4846 4847
+ 5 4964
+ 4965 4851
= 4966 1
+ 4961 4840
+ 1 4968
+ 4964 4851
+ 5 4970
= 4971 8
+ 4964 1
+ 4846 4874
= 4973 4974
spec 4936 4828 4937
spec 4975 4840 4976
refl 4969
law 4978
subst 4972 4968 4842 4977 4979
+ 4965 1
+ 5 4973
= 4981 4982
spec 22 4961 4947
spec 4983 4840 4984
subst 4967 4969 4843 4980 4985
* 1 4954
* 5 4954
+ 4987 4988
* 5 4958
* 17 4958
+ 4990 4991
= 4992 1
+ 4962 4988
+ 4965 4991
= 4995 4981
= 4991 1
* 5 51
* 5 4953
+ 4998 4999
* 17 51
* 17 4957
+ 5001 5002
= 5003 1
+ 5 4999
+ 17 5002
= 5006 25
+ 4845 1
* 17 5008
+ 4848 70
= 5009 5010
* 112 8
+ 148 238
= 5012 5013
all 5014
spec 74 5 1028
spec 5015 4826 5016
spec 5011 364 5017
refl 5005
law 5019
subst 5007 4999 4839 5018 5020
+ 1 5002
= 5003 5022
spec 53 5 1028
refl 5000
law 5025
subst 5023 4998 5 5024 5026
subst 5004 5005 4840 5021 5027
* 17 216
+ 5001 70
= 5029 5030
spec 5015 51 5016
spec 5031 4953 5032
subst 4997 5000 4840 5028 5033
refl 4994
law 5035
subst 4996 4988 4840 5034 5036
+ 1 4991
= 4992 5038
= 4990 1
* 1 4953
+ 52 5041
* 5 4957
+ 4998 5043
= 5044 1
+ 1 5041
+ 5 5043
= 5047 8
* 5 5008
+ 4846 59
= 5049 5050
spec 74 1 1028
spec 73 4826 5052
spec 5051 364 5053
refl 5046
law 5055
subst 5048 5041 4961 5054 5056
+ 1 5043
= 5044 5058
spec 53 1 1028
refl 5042
law 5061
subst 5059 52 1 5060 5062
subst 5045 5046 4962 5057 5063
* 5 216
+ 4998 59
= 5065 5066
spec 73 51 5052
spec 5067 4953 5068
subst 5040 5042 4962 5064 5069
refl 4989
law 5071
subst 5039 4987 4962 5070 5072
subst 4993 4994 4963 5037 5073
* 4956 1
+ 59 70
= 5075 5076
spec 80 1 1028
spec 79 5 5078
spec 5077 4954 5079
subst 4960 4989 4963 5074 5080
subst 4960 4963 4843 4986 5081
* 13 2965
* 4956 3000
= 5084 5075
= 3000 1
+ 4953 51
+ 4957 51
= 5088 1
+ 51 364
+ 4826 5090
+ 4845 216
+ 51 5008
= 5092 5093
+ 4886 8
+ 4886 1
+ 5 5096
= 5095 5097
all 5098
spec 34 4826 1028
spec 5099 51 5100
spec 5094 364 5101
+ 364 51
+ 4826 5103
+ 512 51
+ 4845 5105
= 5106 5008
+ 1 512
= 780 5108
spec 15 364 1028
spec 5109 51 5110
refl 5104
law 5112
subst 5107 5103 5090 5111 5113
+ 4957 1
+ 4845 780
= 5115 5116
+ 4886 5
+ 5118 1
= 5119 5095
all 5120
spec 23 4826 1028
spec 5121 364 5122
spec 5117 51 5123
subst 5089 5104 5091 5114 5124
subst 5089 5091 4954 5102 5125
s 4953
= 1 5088
+ 4953 0
s 5129
+ 4957 0
s 5131
= 5132 193
add0 4953
law 5134
refl 5130
law 5136
subst 5133 5129 4953 5135 5137
addS 4953 0
law 5139
subst 5089 5130 5127 5138 5140
refl 5087
law 5142
subst 5128 5087 5127 5141 5143
= 3000 193
= 2999 1
+ 51 127
* 5147 364
* 5090 512
= 5149 1
+ 364 4826
spec 5109 4826 5110
+ 4467 4826
* 51 512
+ 5154 4845
+ 1 4845
= 5155 5156
spec 56 364 1028
refl 5153
law 5159
subst 5157 4467 364 5158 5160
* 5090 1
* 364 1
+ 55 5163
= 5162 5164
+ 51 5
* 5166 1
+ 55 59
= 5167 5168
all 5169
spec 80 51 1028
spec 5170 127 5171
spec 5165 364 5172
subst 5150 5153 5151 5161 5173
subst 5150 5151 4953 5152 5174
* 1 512
= 2999 5176
= 563 1
+ 127 51
= 919 3731
spec 15 127 1028
spec 5180 51 5181
= 1 5103
= 5103 1
+ 127 0
s 5185
+ 364 0
s 5187
= 5188 193
add0 127
law 5190
refl 5186
law 5192
subst 5189 5185 127 5191 5193
addS 127 0
law 5195
subst 5184 5186 561 5194 5196
refl 5179
law 5198
subst 5183 5179 561 5197 5199
subst 5178 5179 5147 5182 5200
refl 2964
law 5202
subst 5177 561 5147 5201 5203
subst 5146 5148 4953 5175 5204
refl 2965
law 5206
subst 5145 2964 4953 5205 5207
subst 5086 5127 5087 5144 5208
subst 5086 5087 4954 5126 5209
refl 5083
law 5211
subst 5085 2965 4954 5210 5212
= 4803 3005
spec 4310 1 4311
refl 4799
law 5216
subst 5214 8 13 5215 5217
subst 4952 5083 4955 5213 5218
subst 4952 4955 4843 5082 5219
refl 4800
law 5221
subst 4951 4799 4843 5220 5222
subst 4838 4844 4836 4950 5223
subst 4837 4800 4836 5224 5222
+ 4833 4962
+ 4849 127
+ 4848 5227
+ 17 5228
+ 5229 4965
= 5230 1
+ 4828 4832
+ 4827 5232
+ 1 5233
+ 5 5234
+ 4847 5228
+ 4846 5236
+ 5 5237
+ 17 5238
= 5239 1
+ 5 5233
+ 1 5241
+ 17 5237
+ 5 5243
= 5244 8
= 5243 1
+ 5 5232
+ 4827 5247
+ 17 5236
+ 4846 5249
= 5250 4867
+ 17 4874
+ 4847 25
= 5252 5253
+ 5 113
= 4902 5255
all 5256
spec 34 5 1028
spec 5257 4828 5258
spec 5254 4832 5259
refl 5248
law 5261
subst 5251 5247 4834 5260 5262
+ 17 4867
+ 4846 25
= 5264 5265
spec 5257 4827 5258
spec 5266 5232 5267
subst 5246 5248 4835 5263 5268
refl 5242
law 5270
subst 5245 5241 4835 5269 5271
spec 5257 1 5258
spec 32 5233 5273
subst 5240 5242 4836 5272 5274
+ 4832 4962
+ 5 5276
+ 5228 4965
+ 17 5278
= 5279 25
= 5278 1
+ 4828 4831
+ 4827 5282
+ 1 5283
+ 4829 5284
+ 4847 5227
+ 4846 5286
+ 5 5287
+ 4848 5288
= 5289 1
+ 4829 5283
+ 1 5291
+ 4848 5287
+ 5 5293
= 5294 8
= 5293 1
+ 4829 5282
+ 4827 5297
+ 4848 5286
+ 4846 5299
= 5300 4867
+ 4848 4874
+ 4848 1
+ 4847 5303
= 5302 5304
+ 4887 1
+ 5 5306
= 4890 5307
all 5308
spec 34 4829 1028
spec 5309 4828 5310
spec 5305 4831 5311
refl 5298
law 5313
subst 5301 5297 5232 5312 5314
+ 4848 4867
+ 4846 5303
= 5316 5317
spec 5309 4827 5310
spec 5318 5282 5319
subst 5296 5298 5233 5315 5320
refl 5292
law 5322
subst 5295 5291 5233 5321 5323
+ 4848 8
+ 5 5303
= 5325 5326
spec 5309 1 5310
spec 5327 5283 5328
subst 5290 5292 5234 5324 5329
+ 4831 4962
+ 4829 5331
+ 5227 4965
+ 4848 5333
= 5334 5303
= 5333 1
+ 4828 112
+ 4827 5337
+ 1 5338
+ 4830 5339
+ 4847 127
+ 4846 5341
+ 5 5342
+ 4849 5343
= 5344 1
+ 4830 5338
+ 1 5346
+ 4849 5342
+ 5 5348
= 5349 8
= 5348 1
+ 4830 5337
+ 4827 5352
+ 4849 5341
+ 4846 5354
= 5355 4867
+ 4849 4874
+ 4847 4883
= 5357 5358
* 112 519
+ 5360 8
+ 5360 1
+ 5 5362
= 5361 5363
all 5364
spec 34 4830 1028
spec 5365 4828 5366
spec 5359 112 5367
refl 5353
law 5369
subst 5356 5352 5282 5368 5370
+ 4849 4867
+ 4846 4883
= 5372 5373
spec 5365 4827 5366
spec 5374 5337 5375
subst 5351 5353 5283 5371 5376
refl 5347
law 5378
subst 5350 5346 5283 5377 5379
+ 4849 8
+ 5 4883
= 5381 5382
spec 5365 1 5366
spec 5383 5338 5384
subst 5345 5347 5284 5380 5385
+ 112 4962
+ 4830 5387
+ 127 4965
+ 4849 5389
= 5390 4883
= 5389 1
+ 112 4961
+ 1 5393
+ 127 4964
+ 5 5395
= 5396 8
= 5395 1
+ 112 4828
+ 4827 5399
+ 127 4847
+ 4846 5401
= 5402 4867
= 128 3727
spec 15 112 1028
spec 5404 4828 5405
refl 5400
law 5407
subst 5403 5399 5337 5406 5408
+ 127 4867
+ 4846 128
= 5410 5411
+ 364 8
+ 5 919
= 5413 5414
all 5415
spec 34 112 1028
spec 5416 4827 5417
spec 5412 4828 5418
subst 5398 5400 5338 5409 5419
refl 5394
law 5421
subst 5397 5393 5338 5420 5422
+ 127 8
+ 5 128
= 5424 5425
spec 5416 1 5417
spec 5426 4961 5427
subst 5392 5394 5339 5423 5428
refl 5388
law 5430
subst 5391 5387 5339 5429 5431
+ 5227 1
+ 4849 128
= 5433 5434
+ 5360 5
+ 5436 1
= 5437 5361
all 5438
spec 23 4830 1028
spec 5439 112 5440
spec 5435 4962 5441
subst 5336 5388 5340 5432 5442
subst 5336 5340 5284 5386 5443
refl 5332
law 5445
subst 5335 5331 5284 5444 5446
+ 5228 1
+ 4848 5433
= 5448 5449
spec 4892 4831 4893
spec 5450 4962 5451
subst 5281 5332 5285 5447 5452
subst 5281 5285 5234 5330 5453
refl 5277
law 5455
subst 5280 5276 5234 5454 5456
+ 5229 1
+ 17 5448
= 5458 5459
spec 4904 4832 4905
spec 5460 4962 5461
subst 5231 5277 5235 5457 5462
subst 5231 5235 4836 5275 5463
+ 4833 3552
+ 5229 4816
= 5466 5458
= 4816 1
* 4954 1
* 4958 5
= 5470 1
* 4953 1
+ 55 5472
* 51 5
* 4957 5
+ 5474 5475
= 5476 1
+ 1 5472
+ 5 5475
= 5479 8
= 5475 1
* 4826 1
+ 5482 5163
* 4845 5
* 512 5
+ 5484 5485
= 5486 1
+ 4827 5163
+ 4846 5485
= 5489 4867
* 512 1
= 5491 5176
spec 66 364 1028
spec 5492 1 5493
refl 5488
law 5495
subst 5490 5163 4828 5494 5496
+ 1 5485
= 5486 5498
= 5484 1
* 127 4828
* 364 4847
= 5502 1
* 1 127
* 5504 364
* 4830 1
* 5 5163
= 5506 5507
spec 86 1 1028
spec 85 127 5509
spec 5508 364 5510
* 127 1
* 5512 364
* 364 5
* 5514 512
= 5515 5176
= 5163 4828
spec 66 127 1028
spec 5517 1 5518
refl 5513
law 5520
subst 5516 5512 5504 5519 5521
= 1 5515
* 5514 1
* 364 59
= 5524 5525
* 5485 1
* 512 59
= 5527 5528
all 5529
spec 86 127 1028
spec 5530 1 5531
spec 5526 364 5532
subst 5523 5513 5501 5533 5521
subst 5503 5513 5505 5522 5534
subst 5503 5505 4827 5511 5535
* 127 5163
* 364 5485
= 5538 5163
refl 5537
law 5540
subst 5539 5163 4828 5494 5541
* 4845 1
* 364 5491
= 5543 5544
spec 5530 364 5531
spec 5545 1 5546
subst 5500 5537 5501 5542 5547
subst 5500 5501 4827 5536 5548
refl 5483
law 5550
subst 5499 5482 4827 5549 5551
subst 5487 5488 4961 5497 5552
* 4957 1
+ 5543 5491
= 5554 5555
* 5118 1
* 4886 1
+ 5558 59
= 5557 5559
all 5560
spec 80 4826 1028
spec 5561 364 5562
spec 5556 1 5563
subst 5481 5483 4961 5553 5564
refl 5478
law 5566
subst 5480 5472 4961 5565 5567
+ 1 5475
= 5476 5569
spec 56 1 1028
refl 5473
law 5572
subst 5570 55 1 5571 5573
subst 5477 5478 4962 5568 5574
* 4958 1
+ 55 5554
= 5576 5577
spec 5170 4953 5171
spec 5578 1 5579
subst 5471 5473 4962 5575 5580
= 4816 64
subst 5582 2965 4954 5210 4819
subst 5468 5469 4962 5581 5583
refl 5465
law 5585
subst 5467 3552 4962 5584 5586
+ 1 4816
= 4824 5588
= 4813 1
= 4813 3727
= 4812 1
= 4812 70
refl 4806
law 5594
subst 5593 2965 4954 5210 5595
subst 5592 4988 4840 5034 5596
refl 4807
law 5598
subst 5591 4806 4840 5597 5599
subst 5590 4870 4833 4908 5600
+ 4807 3552
refl 5602
law 5603
subst 5589 4807 4833 5601 5604
subst 4825 5465 5226 5587 5605
subst 4825 5226 4836 5464 5606
subst 4825 4836 4800 5225 5607
subst 4815 3552 17 4823 5608
subst 4805 4807 512 4811 5609
mp 4801 4802 5610
intro 5611
mp 4798 1028 5612
intro 5613
gen 5614
mp 4792 1028 5615
intro 5616
dne 5617
mp 4789 1028 5618
intro 5619
gen 5620
mp 465 4784 5621
intro 5622
dne 5623
mp 479 4778 5624
intro 5625
intro 5626
intro 5627
gen 5628
gen 5629
gen 5630
gen 5631
gen 5632
mp 489 4771 5633
intro 5634
* 127 112
+ 5636 17
* 666 5637
+ 112 5638
= 5639 1
* 5 112
* 1 5641
* 17 112
* 1 5643
* 112 112
* 17 5645
* 1 5646
+ 17 5643
+ 5 5648
+ 5647 5649
+ 5644 5650
+ 5642 5651
+ 64 5652
* 5 5637
+ 5654 112
* 5655 561
+ 5656 17
= 1 5657
= 5657 1
+ 5647 5648
+ 5644 5660
+ 5642 5661
+ 64 5662
+ 5663 5
* 5 17
* 17 127
* 5 5666
* 112 127
* 5 5668
* 127 127
* 112 5670
* 5 5671
+ 112 5668
+ 5672 5673
+ 5669 5674
+ 5667 5675
+ 5665 5676
+ 5677 17
= 5678 1
+ 5662 5
+ 64 5680
+ 5676 17
+ 5665 5682
+ 5665 1
= 5683 5684
= 5682 1
+ 5661 5
+ 5642 5687
+ 5675 17
+ 5667 5689
+ 5667 1
= 5690 5691
= 5689 1
+ 5660 5
+ 5644 5694
+ 5674 17
+ 5669 5696
+ 5669 1
= 5697 5698
= 5696 1
+ 5648 5
+ 5647 5701
+ 5673 17
+ 5672 5703
+ 5672 1
= 5704 5705
= 5703 1
+ 5 5643
+ 17 5708
+ 112 25
+ 17 113
= 5710 5711
all 5426
spec 34 17 1028
spec 5713 5 5714
spec 5712 5643 5715
+ 5643 5
+ 17 5717
+ 5668 17
+ 112 5719
= 5720 113
+ 5668 1
+ 1 5668
= 5722 5723
spec 15 5643 1028
spec 5724 5 5725
refl 5718
law 5727
subst 5721 5717 5708 5726 5728
+ 5673 1
+ 112 5722
= 5730 5731
+ 2498 1
= 5733 5424
all 5734
spec 23 17 1028
spec 5735 5643 5736
spec 5732 5 5737
subst 5707 5718 5709 5729 5738
subst 5707 5709 5649 5716 5739
refl 5702
law 5741
subst 5706 5701 5649 5740 5742
+ 5674 1
+ 5672 5730
= 5744 5745
* 364 364
* 127 5747
* 17 5748
+ 5749 5
+ 5750 1
+ 5749 8
= 5751 5752
all 5753
spec 23 5647 1028
spec 5754 5648 5755
spec 5746 5 5756
subst 5700 5702 5650 5743 5757
refl 5695
law 5759
subst 5699 5694 5650 5758 5760
+ 5675 1
+ 5669 5744
= 5762 5763
* 17 4826
+ 5765 5
+ 5766 1
+ 5765 8
= 5767 5768
all 5769
spec 23 5644 1028
spec 5770 5660 5771
spec 5764 5 5772
subst 5693 5695 5651 5761 5773
refl 5688
law 5775
subst 5692 5687 5651 5774 5776
+ 5676 1
+ 5667 5762
= 5778 5779
* 112 364
* 17 5781
+ 5782 5
+ 5783 1
+ 5782 8
= 5784 5785
all 5786
spec 23 5642 1028
spec 5787 5661 5788
spec 5780 5 5789
subst 5686 5688 5652 5777 5790
refl 5681
law 5792
subst 5685 5680 5652 5791 5793
+ 5677 1
+ 5665 5778
= 5795 5796
+ 5717 1
+ 5643 8
= 5798 5799
all 5800
spec 23 64 1028
spec 5801 5662 5802
spec 5797 5 5803
subst 5679 5681 5653 5794 5804
= 5657 42
= 5656 1
+ 5644 17
+ 64 5808
+ 51 112
* 5809 5810
+ 5669 112
+ 5665 5812
* 5813 5147
= 5814 1
+ 64 5642
+ 5816 5661
+ 5665 5667
+ 5818 1
+ 5665 5691
= 5819 5820
spec 5801 5642 5802
spec 5821 5661 5822
* 64 5810
* 5808 5810
+ 5824 5825
* 5665 5147
* 5812 5147
+ 5827 5828
= 5829 1
+ 5816 5825
+ 5818 5828
= 5832 5819
= 5828 1
+ 5644 5647
+ 5835 5648
+ 5669 5672
+ 5837 1
+ 5669 5705
= 5838 5839
spec 5770 5647 5771
spec 5840 5648 5841
* 5644 5810
* 17 5810
+ 5843 5844
* 5669 5147
* 112 5147
+ 5846 5847
= 5848 1
+ 5835 5844
+ 5837 5847
= 5851 5838
= 5847 1
+ 5001 5643
* 112 51
+ 5855 5668
= 5856 5723
spec 53 17 1028
refl 5854
law 5859
subst 5857 5001 17 5858 5860
* 112 216
+ 5855 238
= 5862 5863
* 127 8
* 127 5
+ 5866 5512
= 5865 5867
all 5868
spec 74 17 1028
spec 5869 51 5870
spec 5864 112 5871
subst 5853 5854 5648 5861 5872
refl 5850
law 5874
subst 5852 5844 5648 5873 5875
+ 1 5847
= 5848 5877
= 5846 1
* 5644 51
* 5644 112
+ 5880 5881
* 5669 51
* 5669 127
+ 5883 5884
= 5885 1
+ 5644 5881
+ 5669 5884
= 5888 5698
= 5884 1
* 5643 112
* 1 5891
* 5668 127
* 5 5893
= 5894 59
* 5668 1
* 112 5512
= 5896 5897
* 5866 1
* 127 59
= 5899 5900
all 5901
spec 86 17 1028
spec 5902 112 5903
spec 5898 112 5904
refl 5892
law 5906
subst 5895 5891 5646 5905 5907
* 5669 1
* 5 5896
= 5909 5910
spec 85 5643 5509
spec 5911 112 5912
subst 5890 5892 5647 5908 5913
refl 5887
law 5915
subst 5889 5881 5647 5914 5916
+ 1 5884
= 5885 5918
spec 53 5644 1028
refl 5882
law 5921
subst 5919 5880 5644 5920 5922
subst 5886 5887 5835 5917 5923
* 5669 216
+ 5883 5909
= 5925 5926
* 5765 8
* 5765 5
* 5765 1
+ 5929 5930
= 5928 5931
all 5932
spec 74 5644 1028
spec 5933 51 5934
spec 5927 112 5935
subst 5879 5882 5835 5924 5936
refl 5845
law 5938
subst 5878 5843 5835 5937 5939
subst 5849 5850 5836 5876 5940
* 5812 1
+ 5909 238
= 5942 5943
* 5766 1
+ 5930 59
= 5945 5946
all 5947
spec 80 5644 1028
spec 5948 17 5949
spec 5944 5810 5950
subst 5834 5845 5836 5941 5951
subst 5834 5836 5661 5842 5952
refl 5831
law 5954
subst 5833 5825 5661 5953 5955
+ 1 5828
= 5829 5957
= 5827 1
* 64 51
* 64 112
+ 5960 5961
* 5665 51
* 5665 127
+ 5963 5964
= 5965 1
+ 64 5961
+ 5665 5964
= 5968 5684
* 5665 1
* 5 70
= 5970 5971
spec 85 5 5509
spec 5972 112 5973
refl 5967
law 5975
subst 5969 5961 5642 5974 5976
+ 1 5964
= 5965 5978
spec 53 64 1028
refl 5962
law 5981
subst 5979 5960 64 5980 5982
subst 5966 5967 5816 5977 5983
* 5665 216
+ 5963 5970
= 5985 5986
* 5643 8
* 5643 5
* 5643 1
+ 5989 5990
= 5988 5991
all 5992
spec 74 64 1028
spec 5993 51 5994
spec 5987 112 5995
subst 5959 5962 5816 5984 5996
refl 5826
law 5998
subst 5958 5824 5816 5997 5999
subst 5830 5831 5817 5956 6000
* 5813 1
+ 5970 5942
= 6002 6003
* 5717 1
+ 5990 59
= 6005 6006
all 6007
spec 80 64 1028
spec 6008 5808 6009
spec 6004 5810 6010
subst 5815 5826 5817 6001 6011
subst 5815 5817 5663 5823 6012
* 5809 283
* 5813 561
= 6015 6002
= 561 1
+ 112 51
spec 5404 51 5405
= 1 5179
= 5179 1
+ 112 0
s 6022
= 5186 193
add0 112
law 6025
refl 6023
law 6027
subst 6024 6022 112 6026 6028
addS 112 0
law 6030
subst 6021 6023 283 6029 6031
refl 6018
law 6033
subst 6020 6018 283 6032 6034
subst 6017 6018 5810 6019 6035
refl 6014
law 6037
subst 6016 283 5810 6036 6038
* 1 561
= 5656 6040
= 5655 1
+ 64 5644
+ 6043 17
+ 5665 5669
+ 6045 1
+ 5665 5698
= 6046 6047
spec 5801 5644 5802
spec 6048 17 6049
= 5655 2696
= 5654 1
* 1 5708
* 5 25
+ 5665 59
= 6054 6055
spec 73 5 5052
spec 6056 5643 6057
= 5654 59
= 5637 1
= 5637 42
= 5512 5504
spec 66 112 1028
spec 6062 17 6063
refl 445
law 6065
subst 6061 348 5643 6064 6066
subst 6060 5717 5708 5726 6067
refl 448
law 6069
subst 6059 445 5708 6068 6070
subst 6052 6053 6043 6058 6071
refl 449
law 6073
subst 6051 448 6043 6072 6074
subst 6042 6044 5809 6050 6075
refl 450
law 6077
subst 6041 449 5809 6076 6078
subst 5807 6014 5811 6039 6079
subst 5807 5811 5663 6013 6080
refl 451
law 6082
subst 5806 450 5663 6081 6083
subst 5659 5664 5653 5805 6084
subst 5658 451 5653 6085 6083
+ 5647 5708
+ 5644 6087
+ 5642 6088
+ 64 6089
+ 17 6090
+ 17 5668
+ 5672 6092
+ 5669 6093
+ 5667 6094
+ 5665 6095
+ 112 6096
= 6097 1
+ 17 6089
+ 64 6099
+ 112 6095
+ 5665 6101
= 6102 5684
= 6101 1
+ 17 6088
+ 5642 6105
+ 112 6094
+ 5667 6107
= 6108 5691
= 6107 1
+ 17 6087
+ 5644 6111
+ 112 6093
+ 5669 6113
= 6114 5698
= 6113 1
+ 5647 5709
+ 112 6092
+ 5672 6118
= 6119 5705
refl 6117
law 6121
subst 6120 5709 5649 5716 6122
+ 112 5705
+ 5672 113
= 6124 6125
spec 5713 5647 5714
spec 6126 5708 6127
subst 6116 6117 5650 6123 6128
refl 6112
law 6130
subst 6115 6111 5650 6129 6131
+ 112 5698
+ 5669 113
= 6133 6134
spec 5713 5644 5714
spec 6135 6087 6136
subst 6110 6112 5651 6132 6137
refl 6106
law 6139
subst 6109 6105 5651 6138 6140
+ 112 5691
+ 5667 113
= 6142 6143
spec 5713 5642 5714
spec 6144 6088 6145
subst 6104 6106 5652 6141 6146
refl 6100
law 6148
subst 6103 6099 5652 6147 6149
+ 112 5684
+ 5665 113
= 6151 6152
spec 5713 64 5714
spec 6153 6089 6154
subst 6098 6100 5653 6150 6155
= 5639 113
= 5638 1
* 1 112
+ 1 6159
+ 51 6160
* 6161 5708
* 5 127
+ 5 6163
+ 51 6164
* 6165 6092
= 6166 1
+ 5642 5835
+ 64 6168
+ 5708 6169
+ 5667 5837
+ 5665 6171
+ 6092 6172
= 6173 1
+ 5647 5643
+ 5644 6175
+ 5642 6176
+ 64 6177
+ 5 6178
+ 5672 5668
+ 5669 6180
+ 5667 6181
+ 5665 6182
+ 17 6183
= 6184 1
+ 5 6177
+ 64 6186
+ 17 6182
+ 5665 6188
= 6189 5684
= 6188 1
+ 5 6176
+ 5642 6192
+ 17 6181
+ 5667 6194
= 6195 5691
= 6194 1
+ 5 6175
+ 5644 6198
+ 17 6180
+ 5669 6200
= 6201 5698
+ 17 5705
+ 5672 25
= 6203 6204
spec 5257 5647 5258
spec 6205 5643 6206
refl 6199
law 6208
subst 6202 6198 6087 6207 6209
+ 17 5698
+ 5669 25
= 6211 6212
spec 5257 5644 5258
spec 6213 6175 6214
subst 6197 6199 6088 6210 6215
refl 6193
law 6217
subst 6196 6192 6088 6216 6218
+ 17 5691
+ 5667 25
= 6220 6221
spec 5257 5642 5258
spec 6222 6176 6223
subst 6191 6193 6089 6219 6224
refl 6187
law 6226
subst 6190 6186 6089 6225 6227
+ 17 5684
+ 5665 25
= 6229 6230
spec 5257 64 5258
spec 6231 6177 6232
subst 6185 6187 6090 6228 6233
+ 5643 6169
+ 5 6235
+ 5668 6172
+ 17 6237
= 6238 25
= 6237 1
+ 5643 6168
+ 64 6241
+ 5668 6171
+ 5665 6243
= 6244 5684
= 6243 1
+ 5643 5835
+ 5642 6247
+ 5668 5837
+ 5667 6249
= 6250 5691
= 6249 1
+ 5643 5647
+ 5644 6253
+ 5668 5672
+ 5669 6255
= 6256 5698
spec 5724 5647 5725
refl 6254
law 6259
subst 6257 6253 6175 6258 6260
+ 5668 5698
+ 5669 5722
= 6262 6263
+ 4826 8
+ 4826 1
+ 5 6266
= 6265 6267
all 6268
spec 34 5643 1028
spec 6269 5644 6270
spec 6264 5647 6271
subst 6252 6254 6176 6261 6272
refl 6248
law 6274
subst 6251 6247 6176 6273 6275
+ 5668 5691
+ 5667 5722
= 6277 6278
spec 6269 5642 6270
spec 6279 5835 6280
subst 6246 6248 6177 6276 6281
refl 6242
law 6283
subst 6245 6241 6177 6282 6284
+ 5668 5684
+ 5665 5722
= 6286 6287
spec 6269 64 6270
spec 6288 6168 6289
subst 6240 6242 6178 6285 6290
refl 6236
law 6292
subst 6239 6235 6178 6291 6293
+ 6092 1
+ 17 5722
= 6295 6296
spec 4904 5643 4905
spec 6297 6169 6298
subst 6174 6236 6179 6294 6299
subst 6174 6179 6090 6234 6300
* 51 5708
* 6160 5708
+ 6302 6303
* 51 6092
* 6164 6092
+ 6305 6306
= 6307 1
+ 5708 6303
+ 6092 6306
= 6310 6295
= 6306 1
+ 5642 5647
+ 6043 6313
+ 5667 5672
+ 6045 6315
= 6316 1
+ 5644 6313
+ 64 6318
+ 5669 6315
+ 5665 6320
= 6321 5684
+ 5669 5691
+ 5667 5698
= 6323 6324
+ 5765 1
+ 5 6326
= 5768 6327
all 6328
spec 34 5644 1028
spec 6329 5642 6330
spec 6325 5647 6331
refl 6319
law 6333
subst 6322 6318 6168 6332 6334
spec 6048 6313 6049
subst 6317 6319 6169 6335 6336
* 6159 5708
+ 6053 6338
* 5 6092
* 6163 6092
+ 6340 6341
= 6342 1
+ 6043 6338
+ 6045 6341
= 6345 6046
= 6341 1
* 6159 5
* 6159 5643
+ 6348 6349
* 6163 17
* 6163 5668
+ 6351 6352
= 6353 1
+ 5642 6349
+ 5667 6352
= 6356 5691
= 6352 1
* 112 5643
* 1 6359
* 127 5668
* 5 6361
= 6362 59
= 6361 1
* 348 112
* 5636 127
= 6366 5504
refl 6365
law 6368
subst 6367 348 5643 6064 6369
= 1 6366
* 5636 1
* 127 238
= 6372 6373
all 5526
spec 86 112 1028
spec 6375 17 6376
spec 6374 112 6377
subst 6371 6365 6359 6378 6369
subst 6364 6365 5891 6370 6379
subst 6364 5891 5646 5905 6380
refl 6360
law 6382
subst 6363 6359 5646 6381 6383
* 6163 1
* 5 5512
= 6385 6386
spec 85 112 5509
spec 6387 5643 6388
subst 6358 6360 5647 6384 6389
refl 6355
law 6391
subst 6357 6349 5647 6390 6392
+ 1 6352
= 6353 6394
= 6351 1
* 1 148
* 5 146
= 6398 59
spec 6062 5 6063
refl 6397
law 6401
subst 6399 148 5641 6400 6402
spec 6387 5 6388
subst 6396 6397 5642 6403 6404
refl 6350
law 6406
subst 6395 6348 5642 6405 6407
subst 6354 6355 6313 6393 6408
* 6163 25
+ 6351 6385
= 6410 6411
* 17 364
* 6413 8
* 6413 5
* 6413 1
+ 6415 6416
= 6414 6417
all 6418
spec 74 6159 1028
spec 6419 5 6420
spec 6412 5643 6421
subst 6347 6350 6313 6409 6422
refl 6344
law 6424
subst 6346 6338 6313 6423 6425
+ 1 6341
= 6342 6427
refl 6339
law 6429
subst 6428 6053 6043 6058 6430
subst 6343 6344 6314 6426 6431
* 6164 1
+ 59 6385
= 6433 6434
spec 79 6159 5078
spec 6435 5708 6436
subst 6312 6339 6314 6432 6437
subst 6312 6314 6169 6337 6438
refl 6309
law 6440
subst 6311 6303 6169 6439 6441
+ 1 6306
= 6307 6443
= 6305 1
* 51 5643
+ 5474 6446
* 51 5668
+ 4523 6448
= 6449 1
+ 5 6446
+ 17 6448
= 6452 25
spec 56 5643 1028
refl 6451
law 6455
subst 6453 6446 5643 6454 6456
+ 1 6448
= 6449 6458
spec 56 5 1028
refl 6447
law 6461
subst 6459 5474 5 6460 6462
subst 6450 6451 5708 6457 6463
* 51 25
+ 4523 55
= 6465 6466
* 51 8
+ 5474 55
= 6468 6469
all 6470
spec 74 51 1028
spec 6471 5 6472
spec 6467 5643 6473
subst 6445 6447 5708 6464 6474
refl 6304
law 6476
subst 6444 6302 5708 6475 6477
subst 6308 6309 6170 6442 6478
* 6165 1
+ 55 6433
= 6480 6481
spec 5170 6160 5171
spec 6482 5708 6483
subst 6167 6304 6170 6479 6484
subst 6167 6170 6090 6301 6485
* 6161 445
* 6165 5637
= 6488 6480
refl 6487
law 6490
subst 6489 445 5708 6068 6491
* 1 5637
= 5638 6493
= 666 1
+ 6160 51
+ 6164 51
= 6497 1
+ 51 6159
+ 1 6499
+ 5 216
+ 51 8
= 6501 6502
spec 34 1 1028
spec 33 51 6504
spec 6503 6159 6505
+ 6159 51
+ 1 6507
+ 6163 51
+ 5 6509
= 6510 8
+ 6163 1
+ 1 6163
= 6512 6513
spec 15 6159 1028
spec 6514 51 6515
refl 6508
law 6517
subst 6511 6507 6499 6516 6518
+ 6164 1
+ 5 6512
= 6520 6521
spec 22 6159 4947
spec 6522 51 6523
subst 6498 6508 6500 6519 6524
subst 6498 6500 6161 6506 6525
s 6160
= 1 6497
+ 6160 0
s 6529
+ 6164 0
s 6531
= 6532 193
add0 6160
law 6534
refl 6530
law 6536
subst 6533 6529 6160 6535 6537
addS 6160 0
law 6539
subst 6498 6530 6527 6538 6540
refl 6496
law 6542
subst 6528 6496 6527 6541 6543
= 666 193
= 568 1
* 5810 1
* 5147 5
= 6548 1
+ 55 238
+ 5474 5866
= 6551 1
+ 1 238
+ 5 5866
= 6554 8
spec 6062 1 6063
refl 6553
law 6557
subst 6555 238 6159 6556 6558
+ 1 5866
= 6551 6560
refl 6550
law 6562
subst 6561 55 1 5571 6563
subst 6552 6553 6160 6559 6564
* 5147 1
+ 55 5512
= 6566 6567
spec 5170 112 5171
spec 6568 1 6569
subst 6549 6550 6160 6565 6570
= 568 64
refl 288
law 6573
subst 6572 283 5810 6036 6574
subst 6546 6547 6160 6571 6575
refl 444
law 6577
subst 6545 288 6160 6576 6578
subst 6495 6527 6496 6544 6579
subst 6495 6496 6161 6526 6580
refl 446
law 6582
subst 6494 444 6161 6581 6583
subst 6158 6487 6162 6492 6584
subst 6158 6162 6090 6486 6585
refl 447
law 6587
subst 6157 446 6090 6586 6588
subst 5640 6091 5653 6156 6589
subst 5640 5653 451 6086 6590
gen 6591
gen 6592
gen 6593
gen 6594
mp 456 5635 6595
intro 6596
imp 423 4341
all 6598
imp 6599 89
all 6600
imp 6601 89
imp 204 6602
all 6603
spec 6603 1 1028
spec 92 1 1028
mp 92 6605 6606
intro 6607
imp 287 4341
all 6609
imp 6610 89
all 6611
imp 6612 89
imp 379 6613
imp 6603 6614
all 6615
imp 900 434
all 6617
imp 6618 89
all 6619
imp 6620 89
imp 97 6621
ind 6603
* 6 112
s 6624
* 6625 1
* 303 0
s 6627
= 6626 6628
imp 6629 89
all 6630
imp 6631 89
imp 900 6632
all 6633
spec 6619 0 1028
spec 181 1 1028
imp 97 186
imp 948 6637
spec 1116 0 1117
spec 6638 1 6639
mp 900 6640 1028
spec 97 1 1028
mp 97 6641 6642
mp 180 6636 6643
intro 6644
dne 6645
intro 6646
gen 6647
mp 6634 6635 6648
intro 6649
intro 6650
mp 6622 6623 6651
spec 3511 5 3512
mp 102 6653 3514
mp 379 6654 1028
mp 204 1028 6655
* 3000 17
s 6657
= 4351 6658
imp 6659 89
all 6660
imp 6661 89
imp 1300 6662
all 6663
imp 6664 89
all 6665
imp 6666 89
* 384 5
= 6668 4566
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
= 113 112
imp 6675 89
all 6676
imp 6677 89
* 514 5
= 6679 4577
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 4332 6686
imp 4504 6687
imp 2998 6688
imp 2991 6689
imp 2580 3048
imp 229 6691
all 6692
* 685 5
s 4602
= 6694 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 379 6702
imp 3129 6703
imp 6693 6704
imp 3044 6705
all 6706
= 216 519
imp 6708 89
all 6709
imp 6710 89
= 59 690
imp 6712 89
all 6713
imp 6714 89
imp 363 6715
imp 229 6716
all 6717
* 718 5
* 2249 1
s 6720
= 6719 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 379 6728
imp 375 6729
imp 6718 6730
imp 6711 6731
all 6732
all 6733
spec 400 112 1028
spec 6734 17 6735
spec 6707 17 6736
spec 6690 5 6737
mp 359 6738 1028
mp 371 6739 1028
spec 92 17 1028
mp 6678 6740 6741
mp 740 6742 1028
= 7 563
imp 6744 89
all 6745
imp 6746 89
* 4707 17
s 6748
= 4739 6749
imp 6750 89
all 6751
imp 6752 89
imp 6747 6753
all 6754
imp 6755 89
all 6756
imp 6757 89
= 7 1127
imp 6759 89
all 6760
imp 6761 89
* 3264 1
* 3295 17
s 6764
= 6763 6765
imp 6766 89
all 6767
imp 6768 89
imp 6762 6769
all 6770
imp 6771 89
all 6772
imp 6773 89
* 127 6749
+ 6775 17
* 4707 6776
s 6777
= 4739 6778
imp 6779 89
all 6780
imp 6781 89
imp 6747 6782
all 6783
* 17 4566
+ 6785 1
spec 6772 6786 1028
* 718 1
= 6788 5
imp 6789 89
all 6790
imp 6791 89
s 4816
* 4400 6793
* 112 6793
+ 6795 5
* 3000 6796
s 6797
= 1 6778
* 4707 1
s 6800
* 127 6801
+ 6802 1
* 4707 6803
s 6804
* 4709 6801
= 6805 6806
* 3295 1
s 6808
* 5 6809
+ 6810 1
* 3295 6811
s 6812
* 3295 5
s 6814
* 6815 6809
= 6813 6816
all 6817
spec 411 3000 1028
spec 6818 112 6819
spec 6807 5 6820
refl 6798
law 6822
subst 6799 6798 6794 6821 6823
= 1 127
imp 6825 89
* 4709 6749
= 4739 6827
imp 6828 89
all 6829
imp 6830 89
* 3295 364
s 6832
= 6788 6833
imp 6834 89
all 6835
imp 6836 89
* 6833 5
= 6788 6838
imp 6839 89
all 6840
imp 6841 89
imp 6837 6842
= 4659 17
imp 6844 89
all 6845
imp 6846 89
= 4659 69
imp 6848 89
all 6849
imp 6850 89
imp 6847 6851
all 6852
* 193 512
s 6854
spec 249 6855 1028
spec 6853 4400 6856
spec 6843 6793 6857
= 7 364
imp 6859 89
all 6860
imp 6861 89
= 6763 6833
imp 6863 89
all 6864
imp 6865 89
imp 4736 6866
spec 6867 1 1028
spec 209 127 4284
spec 252 1 1028
spec 251 127 6870
mp 6747 6871 1028
mp 2419 6869 6872
mp 6826 6873 1028
mp 6862 6868 6874
mp 4743 6858 6875
mp 6831 1028 6876
intro 6877
* 3295 112
s 6879
* 6833 6880
= 6763 6881
imp 6882 89
all 6883
imp 6884 89
subst 3747 1 127 1028 3871
* 1127 690
s 6887
* 6888 1
= 6889 5
imp 6890 89
all 6891
imp 6892 89
* 6793 4400
= 1 6827
* 4709 1
* 1 4709
= 6896 6897
spec 66 4400 1028
spec 6898 6793 6899
refl 6794
law 6901
subst 6895 6794 6894 6900 6902
* 2219 1
= 6904 6749
imp 6905 89
all 6906
imp 6907 89
= 6889 6880
imp 6909 89
all 6910
imp 6911 89
* 6880 5
= 6889 6913
imp 6914 89
all 6915
imp 6916 89
imp 6912 6917
* 1197 723
s 6919
* 6920 1
= 6921 17
imp 6922 89
all 6923
imp 6924 89
= 6921 69
imp 6926 89
all 6927
imp 6928 89
imp 6925 6929
all 6930
spec 249 2190 1028
spec 6931 6793 6932
spec 6918 4400 6933
* 2190 17
= 6935 6793
spec 6906 17 1028
mp 6936 6937 1028
intro 6938
mp 6908 6934 6939
subst 6893 6894 6794 6903 6940
subst 6885 127 1 6886 6941
mp 6831 1028 6942
intro 6943
mp 6826 6878 6944
intro 6945
dne 6946
subst 6792 6794 6798 6824 6947
intro 6948
gen 6949
mp 6784 6787 6950
intro 6951
mp 6774 1028 6952
intro 6953
gen 6954
mp 6671 1028 6955
intro 6956
dne 6957
mp 6758 1028 6958
intro 6959
gen 6960
mp 6674 6743 6961
intro 6962
dne 6963
mp 6667 1028 6964
intro 6965
gen 6966
mp 6601 6656 6967
intro 6968
dne 6969
intro 6970
intro 6971
gen 6972
mp 6616 6652 6973
mp 6604 6608 6974
intro 6975
intro 6976
gen 6977
gen 6978
mp 443 6597 6979
intro 6980
s 148
* 17 6982
+ 6983 5
* 112 6984
s 6985
= 6986 1
* 17 17
* 5 6988
* 1 6989
* 1 17
+ 6991 5665
+ 6990 6992
+ 51 6993
s 348
* 6995 6982
= 1 6996
= 6996 1
+ 51 5665
+ 51 6991
* 6999 7000
+ 51 5643
+ 51 5641
* 7002 7003
= 7004 1
+ 6990 5665
+ 7000 7006
* 5 5646
+ 7008 5643
+ 7003 7009
= 7010 1
+ 6991 7006
+ 51 7012
+ 5641 7009
+ 51 7014
= 7015 216
+ 7008 1
+ 5641 7017
+ 5641 1
+ 7008 7019
= 7018 7020
+ 5666 8
+ 5666 1
+ 5 7023
= 7022 7024
all 7025
spec 34 6991 1028
spec 7026 6990 7027
spec 7021 5665 7028
refl 7013
law 7030
subst 7016 7012 6993 7029 7031
+ 7003 1
+ 51 7019
= 7033 7034
+ 5166 1
= 7036 6502
all 7037
spec 23 51 1028
spec 7038 6991 7039
spec 7035 7006 7040
subst 7011 7013 6994 7032 7041
* 51 7000
* 5665 7000
+ 7043 7044
* 51 7003
* 5643 7003
+ 7046 7047
= 7048 1
+ 7000 7044
+ 7003 7047
= 7051 7033
= 7047 1
+ 5665 6990
+ 5643 1
+ 1 5643
= 7055 7056
spec 15 5665 1028
spec 7057 6990 7058
* 5665 6991
+ 5963 7060
* 5643 51
* 5643 5641
+ 7062 7063
= 7064 1
+ 5665 7060
+ 5643 7063
= 7067 7055
= 7063 1
* 1 6988
* 5 7070
* 5 5645
* 17 7072
= 7073 1
* 64 6988
spec 5972 6988 5973
* 59 6988
* 69 5645
* 1 5645
= 7078 7079
= 70 6991
spec 66 5 1028
spec 7081 1 7082
refl 7077
law 7084
subst 7080 59 64 7083 7085
= 1 7078
* 148 1
* 112 59
= 7088 7089
all 7090
spec 86 5 1028
spec 7091 1 7092
spec 84 6988 7093
subst 7087 7077 7071 7094 7085
subst 7074 7077 7075 7086 7095
subst 7074 7075 6990 7076 7096
* 17 6991
* 5 7098
* 112 5641
* 17 7100
= 7101 70
= 7100 1
* 6991 17
* 5641 1
* 5 238
= 7105 7106
spec 85 17 5509
spec 7107 17 7108
* 70 17
* 148 112
= 7111 6159
= 238 6159
spec 66 17 1028
spec 7113 1 7114
refl 7110
law 7116
subst 7112 70 6991 7115 7117
= 1 7111
spec 5902 1 5903
spec 7090 17 7120
subst 7119 7110 7098 7121 7117
subst 7103 7110 7104 7118 7122
subst 7103 7104 7070 7109 7123
refl 7099
law 7125
subst 7102 7098 7070 7124 7126
* 17 238
= 5990 7128
spec 7091 17 7092
spec 7129 6991 7130
subst 7069 7099 7071 7127 7131
subst 7069 7071 6990 7097 7132
refl 7066
law 7134
subst 7068 7060 6990 7133 7135
+ 1 7063
= 7064 7137
spec 53 5665 1028
refl 7061
law 7140
subst 7138 5963 5665 7139 7141
subst 7065 7066 7054 7136 7142
* 5643 216
+ 7062 5990
= 7144 7145
* 5668 8
* 5668 5
+ 7148 5896
= 7147 7149
all 7150
spec 74 5665 1028
spec 7151 51 7152
spec 7146 6991 7153
subst 7053 7061 7054 7143 7154
subst 7053 7054 7006 7059 7155
refl 7050
law 7157
subst 7052 7044 7006 7156 7158
+ 1 7047
= 7048 7160
= 7046 1
* 51 51
* 51 6991
+ 7163 7164
* 51 5641
+ 7163 7166
= 7167 1
+ 51 7164
+ 51 7166
= 7170 216
spec 56 6991 1028
refl 7169
law 7173
subst 7171 7164 6991 7172 7174
+ 1 7166
= 7167 7176
spec 56 51 1028
refl 7165
law 7179
subst 7177 7163 51 7178 7180
subst 7168 7169 7000 7175 7181
* 51 216
+ 7163 55
= 7183 7184
spec 6471 51 6472
spec 7185 6991 7186
subst 7162 7165 7000 7182 7187
refl 7045
law 7189
subst 7161 7043 7000 7188 7190
subst 7049 7050 7007 7159 7191
* 7002 1
+ 55 5990
= 7193 7194
spec 5170 5665 5171
spec 7195 7000 7196
subst 7005 7045 7007 7192 7197
subst 7005 7007 6994 7042 7198
* 6999 402
* 7002 6982
= 7201 7193
= 6982 1
+ 6991 51
+ 1 5641
= 7019 7205
spec 15 6991 1028
spec 7206 51 7207
s 6991
+ 5641 51
= 1 7210
= 7210 1
+ 6991 0
s 7213
+ 5641 0
s 7215
= 7216 193
add0 6991
law 7218
refl 7214
law 7220
subst 7217 7213 6991 7219 7221
addS 6991 0
law 7223
subst 7212 7214 7209 7222 7224
refl 7204
law 7226
subst 7211 7204 7209 7225 7227
= 6982 193
refl 402
law 7230
subst 7229 70 6991 7115 7231
subst 7203 7209 7204 7228 7232
subst 7203 7204 7000 7208 7233
refl 7200
law 7235
subst 7202 402 7000 7234 7236
* 1 6982
= 6996 7238
= 6995 1
+ 5665 51
spec 7057 51 7058
s 5665
+ 5643 51
= 1 7244
= 7244 1
+ 5665 0
s 7247
+ 5643 0
s 7249
= 7250 193
add0 5665
law 7252
refl 7248
law 7254
subst 7251 7247 5665 7253 7255
addS 5665 0
law 7257
subst 7246 7248 7243 7256 7258
refl 7241
law 7260
subst 7245 7241 7243 7259 7261
= 6995 193
spec 7113 5 7114
refl 407
law 7265
subst 7263 69 5665 7264 7266
subst 7240 7243 7241 7262 7267
subst 7240 7241 6999 7242 7268
refl 408
law 7270
subst 7239 407 6999 7269 7271
subst 6998 7200 7001 7237 7272
subst 6998 7001 6994 7199 7273
subst 6997 408 6994 7274 7271
+ 6993 51
+ 5641 5643
+ 7008 7277
+ 7278 51
= 7279 1
+ 51 6992
+ 6990 7281
+ 7008 216
+ 51 7017
= 7283 7284
* 17 5671
+ 7286 8
+ 7286 1
+ 5 7288
= 7287 7289
all 7290
spec 34 6990 1028
spec 7291 51 7292
spec 7285 6992 7293
+ 6992 51
+ 6990 7295
+ 7277 51
+ 7008 7297
= 7298 7017
= 7297 1
+ 6991 6999
+ 5641 216
= 7302 7034
spec 7026 51 7027
spec 7303 5665 7304
+ 6991 7241
+ 5641 7244
= 7307 7019
refl 7306
law 7309
subst 7308 7241 6999 7242 7310
+ 7277 1
+ 5641 7055
= 7312 7313
+ 5666 5
+ 7315 1
= 7316 7022
all 7317
spec 23 6991 1028
spec 7318 5665 7319
spec 7314 51 7320
subst 7300 7306 7301 7311 7321
subst 7300 7301 7281 7305 7322
refl 7296
law 7324
subst 7299 7295 7281 7323 7325
+ 7278 1
+ 7008 7312
= 7327 7328
+ 7286 5
+ 7330 1
= 7331 7287
all 7332
spec 23 6990 1028
spec 7333 6992 7334
spec 7329 51 7335
subst 7280 7296 7282 7326 7336
subst 7280 7282 6994 7294 7337
s 6993
= 1 7279
+ 6993 0
s 7341
+ 7278 0
s 7343
= 7344 193
add0 6993
law 7346
refl 7342
law 7348
subst 7345 7341 6993 7347 7349
addS 6993 0
law 7351
subst 7280 7342 7339 7350 7352
refl 7276
law 7354
subst 7340 7276 7339 7353 7355
= 6986 193
= 6985 1
* 1 5665
+ 7359 5
+ 1 7360
* 17 7361
* 5 5643
+ 7363 17
+ 5 7364
* 112 7365
= 7366 1
* 17 7360
+ 70 7368
* 112 7364
+ 148 7370
= 7371 1
+ 6991 7368
+ 5641 7370
= 7374 7019
= 7370 1
* 17 7359
+ 7377 69
* 112 7363
+ 7379 348
= 7380 1
+ 6990 69
+ 7008 348
= 7383 7017
refl 7382
law 7385
subst 7384 69 5665 7264 7386
+ 1 348
= 7380 7388
= 7379 1
* 17 5665
* 1 7391
* 5 6359
= 7393 59
= 6359 1
* 5665 17
spec 7129 17 7130
* 69 17
= 6365 6159
refl 7398
law 7400
subst 7399 69 5665 7264 7401
= 1 6365
* 348 1
* 112 70
= 7404 7405
spec 5902 5 5903
spec 7406 17 7407
subst 7403 7398 7391 7408 7401
subst 7395 7398 7396 7402 7409
subst 7395 7396 6989 7397 7410
refl 7392
law 7412
subst 7394 7391 6989 7411 7413
* 6991 5665
spec 7107 5665 7108
* 70 5665
* 148 5643
= 7418 5644
refl 7417
law 7420
subst 7419 70 6991 7115 7421
= 1 7418
spec 7090 5665 7120
subst 7423 7417 7377 7424 7421
subst 7390 7417 7415 7422 7425
subst 7390 7415 7392 7416 7426
subst 7390 7392 6990 7414 7427
refl 7378
law 7429
subst 7389 7377 6990 7428 7430
subst 7381 7382 7006 7387 7431
+ 7363 1
* 112 7433
+ 7379 238
= 7434 7435
spec 5869 7359 5870
spec 7436 5 7437
subst 7376 7378 7006 7432 7438
refl 7373
law 7440
subst 7375 7368 7006 7439 7441
+ 1 7370
= 7371 7443
refl 7369
law 7445
subst 7444 70 6991 7115 7446
subst 7372 7373 7012 7442 7447
spec 5869 1 5870
spec 5014 7360 7449
subst 7367 7369 7012 7448 7450
subst 7367 7012 6993 7029 7451
= 6985 238
= 6984 1
+ 7360 1
+ 7364 5
= 7456 1
+ 7359 13
+ 7363 8
+ 5 7433
= 7459 7460
* 17 5668
+ 7462 8
+ 7462 1
+ 5 7464
= 7463 7465
all 7466
spec 34 7359 1028
spec 7467 1 7468
spec 7461 5 7469
+ 7359 8
+ 7363 18
= 7472 7433
refl 7471
law 7474
subst 7473 8 13 5215 7475
+ 7364 1
+ 7363 25
= 7477 7478
+ 7462 5
+ 7480 1
= 7481 7463
all 7482
spec 23 7359 1028
spec 7483 5 7484
spec 7479 1 7485
subst 7457 7471 7458 7476 7486
subst 7457 7458 7361 7470 7487
= 6984 13
= 6983 1
* 5 7000
* 17 7003
= 7492 1
+ 5 7359
spec 4310 7359 4311
* 5 6991
+ 4998 7496
* 17 5641
+ 5001 7498
= 7499 1
+ 5 7496
+ 17 7498
= 7502 25
= 7498 1
* 64 17
spec 5972 17 5973
* 59 17
* 69 112
= 7508 6159
refl 7507
law 7510
subst 7509 59 64 7083 7511
= 1 7508
spec 84 17 7093
subst 7513 7507 7496 7514 7511
subst 7504 7507 7505 7512 7515
subst 7504 7505 7359 7506 7516
refl 7501
law 7518
subst 7503 7496 7359 7517 7519
+ 1 7498
= 7499 7521
refl 7497
law 7523
subst 7522 4998 5 5024 7524
subst 7500 7501 7494 7520 7525
spec 5031 6991 5032
subst 7493 7497 7494 7526 7527
subst 7493 7494 7360 7495 7528
= 6983 70
refl 403
law 7531
subst 7530 402 7000 7234 7532
subst 7490 7491 7360 7529 7533
refl 404
law 7535
subst 7489 403 7360 7534 7536
subst 7454 7455 7361 7488 7537
refl 405
law 7539
subst 7453 404 7361 7538 7540
subst 7358 7362 6993 7452 7541
refl 406
law 7543
subst 7357 405 6993 7542 7544
subst 6987 7339 7276 7356 7545
subst 6987 7276 6994 7338 7546
subst 6987 6994 408 7275 7547
gen 7548
gen 7549
gen 7550
mp 412 6981 7551
intro 7552
* 1976 5
* 2190 1
s 7555
= 7554 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
= 58 364
imp 7564 89
all 7565
spec 2997 193 1028
spec 220 1 1028
mp 220 7567 7568
= 113 127
imp 7570 89
all 7571
imp 7572 89
imp 635 186
imp 2882 7574
spec 1116 17 1117
spec 7575 112 7576
+ 193 5
= 7578 17
spec 421 5 1028
+ 6 17
= 7581 1
+ 51 13
+ 168 5
= 1 7584
= 7584 1
+ 51 17
+ 7587 5
= 7588 1
+ 51 18
= 7590 216
refl 6502
law 7592
subst 7591 8 13 5215 7593
+ 7587 1
+ 51 25
= 7595 7596
spec 7038 5 7039
spec 7597 1 7598
subst 7589 6502 7583 7594 7599
= 7584 13
= 168 1
+ 5 51
spec 4310 51 4311
+ 17 51
= 1 7605
= 7605 1
+ 5 0
s 7608
+ 17 0
s 7610
= 7611 193
add0 5
law 7613
refl 7609
law 7615
subst 7612 7608 5 7614 7616
addS 5 0
law 7618
subst 7607 7609 6 7617 7619
refl 7603
law 7621
subst 7606 7603 6 7620 7622
subst 7602 7603 5166 7604 7623
refl 7
law 7625
subst 7601 6 5166 7624 7626
subst 7586 7036 7583 7600 7627
subst 7585 7 7583 7628 7626
+ 216 5
spec 7038 1 7039
spec 7037 5 7631
= 7581 42
= 6 1
+ 1 51
spec 15 1 1028
spec 14 51 7636
= 1 7603
= 7603 1
+ 1 0
s 7640
= 7609 193
add0 1
law 7643
refl 7641
law 7645
subst 7642 7640 1 7644 7646
addS 1 0
law 7648
subst 7639 7641 193 7647 7649
refl 7635
law 7651
subst 7638 7635 193 7650 7652
subst 7634 7635 216 7637 7653
refl 7578
law 7655
subst 7633 193 216 7654 7656
subst 7582 7630 7583 7632 7657
subst 7582 7583 7 7629 7658
subst 7582 7 17 1028 7659
mp 7579 7580 7660
intro 7661
mp 423 7577 7662
mp 7573 7663 1028
mp 4332 7569 7664
* 3147 5
s 6904
= 7666 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
* 1976 1
* 1975 1975
* 1975 7676
s 7677
= 7675 7678
imp 7679 89
all 7680
= 216 1975
imp 7682 89
all 7683
imp 7684 89
spec 346 380 1028
= 216 568
imp 7687 89
all 7688
imp 7689 89
imp 229 7690
imp 4512 7691
spec 236 168 1028
spec 7692 364 7693
mp 4508 7694 4544
mp 3044 7695 1028
mp 7685 7686 7696
* 563 690
s 7698
* 7699 5
s 6889
= 7700 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
* 561 17
* 561 3146
* 7709 7710
+ 7711 5
* 3147 7712
= 7713 7667
imp 7714 89
all 7715
imp 7716 89
* 283 5
* 283 1975
* 7718 7719
+ 7720 1
spec 7706 7721 1028
* 1976 7721
* 2190 7720
s 7724
= 7723 7725
spec 7715 7720 1028
= 7713 1
* 1976 7720
+ 7729 7675
* 3147 7711
+ 7731 7666
= 7732 1
+ 7729 7678
* 3146 3146
* 3146 7735
s 7736
+ 7731 7737
= 7738 1
* 513 7720
s 7740
+ 7729 7741
* 1638 7711
s 7743
+ 7731 7744
= 7745 1
+ 1976 513
* 7747 7720
s 7748
+ 3147 1638
* 7750 7711
s 7751
* 1 7711
s 7753
= 7752 7754
= 1 2219
= 2219 1
+ 283 168
* 7758 512
s 7759
+ 561 283
* 7761 519
s 7762
= 7763 1
+ 1975 513
s 7765
= 1 7750
+ 3147 1
+ 3146 1
s 7769
= 7768 7770
spec 11 1975 1028
spec 7771 513 7772
refl 7747
law 7774
subst 7767 7747 7766 7773 7775
= 7763 193
* 7761 1
+ 571 288
= 7778 7779
+ 563 5
* 7781 1
+ 3743 59
= 7782 7783
all 7784
spec 80 283 1028
spec 7785 168 7786
spec 7780 512 7787
refl 7760
law 7789
subst 7777 7759 7765 7788 7790
subst 7764 7766 7747 7776 7791
* 1 519
s 7793
= 2219 7794
+ 283 17
s 7796
= 1 7761
addS 283 17
law 7799
refl 7758
law 7801
subst 7798 7758 7797 7800 7802
= 563 193
+ 561 112
= 1 7805
refl 7796
law 7807
subst 7806 7796 127 1028 7808
refl 561
law 7810
subst 7804 127 7796 7809 7811
subst 5178 7797 7758 7803 7812
refl 2190
law 7814
subst 7795 561 7758 7813 7815
subst 7757 7760 7747 7792 7816
subst 7756 2190 7747 7817 7815
refl 7749
law 7819
subst 7755 7747 2190 7818 7820
+ 7729 7740
s 7822
+ 7731 7743
s 7824
= 7825 193
= 1 7751
* 7750 1
* 3147 1
* 1638 1
+ 7829 7830
= 7828 7831
+ 7699 5
* 7833 1
* 7699 1
+ 7835 59
= 7834 7836
all 7837
spec 80 1976 1028
spec 7838 513 7839
spec 7832 7720 7840
refl 7748
law 7842
subst 7827 7748 7822 7841 7843
refl 7823
law 7845
subst 7826 7822 7748 7844 7846
addS 7729 7740
law 7848
subst 7746 7823 7749 7847 7849
subst 7746 7749 7725 7821 7850
+ 7731 193
= 7738 7852
= 1 7743
= 7743 1
* 168 7718
* 512 7719
* 7856 7857
* 519 7710
* 1 7859
= 7860 7736
* 283 7709
= 1 7862
= 7862 1
* 168 5
* 283 7865
* 283 17
* 561 7867
= 7868 571
refl 7866
law 7870
subst 7869 7865 512 1028 7871
+ 7363 5641
+ 5665 7873
+ 5 7874
= 1 7868
= 7868 1
+ 5 5665
* 5810 7878
* 5147 5648
= 7880 1
+ 7878 7873
+ 5648 1
+ 17 7055
= 7883 7884
spec 4904 5665 4905
spec 7885 7873 7886
* 51 7878
* 112 7878
+ 7888 7889
* 51 5648
* 127 5648
+ 7891 7892
= 7893 1
+ 7878 7889
+ 5648 7892
= 7896 7883
= 7892 1
+ 5641 7363
+ 1 5666
= 7023 7900
spec 15 5641 1028
spec 7901 7363 7902
* 112 5665
+ 148 7904
* 127 5643
+ 146 7906
= 7907 1
+ 5641 7904
+ 5666 7906
= 7910 7023
= 7906 1
* 5 348
* 17 5636
= 7914 70
refl 7913
law 7916
subst 7915 348 5643 6064 7917
* 5641 17
* 5666 1
* 17 5512
= 7920 7921
spec 7091 112 7092
spec 7922 17 7923
* 148 17
* 146 112
= 7926 6159
refl 7925
law 7928
subst 7927 148 5641 6400 7929
= 1 7926
* 146 1
* 127 70
= 7932 7933
spec 6375 5 6376
spec 7934 17 7935
subst 7931 7925 7904 7936 7929
subst 7912 7925 7919 7930 7937
subst 7912 7919 7913 7924 7938
subst 7912 7913 7363 7918 7939
refl 7909
law 7941
subst 7911 7904 7363 7940 7942
+ 1 7906
= 7907 7944
refl 7905
law 7946
subst 7945 148 5641 6400 7947
subst 7908 7909 7899 7943 7948
* 127 25
+ 146 5512
= 7950 7951
* 364 8
+ 5514 5163
= 7953 7954
all 7955
spec 74 112 1028
spec 7956 5 7957
spec 7952 5665 7958
subst 7898 7905 7899 7949 7959
subst 7898 7899 7873 7903 7960
refl 7895
law 7962
subst 7897 7889 7873 7961 7963
+ 1 7892
= 7893 7965
= 7891 1
* 51 5665
+ 5474 7968
+ 4523 6446
= 7970 1
+ 5 7968
+ 17 6446
= 7973 25
spec 56 5665 1028
refl 7972
law 7976
subst 7974 7968 5665 7975 7977
+ 1 6446
= 7970 7979
refl 7969
law 7981
subst 7980 5474 5 6460 7982
subst 7971 7972 7878 7978 7983
spec 6467 5665 6473
subst 7967 7969 7878 7984 7985
refl 7890
law 7987
subst 7966 7888 7878 7986 7988
subst 7894 7895 7882 7964 7989
spec 6568 7878 6569
subst 7881 7890 7882 7990 7991
subst 7881 7882 7875 7887 7992
* 5810 7865
* 5147 7867
= 7995 6566
= 7867 1
* 7587 5
* 5810 17
= 7999 1
+ 5474 69
+ 4523 348
= 8002 1
+ 5 69
+ 17 348
= 8005 25
refl 8004
law 8007
subst 8006 69 5665 7264 8008
= 8002 7388
refl 8001
law 8011
subst 8010 5474 5 6460 8012
subst 8003 8004 7878 8009 8013
= 6547 6550
spec 5170 17 5171
spec 8015 5 8016
subst 8000 8001 7878 8014 8017
= 7867 6991
= 283 1
spec 2697 51 2698
= 1 6018
= 6018 1
= 6023 193
add0 17
law 8025
refl 7611
law 8027
subst 8024 7610 17 8026 8028
addS 17 0
law 8030
subst 8023 7611 168 8029 8031
refl 7605
law 8033
subst 8022 7605 168 8032 8034
subst 8020 7605 7587 8021 8035
refl 7865
law 8037
subst 8019 168 7587 8036 8038
subst 7997 7998 7878 8018 8039
refl 7994
law 8041
subst 7996 7865 7878 8040 8042
* 1 7867
= 7868 8044
subst 8045 283 5810 6036 7871
subst 7877 7994 7879 8043 8046
subst 7877 7879 7875 7993 8047
subst 7876 7866 7875 8048 7871
+ 5 5641
* 7587 8050
+ 17 5666
* 5810 8052
= 8053 1
+ 5665 7363
+ 8050 8055
+ 5643 7462
+ 8052 8057
= 8058 1
+ 5641 8055
+ 5 8060
+ 5666 8057
+ 17 8062
= 8063 25
= 8062 1
+ 5665 7899
+ 5666 7462
+ 5643 8067
= 8068 7055
refl 8066
law 8070
subst 8069 7899 7873 7903 8071
+ 5666 7055
+ 5643 7023
= 8073 8074
+ 5781 8
+ 5781 1
+ 5 8077
= 8076 8078
all 8079
spec 34 5641 1028
spec 8080 5665 8081
spec 8075 7363 8082
subst 8065 8066 7874 8072 8083
refl 8061
law 8085
subst 8064 8060 7874 8084 8086
+ 8052 1
+ 17 7023
= 8088 8089
spec 4904 5641 4905
spec 8090 8055 8091
subst 8059 8061 7875 8087 8092
* 51 8050
* 17 8050
+ 8094 8095
* 51 8052
* 112 8052
+ 8097 8098
= 8099 1
+ 8050 8095
+ 8052 8098
= 8102 8088
= 8098 1
+ 69 7498
* 112 5666
+ 348 8106
= 8107 1
+ 5665 7498
+ 5643 8106
= 8110 7055
= 8106 1
* 5665 112
spec 7129 112 7130
* 348 127
= 8115 5504
refl 7508
law 8117
subst 8116 69 5665 7264 8118
= 1 8115
spec 7406 112 7407
subst 8120 7508 7498 8121 8118
subst 8112 7508 8113 8119 8122
subst 8112 8113 7363 8114 8123
refl 8109
law 8125
subst 8111 7498 7363 8124 8126
+ 1 8106
= 8107 8128
refl 8105
law 8130
subst 8129 69 5665 7264 8131
subst 8108 8109 8055 8127 8132
* 112 25
+ 348 238
= 8134 8135
spec 5869 5 5870
spec 8136 5641 8137
subst 8104 8105 8055 8133 8138
refl 8101
law 8140
subst 8103 8095 8055 8139 8141
+ 1 8098
= 8099 8143
= 8097 1
+ 5474 7166
* 51 5666
+ 4523 8147
= 8148 1
+ 5 7166
+ 17 8147
= 8151 25
spec 56 5641 1028
refl 8150
law 8154
subst 8152 7166 5641 8153 8155
+ 1 8147
= 8148 8157
refl 8146
law 8159
subst 8158 5474 5 6460 8160
subst 8149 8150 8050 8156 8161
spec 6467 5641 6473
subst 8145 8146 8050 8162 8163
refl 8096
law 8165
subst 8144 8094 8050 8164 8166
subst 8100 8101 8056 8142 8167
spec 8015 8050 8016
subst 8054 8096 8056 8168 8169
subst 8054 8056 7875 8093 8170
* 7587 7718
* 5810 7709
= 8173 6547
= 7709 1
* 5810 5
* 5147 17
= 8177 1
+ 5474 148
+ 4523 146
= 8180 1
+ 5 148
+ 17 146
= 8183 25
refl 8182
law 8185
subst 8184 148 5641 6400 8186
+ 1 146
= 8180 8188
refl 8179
law 8190
subst 8189 5474 5 6460 8191
subst 8181 8182 8050 8187 8192
spec 6568 5 6569
subst 8178 8179 8050 8193 8194
= 7709 6991
refl 7718
law 8197
subst 8196 283 5810 6036 8198
subst 8175 8176 8050 8195 8199
refl 8172
law 8201
subst 8174 7718 8050 8200 8202
* 1 7709
= 7862 8204
refl 7856
law 8206
subst 8205 168 7587 8036 8207
subst 7864 8172 8051 8203 8208
subst 7864 8051 7875 8171 8209
subst 7864 7875 7866 8049 8210
subst 7864 7866 1975 7872 8211
subst 7863 7856 1975 8212 8207
* 3146 1
= 8214 7736
= 1 7859
= 7859 1
* 512 283
* 8218 1975
* 519 561
* 8220 3146
* 1 3146
= 8221 8222
* 519 1
= 8224 7793
spec 66 512 1028
spec 8225 283 8226
refl 8219
law 8228
subst 8223 8218 1975 8227 8229
= 1 8221
* 8220 1
* 519 571
= 8232 8233
* 690 5
* 8235 1
* 690 59
= 8236 8237
all 8238
spec 86 512 1028
spec 8239 283 8240
spec 8234 1975 8241
subst 8231 8219 7857 8242 8229
subst 8217 8219 7676 8230 8243
refl 7857
law 8245
subst 8216 7857 7676 8244 8246
refl 7677
law 8248
subst 8215 7676 7857 8247 8249
subst 7861 1975 7856 8213 8250
* 7709 1
* 1638 8252
* 7862 8224
= 8253 8254
* 2149 59
* 690 1
* 568 8257
= 8256 8258
all 8259
* 3739 59
* 2375 70
= 8261 8262
all 8263
all 8264
spec 354 168 1028
spec 8265 512 8266
spec 8260 7718 8267
spec 8255 7719 8268
subst 7855 7858 7677 8251 8269
refl 7740
law 8271
subst 7854 7740 7677 8270 8272
refl 7734
law 8274
subst 7853 7677 7740 8273 8275
subst 7739 7742 7725 7851 8276
+ 7731 1
= 7732 8278
refl 7730
law 8280
subst 8279 7675 7678 1028 8281
subst 7733 7734 7725 8277 8282
+ 7711 1
* 3147 8284
+ 7731 7829
= 8285 8286
* 7699 8
+ 7700 7835
= 8288 8289
all 8290
spec 74 1976 1028
spec 8291 7720 8292
spec 8287 1 8293
subst 7728 7730 7725 8283 8294
mp 7726 7727 8295
intro 8296
mp 7717 7722 8297
intro 8298
mp 7708 1028 8299
intro 8300
gen 8301
mp 7681 7697 8302
intro 8303
dne 8304
mp 7674 1028 8305
intro 8306
gen 8307
mp 7566 7665 8308
intro 8309
dne 8310
mp 7563 1028 8311
intro 8312
gen 8313
mp 378 1028 8314
intro 8315
dne 8316
intro 8317
intro 8318
intro 8319
intro 8320
gen 8321
gen 8322
gen 8323
gen 8324
mp 401 7553 8325
intro 8326
* 5636 69
= 8328 1
* 112 83
* 112 69
* 127 8331
= 8332 1
* 112 5971
* 146 148
= 1 8335
spec 7934 70 7935
refl 350
law 8338
subst 8336 350 8334 8337 8339
= 8332 5512
= 8331 1
* 17 148
= 1 8343
= 8343 1
= 8343 70
refl 5971
law 8347
subst 8346 70 6991 7115 8348
subst 8345 7496 7359 7517 8349
subst 8344 5971 7359 8350 8348
* 17 64
= 7904 1
* 1 69
= 7913 59
refl 8354
law 8356
subst 8355 69 5665 7264 8357
* 6991 5
spec 7107 5 7108
* 70 5
= 7925 6991
refl 8361
law 8363
subst 8362 70 6991 7115 8364
= 1 7925
spec 7090 5 7120
subst 8366 8361 8352 8367 8364
subst 8353 8361 8359 8365 8368
subst 8353 8359 8354 8360 8369
subst 8353 8354 7359 8358 8370
= 8331 238
refl 83
law 8373
subst 8372 59 64 7083 8374
subst 8342 8352 7359 8371 8375
subst 8342 7359 5971 8351 8376
refl 8330
law 8378
subst 8341 83 5971 8377 8379
subst 8333 8334 350 8340 8380
spec 6374 59 6377
subst 8329 8330 350 8381 8382
gen 8383
gen 8384
gen 8385
gen 8386
mp 355 8327 8387
intro 8388
spec 337 1 1028
mp 229 8390 1028
* 168 1
* 17 6988
s 8393
= 8392 8394
imp 8395 89
all 8396
imp 8397 89
s 59
* 6 8399
= 8400 341
spec 8396 8399 1028
s 64
* 193 8403
* 1 1
* 1 8405
s 8406
= 8404 8407
subst 778 5 193 1028 1861
s 6
* 6 5
s 8411
* 8410 8412
= 8413 1
+ 8405 8406
+ 8405 8415
+ 8405 8416
+ 1 8417
+ 1 8418
+ 1 8419
+ 51 8420
+ 51 8421
* 193 193
* 193 8423
s 8424
* 6 6
* 6 8426
s 8427
= 1 8428
= 8428 1
+ 8421 51
+ 339 340
+ 339 8432
+ 339 8433
+ 5 8434
+ 5 8435
+ 5 8436
+ 51 8437
+ 8438 51
= 8439 1
+ 8420 51
+ 51 8441
+ 8437 51
+ 51 8443
= 8444 216
= 8443 1
+ 51 8419
+ 1 8447
spec 6503 8419 6505
+ 8419 51
+ 1 8450
+ 8436 51
+ 5 8452
= 8453 8
= 8452 1
+ 51 8418
+ 1 8456
spec 6503 8418 6505
+ 8418 51
+ 1 8459
+ 8435 51
+ 5 8461
= 8462 8
= 8461 1
+ 51 8417
+ 1 8465
spec 6503 8417 6505
+ 8417 51
+ 1 8468
+ 8434 51
+ 5 8470
= 8471 8
= 8470 1
+ 51 8416
+ 8405 8474
+ 339 216
+ 339 1
+ 51 8477
= 8476 8478
+ 6988 8
+ 6988 1
+ 5 8481
= 8480 8482
all 8483
spec 34 8405 1028
spec 8484 51 8485
spec 8479 8416 8486
+ 8416 51
+ 8405 8488
+ 8433 51
+ 339 8490
= 8491 8477
= 8490 1
+ 51 8415
+ 8405 8494
spec 8479 8415 8486
+ 8415 51
+ 8405 8497
+ 8432 51
+ 339 8499
= 8500 8477
= 8499 1
+ 51 8406
+ 8405 8503
spec 8479 8406 8486
+ 8406 51
+ 8405 8506
+ 340 51
+ 339 8508
= 8509 8477
+ 340 1
+ 1 340
= 8511 8512
spec 15 8406 1028
spec 8513 51 8514
refl 8507
law 8516
subst 8510 8506 8503 8515 8517
+ 8432 1
+ 339 8511
= 8519 8520
+ 6988 5
+ 8522 1
= 8523 8480
all 8524
spec 23 8405 1028
spec 8525 8406 8526
spec 8521 51 8527
subst 8502 8507 8504 8518 8528
subst 8502 8504 8494 8505 8529
refl 8498
law 8531
subst 8501 8497 8494 8530 8532
+ 8433 1
+ 339 8519
= 8534 8535
spec 8525 8415 8526
spec 8536 51 8537
subst 8493 8498 8495 8533 8538
subst 8493 8495 8474 8496 8539
refl 8489
law 8541
subst 8492 8488 8474 8540 8542
+ 8434 1
+ 339 8534
= 8544 8545
spec 8525 8416 8526
spec 8546 51 8547
subst 8473 8489 8475 8543 8548
subst 8473 8475 8465 8487 8549
refl 8469
law 8551
subst 8472 8468 8465 8550 8552
+ 8435 1
+ 5 8544
= 8554 8555
spec 22 8417 4947
spec 8556 51 8557
subst 8464 8469 8466 8553 8558
subst 8464 8466 8456 8467 8559
refl 8460
law 8561
subst 8463 8459 8456 8560 8562
+ 8436 1
+ 5 8554
= 8564 8565
spec 22 8418 4947
spec 8566 51 8567
subst 8455 8460 8457 8563 8568
subst 8455 8457 8447 8458 8569
refl 8451
law 8571
subst 8454 8450 8447 8570 8572
+ 8437 1
+ 5 8564
= 8574 8575
spec 22 8419 4947
spec 8576 51 8577
subst 8446 8451 8448 8573 8578
subst 8446 8448 8421 8449 8579
refl 8442
law 8581
subst 8445 8441 8421 8580 8582
+ 8438 1
+ 51 8574
= 8584 8585
spec 7038 8420 7039
spec 8586 51 8587
subst 8440 8442 8422 8583 8588
s 8421
= 1 8439
+ 8421 0
s 8592
+ 8438 0
s 8594
= 8595 193
add0 8421
law 8597
refl 8593
law 8599
subst 8596 8592 8421 8598 8600
addS 8421 0
law 8602
subst 8440 8593 8590 8601 8603
refl 8431
law 8605
subst 8591 8431 8590 8604 8606
= 8428 193
= 8427 1
+ 1 8405
+ 1 8610
+ 51 8611
* 216 8612
+ 5 339
+ 5 8614
+ 51 8615
* 5166 8616
= 8617 1
+ 1 8416
+ 8612 8619
+ 5 8433
+ 8616 8621
= 8622 1
+ 8611 8619
+ 51 8624
+ 8615 8621
+ 51 8626
= 8627 216
= 8626 1
+ 8610 8619
+ 1 8630
+ 8614 8621
+ 5 8632
= 8633 8
= 8632 1
+ 8405 8619
+ 1 8636
+ 339 8621
+ 5 8638
= 8639 8
+ 339 8
+ 5 8477
= 8641 8642
spec 8484 1 8485
spec 8643 8416 8644
refl 8637
law 8646
subst 8640 8636 8418 8645 8647
+ 8614 1
= 8649 8642
spec 22 8405 4947
spec 8650 8619 8651
subst 8635 8637 8419 8648 8652
refl 8631
law 8654
subst 8634 8630 8419 8653 8655
+ 8615 1
+ 5 8649
= 8657 8658
spec 22 8610 4947
spec 8659 8619 8660
subst 8629 8631 8420 8656 8661
refl 8625
law 8663
subst 8628 8624 8420 8662 8664
+ 8616 1
+ 51 8657
= 8666 8667
spec 7038 8611 7039
spec 8668 8619 8669
subst 8623 8625 8421 8665 8670
* 51 8612
* 1 8612
+ 8672 8673
* 51 8616
* 5 8616
+ 8675 8676
= 8677 1
+ 8612 8673
+ 8616 8676
= 8680 8666
= 8676 1
* 1 8611
+ 52 8683
* 5 8615
+ 4998 8685
= 8686 1
+ 1 8683
+ 5 8685
= 8689 8
= 8685 1
* 1 8610
+ 8405 8692
* 5 8614
+ 339 8694
= 8695 8477
* 5 8
+ 339 59
= 8697 8698
spec 73 1 5052
spec 8699 8405 8700
refl 8693
law 8702
subst 8696 8692 8415 8701 8703
spec 8699 8610 8700
subst 8691 8693 8416 8704 8705
refl 8688
law 8707
subst 8690 8683 8416 8706 8708
+ 1 8685
= 8686 8710
refl 8684
law 8712
subst 8711 52 1 5060 8713
subst 8687 8688 8619 8709 8714
spec 5067 8611 5068
subst 8682 8684 8619 8715 8716
refl 8679
law 8718
subst 8681 8673 8619 8717 8719
+ 1 8676
= 8677 8721
= 8675 1
* 51 8611
+ 7163 8724
* 51 8615
+ 7163 8726
= 8727 1
+ 51 8724
+ 51 8726
= 8730 216
= 8726 1
* 51 8610
+ 55 8733
* 51 8614
+ 5474 8735
= 8736 1
+ 1 8733
+ 5 8735
= 8739 8
= 8735 1
* 51 8405
+ 55 8742
* 51 339
+ 5474 8744
= 8745 1
+ 1 8742
+ 5 8744
= 8748 8
spec 56 8405 1028
refl 8747
law 8751
subst 8749 8742 8405 8750 8752
+ 1 8744
= 8745 8754
refl 8743
law 8756
subst 8755 55 1 5571 8757
subst 8746 8747 8610 8753 8758
spec 6471 1 6472
spec 6470 8405 8760
subst 8741 8743 8610 8759 8761
refl 8738
law 8763
subst 8740 8733 8610 8762 8764
+ 1 8735
= 8736 8766
refl 8734
law 8768
subst 8767 55 1 5571 8769
subst 8737 8738 8611 8765 8770
spec 6470 8610 8760
subst 8732 8734 8611 8771 8772
refl 8729
law 8774
subst 8731 8724 8611 8773 8775
+ 1 8726
= 8727 8777
refl 8725
law 8779
subst 8778 7163 51 7178 8780
subst 8728 8729 8612 8776 8781
spec 7185 8611 7186
subst 8723 8725 8612 8782 8783
refl 8674
law 8785
subst 8722 8672 8612 8784 8786
subst 8678 8679 8620 8720 8787
spec 5170 1 5171
spec 5169 8612 8789
subst 8618 8674 8620 8788 8790
subst 8618 8620 8421 8671 8791
* 216 8423
* 5166 8426
= 8794 5167
= 8426 1
* 216 216
* 5166 5166
= 8798 1
+ 216 8610
spec 7037 8610 7631
* 1 216
+ 7183 8802
* 51 5166
* 5 5166
+ 8804 8805
= 8806 1
+ 216 8802
+ 5166 8805
= 8809 7036
= 8805 1
+ 52 8405
+ 4998 339
+ 1 339
= 8813 8814
refl 8812
law 8816
subst 8815 52 1 5060 8817
spec 5067 1 5068
subst 8811 8812 8610 8818 8819
refl 8808
law 8821
subst 8810 8802 8610 8820 8822
+ 1 8805
= 8806 8824
= 8804 1
+ 7163 5474
= 8827 1
+ 51 55
+ 51 5474
= 8830 216
refl 8829
law 8832
subst 8831 55 1 5571 8833
+ 1 5474
= 8827 8835
refl 7184
law 8837
subst 8836 7163 51 7178 8838
subst 8828 8829 216 8834 8839
spec 7185 1 7186
subst 8826 7184 216 8840 8841
refl 8803
law 8843
subst 8825 7183 216 8842 8844
subst 8807 8808 8800 8823 8845
spec 5169 216 8789
subst 8799 8803 8800 8846 8847
subst 8799 8800 8612 8801 8848
* 216 193
* 5166 6
= 8851 5167
refl 8850
law 8853
subst 8852 193 216 7654 8854
* 1 6
= 8426 8856
refl 8423
law 8858
subst 8857 193 216 7654 8859
subst 8796 8850 8797 8855 8860
subst 8796 8797 8612 8849 8861
refl 8793
law 8863
subst 8795 8423 8612 8862 8864
* 1 8426
= 8427 8866
refl 8424
law 8868
subst 8867 193 216 7654 8869
subst 8609 8793 8613 8865 8870
subst 8609 8613 8421 8792 8871
refl 8425
law 8873
subst 8608 8424 8421 8872 8874
subst 8430 8590 8431 8607 8875
subst 8430 8431 8422 8589 8876
subst 8429 8425 8422 8877 8874
+ 51 216
+ 51 8610
* 8879 8880
+ 51 5166
+ 51 8614
* 8882 8883
= 8884 1
+ 1 8619
+ 51 8886
+ 8880 8887
+ 5 8621
+ 51 8889
+ 8883 8890
= 8891 1
+ 8610 8887
+ 51 8893
+ 8614 8890
+ 51 8895
= 8896 216
= 8895 1
+ 8405 8887
+ 1 8899
+ 339 8890
+ 5 8901
= 8902 8
= 8901 1
+ 8405 8886
+ 51 8905
+ 339 8889
+ 51 8907
= 8908 216
= 8907 1
spec 8643 8619 8644
subst 8910 8637 8419 8648 8911
refl 8906
law 8913
subst 8909 8905 8419 8912 8914
spec 8479 8886 8486
subst 8904 8906 8447 8915 8916
refl 8900
law 8918
subst 8903 8899 8447 8917 8919
spec 8650 8887 8651
subst 8898 8900 8448 8920 8921
subst 8898 8448 8421 8449 8922
refl 8894
law 8924
subst 8897 8893 8421 8923 8925
+ 8883 1
+ 51 8649
= 8927 8928
spec 7038 8610 7039
spec 8929 8887 8930
subst 8892 8894 8422 8926 8931
* 51 8880
* 216 8880
+ 8933 8934
* 51 8883
* 5166 8883
+ 8936 8937
= 8938 1
+ 8880 8934
+ 8883 8937
= 8941 8927
= 8937 1
+ 1 8415
+ 8880 8944
+ 5 8432
+ 8883 8946
= 8947 1
+ 8610 8944
+ 51 8949
+ 8614 8946
+ 51 8951
= 8952 216
= 8951 1
+ 8405 8944
+ 1 8955
+ 339 8946
+ 5 8957
= 8958 8
spec 8643 8415 8644
refl 8956
law 8961
subst 8959 8955 8619 8960 8962
spec 8650 8944 8651
subst 8954 8956 8886 8963 8964
refl 8950
law 8966
subst 8953 8949 8886 8965 8967
spec 8929 8944 8930
subst 8948 8950 8887 8968 8969
* 1 8880
+ 8933 8971
* 5 8883
+ 8936 8973
= 8974 1
+ 8880 8971
+ 8883 8973
= 8977 8927
= 8973 1
+ 52 8692
+ 4998 8694
= 8981 1
+ 1 8692
+ 5 8694
= 8984 8
refl 8983
law 8986
subst 8985 8692 8415 8701 8987
+ 1 8694
= 8981 8989
refl 8980
law 8991
subst 8990 52 1 5060 8992
subst 8982 8983 8944 8988 8993
spec 5067 8610 5068
subst 8979 8980 8944 8994 8995
refl 8976
law 8997
subst 8978 8971 8944 8996 8998
+ 1 8973
= 8974 9000
= 8936 1
+ 7163 8733
+ 7163 8735
= 9004 1
+ 51 8733
+ 51 8735
= 9007 216
refl 9006
law 9009
subst 9008 8733 8610 8762 9010
= 9004 8766
refl 9003
law 9013
subst 9012 7163 51 7178 9014
subst 9005 9006 8880 9011 9015
spec 7185 8610 7186
subst 9002 9003 8880 9016 9017
refl 8972
law 9019
subst 9001 8933 8880 9018 9020
subst 8975 8976 8945 8999 9021
spec 5169 8880 8789
subst 8943 8972 8945 9022 9023
subst 8943 8945 8887 8970 9024
refl 8940
law 9026
subst 8942 8934 8887 9025 9027
+ 1 8937
= 8938 9029
refl 8935
law 9031
subst 9030 8933 8880 9018 9032
subst 8939 8940 8888 9028 9033
* 8882 1
+ 55 5167
= 9035 9036
spec 5170 216 5171
spec 9037 8880 9038
subst 8885 8935 8888 9034 9039
subst 8885 8888 8422 8932 9040
* 193 1
s 9042
* 8879 9043
* 8882 8412
= 9045 9035
= 8412 1
+ 8610 51
+ 8614 51
= 9049 1
+ 51 8405
+ 1 9051
spec 6503 8405 6505
+ 8405 51
+ 1 9054
+ 339 51
+ 5 9056
= 9057 8
= 8477 8814
spec 15 8405 1028
spec 9059 51 9060
refl 9055
law 9062
subst 9058 9054 9051 9061 9063
spec 8650 51 8651
subst 9050 9055 9052 9064 9065
subst 9050 9052 8880 9053 9066
s 8610
= 1 9049
+ 8610 0
s 9070
+ 8614 0
s 9072
= 9073 193
add0 8610
law 9075
refl 9071
law 9077
subst 9074 9070 8610 9076 9078
addS 8610 0
law 9080
subst 9050 9071 9068 9079 9081
refl 9048
law 9083
subst 9069 9048 9068 9082 9084
= 8412 193
= 8411 1
* 216 1
* 5166 5
= 9089 1
+ 55 8405
+ 5474 339
= 9092 8814
refl 9091
law 9094
subst 9093 55 1 5571 9095
spec 5169 1 8789
subst 9090 9091 8610 9096 9097
= 8411 64
refl 9042
law 9100
subst 9099 193 216 7654 9101
subst 9087 9088 8610 9098 9102
refl 9043
law 9104
subst 9086 9042 8610 9103 9105
subst 9047 9068 9048 9085 9106
subst 9047 9048 8880 9067 9107
refl 9044
law 9109
subst 9046 9043 8880 9108 9110
* 1 8412
= 8413 9112
s 193
= 8410 1
+ 216 51
+ 5166 51
= 9117 1
+ 51 7635
+ 51 7603
= 9120 216
refl 9119
law 9122
subst 9121 7635 216 7637 9123
spec 7037 51 7631
subst 9118 9119 8879 9124 9125
s 216
= 1 9117
+ 216 0
s 9129
+ 5166 0
s 9131
= 9132 193
add0 216
law 9134
refl 9130
law 9136
subst 9133 9129 216 9135 9137
addS 216 0
law 9139
subst 9118 9130 9127 9138 9140
refl 9116
law 9142
subst 9128 9116 9127 9141 9143
= 8410 193
refl 9114
law 9146
subst 9145 193 216 7654 9147
subst 9115 9127 9116 9144 9148
subst 9115 9116 8879 9126 9149
* 9114 9043
refl 9151
law 9152
subst 9113 9114 8879 9150 9153
subst 8414 9044 8881 9111 9154
subst 8414 8881 8422 9041 9155
subst 8414 8422 8425 8878 9156
subst 8408 193 5 8409 9157
mp 8401 8402 9158
intro 9159
mp 8398 1028 9160
intro 9161
gen 9162
mp 196 8391 9163
intro 9164
dne 9165
intro 9166
gen 9167
mp 347 8389 9168
intro 9169
spec 198 1 1028
= 0 1
imp 9172 89
imp 229 9173
spec 189 0 1028
spec 9174 1 9175
mp 229 9176 1028
subst 3747 1 0 1028 3871
mp 9172 9177 9178
intro 9179
mp 192 9171 9180
intro 9181
gen 9182
mp 338 9170 9183
intro 9184
imp 316 89
all 9186
= 3532 17
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 616 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
* 193 5
spec 300 9198 1028
spec 9197 17 9199
imp 624 89
all 9201
imp 9202 89
spec 9201 1 1028
imp 3539 624
* 381 1
+ 9206 5
= 9207 512
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 1692 9212
imp 9213 89
imp 9214 1701
all 9215
= 309 519
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 307 9221
imp 9222 89
= 519 318
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 307 9228
imp 9229 89
imp 9223 9230
all 9231
all 9232
spec 329 112 1028
spec 9233 17 9234
spec 9216 5 9235
spec 9205 1 9236
mp 316 9237 1028
mp 325 9204 9238
intro 9239
mp 9203 1028 9240
intro 9241
gen 9242
mp 9187 9200 9243
intro 9244
dne 9245
gen 9246
gen 9247
gen 9248
mp 336 9185 9249
intro 9250
mp 315 1028 3678
intro 9252
dne 9253
mp 307 1028 9254
mp 313 1028 1028
intro 9256
intro 9257
mp 315 1028 9258
intro 9259
dne 9260
spec 464 1 1028
= 1 3691
subst 9263 309 127 1028 3702
subst 1942 309 318 3703 9264
mp 319 9262 9265
intro 9266
mp 466 1028 9267
intro 9268
gen 9269
mp 312 9261 9270
intro 9271
dne 9272
mp 322 9255 9273
intro 9274
intro 9275
gen 9276
gen 9277
gen 9278
gen 9279
mp 330 9251 9280
intro 9281
= 289 168
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 287 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 299 9292
all 9293
+ 8392 5
= 9295 0
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 878 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
ind 299
+ 58 0
= 9307 0
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 220 9312
imp 9313 89
spec 9303 0 1028
mp 220 1028 7568
* 193 0
+ 9317 0
= 9318 0
spec 9309 0 1028
* 6 0
+ 9321 0
= 9322 1
mul0 193
law 9324
add0 9317
law 9326
subst 9323 9317 0 9325 9327
mp 9319 9320 9328
intro 9329
mp 9311 9316 9330
intro 9331
mp 9314 9315 9332
intro 9333
mp 9305 9306 9334
+ 571 5
= 9336 283
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 1300 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
mp 293 1028 1028
intro 9347
intro 9348
mp 295 1028 9349
intro 9350
dne 9351
+ 3743 5
= 9353 561
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 6747 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
= 6 283
imp 9364 89
s 168
+ 9366 1
= 9367 561
imp 9368 89
all 9369
imp 9370 89
+ 571 168
= 9372 283
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
spec 9361 6 1028
imp 7602 89
s 283
+ 9382 1
= 9383 5
imp 9384 89
all 9385
imp 9386 89
imp 9381 9387
imp 1066 9388
spec 210 6 1028
spec 9389 283 9390
mp 2903 9391 1028
mp 9365 9392 1028
mp 9371 1028 9393
+ 288 6
= 9395 168
spec 9374 1 1028
+ 568 168
= 9398 1
s 289
s 3725
= 9401 193
refl 9400
law 9403
subst 9402 289 17 1028 9404
addS 288 5
law 9406
subst 9399 9400 168 9405 9407
mp 9396 9397 9408
intro 9409
mp 9376 9394 9410
intro 9411
mp 9379 9380 9412
intro 9413
mp 9363 1028 9414
intro 9415
+ 571 0
= 9417 283
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 4512 9422
imp 9423 89
spec 9361 0 1028
spec 220 112 1028
mp 4512 1028 9426
* 283 193
+ 9428 0
= 9429 168
spec 9419 193 1028
+ 4177 0
= 9432 1
+ 288 283
= 4017 1
+ 64 1
+ 64 168
= 9436 9437
= 1 561
refl 6
law 9440
subst 785 6 283 1028 9441
refl 283
law 9443
subst 9439 283 6 9442 9444
+ 58 6
refl 9446
law 9447
subst 9438 6 283 9445 9448
subst 9435 9395 168 9408 9449
mulS 283 1
law 9451
add0 9428
law 9453
subst 9433 9428 9434 9452 9454
subst 9433 9434 168 9450 9455
mp 9430 9431 9456
intro 9457
mp 9421 9427 9458
intro 9459
mp 9424 9425 9460
intro 9461
mp 9363 1028 9462
intro 9463
mp 9365 9416 9464
intro 9465
dne 9466
mp 9363 1028 9467
intro 9468
gen 9469
mp 292 9352 9470
intro 9471
dne 9472
intro 9473
mp 295 1028 3906
intro 9475
dne 9476
mp 287 9474 9477
mp 9346 1028 9478
intro 9479
gen 9480
mp 298 1028 9481
intro 9482
dne 9483
intro 9484
gen 9485
mp 9294 9335 9486
gen 9487
mp 301 9282 9488
intro 9489
= 8 283
imp 9491 89
all 9492
imp 9493 89
imp 9494 268
imp 229 9495
all 9496
imp 9497 272
imp 9498 89
imp 9499 89
imp 229 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 280 9505
all 9506
= 8 0
imp 9508 89
all 9509
imp 9510 89
imp 9511 268
imp 229 9512
all 9513
imp 9514 200
imp 9515 89
imp 9516 89
imp 229 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
ind 280
= 59 168
imp 9524 89
all 9525
imp 9526 89
imp 9511 9527
imp 229 9528
all 9529
imp 102 89
imp 9530 9531
imp 9532 89
imp 9533 89
imp 220 9534
imp 9535 89
spec 9520 193 1028
= 216 0
imp 9538 89
all 9539
imp 9540 89
spec 181 0 1028
imp 108 229
imp 225 9543
all 9544
spec 125 51 1028
spec 9545 1 9546
spec 9544 0 9547
mp 229 9548 1028
mp 9511 9549 1028
mp 9541 9542 9550
intro 9551
dne 9552
intro 9553
intro 9554
gen 9555
mp 9530 1028 9556
mp 102 9557 3514
intro 9558
mp 9533 9316 9559
intro 9560
mp 9536 9537 9561
intro 9562
mp 9522 9523 9563
= 8 561
imp 9565 89
all 9566
imp 9567 89
imp 9568 268
imp 229 9569
all 9570
imp 635 89
imp 9571 9572
imp 9573 89
imp 9574 89
imp 229 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
* 5 168
= 216 9581
imp 9582 89
all 9583
imp 9584 89
* 17 283
= 59 9586
imp 9587 89
all 9588
imp 9589 89
imp 9494 9590
imp 229 9591
all 9592
= 113 9581
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9593 9598
imp 9599 89
imp 9600 89
imp 9585 9601
imp 9602 89
spec 9578 8856 1028
= 216 168
imp 9605 89
all 9606
imp 9607 89
spec 236 1 1028
spec 235 6 9609
mp 229 9610 1028
spec 220 5 1028
mp 9608 9611 9612
mp 9585 1028 9613
imp 785 89
= 70 112
imp 9616 89
all 9617
imp 9618 89
= 70 148
imp 9620 89
all 9621
imp 9622 89
imp 9619 9623
spec 249 1 1028
spec 248 5 9625
spec 9624 168 9626
imp 363 416
imp 229 9628
spec 9629 1 1028
mp 229 9630 1028
spec 251 17 6870
spec 209 168 4284
mp 9494 9633 1028
mp 9615 9634 1028
mp 287 9632 9635
mp 264 9631 9636
mp 268 9627 9637
mp 9590 1028 9638
intro 9639
= 64 9581
spec 9588 5 1028
= 6991 9586
subst 3747 1 168 1028 3871
* 1 283
= 288 9645
spec 66 168 1028
spec 9646 5 9647
subst 9643 168 1 9644 9648
mp 9641 9642 9649
intro 9650
mp 9590 1028 9651
intro 9652
mp 9615 9640 9653
intro 9654
dne 9655
intro 9656
intro 9657
gen 9658
mp 9593 1028 9659
= 8 9581
imp 9661 89
all 9662
imp 9663 89
spec 2689 1 2690
spec 4451 8856 9665
mp 121 9666 1028
spec 259 1 1028
spec 258 6 9668
mp 9608 9669 9612
mp 9664 9667 9670
mp 9597 9660 9671
intro 9672
mp 9600 9614 9673
intro 9674
mp 9603 9604 9675
intro 9676
intro 9677
mp 121 1028 1028
intro 9679
intro 9680
mp 273 1028 9681
intro 9682
dne 9683
mp 121 9678 9684
intro 9685
mp 271 1028 1028
intro 9687
intro 9688
mp 273 1028 9689
intro 9690
dne 9691
mp 271 9686 9692
intro 9693
mp 274 1028 1028
intro 9695
intro 9696
mp 276 1028 9697
intro 9698
dne 9699
mp 274 9694 9700
intro 9701
mp 276 1028 2860
intro 9703
dne 9704
mp 229 9702 9705
intro 9706
mp 277 9707 1028
mp 9580 1028 9708
intro 9709
gen 9710
mp 279 1028 9711
intro 9712
dne 9713
intro 9714
gen 9715
mp 9507 9564 9716
gen 9717
mp 282 9490 9718
intro 9719
+ 5001 1
= 9721 69
imp 9722 89
all 9723
imp 9724 89
= 25 5001
imp 9726 89
all 9727
imp 9728 89
= 113 5855
imp 9730 89
all 9731
imp 9732 89
+ 5855 1
= 9734 5
imp 9735 89
all 9736
imp 9737 89
imp 9738 121
imp 9733 9739
spec 4452 4998 4453
spec 9740 59 9741
= 5 4998
spec 4291 4998 4292
= 1 5001
refl 4998
law 9746
subst 9745 4998 5 5024 9747
mp 9743 9744 9748
mp 9729 9742 9749
= 9734 148
imp 9751 89
all 9752
imp 9753 89
imp 229 9754
imp 6678 9755
= 147 5866
imp 9757 89
all 9758
imp 9759 89
imp 108 9760
imp 4504 9761
all 9762
* 364 17
+ 9764 1
= 9765 148
imp 9766 89
all 9767
imp 9768 89
imp 108 9769
imp 923 9770
all 9771
all 9772
spec 157 5 1028
spec 9773 5 9774
spec 9763 51 9775
spec 9756 1 9776
mp 2895 9777 2897
mp 229 9778 1028
mp 9725 9750 9779
intro 9780
gen 9781
gen 9782
mp 260 9720 9783
intro 9784
+ 7605 1
= 9786 7603
imp 9787 89
all 9788
imp 9789 89
= 5733 18
imp 9791 89
all 9792
imp 9793 89
imp 9794 4449
all 9795
spec 166 5 1028
spec 9796 1 9797
spec 164 51 9798
= 169 7603
imp 9800 89
all 9801
imp 9802 89
= 9786 168
imp 9804 89
all 9805
imp 9806 89
+ 6018 1
= 9808 283
imp 9809 89
all 9810
imp 9811 89
= 9808 5
imp 9813 89
all 9814
imp 9815 89
imp 1066 9816
imp 9812 9817
+ 5179 1
= 9819 17
imp 9820 89
all 9821
imp 9822 89
= 9819 5
imp 9824 89
all 9825
imp 9826 89
imp 108 9827
imp 9823 9828
all 9829
spec 125 7603 1028
spec 9830 6 9831
spec 9818 7635 9832
= 7603 6
imp 7607 9816
spec 110 7603 1028
spec 9835 6 9836
subst 785 6 5166 7624 9441
subst 7607 5166 6 9838 7604
mp 9834 9837 9839
mp 9807 9833 9840
= 7 7603
imp 9842 89
all 9843
imp 9844 89
= 665 168
imp 9846 89
all 9847
imp 9848 89
imp 186 1066
imp 9849 9850
spec 1079 193 1080
spec 9851 7635 9852
mp 173 9853 1028
= 193 7635
imp 7634 186
spec 110 193 1028
spec 9856 7635 9857
subst 7638 7635 216 7637 7652
subst 7634 216 7635 9859 7654
mp 9855 9858 9860
mp 9845 9854 9861
mp 9803 9841 9862
mp 9790 9799 9863
intro 9864
gen 9865
gen 9866
mp 253 9785 9867
intro 9868
= 5512 348
imp 9870 89
all 9871
imp 9872 89
* 112 64
= 9874 69
spec 9871 64 1028
* 127 5665
= 9877 1
* 238 5
* 5866 17
= 9880 6991
refl 9879
law 9882
subst 9881 238 17 1028 9883
= 1 9880
spec 6375 1 6376
spec 5901 5 9886
subst 9885 9879 9874 9887 9883
subst 9878 9879 69 9884 9888
mp 9875 9876 9889
intro 9890
mp 9873 1028 9891
intro 9892
gen 9893
mp 241 1028 9894
intro 9895
dne 9896
intro 9897
gen 9898
gen 9899
gen 9900
mp 250 9869 9901
intro 9902
+ 7163 1
= 9904 69
imp 9905 89
all 9906
imp 9907 89
= 216 7163
imp 9909 89
all 9910
imp 9911 89
= 9904 5
imp 9913 89
all 9914
imp 9915 89
imp 9916 229
imp 9912 9917
spec 9545 7163 9546
spec 9918 59 9919
= 51 7163
= 51 1
imp 9922 229
spec 110 51 1028
spec 9923 7163 9924
= 1 7163
refl 7163
law 9927
subst 9926 7163 51 7178 9928
mp 9921 9925 9929
mp 9912 9920 9930
= 9904 148
imp 9932 89
all 9933
imp 9934 89
imp 229 9935
imp 493 9936
= 4524 5866
imp 9938 89
all 9939
imp 9940 89
imp 108 9941
imp 359 9942
all 9943
spec 4539 5 4540
spec 9944 51 9945
spec 9937 1 9946
mp 225 9947 1028
mp 229 9948 1028
mp 9908 9931 9949
intro 9950
intro 9951
gen 9952
gen 9953
mp 237 9903 9954
intro 9955
imp 97 220
spec 175 0 1028
spec 9957 1 9958
mp 97 9959 6642
gen 9960
mp 221 9956 9961
intro 9962
spec 1079 1 1080
spec 1115 5 9964
spec 1818 1 1819
mp 108 9966 1028
mp 187 9967 1028
mp 186 9965 9968
mp 204 9969 1028
mp 1053 1054 9970
intro 9971
dne 9972
intro 9973
intro 9974
gen 9975
gen 9976
mp 215 9963 9977
intro 9978
mp 192 9171 1028
= 562 112
imp 9981 89
all 9982
imp 9983 89
spec 9982 1 1028
+ 561 5
= 9986 1
= 1 133
refl 135
law 9989
subst 9988 135 17 1028 9990
subst 1841 17 135 9991 4822
= 9986 128
+ 51 2696
+ 112 193
+ 127 6
= 1 9996
= 9996 1
+ 112 216
+ 127 5166
= 10000 1
+ 51 113
+ 51 2498
= 10003 216
spec 5404 1 5405
refl 10002
law 10006
subst 10004 113 2696 10005 10007
+ 127 216
+ 51 128
= 10009 10010
spec 5416 51 5417
spec 10011 1 10012
subst 10001 10002 9994 10008 10013
= 9996 128
refl 9995
law 10016
subst 10015 193 216 7654 10017
subst 9998 9999 9994 10014 10018
subst 9997 9995 9994 10019 10017
+ 5810 1
+ 5147 5
= 10022 1
+ 5147 1
= 10024 10010
spec 7038 112 7039
spec 10025 1 10026
subst 10023 10002 9994 10008 10027
= 9986 13
refl 665
law 10030
subst 10029 283 5810 6036 10031
subst 9987 10021 9994 10028 10032
subst 9987 9994 9995 10020 10033
subst 9993 193 5 8409 10034
subst 9987 135 17 9992 10035
mp 1110 9985 10036
intro 10037
mp 9984 1028 10038
intro 10039
gen 10040
mp 196 9980 10041
intro 10042
dne 10043
mp 1113 1028 10044
intro 10045
= 112 1
= 112 113
= 1 6022
refl 7610
law 10050
subst 10049 7610 17 8026 10051
subst 10048 0 1 9178 10052
subst 10047 25 5 1028 10053
mp 37 1028 10054
intro 10055
dne 10056
mp 1113 1028 10057
intro 10058
mp 192 10046 10059
intro 10060
dne 10061
mp 1113 1028 10062
intro 10063
gen 10064
mp 107 1028 10065
intro 10066
dne 10067
intro 10068
intro 10069
gen 10070
gen 10071
mp 211 9979 10072
intro 10073
imp 186 89
= 8 168
imp 10076 89
all 10077
imp 10078 89
imp 10075 10079
all 10080
imp 206 10081
all 10082
imp 97 89
imp 10084 9511
all 10085
ind 206
mp 97 1028 6642
intro 10088
dne 10089
intro 10090
gen 10091
mp 10086 10087 10092
= 25 283
imp 10094 89
all 10095
imp 10096 89
spec 175 1 1028
spec 174 17 10098
imp 9572 363
spec 10100 1 1028
= 562 6
imp 10102 89
all 10103
imp 10104 89
imp 635 10105
spec 175 17 1028
spec 10106 1 10107
mp 121 10108 1028
subst 1076 193 5 8409 10109
mp 1113 1028 10110
intro 10111
mp 272 10101 10112
mp 264 10099 10113
subst 9568 193 5 8409 10114
mp 10097 1028 10115
intro 10116
gen 10117
mp 196 9980 10118
intro 10119
dne 10120
mp 10079 1028 10121
intro 10122
spec 97 6 1028
subst 9494 0 1 9178 10124
mp 10079 1028 10125
intro 10126
mp 192 10123 10127
intro 10128
dne 10129
intro 10130
gen 10131
intro 10132
gen 10133
mp 10083 10093 10134
mp 207 10074 10135
intro 10136
= 193 0
imp 10138 89
= 6 193
imp 10140 89
all 10141
imp 10142 89
imp 10139 10143
imp 198 10144
all 10145
= 0 0
imp 10147 89
= 0 193
imp 10149 89
all 10150
imp 10151 89
imp 10148 10152
ind 198
refl 0
law 10155
mp 10147 1028 10156
intro 10157
dne 10158
intro 10159
mp 10153 10154 10160
= 193 193
spec 10141 1 1028
refl 193
law 10164
mp 10162 10163 10165
intro 10166
intro 10167
intro 10168
gen 10169
mp 10146 10161 10170
mp 199 10137 10171
intro 10172
mp 186 9965 1028
spec 110 1 1028
spec 109 5 10175
subst 778 5 1 1028 1861
mp 3747 10176 10177
mp 204 10174 10178
mp 1053 1054 10179
intro 10180
intro 10181
gen 10182
gen 10183
mp 190 10173 10184
intro 10185
nz 1
law 10187
+ 5 193
= 10189 7608
+ 1 6
= 10191 7640
= 6 0
imp 10192 10193
+ 1 168
= 10195 13
= 168 5
imp 10196 10197
all 10198
spec 46 193 1028
spec 10199 0 10200
spec 10194 5 10201
+ 17 6
= 10203 1
= 1 7610
refl 7608
law 10206
subst 10205 7608 5 7614 10207
subst 7586 5 7608 10208 1028
+ 17 5166
= 10210 1
+ 17 216
= 10212 7596
spec 5257 51 5258
spec 10213 1 10214
subst 10211 6502 7583 7594 10215
= 10203 25
refl 10189
law 10218
subst 10217 193 216 7654 10219
subst 10204 6501 7583 10216 10220
subst 10204 7583 7 7629 10221
subst 10204 7 7608 10209 10222
mp 10190 10202 10223
mp 10138 10188 10224
mp 89 1028 10225
intro 10226
gen 10227
mp 179 1028 10228
intro 10229
dne 10230
intro 10231
gen 10232
mp 182 10186 10233
intro 10234
spec 9847 1 1028
+ 283 5
= 10237 193
= 1 135
refl 25
law 10240
subst 10239 25 5 1028 10241
subst 778 5 25 10242 1861
= 10237 1
+ 51 42
s 25
s 135
= 1 10247
= 10247 1
+ 42 51
+ 5 112
+ 10251 51
= 10252 1
+ 1 7587
spec 6503 17 6505
+ 1 7605
+ 5 6018
= 10257 8
refl 10256
law 10259
subst 10258 7605 7587 8021 10260
+ 10251 1
= 10262 5255
spec 22 17 4947
spec 10263 51 10264
subst 10253 10256 10254 10261 10265
subst 10253 10254 10245 10255 10266
s 42
= 1 10252
+ 42 0
s 10270
+ 10251 0
s 10272
= 10273 193
add0 42
law 10275
refl 10271
law 10277
subst 10274 10270 42 10276 10278
addS 42 0
law 10280
subst 10253 10271 10268 10279 10281
refl 10250
law 10283
subst 10269 10250 10268 10282 10284
= 10247 193
spec 2697 1 2698
refl 10246
law 10288
subst 10286 25 42 10287 10289
subst 10249 10268 10250 10285 10290
subst 10249 10250 10245 10267 10291
subst 10248 10246 10245 10292 10289
+ 5810 5
= 10294 1
+ 51 135
= 10296 216
refl 7596
law 10298
subst 10297 25 42 10287 10299
= 10021 10002
spec 7038 17 7039
spec 10301 1 10302
subst 10295 7596 10245 10300 10303
= 10237 13
refl 169
law 10306
subst 10305 168 7587 8036 10307
subst 10244 7595 10245 10304 10308
subst 10244 10245 10246 10293 10309
subst 10238 25 5 10243 10310
mp 170 10236 10311
intro 10312
mp 9849 1028 10313
intro 10314
gen 10315
mp 107 1028 10316
intro 10317
dne 10318
intro 10319
gen 10320
gen 10321
mp 176 10235 10322
intro 10323
spec 130 1 1028
+ 113 5
= 10326 18
= 5733 113
= 2498 112
imp 10328 10329
= 2345 8
= 2344 5
imp 10331 10332
all 10333
spec 40 113 1028
spec 10334 17 10335
spec 10330 5 10336
+ 2498 17
= 10338 1
+ 1 10251
+ 133 5
= 1 10341
= 10341 1
+ 17 127
+ 10344 5
= 10345 1
+ 5 2696
spec 32 112 5273
+ 17 2498
= 10349 25
refl 5255
law 10351
subst 10350 113 2696 10005 10352
+ 10344 1
+ 17 128
= 10354 10355
spec 4904 112 4905
spec 10356 1 10357
subst 10346 5255 10347 10353 10358
subst 10346 10347 10340 10348 10359
= 10341 13
spec 5404 5 5405
refl 159
law 10363
subst 10361 135 10251 10362 10364
subst 10343 10262 10340 10360 10365
subst 10342 159 10340 10366 10364
+ 2696 5
+ 5 127
+ 10369 17
= 10370 1
+ 1 135
+ 5 133
= 10373 8
refl 10372
law 10375
subst 10374 135 10251 10362 10376
+ 10369 1
= 10378 5425
spec 22 112 4947
spec 10379 5 10380
subst 10371 10372 10340 10377 10381
= 10338 42
refl 10326
law 10384
subst 10383 113 2696 10005 10385
subst 10339 10368 10340 10382 10386
subst 10339 10340 159 10367 10387
subst 10339 159 18 1028 10388
mp 10327 10337 10389
mp 114 10325 10390
intro 10391
mp 132 1028 10392
intro 10393
gen 10394
mp 162 1028 10395
intro 10396
dne 10397
intro 10398
gen 10399
gen 10400
gen 10401
mp 167 10324 10402
intro 10403
* 364 112
+ 10405 1
= 10406 146
imp 10407 89
all 10408
imp 10409 89
* 512 127
+ 10411 1
= 10412 10405
imp 10413 89
all 10414
imp 10415 89
+ 5641 5512
+ 10405 10417
= 10418 146
spec 10414 10417 1028
+ 5666 64
+ 10411 10421
= 10422 6159
= 1 4785
refl 475
law 10425
subst 10424 475 127 1028 10426
subst 3693 127 475 10427 3695
* 4785 5
+ 5666 10429
+ 10411 10430
* 4785 1
= 10431 10432
= 1 2498
refl 113
law 10435
subst 10434 113 17 1028 10436
subst 1841 17 113 10437 4822
= 10431 1
+ 5641 5781
+ 4828 10440
+ 64 10441
* 475 113
* 4785 2498
= 1 10444
= 10444 1
+ 5 364
* 10447 2696
+ 17 512
* 10449 10369
= 10450 1
+ 64 5641
+ 4828 5781
+ 10452 10453
+ 5665 5666
* 127 512
+ 4847 10456
+ 10455 10457
= 10458 1
+ 5641 10453
+ 64 10460
+ 5666 10457
+ 5665 10462
= 10463 5684
+ 5666 4874
+ 4847 7023
= 10465 10466
spec 8080 4828 8081
spec 10467 5781 10468
refl 10461
law 10470
subst 10464 10460 10441 10469 10471
+ 10455 1
+ 5665 7023
= 10473 10474
spec 5801 5641 5802
spec 10475 10453 10476
subst 10459 10461 10442 10472 10477
* 5 2696
* 364 2696
+ 10479 10480
* 17 10369
* 512 10369
+ 10482 10483
= 10484 1
+ 10452 10480
+ 10455 10483
= 10487 10473
= 10483 1
+ 5163 10405
+ 5485 10411
= 10491 1
+ 4828 10405
+ 4847 10411
= 10494 4874
spec 5492 112 5493
refl 10493
law 10497
subst 10495 10405 5781 10496 10498
+ 1 10411
= 10491 10500
refl 10490
law 10502
subst 10501 5163 4828 5494 10503
subst 10492 10493 10453 10499 10504
* 512 8
+ 5485 5491
= 10506 10507
* 519 8
* 519 5
+ 10510 8224
= 10509 10511
all 10512
spec 74 364 1028
spec 10513 1 10514
spec 10508 112 10515
subst 10489 10490 10453 10505 10516
refl 10486
law 10518
subst 10488 10480 10453 10517 10519
+ 1 10483
= 10484 10521
= 10482 1
+ 59 5641
+ 69 5666
= 10525 7900
refl 10524
law 10527
subst 10526 59 64 7083 10528
spec 5015 1 5016
spec 72 112 10530
subst 10523 10524 10452 10529 10531
refl 10481
law 10533
subst 10522 10479 10452 10532 10534
subst 10485 10486 10454 10520 10535
* 10449 1
+ 70 5491
= 10537 10538
* 135 1
+ 238 59
= 10540 10541
all 10542
spec 80 5 1028
spec 10543 364 10544
spec 10539 2696 10545
subst 10451 10481 10454 10536 10546
subst 10451 10454 10442 10478 10547
* 10447 113
* 10449 2498
= 10550 10537
refl 10549
law 10552
subst 10551 113 2696 10005 10553
* 1 2498
= 10444 10555
spec 5109 5 5110
refl 10443
law 10558
subst 10556 475 10447 10557 10559
subst 10446 10549 10448 10554 10560
subst 10446 10448 10442 10548 10561
subst 10445 10443 10442 10562 10559
+ 4828 5641
+ 64 10564
+ 5781 10565
+ 4847 5666
+ 5665 10567
+ 10456 10568
= 10569 1
+ 5781 10564
+ 64 10571
+ 10456 10567
+ 5665 10573
= 10574 5684
= 10573 1
+ 5781 5641
+ 4828 10577
+ 10456 5666
+ 4847 10579
= 10580 4874
+ 10456 1
+ 1 10456
= 10582 10583
spec 15 5781 1028
spec 10584 5641 10585
refl 10578
law 10587
subst 10581 10577 10440 10586 10588
+ 10456 4874
+ 4847 10582
= 10590 10591
* 364 519
+ 10593 8
+ 10593 1
+ 5 10595
= 10594 10596
all 10597
spec 34 5781 1028
spec 10598 4828 10599
spec 10592 5641 10600
subst 10576 10578 10441 10589 10601
refl 10572
law 10603
subst 10575 10571 10441 10602 10604
+ 10456 5684
+ 5665 10582
= 10606 10607
spec 10598 64 10599
spec 10608 10564 10609
subst 10570 10572 10442 10605 10610
* 475 1
+ 5641 10612
+ 5781 10613
+ 10456 10430
= 10615 10582
= 10430 1
+ 64 4828
+ 5641 10618
+ 5665 4847
+ 5666 10620
= 10621 1
+ 5641 4828
+ 64 10623
+ 5666 4847
+ 5665 10625
= 10626 5684
spec 7901 4828 7902
refl 10624
law 10629
subst 10627 10623 10564 10628 10630
+ 5666 5684
= 10632 10474
spec 8080 64 8081
spec 10633 4828 10634
subst 10622 10624 10565 10631 10635
= 10430 7023
= 10429 1
* 10447 1
* 10449 5
= 10640 1
+ 59 5163
+ 69 5485
= 10643 1
+ 64 5163
+ 5665 5485
= 10646 5684
refl 10645
law 10648
subst 10647 5163 4828 5494 10649
= 10643 5498
refl 10642
law 10652
subst 10651 59 64 7083 10653
subst 10644 10645 10618 10650 10654
spec 10539 1 10545
subst 10641 10642 10618 10655 10656
= 10429 64
refl 10612
law 10659
subst 10658 475 10447 10557 10660
subst 10638 10639 10618 10657 10661
refl 10613
law 10663
subst 10637 10612 10618 10662 10664
subst 10617 10619 10565 10636 10665
refl 10614
law 10667
subst 10616 10613 10565 10666 10668
+ 1 10430
= 10431 10670
+ 10405 10613
refl 10672
law 10673
subst 10671 10405 5781 10496 10674
subst 10439 10614 10566 10669 10675
subst 10439 10566 10442 10611 10676
subst 10439 10442 10443 10563 10677
subst 10433 113 17 10438 10678
subst 10423 475 127 10428 10679
mp 10419 10420 10680
intro 10681
mp 10416 1028 10682
intro 10683
gen 10684
mp 116 1028 10685
intro 10686
dne 10687
mp 10410 1028 10688
intro 10689
gen 10690
mp 131 1028 10691
intro 10692
dne 10693
intro 10694
intro 10695
gen 10696
gen 10697
gen 10698
gen 10699
mp 158 10404 10700
intro 10701
+ 364 112
+ 10703 1
= 10704 133
imp 10705 89
all 10706
imp 10707 89
+ 512 127
+ 10709 1
= 10710 10703
imp 10711 89
all 10712
imp 10713 89
+ 10703 8
= 10715 133
spec 10712 8 1028
+ 10709 18
= 10718 2696
+ 4785 1
= 10718 10720
= 10718 1
+ 112 364
+ 5 10723
+ 1 10724
+ 475 113
+ 4785 2498
= 1 10727
= 10727 1
+ 10447 2696
+ 10449 10369
= 10731 1
+ 1 10723
+ 5 10733
spec 32 10723 5273
+ 364 2696
+ 5 10736
+ 512 10369
+ 17 10738
= 10739 25
= 10738 1
+ 1 10703
+ 5 10709
= 10743 8
spec 5109 112 5110
refl 10742
law 10746
subst 10744 10703 10723 10745 10747
+ 512 8
+ 5 780
= 10749 10750
+ 519 8
+ 5 764
= 10752 10753
all 10754
spec 34 364 1028
spec 10755 1 10756
spec 10751 112 10757
subst 10741 10742 10733 10748 10758
refl 10737
law 10760
subst 10740 10736 10733 10759 10761
+ 10449 1
+ 17 780
= 10763 10764
spec 4904 364 4905
spec 10765 2696 10766
subst 10732 10737 10734 10762 10767
subst 10732 10734 10725 10735 10768
+ 10447 113
+ 10449 2498
= 10771 10763
refl 10770
law 10773
subst 10772 113 2696 10005 10774
+ 1 2498
= 10727 10776
refl 10726
law 10778
subst 10777 475 10447 10557 10779
subst 10729 10770 10730 10775 10780
subst 10729 10730 10725 10769 10781
subst 10728 10726 10725 10782 10779
+ 10723 13
+ 127 512
+ 10785 4956
= 10786 1
+ 1 10447
+ 112 10788
+ 5 10449
+ 127 10790
= 10791 1
+ 112 10447
+ 1 10793
+ 127 10449
+ 5 10795
= 10796 8
+ 127 25
= 10798 10355
spec 5416 5 5417
spec 10799 364 10800
refl 10794
law 10802
subst 10797 10793 10724 10801 10803
spec 5426 10447 5427
subst 10792 10794 10725 10804 10805
+ 364 13
+ 112 10807
+ 512 4956
+ 127 10809
= 10810 128
= 10809 1
+ 1 475
+ 5 4785
= 10814 8
refl 10813
law 10816
subst 10815 475 10447 10557 10817
spec 10751 5 10757
subst 10812 10813 10788 10818 10819
refl 10808
law 10821
subst 10811 10807 10788 10820 10822
+ 10785 1
+ 127 780
= 10824 10825
+ 475 1
= 10827 5413
all 10828
spec 23 112 1028
spec 10829 364 10830
spec 10826 13 10831
subst 10787 10808 10789 10823 10832
subst 10787 10789 10725 10806 10833
+ 10723 8
+ 10785 18
= 10836 10824
refl 10835
law 10838
subst 10837 8 13 5215 10839
+ 1 18
= 10718 10841
refl 10715
law 10843
subst 10842 10703 10723 10745 10844
subst 10722 10835 10784 10840 10845
subst 10722 10784 10725 10834 10846
subst 10722 10725 10726 10783 10847
subst 10721 113 17 10438 10848
subst 10719 475 127 10428 10849
mp 10716 10717 10850
intro 10851
mp 10714 1028 10852
intro 10853
gen 10854
mp 116 1028 10855
intro 10856
dne 10857
mp 10708 1028 10858
intro 10859
gen 10860
mp 131 1028 10861
intro 10862
dne 10863
intro 10864
intro 10865
gen 10866
gen 10867
gen 10868
gen 10869
mp 145 10702 10870
intro 10871
= 5424 17
spec 921 8 1028
+ 364 18
= 10875 1
= 10875 13
= 1 2344
subst 10878 2498 112 1028 2505
refl 112
law 10880
subst 6825 112 2498 10879 10881
+ 1 10369
+ 2344 5
= 1 10884
= 10884 1
+ 2693 5
= 10887 1
+ 5 3727
spec 32 127 5273
+ 17 475
= 10891 25
spec 5180 1 5181
refl 5425
law 10894
subst 10892 128 3727 10893 10895
+ 2693 1
+ 17 919
= 10897 10898
spec 4904 127 4905
spec 10899 1 10900
subst 10888 5425 10889 10896 10901
subst 10888 10889 10883 10890 10902
= 10884 13
spec 5180 5 5181
refl 5733
law 10906
subst 10904 2498 10369 10905 10907
subst 10886 10378 10883 10903 10908
subst 10885 5733 10883 10909 10907
+ 127 13
+ 364 4956
= 10912 1
+ 5 2344
= 10914 8
refl 10776
law 10916
subst 10915 2498 10369 10905 10917
all 10751
spec 34 127 1028
spec 10919 1 10920
spec 5415 5 10921
subst 10913 10776 10883 10918 10922
= 10875 919
refl 5424
law 10925
subst 10924 8 13 5215 10926
subst 10876 10911 10883 10923 10927
subst 10876 10883 5733 10910 10928
subst 10877 2498 112 10882 10929
subst 10876 113 17 10438 10930
mp 10873 10874 10931
intro 10932
mp 923 1028 10933
intro 10934
gen 10935
mp 116 1028 10936
intro 10937
dne 10938
mp 4449 1028 10939
intro 10940
gen 10941
mp 116 1028 10942
intro 10943
dne 10944
intro 10945
intro 10946
gen 10947
gen 10948
gen 10949
mp 126 10872 10950
intro 10951
= 7608 1
spec 106 0 1028
= 7610 1
subst 10955 5 1 1028 7614
mp 10953 10954 10956
intro 10957
intro 10958
gen 10959
gen 10960
mp 111 10952 10961
intro 10962
= 7635 193
spec 100 51 1028
= 1 6
subst 10966 193 216 7654 10165
subst 7639 216 193 10967 7637
mp 10964 10965 10968
intro 10969
gen 10970
mp 103 10963 10971
intro 10972
spec 95 1 1028
spec 3 1 1028
mp 3 10974 10975
intro 10976
gen 10977
mp 98 10973 10978
intro 10979
= 7640 1
spec 90 0 1028
mp 10981 10982 7644
intro 10983
gen 10984
mp 93 10980 10985
intro 10986
* 69 193
* 5 193
* 17 10989
= 10988 10990
imp 84 10991
all 10992
* 59 0
* 1 0
* 5 10995
= 10994 10996
ind 84
* 69 0
= 10999 1
* 5 0
* 17 0
= 11002 70
= 1 11001
mul0 1
law 11005
refl 10995
law 11007
subst 11004 10995 0 11006 11008
refl 11001
law 11010
subst 11003 0 10995 11009 11011
= 1 11002
mul0 5
law 11014
subst 11013 11001 0 11015 11011
subst 9172 11001 10996 11012 11016
mul0 59
law 11018
subst 11000 0 10996 11017 11019
mp 10997 10998 11020
* 348 6
= 11022 1
+ 82 69
* 348 5
+ 11025 348
= 11026 1
+ 83 69
+ 8331 348
= 11029 1
+ 59 5
* 17 11031
+ 69 17
* 112 11033
= 11034 238
* 17 6
= 1 11036
mulS 5 1
law 11038
refl 10989
law 11040
subst 11037 10989 11031 11039 11041
refl 11032
law 11043
subst 11035 11031 10989 11042 11044
= 1 11034
+ 69 1
* 112 11047
+ 8331 238
= 11048 11049
spec 5869 59 5870
spec 11050 5 11051
subst 11046 11032 11028 11052 11044
subst 11030 11032 10990 11045 11053
= 11026 7388
refl 11024
law 11056
subst 11055 82 83 1028 11057
subst 11027 11028 10990 11054 11058
mulS 69 1
law 11060
subst 11023 11024 10990 11059 11061
intro 11062
gen 11063
mp 10993 11021 11064
gen 11065
gen 11066
mp 87 10987 11067
intro 11068
+ 112 17
* 11070 5
= 11071 1
* 1 18
* 5 11070
= 11074 1
+ 6991 64
+ 5641 5665
= 11077 1
+ 70 64
+ 148 5665
+ 148 1
= 11080 11081
spec 66 1 1028
spec 65 5 11083
refl 11079
law 11085
subst 11082 64 59 11084 11086
+ 1 5665
= 11077 11088
spec 65 17 11083
refl 11076
law 11091
subst 11089 6991 70 11090 11092
subst 11078 11079 77 11087 11093
* 5 113
+ 5641 59
= 11095 11096
spec 73 17 5052
spec 11097 5 11098
subst 11075 11076 77 11094 11099
* 11070 1
* 1 11070
= 11101 11102
spec 66 18 1028
spec 11103 1 11104
subst 11072 11073 77 11100 11105
gen 11106
gen 11107
gen 11108
mp 81 11069 11109
intro 11110
* 17 10189
* 17 193
+ 69 11113
= 11112 11114
imp 72 11115
all 11116
* 5 7640
+ 59 11001
= 11118 11119
ind 72
* 17 7608
= 11122 1
= 69 1
+ 59 0
+ 69 0
= 11126 11047
refl 11125
law 11128
subst 11127 0 11001 11016 11129
= 1 11126
add0 59
law 11132
subst 11131 11125 59 11133 11129
subst 11124 11125 11119 11130 11134
= 11122 70
refl 11118
law 11137
subst 11136 7640 1 7644 11138
subst 11123 59 11119 11135 11139
mp 11120 11121 11140
* 112 10203
= 11142 1
* 17 9
s 18
* 112 11145
= 11146 1
+ 68 17
* 112 18
+ 11149 112
= 11150 1
+ 71 17
+ 348 148
+ 11153 112
= 11154 1
+ 70 17
+ 69 11156
+ 148 112
+ 348 11158
+ 348 1
= 11159 11160
* 112 6
= 1 11162
mulS 17 1
law 11164
refl 11113
law 11166
subst 11163 11113 11156 11165 11167
refl 11157
law 11169
subst 11161 11156 11113 11168 11170
+ 11153 1
+ 348 11081
= 11172 11173
+ 5636 5
+ 11175 1
+ 5636 8
= 11176 11177
all 11178
spec 23 69 1028
spec 11179 70 11180
spec 11174 17 11181
subst 11155 11157 11114 11171 11182
= 11150 2696
refl 11148
law 11185
subst 11184 68 71 1028 11186
subst 11151 11152 11114 11183 11187
mulS 17 8
law 11189
subst 11147 11148 11114 11188 11190
= 11142 238
addS 5 1
law 11193
refl 11112
law 11195
subst 11192 10189 9 11194 11196
subst 11143 11144 11114 11191 11197
intro 11198
gen 11199
mp 11117 11141 11200
gen 11201
gen 11202
mp 75 11111 11203
intro 11204
= 10989 9198
imp 65 11206
all 11207
= 10995 48
ind 65
= 11001 1
* 0 5
= 1 11212
spec 49 1 1028
refl 48
law 11215
subst 11213 48 0 11214 11216
subst 11211 0 48 11217 11006
mp 11209 11210 11218
= 11036 1
= 11033 1
+ 64 5
* 6 17
= 1 11223
spec 62 1 1028
spec 61 5 11225
refl 9198
law 11227
subst 11224 9198 11222 11226 11228
= 11033 42
refl 11031
law 11231
subst 11230 59 64 1028 11232
subst 11221 11222 9198 11229 11233
subst 11220 11031 9198 11234 11039
intro 11235
gen 11236
mp 11208 11219 11237
gen 11238
mp 67 11205 11239
intro 11240
* 6 193
+ 10989 193
= 11242 11243
imp 61 11244
all 11245
+ 10995 0
= 9317 11247
ind 61
= 9321 1
+ 11001 0
= 1 11251
add0 10995
law 11253
refl 11247
law 11255
subst 11252 11247 10995 11254 11256
subst 9172 10995 11247 11257 11009
subst 11250 0 11247 11258 9325
mp 11248 11249 11259
* 168 6
= 11261 1
+ 7865 168
= 11263 1
+ 60 6
+ 69 5
+ 11266 168
= 11267 1
+ 60 5
s 11269
+ 11266 17
s 11271
= 11272 1
+ 11031 1
s 11274
+ 11033 5
s 11276
= 11277 1
+ 11031 193
+ 11033 6
= 11280 10191
refl 11279
law 11282
subst 11281 11031 10989 11042 11283
= 1 11280
addS 11031 1
law 11286
subst 11285 11279 11275 11287 11283
subst 11278 11279 11243 11284 11288
= 11272 193
+ 11266 1
+ 11047 5
= 11291 11292
+ 445 1
+ 11160 5
= 11294 11295
all 11296
spec 29 59 1028
spec 11297 1 11298
spec 11293 5 11299
refl 11270
law 11301
subst 11290 11269 11274 11300 11302
subst 11273 11275 11243 11289 11303
addS 60 5
law 11305
subst 11268 11270 11243 11304 11306
= 11263 10195
subst 11308 58 60 1028 9448
subst 11264 11265 11243 11307 11309
mulS 6 1
law 11311
subst 11262 9446 11243 11310 11312
intro 11313
gen 11314
mp 11246 11260 11315
gen 11316
mp 63 11241 11317
intro 11318
* 51 193
= 11320 193
imp 56 11321
all 11322
* 51 0
= 11324 0
ind 56
mul0 51
law 11327
mp 11325 11326 11328
* 51 6
= 11330 1
+ 55 51
+ 5474 51
= 11333 1
+ 55 0
s 11335
+ 5474 0
s 11337
= 11338 1
s 55
s 5474
= 11341 193
refl 11340
law 11343
subst 11342 55 1 1028 11344
= 11338 193
add0 55
law 11347
refl 11336
law 11349
subst 11346 11335 55 11348 11350
subst 11339 11340 193 11345 11351
addS 55 0
law 11353
subst 11334 11336 193 11352 11354
mulS 51 1
law 11356
subst 11331 11332 193 11355 11357
intro 11358
gen 11359
mp 11323 11329 11360
mp 57 11319 11361
intro 11362
= 4998 1
+ 10995 1
+ 11001 5
= 11366 1
= 11366 13
refl 11365
law 11369
subst 11368 10995 0 11006 11370
subst 11367 2 1 10975 11371
mulS 1 0
law 11373
subst 11364 11365 1 11372 11374
gen 11375
mp 54 11363 11376
intro 11377
* 0 193
= 11379 0
imp 49 11380
all 11381
* 0 0
= 11383 0
ind 49
mul0 0
law 11386
mp 11384 11385 11387
* 0 6
= 11389 1
+ 48 0
+ 11212 0
= 11392 1
add0 48
law 11394
subst 11393 48 0 1028 11395
mulS 0 1
law 11397
subst 11390 11391 0 11396 11398
intro 11399
gen 11400
mp 11382 11388 11401
mp 50 11378 11402
intro 11403
= 113 25
imp 11405 3724
= 128 8
= 127 5
imp 11407 11408
all 11409
spec 40 17 1028
spec 11410 5 11411
spec 11406 1 11412
= 135 1
= 10251 1
spec 14 5 7636
subst 11415 13 8 11416 1028
subst 11414 42 8 11417 10287
mp 36 11413 11418
intro 11419
gen 11420
gen 11421
gen 11422
mp 47 11404 11423
intro 11424
+ 17 193
= 11426 10189
imp 11427 37
imp 38 11428
all 11429
= 7608 7640
imp 11431 104
ind 38
subst 10955 7640 1 7644 1028
subst 1815 7608 1 11434 10208
intro 11435
mp 11432 11433 11436
= 10246 9
inj 25 8
law 11439
+ 112 6
= 11441 1
subst 11442 10189 9 11194 1028
= 1 11441
addS 17 1
law 11445
refl 11426
law 11447
subst 11444 11426 10246 11446 11448
subst 10249 11426 9 11443 11449
mp 11438 11440 11450
mp 36 1028 11451
intro 11452
intro 11453
gen 11454
mp 11430 11437 11455
gen 11456
gen 11457
mp 41 11425 11458
intro 11459
+ 112 18
= 11461 1
+ 11070 5
= 11463 1
+ 4956 1
+ 17 112
+ 11466 1
= 11467 5711
spec 4904 17 4905
spec 11468 1 11469
= 11463 13
spec 2697 5 2698
refl 19
law 11473
subst 11471 18 4956 11472 11474
subst 11464 11465 31 11470 11475
= 1 11463
+ 11070 1
= 11478 5710
spec 5735 5 5736
spec 11479 1 11480
subst 11477 19 20 11481 11474
subst 11462 19 31 11476 11482
gen 11483
gen 11484
gen 11485
mp 35 11460 11486
intro 11487
+ 17 13
+ 135 17
= 1 11490
spec 5735 1 5736
spec 4903 5 11492
refl 26
law 11494
subst 11491 26 11489 11493 11495
= 11461 113
refl 20
law 11498
subst 11497 8 13 5215 11499
subst 11462 11489 26 11496 11500
subst 11464 20 26 11501 11481
gen 11502
gen 11503
gen 11504
mp 30 11488 11505
intro 11506
+ 18 193
+ 17 10189
= 11508 11509
imp 21 11510
all 11511
+ 8 0
+ 5 7640
= 11513 11514
ind 21
+ 18 0
= 11517 1
= 18 25
= 1 7608
refl 7640
law 11521
subst 11520 7640 1 7644 11522
refl 8
law 11524
subst 11519 1 7640 11523 11525
add0 8
law 11527
subst 11518 8 11514 11526 11528
mp 11515 11516 11529
+ 11070 6
= 11531 1
s 19
s 11463
= 11534 1
s 20
s 11461
= 11537 1
+ 17 9
+ 112 11145
= 11540 113
= 1 10203
subst 11542 10189 9 11194 10219
refl 11539
law 11544
subst 11541 9 10189 11543 11545
= 1 11540
addS 17 8
law 11548
subst 11547 11539 11536 11549 11545
subst 11538 11539 11509 11546 11550
= 11534 193
refl 11533
law 11553
subst 11552 19 20 1028 11554
subst 11535 11536 11509 11551 11555
addS 18 1
law 11557
subst 11532 11533 11509 11556 11558
intro 11559
gen 11560
mp 11512 11530 11561
gen 11562
gen 11563
mp 24 11507 11564
intro 11565
= 10189 7578
imp 14 11567
all 11568
= 7640 2
ind 14
+ 0 5
= 1 11572
refl 2
law 11574
subst 11573 2 1 10975 11575
subst 10953 1 2 11576 7644
mp 11570 11571 11577
= 11145 1
s 13
= 1 7581
spec 11 1 1028
spec 10 5 11582
subst 11581 7578 11580 11583 7656
= 11145 193
refl 9
law 11586
subst 11585 8 13 1028 11587
subst 11579 11580 7578 11584 11588
subst 10204 9 7578 11589 11194
intro 11590
gen 11591
mp 11569 11578 11592
gen 11593
mp 16 11566 11594
intro 11595
+ 6 193
s 10189
= 11597 11598
imp 10 11599
all 11600
+ 193 0
= 11602 7641
ind 10
+ 6 0
= 11605 1
subst 10140 1 7640 11523 10165
add0 193
law 11608
subst 11606 193 7641 11607 11609
mp 11603 11604 11610
+ 168 6
= 11612 1
s 7
s 7584
= 11615 1
s 9
s 11145
= 11618 193
refl 11617
law 11620
subst 11619 9 10189 11543 11621
= 11615 193
refl 11614
law 11624
subst 11623 7 9 1028 11625
subst 11616 11617 11598 11622 11626
addS 6 1
law 11628
subst 11613 11614 11598 11627 11629
intro 11630
gen 11631
mp 11601 11611 11632
gen 11633
mp 12 11596 11634
intro 11635
+ 0 193
= 11637 193
imp 3 11638
all 11639
+ 0 0
= 11641 0
ind 3
add0 0
law 11644
mp 11642 11643 11645
+ 0 6
= 11647 1
s 2
s 11572
= 11650 193
refl 11649
law 11652
subst 11651 2 1 1028 11653
addS 0 1
law 11655
subst 11648 11649 193 11654 11656
intro 11657
gen 11658
mp 11640 11646 11659
mp 4 11636 11660"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n2) → False)) → False) → (n7 = n5)) → ((((∀ n9 : Nat, (((n2 + n9) = n5) → False)) → False) → (n7 = (Nat.succ n5))) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n3) → False)) → False) → (n8 = n6)) → ((((∀ n9 : Nat, (((n3 + n9) = n6) → False)) → False) → (n8 = (Nat.succ n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n2 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n3) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n3 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n5) + n9) = n2)) → (n7 = n5)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n5)) → (n7 = (Nat.succ n5)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = n3)) → (n8 = n6)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n6)) → (n8 = (Nat.succ n6))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n2 + n11) = n7)) → (n9 = (Nat.succ n7)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n3)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n3 + n11) = n8)) → (n10 = (Nat.succ n8)))))))))))))))))))) :=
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
