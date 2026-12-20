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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
+ 10 2
= 11 1
imp 12 6
all 13
imp 14 6
v n2
= 16 0
imp 15 17
v n3
= 19 0
imp 20 17
s 1
+ 22 2
= 23 10
imp 24 6
all 25
imp 26 6
v n1
* 1 28
s 29
= 23 30
imp 31 6
all 32
imp 33 6
* 2 30
+ 35 1
= 16 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 34 41
imp 42 6
s 16
+ 44 2
v n8
= 45 46
imp 47 6
all 48
imp 49 6
s 28
+ 51 2
* 44 19
s 53
= 52 54
imp 55 6
all 56
imp 57 6
* 2 54
+ 59 28
= 4 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 58 65
imp 66 6
v n10
* 28 68
s 69
+ 70 2
s 44
* 72 19
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 2 74
+ 79 69
= 4 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 67 87
imp 50 88
all 89
all 90
s 19
+ 92 2
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 19
= 16 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 91 111
imp 112 6
imp 113 6
imp 43 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
+ 28 2
= 123 10
imp 124 6
all 125
imp 126 6
s 10
+ 128 2
* 28 94
= 129 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 127 135
imp 136 6
imp 137 6
imp 122 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 9 143
imp 27 144
imp 145 6
imp 21 146
imp 147 6
imp 148 6
imp 18 149
imp 150 6
+ 16 2
= 152 19
imp 153 6
all 154
imp 155 6
= 45 94
imp 157 6
all 158
imp 159 6
v n9
* 28 161
s 162
+ 163 2
= 164 74
imp 165 6
all 166
imp 167 6
+ 79 162
= 4 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 168 174
imp 175 6
imp 67 176
imp 160 177
all 178
all 179
s 4
* 181 28
s 182
= 93 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 19
= 16 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
imp 196 6
imp 180 197
imp 198 6
imp 199 6
imp 43 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
= 123 4
imp 209 6
all 210
imp 211 6
imp 208 212
imp 156 213
imp 151 214
imp 9 215
all 216
all 217
all 218
all 219
all 220"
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
s 51
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
= 113 51
imp 227 89
all 228
imp 229 89
imp 230 191
= 5 0
imp 232 191
* 51 5
s 234
= 217 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
v n6
= 169 249
imp 250 89
all 251
imp 252 89
* 168 112
s 254
= 7 255
imp 256 89
all 257
imp 258 89
* 1 255
+ 260 5
= 127 261
imp 262 89
all 263
imp 264 89
imp 265 89
imp 259 266
imp 267 89
v n8
* 5 269
s 270
+ 271 1
s 168
* 273 112
s 274
= 272 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 270
= 127 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 268 288
imp 253 289
all 290
all 291
s 112
+ 293 1
s 127
* 295 5
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 112
= 17 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
imp 292 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
= 8 112
imp 323 89
all 324
imp 325 89
* 5 127
= 294 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 326 332
imp 333 89
imp 334 89
imp 322 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 226 340
imp 221 341
imp 342 89
imp 233 343
imp 344 89
imp 345 89
imp 231 346
imp 347 89
imp 348 340
imp 226 349
imp 221 350
all 351
all 352
all 353
= 222 5
imp 355 89
all 356
imp 357 89
= 25 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
= 70 5
imp 366 89
all 367
imp 368 89
imp 192 108
imp 369 370
all 371
all 372
= 169 0
imp 374 89
all 375
imp 376 89
v n5
* 5 378
s 379
+ 380 1
= 381 275
imp 382 89
all 383
imp 384 89
+ 280 379
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 268 393
imp 377 394
all 395
all 396
imp 248 89
imp 397 398
imp 399 89
imp 400 89
imp 248 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 222 6
imp 411 89
all 412
imp 413 89
all 414
= 222 69
imp 416 89
all 417
imp 418 89
imp 358 419
imp 226 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 59 17
imp 440 89
all 441
imp 442 89
imp 326 443
imp 358 444
all 445
imp 121 89
imp 446 447
imp 448 89
imp 449 89
imp 358 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
= 7 293
imp 458 89
all 459
imp 460 89
* 293 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 255 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 259 482
imp 483 89
imp 484 268
all 485
all 486
all 487
all 488
imp 268 89
all 490
imp 491 89
all 492
all 493
all 494
imp 358 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 358 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 222 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
= 59 378
imp 523 89
all 524
imp 525 89
imp 522 526
imp 358 527
all 528
= 25 112
imp 530 89
all 531
imp 532 89
= 7 17
imp 534 89
all 535
imp 536 89
* 168 378
s 538
* 539 5
* 293 378
s 541
* 542 1
s 543
= 540 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 537 551
imp 533 552
imp 529 553
imp 518 554
all 555
all 556
all 557
all 558
s 70
* 5 560
+ 561 1
* 17 562
s 563
s 69
* 565 560
= 564 566
all 567
all 568
all 569
= 59 112
imp 571 89
all 572
imp 573 89
imp 204 574
imp 358 575
all 576
= 7 112
imp 578 89
all 579
imp 580 89
* 6 127
s 582
* 583 1
* 293 127
s 585
* 586 17
s 587
= 584 588
imp 589 89
all 590
imp 591 89
imp 581 592
all 593
imp 594 89
all 595
imp 596 89
imp 577 597
imp 226 598
all 599
all 600
s 462
+ 507 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 293
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
= 169 586
imp 615 89
all 616
imp 617 89
* 1 586
+ 619 17
= 378 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
* 586 1
= 628 5
imp 629 89
all 630
imp 631 89
+ 378 5
= 633 620
imp 634 89
all 635
imp 636 89
imp 637 89
imp 618 638
imp 639 89
imp 632 640
imp 627 641
all 642
all 643
all 644
all 645
all 646
= 222 112
imp 648 89
all 649
imp 650 89
= 59 127
imp 652 89
all 653
imp 654 89
imp 326 655
imp 358 656
all 657
= 5 620
imp 659 89
all 660
imp 661 89
imp 662 89
imp 618 663
imp 664 89
= 169 378
imp 666 89
all 667
imp 668 89
* 168 249
s 670
= 7 671
imp 672 89
all 673
imp 674 89
v n7
* 1 671
+ 677 5
= 676 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
= 112 678
imp 686 89
all 687
imp 688 89
imp 689 89
imp 675 690
imp 691 89
imp 685 692
imp 669 693
all 694
all 695
imp 696 89
imp 665 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 326 702
imp 658 703
imp 651 704
all 705
all 706
all 707
all 708
imp 268 522
all 710
all 711
all 712
all 713
imp 200 537
all 715
all 716
+ 295 1
s 378
= 718 719
imp 720 89
all 721
imp 722 89
+ 296 112
= 724 378
* 295 1
+ 726 17
= 727 378
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 293
imp 738 89
all 739
imp 740 89
+ 462 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 463 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 461 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 268 484
all 763
all 764
all 765
all 766
= 7 586
imp 768 89
all 769
imp 770 89
+ 619 5
= 378 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 627 780
all 781
all 782
all 783
all 784
all 785
= 128 5
imp 787 89
all 788
imp 789 89
* 168 127
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 112 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 685 805
imp 669 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 446 813
imp 358 814
all 815
all 816
all 817
all 818
* 168 676
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 269 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 268
imp 253 835
all 836
all 837
imp 838 89
imp 310 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
all 849
all 850
* 168 269
s 852
= 7 853
imp 854 89
all 855
imp 856 89
v n9
* 1 853
+ 859 5
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 857 865
imp 866 89
imp 867 685
imp 669 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 378 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 685
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 676
s 893
+ 894 1
= 895 275
imp 896 89
all 897
imp 898 89
+ 280 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 268 907
imp 253 908
all 909
all 910
imp 911 311
imp 912 89
imp 913 89
imp 248 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 249
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 378
s 931
+ 932 1
s 295
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 248 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
all 964
imp 922 89
all 966
imp 967 89
all 968
all 969
* 5 249
s 971
+ 972 1
= 973 275
imp 974 89
all 975
imp 976 89
+ 280 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 268 985
imp 377 986
all 987
all 988
= 294 235
imp 990 89
all 991
imp 992 89
+ 240 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 248 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 294 936
imp 1018 89
all 1019
imp 1020 89
+ 941 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 930 1030
imp 1031 89
imp 1032 89
imp 248 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 676
imp 1042 89
all 1043
imp 1044 89
imp 1045 289
all 1046
all 1047
* 719 5
s 1049
= 294 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 718 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 248 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 858
s 1118
+ 1119 1
= 1120 275
imp 1121 89
all 1122
imp 1123 89
+ 280 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 268 1132
imp 253 1133
all 1134
all 1135
imp 1136 311
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 269 249
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 378 112
s 1156
+ 1157 1
+ 249 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 248 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 922 1190
all 1191
all 1192
all 1193
= 169 269
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 923 5
s 1202
= 718 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 248 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 248 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 369
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 358
all 1251
all 1252
imp 358 1253
all 1254
= 222 378
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 378
imp 1269 89
all 1270
imp 1271 89
+ 378 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 275
imp 1286 89
all 1287
imp 1288 89
+ 280 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 268 1297
imp 1198 1298
all 1299
all 1300
= 294 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 248 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 378
imp 1326 89
all 1327
imp 1328 89
+ 719 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 518 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 522
imp 533 1352
imp 1351 1353
imp 518 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 348 191
imp 230 1368
all 1369
all 1370
all 1371
imp 1277 89
hyp
= 217 249
imp 1375 89
all 1376
imp 1377 89
+ 249 1
= 1379 51
imp 1380 89
all 1381
imp 1382 89
imp 1383 1280
= 127 0
imp 1385 1280
= 169 858
imp 1387 89
all 1388
imp 1389 89
v n11
* 5 1391
s 1392
+ 1393 1
= 1394 275
imp 1395 89
all 1396
imp 1397 89
+ 280 1392
= 127 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 268 1406
imp 1390 1407
all 1408
all 1409
s 676
* 1411 5
s 1412
= 294 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 112
= 17 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 89
imp 1410 1427
imp 1428 89
imp 1429 89
imp 248 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
= 8 249
imp 1439 89
all 1440
imp 1441 89
+ 923 1
= 1443 893
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 1438 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1259 1456
imp 1378 1457
imp 1458 89
imp 1386 1459
imp 1460 89
imp 1461 89
imp 1384 1462
imp 1463 89
= 113 127
imp 1465 89
all 1466
imp 1467 89
imp 1045 1298
all 1469
all 1470
imp 1471 1064
imp 1472 89
imp 1473 89
imp 248 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 1329
imp 1468 1483
imp 1464 1484
imp 1259 1485
imp 1378 1486
= 217 676
imp 1488 89
all 1489
imp 1490 89
= 222 249
imp 1492 89
all 1493
imp 1494 89
+ 676 1
= 1496 51
imp 1497 89
all 1498
imp 1499 89
imp 1500 1385
= 378 0
imp 1502 1385
= 169 1282
imp 1504 89
all 1505
imp 1506 89
v n12
* 5 1508
s 1509
+ 1510 1
= 1511 275
imp 1512 89
all 1513
imp 1514 89
+ 280 1509
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 268 1523
imp 1507 1524
all 1525
all 1526
s 269
* 1528 5
s 1529
= 294 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 112
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1527 1544
imp 1545 89
imp 1546 89
imp 248 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 8 676
imp 1556 89
all 1557
imp 1558 89
+ 1411 1
= 1560 270
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1559 1565
imp 1566 89
imp 1567 89
imp 1555 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1495 1573
imp 1491 1574
imp 1575 89
imp 1503 1576
imp 1577 89
imp 1578 89
imp 1501 1579
imp 1580 89
= 25 378
imp 1582 89
all 1583
imp 1584 89
imp 253 1407
all 1586
all 1587
imp 1588 311
imp 1589 89
imp 1590 89
imp 248 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 1442
imp 1585 1600
imp 1581 1601
imp 1495 1602
imp 1491 1603
all 1604
= 217 269
imp 1606 89
all 1607
imp 1608 89
= 222 676
imp 1610 89
all 1611
imp 1612 89
+ 269 1
= 1614 51
imp 1615 89
all 1616
imp 1617 89
imp 1618 1278
= 249 0
imp 1620 1278
v n13
* 5 1622
s 1623
+ 1624 1
= 1625 275
imp 1626 89
all 1627
imp 1628 89
+ 280 1623
= 127 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 268 1637
imp 1198 1638
all 1639
all 1640
imp 1641 1314
imp 1642 89
imp 1643 89
imp 248 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 8 269
imp 1653 89
all 1654
imp 1655 89
+ 1528 1
= 1657 1118
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1652 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1613 1670
imp 1609 1671
imp 1672 89
imp 1621 1673
imp 1674 89
imp 1675 89
imp 1619 1676
imp 1677 89
imp 253 1524
all 1679
all 1680
imp 1681 311
imp 1682 89
imp 1683 89
imp 248 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 1559
imp 533 1693
imp 1678 1694
imp 1613 1695
imp 1609 1696
all 1697
all 1698
= 217 858
imp 1700 89
all 1701
imp 1702 89
+ 858 1
= 1704 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 1278
v n14
* 5 1710
s 1711
+ 1712 1
= 1713 275
imp 1714 89
all 1715
imp 1716 89
+ 280 1711
= 127 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 268 1725
imp 1198 1726
all 1727
all 1728
imp 1729 1314
imp 1730 89
imp 1731 89
imp 248 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 1330 1283
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1329 1745
imp 1746 89
imp 1747 89
imp 1740 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 518 1753
imp 1703 1754
imp 1755 89
imp 1281 1756
imp 1757 89
imp 1758 89
imp 1709 1759
imp 1760 89
imp 253 1638
all 1762
all 1763
imp 1764 311
imp 1765 89
imp 1766 89
imp 248 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 522
imp 533 1776
imp 1761 1777
imp 518 1778
imp 1703 1779
all 1780
all 1781
all 1782
spec 1360 127 1374
spec 1783 112 1784
spec 1699 17 1785
spec 1605 5 1786
spec 1487 1 1787
= 1379 5
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
= 7 249
imp 1794 89
all 1795
imp 1796 89
imp 1793 1797
spec 716 127 1374
spec 1798 51 1799
mp 1373 1800 1374
mp 1272 1788 1801
mp 518 1802 1374
mp 1351 1803 1374
mp 533 1804 1374
mp 1147 1805 1374
mp 522 1374 1806
intro 1807
= 1 5
imp 377 1133
all 1810
all 1811
imp 1812 1002
imp 1813 89
imp 1814 89
imp 248 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 377 1298
all 1824
all 1825
imp 1826 1002
imp 1827 89
imp 1828 89
imp 248 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 1014
spec 1016 127 1374
spec 1838 1 1839
imp 669 1298
all 1841
all 1842
* 293 5
s 1844
= 718 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 127
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1843 1859
imp 1860 89
imp 1861 89
imp 248 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
= 25 0
imp 1871 89
all 1872
imp 1873 89
spec 1366 5 1374
imp 1383 191
imp 1385 191
imp 1599 1451
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1259 1882
imp 1378 1883
imp 1884 89
imp 1877 1885
imp 1886 89
imp 1887 89
imp 1876 1888
imp 1889 89
imp 1890 191
imp 1383 1891
imp 1500 191
= 294 270
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 326 1898
imp 1899 89
imp 1900 89
imp 1692 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 226 1906
imp 1491 1907
imp 1908 89
imp 233 1909
imp 1910 89
imp 1911 89
imp 1893 1912
imp 1913 89
imp 1914 191
imp 1500 1915
all 1916
spec 1371 127 1374
spec 1917 112 1918
spec 1892 17 1919
mp 1277 1920 1374
mp 1351 1921 1374
subst 121 17 0 1922 1374
mp 1874 1875 1923
subst 1870 5 0 1924 1374
mp 1823 1840 1925
refl 1
law 1927
subst 1809 1 51 1926 1928
subst 1329 51 1 1929 1374
mp 522 1374 1930
intro 1931
mp 1373 1808 1932
intro 1933
dne 1934
intro 1935
intro 1936
intro 1937
intro 1938
gen 1939
gen 1940
gen 1941
gen 1942
gen 1943
intro 1944
mp 231 1374 1374
intro 1946
intro 1947
mp 347 1374 1948
intro 1949
dne 1950
mp 230 1951 1374
intro 1952
intro 1953
gen 1954
gen 1955
gen 1956
mp 1372 1945 1957
intro 1958
spec 214 1 1374
spec 213 0 1960
mp 1365 1961 1374
spec 97 1 1374
mp 97 1962 1963
intro 1964
gen 1965
mp 1367 1959 1966
intro 1967
imp 1890 1882
imp 1259 1969
imp 1378 1970
imp 1914 1906
imp 226 1972
imp 1491 1973
all 1974
spec 353 127 1374
spec 1975 112 1976
spec 1971 17 1977
mp 1272 1978 1374
mp 518 1979 1374
mp 1351 1980 1374
= 128 17
imp 1982 89
all 1983
imp 1984 89
imp 108 790
imp 1985 1986
all 1987
spec 125 5 1374
spec 1988 1 1989
spec 123 127 1990
imp 1471 1100
imp 1992 89
imp 1993 89
imp 248 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 128 378
imp 2003 89
all 2004
imp 2005 89
imp 1198 1407
all 2007
all 2008
= 1330 1203
imp 2010 89
all 2011
imp 2012 89
+ 1208 378
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 2009 2022
imp 2023 89
imp 2024 89
imp 248 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 1438 121
imp 2033 2034
imp 2006 2035
imp 1613 2036
= 222 269
imp 2038 89
all 2039
imp 2040 89
= 1273 249
imp 2042 89
all 2043
imp 2044 89
imp 1390 1524
all 2046
all 2047
= 718 1413
imp 2049 89
all 2050
imp 2051 89
+ 1418 127
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 2060 89
imp 2048 2061
imp 2062 89
imp 2063 89
imp 248 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1555 108
imp 2072 2073
imp 2045 2074
imp 2041 2075
all 2076
= 222 858
imp 2078 89
all 2079
imp 2080 89
= 1379 112
imp 2082 89
all 2083
imp 2084 89
imp 1507 1638
all 2086
all 2087
= 718 1530
imp 2089 89
all 2090
imp 2091 89
+ 1535 127
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 2088 2101
imp 2102 89
imp 2103 89
imp 248 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 1045 1638
all 2113
all 2114
imp 2115 1064
imp 2116 89
imp 2117 89
imp 248 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 108
imp 2112 2127
imp 2085 2128
imp 2081 2129
all 2130
all 2131
= 222 1282
imp 2133 89
all 2134
imp 2135 89
imp 1729 1217
imp 2137 89
imp 2138 89
imp 248 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 1045 1726
all 2148
all 2149
imp 2150 1064
imp 2151 89
imp 2152 89
imp 248 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 108
imp 2147 2162
imp 132 2163
imp 2136 2164
all 2165
all 2166
all 2167
spec 1267 378 1374
spec 2168 17 2169
spec 2132 112 2170
spec 2077 5 2171
spec 2037 1 2172
= 222 216
imp 2174 89
all 2175
imp 2176 89
= 217 5
imp 2178 89
all 2179
imp 2180 89
imp 2181 358
imp 2177 2182
imp 108 358
imp 226 2184
all 2185
spec 125 51 1374
spec 2186 216 2187
spec 2183 378 2188
spec 102 51 1374
mp 2177 2189 2190
mp 1378 2191 1374
mp 1495 2173 2192
mp 1468 2193 1374
mp 2002 2194 1374
mp 1325 2195 1374
mp 108 1991 2196
mp 1329 2197 1374
intro 2198
mp 1334 1374 1374
intro 2200
intro 2201
mp 1336 1374 2202
intro 2203
dne 2204
mp 1334 2199 2205
intro 2206
mp 1329 1374 1374
intro 2208
intro 2209
mp 1336 1374 2210
intro 2211
dne 2212
mp 1329 2207 2213
intro 2214
mp 1337 1374 1374
intro 2216
intro 2217
mp 1339 1374 2218
intro 2219
dne 2220
mp 1337 2215 2221
intro 2222
mp 1325 1374 1374
intro 2224
intro 2225
mp 1339 1374 2226
intro 2227
dne 2228
mp 1325 2223 2229
intro 2230
mp 1340 2231 1374
mp 1585 1374 2232
intro 2233
gen 2234
mp 1342 1981 2235
intro 2236
dne 2237
intro 2238
intro 2239
intro 2240
intro 2241
intro 2242
gen 2243
gen 2244
gen 2245
gen 2246
gen 2247
mp 1361 1968 2248
intro 2249
= 424 5
imp 2251 89
all 2252
imp 2253 89
imp 192 121
imp 2254 2255
spec 372 5 1374
spec 2256 1 2257
= 1273 127
imp 2259 89
all 2260
imp 2261 89
imp 1390 1298
all 2263
all 2264
= 1330 1413
imp 2266 89
all 2267
imp 2268 89
+ 1418 378
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 2265 2278
imp 2279 89
imp 2280 89
imp 248 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 1325 2254
imp 2289 2290
imp 2262 2291
= 1379 378
imp 2293 89
all 2294
imp 2295 89
imp 1507 1407
all 2297
all 2298
imp 2299 2101
imp 2300 89
imp 2301 89
imp 248 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 1438 369
imp 2310 2311
imp 2296 2312
all 2313
= 1496 112
imp 2315 89
all 2316
imp 2317 89
= 169 1391
imp 2319 89
all 2320
imp 2321 89
imp 2322 1524
all 2323
all 2324
s 858
* 2326 5
s 2327
= 718 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 127
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2325 2342
imp 2343 89
imp 2344 89
imp 248 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 1045 1524
all 2354
all 2355
imp 2356 1064
imp 2357 89
imp 2358 89
imp 248 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 369
imp 2353 2368
imp 2318 2369
all 2370
all 2371
imp 1641 1217
imp 2373 89
imp 2374 89
imp 248 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2126 369
imp 2383 2384
imp 132 2385
all 2386
all 2387
all 2388
spec 1249 127 1374
spec 2389 112 2390
spec 2372 17 2391
spec 2314 5 2392
spec 2292 1 2393
mp 132 2394 1374
mp 1228 2395 1374
mp 1242 2396 1374
mp 369 2258 2397
= 0 1
imp 2399 89
imp 358 2400
spec 189 0 1374
spec 2401 1 2402
imp 1325 358
imp 1599 358
all 2405
spec 1254 127 1374
mp 1259 2407 1374
spec 2406 17 2408
spec 2404 1 2409
mp 1242 2410 1374
mp 358 2403 2411
subst 1809 1 0 1374 1928
mp 2399 2412 2413
intro 2414
mp 192 2398 2415
intro 2416
intro 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
gen 2424
mp 1268 2250 2425
intro 2426
imp 1041 358
all 2428
imp 1252 2429
all 2430
imp 1013 358
all 2432
ind 1252
imp 377 908
all 2435
all 2436
imp 2437 1002
imp 2438 89
imp 2439 89
imp 248 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 1014
spec 1016 5 1374
spec 2449 1 2450
mp 1013 2451 1374
subst 1809 1 51 2452 1928
spec 92 51 1374
subst 358 51 1 2453 2454
intro 2455
gen 2456
mp 2433 2434 2457
= 169 1411
imp 2459 89
all 2460
imp 2461 89
imp 2462 289
all 2463
all 2464
s 719
* 2466 5
s 2467
= 294 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 112
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2465 2482
imp 2483 89
imp 2484 89
imp 248 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 1201 1314
imp 2494 89
imp 2495 89
imp 248 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
* 1 127
= 5 2505
imp 2506 89
imp 2504 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2493 2512
imp 927 1133
all 2514
all 2515
imp 2516 1030
imp 2517 89
imp 2518 89
imp 248 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
* 1 378
= 5 2528
imp 2529 89
imp 1482 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2527 2535
all 2536
spec 1086 17 1374
spec 2537 5 2538
spec 2513 1 2539
mp 1041 2540 1374
= 1 17
mp 1077 1374 1374
intro 2543
intro 2544
mp 1079 1374 2545
intro 2546
dne 2547
refl 5
law 2549
subst 2542 5 1076 2548 2550
spec 422 1 1374
spec 421 112 2552
imp 2504 358
spec 2554 1 1374
mp 1075 1374 1374
intro 2556
intro 2557
mp 1079 1374 2558
intro 2559
dne 2560
mp 1075 2555 2561
mp 358 2553 2562
mp 518 2563 1374
subst 358 1076 5 2551 2564
mp 226 1374 2565
intro 2566
gen 2567
mp 1082 2541 2568
intro 2569
dne 2570
intro 2571
gen 2572
intro 2573
gen 2574
mp 2431 2458 2575
intro 2576
gen 2577
mp 1255 2427 2578
intro 2579
imp 1599 89
all 2581
imp 1692 89
all 2583
imp 2584 89
spec 969 378 1374
spec 2585 1 2586
* 127 1
= 2588 112
imp 2589 89
all 2590
imp 2591 89
* 378 1
= 2593 5
imp 2594 89
all 2595
imp 2596 89
imp 1410 2278
imp 2598 89
imp 2599 89
imp 248 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
* 249 112
s 2609
+ 2610 1
= 2611 1413
imp 2612 89
all 2613
imp 2614 89
+ 1418 2609
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 1410 2624
imp 2625 89
imp 2626 89
imp 248 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
* 676 127
s 2636
+ 2637 1
= 2638 1530
imp 2639 89
all 2640
imp 2641 89
+ 1535 2636
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 2650 89
imp 1527 2651
imp 2652 89
imp 2653 89
imp 248 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
* 127 5
= 2663 1
imp 1555 2664
imp 2662 2665
imp 2322 1638
all 2667
all 2668
imp 2669 2342
imp 2670 89
imp 2671 89
imp 248 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
= 294 2328
imp 2681 89
all 2682
imp 2683 89
+ 2333 112
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 2669 2693
imp 2694 89
imp 2695 89
imp 248 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 104
imp 2680 2705
all 2706
imp 2150 1100
imp 2708 89
imp 2709 89
imp 248 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2161 104
imp 2718 2719
all 2720
all 2721
spec 1116 249 1374
spec 2722 127 2723
spec 2707 424 2724
spec 2666 17 2725
imp 669 1524
all 2727
all 2728
= 2638 1845
imp 2730 89
all 2731
imp 2732 89
+ 1850 2636
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 89
imp 2729 2742
imp 2743 89
imp 2744 89
imp 248 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
+ 1391 676
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 1524
all 2759
all 2760
* 676 112
s 2762
+ 2763 1
+ 858 378
s 2765
* 2766 5
s 2767
= 2764 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 2762
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2761 2782
imp 2783 89
imp 2784 89
imp 248 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2367 2793
+ 1508 249
= 169 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 1638
all 2800
all 2801
* 269 112
s 2803
+ 2804 1
+ 1282 127
s 2806
* 2807 5
s 2808
= 2805 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 2803
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2802 2823
imp 2824 89
imp 2825 89
imp 248 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 1775 2834
all 2835
= 1443 1530
imp 2837 89
all 2838
imp 2839 89
+ 1535 249
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
imp 2299 2849
imp 2850 89
imp 2851 89
imp 248 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2325 2693
imp 2861 89
imp 2862 89
imp 248 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 253 1726
all 2872
all 2873
imp 2874 311
imp 2875 89
imp 2876 89
imp 248 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
+ 1622 249
= 169 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 1726
all 2891
all 2892
+ 1391 127
s 2894
* 2895 5
s 2896
= 1158 2897
imp 2898 89
all 2899
imp 2900 89
* 1 2897
+ 2902 1156
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2901 2908
imp 2909 89
imp 2910 89
imp 2893 2911
imp 2912 89
imp 2913 89
imp 248 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2885 2922
all 2923
all 2924
imp 2871 2925
v n15
* 5 2927
s 2928
+ 2929 1
= 2930 275
imp 2931 89
all 2932
imp 2933 89
+ 280 2928
= 127 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 268 2942
imp 253 2943
all 2944
all 2945
imp 2946 311
imp 2947 89
imp 2948 89
imp 248 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 1152 2943
all 2958
all 2959
imp 2960 1176
imp 2961 89
imp 2962 89
imp 248 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2957 2971
all 2972
all 2973
imp 1775 2974
all 2975
spec 1193 249 1374
spec 2976 378 2977
spec 2926 112 2978
mp 2860 2979 1374
spec 2836 5 2980
spec 2794 1 2981
mp 1599 2982 1374
subst 2753 633 127 1374 2983
mp 2635 2726 2984
mp 2608 2985 1374
= 424 424
= 2588 2663
imp 2988 89
spec 2989 1 1374
refl 424
law 2991
mp 2987 2990 2992
intro 2993
subst 2597 424 17 2986 2994
mp 2592 1374 2995
intro 2996
gen 2997
mp 2582 2587 2998
intro 2999
dne 3000
mp 428 1374 3001
intro 3002
gen 3003
mp 131 1374 3004
intro 3005
dne 3006
intro 3007
intro 3008
intro 3009
gen 3010
gen 3011
gen 3012
gen 3013
gen 3014
mp 1250 2580 3015
intro 3016
+ 269 923
= 169 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 1133
all 3023
all 3024
+ 249 295
s 3026
* 3027 5
s 3028
= 1158 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 1156
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
imp 3042 89
imp 3025 3043
imp 3044 89
imp 3045 89
imp 248 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2527 3054
all 3055
imp 1189 3056
all 3057
imp 377 289
all 3059
all 3060
imp 3061 1002
imp 3062 89
imp 3063 89
imp 248 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
+ 676 0
= 169 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 289
all 3078
all 3079
* 127 112
s 3081
+ 3082 1
+ 378 0
s 3084
* 3085 5
s 3086
= 3083 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 3081
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3080 3101
imp 3102 89
imp 3103 89
imp 248 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3072 3112
all 3113
ind 1189
+ 269 0
= 169 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 1133
all 3121
all 3122
+ 249 0
s 3124
* 3125 5
s 3126
= 294 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 112
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3123 3141
imp 3142 89
imp 3143 89
imp 248 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
= 1 69
= 70 17
imp 1823 1014
spec 1016 112 1374
spec 3155 1 3156
mp 3072 3157 1374
subst 1809 1 51 3158 1928
spec 53 5 1374
subst 3154 51 1 3159 3160
refl 59
law 3162
subst 3153 59 5 3161 3163
imp 669 1133
all 3165
all 3166
= 1330 1845
imp 3168 89
all 3169
imp 3170 89
+ 1850 378
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 3167 3180
imp 3181 89
imp 3182 89
imp 248 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
+ 17 0
+ 112 0
= 1 3193
add0 17
law 3195
refl 3192
law 3197
subst 3194 3192 17 3196 3198
subst 3191 17 3192 3199 1374
subst 3152 5 59 3164 3200
intro 3201
gen 3202
mp 3114 3115 3203
imp 2462 1298
all 3205
all 3206
imp 3207 2482
imp 3208 89
imp 3209 89
imp 248 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 2009 1314
imp 3219 89
imp 3220 89
imp 248 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
* 1 249
= 5 3230
imp 3231 89
imp 3229 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3218 3237
imp 927 1407
all 3239
all 3240
imp 3241 1030
imp 3242 89
imp 3243 89
imp 248 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
* 1 676
= 5 3253
imp 3254 89
imp 2367 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3252 3260
all 3261
spec 1086 127 1374
spec 3262 5 3263
spec 3238 1 3264
mp 2527 3265 1374
+ 858 1411
= 169 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 1298
all 3272
all 3273
* 249 127
s 3275
+ 3276 1
+ 676 719
s 3278
* 3279 5
s 3280
= 3277 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 3275
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3294 89
imp 3274 3295
imp 3296 89
imp 3297 89
imp 248 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
+ 1282 1528
= 169 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 1407
all 3312
all 3313
s 3018
* 3315 5
s 3316
= 294 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 112
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
imp 3314 3331
imp 3332 89
imp 3333 89
imp 248 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
* 424 378
* 2663 249
= 3344 1
* 112 2528
* 127 971
= 3347 2588
subst 2542 5 2528 1374 2550
refl 3346
law 3350
subst 3348 2528 5 3349 3351
* 1 931
= 1 3347
= 3347 1
* 1076 378
* 327 1
* 5 2588
= 3357 3358
spec 86 1 1374
spec 85 112 3360
spec 3359 378 3361
= 3344 3230
= 2588 2505
spec 66 112 1374
spec 3364 1 3365
refl 3343
law 3367
subst 3363 424 1076 3366 3368
= 1 3344
* 2663 1
* 127 59
= 3371 3372
* 378 5
* 3374 1
* 378 59
= 3375 3376
all 3377
spec 86 112 1374
spec 3378 1 3379
spec 3373 378 3380
subst 3370 3343 3346 3381 3368
subst 3355 3343 3356 3369 3382
subst 3355 3356 3353 3362 3383
subst 3354 3346 3353 3384 3351
subst 3345 3356 3353 3362 3369
subst 3345 3353 3346 3385 3386
subst 3345 3346 148 3352 3387
imp 669 1407
all 3389
all 3390
* 2636 858
s 3392
+ 3393 1
= 3394 1845
imp 3395 89
all 3396
imp 3397 89
+ 1850 3392
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
imp 3406 89
imp 3391 3407
imp 3408 89
imp 3409 89
imp 248 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
s 133
+ 127 168
+ 378 112
s 3421
= 3422 1
+ 17 127
+ 51 3424
+ 378 293
= 1 3426
= 3426 1
+ 51 17
+ 127 3429
+ 51 112
+ 378 3431
= 3432 1
+ 51 133
+ 51 3421
= 3435 222
+ 1 378
= 1273 3437
spec 15 127 1374
spec 3438 17 3439
refl 3434
law 3441
subst 3436 133 3424 3440 3442
+ 378 222
+ 51 1273
= 3444 3445
+ 249 8
+ 5 1379
= 3447 3448
all 3449
spec 34 127 1374
spec 3450 51 3451
spec 3446 17 3452
subst 3433 3434 3425 3443 3453
= 3426 1273
= 293 1
+ 17 51
+ 1 112
= 113 3458
spec 15 17 1374
spec 3459 51 3460
+ 112 51
= 1 3462
= 3462 1
s 3192
s 3193
= 3466 193
refl 3465
law 3468
subst 3467 3192 17 3196 3469
addS 17 0
law 3471
subst 3464 3465 168 3470 3472
refl 3457
law 3474
subst 3463 3457 168 3473 3475
subst 3456 3457 3429 3461 3476
refl 3420
law 3478
subst 3455 168 3429 3477 3479
subst 3428 3430 3425 3454 3480
subst 3427 3420 3425 3481 3479
+ 3424 51
+ 112 378
+ 3484 51
= 3485 1
+ 51 127
+ 17 3487
+ 112 222
+ 51 113
= 3489 3490
+ 127 8
+ 5 128
= 3492 3493
all 3494
spec 34 17 1374
spec 3495 51 3496
spec 3491 127 3497
+ 127 51
+ 17 3499
+ 378 51
+ 112 3501
= 3502 113
spec 3438 51 3439
refl 3500
law 3505
subst 3503 3499 3487 3504 3506
+ 3484 1
+ 112 1273
= 3508 3509
+ 127 5
+ 3511 1
= 3512 3492
all 3513
spec 23 17 1374
spec 3514 127 3515
spec 3510 51 3516
subst 3486 3500 3488 3507 3517
subst 3486 3488 3425 3498 3518
s 3424
= 1 3485
+ 3424 0
s 3522
+ 3484 0
s 3524
= 3525 193
add0 3424
law 3527
refl 3523
law 3529
subst 3526 3522 3424 3528 3530
addS 3424 0
law 3532
subst 3486 3523 3520 3531 3533
refl 3483
law 3535
subst 3521 3483 3520 3534 3536
= 3422 193
refl 3419
law 3539
subst 3538 133 3424 3440 3540
subst 3423 3520 3483 3537 3541
subst 3423 3483 3425 3519 3542
subst 3423 3425 3420 3482 3543
+ 858 676
= 169 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 1298
all 3550
all 3551
+ 676 378
s 3553
* 3554 5
s 3555
= 2611 3556
imp 3557 89
all 3558
imp 3559 89
* 1 3556
+ 3561 2609
= 17 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3560 3567
imp 3568 89
imp 3569 89
imp 3552 3570
imp 3571 89
imp 3572 89
imp 248 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
+ 1282 269
= 169 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 1407
all 3587
all 3588
s 1148
* 3590 5
s 3591
= 294 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 112
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3605 89
imp 3589 3606
imp 3607 89
imp 3608 89
imp 248 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
s 3582
= 169 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 1407
all 3623
all 3624
* 112 858
s 3626
+ 3627 1
s 3590
* 3629 5
s 3630
= 3628 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 3626
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3625 3645
imp 3646 89
imp 3647 89
imp 248 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3617 3656
imp 927 1524
all 3658
all 3659
* 112 1282
s 3661
+ 3662 1
= 3663 936
imp 3664 89
all 3665
imp 3666 89
+ 941 3661
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 3660 3676
imp 3677 89
imp 3678 89
imp 248 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 1692 3687
all 3688
spec 964 378 1374
spec 3689 133 3690
spec 3657 424 3691
= 2764 3592
imp 3693 89
all 3694
imp 3695 89
+ 3597 2762
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 89
imp 3589 3705
imp 3706 89
imp 3707 89
imp 248 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3229 3716
spec 3717 1 1374
mp 1482 3718 1374
mp 3581 3692 3719
subst 3418 3419 3420 3544 3720
subst 3342 3343 148 3388 3721
intro 3722
mp 2529 1374 1374
intro 3724
intro 3725
mp 2531 1374 3726
intro 3727
dne 3728
mp 2529 3723 3729
intro 3730
mp 1482 1374 1374
intro 3732
intro 3733
mp 2531 1374 3734
intro 3735
dne 3736
mp 1482 3731 3737
intro 3738
mp 2532 3739 1374
mp 3306 1374 3740
intro 3741
gen 3742
mp 2534 3266 3743
intro 3744
dne 3745
intro 3746
gen 3747
intro 3748
gen 3749
mp 3058 3204 3750
intro 3751
gen 3752
gen 3753
gen 3754
mp 1194 3017 3755
intro 3756
= 718 2468
imp 3758 89
all 3759
imp 3760 89
+ 2473 127
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
imp 3769 89
imp 2465 3770
imp 3771 89
imp 3772 89
imp 248 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 2493 104
imp 3781 3782
all 3783
all 3784
imp 1115 3785
all 3786
= 718 235
imp 3788 89
all 3789
imp 3790 89
+ 240 127
= 17 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 3799 89
imp 2437 3800
imp 3801 89
imp 3802 89
imp 248 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2448 104
imp 3811 3812
all 3813
all 3814
ind 1115
= 17 1
imp 3072 1014
spec 1016 17 1374
spec 3818 1 3819
mp 2448 3820 1374
subst 1809 1 51 3821 1928
spec 3818 5 3819
mp 3811 3823 1374
subst 3817 51 1 3822 3824
intro 3825
intro 3826
gen 3827
gen 3828
mp 3815 3816 3829
= 17 2505
imp 3831 89
imp 2504 3832
imp 3833 89
imp 3834 89
all 3835
= 169 1528
imp 3837 89
all 3838
imp 3839 89
imp 3840 1133
all 3841
all 3842
s 923
* 3844 5
s 3845
= 294 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 112
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3843 3860
imp 3861 89
imp 3862 89
imp 248 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 2265 1427
imp 3872 89
imp 3873 89
imp 248 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 2530
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3871 3887
imp 927 1298
all 3889
all 3890
imp 3891 1030
imp 3892 89
imp 3893 89
imp 248 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 1045 1407
all 3903
all 3904
imp 3905 1064
imp 3906 89
imp 3907 89
imp 248 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 3232
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3902 3921
all 3922
spec 1086 112 1374
spec 3923 17 3924
spec 3888 5 3925
mp 3781 3926 1374
= 17 2528
imp 3928 89
imp 3882 3929
imp 3930 89
imp 3931 89
all 3932
= 718 3846
imp 3934 89
all 3935
imp 3936 89
+ 3851 127
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
imp 3945 89
imp 3843 3946
imp 3947 89
imp 3948 89
imp 248 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 169 2326
imp 3958 89
all 3959
imp 3960 89
imp 3961 1298
all 3962
all 3963
s 1411
* 3965 5
s 3966
= 294 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 112
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3964 3981
imp 3982 89
imp 3983 89
imp 248 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2299 1544
imp 3993 89
imp 3994 89
imp 248 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 3232
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3992 4008
spec 3262 112 3263
spec 4009 5 4010
mp 3957 4011 1374
= 112 17
= 127 1
* 17 249
= 4015 1
= 1 112
mp 3928 1374 1374
intro 4018
intro 4019
mp 3930 1374 4020
intro 4021
dne 4022
refl 17
law 4024
subst 4017 17 2528 4023 4025
= 4015 3230
imp 2265 2061
imp 4028 89
imp 4029 89
imp 248 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
= 1330 1530
imp 4039 89
all 4040
imp 4041 89
+ 1535 378
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
imp 4050 89
imp 2299 4051
imp 4052 89
imp 4053 89
imp 248 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4003 3817
imp 4062 4063
imp 2871 104
imp 2353 4065
all 4066
spec 4067 5 1374
spec 4064 1 4068
= 112 379
imp 4070 89
imp 4038 4071
mp 4038 1374 1374
intro 4073
intro 4074
mp 4072 1374 4075
intro 4076
dne 4077
mp 4038 4069 4078
mp 3882 1374 1374
intro 4080
intro 4081
mp 3930 1374 4082
intro 4083
dne 4084
mp 3882 4079 4085
refl 379
law 4087
subst 4027 5 1 4086 4088
subst 4016 2528 17 4026 4089
mp 4070 1374 1374
intro 4091
intro 4092
mp 4072 1374 4093
intro 4094
dne 4095
subst 4014 379 17 4090 4096
mp 4013 1374 4097
intro 4098
gen 4099
mp 3933 4012 4100
intro 4101
dne 4102
mp 37 1374 4103
intro 4104
gen 4105
mp 3836 3927 4106
intro 4107
dne 4108
intro 4109
intro 4110
gen 4111
gen 4112
intro 4113
gen 4114
mp 3787 3830 4115
gen 4116
mp 1117 3757 4117
intro 4118
imp 3836 89
= 112 2528
imp 4121 89
imp 3882 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
* 719 17
s 4128
= 7 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 5
= 112 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
imp 4142 89
all 4143
= 378 261
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 259 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
all 4154
spec 494 5 1374
spec 4155 1 4156
spec 492 112 4157
= 127 3230
imp 4159 89
imp 4003 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
spec 4163 1 1374
= 127 241
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 239 4171
imp 4172 89
= 249 261
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 259 4178
imp 4179 89
= 249 1125
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 1124 4185
imp 4186 89
imp 4180 4187
imp 1198 4188
all 4189
all 4190
= 169 1203
imp 4192 89
all 4193
imp 4194 89
+ 1208 17
= 127 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 4191 4204
imp 4205 89
imp 4206 89
imp 4173 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
spec 3880 17 1374
* 51 17
s 4214
= 217 4215
imp 4216 89
all 4217
imp 4218 89
* 1 4215
+ 4220 51
= 112 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4219 4226
imp 4227 89
* 273 127
s 4229
= 272 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 270
= 378 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 882 4243
imp 1045 4244
all 4245
all 4246
imp 4247 4143
imp 4248 89
imp 4249 89
imp 4228 4250
imp 4251 89
spec 4210 5 1374
mp 4228 1374 1374
= 294 1528
imp 4255 89
all 4256
imp 4257 89
= 7 542
imp 4259 89
all 4260
imp 4261 89
* 1 542
+ 4263 5
= 249 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
s 293
* 4272 378
s 4273
= 1120 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 1118
= 249 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4271 4287
imp 4258 4288
* 273 249
s 4290
= 1285 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 1283
= 676 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 685 4304
imp 3961 4305
all 4306
spec 4307 5 1374
spec 4289 1 4308
= 1496 1411
imp 4310 89
all 4311
imp 4312 89
= 294 269
imp 4314 89
all 4315
imp 4316 89
= 1614 5
imp 4318 89
all 4319
imp 4320 89
= 294 5
imp 4322 89
all 4323
imp 4324 89
imp 4321 4325
imp 4317 4326
= 718 17
imp 4328 89
all 4329
imp 4330 89
= 718 5
imp 4332 89
all 4333
imp 4334 89
imp 108 4335
imp 4331 4336
all 4337
spec 125 6 1374
spec 4338 249 4339
spec 4327 923 4340
mp 1045 4341 1374
spec 102 249 1374
mp 4313 4342 4343
mp 2462 4309 4344
mp 882 4345 1374
intro 4346
intro 4347
gen 4348
gen 4349
mp 4247 1374 4350
mp 4142 4351 1374
intro 4352
mp 4249 4254 4353
intro 4354
mp 4252 4253 4355
intro 4356
mp 4212 4213 4357
intro 4358
mp 3882 1374 4359
* 2466 17
s 4361
= 973 4362
imp 4363 89
all 4364
imp 4365 89
* 1 4362
+ 4367 971
= 112 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4366 4373
imp 4374 89
= 718 4362
imp 4376 89
all 4377
imp 4378 89
+ 4367 127
= 112 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
* 3844 112
s 4388
= 1330 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 378
= 127 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
= 7 4389
imp 4403 89
all 4404
imp 4405 89
+ 4394 5
= 127 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4414 4014
imp 4402 4415
* 3965 127
s 4417
= 169 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 17
= 378 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
= 7 4418
imp 4432 89
all 4433
imp 4434 89
+ 4423 5
= 378 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 104
imp 4431 4444
all 4445
= 169 542
imp 4447 89
all 4448
imp 4449 89
+ 4263 17
= 249 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4271 104
imp 4458 4459
all 4460
all 4461
= 676 620
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 618 4467
imp 4468 89
= 676 772
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 771 4474
imp 4475 89
imp 4476 104
imp 4469 4477
all 4478
all 4479
all 4480
spec 785 17 1374
spec 4481 5 4482
spec 4462 295 4483
spec 4446 112 4484
spec 4416 2528 4485
mp 4387 4486 1374
= 1330 719
imp 4488 89
all 4489
imp 4490 89
= 1443 923
imp 4492 89
all 4493
imp 4494 89
* 923 112
s 4496
= 7 4497
imp 4498 89
all 4499
imp 4500 89
* 1 4497
+ 4502 5
= 127 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4501 4508
imp 4509 89
= 895 4389
imp 4511 89
all 4512
imp 4513 89
+ 4394 893
= 127 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4510 4522
imp 4495 4523
imp 2462 4244
all 4525
spec 4526 127 1374
spec 4524 1 4527
spec 92 295 1374
mp 4491 4528 4529
mp 4142 4530 1374
mp 4375 4487 4531
mp 4121 4360 4532
intro 4533
mp 4124 4166 4534
intro 4535
mp 4165 1374 4536
intro 4537
gen 4538
mp 4144 4158 4539
intro 4540
dne 4541
intro 4542
mp 1029 1374 1374
intro 4544
intro 4545
mp 1031 1374 4546
intro 4547
dne 4548
mp 1029 4543 4549
intro 4550
mp 930 1374 1374
intro 4552
intro 4553
mp 1031 1374 4554
intro 4555
dne 4556
mp 930 4551 4557
intro 4558
mp 1032 1374 1374
intro 4560
intro 4561
mp 1034 1374 4562
intro 4563
dne 4564
mp 1032 4559 4565
intro 4566
mp 248 1374 1374
intro 4568
intro 4569
mp 1034 1374 4570
intro 4571
dne 4572
mp 248 4567 4573
intro 4574
mp 1035 4575 1374
mp 4127 1374 4576
intro 4577
gen 4578
mp 1037 1374 4579
intro 4580
dne 4581
mp 4120 1374 4582
intro 4583
gen 4584
mp 1040 1374 4585
intro 4586
dne 4587
intro 4588
gen 4589
gen 4590
gen 4591
mp 1087 4119 4592
intro 4593
= 5 51
= 17 51
= 718 4215
imp 4597 89
all 4598
imp 4599 89
+ 4220 127
= 112 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
= 7 4215
imp 4609 89
all 4610
imp 4611 89
+ 4220 5
= 112 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
= 112 1
imp 4620 4621
imp 4608 4622
* 51 112
s 4624
= 169 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 17
= 127 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
= 7 4625
imp 4639 89
all 4640
imp 4641 89
+ 4630 5
= 127 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 104
imp 4638 4651
all 4652
= 249 620
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 618 4658
imp 4659 89
= 249 772
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 771 4665
imp 4666 89
imp 4667 104
imp 4660 4668
all 4669
all 4670
all 4671
spec 785 5 1374
spec 4672 1 4673
spec 783 0 4674
spec 4653 17 4675
spec 4623 51 4676
mp 1001 4677 1374
mp 248 4678 1374
intro 4679
mp 1001 1374 1374
intro 4681
intro 4682
mp 1003 1374 4683
intro 4684
dne 4685
mp 1001 4680 4686
intro 4687
mp 989 1374 1374
intro 4689
intro 4690
mp 1003 1374 4691
intro 4692
dne 4693
mp 989 4688 4694
intro 4695
mp 1004 1374 1374
intro 4697
intro 4698
mp 1006 1374 4699
intro 4700
dne 4701
mp 1004 4696 4702
intro 4703
mp 1006 1374 4570
intro 4705
dne 4706
mp 248 4704 4707
intro 4708
mp 1007 4709 1374
mp 4596 1374 4710
intro 4711
gen 4712
mp 1009 1374 4713
intro 4714
dne 4715
mp 4595 1374 4716
intro 4717
gen 4718
mp 1012 1374 4719
intro 4720
dne 4721
intro 4722
gen 4723
gen 4724
mp 1017 4594 4725
intro 4726
imp 1041 89
all 4728
imp 4729 89
imp 968 4730
all 4731
imp 1013 89
all 4733
imp 4734 89
ind 968
spec 4733 51 1374
spec 409 1 1374
mp 409 4737 4738
intro 4739
mp 4735 4736 4740
imp 2493 89
all 4742
imp 4743 89
* 1 17
spec 4742 4745 1374
* 112 249
s 4747
+ 4748 1
= 4749 2468
imp 4750 89
all 4751
imp 4752 89
+ 2473 4747
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4753 4759
imp 4760 89
imp 4761 89
imp 2465 4762
imp 4763 89
imp 4764 89
imp 248 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 1075 4773
* 112 676
s 4775
+ 4776 1
= 4777 936
imp 4778 89
all 4779
imp 4780 89
+ 941 4775
= 17 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4781 4787
imp 4788 89
imp 4789 89
imp 2516 4790
imp 4791 89
imp 4792 89
imp 248 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 1147 4801
all 4802
spec 964 17 1374
spec 4803 5 4804
spec 4774 1 4805
mp 922 4806 1374
mp 961 4746 4807
intro 4808
mp 4744 1374 4809
intro 4810
gen 4811
mp 967 1374 4812
intro 4813
dne 4814
intro 4815
gen 4816
mp 4732 4741 4817
gen 4818
mp 970 4727 4819
intro 4820
* 127 249
s 4822
+ 4823 1
= 4824 2468
imp 4825 89
all 4826
imp 4827 89
+ 2473 4822
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 89
imp 2465 4837
imp 4838 89
imp 4839 89
imp 248 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
* 378 676
s 4849
+ 4850 1
= 4851 3846
imp 4852 89
all 4853
imp 4854 89
+ 3851 4849
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4855 4861
imp 4862 89
imp 4863 89
imp 3843 4864
imp 4865 89
imp 4866 89
imp 248 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
= 7 539
imp 4876 89
all 4877
imp 4878 89
* 1 539
+ 4880 5
= 249 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
imp 4888 268
imp 3840 4889
all 4890
all 4891
imp 4892 89
imp 4863 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 685 268
imp 3961 4901
all 4902
all 4903
imp 4904 89
imp 3980 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
* 17 127
= 858 827
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 825 4919
imp 4920 89
imp 4921 268
imp 253 4922
all 4923
all 4924
imp 4925 89
imp 310 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
all 4934
all 4935
spec 850 5 1374
spec 4936 1 4937
spec 848 293 4938
spec 4913 4914 4939
* 249 269
s 4941
+ 4942 1
= 4943 3967
imp 4944 89
all 4945
imp 4946 89
+ 3972 4941
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 4955 89
imp 3964 4956
imp 4957 89
imp 4958 89
imp 248 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
s 1282
= 169 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 1407
all 4973
all 4974
* 676 858
s 4976
+ 4977 1
s 1528
* 4979 5
s 4980
= 4978 4981
imp 4982 89
all 4983
imp 4984 89
* 1 4981
+ 4986 4976
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
imp 4994 89
imp 4975 4995
imp 4996 89
imp 4997 89
imp 248 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
= 112 241
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 239 5011
imp 5012 89
= 378 1290
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 1289 5018
imp 5019 89
imp 4151 5020
imp 3961 5021
all 5022
all 5023
= 112 4948
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 4947 5029
imp 5030 89
imp 5031 89
imp 5024 5032
imp 5033 89
imp 5034 89
imp 5013 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
spec 5004 5 1374
spec 5038 1 1374
= 217 4625
imp 5043 89
all 5044
imp 5045 89
+ 4630 51
= 127 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
= 222 923
imp 5055 89
all 5056
imp 5057 89
= 222 1411
imp 5059 89
all 5060
imp 5061 89
* 51 127
s 5063
= 7 5064
imp 5065 89
all 5066
imp 5067 89
* 1 5064
+ 5069 5
= 378 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5068 5075
imp 5076 89
imp 5077 4620
imp 5062 5078
spec 4891 0 1374
spec 5079 51 5080
spec 414 378 1374
mp 5058 5081 5082
mp 5054 5083 1374
mp 248 1374 5084
= 5 676
imp 5086 89
* 273 378
s 5088
= 1120 5089
imp 5090 89
all 5091
imp 5092 89
* 1 5089
+ 5094 1118
= 249 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
+ 273 1
= 5103 1528
imp 5104 89
all 5105
imp 5106 89
+ 4272 1
= 5108 2326
imp 5109 89
all 5110
imp 5111 89
* 4272 249
s 5113
= 7 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 5
= 676 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
* 4272 127
s 5128
= 7 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 5
= 378 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
imp 5127 5142
imp 5112 5143
* 1 269
imp 834 4888
imp 4972 5146
all 5147
spec 5148 6 1374
spec 5144 5145 5149
= 5108 6
imp 5151 89
all 5152
imp 5153 89
imp 4325 5154
spec 175 6 1374
spec 5155 676 5156
mp 1198 5157 1374
mp 5107 5150 5158
= 294 858
imp 5160 89
all 5161
imp 5162 89
* 293 249
s 5164
= 7 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 5
= 676 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
= 1285 5114
imp 5179 89
all 5180
imp 5181 89
+ 5119 1283
= 676 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
imp 5178 5190
imp 5163 5191
* 273 676
s 5193
= 1394 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 1392
= 269 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 834 5207
imp 1507 5208
all 5209
spec 5210 5 1374
spec 5192 1 5211
mp 1198 5212 1374
all 5148
s 1391
= 169 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 868
all 5220
all 5221
= 294 2326
imp 5223 89
all 5224
imp 5225 89
imp 779 5178
imp 5226 5227
imp 5222 5228
s 1508
= 169 5230
imp 5231 89
all 5232
imp 5233 89
* 168 858
s 5235
= 7 5236
imp 5237 89
all 5238
imp 5239 89
* 1 5236
+ 5241 5
= 1282 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5240 5247
imp 5248 89
imp 5249 834
imp 5234 5250
all 5251
all 5252
imp 4888 834
imp 4972 5254
imp 5253 5255
all 5256
* 168 1282
s 5258
= 7 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 5
= 1391 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
imp 5272 867
imp 669 5273
all 5274
all 5275
imp 685 867
imp 875 5277
imp 5276 5278
all 5279
all 5280
* 168 1391
s 5282
= 7 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 5
= 1508 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
= 1282 678
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 675 5301
imp 5302 89
imp 5296 5303
imp 669 5304
all 5305
all 5306
= 269 798
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 796 5312
imp 5313 89
imp 5314 5249
imp 875 5315
imp 5307 5316
all 5317
all 5318
all 5319
* 168 1508
s 5321
= 7 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 5
= 1622 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
imp 5335 685
imp 669 5336
all 5337
all 5338
imp 882 5272
imp 875 5340
imp 5339 5341
all 5342
all 5343
all 5344
all 5345
= 1710 860
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 857 5351
imp 5352 89
imp 5353 685
imp 669 5354
all 5355
all 5356
= 1508 678
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 675 5362
imp 5363 89
imp 882 5364
imp 875 5365
imp 5357 5366
all 5367
all 5368
all 5369
all 5370
all 5371
spec 891 378 1374
spec 5372 127 5373
spec 5346 112 5374
spec 5320 17 5375
spec 5281 1411 5376
spec 5257 5 5377
spec 5229 1 5378
mp 5214 5379 1374
mp 3840 5380 1374
mp 268 5381 1374
mp 4888 5213 5382
mp 5102 5159 5383
intro 5384
= 25 269
imp 5386 89
all 5387
imp 5388 89
imp 3817 89
imp 5390 4325
imp 121 5391
spec 210 5 1374
spec 5392 676 5393
= 294 6
imp 5395 89
all 5396
imp 5397 89
imp 5398 121
spec 438 5 1374
spec 5399 676 5400
mp 3840 5401 1374
mp 5389 5394 5402
mp 5087 5403 1374
mp 1198 5385 5404
mp 1132 1374 5405
intro 5406
* 17 1282
s 5408
+ 5409 1
s 6
* 5411 127
s 5412
= 5410 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 5408
= 378 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
subst 2542 5 676 1374 2550
s 2326
* 5428 127
s 5429
= 1285 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 1283
= 378 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
* 1528 112
s 5444
= 7 5445
imp 5446 89
all 5447
imp 5448 89
* 1 5445
+ 5450 5
= 127 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
= 1560 5445
imp 5459 89
all 5460
imp 5461 89
+ 5450 676
= 127 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
* 2326 127
s 5471
= 1657 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 269
= 378 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
= 7 5472
imp 5486 89
all 5487
imp 5488 89
+ 5477 5
= 378 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
= 676 1
imp 5497 5498
imp 5485 5499
* 4968 378
s 5501
= 169 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 17
= 249 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
= 7 5502
imp 5516 89
all 5517
imp 5518 89
+ 5507 5
= 249 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5519 5525
imp 5526 89
imp 5527 104
imp 5515 5528
all 5529
= 169 5165
imp 5531 89
all 5532
imp 5533 89
+ 5170 17
= 676 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5534 5540
imp 5541 89
imp 5178 104
imp 5542 5543
all 5544
all 5545
= 269 620
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 618 5551
imp 5552 89
= 269 772
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 771 5558
imp 5559 89
imp 5560 104
imp 5553 5561
all 5562
all 5563
all 5564
spec 785 112 1374
spec 5565 17 5566
spec 5546 676 5567
spec 5530 249 5568
spec 5500 1 5569
* 1528 378
s 5571
= 1560 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 676
= 249 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
= 1657 1528
imp 5586 89
all 5587
imp 5588 89
+ 2326 1
= 5590 2326
imp 5591 89
all 5592
imp 5593 89
* 2326 249
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 676 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 5497
imp 5594 5610
spec 5148 676 1374
spec 5611 249 5612
spec 92 1411 1374
mp 5589 5613 5614
mp 5585 5615 1374
mp 5470 5570 5616
= 169 583
imp 5618 89
all 5619
imp 5620 89
* 1 583
+ 5622 17
= 378 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
subst 5630 5 676 1374 1374
mp 5458 5617 5631
subst 5443 249 1 5632 1374
subst 5426 676 5 5427 5633
mp 1132 1374 5634
intro 5635
mp 5087 5407 5636
intro 5637
dne 5638
intro 5639
intro 5640
gen 5641
gen 5642
mp 3843 1374 5643
mp 4863 5644 1374
intro 5645
mp 4866 5085 5646
intro 5647
mp 4869 5042 5648
intro 5649
mp 5040 5041 5650
intro 5651
intro 5652
mp 4892 1374 1374
intro 5654
intro 5655
mp 4894 1374 5656
intro 5657
dne 5658
mp 4892 5653 5659
intro 5660
mp 4863 1374 1374
intro 5662
intro 5663
mp 4894 1374 5664
intro 5665
dne 5666
mp 4863 5661 5667
intro 5668
mp 4895 5669 1374
mp 5006 1374 5670
intro 5671
gen 5672
mp 4897 1374 5673
intro 5674
dne 5675
mp 4967 1374 5676
intro 5677
gen 5678
mp 4900 4940 5679
intro 5680
dne 5681
intro 5682
mp 310 1374 1374
intro 5684
intro 5685
mp 912 1374 5686
intro 5687
dne 5688
mp 310 5683 5689
intro 5690
mp 911 1374 1374
intro 5692
intro 5693
mp 912 1374 5694
intro 5695
dne 5696
mp 911 5691 5697
intro 5698
mp 913 1374 1374
intro 5700
intro 5701
mp 915 1374 5702
intro 5703
dne 5704
mp 913 5699 5705
intro 5706
mp 915 1374 4570
intro 5708
dne 5709
mp 248 5707 5710
intro 5711
mp 916 5712 1374
mp 4875 1374 5713
intro 5714
gen 5715
mp 918 1374 5716
intro 5717
dne 5718
mp 4848 1374 5719
intro 5720
gen 5721
mp 921 1374 5722
intro 5723
dne 5724
intro 5725
gen 5726
gen 5727
gen 5728
mp 965 4821 5729
intro 5730
* 293 676
s 5732
= 7 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 5
= 269 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
imp 5746 89
all 5747
imp 867 89
all 5749
imp 5750 89
= 1282 261
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 259 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
all 5761
spec 494 249 1374
spec 5762 378 5763
spec 5751 5 5764
= 169 5733
imp 5766 89
all 5767
imp 5768 89
+ 5738 17
= 269 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
* 295 269
s 5778
= 7 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 5
= 858 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
* 295 249
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 17
= 676 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
= 7 5794
imp 5808 89
all 5809
imp 5810 89
+ 5799 5
= 676 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5811 5817
imp 5818 89
imp 5819 104
imp 5807 5820
* 719 676
s 5822
= 169 5823
imp 5824 89
all 5825
imp 5826 89
* 1 5823
+ 5828 17
= 269 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5827 5834
imp 5835 89
= 7 5823
imp 5837 89
all 5838
imp 5839 89
+ 5828 5
= 269 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 104
imp 5836 5849
all 5850
* 293 269
s 5852
= 169 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 17
= 858 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
= 7 5853
imp 5867 89
all 5868
imp 5869 89
+ 5858 5
= 858 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5870 5876
imp 5877 89
imp 5878 104
imp 5866 5879
all 5880
all 5881
= 1282 620
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 618 5887
imp 5888 89
= 1282 772
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 771 5894
imp 5895 89
imp 5896 104
imp 5889 5897
all 5898
all 5899
all 5900
spec 785 378 1374
spec 5901 127 5902
spec 5882 17 5903
spec 5851 1 5904
spec 5821 5 5905
= 294 127
imp 5907 89
all 5908
imp 5909 89
= 718 378
imp 5911 89
all 5912
imp 5913 89
imp 5792 5819
imp 5914 5915
imp 253 5250
all 5917
spec 5918 17 1374
spec 5916 1 5919
mp 5910 5920 1374
mp 5746 5921 1374
mp 4271 5906 5922
mp 4458 5923 1374
subst 5792 1 5 5924 1374
mp 5777 1374 5925
intro 5926
gen 5927
mp 5748 5765 5928
intro 5929
dne 5930
intro 5931
intro 5932
intro 5933
gen 5934
gen 5935
gen 5936
gen 5937
gen 5938
gen 5939
gen 5940
mp 892 5731 5941
intro 5942
imp 522 443
imp 358 5944
all 5945
+ 378 17
+ 5947 1
= 5948 5
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
imp 5955 89
imp 358 5956
imp 5957 89
imp 5958 89
all 5959
+ 249 112
+ 5961 1
= 5962 5
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 446 5967
imp 5968 89
imp 5969 89
imp 358 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
spec 456 113 1374
spec 5975 5 5976
imp 867 268
imp 1045 5978
all 5979
all 5980
imp 5981 89
imp 1099 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 834 805
imp 253 5991
all 5992
all 5993
imp 5994 89
all 5995
= 1273 5
imp 5997 89
all 5998
imp 5999 89
imp 1329 443
imp 358 6001
all 6002
imp 867 805
imp 1045 6004
all 6005
all 6006
imp 6007 89
all 6008
imp 6009 89
imp 1792 6010
imp 6003 6011
imp 358 6012
= 1496 5
imp 6014 89
all 6015
imp 6016 89
imp 5249 805
imp 669 6018
all 6019
all 6020
imp 6021 89
all 6022
imp 6023 89
imp 6017 6024
imp 446 6025
imp 358 6026
all 6027
= 1391 678
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 675 6033
imp 6034 89
imp 6035 805
imp 669 6036
all 6037
all 6038
imp 6039 89
all 6040
imp 6041 89
imp 4321 6042
imp 446 6043
imp 358 6044
all 6045
all 6046
spec 818 127 1374
spec 6047 112 6048
spec 6028 17 6049
spec 6013 1 6050
mp 358 6051 1374
mp 5946 6052 1374
= 1273 5947
imp 6054 89
all 6055
imp 6056 89
= 1379 5961
imp 6058 89
all 6059
imp 6060 89
imp 5966 1792
imp 6061 6062
= 1496 17
imp 6064 89
all 6065
imp 6066 89
imp 108 6017
imp 6067 6068
all 6069
spec 125 127 1374
spec 6070 3511 6071
spec 6063 1 6072
= 3511 3511
spec 6055 5 1374
refl 3511
law 6076
mp 6074 6075 6077
intro 6078
mp 6057 6073 6079
mp 5952 6080 1374
mp 6000 6053 6081
imp 5249 268
imp 1198 6083
all 6084
all 6085
imp 6086 89
imp 2021 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
* 719 112
s 6096
= 718 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 127
= 5 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
= 127 4881
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 4879 6115
imp 6116 89
= 112 4881
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 4879 6122
imp 6123 89
imp 6117 6124
imp 1045 6125
all 6126
all 6127
imp 6128 89
imp 6110 6129
imp 6130 89
imp 6131 89
all 6132
imp 1329 574
imp 358 6134
all 6135
imp 1442 655
imp 358 6137
all 6138
* 923 127
s 6140
= 169 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 17
= 5 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
= 378 678
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 675 6159
imp 6160 89
imp 6161 692
imp 1198 6162
all 6163
all 6164
imp 6165 89
imp 6154 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 326 6171
imp 6139 6172
imp 651 6173
imp 326 526
imp 358 6175
all 6176
= 5 4451
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 4450 6182
imp 6183 89
= 249 827
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 825 6189
imp 6190 89
= 112 827
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 825 6196
imp 6197 89
imp 6191 6198
imp 669 6199
all 6200
all 6201
imp 6202 89
imp 6184 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 522 6208
imp 6177 6209
imp 518 6210
all 6211
spec 708 1 1374
spec 707 5 6213
spec 6212 112 6214
spec 6174 17 6215
mp 226 6216 1374
mp 6136 6217 1374
= 5962 17
imp 6219 89
all 6220
imp 6221 89
= 113 5961
imp 6223 89
all 6224
imp 6225 89
+ 676 127
= 128 6227
imp 6228 89
all 6229
imp 6230 89
+ 6227 1
= 6232 5
imp 6233 89
all 6234
imp 6235 89
imp 6236 790
imp 6231 6237
= 1273 17
imp 6239 89
all 6240
imp 6241 89
imp 108 6000
imp 6242 6243
all 6244
spec 125 17 1374
spec 6245 5947 6246
spec 6238 5 6247
+ 17 378
= 6249 5947
spec 6224 378 1374
spec 3459 378 3460
mp 6250 6251 6252
intro 6253
mp 6226 6248 6254
mp 6222 6255 1374
mp 117 6218 6256
= 1443 1413
imp 6258 89
all 6259
imp 6260 89
+ 1418 249
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 5272 268
imp 1390 6270
all 6271
all 6272
imp 6273 89
imp 6269 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
spec 6280 1 1374
imp 867 6124
imp 1045 6284
all 6285
all 6286
imp 6287 89
imp 6110 6288
imp 6289 89
spec 6090 17 1374
mp 6110 1374 1374
= 378 5171
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 5169 6297
imp 6298 89
= 127 5171
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 5169 6304
imp 6305 89
imp 6299 6306
imp 4317 6307
= 378 827
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 825 6313
imp 6314 89
imp 6191 6315
imp 1390 6316
all 6317
spec 6318 5 1374
spec 6308 1 6319
mp 1045 6320 1374
* 293 858
s 6322
= 7 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 5
= 1282 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
imp 6336 6299
imp 4317 6337
imp 5272 6191
imp 1390 6339
all 6340
spec 6341 5 1374
spec 6338 1 6342
mp 1045 6343 1374
mp 867 6344 1374
mp 6117 6321 6345
intro 6346
intro 6347
gen 6348
gen 6349
mp 6287 6292 6350
intro 6351
mp 6290 6291 6352
intro 6353
mp 6092 6283 6354
intro 6355
intro 6356
mp 6128 1374 1374
intro 6358
intro 6359
mp 6130 1374 6360
intro 6361
dne 6362
mp 6128 6357 6363
intro 6364
intro 6292
intro 6366
mp 6130 1374 6367
intro 6368
dne 6369
mp 6110 6365 6370
intro 6371
mp 6131 6372 1374
mp 6282 1374 6373
intro 6374
gen 6375
mp 6133 6257 6376
intro 6377
dne 6378
mp 6095 1374 6379
intro 6380
gen 6381
mp 5996 6082 6382
intro 6383
dne 6384
intro 6385
mp 5952 1374 1374
intro 6387
intro 6388
mp 5954 1374 6389
intro 6390
dne 6391
mp 5952 6386 6392
intro 6393
mp 5946 1374 1374
intro 6395
intro 6396
mp 5954 1374 6397
intro 6398
dne 6399
mp 5946 6394 6400
intro 6401
mp 5955 1374 1374
intro 6403
intro 6404
mp 5957 1374 6405
intro 6406
dne 6407
mp 5955 6402 6408
intro 6409
mp 358 1374 1374
intro 6411
intro 6412
mp 5957 1374 6413
intro 6414
dne 6415
mp 358 6410 6416
intro 6417
mp 5958 6418 1374
mp 5990 1374 6419
intro 6420
gen 6421
mp 5960 5977 6422
intro 6423
dne 6424
gen 6425
gen 6426
gen 6427
gen 6428
mp 851 5943 6429
intro 6430
= 169 127
imp 6432 89
all 6433
imp 6434 89
imp 834 6124
imp 6435 6436
all 6437
all 6438
imp 6439 89
all 6440
imp 6441 89
imp 326 6442
all 6443
= 25 17
imp 6445 89
all 6446
imp 6447 89
spec 6443 5 1374
spec 92 5 1374
mp 6448 6449 6450
intro 6451
= 169 295
imp 6453 89
all 6454
imp 6455 89
imp 6456 6436
all 6457
all 6458
imp 6459 89
all 6460
imp 6461 89
imp 581 6462
imp 6443 6463
all 6464
= 2 17
imp 6466 89
all 6467
imp 6468 89
imp 377 806
all 6470
all 6471
imp 6472 89
all 6473
imp 6474 89
imp 6469 6475
ind 6443
= 0 261
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 259 6482
imp 6483 89
imp 4888 6484
imp 377 6485
all 6486
all 6487
spec 6473 0 1374
= 169 17
imp 6490 89
all 6491
imp 6492 89
spec 181 5 1374
= 294 0
imp 6495 89
all 6496
imp 6497 89
imp 97 4325
imp 6498 6499
spec 4338 0 4339
spec 6500 5 6501
mp 377 6502 1374
spec 97 5 1374
mp 6469 6503 6504
mp 6493 6494 6505
intro 6506
dne 6507
intro 6508
intro 6509
gen 6510
gen 6511
mp 6488 6489 6512
intro 6513
intro 6514
mp 6476 6477 6515
mp 326 1374 1374
= 169 719
imp 6518 89
all 6519
imp 6520 89
imp 867 692
imp 6521 6522
all 6523
all 6524
imp 6525 89
all 6526
imp 6527 89
imp 5178 89
all 6529
imp 834 89
all 6531
imp 6532 89
= 858 261
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 259 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
all 6543
spec 494 378 1374
spec 6544 127 6545
spec 6533 5 6546
imp 5249 6198
imp 927 6548
all 6549
all 6550
imp 6551 89
all 6552
imp 6553 89
* 295 378
s 6555
= 169 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 17
= 5 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
imp 6315 6198
imp 253 6570
all 6571
all 6572
imp 6573 89
imp 6569 6574
imp 6575 89
imp 6576 89
all 6577
= 59 249
imp 6579 89
all 6580
imp 6581 89
imp 1329 6582
imp 358 6583
all 6584
* 719 249
s 6586
= 169 6587
imp 6588 89
all 6589
imp 6590 89
* 1 6587
+ 6592 17
= 5 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 6591 6598
imp 6599 89
= 249 860
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 857 6605
imp 6606 89
= 112 860
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 857 6612
imp 6613 89
imp 6607 6614
imp 1045 6615
all 6616
all 6617
imp 6618 89
imp 6600 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 1329 6624
imp 6585 6625
imp 1259 6626
= 59 676
imp 6628 89
all 6629
imp 6630 89
imp 326 6631
imp 358 6632
all 6633
= 5 5770
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 5769 6639
imp 6640 89
= 676 5242
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 5240 6646
imp 6647 89
= 112 5242
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 5240 6653
imp 6654 89
imp 6648 6655
imp 669 6656
all 6657
all 6658
imp 6659 89
imp 6641 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 1442 6665
imp 6634 6666
imp 1495 6667
all 6668
= 269 678
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 675 6674
imp 6675 89
imp 6676 692
imp 669 6677
all 6678
all 6679
imp 6680 89
imp 665 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 326 6686
imp 658 6687
imp 651 6688
all 6689
all 6690
spec 708 5 1374
spec 6691 112 6692
spec 6669 17 6693
spec 6627 1 6694
mp 518 6695 1374
imp 1559 6582
imp 358 6697
spec 6698 1 1374
mp 358 6699 1374
= 128 249
imp 6701 89
all 6702
imp 6703 89
imp 6000 108
imp 1585 6705
spec 125 1 1374
spec 124 112 6707
spec 6706 378 6708
mp 522 6709 1374
mp 6704 6710 1374
mp 1442 6700 6711
intro 6712
intro 6713
gen 6714
mp 529 6696 6715
= 1496 127
imp 6717 89
all 6718
imp 6719 89
imp 4321 108
imp 5389 6721
spec 124 249 6707
spec 6722 112 6723
* 295 676
s 6725
= 7 6726
imp 6727 89
all 6728
imp 6729 89
* 1 6726
+ 6731 5
= 269 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6730 6737
imp 6738 89
imp 6739 1656
= 8 858
imp 6741 89
all 6742
imp 6743 89
imp 867 6744
all 6745
= 8 1282
imp 6747 89
all 6748
imp 6749 89
imp 5758 6750
all 6751
all 6752
spec 713 249 1374
spec 6753 378 6754
spec 6746 17 6755
spec 6740 1 6756
mp 5178 6757 1374
mp 1559 6724 6758
mp 6720 6759 1374
mp 522 6716 6760
imp 5272 6614
imp 2462 6762
all 6763
all 6764
imp 6765 89
all 6766
imp 6767 89
spec 6766 1 1374
= 5 378
imp 6770 89
= 294 676
imp 6772 89
all 6773
imp 6774 89
= 249 5871
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 5870 6780
imp 6781 89
= 127 5871
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 5870 6787
imp 6788 89
imp 6782 6789
imp 6775 6790
= 378 5242
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 5240 6796
imp 6797 89
imp 6648 6798
imp 1198 6799
all 6800
spec 6801 5 1374
spec 6791 1 6802
mp 253 6803 1374
* 293 1282
s 6805
= 7 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 5
= 1391 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
imp 6819 6782
imp 6775 6820
imp 5296 6648
imp 1198 6822
all 6823
spec 6824 5 1374
spec 6821 1 6825
mp 253 6826 1374
mp 5249 6827 1374
mp 6315 6804 6828
intro 6829
= 25 249
imp 6831 89
all 6832
imp 6833 89
spec 5392 378 5393
spec 5399 378 5400
mp 927 6836 1374
mp 6834 6835 6837
mp 6771 6838 1374
mp 253 6830 6839
mp 6198 1374 6840
intro 6841
* 6 269
s 6843
= 169 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 17
= 127 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
subst 2542 5 378 1374 2550
* 923 858
s 6859
= 7 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 5
= 1282 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
* 1411 269
s 6874
= 7 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 5
= 127 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
= 718 6860
imp 6889 89
all 6890
imp 6891 89
+ 6865 127
= 1282 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
* 1411 1282
s 6901
= 1330 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 378
= 1391 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
= 7 6902
imp 6916 89
all 6917
imp 6918 89
+ 6907 5
= 1391 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 4014
imp 6915 6928
* 1528 1391
s 6930
= 169 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 17
= 1508 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
= 7 6931
imp 6945 89
all 6946
imp 6947 89
+ 6936 5
= 1508 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6956 104
imp 6944 6957
all 6958
* 293 1508
s 6960
= 169 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 17
= 1622 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
= 7 6961
imp 6975 89
all 6976
imp 6977 89
+ 6966 5
= 1622 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6978 6984
imp 6985 89
imp 6986 104
imp 6974 6987
all 6988
all 6989
= 1710 620
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 618 6995
imp 6996 89
= 1710 772
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 771 7002
imp 7003 89
imp 7004 104
imp 6997 7005
all 7006
all 7007
all 7008
spec 785 858 1374
spec 7009 269 7010
spec 6990 378 7011
spec 6959 112 7012
spec 6929 1 7013
mp 6900 7014 1374
mp 6873 7015 1374
subst 6888 112 1 7016 1374
intro 7017
* 6 1282
s 7019
= 169 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 17
= 1391 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
= 1 249
refl 378
law 7035
subst 7034 378 5 6858 7036
subst 7033 5 378 7037 1374
mp 6873 7018 7038
subst 6857 378 5 6858 7039
mp 6198 1374 7040
intro 7041
mp 6771 6842 7042
intro 7043
dne 7044
intro 7045
intro 7046
gen 7047
gen 7048
mp 6551 6769 7049
intro 7050
intro 7051
mp 6573 1374 1374
intro 7053
intro 7054
mp 6575 1374 7055
intro 7056
dne 7057
mp 6573 7052 7058
intro 7059
mp 6569 1374 1374
intro 7061
intro 7062
mp 6575 1374 7063
intro 7064
dne 7065
mp 6569 7060 7066
intro 7067
mp 6576 7068 1374
mp 6768 1374 7069
intro 7070
gen 7071
mp 6578 6761 7072
intro 7073
dne 7074
mp 6554 1374 7075
intro 7076
gen 7077
mp 6530 6547 7078
intro 7079
dne 7080
mp 6528 1374 7081
intro 7082
gen 7083
mp 6441 6517 7084
intro 7085
dne 7086
intro 7087
= 25 168
imp 7089 89
all 7090
imp 7091 89
imp 186 108
imp 7092 7093
spec 124 193 6707
spec 7094 17 7095
spec 102 1 1374
mp 102 7096 7097
mp 581 7098 1374
mp 326 7088 7099
intro 7100
intro 7101
gen 7102
mp 6465 6516 7103
mp 6444 6452 7104
intro 7105
intro 7106
intro 7107
gen 7108
gen 7109
gen 7110
gen 7111
mp 819 6431 7112
intro 7113
+ 628 5
= 7115 378
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 771 7120
imp 7121 89
+ 628 17
= 7123 378
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 618 7128
imp 7129 89
= 294 6556
imp 7131 89
all 7132
imp 7133 89
* 6556 1
+ 7135 112
= 7136 249
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
= 7 6556
imp 7144 89
all 7145
imp 7146 89
+ 7135 5
= 7148 249
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 7155 3817
imp 7143 7156
* 6587 1
+ 7158 17
= 7159 676
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 6591 7164
imp 7165 89
= 7 6587
imp 7167 89
all 7168
imp 7169 89
+ 7158 5
= 7171 676
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7170 7176
imp 7177 89
imp 7178 104
imp 7166 7179
all 7180
= 742 269
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 741 7186
imp 7187 89
= 463 269
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 461 7193
imp 7194 89
imp 7195 104
imp 7188 7196
all 7197
all 7198
spec 761 127 1374
spec 7199 254 7200
spec 7181 5 7201
spec 7157 1 7202
+ 6561 5
= 249 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7147 7209
imp 7210 89
imp 7211 7155
* 671 1
+ 7213 5
= 7214 676
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 675 7219
imp 7220 89
imp 685 7221
all 7222
= 269 261
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 259 7228
imp 7229 89
= 477 269
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 259 7235
imp 7236 89
imp 7230 7237
all 7238
all 7239
spec 766 127 1374
spec 7240 112 7241
spec 7223 17 7242
spec 7212 5 7243
mp 627 7244 1374
mp 7130 7203 7245
spec 7212 1 7243
mp 779 7247 1374
mp 7122 7246 7248
intro 7249
intro 7250
gen 7251
gen 7252
gen 7253
gen 7254
gen 7255
mp 786 7114 7256
intro 7257
mp 259 1374 1374
intro 7259
intro 7260
mp 267 1374 7261
intro 7262
dne 7263
mp 259 1374 7264
mp 265 1374 1374
intro 7266
intro 7267
mp 267 1374 7268
intro 7269
dne 7270
spec 7125 1 1374
* 586 5
+ 7273 17
= 7274 1
= 1 378
refl 127
law 7277
subst 7276 127 261 1374 7278
= 7274 42
= 628 619
spec 66 255 1374
spec 7281 1 7282
refl 477
law 7284
subst 7280 476 260 7283 7285
subst 7275 261 127 7279 7286
mp 478 7272 7287
intro 7288
mp 7127 1374 7289
intro 7290
gen 7291
mp 264 7271 7292
intro 7293
dne 7294
mp 481 7265 7295
intro 7296
intro 7297
gen 7298
gen 7299
gen 7300
gen 7301
mp 767 7258 7302
intro 7303
imp 728 89
all 7305
+ 296 17
= 724 7307
+ 1 127
= 7309 3458
= 127 112
imp 7310 7311
= 3437 13
= 378 5
imp 7313 7314
all 7315
spec 46 112 1374
spec 7316 17 7317
spec 7312 296 7318
+ 4128 127
= 7320 1
= 249 1
* 719 1
+ 7323 112
+ 4128 112
= 7324 7325
imp 326 3817
imp 121 7327
spec 214 5 1374
spec 7328 1 7329
= 294 719
imp 7331 89
all 7332
imp 7333 89
= 718 923
imp 7335 89
all 7336
imp 7337 89
+ 1049 112
= 7339 249
+ 7323 127
= 7341 249
imp 7342 204
imp 7340 7343
imp 7338 7344
= 1330 1411
imp 7346 89
all 7347
imp 7348 89
+ 1202 127
= 7350 676
* 923 1
+ 7352 378
= 7353 676
imp 7354 204
imp 7351 7355
imp 7349 7356
all 7357
= 1443 1528
imp 7359 89
all 7360
imp 7361 89
+ 1412 378
= 7363 269
* 1411 1
+ 7365 17
= 7366 269
imp 7367 204
imp 7364 7368
imp 7362 7369
all 7370
all 7371
= 718 2326
imp 7373 89
all 7374
imp 7375 89
+ 1529 112
= 7377 858
* 1528 1
+ 7379 17
= 7380 858
imp 7381 204
imp 7378 7382
imp 7376 7383
all 7384
all 7385
all 7386
= 724 1282
= 727 1282
imp 7389 204
imp 7388 7390
imp 723 7391
all 7392
all 7393
all 7394
all 7395
spec 736 378 1374
spec 7396 127 7397
spec 7387 17 7398
spec 7372 112 7399
spec 7358 1 7400
spec 7345 5 7401
mp 7334 7402 1374
mp 728 7403 1374
mp 725 7404 1374
mp 108 7330 7405
= 1330 923
imp 7407 89
all 7408
imp 7409 89
= 7320 249
= 7324 249
imp 7412 326
imp 7411 7413
imp 7410 7414
= 1443 1411
imp 7416 89
all 7417
imp 7418 89
+ 1202 378
= 7420 676
+ 7352 127
= 7422 676
imp 7423 204
imp 7421 7424
imp 7419 7425
all 7426
= 1560 1528
imp 7428 89
all 7429
imp 7430 89
+ 1412 249
= 7432 269
imp 7433 7368
imp 7431 7434
all 7435
all 7436
spec 7387 112 7398
spec 7437 17 7438
spec 7427 5 7439
spec 7415 1 7440
mp 723 7441 1374
mp 725 7442 1374
mp 728 7443 1374
mp 204 7406 7444
subst 2542 5 1 7445 2550
subst 1809 1 5 7446 1928
refl 7307
law 7448
subst 7326 5 1 7447 7449
= 1 7339
refl 727
law 7452
subst 7451 727 378 1374 7453
subst 7322 727 7307 7450 7454
subst 7321 378 7307 7455 1374
mp 7308 7319 7456
mp 4013 1374 7457
intro 7458
gen 7459
mp 7306 1374 7460
intro 7461
dne 7462
mp 37 1374 7463
intro 7464
gen 7465
mp 745 1374 7466
intro 7467
dne 7468
intro 7469
mp 753 1374 1374
intro 7471
intro 7472
mp 755 1374 7473
intro 7474
dne 7475
mp 753 7470 7476
intro 7477
mp 461 1374 1374
intro 7479
intro 7480
mp 755 1374 7481
intro 7482
dne 7483
mp 461 7478 7484
intro 7485
mp 756 7486 1374
intro 7487
mp 746 1374 1374
intro 7489
intro 7490
mp 748 1374 7491
intro 7492
dne 7493
mp 746 7488 7494
intro 7495
mp 741 1374 1374
intro 7497
intro 7498
mp 748 1374 7499
intro 7500
dne 7501
mp 741 7496 7502
intro 7503
mp 749 7504 1374
intro 7505
intro 7506
gen 7507
gen 7508
gen 7509
gen 7510
mp 762 7304 7511
intro 7512
s 7320
+ 7514 1
= 7515 7320
imp 7516 89
all 7517
imp 7518 89
spec 181 724 1374
+ 7339 1
= 7521 7320
imp 7522 89
all 7523
imp 7524 89
= 7515 7339
imp 7526 89
all 7527
imp 7528 89
+ 4496 378
s 7530
+ 7531 1
* 923 17
+ 7533 127
= 7532 7534
imp 7535 89
all 7536
imp 7537 89
+ 7534 1
= 7539 5
imp 7540 89
all 7541
imp 7542 89
= 7532 5
imp 7544 89
all 7545
imp 7546 89
imp 7543 7547
imp 7538 7548
* 1411 127
+ 7550 249
s 7551
+ 7552 1
= 7553 17
imp 7554 89
all 7555
imp 7556 89
= 7553 5
imp 7558 89
all 7559
imp 7560 89
imp 108 7561
imp 7557 7562
all 7563
s 724
spec 125 7565 1374
spec 7564 727 7566
spec 7549 724 7567
+ 4128 719
+ 7569 1
= 7570 7339
imp 7571 89
all 7572
imp 7573 89
= 7515 7569
imp 7575 89
all 7576
imp 7577 89
+ 4496 923
= 7532 7579
imp 7580 89
all 7581
imp 7582 89
+ 7579 1
= 7584 5
imp 7585 89
all 7586
imp 7587 89
imp 7588 7547
imp 7583 7589
+ 296 295
spec 7564 7591 7566
spec 7590 727 7592
+ 4128 295
+ 7594 1
= 7595 7569
imp 7596 89
all 7597
imp 7598 89
= 7515 7594
imp 7600 89
all 7601
imp 7602 89
+ 4496 719
= 7532 7604
imp 7605 89
all 7606
imp 7607 89
+ 7604 1
= 7609 5
imp 7610 89
all 7611
imp 7612 89
imp 7613 7547
imp 7608 7614
+ 296 293
spec 7564 7616 7566
spec 7615 7591 7617
= 7565 7616
= 7514 1
imp 7620 7547
spec 110 7565 1374
spec 7621 7616 7622
= 1 7594
addS 296 112
law 7625
refl 7616
law 7627
subst 7624 7616 7565 7626 7628
mp 7619 7623 7629
mp 7603 7618 7630
+ 4128 1
= 7632 4128
imp 7633 89
all 7634
imp 7635 89
+ 4496 1
= 7637 4496
imp 7638 89
all 7639
imp 7640 89
= 1330 5
imp 7642 89
all 7643
imp 7644 89
+ 4496 5
= 7609 7646
imp 7647 89
all 7648
imp 7649 89
imp 7645 7650
imp 7641 7651
+ 7550 1
= 7653 7550
imp 7654 89
all 7655
imp 7656 89
+ 7550 17
+ 7658 1
+ 7550 5
= 7659 7660
imp 7661 89
all 7662
imp 7663 89
imp 108 7664
imp 7657 7665
all 7666
+ 5571 1
= 7668 112
imp 7669 89
all 7670
imp 7671 89
+ 5571 17
+ 7673 1
= 7674 135
imp 7675 89
all 7676
imp 7677 89
imp 108 7678
imp 7672 7679
all 7680
all 7681
spec 144 296 1374
spec 7682 296 7683
spec 7667 293 7684
spec 7652 295 7685
spec 92 296 1374
mp 7636 7686 7687
mp 723 7688 1374
mp 7599 7631 7689
mp 7578 7593 7690
+ 1049 1
= 7692 7339
imp 7693 89
all 7694
imp 7695 89
= 7570 1049
imp 7697 89
all 7698
imp 7699 89
= 7584 7533
imp 7701 89
all 7702
imp 7703 89
+ 7533 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 7588
imp 7704 7710
+ 7550 1411
+ 7712 1
= 7713 17
imp 7714 89
all 7715
imp 7716 89
= 7713 5
imp 7718 89
all 7719
imp 7720 89
imp 108 7721
imp 7717 7722
all 7723
spec 125 7591 1374
spec 7724 726 7725
spec 7711 727 7726
* 719 168
+ 7728 1
= 7729 1049
imp 7730 89
all 7731
imp 7732 89
= 7570 7728
imp 7734 89
all 7735
imp 7736 89
* 923 293
= 7584 7738
imp 7739 89
all 7740
imp 7741 89
+ 7738 1
= 7743 5
imp 7744 89
all 7745
imp 7746 89
imp 7747 7588
imp 7742 7748
* 295 6
spec 7724 7750 7725
spec 7749 726 7751
= 7591 7750
= 7569 1
imp 7754 7588
spec 110 7591 1374
spec 7755 7750 7756
= 1 7728
mulS 295 5
law 7759
refl 7750
law 7761
subst 7758 7750 7591 7760 7762
mp 7753 7757 7763
mp 7737 7752 7764
= 7743 1202
imp 7766 89
all 7767
imp 7768 89
imp 4325 7769
imp 4495 7770
= 1560 1411
imp 7772 89
all 7773
imp 7774 89
* 1411 17
+ 7776 1
= 7777 1412
imp 7778 89
all 7779
imp 7780 89
imp 108 7781
imp 7775 7782
all 7783
= 1657 112
imp 7785 89
all 7786
imp 7787 89
* 1528 17
+ 7789 1
= 7790 148
imp 7791 89
all 7792
imp 7793 89
imp 108 7794
imp 7788 7795
all 7796
all 7797
spec 157 295 1374
spec 7798 295 7799
spec 7784 6 7800
spec 7771 1 7801
mp 4491 7802 4529
mp 186 7803 1374
mp 7733 7765 7804
mp 7700 7727 7805
= 727 727
spec 7694 17 1374
mp 7807 7808 7453
intro 7809
mp 7696 7806 7810
mp 7574 7691 7811
mp 7529 7568 7812
= 727 724
= 7339 1
imp 7815 7543
spec 110 727 1374
spec 7816 724 7817
= 1 7320
refl 724
law 7820
subst 7819 724 378 1374 7821
subst 7815 378 724 7822 1374
mp 7814 7818 7823
mp 7525 7813 7824
mp 7519 7520 7825
intro 7826
imp 204 89
spec 716 1 1374
spec 715 5 7829
mp 7828 7830 1374
mp 186 7827 7831
intro 7832
dne 7833
intro 7834
intro 7835
intro 7836
gen 7837
gen 7838
gen 7839
gen 7840
gen 7841
gen 7842
mp 737 7513 7843
intro 7844
imp 1809 89
spec 210 1 1374
spec 209 5 7847
imp 447 326
spec 206 5 1374
spec 7849 1 7850
mp 200 7851 1374
mp 204 7848 7852
imp 3817 121
spec 110 5 1374
spec 7854 1 7855
subst 1809 1 5 1374 1928
mp 104 7856 7857
mp 108 1374 7858
intro 7859
mp 7846 7853 7860
intro 7861
gen 7862
gen 7863
mp 717 7845 7864
intro 7865
+ 5 260
= 7867 127
spec 1583 260 1374
* 5 586
+ 17 7870
= 7871 1
= 25 42
spec 15 5 1374
spec 7873 260 7874
subst 7872 261 127 7279 7875
mp 7868 7869 7876
intro 7877
mp 1585 1374 7878
intro 7879
gen 7880
mp 264 7271 7881
intro 7882
dne 7883
intro 7884
gen 7885
gen 7886
gen 7887
gen 7888
mp 714 7866 7889
intro 7890
= 7 127
imp 7892 89
all 7893
imp 7894 89
* 6 378
s 7896
* 7897 1
* 6556 17
s 7899
= 7898 7900
imp 7901 89
all 7902
imp 7903 89
imp 7895 7904
all 7905
imp 7906 89
all 7907
imp 204 526
imp 358 7909
all 7910
* 6 249
s 7912
* 7913 1
* 5165 17
s 7915
= 7914 7916
imp 7917 89
all 7918
imp 7919 89
imp 581 7920
all 7921
imp 7922 89
all 7923
imp 7924 89
imp 7911 7925
imp 518 7926
spec 600 17 1374
spec 7927 5 7928
mp 651 7929 1374
mp 658 7930 1374
+ 6561 112
= 5 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7134 7937
imp 7938 89
imp 834 6198
imp 253 7940
all 7941
all 7942
imp 7943 89
imp 7939 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
s 7273
* 585 378
+ 7951 17
* 7950 7952
+ 378 7953
= 7954 620
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 618 7959
imp 7960 89
* 6587 112
s 7962
* 6586 676
+ 7964 127
* 7963 7965
+ 676 7966
= 7967 678
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 675 7972
imp 7973 89
imp 685 7974
imp 669 7975
all 7976
all 7977
imp 7978 89
imp 7961 7979
imp 7980 89
s 476
* 254 127
+ 7983 5
* 7982 7984
+ 127 7985
spec 7947 7986 1374
= 25 585
imp 7988 89
all 7989
imp 7990 89
imp 121 5398
spec 175 5 1374
spec 7992 254 7993
= 128 585
imp 7995 89
all 7996
imp 7997 89
= 25 127
imp 7999 89
all 8000
imp 8001 89
= 113 378
imp 8003 89
all 8004
imp 8005 89
imp 6000 121
imp 8006 8007
spec 1988 112 1989
spec 8008 254 8009
mp 8002 8010 1374
+ 5063 1
= 8012 585
imp 8013 89
all 8014
imp 8015 89
= 128 5063
imp 8017 89
all 8018
imp 8019 89
* 51 378
= 1273 8021
imp 8022 89
all 8023
imp 8024 89
+ 8021 1
= 8026 5
imp 8027 89
all 8028
imp 8029 89
imp 8030 6000
imp 8025 8031
= 1379 17
imp 8033 89
all 8034
imp 8035 89
imp 108 1792
imp 8036 8037
all 8038
spec 125 112 1374
spec 8039 4624 8040
spec 8032 254 8041
= 112 4624
imp 4014 6000
spec 110 112 1374
spec 8044 4624 8045
= 1 5063
spec 56 112 1374
refl 4624
law 8049
subst 8047 4624 112 8048 8050
mp 8043 8046 8051
mp 8020 8042 8052
= 128 127
imp 8054 89
all 8055
imp 8056 89
= 222 293
imp 8058 89
all 8059
imp 8060 89
= 222 295
imp 8062 89
all 8063
imp 8064 89
= 8026 296
imp 8066 89
all 8067
imp 8068 89
imp 6000 8069
imp 8065 8070
= 222 719
imp 8072 89
all 8073
imp 8074 89
+ 4214 1
= 8076 1049
imp 8077 89
all 8078
imp 8079 89
imp 108 8080
imp 8075 8081
all 8082
= 8076 148
imp 8084 89
all 8085
imp 8086 89
imp 108 8087
imp 651 8088
all 8089
all 8090
spec 157 51 1374
spec 8091 168 8092
spec 8083 112 8093
spec 8071 112 8094
spec 414 17 1374
mp 8061 8095 8096
spec 92 112 1374
mp 8057 8097 8098
mp 8016 8053 8099
mp 7998 8011 8100
mp 7991 7994 8101
mp 618 1374 8102
* 1 7984
+ 8104 127
* 8105 255
+ 8106 5
= 7986 8107
spec 7956 8105 1374
s 628
* 8110 7952
+ 378 8111
* 1 7952
+ 8113 378
* 8114 586
+ 8115 17
= 8112 8116
s 7135
* 6555 249
+ 8119 5
* 8118 8120
+ 249 8121
* 1 8120
+ 8123 249
* 8124 6556
+ 8125 5
= 8122 8126
all 8127
s 7158
* 6586 17
+ 8130 5
* 8129 8131
+ 17 8132
* 1 8131
+ 8134 17
* 8135 6587
+ 8136 5
= 8133 8137
all 8138
all 8139
spec 613 254 1374
spec 8140 127 8141
spec 8128 5 8142
spec 8117 1 8143
mp 8108 8109 8144
intro 8145
mp 7958 8103 8146
intro 8147
mp 7961 1374 8148
= 7213 7966
imp 8150 89
all 8151
imp 8152 89
* 5733 1
= 8154 5
imp 8155 89
all 8156
imp 8157 89
+ 269 5
= 8159 5770
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 5769 8164
imp 8165 89
imp 8158 8166
imp 5777 8167
+ 8119 112
* 7900 8169
= 169 5779
imp 8171 89
all 8172
imp 8173 89
+ 5784 17
= 858 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8174 8180
imp 8181 89
* 5779 1
= 8183 5
imp 8184 89
all 8185
imp 8186 89
+ 858 5
= 8188 8175
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8174 8193
imp 8194 89
imp 8187 8195
imp 8182 8196
all 8197
= 169 6323
imp 8199 89
all 8200
imp 8201 89
+ 6328 17
= 1282 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
* 6323 1
= 8211 5
imp 8212 89
all 8213
imp 8214 89
+ 1282 5
= 8216 8203
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8202 8221
imp 8222 89
imp 8215 8223
imp 8210 8224
all 8225
all 8226
= 1391 620
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 618 8232
imp 8233 89
+ 1391 5
= 8235 620
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 618 8240
imp 8241 89
imp 632 8242
imp 8234 8243
all 8244
all 8245
all 8246
spec 646 249 1374
spec 8247 378 8248
spec 8227 5 8249
spec 8198 1 8250
spec 8168 8170 8251
mp 685 8252 1374
= 7213 7963
imp 8254 89
all 8255
imp 8256 89
* 923 676
s 8258
* 8259 127
s 8260
= 8154 8261
imp 8262 89
all 8263
imp 8264 89
* 8261 5
= 8154 8266
imp 8267 89
all 8268
imp 8269 89
imp 8265 8270
= 8183 17
imp 8272 89
all 8273
imp 8274 89
= 8183 69
imp 8276 89
all 8277
imp 8278 89
imp 8275 8279
all 8280
spec 435 7897 1374
spec 8281 7900 8282
spec 8271 8169 8283
* 6 676
s 8285
* 8286 1
= 8287 8261
imp 8288 89
all 8289
imp 8290 89
imp 1797 8291
spec 8292 5 1374
mp 669 8293 1374
mp 8257 8284 8294
mp 8153 8253 8295
intro 8296
intro 8297
gen 8298
gen 8299
mp 7978 8149 8300
intro 8301
mp 7981 7987 8302
intro 8303
mp 7949 1374 8304
intro 8305
gen 8306
mp 7908 7931 8307
intro 8308
dne 8309
intro 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
gen 8316
mp 709 7891 8317
intro 8318
mp 618 1374 1374
intro 8320
intro 8321
mp 626 1374 8322
intro 8323
dne 8324
mp 618 1374 8325
mp 624 1374 1374
intro 8327
intro 8328
mp 626 1374 8329
intro 8330
dne 8331
+ 249 17
= 8333 7932
imp 8334 89
all 8335
imp 8336 89
= 7135 17
imp 8338 89
all 8339
+ 676 112
+ 6592 127
= 8341 8342
imp 8343 89
all 8344
imp 8345 89
* 8 6556
+ 8347 112
= 8333 8348
spec 8344 8 1374
* 18 6587
+ 8351 127
= 3458 8352
* 5 6556
+ 8354 112
= 1 676
refl 249
law 8357
subst 8356 249 8355 1374 8358
* 17 6587
+ 8360 127
+ 8361 1
= 8362 8352
* 6587 5
= 1 8364
refl 7135
law 8366
subst 8365 7135 17 1374 8367
subst 4017 17 7135 8368 4025
+ 8361 8364
= 8370 1
* 127 378
* 1 8372
* 5 8372
+ 379 112
+ 8374 8375
+ 5 8376
+ 2528 8377
+ 8373 8378
+ 1 8379
= 1 8352
= 8352 1
+ 8374 379
+ 5 8383
+ 2528 8384
+ 8373 8385
+ 1 8386
+ 8387 112
* 378 249
* 5 8389
* 17 8389
+ 8391 4015
+ 17 8392
+ 971 8393
+ 8390 8394
+ 5 8395
+ 8396 127
= 8397 1
+ 8386 112
+ 1 8399
+ 8395 127
+ 5 8401
= 8402 8
= 8401 1
+ 8385 112
+ 8373 8405
+ 8394 127
+ 8390 8407
+ 8390 1
= 8408 8409
= 8407 1
+ 8384 112
+ 2528 8412
+ 8393 127
+ 971 8414
+ 971 1
= 8415 8416
= 8414 1
+ 8383 112
+ 5 8419
+ 8392 127
+ 17 8421
= 8422 25
+ 8392 1
+ 4015 1
+ 8391 8425
= 8424 8426
* 249 676
* 112 8428
+ 8429 5
+ 8430 1
+ 8429 8
= 8431 8432
all 8433
spec 23 8374 1374
spec 8434 379 8435
spec 8427 112 8436
refl 8420
law 8438
subst 8423 8419 8376 8437 8439
+ 8393 1
+ 17 8424
= 8441 8442
+ 112 8
= 159 8444
all 8445
spec 23 5 1374
spec 8446 8383 8447
spec 8443 112 8448
subst 8418 8420 8377 8440 8449
refl 8413
law 8451
subst 8417 8412 8377 8450 8452
+ 8394 1
+ 971 8441
= 8454 8455
* 17 676
+ 8457 5
+ 8458 1
+ 8457 8
= 8459 8460
all 8461
spec 23 2528 1374
spec 8462 8384 8463
spec 8456 112 8464
subst 8411 8413 8378 8453 8465
refl 8406
law 8467
subst 8410 8405 8378 8466 8468
+ 8395 1
+ 8390 8454
= 8470 8471
* 17 8428
+ 8473 5
+ 8474 1
+ 8473 8
= 8475 8476
all 8477
spec 23 8373 1374
spec 8478 8385 8479
spec 8472 112 8480
subst 8404 8406 8379 8469 8481
refl 8400
law 8483
subst 8403 8399 8379 8482 8484
+ 8396 1
+ 5 8470
= 8486 8487
spec 23 1 1374
spec 22 8386 8489
spec 8488 112 8490
subst 8398 8400 8380 8485 8491
= 8352 7309
= 8351 1
+ 8372 378
+ 51 8495
* 13 8496
+ 5 17
+ 8389 249
+ 51 8499
* 8498 8500
= 8501 1
+ 8373 2528
+ 1 8503
+ 8504 8384
+ 8390 971
+ 5 8506
+ 8507 8393
= 8508 1
+ 8503 8384
+ 1 8510
+ 8506 8393
+ 5 8512
= 8513 8
+ 8506 1
+ 8390 8416
= 8515 8516
spec 8478 2528 8479
spec 8517 8384 8518
refl 8511
law 8520
subst 8514 8510 8386 8519 8521
+ 8507 1
+ 5 8515
= 8523 8524
spec 22 8503 8489
spec 8525 8384 8526
subst 8509 8511 8387 8522 8527
* 1 8496
* 5 8496
+ 8529 8530
* 5 8500
* 17 8500
+ 8532 8533
= 8534 1
+ 8504 8530
+ 8507 8533
= 8537 8523
= 8533 1
* 5 51
* 5 8495
+ 8540 8541
* 17 51
* 17 8499
+ 8543 8544
= 8545 1
+ 5 8541
+ 17 8544
= 8548 25
+ 8389 1
* 17 8550
+ 8391 70
= 8551 8552
* 112 8
+ 148 424
= 8554 8555
all 8556
spec 74 5 1374
spec 8557 8372 8558
spec 8553 378 8559
refl 8547
law 8561
subst 8549 8541 8383 8560 8562
+ 1 8544
= 8545 8564
refl 8542
law 8566
subst 8565 8540 5 3160 8567
subst 8546 8547 8384 8563 8568
* 17 222
+ 8543 70
= 8570 8571
spec 8557 51 8558
spec 8572 8495 8573
subst 8539 8542 8384 8569 8574
refl 8536
law 8576
subst 8538 8530 8384 8575 8577
+ 1 8533
= 8534 8579
= 8532 1
* 1 8495
+ 52 8582
* 5 8499
+ 8540 8584
= 8585 1
+ 1 8582
+ 5 8584
= 8588 8
* 5 8550
+ 8390 59
= 8590 8591
spec 74 1 1374
spec 73 8372 8593
spec 8592 378 8594
refl 8587
law 8596
subst 8589 8582 8503 8595 8597
+ 1 8584
= 8585 8599
spec 53 1 1374
refl 8583
law 8602
subst 8600 52 1 8601 8603
subst 8586 8587 8504 8598 8604
* 5 222
+ 8540 59
= 8606 8607
spec 73 51 8593
spec 8608 8495 8609
subst 8581 8583 8504 8605 8610
refl 8531
law 8612
subst 8580 8529 8504 8611 8613
subst 8535 8536 8505 8578 8614
* 8498 1
+ 59 70
= 8616 8617
spec 80 1 1374
spec 79 5 8619
spec 8618 8496 8620
subst 8502 8531 8505 8615 8621
subst 8502 8505 8387 8528 8622
* 13 6556
* 8498 6587
= 8625 8616
= 6587 1
+ 8495 51
+ 8499 51
= 8629 1
+ 51 378
+ 8372 8631
+ 8389 222
+ 51 8550
= 8633 8634
+ 8428 8
+ 8428 1
+ 5 8637
= 8636 8638
all 8639
spec 34 8372 1374
spec 8640 51 8641
spec 8635 378 8642
+ 8372 3501
+ 249 51
+ 8389 8645
= 8646 8550
+ 1 249
= 1379 8648
spec 15 378 1374
spec 8649 51 8650
refl 8644
law 8652
subst 8647 3501 8631 8651 8653
+ 8499 1
+ 8389 1379
= 8655 8656
+ 8428 5
+ 8658 1
= 8659 8636
all 8660
spec 23 8372 1374
spec 8661 378 8662
spec 8657 51 8663
subst 8630 8644 8632 8654 8664
subst 8630 8632 8496 8643 8665
s 8495
= 1 8629
+ 8495 0
s 8669
+ 8499 0
s 8671
= 8672 193
add0 8495
law 8674
refl 8670
law 8676
subst 8673 8669 8495 8675 8677
addS 8495 0
law 8679
subst 8630 8670 8667 8678 8680
refl 8628
law 8682
subst 8668 8628 8667 8681 8683
= 6587 193
= 6586 1
* 3487 378
* 8631 249
= 8688 1
+ 378 8372
spec 8649 8372 8650
+ 8021 8372
* 51 249
+ 8693 8389
+ 1 8389
= 8694 8695
spec 56 378 1374
refl 8692
law 8698
subst 8696 8021 378 8697 8699
* 8631 1
+ 55 2593
= 8701 8702
+ 51 5
* 8704 1
+ 55 59
= 8705 8706
all 8707
spec 80 51 1374
spec 8708 127 8709
spec 8703 378 8710
subst 8689 8692 8690 8700 8711
subst 8689 8690 8495 8691 8712
= 6586 3230
= 719 1
= 1 3501
= 3501 1
+ 127 0
s 8718
= 3085 193
add0 127
law 8721
refl 8719
law 8723
subst 8720 8718 127 8722 8724
addS 127 0
law 8726
subst 8717 8719 295 8725 8727
refl 3499
law 8729
subst 8716 3499 295 8728 8730
subst 8715 3499 3487 3504 8731
refl 6555
law 8733
subst 8714 295 3487 8732 8734
subst 8686 8687 8495 8713 8735
refl 6556
law 8737
subst 8685 6555 8495 8736 8738
subst 8627 8667 8628 8684 8739
subst 8627 8628 8496 8666 8740
refl 8624
law 8742
subst 8626 6556 8496 8741 8743
= 8351 6592
spec 7873 1 7874
refl 8347
law 8747
subst 8745 8 13 8746 8748
subst 8494 8624 8497 8744 8749
subst 8494 8497 8387 8623 8750
refl 8348
law 8752
subst 8493 8347 8387 8751 8753
subst 8382 8388 8380 8492 8754
subst 8381 8348 8380 8755 8753
+ 8377 8504
+ 4015 127
+ 8391 8758
+ 17 8759
+ 8760 8507
= 8761 1
+ 2528 8376
+ 8373 8763
+ 1 8764
+ 5 8765
+ 971 8759
+ 8390 8767
+ 5 8768
+ 17 8769
= 8770 1
+ 5 8764
+ 1 8772
+ 17 8768
+ 5 8774
= 8775 8
= 8774 1
+ 5 8763
+ 8373 8778
+ 17 8767
+ 8390 8780
= 8781 8409
+ 17 8416
+ 971 25
= 8783 8784
+ 5 113
= 8444 8786
all 8787
spec 34 5 1374
spec 8788 2528 8789
spec 8785 8376 8790
refl 8779
law 8792
subst 8782 8778 8378 8791 8793
+ 17 8409
+ 8390 25
= 8795 8796
spec 8788 8373 8789
spec 8797 8763 8798
subst 8777 8779 8379 8794 8799
refl 8773
law 8801
subst 8776 8772 8379 8800 8802
spec 8788 1 8789
spec 32 8764 8804
subst 8771 8773 8380 8803 8805
+ 8376 8504
+ 5 8807
+ 8759 8507
+ 17 8809
= 8810 25
= 8809 1
+ 2528 8375
+ 8373 8813
+ 1 8814
+ 8374 8815
+ 971 8758
+ 8390 8817
+ 5 8818
+ 8391 8819
= 8820 1
+ 8374 8814
+ 1 8822
+ 8391 8818
+ 5 8824
= 8825 8
= 8824 1
+ 8374 8813
+ 8373 8828
+ 8391 8817
+ 8390 8830
= 8831 8409
+ 8391 8416
+ 8391 1
+ 971 8834
= 8833 8835
+ 8429 1
+ 5 8837
= 8432 8838
all 8839
spec 34 8374 1374
spec 8840 2528 8841
spec 8836 8375 8842
refl 8829
law 8844
subst 8832 8828 8763 8843 8845
+ 8391 8409
+ 8390 8834
= 8847 8848
spec 8840 8373 8841
spec 8849 8813 8850
subst 8827 8829 8764 8846 8851
refl 8823
law 8853
subst 8826 8822 8764 8852 8854
+ 8391 8
+ 5 8834
= 8856 8857
spec 8840 1 8841
spec 8858 8814 8859
subst 8821 8823 8765 8855 8860
+ 8375 8504
+ 8374 8862
+ 8758 8507
+ 8391 8864
= 8865 8834
= 8864 1
+ 2528 112
+ 8373 8868
+ 1 8869
+ 379 8870
+ 971 127
+ 8390 8872
+ 5 8873
+ 4015 8874
= 8875 1
+ 379 8869
+ 1 8877
+ 4015 8873
+ 5 8879
= 8880 8
= 8879 1
+ 379 8868
+ 8373 8883
+ 4015 8872
+ 8390 8885
= 8886 8409
+ 4015 8416
+ 971 8425
= 8888 8889
+ 4775 8
+ 4775 1
+ 5 8892
= 8891 8893
all 8894
spec 34 379 1374
spec 8895 2528 8896
spec 8890 112 8897
refl 8884
law 8899
subst 8887 8883 8813 8898 8900
+ 4015 8409
+ 8390 8425
= 8902 8903
spec 8895 8373 8896
spec 8904 8868 8905
subst 8882 8884 8814 8901 8906
refl 8878
law 8908
subst 8881 8877 8814 8907 8909
+ 4015 8
+ 5 8425
= 8911 8912
spec 8895 1 8896
spec 8913 8869 8914
subst 8876 8878 8815 8910 8915
+ 112 8504
+ 379 8917
+ 127 8507
+ 4015 8919
= 8920 8425
= 8919 1
+ 112 8503
+ 1 8923
+ 127 8506
+ 5 8925
= 8926 8
= 8925 1
+ 112 2528
+ 8373 8929
+ 127 971
+ 8390 8931
= 8932 8409
= 128 7309
spec 15 112 1374
spec 8934 2528 8935
refl 8930
law 8937
subst 8933 8929 8868 8936 8938
+ 127 8409
+ 8390 128
= 8940 8941
+ 378 8
+ 5 1273
= 8943 8944
all 8945
spec 34 112 1374
spec 8946 8373 8947
spec 8942 2528 8948
subst 8928 8930 8869 8939 8949
refl 8924
law 8951
subst 8927 8923 8869 8950 8952
spec 8946 1 8947
spec 3494 8503 8954
subst 8922 8924 8870 8953 8955
refl 8918
law 8957
subst 8921 8917 8870 8956 8958
+ 8758 1
+ 4015 128
= 8960 8961
+ 4775 5
+ 8963 1
= 8964 8891
all 8965
spec 23 379 1374
spec 8966 112 8967
spec 8962 8504 8968
subst 8867 8918 8871 8959 8969
subst 8867 8871 8815 8916 8970
refl 8863
law 8972
subst 8866 8862 8815 8971 8973
+ 8759 1
+ 8391 8960
= 8975 8976
spec 8434 8375 8435
spec 8977 8504 8978
subst 8812 8863 8816 8974 8979
subst 8812 8816 8765 8861 8980
refl 8808
law 8982
subst 8811 8807 8765 8981 8983
+ 8760 1
+ 17 8975
= 8985 8986
spec 8446 8376 8447
spec 8987 8504 8988
subst 8762 8808 8766 8984 8989
subst 8762 8766 8380 8806 8990
+ 8377 7135
+ 8760 8364
= 8993 8985
= 8364 1
* 8496 1
* 8500 5
= 8997 1
* 8495 1
+ 55 8999
* 8499 5
+ 234 9001
= 9002 1
+ 1 8999
+ 5 9001
= 9005 8
= 9001 1
* 8372 1
+ 9008 2593
* 8389 5
* 249 5
+ 9010 9011
= 9012 1
+ 8373 2593
+ 8390 9011
= 9015 8409
* 249 1
= 9017 3230
spec 66 378 1374
spec 9018 1 9019
refl 9014
law 9021
subst 9016 2593 2528 9020 9022
+ 1 9011
= 9012 9024
= 9010 1
* 127 2528
* 378 971
= 9028 1
* 2505 378
* 379 1
* 5 2593
= 9031 9032
spec 85 127 3360
spec 9033 378 9034
* 2588 378
* 3374 249
= 9037 3230
= 2593 2528
spec 66 127 1374
spec 9039 1 9040
refl 9036
law 9042
subst 9038 2588 2505 9041 9043
= 1 9037
* 9011 1
* 249 59
= 9046 9047
all 9048
spec 86 127 1374
spec 9049 1 9050
spec 3377 378 9051
subst 9045 9036 9027 9052 9043
subst 9029 9036 9030 9044 9053
subst 9029 9030 8373 9035 9054
* 127 2593
* 378 9011
= 9057 2593
refl 9056
law 9059
subst 9058 2593 2528 9020 9060
* 8389 1
* 378 9017
= 9062 9063
spec 9049 378 9050
spec 9064 1 9065
subst 9026 9056 9027 9061 9066
subst 9026 9027 8373 9055 9067
refl 9009
law 9069
subst 9025 9008 8373 9068 9070
subst 9013 9014 8503 9023 9071
* 8499 1
+ 9062 9017
= 9073 9074
* 8658 1
* 8428 1
+ 9077 59
= 9076 9078
all 9079
spec 80 8372 1374
spec 9080 378 9081
spec 9075 1 9082
subst 9007 9009 8503 9072 9083
refl 9004
law 9085
subst 9006 8999 8503 9084 9086
+ 1 9001
= 9002 9088
spec 56 1 1374
refl 9000
law 9091
subst 9089 55 1 9090 9092
subst 9003 9004 8504 9087 9093
* 8500 1
+ 55 9073
= 9095 9096
spec 8708 8495 8709
spec 9097 1 9098
subst 8998 9000 8504 9094 9099
= 8364 64
subst 9101 6556 8496 8741 8367
subst 8995 8996 8504 9100 9102
refl 8992
law 9104
subst 8994 7135 8504 9103 9105
+ 1 8364
= 8370 9107
= 8361 1
= 8361 7309
= 8360 1
= 8360 70
refl 8354
law 9113
subst 9112 6556 8496 8741 9114
subst 9111 8530 8384 8575 9115
refl 8355
law 9117
subst 9110 8354 8384 9116 9118
subst 9109 8412 8377 8450 9119
+ 8355 7135
refl 9121
law 9122
subst 9108 8355 8377 9120 9123
subst 8371 8992 8757 9106 9124
subst 8371 8757 8380 8991 9125
subst 8371 8380 8348 8756 9126
subst 8363 7135 17 8369 9127
subst 8353 8355 249 8359 9128
mp 8349 8350 9129
intro 9130
mp 8346 1374 9131
intro 9132
gen 9133
mp 8340 1374 9134
intro 9135
dne 9136
mp 8337 1374 9137
intro 9138
gen 9139
mp 623 8332 9140
intro 9141
dne 9142
mp 637 8326 9143
intro 9144
intro 9145
intro 9146
gen 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 647 8319 9152
intro 9153
+ 3081 17
* 297 9155
+ 112 9156
= 9157 1
* 5 112
* 1 9159
* 17 112
* 1 9161
* 112 112
* 17 9163
* 1 9164
+ 17 9161
+ 5 9166
+ 9165 9167
+ 9162 9168
+ 9160 9169
+ 64 9170
* 5 9155
+ 9172 112
* 9173 295
+ 9174 17
= 1 9175
= 9175 1
+ 9165 9166
+ 9162 9178
+ 9160 9179
+ 64 9180
+ 9181 5
* 5 17
* 5 4914
* 112 127
* 5 9185
* 127 127
* 112 9187
* 5 9188
+ 112 9185
+ 9189 9190
+ 9186 9191
+ 9184 9192
+ 9183 9193
+ 9194 17
= 9195 1
+ 9180 5
+ 64 9197
+ 9193 17
+ 9183 9199
+ 9183 1
= 9200 9201
= 9199 1
+ 9179 5
+ 9160 9204
+ 9192 17
+ 9184 9206
+ 9184 1
= 9207 9208
= 9206 1
+ 9178 5
+ 9162 9211
+ 9191 17
+ 9186 9213
+ 9186 1
= 9214 9215
= 9213 1
+ 9166 5
+ 9165 9218
+ 9190 17
+ 9189 9220
+ 9189 1
= 9221 9222
= 9220 1
+ 5 9161
+ 17 9225
+ 112 25
+ 17 113
= 9227 9228
spec 3495 5 3496
spec 9229 9161 9230
+ 9161 5
+ 17 9232
+ 9185 17
+ 112 9234
= 9235 113
+ 9185 1
+ 1 9185
= 9237 9238
spec 15 9161 1374
spec 9239 5 9240
refl 9233
law 9242
subst 9236 9232 9225 9241 9243
+ 9190 1
+ 112 9237
= 9245 9246
spec 3514 9161 3515
spec 9247 5 9248
subst 9224 9233 9226 9244 9249
subst 9224 9226 9167 9231 9250
refl 9219
law 9252
subst 9223 9218 9167 9251 9253
+ 9191 1
+ 9189 9245
= 9255 9256
* 378 378
* 127 9258
* 17 9259
+ 9260 5
+ 9261 1
+ 9260 8
= 9262 9263
all 9264
spec 23 9165 1374
spec 9265 9166 9266
spec 9257 5 9267
subst 9217 9219 9168 9254 9268
refl 9212
law 9270
subst 9216 9211 9168 9269 9271
+ 9192 1
+ 9186 9255
= 9273 9274
* 17 8372
+ 9276 5
+ 9277 1
+ 9276 8
= 9278 9279
all 9280
spec 23 9162 1374
spec 9281 9178 9282
spec 9275 5 9283
subst 9210 9212 9169 9272 9284
refl 9205
law 9286
subst 9209 9204 9169 9285 9287
+ 9193 1
+ 9184 9273
= 9289 9290
* 17 931
+ 9292 5
+ 9293 1
+ 9292 8
= 9294 9295
all 9296
spec 23 9160 1374
spec 9297 9179 9298
spec 9291 5 9299
subst 9203 9205 9170 9288 9300
refl 9198
law 9302
subst 9202 9197 9170 9301 9303
+ 9194 1
+ 9183 9289
= 9305 9306
+ 9232 1
+ 9161 8
= 9308 9309
all 9310
spec 23 64 1374
spec 9311 9180 9312
spec 9307 5 9313
subst 9196 9198 9171 9304 9314
= 9175 42
= 9174 1
+ 9162 17
+ 64 9318
* 9319 3431
+ 9186 112
+ 9183 9321
* 9322 3487
= 9323 1
+ 64 9160
+ 9325 9179
+ 9183 9184
+ 9327 1
+ 9183 9208
= 9328 9329
spec 9311 9160 9312
spec 9330 9179 9331
* 64 3431
* 9318 3431
+ 9333 9334
* 9183 3487
* 9321 3487
+ 9336 9337
= 9338 1
+ 9325 9334
+ 9327 9337
= 9341 9328
= 9337 1
+ 9162 9165
+ 9344 9166
+ 9186 9189
+ 9346 1
+ 9186 9222
= 9347 9348
spec 9281 9165 9282
spec 9349 9166 9350
* 9162 3431
* 17 3431
+ 9352 9353
* 9186 3487
* 112 3487
+ 9355 9356
= 9357 1
+ 9344 9353
+ 9346 9356
= 9360 9347
= 9356 1
+ 8543 9161
* 112 51
+ 9364 9185
= 9365 9238
spec 53 17 1374
refl 9363
law 9368
subst 9366 8543 17 9367 9369
* 112 222
+ 9364 424
= 9371 9372
* 127 8
+ 2663 2588
= 9374 9375
all 9376
spec 74 17 1374
spec 9377 51 9378
spec 9373 112 9379
subst 9362 9363 9166 9370 9380
refl 9359
law 9382
subst 9361 9353 9166 9381 9383
+ 1 9356
= 9357 9385
= 9355 1
* 9162 51
* 9162 112
+ 9388 9389
* 9186 51
* 9186 127
+ 9391 9392
= 9393 1
+ 9162 9389
+ 9186 9392
= 9396 9215
= 9392 1
* 9161 112
* 1 9399
* 9185 127
* 5 9401
= 9402 59
* 9185 1
* 112 2588
= 9404 9405
all 3373
spec 86 17 1374
spec 9407 112 9408
spec 9406 112 9409
refl 9400
law 9411
subst 9403 9399 9164 9410 9412
* 9186 1
* 5 9404
= 9414 9415
spec 85 9161 3360
spec 9416 112 9417
subst 9398 9400 9165 9413 9418
refl 9395
law 9420
subst 9397 9389 9165 9419 9421
+ 1 9392
= 9393 9423
spec 53 9162 1374
refl 9390
law 9426
subst 9424 9388 9162 9425 9427
subst 9394 9395 9344 9422 9428
* 9186 222
+ 9391 9414
= 9430 9431
* 9276 8
* 9276 5
* 9276 1
+ 9434 9435
= 9433 9436
all 9437
spec 74 9162 1374
spec 9438 51 9439
spec 9432 112 9440
subst 9387 9390 9344 9429 9441
refl 9354
law 9443
subst 9386 9352 9344 9442 9444
subst 9358 9359 9345 9384 9445
* 9321 1
+ 9414 424
= 9447 9448
* 9277 1
+ 9435 59
= 9450 9451
all 9452
spec 80 9162 1374
spec 9453 17 9454
spec 9449 3431 9455
subst 9343 9354 9345 9446 9456
subst 9343 9345 9179 9351 9457
refl 9340
law 9459
subst 9342 9334 9179 9458 9460
+ 1 9337
= 9338 9462
= 9336 1
* 64 51
* 64 112
+ 9465 9466
* 9183 51
* 9183 127
+ 9468 9469
= 9470 1
+ 64 9466
+ 9183 9469
= 9473 9201
* 9183 1
* 5 70
= 9475 9476
spec 85 5 3360
spec 9477 112 9478
refl 9472
law 9480
subst 9474 9466 9160 9479 9481
+ 1 9469
= 9470 9483
spec 53 64 1374
refl 9467
law 9486
subst 9484 9465 64 9485 9487
subst 9471 9472 9325 9482 9488
* 9183 222
+ 9468 9475
= 9490 9491
* 9161 8
* 9161 5
* 9161 1
+ 9494 9495
= 9493 9496
all 9497
spec 74 64 1374
spec 9498 51 9499
spec 9492 112 9500
subst 9464 9467 9325 9489 9501
refl 9335
law 9503
subst 9463 9333 9325 9502 9504
subst 9339 9340 9326 9461 9505
* 9322 1
+ 9475 9447
= 9507 9508
* 9232 1
+ 9495 59
= 9510 9511
all 9512
spec 80 64 1374
spec 9513 9318 9514
spec 9509 3431 9515
subst 9324 9335 9326 9506 9516
subst 9324 9326 9181 9332 9517
* 9319 293
* 9322 295
= 9520 9507
= 295 1
spec 8934 51 8935
= 1 3499
= 3499 1
= 8719 193
add0 112
law 9527
refl 3466
law 9529
subst 9526 3193 112 9528 9530
addS 112 0
law 9532
subst 9525 3466 293 9531 9533
refl 3462
law 9535
subst 9524 3462 293 9534 9536
subst 9522 3462 3431 9523 9537
refl 9519
law 9539
subst 9521 293 3431 9538 9540
* 1 295
= 9174 9542
= 9173 1
+ 64 9162
+ 9545 17
+ 9183 9186
+ 9547 1
+ 9183 9215
= 9548 9549
spec 9311 9162 9312
spec 9550 17 9551
= 9173 3458
= 9172 1
* 1 9225
* 5 25
+ 9183 59
= 9556 9557
spec 73 5 8593
spec 9558 9161 9559
= 9172 59
= 9155 1
= 9155 42
spec 3364 17 3365
refl 603
law 9565
subst 9563 507 9161 9564 9566
subst 9562 9232 9225 9241 9567
refl 606
law 9569
subst 9561 603 9225 9568 9570
subst 9554 9555 9545 9560 9571
refl 607
law 9573
subst 9553 606 9545 9572 9574
subst 9544 9546 9319 9552 9575
refl 608
law 9577
subst 9543 607 9319 9576 9578
subst 9317 9519 9320 9541 9579
subst 9317 9320 9181 9518 9580
refl 609
law 9582
subst 9316 608 9181 9581 9583
subst 9177 9182 9171 9315 9584
subst 9176 609 9171 9585 9583
+ 9165 9225
+ 9162 9587
+ 9160 9588
+ 64 9589
+ 17 9590
+ 17 9185
+ 9189 9592
+ 9186 9593
+ 9184 9594
+ 9183 9595
+ 112 9596
= 9597 1
+ 17 9589
+ 64 9599
+ 112 9595
+ 9183 9601
= 9602 9201
= 9601 1
+ 17 9588
+ 9160 9605
+ 112 9594
+ 9184 9607
= 9608 9208
= 9607 1
+ 17 9587
+ 9162 9611
+ 112 9593
+ 9186 9613
= 9614 9215
= 9613 1
+ 9165 9226
+ 112 9592
+ 9189 9618
= 9619 9222
refl 9617
law 9621
subst 9620 9226 9167 9231 9622
+ 112 9222
+ 9189 113
= 9624 9625
spec 3495 9165 3496
spec 9626 9225 9627
subst 9616 9617 9168 9623 9628
refl 9612
law 9630
subst 9615 9611 9168 9629 9631
+ 112 9215
+ 9186 113
= 9633 9634
spec 3495 9162 3496
spec 9635 9587 9636
subst 9610 9612 9169 9632 9637
refl 9606
law 9639
subst 9609 9605 9169 9638 9640
+ 112 9208
+ 9184 113
= 9642 9643
spec 3495 9160 3496
spec 9644 9588 9645
subst 9604 9606 9170 9641 9646
refl 9600
law 9648
subst 9603 9599 9170 9647 9649
+ 112 9201
+ 9183 113
= 9651 9652
spec 3495 64 3496
spec 9653 9589 9654
subst 9598 9600 9171 9650 9655
= 9157 113
= 9156 1
+ 1 1076
+ 51 9659
* 9660 9225
+ 5 327
+ 51 9662
* 9663 9592
= 9664 1
+ 9160 9344
+ 64 9666
+ 9225 9667
+ 9184 9346
+ 9183 9669
+ 9592 9670
= 9671 1
+ 9165 9161
+ 9162 9673
+ 9160 9674
+ 64 9675
+ 5 9676
+ 9189 9185
+ 9186 9678
+ 9184 9679
+ 9183 9680
+ 17 9681
= 9682 1
+ 5 9675
+ 64 9684
+ 17 9680
+ 9183 9686
= 9687 9201
= 9686 1
+ 5 9674
+ 9160 9690
+ 17 9679
+ 9184 9692
= 9693 9208
= 9692 1
+ 5 9673
+ 9162 9696
+ 17 9678
+ 9186 9698
= 9699 9215
+ 17 9222
+ 9189 25
= 9701 9702
spec 8788 9165 8789
spec 9703 9161 9704
refl 9697
law 9706
subst 9700 9696 9587 9705 9707
+ 17 9215
+ 9186 25
= 9709 9710
spec 8788 9162 8789
spec 9711 9673 9712
subst 9695 9697 9588 9708 9713
refl 9691
law 9715
subst 9694 9690 9588 9714 9716
+ 17 9208
+ 9184 25
= 9718 9719
spec 8788 9160 8789
spec 9720 9674 9721
subst 9689 9691 9589 9717 9722
refl 9685
law 9724
subst 9688 9684 9589 9723 9725
+ 17 9201
+ 9183 25
= 9727 9728
spec 8788 64 8789
spec 9729 9675 9730
subst 9683 9685 9590 9726 9731
+ 9161 9667
+ 5 9733
+ 9185 9670
+ 17 9735
= 9736 25
= 9735 1
+ 9161 9666
+ 64 9739
+ 9185 9669
+ 9183 9741
= 9742 9201
= 9741 1
+ 9161 9344
+ 9160 9745
+ 9185 9346
+ 9184 9747
= 9748 9208
= 9747 1
+ 9161 9165
+ 9162 9751
+ 9185 9189
+ 9186 9753
= 9754 9215
spec 9239 9165 9240
refl 9752
law 9757
subst 9755 9751 9673 9756 9758
+ 9185 9215
+ 9186 9237
= 9760 9761
+ 8372 8
+ 8372 1
+ 5 9764
= 9763 9765
all 9766
spec 34 9161 1374
spec 9767 9162 9768
spec 9762 9165 9769
subst 9750 9752 9674 9759 9770
refl 9746
law 9772
subst 9749 9745 9674 9771 9773
+ 9185 9208
+ 9184 9237
= 9775 9776
spec 9767 9160 9768
spec 9777 9344 9778
subst 9744 9746 9675 9774 9779
refl 9740
law 9781
subst 9743 9739 9675 9780 9782
+ 9185 9201
+ 9183 9237
= 9784 9785
spec 9767 64 9768
spec 9786 9666 9787
subst 9738 9740 9676 9783 9788
refl 9734
law 9790
subst 9737 9733 9676 9789 9791
+ 9592 1
+ 17 9237
= 9793 9794
spec 8446 9161 8447
spec 9795 9667 9796
subst 9672 9734 9677 9792 9797
subst 9672 9677 9590 9732 9798
* 51 9225
* 9659 9225
+ 9800 9801
* 51 9592
* 9662 9592
+ 9803 9804
= 9805 1
+ 9225 9801
+ 9592 9804
= 9808 9793
= 9804 1
+ 9160 9165
+ 9545 9811
+ 9184 9189
+ 9547 9813
= 9814 1
+ 9162 9811
+ 64 9816
+ 9186 9813
+ 9183 9818
= 9819 9201
+ 9186 9208
+ 9184 9215
= 9821 9822
+ 9276 1
+ 5 9824
= 9279 9825
all 9826
spec 34 9162 1374
spec 9827 9160 9828
spec 9823 9165 9829
refl 9817
law 9831
subst 9820 9816 9666 9830 9832
spec 9550 9811 9551
subst 9815 9817 9667 9833 9834
* 1076 9225
+ 9555 9836
* 5 9592
* 327 9592
+ 9838 9839
= 9840 1
+ 9545 9836
+ 9547 9839
= 9843 9548
= 9839 1
* 1076 5
* 1076 9161
+ 9846 9847
* 327 17
* 327 9185
+ 9849 9850
= 9851 1
+ 9160 9847
+ 9184 9850
= 9854 9208
= 9850 1
* 112 9161
* 1 9857
* 127 9185
* 5 9859
= 9860 59
= 9859 1
* 507 112
* 3081 127
= 9864 2505
refl 9863
law 9866
subst 9865 507 9161 9564 9867
= 1 9864
* 3081 1
* 127 424
= 9870 9871
spec 3378 17 3379
spec 9872 112 9873
subst 9869 9863 9857 9874 9867
subst 9862 9863 9399 9868 9875
subst 9862 9399 9164 9410 9876
refl 9858
law 9878
subst 9861 9857 9164 9877 9879
spec 3359 9161 3361
subst 9856 9858 9165 9880 9881
refl 9853
law 9883
subst 9855 9847 9165 9882 9884
+ 1 9850
= 9851 9886
= 9849 1
* 1 148
* 5 146
= 9890 59
spec 3364 5 3365
refl 9889
law 9893
subst 9891 148 9159 9892 9894
spec 3359 5 3361
subst 9888 9889 9160 9895 9896
refl 9848
law 9898
subst 9887 9846 9160 9897 9899
subst 9852 9853 9811 9885 9900
* 327 25
+ 9849 3357
= 9902 9903
* 17 378
* 9905 8
* 9905 5
* 9905 1
+ 9907 9908
= 9906 9909
all 9910
spec 74 1076 1374
spec 9911 5 9912
spec 9904 9161 9913
subst 9845 9848 9811 9901 9914
refl 9842
law 9916
subst 9844 9836 9811 9915 9917
+ 1 9839
= 9840 9919
refl 9837
law 9921
subst 9920 9555 9545 9560 9922
subst 9841 9842 9812 9918 9923
* 9662 1
+ 59 3357
= 9925 9926
spec 79 1076 8619
spec 9927 9225 9928
subst 9810 9837 9812 9924 9929
subst 9810 9812 9667 9835 9930
refl 9807
law 9932
subst 9809 9801 9667 9931 9933
+ 1 9804
= 9805 9935
= 9803 1
* 51 9161
+ 234 9938
* 51 9185
+ 4214 9940
= 9941 1
+ 5 9938
+ 17 9940
= 9944 25
spec 56 9161 1374
refl 9943
law 9947
subst 9945 9938 9161 9946 9948
+ 1 9940
= 9941 9950
spec 56 5 1374
refl 9939
law 9953
subst 9951 234 5 9952 9954
subst 9942 9943 9225 9949 9955
* 51 25
+ 4214 55
= 9957 9958
* 51 8
+ 234 55
= 9960 9961
all 9962
spec 74 51 1374
spec 9963 5 9964
spec 9959 9161 9965
subst 9937 9939 9225 9956 9966
refl 9802
law 9968
subst 9936 9800 9225 9967 9969
subst 9806 9807 9668 9934 9970
* 9663 1
+ 55 9925
= 9972 9973
spec 8708 9659 8709
spec 9974 9225 9975
subst 9665 9802 9668 9971 9976
subst 9665 9668 9590 9799 9977
* 9660 603
* 9663 9155
= 9980 9972
refl 9979
law 9982
subst 9981 603 9225 9568 9983
* 1 9155
= 9156 9985
= 297 1
+ 9659 51
+ 9662 51
= 9989 1
+ 51 1076
+ 1 9991
+ 5 222
+ 51 8
= 9993 9994
spec 34 1 1374
spec 33 51 9996
spec 9995 1076 9997
+ 1076 51
+ 1 9999
+ 327 51
+ 5 10001
= 10002 8
+ 327 1
+ 1 327
= 10004 10005
spec 15 1076 1374
spec 10006 51 10007
refl 10000
law 10009
subst 10003 9999 9991 10008 10010
+ 9662 1
+ 5 10004
= 10012 10013
spec 22 1076 8489
spec 10014 51 10015
subst 9990 10000 9992 10011 10016
subst 9990 9992 9660 9998 10017
s 9659
= 1 9989
+ 9659 0
s 10021
+ 9662 0
s 10023
= 10024 193
add0 9659
law 10026
refl 10022
law 10028
subst 10025 10021 9659 10027 10029
addS 9659 0
law 10031
subst 9990 10022 10019 10030 10032
refl 9988
law 10034
subst 10020 9988 10019 10033 10035
= 297 193
= 296 1
* 3431 1
* 3487 5
= 10040 1
+ 55 424
+ 234 2663
= 10043 1
+ 1 424
+ 5 2663
= 10046 8
refl 10045
law 10048
subst 10047 424 1076 3366 10049
+ 1 2663
= 10043 10051
refl 10042
law 10053
subst 10052 55 1 9090 10054
subst 10044 10045 9659 10050 10055
* 3487 1
+ 55 2588
= 10057 10058
spec 8708 112 8709
spec 10059 1 10060
subst 10041 10042 9659 10056 10061
= 296 64
refl 462
law 10064
subst 10063 293 3431 9538 10065
subst 10038 10039 9659 10062 10066
refl 602
law 10068
subst 10037 462 9659 10067 10069
subst 9987 10019 9988 10036 10070
subst 9987 9988 9660 10018 10071
refl 604
law 10073
subst 9986 602 9660 10072 10074
subst 9658 9979 9661 9984 10075
subst 9658 9661 9590 9978 10076
refl 605
law 10078
subst 9657 604 9590 10077 10079
subst 9158 9591 9171 9656 10080
subst 9158 9171 609 9586 10081
gen 10082
gen 10083
gen 10084
gen 10085
mp 614 9154 10086
intro 10087
imp 581 7904
all 10089
imp 10090 89
all 10091
imp 10092 89
imp 204 10093
all 10094
spec 10094 1 1374
spec 92 1 1374
mp 92 10096 10097
intro 10098
imp 461 7904
all 10100
imp 10101 89
all 10102
imp 10103 89
imp 537 10104
imp 10094 10105
all 10106
= 7 0
imp 10108 89
all 10109
imp 10110 89
imp 10111 592
all 10112
imp 10113 89
all 10114
imp 10115 89
imp 97 10116
ind 10094
* 6 112
s 10119
* 10120 1
* 255 0
s 10122
= 10121 10123
imp 10124 89
all 10125
imp 10126 89
imp 10111 10127
all 10128
spec 10114 0 1374
spec 181 1 1374
imp 97 186
imp 377 10132
= 294 17
imp 10134 89
all 10135
imp 10136 89
imp 108 4325
imp 10137 10138
all 10139
spec 125 193 1374
spec 10140 0 10141
spec 10133 1 10142
mp 10111 10143 1374
mp 97 10144 1963
mp 180 10131 10145
intro 10146
dne 10147
intro 10148
gen 10149
mp 10129 10130 10150
intro 10151
intro 10152
mp 10117 10118 10153
spec 7094 5 7095
mp 102 10155 7097
mp 537 10156 1374
mp 204 1374 10157
= 7 295
imp 10159 89
all 10160
imp 10161 89
* 6587 17
s 10163
= 7914 10164
imp 10165 89
all 10166
imp 10167 89
imp 10162 10168
all 10169
imp 10170 89
all 10171
imp 10172 89
* 542 5
= 10174 8118
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
= 113 112
imp 10181 89
all 10182
imp 10183 89
* 671 5
= 10185 8129
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 7895 10192
imp 8057 10193
imp 6585 10194
imp 1259 10195
imp 1442 6631
imp 358 10197
all 10198
* 821 5
s 8154
= 10200 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 537 10208
imp 1585 10209
imp 10199 10210
imp 1495 10211
all 10212
= 59 269
imp 10214 89
all 10215
imp 10216 89
imp 522 10217
imp 358 10218
all 10219
* 853 5
* 5853 1
s 10222
= 10221 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 537 10230
imp 533 10231
imp 10220 10232
imp 1613 10233
all 10234
all 10235
spec 558 112 1374
spec 10236 17 10237
spec 10213 17 10238
spec 10196 5 10239
mp 518 10240 1374
mp 529 10241 1374
spec 92 17 1374
mp 10184 10242 10243
mp 875 10244 1374
= 7 719
imp 10246 89
all 10247
imp 10248 89
* 8259 17
s 10250
= 8287 10251
imp 10252 89
all 10253
imp 10254 89
imp 10249 10255
all 10256
imp 10257 89
all 10258
imp 10259 89
= 7 923
imp 10261 89
all 10262
imp 10263 89
* 6844 1
* 6875 17
s 10266
= 10265 10267
imp 10268 89
all 10269
imp 10270 89
imp 10264 10271
all 10272
imp 10273 89
all 10274
imp 10275 89
* 127 10251
+ 10277 17
* 8259 10278
s 10279
= 8287 10280
imp 10281 89
all 10282
imp 10283 89
imp 10249 10284
all 10285
* 17 8118
+ 10287 1
spec 10274 10288 1374
* 853 1
= 10290 5
imp 10291 89
all 10292
imp 10293 89
s 8364
* 7963 10295
* 112 10295
+ 10297 5
* 6587 10298
s 10299
= 1 10280
* 8259 1
s 10302
* 127 10303
+ 10304 1
* 8259 10305
s 10306
* 8261 10303
= 10307 10308
* 6875 1
s 10310
* 5 10311
+ 10312 1
* 6875 10313
s 10314
* 6875 5
s 10316
* 10317 10311
= 10315 10318
all 10319
spec 569 6587 1374
spec 10320 112 10321
spec 10309 5 10322
refl 10300
law 10324
subst 10301 10300 10296 10323 10325
= 1 127
imp 10327 89
* 8261 10251
= 8287 10329
imp 10330 89
all 10331
imp 10332 89
* 6875 378
s 10334
= 10290 10335
imp 10336 89
all 10337
imp 10338 89
* 10335 5
= 10290 10340
imp 10341 89
all 10342
imp 10343 89
imp 10339 10344
= 8211 17
imp 10346 89
all 10347
imp 10348 89
= 8211 69
imp 10350 89
all 10351
imp 10352 89
imp 10349 10353
all 10354
* 193 249
s 10356
spec 435 10357 1374
spec 10355 7963 10358
spec 10345 10295 10359
= 7 378
imp 10361 89
all 10362
imp 10363 89
= 10265 10335
imp 10365 89
all 10366
imp 10367 89
imp 1797 10368
spec 10369 1 1374
spec 209 127 7847
spec 438 1 1374
spec 437 127 10372
mp 10249 10373 1374
mp 1329 10371 10374
mp 10328 10375 1374
mp 10364 10370 10376
mp 8291 10360 10377
mp 10333 1374 10378
intro 10379
* 6875 112
s 10381
* 10335 10382
= 10265 10383
imp 10384 89
all 10385
imp 10386 89
subst 1809 1 127 1374 1928
* 923 269
s 10389
* 10390 1
= 10391 5
imp 10392 89
all 10393
imp 10394 89
* 10295 7963
= 1 10329
* 8261 1
* 1 8261
= 10398 10399
spec 66 7963 1374
spec 10400 10295 10401
refl 10296
law 10403
subst 10397 10296 10396 10402 10404
* 5823 1
= 10406 10251
imp 10407 89
all 10408
imp 10409 89
= 10391 10382
imp 10411 89
all 10412
imp 10413 89
* 10382 5
= 10391 10415
imp 10416 89
all 10417
imp 10418 89
imp 10414 10419
* 1411 858
s 10421
* 10422 1
= 10423 17
imp 10424 89
all 10425
imp 10426 89
= 10423 69
imp 10428 89
all 10429
imp 10430 89
imp 10427 10431
all 10432
spec 435 5794 1374
spec 10433 10295 10434
spec 10420 7963 10435
* 5794 17
= 10437 10295
spec 10408 17 1374
mp 10438 10439 1374
intro 10440
mp 10410 10436 10441
subst 10395 10396 10296 10405 10442
subst 10387 127 1 10388 10443
mp 10333 1374 10444
intro 10445
mp 10328 10380 10446
intro 10447
dne 10448
subst 10294 10296 10300 10326 10449
intro 10450
gen 10451
mp 10286 10289 10452
intro 10453
mp 10276 1374 10454
intro 10455
gen 10456
mp 10177 1374 10457
intro 10458
dne 10459
mp 10260 1374 10460
intro 10461
gen 10462
mp 10180 10245 10463
intro 10464
dne 10465
mp 10173 1374 10466
intro 10467
gen 10468
mp 10092 10158 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
mp 10107 10154 10475
mp 10095 10099 10476
intro 10477
intro 10478
gen 10479
gen 10480
mp 601 10088 10481
intro 10482
s 148
* 17 10484
+ 10485 5
* 112 10486
s 10487
= 10488 1
* 17 17
* 5 10490
* 1 10491
+ 4745 9183
+ 10492 10493
+ 51 10494
s 507
* 10496 10484
= 1 10497
= 10497 1
+ 51 9183
+ 51 4745
* 10500 10501
+ 51 9161
+ 51 9159
* 10503 10504
= 10505 1
+ 10492 9183
+ 10501 10507
* 5 9164
+ 10509 9161
+ 10504 10510
= 10511 1
+ 4745 10507
+ 51 10513
+ 9159 10510
+ 51 10515
= 10516 222
+ 10509 1
+ 9159 10518
+ 9159 1
+ 10509 10520
= 10519 10521
+ 4914 8
+ 4914 1
+ 5 10524
= 10523 10525
all 10526
spec 34 4745 1374
spec 10527 10492 10528
spec 10522 9183 10529
refl 10514
law 10531
subst 10517 10513 10494 10530 10532
+ 10504 1
+ 51 10520
= 10534 10535
+ 8704 1
= 10537 9994
all 10538
spec 23 51 1374
spec 10539 4745 10540
spec 10536 10507 10541
subst 10512 10514 10495 10533 10542
* 51 10501
* 9183 10501
+ 10544 10545
* 51 10504
* 9161 10504
+ 10547 10548
= 10549 1
+ 10501 10545
+ 10504 10548
= 10552 10534
= 10548 1
+ 9183 10492
+ 9161 1
+ 1 9161
= 10556 10557
spec 15 9183 1374
spec 10558 10492 10559
* 9183 4745
+ 9468 10561
* 9161 51
* 9161 9159
+ 10563 10564
= 10565 1
+ 9183 10561
+ 9161 10564
= 10568 10556
= 10564 1
* 1 10490
* 5 10571
* 5 9163
* 17 10573
= 10574 1
* 64 10490
spec 9477 10490 9478
* 59 10490
* 69 9163
* 1 9163
= 10579 10580
= 70 4745
spec 66 5 1374
spec 10582 1 10583
refl 10578
law 10585
subst 10581 59 64 10584 10586
= 1 10579
* 148 1
* 112 59
= 10589 10590
all 10591
spec 86 5 1374
spec 10592 1 10593
spec 84 10490 10594
subst 10588 10578 10572 10595 10586
subst 10575 10578 10576 10587 10596
subst 10575 10576 10492 10577 10597
* 17 4745
* 5 10599
* 112 9159
* 17 10601
= 10602 70
= 10601 1
* 4745 17
* 9159 1
* 5 424
= 10606 10607
spec 85 17 3360
spec 10608 17 10609
* 70 17
* 148 112
= 10612 1076
= 424 1076
spec 66 17 1374
spec 10614 1 10615
refl 10611
law 10617
subst 10613 70 4745 10616 10618
= 1 10612
spec 9407 1 9408
spec 10591 17 10621
subst 10620 10611 10599 10622 10618
subst 10604 10611 10605 10619 10623
subst 10604 10605 10571 10610 10624
refl 10600
law 10626
subst 10603 10599 10571 10625 10627
* 17 424
= 9495 10629
spec 10592 17 10593
spec 10630 4745 10631
subst 10570 10600 10572 10628 10632
subst 10570 10572 10492 10598 10633
refl 10567
law 10635
subst 10569 10561 10492 10634 10636
+ 1 10564
= 10565 10638
spec 53 9183 1374
refl 10562
law 10641
subst 10639 9468 9183 10640 10642
subst 10566 10567 10555 10637 10643
* 9161 222
+ 10563 9495
= 10645 10646
* 9185 8
* 9185 5
+ 10649 9404
= 10648 10650
all 10651
spec 74 9183 1374
spec 10652 51 10653
spec 10647 4745 10654
subst 10554 10562 10555 10644 10655
subst 10554 10555 10507 10560 10656
refl 10551
law 10658
subst 10553 10545 10507 10657 10659
+ 1 10548
= 10549 10661
= 10547 1
* 51 51
* 51 4745
+ 10664 10665
* 51 9159
+ 10664 10667
= 10668 1
+ 51 10665
+ 51 10667
= 10671 222
spec 56 4745 1374
refl 10670
law 10674
subst 10672 10665 4745 10673 10675
+ 1 10667
= 10668 10677
spec 56 51 1374
refl 10666
law 10680
subst 10678 10664 51 10679 10681
subst 10669 10670 10501 10676 10682
* 51 222
+ 10664 55
= 10684 10685
spec 9963 51 9964
spec 10686 4745 10687
subst 10663 10666 10501 10683 10688
refl 10546
law 10690
subst 10662 10544 10501 10689 10691
subst 10550 10551 10508 10660 10692
* 10503 1
+ 55 9495
= 10694 10695
spec 8708 9183 8709
spec 10696 10501 10697
subst 10506 10546 10508 10693 10698
subst 10506 10508 10495 10543 10699
* 10500 560
* 10503 10484
= 10702 10694
= 10484 1
+ 4745 51
+ 1 9159
= 10520 10706
spec 15 4745 1374
spec 10707 51 10708
s 4745
+ 9159 51
= 1 10711
= 10711 1
+ 4745 0
s 10714
+ 9159 0
s 10716
= 10717 193
add0 4745
law 10719
refl 10715
law 10721
subst 10718 10714 4745 10720 10722
addS 4745 0
law 10724
subst 10713 10715 10710 10723 10725
refl 10705
law 10727
subst 10712 10705 10710 10726 10728
= 10484 193
refl 560
law 10731
subst 10730 70 4745 10616 10732
subst 10704 10710 10705 10729 10733
subst 10704 10705 10501 10709 10734
refl 10701
law 10736
subst 10703 560 10501 10735 10737
* 1 10484
= 10497 10739
= 10496 1
+ 9183 51
spec 10558 51 10559
s 9183
+ 9161 51
= 1 10745
= 10745 1
+ 9183 0
s 10748
+ 9161 0
s 10750
= 10751 193
add0 9183
law 10753
refl 10749
law 10755
subst 10752 10748 9183 10754 10756
addS 9183 0
law 10758
subst 10747 10749 10744 10757 10759
refl 10742
law 10761
subst 10746 10742 10744 10760 10762
= 10496 193
spec 10614 5 10615
refl 565
law 10766
subst 10764 69 9183 10765 10767
subst 10741 10744 10742 10763 10768
subst 10741 10742 10500 10743 10769
refl 566
law 10771
subst 10740 565 10500 10770 10772
subst 10499 10701 10502 10738 10773
subst 10499 10502 10495 10700 10774
subst 10498 566 10495 10775 10772
+ 10494 51
+ 9159 9161
+ 10509 10778
+ 10779 51
= 10780 1
+ 51 10493
+ 10492 10782
+ 10509 222
+ 51 10518
= 10784 10785
* 17 9188
+ 10787 8
+ 10787 1
+ 5 10789
= 10788 10790
all 10791
spec 34 10492 1374
spec 10792 51 10793
spec 10786 10493 10794
+ 10493 51
+ 10492 10796
+ 10778 51
+ 10509 10798
= 10799 10518
= 10798 1
+ 4745 10500
+ 9159 222
= 10803 10535
spec 10527 51 10528
spec 10804 9183 10805
+ 4745 10742
+ 9159 10745
= 10808 10520
refl 10807
law 10810
subst 10809 10742 10500 10743 10811
+ 10778 1
+ 9159 10556
= 10813 10814
+ 4914 5
+ 10816 1
= 10817 10523
all 10818
spec 23 4745 1374
spec 10819 9183 10820
spec 10815 51 10821
subst 10801 10807 10802 10812 10822
subst 10801 10802 10782 10806 10823
refl 10797
law 10825
subst 10800 10796 10782 10824 10826
+ 10779 1
+ 10509 10813
= 10828 10829
+ 10787 5
+ 10831 1
= 10832 10788
all 10833
spec 23 10492 1374
spec 10834 10493 10835
spec 10830 51 10836
subst 10781 10797 10783 10827 10837
subst 10781 10783 10495 10795 10838
s 10494
= 1 10780
+ 10494 0
s 10842
+ 10779 0
s 10844
= 10845 193
add0 10494
law 10847
refl 10843
law 10849
subst 10846 10842 10494 10848 10850
addS 10494 0
law 10852
subst 10781 10843 10840 10851 10853
refl 10777
law 10855
subst 10841 10777 10840 10854 10856
= 10488 193
= 10487 1
* 1 9183
+ 10860 5
+ 1 10861
* 17 10862
* 5 9161
+ 10864 17
+ 5 10865
* 112 10866
= 10867 1
* 17 10861
+ 70 10869
* 112 10865
+ 148 10871
= 10872 1
+ 4745 10869
+ 9159 10871
= 10875 10520
= 10871 1
* 17 10860
+ 10878 69
* 112 10864
+ 10880 507
= 10881 1
+ 10492 69
+ 10509 507
= 10884 10518
refl 10883
law 10886
subst 10885 69 9183 10765 10887
+ 1 507
= 10881 10889
= 10880 1
* 17 9183
* 1 10892
* 5 9857
= 10894 59
= 9857 1
* 9183 17
spec 10630 17 10631
* 69 17
= 9863 1076
refl 10899
law 10901
subst 10900 69 9183 10765 10902
= 1 9863
* 507 1
* 112 70
= 10905 10906
spec 9407 5 9408
spec 10907 17 10908
subst 10904 10899 10892 10909 10902
subst 10896 10899 10897 10903 10910
subst 10896 10897 10491 10898 10911
refl 10893
law 10913
subst 10895 10892 10491 10912 10914
* 4745 9183
spec 10608 9183 10609
* 70 9183
* 148 9161
= 10919 9162
refl 10918
law 10921
subst 10920 70 4745 10616 10922
= 1 10919
spec 10591 9183 10621
subst 10924 10918 10878 10925 10922
subst 10891 10918 10916 10923 10926
subst 10891 10916 10893 10917 10927
subst 10891 10893 10492 10915 10928
refl 10879
law 10930
subst 10890 10878 10492 10929 10931
subst 10882 10883 10507 10888 10932
+ 10864 1
* 112 10934
+ 10880 424
= 10935 10936
spec 9377 10860 9378
spec 10937 5 10938
subst 10877 10879 10507 10933 10939
refl 10874
law 10941
subst 10876 10869 10507 10940 10942
+ 1 10871
= 10872 10944
refl 10870
law 10946
subst 10945 70 4745 10616 10947
subst 10873 10874 10513 10943 10948
spec 9377 1 9378
spec 8556 10861 10950
subst 10868 10870 10513 10949 10951
subst 10868 10513 10494 10530 10952
= 10487 424
= 10486 1
+ 10861 1
+ 10865 5
= 10957 1
+ 10860 13
+ 10864 8
+ 5 10934
= 10960 10961
* 17 9185
+ 10963 8
+ 10963 1
+ 5 10965
= 10964 10966
all 10967
spec 34 10860 1374
spec 10968 1 10969
spec 10962 5 10970
+ 10860 8
+ 10864 18
= 10973 10934
refl 10972
law 10975
subst 10974 8 13 8746 10976
+ 10865 1
+ 10864 25
= 10978 10979
+ 10963 5
+ 10981 1
= 10982 10964
all 10983
spec 23 10860 1374
spec 10984 5 10985
spec 10980 1 10986
subst 10958 10972 10959 10977 10987
subst 10958 10959 10862 10971 10988
= 10486 13
= 10485 1
* 5 10501
* 17 10504
= 10993 1
+ 5 10860
spec 7873 10860 7874
* 5 4745
+ 8540 10997
* 17 9159
+ 8543 10999
= 11000 1
+ 5 10997
+ 17 10999
= 11003 25
= 10999 1
* 64 17
spec 9477 17 9478
* 59 17
* 69 112
= 11009 1076
refl 11008
law 11011
subst 11010 59 64 10584 11012
= 1 11009
spec 84 17 10594
subst 11014 11008 10997 11015 11012
subst 11005 11008 11006 11013 11016
subst 11005 11006 10860 11007 11017
refl 11002
law 11019
subst 11004 10997 10860 11018 11020
+ 1 10999
= 11000 11022
refl 10998
law 11024
subst 11023 8540 5 3160 11025
subst 11001 11002 10995 11021 11026
spec 8572 4745 8573
subst 10994 10998 10995 11027 11028
subst 10994 10995 10861 10996 11029
= 10485 70
refl 561
law 11032
subst 11031 560 10501 10735 11033
subst 10991 10992 10861 11030 11034
refl 562
law 11036
subst 10990 561 10861 11035 11037
subst 10955 10956 10862 10989 11038
refl 563
law 11040
subst 10954 562 10862 11039 11041
subst 10859 10863 10494 10953 11042
refl 564
law 11044
subst 10858 563 10494 11043 11045
subst 10489 10840 10777 10857 11046
subst 10489 10777 10495 10839 11047
subst 10489 10495 566 10776 11048
gen 11049
gen 11050
gen 11051
mp 570 10483 11052
intro 11053
* 5165 5
* 5794 1
s 11056
= 11055 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
= 58 378
imp 11065 89
all 11066
spec 6584 193 1374
spec 414 1 1374
mp 414 11068 11069
imp 790 186
imp 6435 11071
spec 10140 17 10141
spec 11072 112 11073
+ 193 5
= 11075 17
spec 579 5 1374
+ 6 17
= 11078 1
+ 51 13
+ 168 5
= 1 11081
= 11081 1
+ 3429 5
= 11084 1
+ 51 18
= 11086 222
refl 9994
law 11088
subst 11087 8 13 8746 11089
+ 3429 1
+ 51 25
= 11091 11092
spec 10539 5 10540
spec 11093 1 11094
subst 11085 9994 11080 11090 11095
= 11081 13
= 168 1
+ 5 51
spec 7873 51 7874
= 1 3457
= 3457 1
+ 5 0
s 11103
= 3465 193
add0 5
law 11106
refl 11104
law 11108
subst 11105 11103 5 11107 11109
addS 5 0
law 11111
subst 11102 11104 6 11110 11112
refl 11099
law 11114
subst 11101 11099 6 11113 11115
subst 11098 11099 8704 11100 11116
refl 7
law 11118
subst 11097 6 8704 11117 11119
subst 11083 10537 11080 11096 11120
subst 11082 7 11080 11121 11119
+ 222 5
spec 10539 1 10540
spec 10538 5 11124
= 11078 42
= 6 1
+ 1 51
spec 15 1 1374
spec 14 51 11129
= 1 11099
= 11099 1
+ 1 0
s 11133
= 11104 193
add0 1
law 11136
refl 11134
law 11138
subst 11135 11133 1 11137 11139
addS 1 0
law 11141
subst 11132 11134 193 11140 11142
refl 11128
law 11144
subst 11131 11128 193 11143 11145
subst 11127 11128 222 11130 11146
refl 11075
law 11148
subst 11126 193 222 11147 11149
subst 11079 11123 11080 11125 11150
subst 11079 11080 7 11122 11151
subst 11079 7 17 1374 11152
mp 11076 11077 11153
intro 11154
mp 581 11074 11155
mp 1468 11156 1374
mp 7895 11070 11157
* 6726 5
s 10406
= 11159 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
* 5165 1
* 5164 5164
* 5164 11169
s 11170
= 11168 11171
imp 11172 89
all 11173
= 222 5164
imp 11175 89
all 11176
imp 11177 89
spec 505 538 1374
= 222 296
imp 11180 89
all 11181
imp 11182 89
imp 358 11183
imp 8065 11184
spec 422 168 1374
spec 11185 378 11186
mp 8061 11187 8096
mp 1495 11188 1374
mp 11178 11179 11189
* 719 269
s 11191
* 11192 5
s 10391
= 11193 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
* 295 17
* 295 6725
* 11202 11203
+ 11204 5
* 6726 11205
= 11206 11160
imp 11207 89
all 11208
imp 11209 89
* 293 5164
* 1844 11211
+ 11212 1
spec 11199 11213 1374
* 5165 11213
* 5794 11212
s 11216
= 11215 11217
spec 11208 11212 1374
= 11206 1
* 5165 11212
+ 11221 11168
* 6726 11204
+ 11223 11159
= 11224 1
+ 11221 11171
* 6725 6725
* 6725 11227
s 11228
+ 11223 11229
= 11230 1
* 670 11212
s 11232
+ 11221 11233
* 5732 11204
s 11235
+ 11223 11236
= 11237 1
+ 5165 670
* 11239 11212
s 11240
+ 6726 5732
* 11242 11204
s 11243
* 1 11204
s 11245
= 11244 11246
= 1 5823
= 5823 1
+ 293 168
* 11250 249
s 11251
+ 295 293
* 11253 676
s 11254
= 11255 1
+ 5164 670
s 11257
= 1 11242
+ 6726 1
+ 6725 1
s 11261
= 11260 11262
spec 11 5164 1374
spec 11263 670 11264
refl 11239
law 11266
subst 11259 11239 11258 11265 11267
= 11255 193
* 11253 1
+ 726 462
= 11270 11271
+ 719 5
* 11273 1
+ 7323 59
= 11274 11275
all 11276
spec 80 293 1374
spec 11277 168 11278
spec 11272 249 11279
refl 11252
law 11281
subst 11269 11251 11257 11280 11282
subst 11256 11258 11239 11268 11283
s 3253
= 5823 11285
+ 293 17
s 11287
= 1 11253
addS 293 17
law 11290
refl 11250
law 11292
subst 11289 11250 11288 11291 11293
= 719 193
+ 295 112
= 1 11296
refl 11287
law 11298
subst 11297 11287 127 1374 11299
refl 295
law 11301
subst 11295 127 11287 11300 11302
subst 8715 11288 11250 11294 11303
refl 5794
law 11305
subst 11286 295 11250 11304 11306
subst 11249 11252 11239 11284 11307
subst 11248 5794 11239 11308 11306
refl 11241
law 11310
subst 11247 11239 5794 11309 11311
+ 11221 11232
s 11313
+ 11223 11235
s 11315
= 11316 193
= 1 11243
* 11242 1
* 6726 1
* 5732 1
+ 11320 11321
= 11319 11322
+ 11192 5
* 11324 1
* 11192 1
+ 11326 59
= 11325 11327
all 11328
spec 80 5165 1374
spec 11329 670 11330
spec 11323 11212 11331
refl 11240
law 11333
subst 11318 11240 11313 11332 11334
refl 11314
law 11336
subst 11317 11313 11240 11335 11337
addS 11221 11232
law 11339
subst 11238 11314 11241 11338 11340
subst 11238 11241 11217 11312 11341
+ 11223 193
= 11230 11343
= 1 11235
= 11235 1
* 168 1844
* 249 11211
* 11347 11348
* 676 11203
* 1 11350
= 11351 11228
* 293 11202
= 1 11353
= 11353 1
* 168 5
* 293 11356
* 293 17
* 295 11358
= 11359 726
refl 11357
law 11361
subst 11360 11356 249 1374 11362
+ 10864 9159
+ 9183 11364
+ 5 11365
= 1 11359
= 11359 1
+ 5 9183
* 3431 11369
* 3487 9166
= 11371 1
+ 11369 11364
+ 9166 1
+ 17 10556
= 11374 11375
spec 8446 9183 8447
spec 11376 11364 11377
* 51 11369
* 112 11369
+ 11379 11380
* 51 9166
* 127 9166
+ 11382 11383
= 11384 1
+ 11369 11380
+ 9166 11383
= 11387 11374
= 11383 1
+ 9159 10864
+ 1 4914
= 10524 11391
spec 15 9159 1374
spec 11392 10864 11393
* 112 9183
+ 148 11395
* 127 9161
+ 146 11397
= 11398 1
+ 9159 11395
+ 4914 11397
= 11401 10524
= 11397 1
* 5 507
* 17 3081
= 11405 70
refl 11404
law 11407
subst 11406 507 9161 9564 11408
* 9159 17
* 4914 1
* 17 2588
= 11411 11412
spec 10592 112 10593
spec 11413 17 11414
* 148 17
* 146 112
= 11417 1076
refl 11416
law 11419
subst 11418 148 9159 9892 11420
= 1 11417
* 146 1
* 127 70
= 11423 11424
spec 3378 5 3379
spec 11425 17 11426
subst 11422 11416 11395 11427 11420
subst 11403 11416 11410 11421 11428
subst 11403 11410 11404 11415 11429
subst 11403 11404 10864 11409 11430
refl 11400
law 11432
subst 11402 11395 10864 11431 11433
+ 1 11397
= 11398 11435
refl 11396
law 11437
subst 11436 148 9159 9892 11438
subst 11399 11400 11390 11434 11439
* 127 25
+ 146 2588
= 11441 11442
* 378 8
+ 3374 2593
= 11444 11445
all 11446
spec 74 112 1374
spec 11447 5 11448
spec 11443 9183 11449
subst 11389 11396 11390 11440 11450
subst 11389 11390 11364 11394 11451
refl 11386
law 11453
subst 11388 11380 11364 11452 11454
+ 1 11383
= 11384 11456
= 11382 1
* 51 9183
+ 234 11459
+ 4214 9938
= 11461 1
+ 5 11459
+ 17 9938
= 11464 25
spec 56 9183 1374
refl 11463
law 11467
subst 11465 11459 9183 11466 11468
+ 1 9938
= 11461 11470
refl 11460
law 11472
subst 11471 234 5 9952 11473
subst 11462 11463 11369 11469 11474
spec 9959 9183 9965
subst 11458 11460 11369 11475 11476
refl 11381
law 11478
subst 11457 11379 11369 11477 11479
subst 11385 11386 11373 11455 11480
spec 10059 11369 10060
subst 11372 11381 11373 11481 11482
subst 11372 11373 11366 11378 11483
* 3431 11356
* 3487 11358
= 11486 10057
= 11358 1
* 3429 5
* 3431 17
= 11490 1
+ 234 69
+ 4214 507
= 11493 1
+ 5 69
+ 17 507
= 11496 25
refl 11495
law 11498
subst 11497 69 9183 10765 11499
= 11493 10889
refl 11492
law 11502
subst 11501 234 5 9952 11503
subst 11494 11495 11369 11500 11504
= 10039 10042
spec 8708 17 8709
spec 11506 5 11507
subst 11491 11492 11369 11505 11508
= 11358 4745
refl 11356
law 11511
subst 11510 168 3429 3477 11512
subst 11488 11489 11369 11509 11513
refl 11485
law 11515
subst 11487 11356 11369 11514 11516
* 1 11358
= 11359 11518
subst 11519 293 3431 9538 11362
subst 11368 11485 11370 11517 11520
subst 11368 11370 11366 11484 11521
subst 11367 11357 11366 11522 11362
+ 5 9159
* 3429 11524
+ 17 4914
* 3431 11526
= 11527 1
+ 9183 10864
+ 11524 11529
+ 9161 10963
+ 11526 11531
= 11532 1
+ 9159 11529
+ 5 11534
+ 4914 11531
+ 17 11536
= 11537 25
= 11536 1
+ 9183 11390
+ 4914 10963
+ 9161 11541
= 11542 10556
refl 11540
law 11544
subst 11543 11390 11364 11394 11545
+ 4914 10556
+ 9161 10524
= 11547 11548
+ 931 8
+ 931 1
+ 5 11551
= 11550 11552
all 11553
spec 34 9159 1374
spec 11554 9183 11555
spec 11549 10864 11556
subst 11539 11540 11365 11546 11557
refl 11535
law 11559
subst 11538 11534 11365 11558 11560
+ 11526 1
+ 17 10524
= 11562 11563
spec 8446 9159 8447
spec 11564 11529 11565
subst 11533 11535 11366 11561 11566
* 51 11524
* 17 11524
+ 11568 11569
* 51 11526
* 112 11526
+ 11571 11572
= 11573 1
+ 11524 11569
+ 11526 11572
= 11576 11562
= 11572 1
+ 69 10999
* 112 4914
+ 507 11580
= 11581 1
+ 9183 10999
+ 9161 11580
= 11584 10556
= 11580 1
* 9183 112
spec 10630 112 10631
* 507 127
= 11589 2505
refl 11009
law 11591
subst 11590 69 9183 10765 11592
= 1 11589
spec 10907 112 10908
subst 11594 11009 10999 11595 11592
subst 11586 11009 11587 11593 11596
subst 11586 11587 10864 11588 11597
refl 11583
law 11599
subst 11585 10999 10864 11598 11600
+ 1 11580
= 11581 11602
refl 11579
law 11604
subst 11603 69 9183 10765 11605
subst 11582 11583 11529 11601 11606
* 112 25
+ 507 424
= 11608 11609
spec 9377 5 9378
spec 11610 9159 11611
subst 11578 11579 11529 11607 11612
refl 11575
law 11614
subst 11577 11569 11529 11613 11615
+ 1 11572
= 11573 11617
= 11571 1
+ 234 10667
* 51 4914
+ 4214 11621
= 11622 1
+ 5 10667
+ 17 11621
= 11625 25
spec 56 9159 1374
refl 11624
law 11628
subst 11626 10667 9159 11627 11629
+ 1 11621
= 11622 11631
refl 11620
law 11633
subst 11632 234 5 9952 11634
subst 11623 11624 11524 11630 11635
spec 9959 9159 9965
subst 11619 11620 11524 11636 11637
refl 11570
law 11639
subst 11618 11568 11524 11638 11640
subst 11574 11575 11530 11616 11641
spec 11506 11524 11507
subst 11528 11570 11530 11642 11643
subst 11528 11530 11366 11567 11644
* 3429 1844
* 3431 11202
= 11647 10039
= 11202 1
* 3431 5
* 3487 17
= 11651 1
+ 234 148
+ 4214 146
= 11654 1
+ 5 148
+ 17 146
= 11657 25
refl 11656
law 11659
subst 11658 148 9159 9892 11660
+ 1 146
= 11654 11662
refl 11653
law 11664
subst 11663 234 5 9952 11665
subst 11655 11656 11524 11661 11666
spec 10059 5 10060
subst 11652 11653 11524 11667 11668
= 11202 4745
refl 1844
law 11671
subst 11670 293 3431 9538 11672
subst 11649 11650 11524 11669 11673
refl 11646
law 11675
subst 11648 1844 11524 11674 11676
* 1 11202
= 11353 11678
refl 11347
law 11680
subst 11679 168 3429 3477 11681
subst 11355 11646 11525 11677 11682
subst 11355 11525 11366 11645 11683
subst 11355 11366 11357 11523 11684
subst 11355 11357 5164 11363 11685
subst 11354 11347 5164 11686 11681
* 6725 1
= 11688 11228
= 1 11350
= 11350 1
* 249 293
* 11692 5164
* 676 295
* 11694 6725
* 1 6725
= 11695 11696
* 676 1
= 11698 3253
spec 66 249 1374
spec 11699 293 11700
refl 11693
law 11702
subst 11697 11692 5164 11701 11703
= 1 11695
* 11694 1
* 676 726
= 11706 11707
* 269 5
* 11709 1
* 269 59
= 11710 11711
all 11712
spec 86 249 1374
spec 11713 293 11714
spec 11708 5164 11715
subst 11705 11693 11348 11716 11703
subst 11691 11693 11169 11704 11717
refl 11348
law 11719
subst 11690 11348 11169 11718 11720
refl 11170
law 11722
subst 11689 11169 11348 11721 11723
subst 11352 5164 11347 11687 11724
* 11202 1
* 5732 11726
* 11353 11698
= 11727 11728
* 5778 59
* 269 1
* 296 11731
= 11730 11732
all 11733
* 4128 59
* 1049 70
= 11735 11736
all 11737
all 11738
spec 513 168 1374
spec 11739 249 11740
spec 11734 1844 11741
spec 11729 11211 11742
subst 11346 11349 11170 11725 11743
refl 11232
law 11745
subst 11345 11232 11170 11744 11746
refl 11226
law 11748
subst 11344 11170 11232 11747 11749
subst 11231 11234 11217 11342 11750
+ 11223 1
= 11224 11752
refl 11222
law 11754
subst 11753 11168 11171 1374 11755
subst 11225 11226 11217 11751 11756
+ 11204 1
* 6726 11758
+ 11223 11320
= 11759 11760
* 11192 8
+ 11193 11326
= 11762 11763
all 11764
spec 74 5165 1374
spec 11765 11212 11766
spec 11761 1 11767
subst 11220 11222 11217 11757 11768
mp 11218 11219 11769
intro 11770
mp 11210 11214 11771
intro 11772
mp 11201 1374 11773
intro 11774
gen 11775
mp 11174 11190 11776
intro 11777
dne 11778
mp 11167 1374 11779
intro 11780
gen 11781
mp 11067 11158 11782
intro 11783
dne 11784
mp 11064 1374 11785
intro 11786
gen 11787
mp 536 1374 11788
intro 11789
dne 11790
intro 11791
intro 11792
intro 11793
intro 11794
gen 11795
gen 11796
gen 11797
gen 11798
mp 559 11054 11799
intro 11800
* 3081 69
= 11802 1
* 112 83
* 112 69
* 127 11805
= 11806 1
* 112 9476
* 146 148
= 1 11809
spec 11425 70 11426
refl 509
law 11812
subst 11810 509 11808 11811 11813
= 11806 2588
= 11805 1
* 17 148
= 1 11817
= 11817 1
= 11817 70
refl 9476
law 11821
subst 11820 70 4745 10616 11822
subst 11819 10997 10860 11018 11823
subst 11818 9476 10860 11824 11822
* 17 64
= 11395 1
* 1 69
= 11404 59
refl 11828
law 11830
subst 11829 69 9183 10765 11831
* 4745 5
spec 10608 5 10609
* 70 5
= 11416 4745
refl 11835
law 11837
subst 11836 70 4745 10616 11838
= 1 11416
spec 10591 5 10621
subst 11840 11835 11826 11841 11838
subst 11827 11835 11833 11839 11842
subst 11827 11833 11828 11834 11843
subst 11827 11828 10860 11832 11844
= 11805 424
refl 83
law 11847
subst 11846 59 64 10584 11848
subst 11816 11826 10860 11845 11849
subst 11816 10860 9476 11825 11850
refl 11804
law 11852
subst 11815 83 9476 11851 11853
subst 11807 11808 509 11814 11854
spec 9872 59 9873
subst 11803 11804 509 11855 11856
gen 11857
gen 11858
gen 11859
gen 11860
mp 514 11801 11861
intro 11862
spec 496 1 1374
mp 358 11864 1374
* 168 1
* 17 10490
s 11867
= 11866 11868
imp 11869 89
all 11870
imp 11871 89
s 59
* 6 11873
= 11874 500
spec 11870 11873 1374
s 64
* 193 11877
* 1 1
* 1 11879
s 11880
= 11878 11881
subst 2542 5 193 1374 2550
* 6 5
s 11884
* 5411 11885
= 11886 1
+ 11879 11880
+ 11879 11888
+ 11879 11889
+ 1 11890
+ 1 11891
+ 1 11892
+ 51 11893
+ 51 11894
* 193 193
* 193 11896
s 11897
* 6 6
* 6 11899
s 11900
= 1 11901
= 11901 1
+ 11894 51
+ 498 499
+ 498 11905
+ 498 11906
+ 5 11907
+ 5 11908
+ 5 11909
+ 51 11910
+ 11911 51
= 11912 1
+ 11893 51
+ 51 11914
+ 11910 51
+ 51 11916
= 11917 222
= 11916 1
+ 51 11892
+ 1 11920
spec 9995 11892 9997
+ 11892 51
+ 1 11923
+ 11909 51
+ 5 11925
= 11926 8
= 11925 1
+ 51 11891
+ 1 11929
spec 9995 11891 9997
+ 11891 51
+ 1 11932
+ 11908 51
+ 5 11934
= 11935 8
= 11934 1
+ 51 11890
+ 1 11938
spec 9995 11890 9997
+ 11890 51
+ 1 11941
+ 11907 51
+ 5 11943
= 11944 8
= 11943 1
+ 51 11889
+ 11879 11947
+ 498 222
+ 498 1
+ 51 11950
= 11949 11951
+ 10490 8
+ 10490 1
+ 5 11954
= 11953 11955
all 11956
spec 34 11879 1374
spec 11957 51 11958
spec 11952 11889 11959
+ 11889 51
+ 11879 11961
+ 11906 51
+ 498 11963
= 11964 11950
= 11963 1
+ 51 11888
+ 11879 11967
spec 11952 11888 11959
+ 11888 51
+ 11879 11970
+ 11905 51
+ 498 11972
= 11973 11950
= 11972 1
+ 51 11880
+ 11879 11976
spec 11952 11880 11959
+ 11880 51
+ 11879 11979
+ 499 51
+ 498 11981
= 11982 11950
+ 499 1
+ 1 499
= 11984 11985
spec 15 11880 1374
spec 11986 51 11987
refl 11980
law 11989
subst 11983 11979 11976 11988 11990
+ 11905 1
+ 498 11984
= 11992 11993
+ 10490 5
+ 11995 1
= 11996 11953
all 11997
spec 23 11879 1374
spec 11998 11880 11999
spec 11994 51 12000
subst 11975 11980 11977 11991 12001
subst 11975 11977 11967 11978 12002
refl 11971
law 12004
subst 11974 11970 11967 12003 12005
+ 11906 1
+ 498 11992
= 12007 12008
spec 11998 11888 11999
spec 12009 51 12010
subst 11966 11971 11968 12006 12011
subst 11966 11968 11947 11969 12012
refl 11962
law 12014
subst 11965 11961 11947 12013 12015
+ 11907 1
+ 498 12007
= 12017 12018
spec 11998 11889 11999
spec 12019 51 12020
subst 11946 11962 11948 12016 12021
subst 11946 11948 11938 11960 12022
refl 11942
law 12024
subst 11945 11941 11938 12023 12025
+ 11908 1
+ 5 12017
= 12027 12028
spec 22 11890 8489
spec 12029 51 12030
subst 11937 11942 11939 12026 12031
subst 11937 11939 11929 11940 12032
refl 11933
law 12034
subst 11936 11932 11929 12033 12035
+ 11909 1
+ 5 12027
= 12037 12038
spec 22 11891 8489
spec 12039 51 12040
subst 11928 11933 11930 12036 12041
subst 11928 11930 11920 11931 12042
refl 11924
law 12044
subst 11927 11923 11920 12043 12045
+ 11910 1
+ 5 12037
= 12047 12048
spec 22 11892 8489
spec 12049 51 12050
subst 11919 11924 11921 12046 12051
subst 11919 11921 11894 11922 12052
refl 11915
law 12054
subst 11918 11914 11894 12053 12055
+ 11911 1
+ 51 12047
= 12057 12058
spec 10539 11893 10540
spec 12059 51 12060
subst 11913 11915 11895 12056 12061
s 11894
= 1 11912
+ 11894 0
s 12065
+ 11911 0
s 12067
= 12068 193
add0 11894
law 12070
refl 12066
law 12072
subst 12069 12065 11894 12071 12073
addS 11894 0
law 12075
subst 11913 12066 12063 12074 12076
refl 11904
law 12078
subst 12064 11904 12063 12077 12079
= 11901 193
= 11900 1
+ 1 11879
+ 1 12083
+ 51 12084
* 222 12085
+ 5 498
+ 5 12087
+ 51 12088
* 8704 12089
= 12090 1
+ 1 11889
+ 12085 12092
+ 5 11906
+ 12089 12094
= 12095 1
+ 12084 12092
+ 51 12097
+ 12088 12094
+ 51 12099
= 12100 222
= 12099 1
+ 12083 12092
+ 1 12103
+ 12087 12094
+ 5 12105
= 12106 8
= 12105 1
+ 11879 12092
+ 1 12109
+ 498 12094
+ 5 12111
= 12112 8
+ 498 8
+ 5 11950
= 12114 12115
spec 11957 1 11958
spec 12116 11889 12117
refl 12110
law 12119
subst 12113 12109 11891 12118 12120
+ 12087 1
= 12122 12115
spec 22 11879 8489
spec 12123 12092 12124
subst 12108 12110 11892 12121 12125
refl 12104
law 12127
subst 12107 12103 11892 12126 12128
+ 12088 1
+ 5 12122
= 12130 12131
spec 22 12083 8489
spec 12132 12092 12133
subst 12102 12104 11893 12129 12134
refl 12098
law 12136
subst 12101 12097 11893 12135 12137
+ 12089 1
+ 51 12130
= 12139 12140
spec 10539 12084 10540
spec 12141 12092 12142
subst 12096 12098 11894 12138 12143
* 51 12085
* 1 12085
+ 12145 12146
* 51 12089
* 5 12089
+ 12148 12149
= 12150 1
+ 12085 12146
+ 12089 12149
= 12153 12139
= 12149 1
* 1 12084
+ 52 12156
* 5 12088
+ 8540 12158
= 12159 1
+ 1 12156
+ 5 12158
= 12162 8
= 12158 1
* 1 12083
+ 11879 12165
* 5 12087
+ 498 12167
= 12168 11950
* 5 8
+ 498 59
= 12170 12171
spec 73 1 8593
spec 12172 11879 12173
refl 12166
law 12175
subst 12169 12165 11888 12174 12176
spec 12172 12083 12173
subst 12164 12166 11889 12177 12178
refl 12161
law 12180
subst 12163 12156 11889 12179 12181
+ 1 12158
= 12159 12183
refl 12157
law 12185
subst 12184 52 1 8601 12186
subst 12160 12161 12092 12182 12187
spec 8608 12084 8609
subst 12155 12157 12092 12188 12189
refl 12152
law 12191
subst 12154 12146 12092 12190 12192
+ 1 12149
= 12150 12194
= 12148 1
* 51 12084
+ 10664 12197
* 51 12088
+ 10664 12199
= 12200 1
+ 51 12197
+ 51 12199
= 12203 222
= 12199 1
* 51 12083
+ 55 12206
* 51 12087
+ 234 12208
= 12209 1
+ 1 12206
+ 5 12208
= 12212 8
= 12208 1
* 51 11879
+ 55 12215
* 51 498
+ 234 12217
= 12218 1
+ 1 12215
+ 5 12217
= 12221 8
spec 56 11879 1374
refl 12220
law 12224
subst 12222 12215 11879 12223 12225
+ 1 12217
= 12218 12227
refl 12216
law 12229
subst 12228 55 1 9090 12230
subst 12219 12220 12083 12226 12231
spec 9963 1 9964
spec 9962 11879 12233
subst 12214 12216 12083 12232 12234
refl 12211
law 12236
subst 12213 12206 12083 12235 12237
+ 1 12208
= 12209 12239
refl 12207
law 12241
subst 12240 55 1 9090 12242
subst 12210 12211 12084 12238 12243
spec 9962 12083 12233
subst 12205 12207 12084 12244 12245
refl 12202
law 12247
subst 12204 12197 12084 12246 12248
+ 1 12199
= 12200 12250
refl 12198
law 12252
subst 12251 10664 51 10679 12253
subst 12201 12202 12085 12249 12254
spec 10686 12084 10687
subst 12196 12198 12085 12255 12256
refl 12147
law 12258
subst 12195 12145 12085 12257 12259
subst 12151 12152 12093 12193 12260
spec 8708 1 8709
spec 8707 12085 12262
subst 12091 12147 12093 12261 12263
subst 12091 12093 11894 12144 12264
* 222 11896
* 8704 11899
= 12267 8705
= 11899 1
* 222 222
* 8704 8704
= 12271 1
+ 222 12083
spec 10538 12083 11124
* 1 222
+ 10684 12275
* 51 8704
* 5 8704
+ 12277 12278
= 12279 1
+ 222 12275
+ 8704 12278
= 12282 10537
= 12278 1
+ 52 11879
+ 8540 498
+ 1 498
= 12286 12287
refl 12285
law 12289
subst 12288 52 1 8601 12290
spec 8608 1 8609
subst 12284 12285 12083 12291 12292
refl 12281
law 12294
subst 12283 12275 12083 12293 12295
+ 1 12278
= 12279 12297
= 12277 1
+ 10664 234
= 12300 1
+ 51 55
+ 51 234
= 12303 222
refl 12302
law 12305
subst 12304 55 1 9090 12306
+ 1 234
= 12300 12308
refl 10685
law 12310
subst 12309 10664 51 10679 12311
subst 12301 12302 222 12307 12312
spec 10686 1 10687
subst 12299 10685 222 12313 12314
refl 12276
law 12316
subst 12298 10684 222 12315 12317
subst 12280 12281 12273 12296 12318
spec 8707 222 12262
subst 12272 12276 12273 12319 12320
subst 12272 12273 12085 12274 12321
* 222 193
* 8704 6
= 12324 8705
refl 12323
law 12326
subst 12325 193 222 11147 12327
* 1 6
= 11899 12329
refl 11896
law 12331
subst 12330 193 222 11147 12332
subst 12269 12323 12270 12328 12333
subst 12269 12270 12085 12322 12334
refl 12266
law 12336
subst 12268 11896 12085 12335 12337
* 1 11899
= 11900 12339
refl 11897
law 12341
subst 12340 193 222 11147 12342
subst 12082 12266 12086 12338 12343
subst 12082 12086 11894 12265 12344
refl 11898
law 12346
subst 12081 11897 11894 12345 12347
subst 11903 12063 11904 12080 12348
subst 11903 11904 11895 12062 12349
subst 11902 11898 11895 12350 12347
+ 51 222
+ 51 12083
* 12352 12353
+ 51 8704
+ 51 12087
* 12355 12356
= 12357 1
+ 1 12092
+ 51 12359
+ 12353 12360
+ 5 12094
+ 51 12362
+ 12356 12363
= 12364 1
+ 12083 12360
+ 51 12366
+ 12087 12363
+ 51 12368
= 12369 222
= 12368 1
+ 11879 12360
+ 1 12372
+ 498 12363
+ 5 12374
= 12375 8
= 12374 1
+ 11879 12359
+ 51 12378
+ 498 12362
+ 51 12380
= 12381 222
= 12380 1
spec 12116 12092 12117
subst 12383 12110 11892 12121 12384
refl 12379
law 12386
subst 12382 12378 11892 12385 12387
spec 11952 12359 11959
subst 12377 12379 11920 12388 12389
refl 12373
law 12391
subst 12376 12372 11920 12390 12392
spec 12123 12360 12124
subst 12371 12373 11921 12393 12394
subst 12371 11921 11894 11922 12395
refl 12367
law 12397
subst 12370 12366 11894 12396 12398
+ 12356 1
+ 51 12122
= 12400 12401
spec 10539 12083 10540
spec 12402 12360 12403
subst 12365 12367 11895 12399 12404
* 51 12353
* 222 12353
+ 12406 12407
* 51 12356
* 8704 12356
+ 12409 12410
= 12411 1
+ 12353 12407
+ 12356 12410
= 12414 12400
= 12410 1
+ 1 11888
+ 12353 12417
+ 5 11905
+ 12356 12419
= 12420 1
+ 12083 12417
+ 51 12422
+ 12087 12419
+ 51 12424
= 12425 222
= 12424 1
+ 11879 12417
+ 1 12428
+ 498 12419
+ 5 12430
= 12431 8
spec 12116 11888 12117
refl 12429
law 12434
subst 12432 12428 12092 12433 12435
spec 12123 12417 12124
subst 12427 12429 12359 12436 12437
refl 12423
law 12439
subst 12426 12422 12359 12438 12440
spec 12402 12417 12403
subst 12421 12423 12360 12441 12442
* 1 12353
+ 12406 12444
* 5 12356
+ 12409 12446
= 12447 1
+ 12353 12444
+ 12356 12446
= 12450 12400
= 12446 1
+ 52 12165
+ 8540 12167
= 12454 1
+ 1 12165
+ 5 12167
= 12457 8
refl 12456
law 12459
subst 12458 12165 11888 12174 12460
+ 1 12167
= 12454 12462
refl 12453
law 12464
subst 12463 52 1 8601 12465
subst 12455 12456 12417 12461 12466
spec 8608 12083 8609
subst 12452 12453 12417 12467 12468
refl 12449
law 12470
subst 12451 12444 12417 12469 12471
+ 1 12446
= 12447 12473
= 12409 1
+ 10664 12206
+ 10664 12208
= 12477 1
+ 51 12206
+ 51 12208
= 12480 222
refl 12479
law 12482
subst 12481 12206 12083 12235 12483
= 12477 12239
refl 12476
law 12486
subst 12485 10664 51 10679 12487
subst 12478 12479 12353 12484 12488
spec 10686 12083 10687
subst 12475 12476 12353 12489 12490
refl 12445
law 12492
subst 12474 12406 12353 12491 12493
subst 12448 12449 12418 12472 12494
spec 8707 12353 12262
subst 12416 12445 12418 12495 12496
subst 12416 12418 12360 12443 12497
refl 12413
law 12499
subst 12415 12407 12360 12498 12500
+ 1 12410
= 12411 12502
refl 12408
law 12504
subst 12503 12406 12353 12491 12505
subst 12412 12413 12361 12501 12506
* 12355 1
+ 55 8705
= 12508 12509
spec 8708 222 8709
spec 12510 12353 12511
subst 12358 12408 12361 12507 12512
subst 12358 12361 11895 12405 12513
* 193 1
s 12515
* 12352 12516
* 12355 11885
= 12518 12508
= 11885 1
+ 12083 51
+ 12087 51
= 12522 1
+ 51 11879
+ 1 12524
spec 9995 11879 9997
+ 11879 51
+ 1 12527
+ 498 51
+ 5 12529
= 12530 8
= 11950 12287
spec 15 11879 1374
spec 12532 51 12533
refl 12528
law 12535
subst 12531 12527 12524 12534 12536
spec 12123 51 12124
subst 12523 12528 12525 12537 12538
subst 12523 12525 12353 12526 12539
s 12083
= 1 12522
+ 12083 0
s 12543
+ 12087 0
s 12545
= 12546 193
add0 12083
law 12548
refl 12544
law 12550
subst 12547 12543 12083 12549 12551
addS 12083 0
law 12553
subst 12523 12544 12541 12552 12554
refl 12521
law 12556
subst 12542 12521 12541 12555 12557
= 11885 193
= 11884 1
* 222 1
* 8704 5
= 12562 1
+ 55 11879
+ 234 498
= 12565 12287
refl 12564
law 12567
subst 12566 55 1 9090 12568
spec 8707 1 12262
subst 12563 12564 12083 12569 12570
= 11884 64
refl 12515
law 12573
subst 12572 193 222 11147 12574
subst 12560 12561 12083 12571 12575
refl 12516
law 12577
subst 12559 12515 12083 12576 12578
subst 12520 12541 12521 12558 12579
subst 12520 12521 12353 12540 12580
refl 12517
law 12582
subst 12519 12516 12353 12581 12583
* 1 11885
= 11886 12585
s 193
= 5411 1
+ 222 51
+ 8704 51
= 12590 1
+ 51 11128
+ 51 11099
= 12593 222
refl 12592
law 12595
subst 12594 11128 222 11130 12596
spec 10538 51 11124
subst 12591 12592 12352 12597 12598
s 222
= 1 12590
+ 222 0
s 12602
+ 8704 0
s 12604
= 12605 193
add0 222
law 12607
refl 12603
law 12609
subst 12606 12602 222 12608 12610
addS 222 0
law 12612
subst 12591 12603 12600 12611 12613
refl 12589
law 12615
subst 12601 12589 12600 12614 12616
= 5411 193
refl 12587
law 12619
subst 12618 193 222 11147 12620
subst 12588 12600 12589 12617 12621
subst 12588 12589 12352 12599 12622
* 12587 12516
refl 12624
law 12625
subst 12586 12587 12352 12623 12626
subst 11887 12517 12354 12584 12627
subst 11887 12354 11895 12514 12628
subst 11887 11895 11898 12351 12629
subst 11882 193 5 11883 12630
mp 11875 11876 12631
intro 12632
mp 11872 1374 12633
intro 12634
gen 12635
mp 196 11865 12636
intro 12637
dne 12638
intro 12639
gen 12640
mp 506 11863 12641
intro 12642
spec 198 1 1374
mp 358 2403 1374
mp 2399 12645 2413
intro 12646
mp 192 12644 12647
intro 12648
gen 12649
mp 497 12643 12650
intro 12651
imp 484 89
all 12653
= 7115 17
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 771 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
* 193 5
spec 474 12665 1374
spec 12664 17 12666
imp 779 89
all 12668
imp 12669 89
spec 12668 1 1374
imp 7122 779
* 539 1
+ 12673 5
= 12674 249
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 4879 12679
imp 12680 89
imp 12681 4888
all 12682
= 477 676
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 259 12688
imp 12689 89
= 676 261
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
imp 259 12695
imp 12696 89
imp 12690 12697
all 12698
all 12699
spec 488 112 1374
spec 12700 17 12701
spec 12683 5 12702
spec 12672 1 12703
mp 484 12704 1374
mp 268 12671 12705
intro 12706
mp 12670 1374 12707
intro 12708
gen 12709
mp 12654 12667 12710
intro 12711
dne 12712
gen 12713
gen 12714
gen 12715
mp 495 12652 12716
intro 12717
mp 483 1374 7261
intro 12719
dne 12720
mp 259 1374 12721
mp 481 1374 1374
intro 12723
intro 12724
mp 483 1374 12725
intro 12726
dne 12727
spec 622 1 1374
= 378 1
= 1 7274
subst 12731 477 127 1374 7285
subst 12730 477 261 7286 12732
mp 262 12729 12733
intro 12734
mp 624 1374 12735
intro 12736
gen 12737
mp 480 12728 12738
intro 12739
dne 12740
mp 265 12722 12741
intro 12742
intro 12743
gen 12744
gen 12745
gen 12746
gen 12747
mp 489 12718 12748
intro 12749
= 463 168
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 461 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 473 12760
all 12761
= 7 168
imp 12763 89
all 12764
imp 12765 89
+ 11866 5
= 12767 0
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12766 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
ind 473
+ 58 0
= 12779 0
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 414 12784
imp 12785 89
spec 12775 0 1374
mp 414 1374 11069
* 193 0
+ 12789 0
= 12790 0
spec 12781 0 1374
* 6 0
+ 12793 0
= 12794 1
mul0 193
law 12796
add0 12789
law 12798
subst 12795 12789 0 12797 12799
mp 12791 12792 12800
intro 12801
mp 12783 12788 12802
intro 12803
mp 12786 12787 12804
intro 12805
mp 12777 12778 12806
+ 726 5
= 12808 293
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 10162 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
mp 467 1374 1374
intro 12819
intro 12820
mp 469 1374 12821
intro 12822
dne 12823
+ 7323 5
= 12825 295
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 10249 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
= 6 293
imp 12836 89
= 5103 295
imp 12838 89
all 12839
imp 12840 89
+ 726 168
= 12842 293
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12841 12847
imp 12848 89
spec 12833 6 1374
imp 11098 89
= 5108 5
imp 12852 89
all 12853
imp 12854 89
imp 12851 12855
imp 4325 12856
spec 210 6 1374
spec 12857 293 12858
mp 6456 12859 1374
mp 12837 12860 1374
mp 12841 1374 12861
+ 462 6
= 12863 168
spec 12844 1 1374
+ 296 168
= 12866 1
s 463
s 7307
= 12869 193
refl 12868
law 12871
subst 12870 463 17 1374 12872
addS 462 5
law 12874
subst 12867 12868 168 12873 12875
mp 12864 12865 12876
intro 12877
mp 12846 12862 12878
intro 12879
mp 12849 12850 12880
intro 12881
mp 12835 1374 12882
intro 12883
+ 726 0
= 12885 293
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 8065 12890
imp 12891 89
spec 12833 0 1374
spec 414 112 1374
mp 8065 1374 12894
* 293 193
+ 12896 0
= 12897 168
spec 12887 193 1374
+ 7750 0
= 12900 1
+ 462 293
= 7591 1
+ 64 1
+ 64 168
= 12904 12905
= 1 295
= 1 168
refl 6
law 12909
subst 12908 6 293 1374 12910
refl 293
law 12912
subst 12907 293 6 12911 12913
+ 58 6
refl 12915
law 12916
subst 12906 6 293 12914 12917
subst 12903 12863 168 12876 12918
mulS 293 1
law 12920
add0 12896
law 12922
subst 12901 12896 12902 12921 12923
subst 12901 12902 168 12919 12924
mp 12898 12899 12925
intro 12926
mp 12889 12895 12927
intro 12928
mp 12892 12893 12929
intro 12930
mp 12835 1374 12931
intro 12932
mp 12837 12884 12933
intro 12934
dne 12935
mp 12835 1374 12936
intro 12937
gen 12938
mp 466 12824 12939
intro 12940
dne 12941
intro 12942
mp 469 1374 7481
intro 12944
dne 12945
mp 461 12943 12946
mp 12818 1374 12947
intro 12948
gen 12949
mp 472 1374 12950
intro 12951
dne 12952
intro 12953
gen 12954
mp 12762 12807 12955
gen 12956
mp 475 12750 12957
intro 12958
= 8 293
imp 12960 89
all 12961
imp 12962 89
imp 12963 443
imp 358 12964
all 12965
imp 12966 447
imp 12967 89
imp 12968 89
imp 358 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 455 12974
all 12975
imp 1365 443
imp 358 12977
all 12978
imp 12979 200
imp 12980 89
imp 12981 89
imp 358 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
ind 455
= 59 168
imp 12989 89
all 12990
imp 12991 89
imp 1365 12992
imp 358 12993
all 12994
imp 102 89
imp 12995 12996
imp 12997 89
imp 12998 89
imp 414 12999
imp 13000 89
spec 12985 193 1374
= 222 0
imp 13003 89
all 13004
imp 13005 89
spec 181 0 1374
spec 2186 1 2187
spec 2185 0 13008
mp 358 13009 1374
mp 1365 13010 1374
mp 13006 13007 13011
intro 13012
dne 13013
intro 13014
intro 13015
gen 13016
mp 12995 1374 13017
mp 102 13018 7097
intro 13019
mp 12998 12788 13020
intro 13021
mp 13001 13002 13022
intro 13023
mp 12987 12988 13024
= 8 295
imp 13026 89
all 13027
imp 13028 89
imp 13029 443
imp 358 13030
all 13031
imp 790 89
imp 13032 13033
imp 13034 89
imp 13035 89
imp 358 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
* 5 168
= 222 13042
imp 13043 89
all 13044
imp 13045 89
* 17 293
= 59 13047
imp 13048 89
all 13049
imp 13050 89
imp 12963 13051
imp 358 13052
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
spec 13039 12329 1374
= 222 168
imp 13066 89
all 13067
imp 13068 89
spec 421 6 2552
mp 358 13070 1374
spec 414 5 1374
mp 13069 13071 13072
mp 13046 1374 13073
imp 12908 89
= 70 112
imp 13076 89
all 13077
imp 13078 89
= 70 148
imp 13080 89
all 13081
imp 13082 89
imp 13079 13083
spec 435 1 1374
spec 434 5 13085
spec 13084 168 13086
imp 522 574
imp 358 13088
spec 13089 1 1374
mp 358 13090 1374
spec 437 17 10372
spec 209 168 7847
mp 12963 13093 1374
mp 13075 13094 1374
mp 461 13092 13095
mp 326 13091 13096
mp 443 13087 13097
mp 13051 1374 13098
intro 13099
= 64 13042
spec 13049 5 1374
= 4745 13047
subst 1809 1 168 1374 1928
* 1 293
= 462 13105
spec 66 168 1374
spec 13106 5 13107
subst 13103 168 1 13104 13108
mp 13101 13102 13109
intro 13110
mp 13051 1374 13111
intro 13112
mp 13075 13100 13113
intro 13114
dne 13115
intro 13116
intro 13117
gen 13118
mp 13054 1374 13119
= 8 13042
imp 13121 89
all 13122
imp 13123 89
spec 6245 1 6246
spec 1987 12329 13125
mp 121 13126 1374
spec 364 1 1374
spec 363 6 13128
mp 13069 13129 13072
mp 13124 13127 13130
mp 13058 13120 13131
intro 13132
mp 13061 13074 13133
intro 13134
mp 13064 13065 13135
intro 13136
intro 13137
mp 121 1374 1374
intro 13139
intro 13140
mp 448 1374 13141
intro 13142
dne 13143
mp 121 13138 13144
intro 13145
mp 446 1374 1374
intro 13147
intro 13148
mp 448 1374 13149
intro 13150
dne 13151
mp 446 13146 13152
intro 13153
mp 449 1374 1374
intro 13155
intro 13156
mp 451 1374 13157
intro 13158
dne 13159
mp 449 13154 13160
intro 13161
mp 451 1374 6413
intro 13163
dne 13164
mp 358 13162 13165
intro 13166
mp 452 13167 1374
mp 13041 1374 13168
intro 13169
gen 13170
mp 454 1374 13171
intro 13172
dne 13173
intro 13174
gen 13175
mp 12976 13025 13176
gen 13177
mp 457 12959 13178
intro 13179
+ 3457 1
= 13181 11099
imp 13182 89
all 13183
imp 13184 89
= 3512 18
imp 13186 89
all 13187
imp 13188 89
imp 13189 1985
all 13190
spec 166 5 1374
spec 13191 1 13192
spec 164 51 13193
= 169 11099
imp 13195 89
all 13196
imp 13197 89
= 13181 168
imp 13199 89
all 13200
imp 13201 89
+ 3462 1
= 13203 293
imp 13204 89
all 13205
imp 13206 89
= 13203 5
imp 13208 89
all 13209
imp 13210 89
imp 4325 13211
imp 13207 13212
+ 3499 1
= 13214 17
imp 13215 89
all 13216
imp 13217 89
= 13214 5
imp 13219 89
all 13220
imp 13221 89
imp 108 13222
imp 13218 13223
all 13224
spec 125 11099 1374
spec 13225 6 13226
spec 13213 11128 13227
= 11099 6
imp 11102 13211
spec 110 11099 1374
spec 13230 6 13231
subst 12908 6 8704 11117 12910
subst 11102 8704 6 13233 11100
mp 13229 13232 13234
mp 13202 13228 13235
= 7 11099
imp 13237 89
all 13238
imp 13239 89
= 294 168
imp 13241 89
all 13242
imp 13243 89
imp 186 4325
imp 13244 13245
spec 4338 193 4339
spec 13246 11128 13247
mp 173 13248 1374
= 193 11128
imp 11127 186
spec 110 193 1374
spec 13251 11128 13252
subst 11131 11128 222 11130 11145
subst 11127 222 11128 13254 11147
mp 13250 13253 13255
mp 13240 13249 13256
mp 13198 13236 13257
mp 13185 13194 13258
intro 13259
gen 13260
gen 13261
mp 439 13180 13262
intro 13263
= 2588 507
imp 13265 89
all 13266
imp 13267 89
* 112 64
= 13269 69
spec 13266 64 1374
* 127 9183
= 13272 1
* 424 5
* 2663 17
= 13275 4745
refl 13274
law 13277
subst 13276 424 17 1374 13278
= 1 13275
spec 3373 5 3380
subst 13280 13274 13269 13281 13278
subst 13273 13274 69 13279 13282
mp 13270 13271 13283
intro 13284
mp 13268 1374 13285
intro 13286
gen 13287
mp 427 1374 13288
intro 13289
dne 13290
intro 13291
gen 13292
gen 13293
gen 13294
mp 436 13264 13295
intro 13296
+ 10664 1
= 13298 69
imp 13299 89
all 13300
imp 13301 89
= 222 10664
imp 13303 89
all 13304
imp 13305 89
= 13298 5
imp 13307 89
all 13308
imp 13309 89
imp 13310 358
imp 13306 13311
spec 2186 10664 2187
spec 13312 59 13313
= 51 10664
= 51 1
imp 13316 358
spec 110 51 1374
spec 13317 10664 13318
= 1 10664
refl 10664
law 13321
subst 13320 10664 51 10679 13322
mp 13315 13319 13323
mp 13306 13314 13324
= 13298 148
imp 13326 89
all 13327
imp 13328 89
imp 358 13329
imp 651 13330
= 8076 2663
imp 13332 89
all 13333
imp 13334 89
imp 108 13335
imp 518 13336
all 13337
spec 8091 5 8092
spec 13338 51 13339
spec 13331 1 13340
mp 226 13341 1374
mp 358 13342 1374
mp 13302 13325 13343
intro 13344
intro 13345
gen 13346
gen 13347
mp 423 13297 13348
intro 13349
imp 97 414
spec 175 0 1374
spec 13351 1 13352
mp 97 13353 1963
gen 13354
mp 415 13350 13355
intro 13356
= 51 241
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 239 13362
imp 13363 89
= 51 261
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 259 13369
imp 13370 89
s 327
+ 13372 1
= 13373 275
imp 13374 89
all 13375
imp 13376 89
+ 280 327
= 51 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13371 13385
imp 377 13386
all 13387
all 13388
imp 13364 89
imp 13389 13390
imp 13391 89
imp 13392 89
imp 13364 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
spec 407 51 1374
s 10664
= 217 13400
imp 13401 89
all 13402
imp 13403 89
* 1 13400
+ 13405 51
= 51 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13404 13411
imp 13412 89
* 168 51
s 13414
= 7 13415
imp 13416 89
all 13417
imp 13418 89
* 1 13415
+ 13420 5
= 51 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13419 13426
imp 13427 89
s 9159
+ 13429 1
* 273 51
s 13431
= 13430 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 9159
= 51 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
imp 13428 13445
imp 377 13446
all 13447
all 13448
imp 13413 89
imp 13449 13450
imp 13451 89
imp 13452 89
imp 13413 13453
imp 13454 89
spec 13396 51 1374
+ 216 0
= 13457 13400
spec 13402 0 1374
= 13457 1
+ 51 51
= 1 13400
= 13400 1
= 1 13461
= 13461 1
+ 51 0
s 13466
= 13467 193
add0 51
law 13469
refl 13467
law 13471
subst 13468 13466 51 13470 13472
addS 51 0
law 13474
subst 13465 13467 216 13473 13475
refl 13461
law 13477
subst 13464 13461 216 13476 13478
= 13400 193
refl 13400
law 13481
subst 13480 10664 51 10679 13482
subst 13463 216 13461 13479 13483
subst 13462 13400 13461 13484 13482
+ 13461 0
add0 13461
law 13487
= 13457 11133
refl 13457
law 13490
subst 13489 216 13461 13479 13491
subst 13460 13486 13461 13488 13492
subst 13460 13461 13400 13485 13493
mp 13458 13459 13494
intro 13495
mp 13404 1374 13496
* 0 13400
+ 13498 51
= 51 13499
spec 13408 0 1374
= 1 13499
= 13499 1
+ 0 51
spec 3 51 1374
= 13499 11128
= 13498 1
* 0 13461
spec 49 13461 1374
= 13498 48
refl 13498
law 13511
subst 13510 13400 13461 13484 13512
subst 13507 13508 0 13509 13513
refl 13499
law 13515
subst 13506 13498 0 13514 13516
subst 13503 13504 51 13505 13517
subst 13502 13499 51 13518 13516
mp 13500 13501 13519
intro 13520
mp 13410 13497 13521
intro 13522
mp 13413 1374 13523
mp 13449 1374 6512
mp 13413 13525 13523
intro 13526
mp 13452 13524 13527
intro 13528
mp 13455 13456 13529
intro 13530
mp 13398 13399 13531
intro 13532
gen 13533
mp 410 13357 13534
intro 13535
+ 148 1
= 13537 17
imp 13538 89
all 13539
imp 13540 89
= 113 148
imp 13542 89
all 13543
imp 13544 89
= 128 146
imp 13546 89
all 13547
imp 13548 89
= 147 5
imp 13550 89
all 13551
imp 13552 89
imp 13553 790
imp 13549 13554
spec 6245 70 6246
spec 13555 5 13556
= 128 2663
imp 13558 89
all 13559
imp 13560 89
imp 358 13561
spec 364 17 1374
spec 13562 1 13563
imp 2400 358
imp 97 13565
spec 210 0 1374
spec 13566 1 13567
mp 97 13568 1963
refl 0
law 13570
subst 191 0 1 1374 13571
mp 191 1374 13572
intro 13573
mp 2400 13569 13574
mp 358 13564 13575
mp 13545 13557 13576
= 148 1
imp 13578 13553
spec 110 70 1374
spec 13579 5 13580
mp 366 13581 1374
mp 13541 13577 13582
intro 13583
* 17 0
mul0 17
law 13586
= 148 424
refl 70
law 13589
subst 13588 1 0 1374 13590
subst 13578 13585 0 13587 13591
= 1 148
subst 13593 70 5 1374 13590
subst 3817 70 0 13592 13594
mp 232 1374 13595
intro 13596
mp 192 13584 13597
mp 117 1374 13598
intro 13599
gen 13600
mp 368 1374 13601
intro 13602
dne 13603
intro 13604
intro 13605
gen 13606
gen 13607
mp 373 13536 13608
intro 13609
+ 8543 1
= 13611 69
imp 13612 89
all 13613
imp 13614 89
= 25 8543
imp 13616 89
all 13617
imp 13618 89
= 113 9364
imp 13620 89
all 13621
imp 13622 89
+ 9364 1
= 13624 5
imp 13625 89
all 13626
imp 13627 89
imp 13628 121
imp 13623 13629
spec 1988 8540 1989
spec 13630 59 13631
= 5 8540
spec 7854 8540 7855
= 1 8543
refl 8540
law 13636
subst 13635 8540 5 3160 13637
mp 13633 13634 13638
mp 13619 13632 13639
= 13624 148
imp 13641 89
all 13642
imp 13643 89
imp 358 13644
imp 10184 13645
= 147 2663
imp 13647 89
all 13648
imp 13649 89
imp 108 13650
imp 8057 13651
all 13652
= 1273 112
imp 13654 89
all 13655
imp 13656 89
* 378 17
+ 13658 1
= 13659 148
imp 13660 89
all 13661
imp 13662 89
imp 108 13663
imp 13657 13664
all 13665
all 13666
spec 157 5 1374
spec 13667 5 13668
spec 13653 51 13669
spec 13646 1 13670
mp 6448 13671 6450
mp 358 13672 1374
mp 13615 13640 13673
intro 13674
gen 13675
gen 13676
mp 365 13610 13677
intro 13678
mp 345 1374 1374
intro 13680
intro 13681
mp 347 1374 13682
intro 13683
dne 13684
mp 342 1374 1374
intro 13686
intro 13687
mp 344 13685 13688
intro 13689
dne 13690
mp 221 13691 1374
mp 226 13692 1374
intro 13693
intro 13694
intro 13695
gen 13696
gen 13697
gen 13698
mp 354 13679 13699
intro 13700
spec 4338 1 4339
spec 10139 5 13702
spec 5392 1 5393
mp 108 13704 1374
mp 187 13705 1374
mp 186 13703 13706
mp 204 13707 1374
mp 6493 6494 13708
intro 13709
dne 13710
intro 13711
intro 13712
gen 13713
gen 13714
mp 215 13701 13715
intro 13716
mp 192 12644 1374
= 718 112
imp 13719 89
all 13720
imp 13721 89
spec 13720 1 1374
+ 295 5
= 13724 1
= 1 133
refl 135
law 13727
subst 13726 135 17 1374 13728
subst 4017 17 135 13729 4025
= 13724 128
+ 51 3458
+ 112 193
+ 127 6
= 1 13734
= 13734 1
+ 127 8704
= 13737 1
+ 51 3511
= 13739 222
spec 8934 1 8935
refl 3490
law 13742
subst 13740 113 3458 13741 13743
+ 127 222
+ 51 128
= 13745 13746
spec 8946 51 8947
spec 13747 1 13748
subst 13738 3490 13732 13744 13749
= 13734 128
refl 13733
law 13752
subst 13751 193 222 11147 13753
subst 13736 3489 13732 13750 13754
subst 13735 13733 13732 13755 13753
+ 3431 1
+ 3487 5
= 13758 1
+ 3487 1
= 13760 13746
spec 10539 112 10540
spec 13761 1 13762
subst 13759 3490 13732 13744 13763
= 13724 13
refl 294
law 13766
subst 13765 293 3431 9538 13767
subst 13725 13757 13732 13764 13768
subst 13725 13732 13733 13756 13769
subst 13731 193 5 11883 13770
subst 13725 135 17 13730 13771
mp 10134 13723 13772
intro 13773
mp 13722 1374 13774
intro 13775
gen 13776
mp 196 13718 13777
intro 13778
dne 13779
mp 10137 1374 13780
intro 13781
= 112 113
subst 13783 0 1 2413 3199
subst 4621 25 5 1374 13784
mp 37 1374 13785
intro 13786
dne 13787
mp 10137 1374 13788
intro 13789
mp 192 13782 13790
intro 13791
dne 13792
mp 10137 1374 13793
intro 13794
gen 13795
mp 107 1374 13796
intro 13797
dne 13798
intro 13799
intro 13800
gen 13801
gen 13802
mp 211 13717 13803
intro 13804
imp 186 89
= 8 168
imp 13807 89
all 13808
imp 13809 89
imp 13806 13810
all 13811
imp 206 13812
all 13813
imp 97 89
imp 13815 1365
all 13816
ind 206
mp 97 1374 1963
intro 13819
dne 13820
intro 13821
gen 13822
mp 13817 13818 13823
= 25 293
imp 13825 89
all 13826
imp 13827 89
spec 175 1 1374
spec 174 17 13829
imp 13033 522
spec 13831 1 1374
= 718 6
imp 13833 89
all 13834
imp 13835 89
imp 790 13836
spec 175 17 1374
spec 13837 1 13838
mp 121 13839 1374
subst 4335 193 5 11883 13840
mp 10137 1374 13841
intro 13842
mp 447 13832 13843
mp 326 13830 13844
subst 13029 193 5 11883 13845
mp 13828 1374 13846
intro 13847
gen 13848
mp 196 13718 13849
intro 13850
dne 13851
mp 13810 1374 13852
intro 13853
spec 97 6 1374
subst 12963 0 1 2413 13855
mp 13810 1374 13856
intro 13857
mp 192 13854 13858
intro 13859
dne 13860
intro 13861
gen 13862
intro 13863
gen 13864
mp 13814 13824 13865
mp 207 13805 13866
intro 13867
= 193 0
imp 13869 89
= 6 193
imp 13871 89
all 13872
imp 13873 89
imp 13870 13874
imp 198 13875
all 13876
= 0 0
imp 13878 89
= 0 193
imp 13880 89
all 13881
imp 13882 89
imp 13879 13883
ind 198
mp 13878 1374 13571
intro 13886
dne 13887
intro 13888
mp 13884 13885 13889
= 193 193
spec 13872 1 1374
refl 193
law 13893
mp 13891 13892 13894
intro 13895
intro 13896
intro 13897
gen 13898
mp 13877 13890 13899
mp 199 13868 13900
intro 13901
mp 186 13703 1374
spec 110 1 1374
spec 109 5 13904
subst 2542 5 1 1374 2550
mp 1809 13905 13906
mp 204 13903 13907
mp 6493 6494 13908
intro 13909
intro 13910
gen 13911
gen 13912
mp 190 13902 13913
intro 13914
nz 1
law 13916
+ 5 193
= 13918 11103
+ 1 6
= 13920 11133
= 6 0
imp 13921 13922
+ 1 168
= 13924 13
= 168 5
imp 13925 13926
all 13927
spec 46 193 1374
spec 13928 0 13929
spec 13923 5 13930
+ 17 6
= 13932 1
= 1 3192
refl 11103
law 13935
subst 13934 11103 5 11107 13936
subst 11083 5 11103 13937 1374
+ 17 8704
= 13939 1
+ 17 222
= 13941 11092
spec 8788 51 8789
spec 13942 1 13943
subst 13940 9994 11080 11090 13944
= 13932 25
refl 13918
law 13947
subst 13946 193 222 11147 13948
subst 13933 9993 11080 13945 13949
subst 13933 11080 7 11122 13950
subst 13933 7 11103 13938 13951
mp 13919 13931 13952
mp 13869 13917 13953
mp 89 1374 13954
intro 13955
gen 13956
mp 179 1374 13957
intro 13958
dne 13959
intro 13960
gen 13961
mp 182 13915 13962
intro 13963
spec 13242 1 1374
+ 293 5
= 13966 193
= 1 135
refl 25
law 13969
subst 13968 25 5 1374 13970
subst 2542 5 25 13971 2550
= 13966 1
+ 51 42
s 25
s 135
= 1 13976
= 13976 1
+ 42 51
+ 5 112
+ 13980 51
= 13981 1
+ 1 3429
spec 9995 17 9997
+ 1 3457
+ 5 3462
= 13986 8
refl 13985
law 13988
subst 13987 3457 3429 3461 13989
+ 13980 1
= 13991 8786
spec 22 17 8489
spec 13992 51 13993
subst 13982 13985 13983 13990 13994
subst 13982 13983 13974 13984 13995
s 42
= 1 13981
+ 42 0
s 13999
+ 13980 0
s 14001
= 14002 193
add0 42
law 14004
refl 14000
law 14006
subst 14003 13999 42 14005 14007
addS 42 0
law 14009
subst 13982 14000 13997 14008 14010
refl 13979
law 14012
subst 13998 13979 13997 14011 14013
= 13976 193
spec 3459 1 3460
refl 13975
law 14017
subst 14015 25 42 14016 14018
subst 13978 13997 13979 14014 14019
subst 13978 13979 13974 13996 14020
subst 13977 13975 13974 14021 14018
+ 3431 5
= 14023 1
+ 51 135
= 14025 222
refl 11092
law 14027
subst 14026 25 42 14016 14028
= 13757 3490
spec 10539 17 10540
spec 14030 1 14031
subst 14024 11092 13974 14029 14032
= 13966 13
refl 169
law 14035
subst 14034 168 3429 3477 14036
subst 13973 11091 13974 14033 14037
subst 13973 13974 13975 14022 14038
subst 13967 25 5 13972 14039
mp 170 13965 14040
intro 14041
mp 13244 1374 14042
intro 14043
gen 14044
mp 107 1374 14045
intro 14046
dne 14047
intro 14048
gen 14049
gen 14050
mp 176 13964 14051
intro 14052
spec 130 1 1374
+ 113 5
= 14055 18
= 3512 113
= 3511 112
imp 14057 14058
= 5948 8
= 5947 5
imp 14060 14061
all 14062
spec 40 113 1374
spec 14063 17 14064
spec 14059 5 14065
+ 3511 17
= 14067 1
+ 1 13980
+ 133 5
= 1 14070
= 14070 1
+ 3424 5
= 14073 1
+ 5 3458
spec 32 112 8804
+ 17 3511
= 14077 25
refl 8786
law 14079
subst 14078 113 3458 13741 14080
+ 3424 1
+ 17 128
= 14082 14083
spec 8446 112 8447
spec 14084 1 14085
subst 14074 8786 14075 14081 14086
subst 14074 14075 14069 14076 14087
= 14070 13
spec 8934 5 8935
refl 159
law 14091
subst 14089 135 13980 14090 14092
subst 14072 13991 14069 14088 14093
subst 14071 159 14069 14094 14092
+ 3458 5
+ 5 127
+ 14097 17
= 14098 1
+ 1 135
+ 5 133
= 14101 8
refl 14100
law 14103
subst 14102 135 13980 14090 14104
+ 14097 1
= 14106 3493
spec 22 112 8489
spec 14107 5 14108
subst 14099 14100 14069 14105 14109
= 14067 42
refl 14055
law 14112
subst 14111 113 3458 13741 14113
subst 14068 14096 14069 14110 14114
subst 14068 14069 159 14095 14115
subst 14068 159 18 1374 14116
mp 14056 14066 14117
mp 114 14054 14118
intro 14119
mp 132 1374 14120
intro 14121
gen 14122
mp 162 1374 14123
intro 14124
dne 14125
intro 14126
gen 14127
gen 14128
gen 14129
mp 167 14053 14130
intro 14131
+ 1156 1
= 14133 146
imp 14134 89
all 14135
imp 14136 89
+ 3275 1
= 14138 1156
imp 14139 89
all 14140
imp 14141 89
+ 9159 2588
+ 1156 14143
= 14144 146
spec 14140 14143 1374
+ 4914 64
+ 3275 14147
= 14148 1076
= 1 8333
refl 633
law 14151
subst 14150 633 127 1374 14152
subst 7276 127 633 14153 7278
* 8333 5
+ 4914 14155
+ 3275 14156
* 8333 1
= 14157 14158
= 1 3511
refl 113
law 14161
subst 14160 113 17 1374 14162
subst 4017 17 113 14163 4025
= 14157 1
+ 9159 931
+ 2528 14166
+ 64 14167
* 633 113
* 8333 3511
= 1 14170
= 14170 1
+ 5 378
* 14173 3458
+ 17 249
* 14175 14097
= 14176 1
+ 64 9159
+ 2528 931
+ 14178 14179
+ 9183 4914
+ 971 4822
+ 14181 14182
= 14183 1
+ 9159 14179
+ 64 14185
+ 4914 14182
+ 9183 14187
= 14188 9201
+ 4914 8416
+ 971 10524
= 14190 14191
spec 11554 2528 11555
spec 14192 931 14193
refl 14186
law 14195
subst 14189 14185 14167 14194 14196
+ 14181 1
+ 9183 10524
= 14198 14199
spec 9311 9159 9312
spec 14200 14179 14201
subst 14184 14186 14168 14197 14202
* 5 3458
* 378 3458
+ 14204 14205
* 17 14097
* 249 14097
+ 14207 14208
= 14209 1
+ 14178 14205
+ 14181 14208
= 14212 14198
= 14208 1
+ 2593 1156
+ 9011 3275
= 14216 1
+ 2528 1156
+ 971 3275
= 14219 8416
spec 9018 112 9019
refl 14218
law 14222
subst 14220 1156 931 14221 14223
+ 1 3275
= 14216 14225
refl 14215
law 14227
subst 14226 2593 2528 9020 14228
subst 14217 14218 14179 14224 14229
* 249 8
+ 9011 9017
= 14231 14232
* 676 8
* 676 5
+ 14235 11698
= 14234 14236
all 14237
spec 74 378 1374
spec 14238 1 14239
spec 14233 112 14240
subst 14214 14215 14179 14230 14241
refl 14211
law 14243
subst 14213 14205 14179 14242 14244
+ 1 14208
= 14209 14246
= 14207 1
+ 59 9159
+ 69 4914
= 14250 11391
refl 14249
law 14252
subst 14251 59 64 10584 14253
spec 8557 1 8558
spec 72 112 14255
subst 14248 14249 14178 14254 14256
refl 14206
law 14258
subst 14247 14204 14178 14257 14259
subst 14210 14211 14180 14245 14260
* 14175 1
+ 70 9017
= 14262 14263
* 135 1
+ 424 59
= 14265 14266
all 14267
spec 80 5 1374
spec 14268 378 14269
spec 14264 3458 14270
subst 14177 14206 14180 14261 14271
subst 14177 14180 14168 14203 14272
* 14173 113
* 14175 3511
= 14275 14262
refl 14274
law 14277
subst 14276 113 3458 13741 14278
* 1 3511
= 14170 14280
spec 8649 5 8650
refl 14169
law 14283
subst 14281 633 14173 14282 14284
subst 14172 14274 14174 14279 14285
subst 14172 14174 14168 14273 14286
subst 14171 14169 14168 14287 14284
+ 2528 9159
+ 64 14289
+ 931 14290
+ 971 4914
+ 9183 14292
+ 4822 14293
= 14294 1
+ 931 14289
+ 64 14296
+ 4822 14292
+ 9183 14298
= 14299 9201
= 14298 1
+ 931 9159
+ 2528 14302
+ 4822 4914
+ 971 14304
= 14305 8416
+ 4822 1
+ 1 4822
= 14307 14308
spec 15 931 1374
spec 14309 9159 14310
refl 14303
law 14312
subst 14306 14302 14166 14311 14313
+ 4822 8416
+ 971 14307
= 14315 14316
+ 4849 8
+ 4849 1
+ 5 14319
= 14318 14320
all 14321
spec 34 931 1374
spec 14322 2528 14323
spec 14317 9159 14324
subst 14301 14303 14167 14314 14325
refl 14297
law 14327
subst 14300 14296 14167 14326 14328
+ 4822 9201
+ 9183 14307
= 14330 14331
spec 14322 64 14323
spec 14332 14289 14333
subst 14295 14297 14168 14329 14334
* 633 1
+ 9159 14336
+ 931 14337
+ 4822 14156
= 14339 14307
= 14156 1
+ 64 2528
+ 9159 14342
+ 9183 971
+ 4914 14344
= 14345 1
+ 9159 2528
+ 64 14347
+ 4914 971
+ 9183 14349
= 14350 9201
spec 11392 2528 11393
refl 14348
law 14353
subst 14351 14347 14289 14352 14354
+ 4914 9201
= 14356 14199
spec 11554 64 11555
spec 14357 2528 14358
subst 14346 14348 14290 14355 14359
= 14156 10524
= 14155 1
* 14173 1
* 14175 5
= 14364 1
+ 59 2593
+ 69 9011
= 14367 1
+ 64 2593
+ 9183 9011
= 14370 9201
refl 14369
law 14372
subst 14371 2593 2528 9020 14373
= 14367 9024
refl 14366
law 14376
subst 14375 59 64 10584 14377
subst 14368 14369 14342 14374 14378
spec 14264 1 14270
subst 14365 14366 14342 14379 14380
= 14155 64
refl 14336
law 14383
subst 14382 633 14173 14282 14384
subst 14362 14363 14342 14381 14385
refl 14337
law 14387
subst 14361 14336 14342 14386 14388
subst 14341 14343 14290 14360 14389
refl 14338
law 14391
subst 14340 14337 14290 14390 14392
+ 1 14156
= 14157 14394
+ 1156 14337
refl 14396
law 14397
subst 14395 1156 931 14221 14398
subst 14165 14338 14291 14393 14399
subst 14165 14291 14168 14335 14400
subst 14165 14168 14169 14288 14401
subst 14159 113 17 14164 14402
subst 14149 633 127 14154 14403
mp 14145 14146 14404
intro 14405
mp 14142 1374 14406
intro 14407
gen 14408
mp 116 1374 14409
intro 14410
dne 14411
mp 14137 1374 14412
intro 14413
gen 14414
mp 131 1374 14415
intro 14416
dne 14417
intro 14418
intro 14419
gen 14420
gen 14421
gen 14422
gen 14423
mp 158 14132 14424
intro 14425
+ 3421 1
= 14427 133
imp 14428 89
all 14429
imp 14430 89
+ 1159 1
= 14432 3421
imp 14433 89
all 14434
imp 14435 89
+ 3421 8
= 14437 133
spec 14434 8 1374
+ 1159 18
= 14440 3458
+ 8333 1
= 14440 14442
= 14440 1
+ 5 3484
+ 1 14445
+ 633 113
+ 8333 3511
= 1 14448
= 14448 1
+ 14173 3458
+ 14175 14097
= 14452 1
+ 1 3484
+ 5 14454
spec 32 3484 8804
+ 378 3458
+ 5 14457
+ 249 14097
+ 17 14459
= 14460 25
= 14459 1
+ 1 3421
+ 5 1159
= 14464 8
spec 8649 112 8650
refl 14463
law 14467
subst 14465 3421 3484 14466 14468
+ 676 8
+ 5 1496
= 14470 14471
all 14472
spec 34 378 1374
spec 14473 1 14474
spec 3449 112 14475
subst 14462 14463 14454 14469 14476
refl 14458
law 14478
subst 14461 14457 14454 14477 14479
+ 14175 1
+ 17 1379
= 14481 14482
spec 8446 378 8447
spec 14483 3458 14484
subst 14453 14458 14455 14480 14485
subst 14453 14455 14446 14456 14486
+ 14173 113
+ 14175 3511
= 14489 14481
refl 14488
law 14491
subst 14490 113 3458 13741 14492
+ 1 3511
= 14448 14494
refl 14447
law 14496
subst 14495 633 14173 14282 14497
subst 14450 14488 14451 14493 14498
subst 14450 14451 14446 14487 14499
subst 14449 14447 14446 14500 14497
+ 3484 13
+ 127 249
+ 14503 8498
= 14504 1
+ 1 14173
+ 112 14506
+ 5 14175
+ 127 14508
= 14509 1
+ 112 14173
+ 1 14511
+ 127 14175
+ 5 14513
= 14514 8
+ 127 25
= 14516 14083
spec 8946 5 8947
spec 14517 378 14518
refl 14512
law 14520
subst 14515 14511 14445 14519 14521
spec 3494 14173 8954
subst 14510 14512 14446 14522 14523
+ 378 13
+ 112 14525
+ 249 8498
+ 127 14527
= 14528 128
= 14527 1
+ 1 633
+ 5 8333
= 14532 8
refl 14531
law 14534
subst 14533 633 14173 14282 14535
spec 3449 5 14475
subst 14530 14531 14506 14536 14537
refl 14526
law 14539
subst 14529 14525 14506 14538 14540
+ 14503 1
+ 127 1379
= 14542 14543
+ 633 1
= 14545 8943
all 14546
spec 23 112 1374
spec 14547 378 14548
spec 14544 13 14549
subst 14505 14526 14507 14541 14550
subst 14505 14507 14446 14524 14551
+ 3484 8
+ 14503 18
= 14554 14542
refl 14553
law 14556
subst 14555 8 13 8746 14557
+ 1 18
= 14440 14559
refl 14437
law 14561
subst 14560 3421 3484 14466 14562
subst 14444 14553 14502 14558 14563
subst 14444 14502 14446 14552 14564
subst 14444 14446 14447 14501 14565
subst 14443 113 17 14164 14566
subst 14441 633 127 14154 14567
mp 14438 14439 14568
intro 14569
mp 14436 1374 14570
intro 14571
gen 14572
mp 116 1374 14573
intro 14574
dne 14575
mp 14431 1374 14576
intro 14577
gen 14578
mp 131 1374 14579
intro 14580
dne 14581
intro 14582
intro 14583
gen 14584
gen 14585
gen 14586
gen 14587
mp 145 14426 14588
intro 14589
= 3492 17
spec 13655 8 1374
+ 378 18
= 14593 1
= 14593 13
= 1 5947
subst 14596 3511 112 1374 6077
refl 112
law 14598
subst 10327 112 3511 14597 14599
+ 1 14097
+ 5947 5
= 1 14602
= 14602 1
+ 6249 5
= 14605 1
+ 5 7309
spec 32 127 8804
+ 17 633
= 14609 25
spec 3438 1 3439
refl 3493
law 14612
subst 14610 128 7309 14611 14613
+ 6249 1
+ 17 1273
= 14615 14616
spec 8446 127 8447
spec 14617 1 14618
subst 14606 3493 14607 14614 14619
subst 14606 14607 14601 14608 14620
= 14602 13
spec 3438 5 3439
refl 3512
law 14624
subst 14622 3511 14097 14623 14625
subst 14604 14106 14601 14621 14626
subst 14603 3512 14601 14627 14625
+ 127 13
+ 378 8498
= 14630 1
+ 5 5947
= 14632 8
refl 14494
law 14634
subst 14633 3511 14097 14623 14635
spec 3450 1 3451
spec 8945 5 14637
subst 14631 14494 14601 14636 14638
= 14593 1273
refl 3492
law 14641
subst 14640 8 13 8746 14642
subst 14594 14629 14601 14639 14643
subst 14594 14601 3512 14628 14644
subst 14595 3511 112 14600 14645
subst 14594 113 17 14164 14646
mp 14591 14592 14647
intro 14648
mp 13657 1374 14649
intro 14650
gen 14651
mp 116 1374 14652
intro 14653
dne 14654
mp 1985 1374 14655
intro 14656
gen 14657
mp 116 1374 14658
intro 14659
dne 14660
intro 14661
intro 14662
gen 14663
gen 14664
gen 14665
mp 126 14590 14666
intro 14667
= 11103 1
spec 106 0 1374
= 3192 1
subst 14671 5 1 1374 11107
mp 14669 14670 14672
intro 14673
intro 14674
gen 14675
gen 14676
mp 111 14668 14677
intro 14678
= 11128 193
spec 100 51 1374
= 1 6
subst 14682 193 222 11147 13894
subst 11132 222 193 14683 11130
mp 14680 14681 14684
intro 14685
gen 14686
mp 103 14679 14687
intro 14688
spec 95 1 1374
spec 3 1 1374
mp 3 14690 14691
intro 14692
gen 14693
mp 98 14689 14694
intro 14695
= 11133 1
spec 90 0 1374
mp 14697 14698 11137
intro 14699
gen 14700
mp 93 14696 14701
intro 14702
* 69 193
* 5 193
* 17 14705
= 14704 14706
imp 84 14707
all 14708
* 59 0
* 1 0
* 5 14711
= 14710 14712
ind 84
* 69 0
= 14715 1
* 5 0
= 13585 70
= 1 14717
mul0 1
law 14720
refl 14711
law 14722
subst 14719 14711 0 14721 14723
refl 14717
law 14725
subst 14718 0 14711 14724 14726
= 1 13585
mul0 5
law 14729
subst 14728 14717 0 14730 14726
subst 2399 14717 14712 14727 14731
mul0 59
law 14733
subst 14716 0 14712 14732 14734
mp 14713 14714 14735
* 507 6
= 14737 1
+ 82 69
* 507 5
+ 14740 507
= 14741 1
+ 83 69
+ 11805 507
= 14744 1
+ 59 5
* 17 14746
+ 69 17
* 112 14748
= 14749 424
* 17 6
= 1 14751
mulS 5 1
law 14753
refl 14705
law 14755
subst 14752 14705 14746 14754 14756
refl 14747
law 14758
subst 14750 14746 14705 14757 14759
= 1 14749
+ 69 1
* 112 14762
+ 11805 424
= 14763 14764
spec 9377 59 9378
spec 14765 5 14766
subst 14761 14747 14743 14767 14759
subst 14745 14747 14706 14760 14768
= 14741 10889
refl 14739
law 14771
subst 14770 82 83 1374 14772
subst 14742 14743 14706 14769 14773
mulS 69 1
law 14775
subst 14738 14739 14706 14774 14776
intro 14777
gen 14778
mp 14709 14736 14779
gen 14780
gen 14781
mp 87 14703 14782
intro 14783
+ 112 17
* 14785 5
= 14786 1
* 1 18
* 5 14785
= 14789 1
+ 4745 64
+ 9159 9183
= 14792 1
+ 70 64
+ 148 9183
= 14795 13537
spec 66 1 1374
spec 65 5 14797
refl 14794
law 14799
subst 14796 64 59 14798 14800
+ 1 9183
= 14792 14802
spec 65 17 14797
refl 14791
law 14805
subst 14803 4745 70 14804 14806
subst 14793 14794 77 14801 14807
* 5 113
+ 9159 59
= 14809 14810
spec 73 17 8593
spec 14811 5 14812
subst 14790 14791 77 14808 14813
* 14785 1
* 1 14785
= 14815 14816
spec 66 18 1374
spec 14817 1 14818
subst 14787 14788 77 14814 14819
gen 14820
gen 14821
gen 14822
mp 81 14784 14823
intro 14824
* 17 13918
* 17 193
+ 69 14827
= 14826 14828
imp 72 14829
all 14830
* 5 11133
+ 59 14717
= 14832 14833
ind 72
* 17 11103
= 14836 1
= 69 1
+ 59 0
+ 69 0
= 14840 14762
refl 14839
law 14842
subst 14841 0 14717 14731 14843
= 1 14840
add0 59
law 14846
subst 14845 14839 59 14847 14843
subst 14838 14839 14833 14844 14848
= 14836 70
refl 14832
law 14851
subst 14850 11133 1 11137 14852
subst 14837 59 14833 14849 14853
mp 14834 14835 14854
* 112 13932
= 14856 1
* 17 9
s 18
* 112 14859
= 14860 1
+ 68 17
* 112 18
+ 14863 112
= 14864 1
+ 71 17
+ 507 148
+ 14867 112
= 14868 1
+ 70 17
+ 69 14870
+ 148 112
+ 507 14872
+ 507 1
= 14873 14874
* 112 6
= 1 14876
mulS 17 1
law 14878
refl 14827
law 14880
subst 14877 14827 14870 14879 14881
refl 14871
law 14883
subst 14875 14870 14827 14882 14884
+ 14867 1
+ 507 13537
= 14886 14887
+ 3081 5
+ 14889 1
+ 3081 8
= 14890 14891
all 14892
spec 23 69 1374
spec 14893 70 14894
spec 14888 17 14895
subst 14869 14871 14828 14885 14896
= 14864 3458
refl 14862
law 14899
subst 14898 68 71 1374 14900
subst 14865 14866 14828 14897 14901
mulS 17 8
law 14903
subst 14861 14862 14828 14902 14904
= 14856 424
addS 5 1
law 14907
refl 14826
law 14909
subst 14906 13918 9 14908 14910
subst 14857 14858 14828 14905 14911
intro 14912
gen 14913
mp 14831 14855 14914
gen 14915
gen 14916
mp 75 14825 14917
intro 14918
= 14705 12665
imp 65 14920
all 14921
= 14711 48
ind 65
= 14717 1
* 0 5
= 1 14926
spec 49 1 1374
refl 48
law 14929
subst 14927 48 0 14928 14930
subst 14925 0 48 14931 14721
mp 14923 14924 14932
= 14751 1
= 14748 1
+ 64 5
* 6 17
= 1 14937
spec 62 1 1374
spec 61 5 14939
refl 12665
law 14941
subst 14938 12665 14936 14940 14942
= 14748 42
refl 14746
law 14945
subst 14944 59 64 1374 14946
subst 14935 14936 12665 14943 14947
subst 14934 14746 12665 14948 14754
intro 14949
gen 14950
mp 14922 14933 14951
gen 14952
mp 67 14919 14953
intro 14954
* 6 193
+ 14705 193
= 14956 14957
imp 61 14958
all 14959
+ 14711 0
= 12789 14961
ind 61
= 12793 1
+ 14717 0
= 1 14965
add0 14711
law 14967
refl 14961
law 14969
subst 14966 14961 14711 14968 14970
subst 2399 14711 14961 14971 14724
subst 14964 0 14961 14972 12797
mp 14962 14963 14973
* 168 6
= 14975 1
+ 11356 168
= 14977 1
+ 60 6
+ 69 5
+ 14980 168
= 14981 1
+ 60 5
s 14983
+ 14980 17
s 14985
= 14986 1
+ 14746 1
s 14988
+ 14748 5
s 14990
= 14991 1
+ 14746 193
+ 14748 6
= 14994 13920
refl 14993
law 14996
subst 14995 14746 14705 14757 14997
= 1 14994
addS 14746 1
law 15000
subst 14999 14993 14989 15001 14997
subst 14992 14993 14957 14998 15002
= 14986 193
+ 14980 1
+ 14762 5
= 15005 15006
+ 603 1
+ 14874 5
= 15008 15009
all 15010
spec 29 59 1374
spec 15011 1 15012
spec 15007 5 15013
refl 14984
law 15015
subst 15004 14983 14988 15014 15016
subst 14987 14989 14957 15003 15017
addS 60 5
law 15019
subst 14982 14984 14957 15018 15020
= 14977 13924
subst 15022 58 60 1374 12917
subst 14978 14979 14957 15021 15023
mulS 6 1
law 15025
subst 14976 12915 14957 15024 15026
intro 15027
gen 15028
mp 14960 14974 15029
gen 15030
mp 63 14955 15031
intro 15032
* 51 193
= 15034 193
imp 56 15035
all 15036
* 51 0
= 15038 0
ind 56
mul0 51
law 15041
mp 15039 15040 15042
* 51 6
= 15044 1
+ 55 51
+ 234 51
= 15047 1
+ 55 0
s 15049
+ 234 0
s 15051
= 15052 1
s 55
= 235 193
refl 15054
law 15056
subst 15055 55 1 1374 15057
= 15052 193
add0 55
law 15060
refl 15050
law 15062
subst 15059 15049 55 15061 15063
subst 15053 15054 193 15058 15064
addS 55 0
law 15066
subst 15048 15050 193 15065 15067
mulS 51 1
law 15069
subst 15045 15046 193 15068 15070
intro 15071
gen 15072
mp 15037 15043 15073
mp 57 15033 15074
intro 15075
= 8540 1
+ 14711 1
+ 14717 5
= 15079 1
= 15079 13
refl 15078
law 15082
subst 15081 14711 0 14721 15083
subst 15080 2 1 14691 15084
mulS 1 0
law 15086
subst 15077 15078 1 15085 15087
gen 15088
mp 54 15076 15089
intro 15090
* 0 193
= 15092 0
imp 49 15093
all 15094
* 0 0
= 15096 0
ind 49
mul0 0
law 15099
mp 15097 15098 15100
* 0 6
= 15102 1
+ 48 0
+ 14926 0
= 15105 1
add0 48
law 15107
subst 15106 48 0 1374 15108
mulS 0 1
law 15110
subst 15103 15104 0 15109 15111
intro 15112
gen 15113
mp 15095 15101 15114
mp 50 15091 15115
intro 15116
= 113 25
imp 15118 4013
= 128 8
= 127 5
imp 15120 15121
all 15122
spec 40 17 1374
spec 15123 5 15124
spec 15119 1 15125
= 135 1
= 13980 1
spec 14 5 11129
subst 15128 13 8 15129 1374
subst 15127 42 8 15130 14016
mp 36 15126 15131
intro 15132
gen 15133
gen 15134
gen 15135
mp 47 15117 15136
intro 15137
+ 17 193
= 15139 13918
imp 15140 37
imp 38 15141
all 15142
= 11103 11133
imp 15144 104
ind 38
subst 14671 11133 1 11137 1374
subst 3817 11103 1 15147 13937
intro 15148
mp 15145 15146 15149
= 13975 9
inj 25 8
law 15152
+ 112 6
= 15154 1
subst 15155 13918 9 14908 1374
= 1 15154
addS 17 1
law 15158
refl 15139
law 15160
subst 15157 15139 13975 15159 15161
subst 13978 15139 9 15156 15162
mp 15151 15153 15163
mp 36 1374 15164
intro 15165
intro 15166
gen 15167
mp 15143 15150 15168
gen 15169
gen 15170
mp 41 15138 15171
intro 15172
+ 112 18
= 15174 1
+ 14785 5
= 15176 1
+ 8498 1
+ 17 112
+ 15179 1
= 15180 9228
spec 8446 17 8447
spec 15181 1 15182
= 15176 13
spec 3459 5 3460
refl 19
law 15186
subst 15184 18 8498 15185 15187
subst 15177 15178 31 15183 15188
= 1 15176
+ 14785 1
= 15191 9227
spec 3514 5 3515
spec 15192 1 15193
subst 15190 19 20 15194 15187
subst 15175 19 31 15189 15195
gen 15196
gen 15197
gen 15198
mp 35 15173 15199
intro 15200
+ 17 13
+ 135 17
= 1 15203
spec 3514 1 3515
spec 8445 5 15205
refl 26
law 15207
subst 15204 26 15202 15206 15208
= 15174 113
refl 20
law 15211
subst 15210 8 13 8746 15212
subst 15175 15202 26 15209 15213
subst 15177 20 26 15214 15194
gen 15215
gen 15216
gen 15217
mp 30 15201 15218
intro 15219
+ 18 193
+ 17 13918
= 15221 15222
imp 21 15223
all 15224
+ 8 0
+ 5 11133
= 15226 15227
ind 21
+ 18 0
= 15230 1
= 18 25
= 1 11103
refl 11133
law 15234
subst 15233 11133 1 11137 15235
refl 8
law 15237
subst 15232 1 11133 15236 15238
add0 8
law 15240
subst 15231 8 15227 15239 15241
mp 15228 15229 15242
+ 14785 6
= 15244 1
s 19
s 15176
= 15247 1
s 20
s 15174
= 15250 1
+ 17 9
+ 112 14859
= 15253 113
= 1 13932
subst 15255 13918 9 14908 13948
refl 15252
law 15257
subst 15254 9 13918 15256 15258
= 1 15253
addS 17 8
law 15261
subst 15260 15252 15249 15262 15258
subst 15251 15252 15222 15259 15263
= 15247 193
refl 15246
law 15266
subst 15265 19 20 1374 15267
subst 15248 15249 15222 15264 15268
addS 18 1
law 15270
subst 15245 15246 15222 15269 15271
intro 15272
gen 15273
mp 15225 15243 15274
gen 15275
gen 15276
mp 24 15220 15277
intro 15278
= 13918 11075
imp 14 15280
all 15281
= 11133 2
ind 14
+ 0 5
= 1 15285
refl 2
law 15287
subst 15286 2 1 14691 15288
subst 14669 1 2 15289 11137
mp 15283 15284 15290
= 14859 1
s 13
= 1 11078
spec 11 1 1374
spec 10 5 15295
subst 15294 11075 15293 15296 11149
= 14859 193
refl 9
law 15299
subst 15298 8 13 1374 15300
subst 15292 15293 11075 15297 15301
subst 13933 9 11075 15302 14908
intro 15303
gen 15304
mp 15282 15291 15305
gen 15306
mp 16 15279 15307
intro 15308
+ 6 193
s 13918
= 15310 15311
imp 10 15312
all 15313
+ 193 0
= 15315 11134
ind 10
+ 6 0
= 15318 1
subst 13871 1 11133 15236 13894
add0 193
law 15321
subst 15319 193 11134 15320 15322
mp 15316 15317 15323
+ 168 6
= 15325 1
s 7
s 11081
= 15328 1
s 9
s 14859
= 15331 193
refl 15330
law 15333
subst 15332 9 13918 15256 15334
= 15328 193
refl 15327
law 15337
subst 15336 7 9 1374 15338
subst 15329 15330 15311 15335 15339
addS 6 1
law 15341
subst 15326 15327 15311 15340 15342
intro 15343
gen 15344
mp 15314 15324 15345
gen 15346
mp 12 15309 15347
intro 15348
+ 0 193
= 15350 193
imp 3 15351
all 15352
+ 0 0
= 15354 0
ind 3
add0 0
law 15357
mp 15355 15356 15358
+ 0 6
= 15360 1
s 2
s 15285
= 15363 193
refl 15362
law 15365
subst 15364 2 1 1374 15366
addS 0 1
law 15368
subst 15361 15362 193 15367 15369
intro 15370
gen 15371
mp 15353 15359 15372
mp 4 15349 15373"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 + n5) = n1))))))))))) :=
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
