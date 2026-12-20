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
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n8
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 39
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 39
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
s 25
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 69
all 109
all 110
s 32
+ 112 3
s 76
* 114 5
s 115
= 113 116
imp 117 9
all 118
imp 119 9
* 3 116
+ 121 32
= 13 122
imp 123 9
all 124
imp 125 9
imp 126 9
imp 120 127
imp 128 9
imp 129 9
imp 111 130
imp 131 9
imp 132 9
imp 22 133
imp 134 9
imp 135 9
all 136
imp 137 9
imp 138 9
all 139
imp 140 9
* 5 32
= 3 142
imp 141 143
imp 103 144
all 145
all 146
all 147
all 148"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
s 449
= 169 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 517
all 1025
all 1026
* 127 362
s 1028
+ 1029 1
s 226
* 1031 5
s 1032
= 1030 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 1028
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
imp 1046 89
imp 1027 1047
imp 1048 89
imp 1049 89
imp 357 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 386 1033
imp 1059 89
all 1060
imp 1061 89
+ 1038 112
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 1070 89
imp 1027 1071
imp 1072 89
imp 1073 89
imp 357 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
s 501
= 169 1083
imp 1084 89
all 1085
imp 1086 89
* 5 939
s 1088
+ 1089 1
= 1090 368
imp 1091 89
all 1092
imp 1093 89
+ 373 1088
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 292 1102
imp 1087 1103
all 1104
all 1105
s 444
* 1107 5
s 1108
= 224 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 127
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1106 1123
imp 1124 89
imp 1125 89
imp 357 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 386 1109
imp 1135 89
all 1136
imp 1137 89
+ 1114 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1106 1147
imp 1148 89
imp 1149 89
imp 357 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 104
imp 1134 1159
* 5 112
s 939
= 169 1162
imp 1163 89
all 1164
imp 1165 89
v n10
* 5 1167
s 1168
+ 1169 1
= 1170 368
imp 1171 89
all 1172
imp 1173 89
+ 373 1168
= 127 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 292 1182
imp 1166 1183
all 1184
all 1185
s 1020
* 1187 5
s 1188
= 224 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 127
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 357 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 386 1189
imp 1215 89
all 1216
imp 1217 89
+ 1194 112
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1186 1227
imp 1228 89
imp 1229 89
imp 357 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 104
imp 1214 1239
all 1240
v n11
* 5 1242
s 1243
+ 1244 1
= 1245 368
imp 1246 89
all 1247
imp 1248 89
+ 373 1243
= 127 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 292 1257
imp 500 1258
all 1259
all 1260
imp 1261 572
imp 1262 89
imp 1263 89
imp 357 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1261 536
imp 1273 89
imp 1274 89
imp 357 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 104
imp 1272 1284
all 1285
all 1286
hyp
spec 588 112 1288
spec 1287 168 1289
spec 1241 1 1290
spec 1160 1161 1291
mp 1082 1292 1288
= 169 501
imp 1294 89
all 1295
imp 1296 89
imp 1297 1103
all 1298
all 1299
* 444 5
s 1301
= 386 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 112
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1300 1316
imp 1317 89
imp 1318 89
imp 357 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
* 112 449
s 1328
+ 1329 1
= 1330 1109
imp 1331 89
all 1332
imp 1333 89
+ 1114 1328
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1106 1343
imp 1344 89
imp 1345 89
imp 357 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1327 1354
imp 900 1183
all 1356
all 1357
imp 1358 977
imp 1359 89
imp 1360 89
imp 357 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 448 1183
all 1370
all 1371
* 112 501
s 1373
+ 1374 1
= 1375 471
imp 1376 89
all 1377
imp 1378 89
+ 476 1373
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1372 1388
imp 1389 89
imp 1390 89
imp 357 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1369 1399
all 1400
spec 1018 112 1288
spec 1401 17 1402
spec 1355 5 1403
mp 583 1404 1288
mp 1058 1293 1405
intro 1406
intro 1407
gen 1408
gen 1409
gen 1410
gen 1411
intro 1412
* 225 449
s 1414
+ 1415 1
= 1416 1109
imp 1417 89
all 1418
imp 1419 89
+ 1114 1414
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 1428 89
imp 1106 1429
imp 1430 89
imp 1431 89
imp 357 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
= 7 690
imp 1441 89
all 1442
imp 1443 89
* 1 690
+ 1445 5
= 362 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 292
imp 1087 1454
all 1455
all 1456
imp 1457 89
imp 1428 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 820 292
imp 1166 1466
all 1467
all 1468
imp 1469 89
imp 1226 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
* 17 127
= 939 908
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 906 1484
imp 1485 89
imp 1486 292
imp 900 1487
all 1488
all 1489
imp 1490 89
imp 896 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
all 1499
all 1500
spec 931 5 1288
spec 1501 1 1502
spec 929 246 1503
spec 1478 1479 1504
* 362 501
s 1506
+ 1507 1
= 1508 1189
imp 1509 89
all 1510
imp 1511 89
+ 1194 1506
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1186 1521
imp 1522 89
imp 1523 89
imp 357 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
s 1167
= 169 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 1258
all 1538
all 1539
* 449 939
s 1541
+ 1542 1
s 1083
* 1544 5
s 1545
= 1543 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 1541
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
imp 1540 1560
imp 1561 89
imp 1562 89
imp 357 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 112 350
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 348 1576
imp 1577 89
= 225 285
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 283 1583
imp 1584 89
= 225 1175
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1174 1590
imp 1591 89
imp 1585 1592
imp 1166 1593
all 1594
all 1595
= 112 1513
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1512 1601
imp 1602 89
imp 1603 89
imp 1596 1604
imp 1605 89
imp 1606 89
imp 1578 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
spec 1569 5 1288
spec 1610 1 1288
* 51 112
s 1615
= 342 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 51
= 127 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
= 415 444
imp 1630 89
all 1631
imp 1632 89
= 415 1020
imp 1634 89
all 1635
imp 1636 89
* 51 127
s 1638
= 7 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 5
= 225 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
* 51 17
s 1653
= 7 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 5
= 112 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
imp 1652 1667
imp 1637 1668
spec 1456 0 1288
spec 1669 51 1670
spec 419 225 1288
mp 1633 1671 1672
mp 1629 1673 1288
mp 357 1288 1674
= 5 449
imp 1676 89
* 366 225
s 1678
= 1090 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 1088
= 362 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
+ 366 1
= 1693 1083
imp 1694 89
all 1695
imp 1696 89
s 246
+ 1698 1
= 1699 1162
imp 1700 89
all 1701
imp 1702 89
* 1698 362
s 1704
= 7 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 5
= 449 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
* 1698 127
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 225 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1718 1733
imp 1703 1734
* 1 501
imp 915 1453
imp 1537 1737
all 1738
spec 1739 6 1288
spec 1735 1736 1740
= 386 5
imp 1742 89
all 1743
imp 1744 89
= 1699 6
imp 1746 89
all 1747
imp 1748 89
imp 1745 1749
spec 175 6 1288
spec 1750 449 1751
mp 1297 1752 1288
mp 1697 1741 1753
= 386 939
imp 1755 89
all 1756
imp 1757 89
* 246 362
s 1759
= 7 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 5
= 449 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
= 1170 1705
imp 1774 89
all 1775
imp 1776 89
+ 1710 1168
= 449 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1784 89
imp 1773 1785
imp 1758 1786
= 169 1167
imp 1788 89
all 1789
imp 1790 89
* 366 449
s 1792
= 1245 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 1243
= 501 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
imp 915 1806
imp 1791 1807
all 1808
spec 1809 5 1288
spec 1787 1 1810
mp 1297 1811 1288
all 1739
s 1242
= 169 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 949
all 1819
all 1820
= 386 1162
imp 1822 89
all 1823
imp 1824 89
imp 333 1773
imp 1825 1826
imp 1821 1827
v n12
s 1829
= 169 1830
imp 1831 89
all 1832
imp 1833 89
* 168 939
s 1835
= 7 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 5
= 1167 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 915
imp 1834 1850
all 1851
all 1852
imp 1453 915
imp 1537 1854
imp 1853 1855
all 1856
* 168 1167
s 1858
= 7 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 5
= 1242 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1872 948
imp 805 1873
all 1874
all 1875
imp 820 948
imp 956 1877
imp 1876 1878
all 1879
all 1880
* 168 1242
s 1882
= 7 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 5
= 1829 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
= 1167 813
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 811 1901
imp 1902 89
imp 1896 1903
imp 805 1904
all 1905
all 1906
= 501 861
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 859 1912
imp 1913 89
imp 1914 1849
imp 956 1915
imp 1907 1916
all 1917
all 1918
all 1919
* 168 1829
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
v n13
* 1 1922
+ 1928 5
= 1927 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1926 1934
imp 1935 89
imp 1936 820
imp 805 1937
all 1938
all 1939
imp 963 1872
imp 956 1941
imp 1940 1942
all 1943
all 1944
all 1945
all 1946
v n14
= 1948 941
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 938 1953
imp 1954 89
imp 1955 820
imp 805 1956
all 1957
all 1958
= 1829 813
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 811 1964
imp 1965 89
imp 963 1966
imp 956 1967
imp 1959 1968
all 1969
all 1970
all 1971
all 1972
all 1973
spec 972 225 1288
spec 1974 127 1975
spec 1947 112 1976
spec 1920 17 1977
spec 1881 1020 1978
spec 1857 5 1979
spec 1828 1 1980
mp 1813 1981 1288
mp 1087 1982 1288
mp 292 1983 1288
mp 1453 1812 1984
mp 1692 1754 1985
intro 1986
= 25 501
imp 1988 89
all 1989
imp 1990 89
= 17 1
imp 1992 89
imp 1993 1745
imp 121 1994
spec 210 5 1288
spec 1995 449 1996
= 386 6
imp 1998 89
all 1999
imp 2000 89
imp 2001 121
spec 620 5 1288
spec 2002 449 2003
mp 1087 2004 1288
mp 1991 1997 2005
mp 1677 2006 1288
mp 1297 1987 2007
mp 1102 1288 2008
intro 2009
* 17 1167
s 2011
+ 2012 1
s 6
* 2014 127
s 2015
= 2013 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 2011
= 225 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
= 1 17
refl 5
law 2031
subst 2030 5 449 1288 2032
s 1162
* 2034 127
s 2035
= 1170 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 1168
= 225 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
* 1083 112
s 2050
= 7 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 5
= 127 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
+ 1020 1
= 2065 2051
imp 2066 89
all 2067
imp 2068 89
+ 2056 449
= 127 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
+ 1083 1
* 1162 127
s 2079
= 2078 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 501
= 225 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
= 7 2080
imp 2094 89
all 2095
imp 2096 89
+ 2085 5
= 225 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
= 449 1
imp 2105 2106
imp 2093 2107
* 1533 225
s 2109
= 169 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 17
= 362 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
= 7 2110
imp 2124 89
all 2125
imp 2126 89
+ 2115 5
= 362 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
imp 2135 104
imp 2123 2136
all 2137
= 169 1760
imp 2139 89
all 2140
imp 2141 89
+ 1765 17
= 449 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 1773 104
imp 2150 2151
all 2152
all 2153
= 501 314
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 312 2159
imp 2160 89
= 501 326
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 325 2166
imp 2167 89
imp 2168 104
imp 2161 2169
all 2170
all 2171
all 2172
spec 339 112 1288
spec 2173 17 2174
spec 2154 449 2175
spec 2138 362 2176
spec 2108 1 2177
* 1083 225
s 2179
= 2065 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 449
= 362 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
= 2078 1083
imp 2194 89
all 2195
imp 2196 89
+ 1162 1
= 2198 1162
imp 2199 89
all 2200
imp 2201 89
* 1162 362
s 2203
= 7 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 5
= 449 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 2105
imp 2202 2218
spec 1739 449 1288
spec 2219 362 2220
spec 92 1020 1288
mp 2197 2221 2222
mp 2193 2223 1288
mp 2077 2178 2224
= 169 734
imp 2226 89
all 2227
imp 2228 89
* 1 734
+ 2230 17
= 225 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
subst 2238 5 449 1288 1288
mp 2064 2225 2239
subst 2049 362 1 2240 1288
subst 2029 449 5 2033 2241
mp 1102 1288 2242
intro 2243
mp 1677 2010 2244
intro 2245
dne 2246
intro 2247
intro 2248
gen 2249
gen 2250
mp 1106 1288 2251
mp 1428 2252 1288
intro 2253
mp 1431 1675 2254
intro 2255
mp 1434 1614 2256
intro 2257
mp 1612 1613 2258
intro 2259
intro 2260
mp 1457 1288 1288
intro 2262
intro 2263
mp 1459 1288 2264
intro 2265
dne 2266
mp 1457 2261 2267
intro 2268
mp 1428 1288 1288
intro 2270
intro 2271
mp 1459 1288 2272
intro 2273
dne 2274
mp 1428 2269 2275
intro 2276
mp 1460 2277 1288
mp 1571 1288 2278
intro 2279
gen 2280
mp 1462 1288 2281
intro 2282
dne 2283
mp 1532 1288 2284
intro 2285
gen 2286
mp 1465 1505 2287
intro 2288
dne 2289
intro 2290
mp 896 1288 1288
intro 2292
intro 2293
mp 978 1288 2294
intro 2295
dne 2296
mp 896 2291 2297
intro 2298
mp 976 1288 1288
intro 2300
intro 2301
mp 978 1288 2302
intro 2303
dne 2304
mp 976 2299 2305
intro 2306
mp 979 1288 1288
intro 2308
intro 2309
mp 981 1288 2310
intro 2311
dne 2312
mp 979 2307 2313
intro 2314
mp 357 1288 1288
intro 2316
intro 2317
mp 981 1288 2318
intro 2319
dne 2320
mp 357 2315 2321
intro 2322
mp 982 2323 1288
mp 1440 1288 2324
intro 2325
gen 2326
mp 984 1288 2327
intro 2328
dne 2329
mp 1058 1288 2330
intro 2331
gen 2332
mp 987 1288 2333
intro 2334
dne 2335
intro 2336
gen 2337
gen 2338
gen 2339
mp 1019 1413 2340
intro 2341
* 246 449
s 2343
= 7 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 5
= 501 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
all 2358
imp 948 89
all 2360
imp 2361 89
= 1167 285
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 283 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
all 2372
spec 442 362 1288
spec 2373 225 2374
spec 2362 5 2375
= 169 2344
imp 2377 89
all 2378
imp 2379 89
+ 2349 17
= 501 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
* 223 501
s 2389
= 7 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 5
= 939 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
= 169 693
imp 2404 89
all 2405
imp 2406 89
* 1 693
+ 2408 17
= 362 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
= 7 693
imp 2417 89
all 2418
imp 2419 89
+ 2408 5
= 362 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
* 223 362
s 2429
= 169 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 17
= 449 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
= 7 2430
imp 2444 89
all 2445
imp 2446 89
+ 2435 5
= 449 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2447 2453
imp 2454 89
imp 2455 104
imp 2443 2456
* 226 449
s 2458
= 169 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 17
= 501 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
= 7 2459
imp 2473 89
all 2474
imp 2475 89
+ 2464 5
= 501 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 104
imp 2472 2485
all 2486
* 246 501
s 2488
= 169 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 17
= 939 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
= 7 2489
imp 2503 89
all 2504
imp 2505 89
+ 2494 5
= 939 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 104
imp 2502 2515
all 2516
all 2517
= 1167 314
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 312 2523
imp 2524 89
= 1167 326
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 325 2530
imp 2531 89
imp 2532 104
imp 2525 2533
all 2534
all 2535
all 2536
spec 339 225 1288
spec 2537 127 2538
spec 2518 17 2539
spec 2487 1 2540
spec 2457 5 2541
= 386 127
imp 2543 89
all 2544
imp 2545 89
= 224 225
imp 2547 89
all 2548
imp 2549 89
imp 2403 2455
imp 2550 2551
imp 900 1850
all 2553
spec 2554 17 1288
spec 2552 1 2555
mp 2546 2556 1288
mp 2357 2557 1288
mp 2428 2542 2558
mp 2416 2559 1288
subst 2403 1 5 2560 1288
mp 2388 1288 2561
intro 2562
gen 2563
mp 2359 2376 2564
intro 2565
dne 2566
intro 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
gen 2573
gen 2574
gen 2575
gen 2576
mp 973 2342 2577
intro 2578
imp 677 636
imp 597 2580
all 2581
+ 225 17
+ 2583 1
= 2584 5
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
imp 2591 89
imp 597 2592
imp 2593 89
imp 2594 89
all 2595
+ 362 112
+ 2597 1
= 2598 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 639 2603
imp 2604 89
imp 2605 89
imp 597 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
spec 649 113 1288
spec 2611 5 2612
imp 948 292
imp 500 2614
all 2615
all 2616
imp 2617 89
imp 571 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 915 868
imp 900 2627
all 2628
all 2629
imp 2630 89
all 2631
+ 225 1
= 2633 5
imp 2634 89
all 2635
imp 2636 89
= 8 225
imp 2638 89
all 2639
imp 2640 89
imp 2641 636
imp 597 2642
all 2643
+ 362 1
= 2645 5
imp 2646 89
all 2647
imp 2648 89
imp 948 868
imp 500 2650
all 2651
all 2652
imp 2653 89
all 2654
imp 2655 89
imp 2649 2656
imp 2644 2657
imp 597 2658
+ 449 1
= 2660 5
imp 2661 89
all 2662
imp 2663 89
imp 1849 868
imp 805 2665
all 2666
all 2667
imp 2668 89
all 2669
imp 2670 89
imp 2664 2671
imp 639 2672
imp 597 2673
all 2674
+ 501 1
= 2676 5
imp 2677 89
all 2678
imp 2679 89
= 1242 813
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 811 2685
imp 2686 89
imp 2687 868
imp 805 2688
all 2689
all 2690
imp 2691 89
all 2692
imp 2693 89
imp 2680 2694
imp 639 2695
imp 597 2696
all 2697
all 2698
spec 881 127 1288
spec 2699 112 2700
spec 2675 17 2701
spec 2659 1 2702
mp 597 2703 1288
mp 2582 2704 1288
= 2633 2583
imp 2706 89
all 2707
imp 2708 89
= 2645 2597
imp 2710 89
all 2711
imp 2712 89
imp 2602 2649
imp 2713 2714
= 2660 17
imp 2716 89
all 2717
imp 2718 89
imp 108 2664
imp 2719 2720
all 2721
+ 127 5
spec 125 127 1288
spec 2722 2723 2724
spec 2715 1 2725
= 2723 2723
spec 2707 5 1288
refl 2723
law 2729
mp 2727 2728 2730
intro 2731
mp 2709 2726 2732
mp 2588 2733 1288
mp 2637 2705 2734
+ 226 1
= 2736 1302
imp 2737 89
all 2738
imp 2739 89
+ 1307 225
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
imp 1849 292
imp 1297 2749
all 2750
all 2751
imp 2752 89
imp 2748 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
* 226 112
s 2762
= 224 2763
imp 2764 89
all 2765
imp 2766 89
* 1 2763
+ 2768 127
= 5 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
= 127 1446
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 1444 2781
imp 2782 89
= 112 1446
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 1444 2788
imp 2789 89
imp 2783 2790
imp 500 2791
all 2792
all 2793
imp 2794 89
imp 2776 2795
imp 2796 89
imp 2797 89
all 2798
imp 2641 725
imp 597 2800
all 2801
= 8 362
imp 2803 89
all 2804
imp 2805 89
imp 2806 791
imp 597 2807
all 2808
* 444 127
s 2810
= 169 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 17
= 5 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
= 225 813
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 811 2829
imp 2830 89
imp 2831 827
imp 1297 2832
all 2833
all 2834
imp 2835 89
imp 2824 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 632 2841
imp 2809 2842
imp 787 2843
imp 632 681
imp 597 2845
all 2846
= 5 2409
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2407 2852
imp 2853 89
= 362 908
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 906 2859
imp 2860 89
= 112 908
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 906 2866
imp 2867 89
imp 2861 2868
imp 805 2869
all 2870
all 2871
imp 2872 89
imp 2854 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 677 2878
imp 2847 2879
imp 673 2880
all 2881
spec 843 1 1288
spec 842 5 2883
spec 2882 112 2884
spec 2844 17 2885
mp 593 2886 1288
mp 2802 2887 1288
= 2598 17
imp 2889 89
all 2890
imp 2891 89
= 113 2597
imp 2893 89
all 2894
imp 2895 89
+ 449 127
= 128 2897
imp 2898 89
all 2899
imp 2900 89
+ 2897 1
= 2902 5
imp 2903 89
all 2904
imp 2905 89
imp 2906 853
imp 2901 2907
= 2633 17
imp 2909 89
all 2910
imp 2911 89
imp 108 2637
imp 2912 2913
all 2914
spec 125 17 1288
spec 2915 2583 2916
spec 2908 5 2917
+ 17 225
= 2919 2583
spec 2894 225 1288
+ 1 112
= 113 2922
spec 15 17 1288
spec 2923 225 2924
mp 2920 2921 2925
intro 2926
mp 2896 2918 2927
mp 2892 2928 1288
mp 117 2888 2929
+ 444 1
* 1020 5
s 2932
= 2931 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 362
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
= 169 939
imp 2947 89
all 2948
imp 2949 89
imp 1872 292
imp 2950 2951
all 2952
all 2953
imp 2954 89
imp 2946 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
spec 2961 1 1288
imp 948 2790
imp 500 2965
all 2966
all 2967
imp 2968 89
imp 2776 2969
imp 2970 89
spec 2756 17 1288
mp 2776 1288 1288
= 386 501
imp 2974 89
all 2975
imp 2976 89
= 225 1766
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 1764 2982
imp 2983 89
= 127 1766
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 1764 2989
imp 2990 89
imp 2984 2991
imp 2977 2992
= 225 908
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 906 2998
imp 2999 89
imp 2861 3000
imp 2950 3001
all 3002
spec 3003 5 1288
spec 2993 1 3004
mp 500 3005 1288
* 246 939
s 3007
= 7 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 5
= 1167 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
imp 3021 2984
imp 2977 3022
imp 1872 2861
imp 2950 3024
all 3025
spec 3026 5 1288
spec 3023 1 3027
mp 500 3028 1288
mp 948 3029 1288
mp 2783 3006 3030
intro 3031
intro 3032
gen 3033
gen 3034
mp 2968 2973 3035
intro 3036
mp 2971 2972 3037
intro 3038
mp 2758 2964 3039
intro 3040
intro 3041
mp 2794 1288 1288
intro 3043
intro 3044
mp 2796 1288 3045
intro 3046
dne 3047
mp 2794 3042 3048
intro 3049
intro 2973
intro 3051
mp 2796 1288 3052
intro 3053
dne 3054
mp 2776 3050 3055
intro 3056
mp 2797 3057 1288
mp 2963 1288 3058
intro 3059
gen 3060
mp 2799 2930 3061
intro 3062
dne 3063
mp 2761 1288 3064
intro 3065
gen 3066
mp 2632 2735 3067
intro 3068
dne 3069
intro 3070
mp 2588 1288 1288
intro 3072
intro 3073
mp 2590 1288 3074
intro 3075
dne 3076
mp 2588 3071 3077
intro 3078
mp 2582 1288 1288
intro 3080
intro 3081
mp 2590 1288 3082
intro 3083
dne 3084
mp 2582 3079 3085
intro 3086
mp 2591 1288 1288
intro 3088
intro 3089
mp 2593 1288 3090
intro 3091
dne 3092
mp 2591 3087 3093
intro 3094
mp 597 1288 1288
intro 3096
intro 3097
mp 2593 1288 3098
intro 3099
dne 3100
mp 597 3095 3101
intro 3102
mp 2594 3103 1288
mp 2626 1288 3104
intro 3105
gen 3106
mp 2596 2613 3107
intro 3108
dne 3109
gen 3110
gen 3111
gen 3112
gen 3113
mp 932 2579 3114
intro 3115
= 169 127
imp 3117 89
all 3118
imp 3119 89
imp 915 2790
imp 3120 3121
all 3122
all 3123
imp 3124 89
all 3125
imp 3126 89
imp 632 3127
all 3128
= 25 17
imp 3130 89
all 3131
imp 3132 89
spec 3128 5 1288
spec 92 5 1288
mp 3133 3134 3135
intro 3136
= 169 223
imp 3138 89
all 3139
imp 3140 89
imp 3141 3121
all 3142
all 3143
imp 3144 89
all 3145
imp 3146 89
imp 732 3147
imp 3128 3148
all 3149
= 2 17
imp 3151 89
all 3152
imp 3153 89
imp 361 869
all 3155
all 3156
imp 3157 89
all 3158
imp 3159 89
imp 3154 3160
ind 3128
= 0 285
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 283 3167
imp 3168 89
imp 1453 3169
imp 361 3170
all 3171
all 3172
spec 3158 0 1288
= 169 17
imp 3175 89
all 3176
imp 3177 89
spec 181 5 1288
= 386 0
imp 3180 89
all 3181
imp 3182 89
imp 97 1745
imp 3183 3184
= 224 17
imp 3186 89
all 3187
imp 3188 89
= 224 5
imp 3190 89
all 3191
imp 3192 89
imp 108 3193
imp 3189 3194
all 3195
spec 125 6 1288
spec 3196 0 3197
spec 3185 5 3198
mp 361 3199 1288
spec 97 5 1288
mp 3154 3200 3201
mp 3178 3179 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
gen 3208
mp 3173 3174 3209
intro 3210
intro 3211
mp 3161 3162 3212
mp 632 1288 1288
= 169 226
imp 3215 89
all 3216
imp 3217 89
imp 948 827
imp 3218 3219
all 3220
all 3221
imp 3222 89
all 3223
imp 3224 89
imp 1773 89
all 3226
imp 915 89
all 3228
imp 3229 89
= 939 285
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 283 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
all 3240
spec 442 225 1288
spec 3241 127 3242
spec 3230 5 3243
imp 1849 2868
imp 448 3245
all 3246
all 3247
imp 3248 89
all 3249
imp 3250 89
* 223 225
s 3252
= 169 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 17
= 5 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3000 2868
imp 900 3267
all 3268
all 3269
imp 3270 89
imp 3266 3271
imp 3272 89
imp 3273 89
all 3274
= 415 225
imp 3276 89
all 3277
imp 3278 89
= 59 362
imp 3280 89
all 3281
imp 3282 89
imp 2641 3283
imp 597 3284
all 3285
* 226 362
s 3287
= 169 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 17
= 5 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
= 362 941
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 938 3306
imp 3307 89
= 112 941
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 938 3313
imp 3314 89
imp 3308 3315
imp 500 3316
all 3317
all 3318
imp 3319 89
imp 3301 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2641 3325
imp 3286 3326
imp 3279 3327
= 415 362
imp 3329 89
all 3330
imp 3331 89
= 59 449
imp 3333 89
all 3334
imp 3335 89
imp 632 3336
imp 597 3337
all 3338
= 5 2381
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 2380 3344
imp 3345 89
= 449 1842
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 1840 3351
imp 3352 89
= 112 1842
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 1840 3358
imp 3359 89
imp 3353 3360
imp 805 3361
all 3362
all 3363
imp 3364 89
imp 3346 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 2806 3370
imp 3339 3371
imp 3332 3372
all 3373
= 501 813
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 811 3379
imp 3380 89
imp 3381 827
imp 805 3382
all 3383
all 3384
imp 3385 89
imp 801 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 632 3391
imp 794 3392
imp 787 3393
all 3394
all 3395
spec 843 5 1288
spec 3396 112 3397
spec 3374 17 3398
spec 3328 1 3399
mp 673 3400 1288
= 8 449
imp 3402 89
all 3403
imp 3404 89
imp 3405 3283
imp 597 3406
spec 3407 1 1288
mp 597 3408 1288
= 128 362
imp 3410 89
all 3411
imp 3412 89
= 25 225
imp 3414 89
all 3415
imp 3416 89
imp 2637 108
imp 3417 3418
spec 125 1 1288
spec 124 112 3420
spec 3419 225 3421
mp 677 3422 1288
mp 3413 3423 1288
mp 2806 3409 3424
intro 3425
intro 3426
gen 3427
mp 684 3401 3428
= 2660 127
imp 3430 89
all 3431
imp 3432 89
imp 2680 108
imp 1991 3434
spec 124 362 3420
spec 3435 112 3436
* 223 449
s 3438
= 7 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 5
= 501 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
= 8 501
imp 3453 89
all 3454
imp 3455 89
imp 3452 3456
= 8 939
imp 3458 89
all 3459
imp 3460 89
imp 948 3461
all 3462
= 8 1167
imp 3464 89
all 3465
imp 3466 89
imp 2369 3467
all 3468
all 3469
spec 848 362 1288
spec 3470 225 3471
spec 3463 17 3472
spec 3457 1 3473
mp 1773 3474 1288
mp 3405 3437 3475
mp 3433 3476 1288
mp 677 3429 3477
imp 1872 3315
imp 1024 3479
all 3480
all 3481
imp 3482 89
all 3483
imp 3484 89
spec 3483 1 1288
= 5 225
imp 3487 89
= 386 449
imp 3489 89
all 3490
imp 3491 89
= 362 2507
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 2506 3497
imp 3498 89
= 127 2507
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 2506 3504
imp 3505 89
imp 3499 3506
imp 3492 3507
= 225 1842
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 1840 3513
imp 3514 89
imp 3353 3515
imp 1297 3516
all 3517
spec 3518 5 1288
spec 3508 1 3519
mp 900 3520 1288
* 246 1167
s 3522
= 7 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 5
= 1242 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 3499
imp 3492 3537
imp 1896 3353
imp 1297 3539
all 3540
spec 3541 5 1288
spec 3538 1 3542
mp 900 3543 1288
mp 1849 3544 1288
mp 3000 3521 3545
intro 3546
= 25 362
imp 3548 89
all 3549
imp 3550 89
spec 1995 225 1996
spec 2002 225 2003
mp 448 3553 1288
mp 3551 3552 3554
mp 3488 3555 1288
mp 900 3547 3556
mp 2868 1288 3557
intro 3558
* 6 501
s 3560
= 169 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 17
= 127 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
subst 2030 5 225 1288 2032
* 444 939
s 3576
= 7 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 5
= 1167 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
* 1020 501
s 3591
= 7 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 5
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 224 3577
imp 3606 89
all 3607
imp 3608 89
+ 3582 127
= 1167 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
* 1020 1167
s 3618
= 2736 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 225
= 1242 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
= 7 3619
imp 3633 89
all 3634
imp 3635 89
+ 3624 5
= 1242 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
= 127 1
imp 3644 3645
imp 3632 3646
* 1083 1242
s 3648
= 169 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 17
= 1829 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
= 7 3649
imp 3663 89
all 3664
imp 3665 89
+ 3654 5
= 1829 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 104
imp 3662 3675
all 3676
* 246 1829
s 3678
= 169 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 17
= 1927 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
= 7 3679
imp 3693 89
all 3694
imp 3695 89
+ 3684 5
= 1927 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 104
imp 3692 3705
all 3706
all 3707
= 1948 314
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 312 3713
imp 3714 89
= 1948 326
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 325 3720
imp 3721 89
imp 3722 104
imp 3715 3723
all 3724
all 3725
all 3726
spec 339 939 1288
spec 3727 501 3728
spec 3708 225 3729
spec 3677 112 3730
spec 3647 1 3731
mp 3617 3732 1288
mp 3590 3733 1288
subst 3605 112 1 3734 1288
intro 3735
* 6 1167
s 3737
= 169 3738
imp 3739 89
all 3740
imp 3741 89
* 1 3738
+ 3743 17
= 1242 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3742 3749
imp 3750 89
= 1 362
refl 225
law 3753
subst 3752 225 5 3575 3754
subst 3751 5 225 3755 1288
mp 3590 3736 3756
subst 3574 225 5 3575 3757
mp 2868 1288 3758
intro 3759
mp 3488 3559 3760
intro 3761
dne 3762
intro 3763
intro 3764
gen 3765
gen 3766
mp 3248 3486 3767
intro 3768
intro 3769
mp 3270 1288 1288
intro 3771
intro 3772
mp 3272 1288 3773
intro 3774
dne 3775
mp 3270 3770 3776
intro 3777
mp 3266 1288 1288
intro 3779
intro 3780
mp 3272 1288 3781
intro 3782
dne 3783
mp 3266 3778 3784
intro 3785
mp 3273 3786 1288
mp 3485 1288 3787
intro 3788
gen 3789
mp 3275 3478 3790
intro 3791
dne 3792
mp 3251 1288 3793
intro 3794
gen 3795
mp 3227 3244 3796
intro 3797
dne 3798
mp 3225 1288 3799
intro 3800
gen 3801
mp 3126 3214 3802
intro 3803
dne 3804
intro 3805
= 25 168
imp 3807 89
all 3808
imp 3809 89
imp 186 108
imp 3810 3811
spec 124 193 3420
spec 3812 17 3813
spec 102 1 1288
mp 102 3814 3815
mp 732 3816 1288
mp 632 3806 3817
intro 3818
intro 3819
gen 3820
mp 3150 3213 3821
mp 3129 3137 3822
intro 3823
intro 3824
intro 3825
gen 3826
gen 3827
gen 3828
gen 3829
mp 882 3116 3830
intro 3831
mp 289 1288 1288
intro 3833
intro 3834
mp 291 1288 3835
intro 3836
dne 3837
+ 5 284
= 3839 127
spec 3415 284 1288
* 5 308
+ 17 3842
= 3843 1
= 1 225
refl 127
law 3846
subst 3845 127 285 1288 3847
= 25 42
spec 15 5 1288
spec 3849 284 3850
subst 3844 285 127 3848 3851
mp 3840 3841 3852
intro 3853
mp 3417 1288 3854
intro 3855
gen 3856
mp 288 3838 3857
intro 3858
dne 3859
intro 3860
gen 3861
gen 3862
gen 3863
gen 3864
mp 849 3832 3865
intro 3866
= 7 127
imp 3868 89
all 3869
imp 3870 89
* 6 225
s 3872
* 3873 1
* 3253 17
s 3875
= 3874 3876
imp 3877 89
all 3878
imp 3879 89
imp 3871 3880
all 3881
imp 3882 89
all 3883
imp 204 681
imp 597 3885
all 3886
* 6 362
s 3888
* 3889 1
* 1760 17
s 3891
= 3890 3892
imp 3893 89
all 3894
imp 3895 89
imp 732 3896
all 3897
imp 3898 89
all 3899
imp 3900 89
imp 3887 3901
imp 673 3902
spec 749 17 1288
spec 3903 5 3904
mp 787 3905 1288
mp 794 3906 1288
= 386 3253
imp 3908 89
all 3909
imp 3910 89
+ 3258 112
= 5 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3911 3917
imp 3918 89
imp 915 2868
imp 900 3920
all 3921
all 3922
imp 3923 89
imp 3919 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
* 308 5
s 3930
* 307 225
+ 3932 17
* 3931 3933
+ 225 3934
= 3935 314
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 312 3940
imp 3941 89
* 3288 112
s 3943
* 3287 449
+ 3945 127
* 3944 3946
+ 449 3947
= 3948 813
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 811 3953
imp 3954 89
imp 820 3955
imp 805 3956
all 3957
all 3958
imp 3959 89
imp 3942 3960
imp 3961 89
s 293
* 278 127
+ 3964 5
* 3963 3965
+ 127 3966
spec 3927 3967 1288
= 25 307
imp 3969 89
all 3970
imp 3971 89
imp 121 2001
spec 175 5 1288
spec 3973 278 3974
= 128 307
imp 3976 89
all 3977
imp 3978 89
= 25 127
imp 3980 89
all 3981
imp 3982 89
= 113 225
imp 3984 89
all 3985
imp 3986 89
imp 2637 121
imp 3987 3988
= 128 17
imp 3990 89
all 3991
imp 3992 89
imp 108 853
imp 3993 3994
all 3995
spec 125 5 1288
spec 3996 112 3997
spec 3989 278 3998
mp 3983 3999 1288
+ 1638 1
= 4001 307
imp 4002 89
all 4003
imp 4004 89
= 128 1638
imp 4006 89
all 4007
imp 4008 89
* 51 225
= 2633 4010
imp 4011 89
all 4012
imp 4013 89
+ 4010 1
= 4015 5
imp 4016 89
all 4017
imp 4018 89
imp 4019 2637
imp 4014 4020
= 2645 17
imp 4022 89
all 4023
imp 4024 89
imp 108 2649
imp 4025 4026
all 4027
spec 125 112 1288
spec 4028 1615 4029
spec 4021 278 4030
= 112 1615
imp 3645 2637
spec 110 112 1288
spec 4033 1615 4034
= 1 1638
spec 56 112 1288
refl 1615
law 4038
subst 4036 1615 112 4037 4039
mp 4032 4035 4040
mp 4009 4031 4041
= 128 127
imp 4043 89
all 4044
imp 4045 89
= 415 246
imp 4047 89
all 4048
imp 4049 89
= 415 223
imp 4051 89
all 4052
imp 4053 89
= 4015 231
imp 4055 89
all 4056
imp 4057 89
imp 2637 4058
imp 4054 4059
= 415 226
imp 4061 89
all 4062
imp 4063 89
+ 1653 1
= 4065 521
imp 4066 89
all 4067
imp 4068 89
imp 108 4069
imp 4064 4070
all 4071
= 4065 148
imp 4073 89
all 4074
imp 4075 89
imp 108 4076
imp 787 4077
all 4078
all 4079
spec 157 51 1288
spec 4080 168 4081
spec 4072 112 4082
spec 4060 112 4083
spec 419 17 1288
mp 4050 4084 4085
spec 92 112 1288
mp 4046 4086 4087
mp 4005 4042 4088
mp 3979 4000 4089
mp 3972 3975 4090
mp 312 1288 4091
* 1 3965
+ 4093 127
* 4094 279
+ 4095 5
= 3967 4096
spec 3937 4094 1288
s 764
* 4099 3933
+ 225 4100
* 1 3933
+ 4102 225
* 4103 308
+ 4104 17
= 4101 4105
* 3253 1
s 4107
* 3252 362
+ 4109 5
* 4108 4110
+ 362 4111
* 1 4110
+ 4113 362
* 4114 3253
+ 4115 5
= 4112 4116
all 4117
* 3288 1
s 4119
* 3287 17
+ 4121 5
* 4120 4122
+ 17 4123
* 1 4122
+ 4125 17
* 4126 3288
+ 4127 5
= 4124 4128
all 4129
all 4130
spec 762 278 1288
spec 4131 127 4132
spec 4118 5 4133
spec 4106 1 4134
mp 4097 4098 4135
intro 4136
mp 3939 4092 4137
intro 4138
mp 3942 1288 4139
* 807 1
= 4141 3947
imp 4142 89
all 4143
imp 4144 89
* 2344 1
= 4146 5
imp 4147 89
all 4148
imp 4149 89
+ 501 5
= 4151 2381
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 2380 4156
imp 4157 89
imp 4150 4158
imp 2388 4159
+ 4109 112
* 3876 4161
= 169 2390
imp 4163 89
all 4164
imp 4165 89
+ 2395 17
= 939 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
* 2390 1
= 4175 5
imp 4176 89
all 4177
imp 4178 89
+ 939 5
= 4180 4167
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4166 4185
imp 4186 89
imp 4179 4187
imp 4174 4188
all 4189
= 169 3008
imp 4191 89
all 4192
imp 4193 89
+ 3013 17
= 1167 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
* 3008 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
+ 1167 5
= 4208 4195
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4194 4213
imp 4214 89
imp 4207 4215
imp 4202 4216
all 4217
all 4218
= 1242 314
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 312 4224
imp 4225 89
+ 1242 5
= 4227 314
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 312 4232
imp 4233 89
imp 768 4234
imp 4226 4235
all 4236
all 4237
all 4238
spec 782 362 1288
spec 4239 225 4240
spec 4219 5 4241
spec 4190 1 4242
spec 4160 4162 4243
mp 820 4244 1288
= 4141 3944
imp 4246 89
all 4247
imp 4248 89
* 444 449
s 4250
* 4251 127
s 4252
= 4146 4253
imp 4254 89
all 4255
imp 4256 89
* 4253 5
= 4146 4258
imp 4259 89
all 4260
imp 4261 89
imp 4257 4262
= 4175 17
imp 4264 89
all 4265
imp 4266 89
= 4175 69
imp 4268 89
all 4269
imp 4270 89
imp 4267 4271
all 4272
spec 617 3873 1288
spec 4273 3876 4274
spec 4263 4161 4275
= 7 362
imp 4277 89
all 4278
imp 4279 89
* 6 449
s 4281
* 4282 1
= 4283 4253
imp 4284 89
all 4285
imp 4286 89
imp 4280 4287
spec 4288 5 1288
mp 805 4289 1288
mp 4249 4276 4290
mp 4145 4245 4291
intro 4292
intro 4293
gen 4294
gen 4295
mp 3959 4140 4296
intro 4297
mp 3962 3968 4298
intro 4299
mp 3929 1288 4300
intro 4301
gen 4302
mp 3884 3907 4303
intro 4304
dne 4305
intro 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
gen 4312
mp 844 3867 4313
intro 4314
mp 312 1288 1288
intro 4316
intro 4317
mp 320 1288 4318
intro 4319
dne 4320
mp 312 1288 4321
mp 318 1288 1288
intro 4323
intro 4324
mp 320 1288 4325
intro 4326
dne 4327
+ 362 17
= 4329 3912
imp 4330 89
all 4331
imp 4332 89
= 4107 17
imp 4334 89
all 4335
+ 449 112
+ 3293 127
= 4337 4338
imp 4339 89
all 4340
imp 4341 89
* 8 3253
+ 4343 112
= 4329 4344
spec 4340 8 1288
* 18 3288
+ 4347 127
= 2922 4348
* 5 3253
+ 4350 112
= 1 449
refl 362
law 4353
subst 4352 362 4351 1288 4354
* 17 3288
+ 4356 127
+ 4357 1
= 4358 4348
= 1 112
* 3288 5
= 1 4361
refl 4107
law 4363
subst 4362 4107 17 1288 4364
refl 17
law 4366
subst 4360 17 4107 4365 4367
+ 4357 4361
= 4369 1
* 127 225
* 1 4371
* 1 225
* 5 4371
* 5 225
+ 4375 112
+ 4374 4376
+ 5 4377
+ 4373 4378
+ 4372 4379
+ 1 4380
= 1 4348
= 4348 1
+ 4374 4375
+ 5 4384
+ 4373 4385
+ 4372 4386
+ 1 4387
+ 4388 112
* 225 362
* 5 4390
* 17 4390
* 17 362
+ 4392 4393
+ 17 4394
+ 363 4395
+ 4391 4396
+ 5 4397
+ 4398 127
= 4399 1
+ 4387 112
+ 1 4401
+ 4397 127
+ 5 4403
= 4404 8
= 4403 1
+ 4386 112
+ 4372 4407
+ 4396 127
+ 4391 4409
+ 4391 1
= 4410 4411
= 4409 1
+ 4385 112
+ 4373 4414
+ 4395 127
+ 363 4416
+ 363 1
= 4417 4418
= 4416 1
+ 4384 112
+ 5 4421
+ 4394 127
+ 17 4423
= 4424 25
+ 4394 1
+ 4393 1
+ 4392 4427
= 4426 4428
* 362 449
* 112 4430
+ 4431 5
+ 4432 1
+ 4431 8
= 4433 4434
all 4435
spec 23 4374 1288
spec 4436 4375 4437
spec 4429 112 4438
refl 4422
law 4440
subst 4425 4421 4377 4439 4441
+ 4395 1
+ 17 4426
= 4443 4444
+ 112 8
= 159 4446
all 4447
spec 23 5 1288
spec 4448 4384 4449
spec 4445 112 4450
subst 4420 4422 4378 4442 4451
refl 4415
law 4453
subst 4419 4414 4378 4452 4454
+ 4396 1
+ 363 4443
= 4456 4457
* 17 449
+ 4459 5
+ 4460 1
+ 4459 8
= 4461 4462
all 4463
spec 23 4373 1288
spec 4464 4385 4465
spec 4458 112 4466
subst 4413 4415 4379 4455 4467
refl 4408
law 4469
subst 4412 4407 4379 4468 4470
+ 4397 1
+ 4391 4456
= 4472 4473
* 17 4430
+ 4475 5
+ 4476 1
+ 4475 8
= 4477 4478
all 4479
spec 23 4372 1288
spec 4480 4386 4481
spec 4474 112 4482
subst 4406 4408 4380 4471 4483
refl 4402
law 4485
subst 4405 4401 4380 4484 4486
+ 4398 1
+ 5 4472
= 4488 4489
spec 23 1 1288
spec 22 4387 4491
spec 4490 112 4492
subst 4400 4402 4381 4487 4493
+ 1 127
= 4348 4495
= 4347 1
+ 4371 225
+ 51 4498
* 13 4499
+ 5 17
+ 4390 362
+ 51 4502
* 4501 4503
= 4504 1
+ 4372 4373
+ 1 4506
+ 4507 4385
+ 4391 363
+ 5 4509
+ 4510 4395
= 4511 1
+ 4506 4385
+ 1 4513
+ 4509 4395
+ 5 4515
= 4516 8
+ 4509 1
+ 4391 4418
= 4518 4519
spec 4480 4373 4481
spec 4520 4385 4521
refl 4514
law 4523
subst 4517 4513 4387 4522 4524
+ 4510 1
+ 5 4518
= 4526 4527
spec 22 4506 4491
spec 4528 4385 4529
subst 4512 4514 4388 4525 4530
* 1 4499
* 5 4499
+ 4532 4533
* 5 4503
* 17 4503
+ 4535 4536
= 4537 1
+ 4507 4533
+ 4510 4536
= 4540 4526
= 4536 1
* 5 51
* 5 4498
+ 4543 4544
* 17 51
* 17 4502
+ 4546 4547
= 4548 1
+ 5 4544
+ 17 4547
= 4551 25
+ 4390 1
* 17 4553
+ 4392 70
= 4554 4555
* 112 8
+ 148 606
= 4557 4558
all 4559
spec 74 5 1288
spec 4560 4371 4561
spec 4556 225 4562
refl 4550
law 4564
subst 4552 4544 4384 4563 4565
+ 1 4547
= 4548 4567
spec 53 5 1288
refl 4545
law 4570
subst 4568 4543 5 4569 4571
subst 4549 4550 4385 4566 4572
* 17 415
+ 4546 70
= 4574 4575
spec 4560 51 4561
spec 4576 4498 4577
subst 4542 4545 4385 4573 4578
refl 4539
law 4580
subst 4541 4533 4385 4579 4581
+ 1 4536
= 4537 4583
= 4535 1
* 1 4498
+ 52 4586
* 5 4502
+ 4543 4588
= 4589 1
+ 1 4586
+ 5 4588
= 4592 8
* 5 4553
+ 4391 59
= 4594 4595
spec 74 1 1288
spec 73 4371 4597
spec 4596 225 4598
refl 4591
law 4600
subst 4593 4586 4506 4599 4601
+ 1 4588
= 4589 4603
spec 53 1 1288
refl 4587
law 4606
subst 4604 52 1 4605 4607
subst 4590 4591 4507 4602 4608
* 5 415
+ 4543 59
= 4610 4611
spec 73 51 4597
spec 4612 4498 4613
subst 4585 4587 4507 4609 4614
refl 4534
law 4616
subst 4584 4532 4507 4615 4617
subst 4538 4539 4508 4582 4618
* 4501 1
+ 59 70
= 4620 4621
spec 80 1 1288
spec 79 5 4623
spec 4622 4499 4624
subst 4505 4534 4508 4619 4625
subst 4505 4508 4388 4531 4626
* 13 3253
* 4501 3288
= 4629 4620
= 3288 1
+ 4498 51
+ 4502 51
= 4633 1
+ 51 225
+ 4371 4635
+ 4390 415
+ 51 4553
= 4637 4638
+ 4430 8
+ 4430 1
+ 5 4641
= 4640 4642
all 4643
spec 34 4371 1288
spec 4644 51 4645
spec 4639 225 4646
+ 225 51
+ 4371 4648
+ 362 51
+ 4390 4650
= 4651 4553
+ 1 362
= 2645 4653
spec 15 225 1288
spec 4654 51 4655
refl 4649
law 4657
subst 4652 4648 4635 4656 4658
+ 4502 1
+ 4390 2645
= 4660 4661
+ 4430 5
+ 4663 1
= 4664 4640
all 4665
spec 23 4371 1288
spec 4666 225 4667
spec 4662 51 4668
subst 4634 4649 4636 4659 4669
subst 4634 4636 4499 4647 4670
s 4498
= 1 4633
+ 4498 0
s 4674
+ 4502 0
s 4676
= 4677 193
add0 4498
law 4679
refl 4675
law 4681
subst 4678 4674 4498 4680 4682
addS 4498 0
law 4684
subst 4634 4675 4672 4683 4685
refl 4632
law 4687
subst 4673 4632 4672 4686 4688
= 3288 193
= 3287 1
+ 51 127
* 4692 225
* 4635 362
= 4694 1
+ 225 4371
spec 4654 4371 4655
+ 4010 4371
* 51 362
+ 4699 4390
+ 1 4390
= 4700 4701
spec 56 225 1288
refl 4698
law 4704
subst 4702 4010 225 4703 4705
* 4635 1
* 225 1
+ 55 4708
= 4707 4709
+ 51 5
* 4711 1
+ 55 59
= 4712 4713
all 4714
spec 80 51 1288
spec 4715 127 4716
spec 4710 225 4717
subst 4695 4698 4696 4706 4718
subst 4695 4696 4498 4697 4719
* 1 362
= 3287 4721
= 226 1
+ 127 51
+ 1 225
= 2633 4725
spec 15 127 1288
spec 4726 51 4727
= 1 4648
= 4648 1
+ 127 0
s 4731
+ 225 0
s 4733
= 4734 193
add0 127
law 4736
refl 4732
law 4738
subst 4735 4731 127 4737 4739
addS 127 0
law 4741
subst 4730 4732 223 4740 4742
refl 4724
law 4744
subst 4729 4724 223 4743 4745
subst 4723 4724 4692 4728 4746
refl 3252
law 4748
subst 4722 223 4692 4747 4749
subst 4691 4693 4498 4720 4750
refl 3253
law 4752
subst 4690 3252 4498 4751 4753
subst 4631 4672 4632 4689 4754
subst 4631 4632 4499 4671 4755
refl 4628
law 4757
subst 4630 3253 4499 4756 4758
= 4347 3293
spec 3849 1 3850
refl 4343
law 4762
subst 4760 8 13 4761 4763
subst 4497 4628 4500 4759 4764
subst 4497 4500 4388 4627 4765
refl 4344
law 4767
subst 4496 4343 4388 4766 4768
subst 4383 4389 4381 4494 4769
subst 4382 4344 4381 4770 4768
+ 4378 4507
+ 4393 127
+ 4392 4773
+ 17 4774
+ 4775 4510
= 4776 1
+ 4373 4377
+ 4372 4778
+ 1 4779
+ 5 4780
+ 363 4774
+ 4391 4782
+ 5 4783
+ 17 4784
= 4785 1
+ 5 4779
+ 1 4787
+ 17 4783
+ 5 4789
= 4790 8
= 4789 1
+ 5 4778
+ 4372 4793
+ 17 4782
+ 4391 4795
= 4796 4411
+ 17 4418
+ 363 25
= 4798 4799
+ 5 113
= 4446 4801
all 4802
spec 34 5 1288
spec 4803 4373 4804
spec 4800 4377 4805
refl 4794
law 4807
subst 4797 4793 4379 4806 4808
+ 17 4411
+ 4391 25
= 4810 4811
spec 4803 4372 4804
spec 4812 4778 4813
subst 4792 4794 4380 4809 4814
refl 4788
law 4816
subst 4791 4787 4380 4815 4817
spec 4803 1 4804
spec 32 4779 4819
subst 4786 4788 4381 4818 4820
+ 4377 4507
+ 5 4822
+ 4774 4510
+ 17 4824
= 4825 25
= 4824 1
+ 4373 4376
+ 4372 4828
+ 1 4829
+ 4374 4830
+ 363 4773
+ 4391 4832
+ 5 4833
+ 4392 4834
= 4835 1
+ 4374 4829
+ 1 4837
+ 4392 4833
+ 5 4839
= 4840 8
= 4839 1
+ 4374 4828
+ 4372 4843
+ 4392 4832
+ 4391 4845
= 4846 4411
+ 4392 4418
+ 4392 1
+ 363 4849
= 4848 4850
+ 4431 1
+ 5 4852
= 4434 4853
all 4854
spec 34 4374 1288
spec 4855 4373 4856
spec 4851 4376 4857
refl 4844
law 4859
subst 4847 4843 4778 4858 4860
+ 4392 4411
+ 4391 4849
= 4862 4863
spec 4855 4372 4856
spec 4864 4828 4865
subst 4842 4844 4779 4861 4866
refl 4838
law 4868
subst 4841 4837 4779 4867 4869
+ 4392 8
+ 5 4849
= 4871 4872
spec 4855 1 4856
spec 4873 4829 4874
subst 4836 4838 4780 4870 4875
+ 4376 4507
+ 4374 4877
+ 4773 4510
+ 4392 4879
= 4880 4849
= 4879 1
+ 4373 112
+ 4372 4883
+ 1 4884
+ 4375 4885
+ 363 127
+ 4391 4887
+ 5 4888
+ 4393 4889
= 4890 1
+ 4375 4884
+ 1 4892
+ 4393 4888
+ 5 4894
= 4895 8
= 4894 1
+ 4375 4883
+ 4372 4898
+ 4393 4887
+ 4391 4900
= 4901 4411
+ 4393 4418
+ 363 4427
= 4903 4904
+ 1328 8
+ 1328 1
+ 5 4907
= 4906 4908
all 4909
spec 34 4375 1288
spec 4910 4373 4911
spec 4905 112 4912
refl 4899
law 4914
subst 4902 4898 4828 4913 4915
+ 4393 4411
+ 4391 4427
= 4917 4918
spec 4910 4372 4911
spec 4919 4883 4920
subst 4897 4899 4829 4916 4921
refl 4893
law 4923
subst 4896 4892 4829 4922 4924
+ 4393 8
+ 5 4427
= 4926 4927
spec 4910 1 4911
spec 4928 4884 4929
subst 4891 4893 4830 4925 4930
+ 112 4507
+ 4375 4932
+ 127 4510
+ 4393 4934
= 4935 4427
= 4934 1
+ 112 4506
+ 1 4938
+ 127 4509
+ 5 4940
= 4941 8
= 4940 1
+ 112 4373
+ 4372 4944
+ 127 363
+ 4391 4946
= 4947 4411
= 128 4495
spec 15 112 1288
spec 4949 4373 4950
refl 4945
law 4952
subst 4948 4944 4883 4951 4953
+ 127 4411
+ 4391 128
= 4955 4956
+ 225 8
+ 5 2633
= 4958 4959
all 4960
spec 34 112 1288
spec 4961 4372 4962
spec 4957 4373 4963
subst 4943 4945 4884 4954 4964
refl 4939
law 4966
subst 4942 4938 4884 4965 4967
+ 127 8
+ 5 128
= 4969 4970
spec 4961 1 4962
spec 4971 4506 4972
subst 4937 4939 4885 4968 4973
refl 4933
law 4975
subst 4936 4932 4885 4974 4976
+ 4773 1
+ 4393 128
= 4978 4979
+ 1328 5
+ 4981 1
= 4982 4906
all 4983
spec 23 4375 1288
spec 4984 112 4985
spec 4980 4507 4986
subst 4882 4933 4886 4977 4987
subst 4882 4886 4830 4931 4988
refl 4878
law 4990
subst 4881 4877 4830 4989 4991
+ 4774 1
+ 4392 4978
= 4993 4994
spec 4436 4376 4437
spec 4995 4507 4996
subst 4827 4878 4831 4992 4997
subst 4827 4831 4780 4876 4998
refl 4823
law 5000
subst 4826 4822 4780 4999 5001
+ 4775 1
+ 17 4993
= 5003 5004
spec 4448 4377 4449
spec 5005 4507 5006
subst 4777 4823 4781 5002 5007
subst 4777 4781 4381 4821 5008
+ 4378 4107
+ 4775 4361
= 5011 5003
= 4361 1
* 4499 1
* 4503 5
= 5015 1
* 4498 1
+ 55 5017
* 4502 5
+ 343 5019
= 5020 1
+ 1 5017
+ 5 5019
= 5023 8
= 5019 1
* 4371 1
+ 5026 4708
* 4390 5
* 362 5
+ 5028 5029
= 5030 1
+ 4372 4708
+ 4391 5029
= 5033 4411
* 362 1
= 5035 4721
spec 66 225 1288
spec 5036 1 5037
refl 5032
law 5039
subst 5034 4708 4373 5038 5040
+ 1 5029
= 5030 5042
= 5028 1
* 127 4373
* 225 363
= 5046 1
* 1 127
* 5048 225
* 4375 1
* 5 4708
= 5050 5051
spec 86 1 1288
spec 85 127 5053
spec 5052 225 5054
* 127 1
* 5056 225
* 225 5
* 5058 362
= 5059 4721
= 4708 4373
spec 66 127 1288
spec 5061 1 5062
refl 5057
law 5064
subst 5060 5056 5048 5063 5065
= 1 5059
* 5058 1
* 225 59
= 5068 5069
* 5029 1
* 362 59
= 5071 5072
all 5073
spec 86 127 1288
spec 5074 1 5075
spec 5070 225 5076
subst 5067 5057 5045 5077 5065
subst 5047 5057 5049 5066 5078
subst 5047 5049 4372 5055 5079
* 127 4708
* 225 5029
= 5082 4708
refl 5081
law 5084
subst 5083 4708 4373 5038 5085
* 4390 1
* 225 5035
= 5087 5088
spec 5074 225 5075
spec 5089 1 5090
subst 5044 5081 5045 5086 5091
subst 5044 5045 4372 5080 5092
refl 5027
law 5094
subst 5043 5026 4372 5093 5095
subst 5031 5032 4506 5041 5096
* 4502 1
+ 5087 5035
= 5098 5099
* 4663 1
* 4430 1
+ 5102 59
= 5101 5103
all 5104
spec 80 4371 1288
spec 5105 225 5106
spec 5100 1 5107
subst 5025 5027 4506 5097 5108
refl 5022
law 5110
subst 5024 5017 4506 5109 5111
+ 1 5019
= 5020 5113
spec 56 1 1288
refl 5018
law 5116
subst 5114 55 1 5115 5117
subst 5021 5022 4507 5112 5118
* 4503 1
+ 55 5098
= 5120 5121
spec 4715 4498 4716
spec 5122 1 5123
subst 5016 5018 4507 5119 5124
= 4361 64
subst 5126 3253 4499 4756 4364
subst 5013 5014 4507 5125 5127
refl 5010
law 5129
subst 5012 4107 4507 5128 5130
+ 1 4361
= 4369 5132
= 4357 1
= 4357 4495
= 4356 1
= 4356 70
refl 4350
law 5138
subst 5137 3253 4499 4756 5139
subst 5136 4533 4385 4579 5140
refl 4351
law 5142
subst 5135 4350 4385 5141 5143
subst 5134 4414 4378 4452 5144
+ 4351 4107
refl 5146
law 5147
subst 5133 4351 4378 5145 5148
subst 4370 5010 4772 5131 5149
subst 4370 4772 4381 5009 5150
subst 4370 4381 4344 4771 5151
subst 4359 4107 17 4368 5152
subst 4349 4351 362 4355 5153
mp 4345 4346 5154
intro 5155
mp 4342 1288 5156
intro 5157
gen 5158
mp 4336 1288 5159
intro 5160
dne 5161
mp 4333 1288 5162
intro 5163
gen 5164
mp 317 4328 5165
intro 5166
dne 5167
mp 773 4322 5168
intro 5169
intro 5170
intro 5171
gen 5172
gen 5173
gen 5174
gen 5175
gen 5176
mp 783 4315 5177
intro 5178
* 127 112
+ 5180 17
* 883 5181
+ 112 5182
= 5183 1
* 1 1161
* 17 112
* 1 5186
* 112 112
* 17 5188
* 1 5189
+ 17 5186
+ 5 5191
+ 5190 5192
+ 5187 5193
+ 5185 5194
+ 64 5195
* 5 5181
+ 5197 112
* 5198 223
+ 5199 17
= 1 5200
= 5200 1
+ 5190 5191
+ 5187 5203
+ 5185 5204
+ 64 5205
+ 5206 5
* 5 17
* 5 1479
* 112 127
* 5 5210
* 127 127
* 112 5212
* 5 5213
+ 112 5210
+ 5214 5215
+ 5211 5216
+ 5209 5217
+ 5208 5218
+ 5219 17
= 5220 1
+ 5205 5
+ 64 5222
+ 5218 17
+ 5208 5224
+ 5208 1
= 5225 5226
= 5224 1
+ 5204 5
+ 5185 5229
+ 5217 17
+ 5209 5231
+ 5209 1
= 5232 5233
= 5231 1
+ 5203 5
+ 5187 5236
+ 5216 17
+ 5211 5238
+ 5211 1
= 5239 5240
= 5238 1
+ 5191 5
+ 5190 5243
+ 5215 17
+ 5214 5245
+ 5214 1
= 5246 5247
= 5245 1
+ 5 5186
+ 17 5250
+ 112 25
+ 17 113
= 5252 5253
all 4971
spec 34 17 1288
spec 5255 5 5256
spec 5254 5186 5257
+ 5186 5
+ 17 5259
+ 5210 17
+ 112 5261
= 5262 113
+ 5210 1
+ 1 5210
= 5264 5265
spec 15 5186 1288
spec 5266 5 5267
refl 5260
law 5269
subst 5263 5259 5250 5268 5270
+ 5215 1
+ 112 5264
= 5272 5273
+ 2723 1
= 5275 4969
all 5276
spec 23 17 1288
spec 5277 5186 5278
spec 5274 5 5279
subst 5249 5260 5251 5271 5280
subst 5249 5251 5192 5258 5281
refl 5244
law 5283
subst 5248 5243 5192 5282 5284
+ 5216 1
+ 5214 5272
= 5286 5287
* 225 225
* 127 5289
* 17 5290
+ 5291 5
+ 5292 1
+ 5291 8
= 5293 5294
all 5295
spec 23 5190 1288
spec 5296 5191 5297
spec 5288 5 5298
subst 5242 5244 5193 5285 5299
refl 5237
law 5301
subst 5241 5236 5193 5300 5302
+ 5217 1
+ 5211 5286
= 5304 5305
* 17 4371
+ 5307 5
+ 5308 1
+ 5307 8
= 5309 5310
all 5311
spec 23 5187 1288
spec 5312 5203 5313
spec 5306 5 5314
subst 5235 5237 5194 5303 5315
refl 5230
law 5317
subst 5234 5229 5194 5316 5318
+ 5218 1
+ 5209 5304
= 5320 5321
* 17 989
+ 5323 5
+ 5324 1
+ 5323 8
= 5325 5326
all 5327
spec 23 5185 1288
spec 5328 5204 5329
spec 5322 5 5330
subst 5228 5230 5195 5319 5331
refl 5223
law 5333
subst 5227 5222 5195 5332 5334
+ 5219 1
+ 5208 5320
= 5336 5337
+ 5259 1
+ 5186 8
= 5339 5340
all 5341
spec 23 64 1288
spec 5342 5205 5343
spec 5338 5 5344
subst 5221 5223 5196 5335 5345
= 5200 42
= 5199 1
+ 5187 17
+ 64 5349
+ 51 112
* 5350 5351
+ 5211 112
+ 5208 5353
* 5354 4692
= 5355 1
+ 64 5185
+ 5357 5204
+ 5208 5209
+ 5359 1
+ 5208 5233
= 5360 5361
spec 5342 5185 5343
spec 5362 5204 5363
* 64 5351
* 5349 5351
+ 5365 5366
* 5208 4692
* 5353 4692
+ 5368 5369
= 5370 1
+ 5357 5366
+ 5359 5369
= 5373 5360
= 5369 1
+ 5187 5190
+ 5376 5191
+ 5211 5214
+ 5378 1
+ 5211 5247
= 5379 5380
spec 5312 5190 5313
spec 5381 5191 5382
* 5187 5351
* 17 5351
+ 5384 5385
* 5211 4692
* 112 4692
+ 5387 5388
= 5389 1
+ 5376 5385
+ 5378 5388
= 5392 5379
= 5388 1
+ 4546 5186
* 112 51
+ 5396 5210
= 5397 5265
spec 53 17 1288
refl 5395
law 5400
subst 5398 4546 17 5399 5401
* 112 415
+ 5396 606
= 5403 5404
* 127 8
* 127 5
+ 5407 5056
= 5406 5408
all 5409
spec 74 17 1288
spec 5410 51 5411
spec 5405 112 5412
subst 5394 5395 5191 5402 5413
refl 5391
law 5415
subst 5393 5385 5191 5414 5416
+ 1 5388
= 5389 5418
= 5387 1
* 5187 51
* 5187 112
+ 5421 5422
* 5211 51
* 5211 127
+ 5424 5425
= 5426 1
+ 5187 5422
+ 5211 5425
= 5429 5240
= 5425 1
* 5186 112
* 1 5432
* 5210 127
* 5 5434
= 5435 59
* 5210 1
* 112 5056
= 5437 5438
* 5407 1
* 127 59
= 5440 5441
all 5442
spec 86 17 1288
spec 5443 112 5444
spec 5439 112 5445
refl 5433
law 5447
subst 5436 5432 5189 5446 5448
* 5211 1
* 5 5437
= 5450 5451
spec 85 5186 5053
spec 5452 112 5453
subst 5431 5433 5190 5449 5454
refl 5428
law 5456
subst 5430 5422 5190 5455 5457
+ 1 5425
= 5426 5459
spec 53 5187 1288
refl 5423
law 5462
subst 5460 5421 5187 5461 5463
subst 5427 5428 5376 5458 5464
* 5211 415
+ 5424 5450
= 5466 5467
* 5307 8
* 5307 5
* 5307 1
+ 5470 5471
= 5469 5472
all 5473
spec 74 5187 1288
spec 5474 51 5475
spec 5468 112 5476
subst 5420 5423 5376 5465 5477
refl 5386
law 5479
subst 5419 5384 5376 5478 5480
subst 5390 5391 5377 5417 5481
* 5353 1
+ 5450 606
= 5483 5484
* 5308 1
+ 5471 59
= 5486 5487
all 5488
spec 80 5187 1288
spec 5489 17 5490
spec 5485 5351 5491
subst 5375 5386 5377 5482 5492
subst 5375 5377 5204 5383 5493
refl 5372
law 5495
subst 5374 5366 5204 5494 5496
+ 1 5369
= 5370 5498
= 5368 1
* 64 51
* 64 112
+ 5501 5502
* 5208 51
* 5208 127
+ 5504 5505
= 5506 1
+ 64 5502
+ 5208 5505
= 5509 5226
* 5208 1
* 5 70
= 5511 5512
spec 85 5 5053
spec 5513 112 5514
refl 5508
law 5516
subst 5510 5502 5185 5515 5517
+ 1 5505
= 5506 5519
spec 53 64 1288
refl 5503
law 5522
subst 5520 5501 64 5521 5523
subst 5507 5508 5357 5518 5524
* 5208 415
+ 5504 5511
= 5526 5527
* 5186 8
* 5186 5
* 5186 1
+ 5530 5531
= 5529 5532
all 5533
spec 74 64 1288
spec 5534 51 5535
spec 5528 112 5536
subst 5500 5503 5357 5525 5537
refl 5367
law 5539
subst 5499 5365 5357 5538 5540
subst 5371 5372 5358 5497 5541
* 5354 1
+ 5511 5483
= 5543 5544
* 5259 1
+ 5531 59
= 5546 5547
all 5548
spec 80 64 1288
spec 5549 5349 5550
spec 5545 5351 5551
subst 5356 5367 5358 5542 5552
subst 5356 5358 5206 5364 5553
* 5350 246
* 5354 223
= 5556 5543
= 223 1
+ 112 51
spec 4949 51 4950
= 1 4724
= 4724 1
+ 112 0
s 5563
= 4732 193
add0 112
law 5566
refl 5564
law 5568
subst 5565 5563 112 5567 5569
addS 112 0
law 5571
subst 5562 5564 246 5570 5572
refl 5559
law 5574
subst 5561 5559 246 5573 5575
subst 5558 5559 5351 5560 5576
refl 5555
law 5578
subst 5557 246 5351 5577 5579
* 1 223
= 5199 5581
= 5198 1
+ 64 5187
+ 5584 17
+ 5208 5211
+ 5586 1
+ 5208 5240
= 5587 5588
spec 5342 5187 5343
spec 5589 17 5590
= 5198 2922
= 5197 1
* 1 5250
* 5 25
+ 5208 59
= 5595 5596
spec 73 5 4597
spec 5597 5186 5598
= 5197 59
= 5181 1
= 5181 42
= 5056 5048
spec 66 112 1288
spec 5603 17 5604
refl 752
law 5606
subst 5602 662 5186 5605 5607
subst 5601 5259 5250 5268 5608
refl 755
law 5610
subst 5600 752 5250 5609 5611
subst 5593 5594 5584 5599 5612
refl 756
law 5614
subst 5592 755 5584 5613 5615
subst 5583 5585 5350 5591 5616
refl 757
law 5618
subst 5582 756 5350 5617 5619
subst 5348 5555 5352 5580 5620
subst 5348 5352 5206 5554 5621
refl 758
law 5623
subst 5347 757 5206 5622 5624
subst 5202 5207 5196 5346 5625
subst 5201 758 5196 5626 5624
+ 5190 5250
+ 5187 5628
+ 5185 5629
+ 64 5630
+ 17 5631
+ 17 5210
+ 5214 5633
+ 5211 5634
+ 5209 5635
+ 5208 5636
+ 112 5637
= 5638 1
+ 17 5630
+ 64 5640
+ 112 5636
+ 5208 5642
= 5643 5226
= 5642 1
+ 17 5629
+ 5185 5646
+ 112 5635
+ 5209 5648
= 5649 5233
= 5648 1
+ 17 5628
+ 5187 5652
+ 112 5634
+ 5211 5654
= 5655 5240
= 5654 1
+ 5190 5251
+ 112 5633
+ 5214 5659
= 5660 5247
refl 5658
law 5662
subst 5661 5251 5192 5258 5663
+ 112 5247
+ 5214 113
= 5665 5666
spec 5255 5190 5256
spec 5667 5250 5668
subst 5657 5658 5193 5664 5669
refl 5653
law 5671
subst 5656 5652 5193 5670 5672
+ 112 5240
+ 5211 113
= 5674 5675
spec 5255 5187 5256
spec 5676 5628 5677
subst 5651 5653 5194 5673 5678
refl 5647
law 5680
subst 5650 5646 5194 5679 5681
+ 112 5233
+ 5209 113
= 5683 5684
spec 5255 5185 5256
spec 5685 5629 5686
subst 5645 5647 5195 5682 5687
refl 5641
law 5689
subst 5644 5640 5195 5688 5690
+ 112 5226
+ 5208 113
= 5692 5693
spec 5255 64 5256
spec 5694 5630 5695
subst 5639 5641 5196 5691 5696
= 5183 113
= 5182 1
+ 1 548
+ 51 5700
* 5701 5250
* 5 127
+ 5 5703
+ 51 5704
* 5705 5633
= 5706 1
+ 5185 5376
+ 64 5708
+ 5250 5709
+ 5209 5378
+ 5208 5711
+ 5633 5712
= 5713 1
+ 5190 5186
+ 5187 5715
+ 5185 5716
+ 64 5717
+ 5 5718
+ 5214 5210
+ 5211 5720
+ 5209 5721
+ 5208 5722
+ 17 5723
= 5724 1
+ 5 5717
+ 64 5726
+ 17 5722
+ 5208 5728
= 5729 5226
= 5728 1
+ 5 5716
+ 5185 5732
+ 17 5721
+ 5209 5734
= 5735 5233
= 5734 1
+ 5 5715
+ 5187 5738
+ 17 5720
+ 5211 5740
= 5741 5240
+ 17 5247
+ 5214 25
= 5743 5744
spec 4803 5190 4804
spec 5745 5186 5746
refl 5739
law 5748
subst 5742 5738 5628 5747 5749
+ 17 5240
+ 5211 25
= 5751 5752
spec 4803 5187 4804
spec 5753 5715 5754
subst 5737 5739 5629 5750 5755
refl 5733
law 5757
subst 5736 5732 5629 5756 5758
+ 17 5233
+ 5209 25
= 5760 5761
spec 4803 5185 4804
spec 5762 5716 5763
subst 5731 5733 5630 5759 5764
refl 5727
law 5766
subst 5730 5726 5630 5765 5767
+ 17 5226
+ 5208 25
= 5769 5770
spec 4803 64 4804
spec 5771 5717 5772
subst 5725 5727 5631 5768 5773
+ 5186 5709
+ 5 5775
+ 5210 5712
+ 17 5777
= 5778 25
= 5777 1
+ 5186 5708
+ 64 5781
+ 5210 5711
+ 5208 5783
= 5784 5226
= 5783 1
+ 5186 5376
+ 5185 5787
+ 5210 5378
+ 5209 5789
= 5790 5233
= 5789 1
+ 5186 5190
+ 5187 5793
+ 5210 5214
+ 5211 5795
= 5796 5240
spec 5266 5190 5267
refl 5794
law 5799
subst 5797 5793 5715 5798 5800
+ 5210 5240
+ 5211 5264
= 5802 5803
+ 4371 8
+ 4371 1
+ 5 5806
= 5805 5807
all 5808
spec 34 5186 1288
spec 5809 5187 5810
spec 5804 5190 5811
subst 5792 5794 5716 5801 5812
refl 5788
law 5814
subst 5791 5787 5716 5813 5815
+ 5210 5233
+ 5209 5264
= 5817 5818
spec 5809 5185 5810
spec 5819 5376 5820
subst 5786 5788 5717 5816 5821
refl 5782
law 5823
subst 5785 5781 5717 5822 5824
+ 5210 5226
+ 5208 5264
= 5826 5827
spec 5809 64 5810
spec 5828 5708 5829
subst 5780 5782 5718 5825 5830
refl 5776
law 5832
subst 5779 5775 5718 5831 5833
+ 5633 1
+ 17 5264
= 5835 5836
spec 4448 5186 4449
spec 5837 5709 5838
subst 5714 5776 5719 5834 5839
subst 5714 5719 5631 5774 5840
* 51 5250
* 5700 5250
+ 5842 5843
* 51 5633
* 5704 5633
+ 5845 5846
= 5847 1
+ 5250 5843
+ 5633 5846
= 5850 5835
= 5846 1
+ 5185 5190
+ 5584 5853
+ 5209 5214
+ 5586 5855
= 5856 1
+ 5187 5853
+ 64 5858
+ 5211 5855
+ 5208 5860
= 5861 5226
+ 5211 5233
+ 5209 5240
= 5863 5864
+ 5307 1
+ 5 5866
= 5310 5867
all 5868
spec 34 5187 1288
spec 5869 5185 5870
spec 5865 5190 5871
refl 5859
law 5873
subst 5862 5858 5708 5872 5874
spec 5589 5853 5590
subst 5857 5859 5709 5875 5876
* 548 5250
+ 5594 5878
* 5 5633
* 5703 5633
+ 5880 5881
= 5882 1
+ 5584 5878
+ 5586 5881
= 5885 5587
= 5881 1
* 548 5
* 548 5186
+ 5888 5889
* 5703 17
* 5703 5210
+ 5891 5892
= 5893 1
+ 5185 5889
+ 5209 5892
= 5896 5233
= 5892 1
* 112 5186
* 1 5899
* 127 5210
* 5 5901
= 5902 59
= 5901 1
* 662 112
* 5180 127
= 5906 5048
refl 5905
law 5908
subst 5907 662 5186 5605 5909
= 1 5906
* 5180 1
* 127 606
= 5912 5913
all 5070
spec 86 112 1288
spec 5915 17 5916
spec 5914 112 5917
subst 5911 5905 5899 5918 5909
subst 5904 5905 5432 5910 5919
subst 5904 5432 5189 5446 5920
refl 5900
law 5922
subst 5903 5899 5189 5921 5923
* 5703 1
* 5 5056
= 5925 5926
spec 85 112 5053
spec 5927 5186 5928
subst 5898 5900 5190 5924 5929
refl 5895
law 5931
subst 5897 5889 5190 5930 5932
+ 1 5892
= 5893 5934
= 5891 1
* 1 148
* 5 146
= 5938 59
spec 5603 5 5604
refl 5937
law 5941
subst 5939 148 1161 5940 5942
spec 5927 5 5928
subst 5936 5937 5185 5943 5944
refl 5890
law 5946
subst 5935 5888 5185 5945 5947
subst 5894 5895 5853 5933 5948
* 5703 25
+ 5891 5925
= 5950 5951
* 17 225
* 5953 8
* 5953 5
* 5953 1
+ 5955 5956
= 5954 5957
all 5958
spec 74 548 1288
spec 5959 5 5960
spec 5952 5186 5961
subst 5887 5890 5853 5949 5962
refl 5884
law 5964
subst 5886 5878 5853 5963 5965
+ 1 5881
= 5882 5967
refl 5879
law 5969
subst 5968 5594 5584 5599 5970
subst 5883 5884 5854 5966 5971
* 5704 1
+ 59 5925
= 5973 5974
spec 79 548 4623
spec 5975 5250 5976
subst 5852 5879 5854 5972 5977
subst 5852 5854 5709 5877 5978
refl 5849
law 5980
subst 5851 5843 5709 5979 5981
+ 1 5846
= 5847 5983
= 5845 1
* 51 5186
+ 343 5986
* 51 5210
+ 1653 5988
= 5989 1
+ 5 5986
+ 17 5988
= 5992 25
spec 56 5186 1288
refl 5991
law 5995
subst 5993 5986 5186 5994 5996
+ 1 5988
= 5989 5998
spec 56 5 1288
refl 5987
law 6001
subst 5999 343 5 6000 6002
subst 5990 5991 5250 5997 6003
* 51 25
+ 1653 55
= 6005 6006
* 51 8
+ 343 55
= 6008 6009
all 6010
spec 74 51 1288
spec 6011 5 6012
spec 6007 5186 6013
subst 5985 5987 5250 6004 6014
refl 5844
law 6016
subst 5984 5842 5250 6015 6017
subst 5848 5849 5710 5982 6018
* 5705 1
+ 55 5973
= 6020 6021
spec 4715 5700 4716
spec 6022 5250 6023
subst 5707 5844 5710 6019 6024
subst 5707 5710 5631 5841 6025
* 5701 752
* 5705 5181
= 6028 6020
refl 6027
law 6030
subst 6029 752 5250 5609 6031
* 1 5181
= 5182 6033
= 883 1
+ 5700 51
+ 5704 51
= 6037 1
+ 51 548
+ 1 6039
+ 5 415
+ 51 8
= 6041 6042
spec 34 1 1288
spec 33 51 6044
spec 6043 548 6045
+ 548 51
+ 1 6047
+ 5703 51
+ 5 6049
= 6050 8
+ 5703 1
+ 1 5703
= 6052 6053
spec 15 548 1288
spec 6054 51 6055
refl 6048
law 6057
subst 6051 6047 6039 6056 6058
+ 5704 1
+ 5 6052
= 6060 6061
spec 22 548 4491
spec 6062 51 6063
subst 6038 6048 6040 6059 6064
subst 6038 6040 5701 6046 6065
s 5700
= 1 6037
+ 5700 0
s 6069
+ 5704 0
s 6071
= 6072 193
add0 5700
law 6074
refl 6070
law 6076
subst 6073 6069 5700 6075 6077
addS 5700 0
law 6079
subst 6038 6070 6067 6078 6080
refl 6036
law 6082
subst 6068 6036 6067 6081 6083
= 883 193
= 231 1
* 5351 1
* 4692 5
= 6088 1
+ 55 606
+ 343 5407
= 6091 1
+ 1 606
+ 5 5407
= 6094 8
spec 5603 1 5604
refl 6093
law 6097
subst 6095 606 548 6096 6098
+ 1 5407
= 6091 6100
refl 6090
law 6102
subst 6101 55 1 5115 6103
subst 6092 6093 5700 6099 6104
* 4692 1
+ 55 5056
= 6106 6107
spec 4715 112 4716
spec 6108 1 6109
subst 6089 6090 5700 6105 6110
= 231 64
refl 251
law 6113
subst 6112 246 5351 5577 6114
subst 6086 6087 5700 6111 6115
refl 751
law 6117
subst 6085 251 5700 6116 6118
subst 6035 6067 6036 6084 6119
subst 6035 6036 5701 6066 6120
refl 753
law 6122
subst 6034 751 5701 6121 6123
subst 5699 6027 5702 6032 6124
subst 5699 5702 5631 6026 6125
refl 754
law 6127
subst 5698 753 5631 6126 6128
subst 5184 5632 5196 5697 6129
subst 5184 5196 758 5627 6130
gen 6131
gen 6132
gen 6133
gen 6134
mp 763 5179 6135
intro 6136
imp 732 3880
all 6138
imp 6139 89
all 6140
imp 6141 89
imp 204 6142
all 6143
spec 6143 1 1288
spec 92 1 1288
mp 92 6145 6146
intro 6147
imp 263 3880
all 6149
imp 6150 89
all 6151
imp 6152 89
imp 219 6153
imp 6143 6154
all 6155
= 7 0
imp 6157 89
all 6158
imp 6159 89
imp 6160 741
all 6161
imp 6162 89
all 6163
imp 6164 89
imp 97 6165
ind 6143
* 6 112
s 6168
* 6169 1
* 279 0
s 6171
= 6170 6172
imp 6173 89
all 6174
imp 6175 89
imp 6160 6176
all 6177
spec 6163 0 1288
spec 181 1 1288
imp 97 186
imp 361 6181
= 386 17
imp 6183 89
all 6184
imp 6185 89
imp 108 1745
imp 6186 6187
all 6188
spec 125 193 1288
spec 6189 0 6190
spec 6182 1 6191
mp 6160 6192 1288
spec 97 1 1288
mp 97 6193 6194
mp 180 6180 6195
intro 6196
dne 6197
intro 6198
gen 6199
mp 6178 6179 6200
intro 6201
intro 6202
mp 6166 6167 6203
spec 3812 5 3813
mp 102 6205 3815
mp 219 6206 1288
mp 204 1288 6207
= 7 223
imp 6209 89
all 6210
imp 6211 89
* 3288 17
s 6213
= 3890 6214
imp 6215 89
all 6216
imp 6217 89
imp 6212 6218
all 6219
imp 6220 89
all 6221
imp 6222 89
* 693 5
= 6224 4108
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
= 113 112
imp 6231 89
all 6232
imp 6233 89
* 807 5
= 6235 4120
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 3871 6242
imp 4046 6243
imp 3286 6244
imp 3279 6245
imp 2806 3336
imp 597 6247
all 6248
* 902 5
s 4146
= 6250 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 219 6258
imp 3417 6259
imp 6249 6260
imp 3332 6261
all 6262
= 415 449
imp 6264 89
all 6265
imp 6266 89
= 59 501
imp 6268 89
all 6269
imp 6270 89
imp 677 6271
imp 597 6272
all 6273
* 934 5
* 2489 1
s 6276
= 6275 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 219 6284
imp 688 6285
imp 6274 6286
imp 6267 6287
all 6288
all 6289
spec 709 112 1288
spec 6290 17 6291
spec 6263 17 6292
spec 6246 5 6293
mp 673 6294 1288
mp 684 6295 1288
spec 92 17 1288
mp 6234 6296 6297
mp 956 6298 1288
= 7 226
imp 6300 89
all 6301
imp 6302 89
* 4251 17
s 6304
= 4283 6305
imp 6306 89
all 6307
imp 6308 89
imp 6303 6309
all 6310
imp 6311 89
all 6312
imp 6313 89
= 7 444
imp 6315 89
all 6316
imp 6317 89
* 3561 1
* 3592 17
s 6320
= 6319 6321
imp 6322 89
all 6323
imp 6324 89
imp 6318 6325
all 6326
imp 6327 89
all 6328
imp 6329 89
* 127 6305
+ 6331 17
* 4251 6332
s 6333
= 4283 6334
imp 6335 89
all 6336
imp 6337 89
imp 6303 6338
all 6339
* 17 4108
+ 6341 1
spec 6328 6342 1288
* 934 1
= 6344 5
imp 6345 89
all 6346
imp 6347 89
s 4361
* 3944 6349
* 112 6349
+ 6351 5
* 3288 6352
s 6353
= 1 6334
* 4251 1
s 6356
* 127 6357
+ 6358 1
* 4251 6359
s 6360
* 4253 6357
= 6361 6362
* 3592 1
s 6364
* 5 6365
+ 6366 1
* 3592 6367
s 6368
* 3592 5
s 6370
* 6371 6365
= 6369 6372
all 6373
spec 720 3288 1288
spec 6374 112 6375
spec 6363 5 6376
refl 6354
law 6378
subst 6355 6354 6350 6377 6379
= 1 127
imp 6381 89
* 4253 6305
= 4283 6383
imp 6384 89
all 6385
imp 6386 89
* 3592 225
s 6388
= 6344 6389
imp 6390 89
all 6391
imp 6392 89
* 6389 5
= 6344 6394
imp 6395 89
all 6396
imp 6397 89
imp 6393 6398
= 4203 17
imp 6400 89
all 6401
imp 6402 89
= 4203 69
imp 6404 89
all 6405
imp 6406 89
imp 6403 6407
all 6408
* 193 362
s 6410
spec 617 6411 1288
spec 6409 3944 6412
spec 6399 6349 6413
= 7 225
imp 6415 89
all 6416
imp 6417 89
= 6319 6389
imp 6419 89
all 6420
imp 6421 89
imp 4280 6422
spec 6423 1 1288
spec 210 1 1288
spec 209 127 6425
spec 620 1 1288
spec 619 127 6427
mp 6303 6428 1288
mp 2641 6426 6429
mp 6382 6430 1288
mp 6418 6424 6431
mp 4287 6414 6432
mp 6387 1288 6433
intro 6434
* 3592 112
s 6436
* 6389 6437
= 6319 6438
imp 6439 89
all 6440
imp 6441 89
= 1 5
refl 1
law 6444
subst 6443 1 127 1288 6445
* 444 501
s 6447
* 6448 1
= 6449 5
imp 6450 89
all 6451
imp 6452 89
* 6349 3944
= 1 6383
* 4253 1
* 1 4253
= 6456 6457
spec 66 3944 1288
spec 6458 6349 6459
refl 6350
law 6461
subst 6455 6350 6454 6460 6462
* 2459 1
= 6464 6305
imp 6465 89
all 6466
imp 6467 89
= 6449 6437
imp 6469 89
all 6470
imp 6471 89
* 6437 5
= 6449 6473
imp 6474 89
all 6475
imp 6476 89
imp 6472 6477
* 1020 939
s 6479
* 6480 1
= 6481 17
imp 6482 89
all 6483
imp 6484 89
= 6481 69
imp 6486 89
all 6487
imp 6488 89
imp 6485 6489
all 6490
spec 617 2430 1288
spec 6491 6349 6492
spec 6478 3944 6493
* 2430 17
= 6495 6349
spec 6466 17 1288
mp 6496 6497 1288
intro 6498
mp 6468 6494 6499
subst 6453 6454 6350 6463 6500
subst 6442 127 1 6446 6501
mp 6387 1288 6502
intro 6503
mp 6382 6435 6504
intro 6505
dne 6506
subst 6348 6350 6354 6380 6507
intro 6508
gen 6509
mp 6340 6343 6510
intro 6511
mp 6330 1288 6512
intro 6513
gen 6514
mp 6227 1288 6515
intro 6516
dne 6517
mp 6314 1288 6518
intro 6519
gen 6520
mp 6230 6299 6521
intro 6522
dne 6523
mp 6223 1288 6524
intro 6525
gen 6526
mp 6141 6208 6527
intro 6528
dne 6529
intro 6530
intro 6531
gen 6532
mp 6156 6204 6533
mp 6144 6148 6534
intro 6535
intro 6536
gen 6537
gen 6538
mp 750 6137 6539
intro 6540
s 148
* 17 6542
+ 6543 5
* 112 6544
s 6545
= 6546 1
* 17 17
* 5 6548
* 1 6549
* 1 17
+ 6551 5208
+ 6550 6552
+ 51 6553
s 662
* 6555 6542
= 1 6556
= 6556 1
+ 51 5208
+ 51 6551
* 6559 6560
+ 51 5186
+ 51 1161
* 6562 6563
= 6564 1
+ 6550 5208
+ 6560 6566
* 5 5189
+ 6568 5186
+ 6563 6569
= 6570 1
+ 6551 6566
+ 51 6572
+ 1161 6569
+ 51 6574
= 6575 415
+ 6568 1
+ 1161 6577
+ 1161 1
+ 6568 6579
= 6578 6580
+ 1479 8
+ 1479 1
+ 5 6583
= 6582 6584
all 6585
spec 34 6551 1288
spec 6586 6550 6587
spec 6581 5208 6588
refl 6573
law 6590
subst 6576 6572 6553 6589 6591
+ 6563 1
+ 51 6579
= 6593 6594
+ 4711 1
= 6596 6042
all 6597
spec 23 51 1288
spec 6598 6551 6599
spec 6595 6566 6600
subst 6571 6573 6554 6592 6601
* 51 6560
* 5208 6560
+ 6603 6604
* 51 6563
* 5186 6563
+ 6606 6607
= 6608 1
+ 6560 6604
+ 6563 6607
= 6611 6593
= 6607 1
+ 5208 6550
+ 5186 1
+ 1 5186
= 6615 6616
spec 15 5208 1288
spec 6617 6550 6618
* 5208 6551
+ 5504 6620
* 5186 51
* 5186 1161
+ 6622 6623
= 6624 1
+ 5208 6620
+ 5186 6623
= 6627 6615
= 6623 1
* 1 6548
* 5 6630
* 5 5188
* 17 6632
= 6633 1
* 64 6548
spec 5513 6548 5514
* 59 6548
* 69 5188
* 1 5188
= 6638 6639
= 70 6551
spec 66 5 1288
spec 6641 1 6642
refl 6637
law 6644
subst 6640 59 64 6643 6645
= 1 6638
* 148 1
* 112 59
= 6648 6649
all 6650
spec 86 5 1288
spec 6651 1 6652
spec 84 6548 6653
subst 6647 6637 6631 6654 6645
subst 6634 6637 6635 6646 6655
subst 6634 6635 6550 6636 6656
* 17 6551
* 5 6658
* 112 1161
* 17 6660
= 6661 70
= 6660 1
* 6551 17
* 1161 1
* 5 606
= 6665 6666
spec 85 17 5053
spec 6667 17 6668
* 70 17
* 148 112
= 6671 548
= 606 548
spec 66 17 1288
spec 6673 1 6674
refl 6670
law 6676
subst 6672 70 6551 6675 6677
= 1 6671
spec 5443 1 5444
spec 6650 17 6680
subst 6679 6670 6658 6681 6677
subst 6663 6670 6664 6678 6682
subst 6663 6664 6630 6669 6683
refl 6659
law 6685
subst 6662 6658 6630 6684 6686
* 17 606
= 5531 6688
spec 6651 17 6652
spec 6689 6551 6690
subst 6629 6659 6631 6687 6691
subst 6629 6631 6550 6657 6692
refl 6626
law 6694
subst 6628 6620 6550 6693 6695
+ 1 6623
= 6624 6697
spec 53 5208 1288
refl 6621
law 6700
subst 6698 5504 5208 6699 6701
subst 6625 6626 6614 6696 6702
* 5186 415
+ 6622 5531
= 6704 6705
* 5210 8
* 5210 5
+ 6708 5437
= 6707 6709
all 6710
spec 74 5208 1288
spec 6711 51 6712
spec 6706 6551 6713
subst 6613 6621 6614 6703 6714
subst 6613 6614 6566 6619 6715
refl 6610
law 6717
subst 6612 6604 6566 6716 6718
+ 1 6607
= 6608 6720
= 6606 1
* 51 51
* 51 6551
+ 6723 6724
* 51 1161
+ 6723 6726
= 6727 1
+ 51 6724
+ 51 6726
= 6730 415
spec 56 6551 1288
refl 6729
law 6733
subst 6731 6724 6551 6732 6734
+ 1 6726
= 6727 6736
spec 56 51 1288
refl 6725
law 6739
subst 6737 6723 51 6738 6740
subst 6728 6729 6560 6735 6741
* 51 415
+ 6723 55
= 6743 6744
spec 6011 51 6012
spec 6745 6551 6746
subst 6722 6725 6560 6742 6747
refl 6605
law 6749
subst 6721 6603 6560 6748 6750
subst 6609 6610 6567 6719 6751
* 6562 1
+ 55 5531
= 6753 6754
spec 4715 5208 4716
spec 6755 6560 6756
subst 6565 6605 6567 6752 6757
subst 6565 6567 6554 6602 6758
* 6559 711
* 6562 6542
= 6761 6753
= 6542 1
+ 6551 51
+ 1 1161
= 6579 6765
spec 15 6551 1288
spec 6766 51 6767
s 6551
+ 1161 51
= 1 6770
= 6770 1
+ 6551 0
s 6773
+ 1161 0
s 6775
= 6776 193
add0 6551
law 6778
refl 6774
law 6780
subst 6777 6773 6551 6779 6781
addS 6551 0
law 6783
subst 6772 6774 6769 6782 6784
refl 6764
law 6786
subst 6771 6764 6769 6785 6787
= 6542 193
refl 711
law 6790
subst 6789 70 6551 6675 6791
subst 6763 6769 6764 6788 6792
subst 6763 6764 6560 6768 6793
refl 6760
law 6795
subst 6762 711 6560 6794 6796
* 1 6542
= 6556 6798
= 6555 1
+ 5208 51
spec 6617 51 6618
s 5208
+ 5186 51
= 1 6804
= 6804 1
+ 5208 0
s 6807
+ 5186 0
s 6809
= 6810 193
add0 5208
law 6812
refl 6808
law 6814
subst 6811 6807 5208 6813 6815
addS 5208 0
law 6817
subst 6806 6808 6803 6816 6818
refl 6801
law 6820
subst 6805 6801 6803 6819 6821
= 6555 193
spec 6673 5 6674
refl 716
law 6825
subst 6823 69 5208 6824 6826
subst 6800 6803 6801 6822 6827
subst 6800 6801 6559 6802 6828
refl 717
law 6830
subst 6799 716 6559 6829 6831
subst 6558 6760 6561 6797 6832
subst 6558 6561 6554 6759 6833
subst 6557 717 6554 6834 6831
+ 6553 51
+ 1161 5186
+ 6568 6837
+ 6838 51
= 6839 1
+ 51 6552
+ 6550 6841
+ 6568 415
+ 51 6577
= 6843 6844
* 17 5213
+ 6846 8
+ 6846 1
+ 5 6848
= 6847 6849
all 6850
spec 34 6550 1288
spec 6851 51 6852
spec 6845 6552 6853
+ 6552 51
+ 6550 6855
+ 6837 51
+ 6568 6857
= 6858 6577
= 6857 1
+ 6551 6559
+ 1161 415
= 6862 6594
spec 6586 51 6587
spec 6863 5208 6864
+ 6551 6801
+ 1161 6804
= 6867 6579
refl 6866
law 6869
subst 6868 6801 6559 6802 6870
+ 6837 1
+ 1161 6615
= 6872 6873
+ 1479 5
+ 6875 1
= 6876 6582
all 6877
spec 23 6551 1288
spec 6878 5208 6879
spec 6874 51 6880
subst 6860 6866 6861 6871 6881
subst 6860 6861 6841 6865 6882
refl 6856
law 6884
subst 6859 6855 6841 6883 6885
+ 6838 1
+ 6568 6872
= 6887 6888
+ 6846 5
+ 6890 1
= 6891 6847
all 6892
spec 23 6550 1288
spec 6893 6552 6894
spec 6889 51 6895
subst 6840 6856 6842 6886 6896
subst 6840 6842 6554 6854 6897
s 6553
= 1 6839
+ 6553 0
s 6901
+ 6838 0
s 6903
= 6904 193
add0 6553
law 6906
refl 6902
law 6908
subst 6905 6901 6553 6907 6909
addS 6553 0
law 6911
subst 6840 6902 6899 6910 6912
refl 6836
law 6914
subst 6900 6836 6899 6913 6915
= 6546 193
= 6545 1
* 1 5208
+ 6919 5
+ 1 6920
* 17 6921
* 5 5186
+ 6923 17
+ 5 6924
* 112 6925
= 6926 1
* 17 6920
+ 70 6928
* 112 6924
+ 148 6930
= 6931 1
+ 6551 6928
+ 1161 6930
= 6934 6579
= 6930 1
* 17 6919
+ 6937 69
* 112 6923
+ 6939 662
= 6940 1
+ 6550 69
+ 6568 662
= 6943 6577
refl 6942
law 6945
subst 6944 69 5208 6824 6946
+ 1 662
= 6940 6948
= 6939 1
* 17 5208
* 1 6951
* 5 5899
= 6953 59
= 5899 1
* 5208 17
spec 6689 17 6690
* 69 17
= 5905 548
refl 6958
law 6960
subst 6959 69 5208 6824 6961
= 1 5905
* 662 1
* 112 70
= 6964 6965
spec 5443 5 5444
spec 6966 17 6967
subst 6963 6958 6951 6968 6961
subst 6955 6958 6956 6962 6969
subst 6955 6956 6549 6957 6970
refl 6952
law 6972
subst 6954 6951 6549 6971 6973
* 6551 5208
spec 6667 5208 6668
* 70 5208
* 148 5186
= 6978 5187
refl 6977
law 6980
subst 6979 70 6551 6675 6981
= 1 6978
spec 6650 5208 6680
subst 6983 6977 6937 6984 6981
subst 6950 6977 6975 6982 6985
subst 6950 6975 6952 6976 6986
subst 6950 6952 6550 6974 6987
refl 6938
law 6989
subst 6949 6937 6550 6988 6990
subst 6941 6942 6566 6947 6991
+ 6923 1
* 112 6993
+ 6939 606
= 6994 6995
spec 5410 6919 5411
spec 6996 5 6997
subst 6936 6938 6566 6992 6998
refl 6933
law 7000
subst 6935 6928 6566 6999 7001
+ 1 6930
= 6931 7003
refl 6929
law 7005
subst 7004 70 6551 6675 7006
subst 6932 6933 6572 7002 7007
spec 5410 1 5411
spec 4559 6920 7009
subst 6927 6929 6572 7008 7010
subst 6927 6572 6553 6589 7011
= 6545 606
= 6544 1
+ 6920 1
+ 6924 5
= 7016 1
+ 6919 13
+ 6923 8
+ 5 6993
= 7019 7020
* 17 5210
+ 7022 8
+ 7022 1
+ 5 7024
= 7023 7025
all 7026
spec 34 6919 1288
spec 7027 1 7028
spec 7021 5 7029
+ 6919 8
+ 6923 18
= 7032 6993
refl 7031
law 7034
subst 7033 8 13 4761 7035
+ 6924 1
+ 6923 25
= 7037 7038
+ 7022 5
+ 7040 1
= 7041 7023
all 7042
spec 23 6919 1288
spec 7043 5 7044
spec 7039 1 7045
subst 7017 7031 7018 7036 7046
subst 7017 7018 6921 7030 7047
= 6544 13
= 6543 1
* 5 6560
* 17 6563
= 7052 1
+ 5 6919
spec 3849 6919 3850
* 5 6551
+ 4543 7056
* 17 1161
+ 4546 7058
= 7059 1
+ 5 7056
+ 17 7058
= 7062 25
= 7058 1
* 64 17
spec 5513 17 5514
* 59 17
* 69 112
= 7068 548
refl 7067
law 7070
subst 7069 59 64 6643 7071
= 1 7068
spec 84 17 6653
subst 7073 7067 7056 7074 7071
subst 7064 7067 7065 7072 7075
subst 7064 7065 6919 7066 7076
refl 7061
law 7078
subst 7063 7056 6919 7077 7079
+ 1 7058
= 7059 7081
refl 7057
law 7083
subst 7082 4543 5 4569 7084
subst 7060 7061 7054 7080 7085
spec 4576 6551 4577
subst 7053 7057 7054 7086 7087
subst 7053 7054 6920 7055 7088
= 6543 70
refl 712
law 7091
subst 7090 711 6560 6794 7092
subst 7050 7051 6920 7089 7093
refl 713
law 7095
subst 7049 712 6920 7094 7096
subst 7014 7015 6921 7048 7097
refl 714
law 7099
subst 7013 713 6921 7098 7100
subst 6918 6922 6553 7012 7101
refl 715
law 7103
subst 6917 714 6553 7102 7104
subst 6547 6899 6836 6916 7105
subst 6547 6836 6554 6898 7106
subst 6547 6554 717 6835 7107
gen 7108
gen 7109
gen 7110
mp 721 6541 7111
intro 7112
* 1760 5
* 2430 1
s 7115
= 7114 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
= 58 225
imp 7124 89
all 7125
spec 3285 193 1288
spec 419 1 1288
mp 419 7127 7128
= 113 127
imp 7130 89
all 7131
imp 7132 89
imp 853 186
imp 3120 7134
spec 6189 17 6190
spec 7135 112 7136
+ 193 5
= 7138 17
spec 730 5 1288
+ 6 17
= 7141 1
+ 51 13
+ 168 5
= 1 7144
= 7144 1
+ 51 17
+ 7147 5
= 7148 1
+ 51 18
= 7150 415
refl 6042
law 7152
subst 7151 8 13 4761 7153
+ 7147 1
+ 51 25
= 7155 7156
spec 6598 5 6599
spec 7157 1 7158
subst 7149 6042 7143 7154 7159
= 7144 13
= 168 1
+ 5 51
spec 3849 51 3850
+ 17 51
= 1 7165
= 7165 1
+ 5 0
s 7168
+ 17 0
s 7170
= 7171 193
add0 5
law 7173
refl 7169
law 7175
subst 7172 7168 5 7174 7176
addS 5 0
law 7178
subst 7167 7169 6 7177 7179
refl 7163
law 7181
subst 7166 7163 6 7180 7182
subst 7162 7163 4711 7164 7183
refl 7
law 7185
subst 7161 6 4711 7184 7186
subst 7146 6596 7143 7160 7187
subst 7145 7 7143 7188 7186
+ 415 5
spec 6598 1 6599
spec 6597 5 7191
= 7141 42
= 6 1
+ 1 51
spec 15 1 1288
spec 14 51 7196
= 1 7163
= 7163 1
+ 1 0
s 7200
= 7169 193
add0 1
law 7203
refl 7201
law 7205
subst 7202 7200 1 7204 7206
addS 1 0
law 7208
subst 7199 7201 193 7207 7209
refl 7195
law 7211
subst 7198 7195 193 7210 7212
subst 7194 7195 415 7197 7213
refl 7138
law 7215
subst 7193 193 415 7214 7216
subst 7142 7190 7143 7192 7217
subst 7142 7143 7 7189 7218
subst 7142 7 17 1288 7219
mp 7139 7140 7220
intro 7221
mp 732 7137 7222
mp 7133 7223 1288
mp 3871 7129 7224
* 3439 5
s 6464
= 7226 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
* 1760 1
* 1759 1759
* 1759 7236
s 7237
= 7235 7238
imp 7239 89
all 7240
= 415 1759
imp 7242 89
all 7243
imp 7244 89
spec 660 689 1288
= 415 231
imp 7247 89
all 7248
imp 7249 89
imp 597 7250
imp 4054 7251
spec 604 168 1288
spec 7252 225 7253
mp 4050 7254 4085
mp 3332 7255 1288
mp 7245 7246 7256
* 226 501
s 7258
* 7259 5
s 6449
= 7260 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
* 223 17
* 223 3438
* 7269 7270
+ 7271 5
* 3439 7272
= 7273 7227
imp 7274 89
all 7275
imp 7276 89
* 246 5
* 246 1759
* 7278 7279
+ 7280 1
spec 7266 7281 1288
* 1760 7281
* 2430 7280
s 7284
= 7283 7285
spec 7275 7280 1288
= 7273 1
* 1760 7280
+ 7289 7235
* 3439 7271
+ 7291 7226
= 7292 1
+ 7289 7238
* 3438 3438
* 3438 7295
s 7296
+ 7291 7297
= 7298 1
* 806 7280
s 7300
+ 7289 7301
* 2343 7271
s 7303
+ 7291 7304
= 7305 1
+ 1760 806
* 7307 7280
s 7308
+ 3439 2343
* 7310 7271
s 7311
* 1 7271
s 7313
= 7312 7314
= 1 2459
= 2459 1
+ 246 168
* 7318 362
s 7319
+ 223 246
* 7321 449
s 7322
= 7323 1
+ 1759 806
s 7325
= 1 7310
+ 3439 1
+ 3438 1
s 7329
= 7328 7330
spec 11 1759 1288
spec 7331 806 7332
refl 7307
law 7334
subst 7327 7307 7326 7333 7335
= 7323 193
* 7321 1
+ 234 251
= 7338 7339
+ 226 5
* 7341 1
* 226 1
+ 7343 59
= 7342 7344
all 7345
spec 80 246 1288
spec 7346 168 7347
spec 7340 362 7348
refl 7320
law 7350
subst 7337 7319 7325 7349 7351
subst 7324 7326 7307 7336 7352
* 1 449
s 7354
= 2459 7355
+ 246 17
s 7357
= 1 7321
addS 246 17
law 7360
refl 7318
law 7362
subst 7359 7318 7358 7361 7363
= 226 193
+ 223 112
= 1 7366
refl 7357
law 7368
subst 7367 7357 127 1288 7369
refl 223
law 7371
subst 7365 127 7357 7370 7372
subst 4723 7358 7318 7364 7373
refl 2430
law 7375
subst 7356 223 7318 7374 7376
subst 7317 7320 7307 7353 7377
subst 7316 2430 7307 7378 7376
refl 7309
law 7380
subst 7315 7307 2430 7379 7381
+ 7289 7300
s 7383
+ 7291 7303
s 7385
= 7386 193
= 1 7311
* 7310 1
* 3439 1
* 2343 1
+ 7390 7391
= 7389 7392
+ 7259 5
* 7394 1
* 7259 1
+ 7396 59
= 7395 7397
all 7398
spec 80 1760 1288
spec 7399 806 7400
spec 7393 7280 7401
refl 7308
law 7403
subst 7388 7308 7383 7402 7404
refl 7384
law 7406
subst 7387 7383 7308 7405 7407
addS 7289 7300
law 7409
subst 7306 7384 7309 7408 7410
subst 7306 7309 7285 7382 7411
+ 7291 193
= 7298 7413
= 1 7303
= 7303 1
* 168 7278
* 362 7279
* 7417 7418
* 449 7270
* 1 7420
= 7421 7296
* 246 7269
= 1 7423
= 7423 1
* 168 5
* 246 7426
* 246 17
* 223 7428
= 7429 234
refl 7427
law 7431
subst 7430 7426 362 1288 7432
+ 6923 1161
+ 5208 7434
+ 5 7435
= 1 7429
= 7429 1
+ 5 5208
* 5351 7439
* 4692 5191
= 7441 1
+ 7439 7434
+ 5191 1
+ 17 6615
= 7444 7445
spec 4448 5208 4449
spec 7446 7434 7447
* 51 7439
* 112 7439
+ 7449 7450
* 51 5191
* 127 5191
+ 7452 7453
= 7454 1
+ 7439 7450
+ 5191 7453
= 7457 7444
= 7453 1
+ 1161 6923
+ 1 1479
= 6583 7461
spec 15 1161 1288
spec 7462 6923 7463
* 112 5208
+ 148 7465
* 127 5186
+ 146 7467
= 7468 1
+ 1161 7465
+ 1479 7467
= 7471 6583
= 7467 1
* 5 662
* 17 5180
= 7475 70
refl 7474
law 7477
subst 7476 662 5186 5605 7478
* 1161 17
* 1479 1
* 17 5056
= 7481 7482
spec 6651 112 6652
spec 7483 17 7484
* 148 17
* 146 112
= 7487 548
refl 7486
law 7489
subst 7488 148 1161 5940 7490
= 1 7487
* 146 1
* 127 70
= 7493 7494
spec 5915 5 5916
spec 7495 17 7496
subst 7492 7486 7465 7497 7490
subst 7473 7486 7480 7491 7498
subst 7473 7480 7474 7485 7499
subst 7473 7474 6923 7479 7500
refl 7470
law 7502
subst 7472 7465 6923 7501 7503
+ 1 7467
= 7468 7505
refl 7466
law 7507
subst 7506 148 1161 5940 7508
subst 7469 7470 7460 7504 7509
* 127 25
+ 146 5056
= 7511 7512
* 225 8
+ 5058 4708
= 7514 7515
all 7516
spec 74 112 1288
spec 7517 5 7518
spec 7513 5208 7519
subst 7459 7466 7460 7510 7520
subst 7459 7460 7434 7464 7521
refl 7456
law 7523
subst 7458 7450 7434 7522 7524
+ 1 7453
= 7454 7526
= 7452 1
* 51 5208
+ 343 7529
+ 1653 5986
= 7531 1
+ 5 7529
+ 17 5986
= 7534 25
spec 56 5208 1288
refl 7533
law 7537
subst 7535 7529 5208 7536 7538
+ 1 5986
= 7531 7540
refl 7530
law 7542
subst 7541 343 5 6000 7543
subst 7532 7533 7439 7539 7544
spec 6007 5208 6013
subst 7528 7530 7439 7545 7546
refl 7451
law 7548
subst 7527 7449 7439 7547 7549
subst 7455 7456 7443 7525 7550
spec 6108 7439 6109
subst 7442 7451 7443 7551 7552
subst 7442 7443 7436 7448 7553
* 5351 7426
* 4692 7428
= 7556 6106
= 7428 1
* 7147 5
* 5351 17
= 7560 1
+ 343 69
+ 1653 662
= 7563 1
+ 5 69
+ 17 662
= 7566 25
refl 7565
law 7568
subst 7567 69 5208 6824 7569
= 7563 6948
refl 7562
law 7572
subst 7571 343 5 6000 7573
subst 7564 7565 7439 7570 7574
= 6087 6090
spec 4715 17 4716
spec 7576 5 7577
subst 7561 7562 7439 7575 7578
= 7428 6551
= 246 1
spec 2923 51 2924
= 1 5559
= 5559 1
= 5564 193
add0 17
law 7586
refl 7171
law 7588
subst 7585 7170 17 7587 7589
addS 17 0
law 7591
subst 7584 7171 168 7590 7592
refl 7165
law 7594
subst 7583 7165 168 7593 7595
subst 7581 7165 7147 7582 7596
refl 7426
law 7598
subst 7580 168 7147 7597 7599
subst 7558 7559 7439 7579 7600
refl 7555
law 7602
subst 7557 7426 7439 7601 7603
* 1 7428
= 7429 7605
subst 7606 246 5351 5577 7432
subst 7438 7555 7440 7604 7607
subst 7438 7440 7436 7554 7608
subst 7437 7427 7436 7609 7432
+ 5 1161
* 7147 7611
+ 17 1479
* 5351 7613
= 7614 1
+ 5208 6923
+ 7611 7616
+ 5186 7022
+ 7613 7618
= 7619 1
+ 1161 7616
+ 5 7621
+ 1479 7618
+ 17 7623
= 7624 25
= 7623 1
+ 5208 7460
+ 1479 7022
+ 5186 7628
= 7629 6615
refl 7627
law 7631
subst 7630 7460 7434 7464 7632
+ 1479 6615
+ 5186 6583
= 7634 7635
+ 989 8
+ 989 1
+ 5 7638
= 7637 7639
all 7640
spec 34 1161 1288
spec 7641 5208 7642
spec 7636 6923 7643
subst 7626 7627 7435 7633 7644
refl 7622
law 7646
subst 7625 7621 7435 7645 7647
+ 7613 1
+ 17 6583
= 7649 7650
spec 4448 1161 4449
spec 7651 7616 7652
subst 7620 7622 7436 7648 7653
* 51 7611
* 17 7611
+ 7655 7656
* 51 7613
* 112 7613
+ 7658 7659
= 7660 1
+ 7611 7656
+ 7613 7659
= 7663 7649
= 7659 1
+ 69 7058
* 112 1479
+ 662 7667
= 7668 1
+ 5208 7058
+ 5186 7667
= 7671 6615
= 7667 1
* 5208 112
spec 6689 112 6690
* 662 127
= 7676 5048
refl 7068
law 7678
subst 7677 69 5208 6824 7679
= 1 7676
spec 6966 112 6967
subst 7681 7068 7058 7682 7679
subst 7673 7068 7674 7680 7683
subst 7673 7674 6923 7675 7684
refl 7670
law 7686
subst 7672 7058 6923 7685 7687
+ 1 7667
= 7668 7689
refl 7666
law 7691
subst 7690 69 5208 6824 7692
subst 7669 7670 7616 7688 7693
* 112 25
+ 662 606
= 7695 7696
spec 5410 5 5411
spec 7697 1161 7698
subst 7665 7666 7616 7694 7699
refl 7662
law 7701
subst 7664 7656 7616 7700 7702
+ 1 7659
= 7660 7704
= 7658 1
+ 343 6726
* 51 1479
+ 1653 7708
= 7709 1
+ 5 6726
+ 17 7708
= 7712 25
spec 56 1161 1288
refl 7711
law 7715
subst 7713 6726 1161 7714 7716
+ 1 7708
= 7709 7718
refl 7707
law 7720
subst 7719 343 5 6000 7721
subst 7710 7711 7611 7717 7722
spec 6007 1161 6013
subst 7706 7707 7611 7723 7724
refl 7657
law 7726
subst 7705 7655 7611 7725 7727
subst 7661 7662 7617 7703 7728
spec 7576 7611 7577
subst 7615 7657 7617 7729 7730
subst 7615 7617 7436 7654 7731
* 7147 7278
* 5351 7269
= 7734 6087
= 7269 1
* 5351 5
* 4692 17
= 7738 1
+ 343 148
+ 1653 146
= 7741 1
+ 5 148
+ 17 146
= 7744 25
refl 7743
law 7746
subst 7745 148 1161 5940 7747
+ 1 146
= 7741 7749
refl 7740
law 7751
subst 7750 343 5 6000 7752
subst 7742 7743 7611 7748 7753
spec 6108 5 6109
subst 7739 7740 7611 7754 7755
= 7269 6551
refl 7278
law 7758
subst 7757 246 5351 5577 7759
subst 7736 7737 7611 7756 7760
refl 7733
law 7762
subst 7735 7278 7611 7761 7763
* 1 7269
= 7423 7765
refl 7417
law 7767
subst 7766 168 7147 7597 7768
subst 7425 7733 7612 7764 7769
subst 7425 7612 7436 7732 7770
subst 7425 7436 7427 7610 7771
subst 7425 7427 1759 7433 7772
subst 7424 7417 1759 7773 7768
* 3438 1
= 7775 7296
= 1 7420
= 7420 1
* 362 246
* 7779 1759
* 449 223
* 7781 3438
* 1 3438
= 7782 7783
* 449 1
= 7785 7354
spec 66 362 1288
spec 7786 246 7787
refl 7780
law 7789
subst 7784 7779 1759 7788 7790
= 1 7782
* 7781 1
* 449 234
= 7793 7794
* 501 5
* 7796 1
* 501 59
= 7797 7798
all 7799
spec 86 362 1288
spec 7800 246 7801
spec 7795 1759 7802
subst 7792 7780 7418 7803 7790
subst 7778 7780 7236 7791 7804
refl 7418
law 7806
subst 7777 7418 7236 7805 7807
refl 7237
law 7809
subst 7776 7236 7418 7808 7810
subst 7422 1759 7417 7774 7811
* 7269 1
* 2343 7813
* 7423 7785
= 7814 7815
* 2389 59
* 501 1
* 231 7818
= 7817 7819
all 7820
* 226 17
* 7822 59
* 521 70
= 7823 7824
all 7825
all 7826
spec 668 168 1288
spec 7827 362 7828
spec 7821 7278 7829
spec 7816 7279 7830
subst 7416 7419 7237 7812 7831
refl 7300
law 7833
subst 7415 7300 7237 7832 7834
refl 7294
law 7836
subst 7414 7237 7300 7835 7837
subst 7299 7302 7285 7412 7838
+ 7291 1
= 7292 7840
refl 7290
law 7842
subst 7841 7235 7238 1288 7843
subst 7293 7294 7285 7839 7844
+ 7271 1
* 3439 7846
+ 7291 7390
= 7847 7848
* 7259 8
+ 7260 7396
= 7850 7851
all 7852
spec 74 1760 1288
spec 7853 7280 7854
spec 7849 1 7855
subst 7288 7290 7285 7845 7856
mp 7286 7287 7857
intro 7858
mp 7277 7282 7859
intro 7860
mp 7268 1288 7861
intro 7862
gen 7863
mp 7241 7257 7864
intro 7865
dne 7866
mp 7234 1288 7867
intro 7868
gen 7869
mp 7126 7225 7870
intro 7871
dne 7872
mp 7123 1288 7873
intro 7874
gen 7875
mp 218 1288 7876
intro 7877
dne 7878
intro 7879
intro 7880
intro 7881
intro 7882
gen 7883
gen 7884
gen 7885
gen 7886
mp 710 7113 7887
intro 7888
* 5180 69
= 7890 1
* 112 83
* 112 69
* 127 7893
= 7894 1
* 112 5512
* 146 148
= 1 7897
spec 7495 70 7496
refl 664
law 7900
subst 7898 664 7896 7899 7901
= 7894 5056
= 7893 1
* 17 148
= 1 7905
= 7905 1
= 7905 70
refl 5512
law 7909
subst 7908 70 6551 6675 7910
subst 7907 7056 6919 7077 7911
subst 7906 5512 6919 7912 7910
* 17 64
= 7465 1
* 1 69
= 7474 59
refl 7916
law 7918
subst 7917 69 5208 6824 7919
* 6551 5
spec 6667 5 6668
* 70 5
= 7486 6551
refl 7923
law 7925
subst 7924 70 6551 6675 7926
= 1 7486
spec 6650 5 6680
subst 7928 7923 7914 7929 7926
subst 7915 7923 7921 7927 7930
subst 7915 7921 7916 7922 7931
subst 7915 7916 6919 7920 7932
= 7893 606
refl 83
law 7935
subst 7934 59 64 6643 7936
subst 7904 7914 6919 7933 7937
subst 7904 6919 5512 7913 7938
refl 7892
law 7940
subst 7903 83 5512 7939 7941
subst 7895 7896 664 7902 7942
spec 5914 59 5917
subst 7891 7892 664 7943 7944
gen 7945
gen 7946
gen 7947
gen 7948
mp 669 7889 7949
intro 7950
spec 651 1 1288
mp 597 7952 1288
* 168 1
* 17 6548
s 7955
= 7954 7956
imp 7957 89
all 7958
imp 7959 89
s 59
* 6 7961
= 7962 655
spec 7958 7961 1288
s 64
* 193 7965
* 1 1
* 1 7967
s 7968
= 7966 7969
subst 2030 5 193 1288 2032
* 6 5
s 7972
* 2014 7973
= 7974 1
+ 7967 7968
+ 7967 7976
+ 7967 7977
+ 1 7978
+ 1 7979
+ 1 7980
+ 51 7981
+ 51 7982
* 193 193
* 193 7984
s 7985
* 6 6
* 6 7987
s 7988
= 1 7989
= 7989 1
+ 7982 51
+ 653 654
+ 653 7993
+ 653 7994
+ 5 7995
+ 5 7996
+ 5 7997
+ 51 7998
+ 7999 51
= 8000 1
+ 7981 51
+ 51 8002
+ 7998 51
+ 51 8004
= 8005 415
= 8004 1
+ 51 7980
+ 1 8008
spec 6043 7980 6045
+ 7980 51
+ 1 8011
+ 7997 51
+ 5 8013
= 8014 8
= 8013 1
+ 51 7979
+ 1 8017
spec 6043 7979 6045
+ 7979 51
+ 1 8020
+ 7996 51
+ 5 8022
= 8023 8
= 8022 1
+ 51 7978
+ 1 8026
spec 6043 7978 6045
+ 7978 51
+ 1 8029
+ 7995 51
+ 5 8031
= 8032 8
= 8031 1
+ 51 7977
+ 7967 8035
+ 653 415
+ 653 1
+ 51 8038
= 8037 8039
+ 6548 8
+ 6548 1
+ 5 8042
= 8041 8043
all 8044
spec 34 7967 1288
spec 8045 51 8046
spec 8040 7977 8047
+ 7977 51
+ 7967 8049
+ 7994 51
+ 653 8051
= 8052 8038
= 8051 1
+ 51 7976
+ 7967 8055
spec 8040 7976 8047
+ 7976 51
+ 7967 8058
+ 7993 51
+ 653 8060
= 8061 8038
= 8060 1
+ 51 7968
+ 7967 8064
spec 8040 7968 8047
+ 7968 51
+ 7967 8067
+ 654 51
+ 653 8069
= 8070 8038
+ 654 1
+ 1 654
= 8072 8073
spec 15 7968 1288
spec 8074 51 8075
refl 8068
law 8077
subst 8071 8067 8064 8076 8078
+ 7993 1
+ 653 8072
= 8080 8081
+ 6548 5
+ 8083 1
= 8084 8041
all 8085
spec 23 7967 1288
spec 8086 7968 8087
spec 8082 51 8088
subst 8063 8068 8065 8079 8089
subst 8063 8065 8055 8066 8090
refl 8059
law 8092
subst 8062 8058 8055 8091 8093
+ 7994 1
+ 653 8080
= 8095 8096
spec 8086 7976 8087
spec 8097 51 8098
subst 8054 8059 8056 8094 8099
subst 8054 8056 8035 8057 8100
refl 8050
law 8102
subst 8053 8049 8035 8101 8103
+ 7995 1
+ 653 8095
= 8105 8106
spec 8086 7977 8087
spec 8107 51 8108
subst 8034 8050 8036 8104 8109
subst 8034 8036 8026 8048 8110
refl 8030
law 8112
subst 8033 8029 8026 8111 8113
+ 7996 1
+ 5 8105
= 8115 8116
spec 22 7978 4491
spec 8117 51 8118
subst 8025 8030 8027 8114 8119
subst 8025 8027 8017 8028 8120
refl 8021
law 8122
subst 8024 8020 8017 8121 8123
+ 7997 1
+ 5 8115
= 8125 8126
spec 22 7979 4491
spec 8127 51 8128
subst 8016 8021 8018 8124 8129
subst 8016 8018 8008 8019 8130
refl 8012
law 8132
subst 8015 8011 8008 8131 8133
+ 7998 1
+ 5 8125
= 8135 8136
spec 22 7980 4491
spec 8137 51 8138
subst 8007 8012 8009 8134 8139
subst 8007 8009 7982 8010 8140
refl 8003
law 8142
subst 8006 8002 7982 8141 8143
+ 7999 1
+ 51 8135
= 8145 8146
spec 6598 7981 6599
spec 8147 51 8148
subst 8001 8003 7983 8144 8149
s 7982
= 1 8000
+ 7982 0
s 8153
+ 7999 0
s 8155
= 8156 193
add0 7982
law 8158
refl 8154
law 8160
subst 8157 8153 7982 8159 8161
addS 7982 0
law 8163
subst 8001 8154 8151 8162 8164
refl 7992
law 8166
subst 8152 7992 8151 8165 8167
= 7989 193
= 7988 1
+ 1 7967
+ 1 8171
+ 51 8172
* 415 8173
+ 5 653
+ 5 8175
+ 51 8176
* 4711 8177
= 8178 1
+ 1 7977
+ 8173 8180
+ 5 7994
+ 8177 8182
= 8183 1
+ 8172 8180
+ 51 8185
+ 8176 8182
+ 51 8187
= 8188 415
= 8187 1
+ 8171 8180
+ 1 8191
+ 8175 8182
+ 5 8193
= 8194 8
= 8193 1
+ 7967 8180
+ 1 8197
+ 653 8182
+ 5 8199
= 8200 8
+ 653 8
+ 5 8038
= 8202 8203
spec 8045 1 8046
spec 8204 7977 8205
refl 8198
law 8207
subst 8201 8197 7979 8206 8208
+ 8175 1
= 8210 8203
spec 22 7967 4491
spec 8211 8180 8212
subst 8196 8198 7980 8209 8213
refl 8192
law 8215
subst 8195 8191 7980 8214 8216
+ 8176 1
+ 5 8210
= 8218 8219
spec 22 8171 4491
spec 8220 8180 8221
subst 8190 8192 7981 8217 8222
refl 8186
law 8224
subst 8189 8185 7981 8223 8225
+ 8177 1
+ 51 8218
= 8227 8228
spec 6598 8172 6599
spec 8229 8180 8230
subst 8184 8186 7982 8226 8231
* 51 8173
* 1 8173
+ 8233 8234
* 51 8177
* 5 8177
+ 8236 8237
= 8238 1
+ 8173 8234
+ 8177 8237
= 8241 8227
= 8237 1
* 1 8172
+ 52 8244
* 5 8176
+ 4543 8246
= 8247 1
+ 1 8244
+ 5 8246
= 8250 8
= 8246 1
* 1 8171
+ 7967 8253
* 5 8175
+ 653 8255
= 8256 8038
* 5 8
+ 653 59
= 8258 8259
spec 73 1 4597
spec 8260 7967 8261
refl 8254
law 8263
subst 8257 8253 7976 8262 8264
spec 8260 8171 8261
subst 8252 8254 7977 8265 8266
refl 8249
law 8268
subst 8251 8244 7977 8267 8269
+ 1 8246
= 8247 8271
refl 8245
law 8273
subst 8272 52 1 4605 8274
subst 8248 8249 8180 8270 8275
spec 4612 8172 4613
subst 8243 8245 8180 8276 8277
refl 8240
law 8279
subst 8242 8234 8180 8278 8280
+ 1 8237
= 8238 8282
= 8236 1
* 51 8172
+ 6723 8285
* 51 8176
+ 6723 8287
= 8288 1
+ 51 8285
+ 51 8287
= 8291 415
= 8287 1
* 51 8171
+ 55 8294
* 51 8175
+ 343 8296
= 8297 1
+ 1 8294
+ 5 8296
= 8300 8
= 8296 1
* 51 7967
+ 55 8303
* 51 653
+ 343 8305
= 8306 1
+ 1 8303
+ 5 8305
= 8309 8
spec 56 7967 1288
refl 8308
law 8312
subst 8310 8303 7967 8311 8313
+ 1 8305
= 8306 8315
refl 8304
law 8317
subst 8316 55 1 5115 8318
subst 8307 8308 8171 8314 8319
spec 6011 1 6012
spec 6010 7967 8321
subst 8302 8304 8171 8320 8322
refl 8299
law 8324
subst 8301 8294 8171 8323 8325
+ 1 8296
= 8297 8327
refl 8295
law 8329
subst 8328 55 1 5115 8330
subst 8298 8299 8172 8326 8331
spec 6010 8171 8321
subst 8293 8295 8172 8332 8333
refl 8290
law 8335
subst 8292 8285 8172 8334 8336
+ 1 8287
= 8288 8338
refl 8286
law 8340
subst 8339 6723 51 6738 8341
subst 8289 8290 8173 8337 8342
spec 6745 8172 6746
subst 8284 8286 8173 8343 8344
refl 8235
law 8346
subst 8283 8233 8173 8345 8347
subst 8239 8240 8181 8281 8348
spec 4715 1 4716
spec 4714 8173 8350
subst 8179 8235 8181 8349 8351
subst 8179 8181 7982 8232 8352
* 415 7984
* 4711 7987
= 8355 4712
= 7987 1
* 415 415
* 4711 4711
= 8359 1
+ 415 8171
spec 6597 8171 7191
* 1 415
+ 6743 8363
* 51 4711
* 5 4711
+ 8365 8366
= 8367 1
+ 415 8363
+ 4711 8366
= 8370 6596
= 8366 1
+ 52 7967
+ 4543 653
+ 1 653
= 8374 8375
refl 8373
law 8377
subst 8376 52 1 4605 8378
spec 4612 1 4613
subst 8372 8373 8171 8379 8380
refl 8369
law 8382
subst 8371 8363 8171 8381 8383
+ 1 8366
= 8367 8385
= 8365 1
+ 6723 343
= 8388 1
+ 51 55
+ 51 343
= 8391 415
refl 8390
law 8393
subst 8392 55 1 5115 8394
+ 1 343
= 8388 8396
refl 6744
law 8398
subst 8397 6723 51 6738 8399
subst 8389 8390 415 8395 8400
spec 6745 1 6746
subst 8387 6744 415 8401 8402
refl 8364
law 8404
subst 8386 6743 415 8403 8405
subst 8368 8369 8361 8384 8406
spec 4714 415 8350
subst 8360 8364 8361 8407 8408
subst 8360 8361 8173 8362 8409
* 415 193
* 4711 6
= 8412 4712
refl 8411
law 8414
subst 8413 193 415 7214 8415
* 1 6
= 7987 8417
refl 7984
law 8419
subst 8418 193 415 7214 8420
subst 8357 8411 8358 8416 8421
subst 8357 8358 8173 8410 8422
refl 8354
law 8424
subst 8356 7984 8173 8423 8425
* 1 7987
= 7988 8427
refl 7985
law 8429
subst 8428 193 415 7214 8430
subst 8170 8354 8174 8426 8431
subst 8170 8174 7982 8353 8432
refl 7986
law 8434
subst 8169 7985 7982 8433 8435
subst 7991 8151 7992 8168 8436
subst 7991 7992 7983 8150 8437
subst 7990 7986 7983 8438 8435
+ 51 415
+ 51 8171
* 8440 8441
+ 51 4711
+ 51 8175
* 8443 8444
= 8445 1
+ 1 8180
+ 51 8447
+ 8441 8448
+ 5 8182
+ 51 8450
+ 8444 8451
= 8452 1
+ 8171 8448
+ 51 8454
+ 8175 8451
+ 51 8456
= 8457 415
= 8456 1
+ 7967 8448
+ 1 8460
+ 653 8451
+ 5 8462
= 8463 8
= 8462 1
+ 7967 8447
+ 51 8466
+ 653 8450
+ 51 8468
= 8469 415
= 8468 1
spec 8204 8180 8205
subst 8471 8198 7980 8209 8472
refl 8467
law 8474
subst 8470 8466 7980 8473 8475
spec 8040 8447 8047
subst 8465 8467 8008 8476 8477
refl 8461
law 8479
subst 8464 8460 8008 8478 8480
spec 8211 8448 8212
subst 8459 8461 8009 8481 8482
subst 8459 8009 7982 8010 8483
refl 8455
law 8485
subst 8458 8454 7982 8484 8486
+ 8444 1
+ 51 8210
= 8488 8489
spec 6598 8171 6599
spec 8490 8448 8491
subst 8453 8455 7983 8487 8492
* 51 8441
* 415 8441
+ 8494 8495
* 51 8444
* 4711 8444
+ 8497 8498
= 8499 1
+ 8441 8495
+ 8444 8498
= 8502 8488
= 8498 1
+ 1 7976
+ 8441 8505
+ 5 7993
+ 8444 8507
= 8508 1
+ 8171 8505
+ 51 8510
+ 8175 8507
+ 51 8512
= 8513 415
= 8512 1
+ 7967 8505
+ 1 8516
+ 653 8507
+ 5 8518
= 8519 8
spec 8204 7976 8205
refl 8517
law 8522
subst 8520 8516 8180 8521 8523
spec 8211 8505 8212
subst 8515 8517 8447 8524 8525
refl 8511
law 8527
subst 8514 8510 8447 8526 8528
spec 8490 8505 8491
subst 8509 8511 8448 8529 8530
* 1 8441
+ 8494 8532
* 5 8444
+ 8497 8534
= 8535 1
+ 8441 8532
+ 8444 8534
= 8538 8488
= 8534 1
+ 52 8253
+ 4543 8255
= 8542 1
+ 1 8253
+ 5 8255
= 8545 8
refl 8544
law 8547
subst 8546 8253 7976 8262 8548
+ 1 8255
= 8542 8550
refl 8541
law 8552
subst 8551 52 1 4605 8553
subst 8543 8544 8505 8549 8554
spec 4612 8171 4613
subst 8540 8541 8505 8555 8556
refl 8537
law 8558
subst 8539 8532 8505 8557 8559
+ 1 8534
= 8535 8561
= 8497 1
+ 6723 8294
+ 6723 8296
= 8565 1
+ 51 8294
+ 51 8296
= 8568 415
refl 8567
law 8570
subst 8569 8294 8171 8323 8571
= 8565 8327
refl 8564
law 8574
subst 8573 6723 51 6738 8575
subst 8566 8567 8441 8572 8576
spec 6745 8171 6746
subst 8563 8564 8441 8577 8578
refl 8533
law 8580
subst 8562 8494 8441 8579 8581
subst 8536 8537 8506 8560 8582
spec 4714 8441 8350
subst 8504 8533 8506 8583 8584
subst 8504 8506 8448 8531 8585
refl 8501
law 8587
subst 8503 8495 8448 8586 8588
+ 1 8498
= 8499 8590
refl 8496
law 8592
subst 8591 8494 8441 8579 8593
subst 8500 8501 8449 8589 8594
* 8443 1
+ 55 4712
= 8596 8597
spec 4715 415 4716
spec 8598 8441 8599
subst 8446 8496 8449 8595 8600
subst 8446 8449 7983 8493 8601
* 193 1
s 8603
* 8440 8604
* 8443 7973
= 8606 8596
= 7973 1
+ 8171 51
+ 8175 51
= 8610 1
+ 51 7967
+ 1 8612
spec 6043 7967 6045
+ 7967 51
+ 1 8615
+ 653 51
+ 5 8617
= 8618 8
= 8038 8375
spec 15 7967 1288
spec 8620 51 8621
refl 8616
law 8623
subst 8619 8615 8612 8622 8624
spec 8211 51 8212
subst 8611 8616 8613 8625 8626
subst 8611 8613 8441 8614 8627
s 8171
= 1 8610
+ 8171 0
s 8631
+ 8175 0
s 8633
= 8634 193
add0 8171
law 8636
refl 8632
law 8638
subst 8635 8631 8171 8637 8639
addS 8171 0
law 8641
subst 8611 8632 8629 8640 8642
refl 8609
law 8644
subst 8630 8609 8629 8643 8645
= 7973 193
= 7972 1
* 415 1
* 4711 5
= 8650 1
+ 55 7967
+ 343 653
= 8653 8375
refl 8652
law 8655
subst 8654 55 1 5115 8656
spec 4714 1 8350
subst 8651 8652 8171 8657 8658
= 7972 64
refl 8603
law 8661
subst 8660 193 415 7214 8662
subst 8648 8649 8171 8659 8663
refl 8604
law 8665
subst 8647 8603 8171 8664 8666
subst 8608 8629 8609 8646 8667
subst 8608 8609 8441 8628 8668
refl 8605
law 8670
subst 8607 8604 8441 8669 8671
* 1 7973
= 7974 8673
s 193
= 2014 1
+ 415 51
+ 4711 51
= 8678 1
+ 51 7195
+ 51 7163
= 8681 415
refl 8680
law 8683
subst 8682 7195 415 7197 8684
spec 6597 51 7191
subst 8679 8680 8440 8685 8686
s 415
= 1 8678
+ 415 0
s 8690
+ 4711 0
s 8692
= 8693 193
add0 415
law 8695
refl 8691
law 8697
subst 8694 8690 415 8696 8698
addS 415 0
law 8700
subst 8679 8691 8688 8699 8701
refl 8677
law 8703
subst 8689 8677 8688 8702 8704
= 2014 193
refl 8675
law 8707
subst 8706 193 415 7214 8708
subst 8676 8688 8677 8705 8709
subst 8676 8677 8440 8687 8710
* 8675 8604
refl 8712
law 8713
subst 8674 8675 8440 8711 8714
subst 7975 8605 8442 8672 8715
subst 7975 8442 7983 8602 8716
subst 7975 7983 7986 8439 8717
subst 7970 193 5 7971 8718
mp 7963 7964 8719
intro 8720
mp 7960 1288 8721
intro 8722
gen 8723
mp 196 7953 8724
intro 8725
dne 8726
intro 8727
gen 8728
mp 661 7951 8729
intro 8730
spec 198 1 1288
= 0 1
imp 8733 89
imp 597 8734
spec 189 0 1288
spec 8735 1 8736
mp 597 8737 1288
subst 6443 1 0 1288 6445
mp 8733 8738 8739
intro 8740
mp 192 8732 8741
intro 8742
gen 8743
mp 652 8731 8744
intro 8745
= 8 246
imp 8747 89
all 8748
imp 8749 89
imp 8750 636
imp 597 8751
all 8752
imp 8753 640
imp 8754 89
imp 8755 89
imp 597 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 648 8761
all 8762
= 8 0
imp 8764 89
all 8765
imp 8766 89
imp 8767 636
imp 597 8768
all 8769
imp 8770 200
imp 8771 89
imp 8772 89
imp 597 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
ind 648
= 59 168
imp 8780 89
all 8781
imp 8782 89
imp 8767 8783
imp 597 8784
all 8785
imp 102 89
imp 8786 8787
imp 8788 89
imp 8789 89
imp 419 8790
imp 8791 89
spec 8776 193 1288
mp 419 1288 7128
= 415 0
imp 8795 89
all 8796
imp 8797 89
spec 181 0 1288
imp 108 597
imp 593 8800
all 8801
spec 125 51 1288
spec 8802 1 8803
spec 8801 0 8804
mp 597 8805 1288
mp 8767 8806 1288
mp 8798 8799 8807
intro 8808
dne 8809
intro 8810
intro 8811
gen 8812
mp 8786 1288 8813
mp 102 8814 3815
intro 8815
mp 8789 8794 8816
intro 8817
mp 8792 8793 8818
intro 8819
mp 8778 8779 8820
= 8 223
imp 8822 89
all 8823
imp 8824 89
imp 8825 636
imp 597 8826
all 8827
imp 853 89
imp 8828 8829
imp 8830 89
imp 8831 89
imp 597 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
* 5 168
= 415 8838
imp 8839 89
all 8840
imp 8841 89
* 17 246
= 59 8843
imp 8844 89
all 8845
imp 8846 89
imp 8750 8847
imp 597 8848
all 8849
= 113 8838
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8850 8855
imp 8856 89
imp 8857 89
imp 8842 8858
imp 8859 89
spec 8835 8417 1288
= 415 168
imp 8862 89
all 8863
imp 8864 89
spec 604 1 1288
spec 603 6 8866
mp 597 8867 1288
spec 419 5 1288
mp 8865 8868 8869
mp 8842 1288 8870
= 1 168
imp 8872 89
= 70 112
imp 8874 89
all 8875
imp 8876 89
= 70 148
imp 8878 89
all 8879
imp 8880 89
imp 8877 8881
spec 617 1 1288
spec 616 5 8883
spec 8882 168 8884
imp 677 725
imp 597 8886
spec 8887 1 1288
mp 597 8888 1288
spec 619 17 6427
spec 209 168 6425
mp 8750 8891 1288
mp 8873 8892 1288
mp 263 8890 8893
mp 632 8889 8894
mp 636 8885 8895
mp 8847 1288 8896
intro 8897
= 64 8838
spec 8845 5 1288
= 6551 8843
subst 6443 1 168 1288 6445
* 1 246
= 251 8903
spec 66 168 1288
spec 8904 5 8905
subst 8901 168 1 8902 8906
mp 8899 8900 8907
intro 8908
mp 8847 1288 8909
intro 8910
mp 8873 8898 8911
intro 8912
dne 8913
intro 8914
intro 8915
gen 8916
mp 8850 1288 8917
= 8 8838
imp 8919 89
all 8920
imp 8921 89
spec 2915 1 2916
spec 3995 8417 8923
mp 121 8924 1288
spec 627 1 1288
spec 626 6 8926
mp 8865 8927 8869
mp 8922 8925 8928
mp 8854 8918 8929
intro 8930
mp 8857 8871 8931
intro 8932
mp 8860 8861 8933
intro 8934
intro 8935
mp 121 1288 1288
intro 8937
intro 8938
mp 641 1288 8939
intro 8940
dne 8941
mp 121 8936 8942
intro 8943
mp 639 1288 1288
intro 8945
intro 8946
mp 641 1288 8947
intro 8948
dne 8949
mp 639 8944 8950
intro 8951
mp 642 1288 1288
intro 8953
intro 8954
mp 644 1288 8955
intro 8956
dne 8957
mp 642 8952 8958
intro 8959
mp 644 1288 3098
intro 8961
dne 8962
mp 597 8960 8963
intro 8964
mp 645 8965 1288
mp 8837 1288 8966
intro 8967
gen 8968
mp 647 1288 8969
intro 8970
dne 8971
intro 8972
gen 8973
mp 8763 8821 8974
gen 8975
mp 650 8746 8976
intro 8977
+ 4546 1
= 8979 69
imp 8980 89
all 8981
imp 8982 89
= 25 4546
imp 8984 89
all 8985
imp 8986 89
= 113 5396
imp 8988 89
all 8989
imp 8990 89
+ 5396 1
= 8992 5
imp 8993 89
all 8994
imp 8995 89
imp 8996 121
imp 8991 8997
spec 3996 4543 3997
spec 8998 59 8999
= 5 4543
imp 1992 121
spec 110 5 1288
spec 9002 4543 9003
= 1 4546
refl 4543
law 9006
subst 9005 4543 5 4569 9007
mp 9001 9004 9008
mp 8987 9000 9009
= 8992 148
imp 9011 89
all 9012
imp 9013 89
imp 597 9014
imp 6234 9015
= 147 5407
imp 9017 89
all 9018
imp 9019 89
imp 108 9020
imp 4046 9021
all 9022
= 2633 112
imp 9024 89
all 9025
imp 9026 89
* 225 17
+ 9028 1
= 9029 148
imp 9030 89
all 9031
imp 9032 89
imp 108 9033
imp 9027 9034
all 9035
all 9036
spec 157 5 1288
spec 9037 5 9038
spec 9023 51 9039
spec 9016 1 9040
mp 3133 9041 3135
mp 597 9042 1288
mp 8983 9010 9043
intro 9044
gen 9045
gen 9046
mp 628 8978 9047
intro 9048
+ 7165 1
= 9050 7163
imp 9051 89
all 9052
imp 9053 89
= 5275 18
imp 9055 89
all 9056
imp 9057 89
imp 9058 3993
all 9059
spec 166 5 1288
spec 9060 1 9061
spec 164 51 9062
= 169 7163
imp 9064 89
all 9065
imp 9066 89
= 9050 168
imp 9068 89
all 9069
imp 9070 89
+ 5559 1
= 9072 246
imp 9073 89
all 9074
imp 9075 89
= 9072 5
imp 9077 89
all 9078
imp 9079 89
imp 1745 9080
imp 9076 9081
+ 4724 1
= 9083 17
imp 9084 89
all 9085
imp 9086 89
= 9083 5
imp 9088 89
all 9089
imp 9090 89
imp 108 9091
imp 9087 9092
all 9093
spec 125 7163 1288
spec 9094 6 9095
spec 9082 7195 9096
= 7163 6
imp 7167 9080
spec 110 7163 1288
spec 9099 6 9100
refl 6
law 9102
subst 8872 6 4711 7184 9103
subst 7167 4711 6 9104 7164
mp 9098 9101 9105
mp 9071 9097 9106
= 7 7163
imp 9108 89
all 9109
imp 9110 89
= 386 168
imp 9112 89
all 9113
imp 9114 89
imp 186 1745
imp 9115 9116
spec 3196 193 3197
spec 9117 7195 9118
mp 173 9119 1288
= 193 7195
imp 7194 186
spec 110 193 1288
spec 9122 7195 9123
subst 7198 7195 415 7197 7212
subst 7194 415 7195 9125 7214
mp 9121 9124 9126
mp 9111 9120 9127
mp 9067 9107 9128
mp 9054 9063 9129
intro 9130
gen 9131
gen 9132
mp 621 9049 9133
intro 9134
= 5056 662
imp 9136 89
all 9137
imp 9138 89
* 112 64
= 9140 69
spec 9137 64 1288
* 127 5208
= 9143 1
* 606 5
* 5407 17
= 9146 6551
refl 9145
law 9148
subst 9147 606 17 1288 9149
= 1 9146
spec 5915 1 5916
spec 5442 5 9152
subst 9151 9145 9140 9153 9149
subst 9144 9145 69 9150 9154
mp 9141 9142 9155
intro 9156
mp 9139 1288 9157
intro 9158
gen 9159
mp 609 1288 9160
intro 9161
dne 9162
intro 9163
gen 9164
gen 9165
gen 9166
mp 618 9135 9167
intro 9168
+ 6723 1
= 9170 69
imp 9171 89
all 9172
imp 9173 89
= 415 6723
imp 9175 89
all 9176
imp 9177 89
= 9170 5
imp 9179 89
all 9180
imp 9181 89
imp 9182 597
imp 9178 9183
spec 8802 6723 8803
spec 9184 59 9185
= 51 6723
= 51 1
imp 9188 597
spec 110 51 1288
spec 9189 6723 9190
= 1 6723
refl 6723
law 9193
subst 9192 6723 51 6738 9194
mp 9187 9191 9195
mp 9178 9186 9196
= 9170 148
imp 9198 89
all 9199
imp 9200 89
imp 597 9201
imp 787 9202
= 4065 5407
imp 9204 89
all 9205
imp 9206 89
imp 108 9207
imp 673 9208
all 9209
spec 4080 5 4081
spec 9210 51 9211
spec 9203 1 9212
mp 593 9213 1288
mp 597 9214 1288
mp 9174 9197 9215
intro 9216
intro 9217
gen 9218
gen 9219
mp 605 9169 9220
intro 9221
= 224 1033
imp 9223 89
all 9224
imp 9225 89
+ 1038 127
= 17 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9234 89
imp 1027 9235
imp 9236 89
imp 9237 89
imp 357 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 1082 104
imp 9246 9247
all 9248
all 9249
imp 587 9250
all 9251
imp 361 465
all 9253
all 9254
= 224 344
imp 9256 89
all 9257
imp 9258 89
+ 349 127
= 17 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
imp 9267 89
imp 9255 9268
imp 9269 89
imp 9270 89
imp 357 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9255 399
imp 9280 89
imp 9281 89
imp 357 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 104
imp 9279 9291
all 9292
all 9293
ind 587
imp 361 517
all 9296
all 9297
imp 9298 399
imp 9299 89
imp 9300 89
imp 357 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 411
spec 413 17 1288
spec 9310 1 9311
mp 9290 9312 1288
subst 6443 1 51 9313 6445
spec 9310 5 9311
mp 9279 9315 1288
subst 1992 51 1 9314 9316
intro 9317
intro 9318
gen 9319
gen 9320
mp 9294 9295 9321
= 17 5048
imp 9323 89
imp 1327 9324
imp 9325 89
imp 9326 89
all 9327
imp 2950 1183
all 9329
all 9330
= 386 2933
imp 9332 89
all 9333
imp 9334 89
+ 2938 112
= 17 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9335 9341
imp 9342 89
imp 9343 89
imp 9331 9344
imp 9345 89
imp 9346 89
imp 357 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
= 5 4373
imp 9356 89
imp 9355 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 1158 9362
imp 1372 485
imp 9364 89
imp 9365 89
imp 357 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
= 5 4721
imp 9375 89
imp 1283 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9374 9381
all 9382
spec 558 112 1288
spec 9383 17 9384
spec 9363 5 9385
mp 9246 9386 1288
= 17 4373
imp 9388 89
imp 9355 9389
imp 9390 89
imp 9391 89
all 9392
imp 1791 1258
all 9394
all 9395
* 1083 5
s 9397
= 386 9398
imp 9399 89
all 9400
imp 9401 89
* 1 9398
+ 9403 112
= 17 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
imp 9411 89
imp 9396 9412
imp 9413 89
imp 9414 89
imp 357 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 9376
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 1238 9428
imp 448 1258
all 9430
all 9431
imp 9432 485
imp 9433 89
imp 9434 89
imp 357 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
* 5 1829
s 9444
+ 9445 1
= 9446 368
imp 9447 89
all 9448
imp 9449 89
+ 373 9444
= 127 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 292 9458
imp 500 9459
all 9460
all 9461
imp 9462 536
imp 9463 89
imp 9464 89
imp 357 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
= 5 7354
imp 9474 89
imp 9473 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9443 9480
all 9481
spec 558 127 1288
spec 9482 112 9483
spec 9429 5 9484
mp 1134 9485 1288
= 112 17
= 4393 1
mp 9388 1288 1288
intro 9489
intro 9490
mp 9390 1288 9491
intro 9492
dne 9493
subst 4360 17 4373 9494 4367
= 4393 4721
= 224 2933
imp 9497 89
all 9498
imp 9499 89
+ 2938 127
= 17 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 9508 89
imp 9331 9509
imp 9510 89
imp 9511 89
imp 357 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
= 2736 9398
imp 9521 89
all 9522
imp 9523 89
+ 9403 225
= 17 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9524 9530
imp 9531 89
imp 9532 89
imp 9396 9533
imp 9534 89
imp 9535 89
imp 357 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9423 1992
imp 9544 9545
= 169 1242
imp 9547 89
all 9548
imp 9549 89
imp 9550 9459
all 9551
all 9552
* 1162 5
s 9554
= 224 9555
imp 9556 89
all 9557
imp 9558 89
* 1 9555
+ 9560 127
= 17 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9559 9566
imp 9567 89
imp 9568 89
imp 9553 9569
imp 9570 89
imp 9571 89
imp 357 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
= 386 9555
imp 9581 89
all 9582
imp 9583 89
+ 9560 112
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9584 9590
imp 9591 89
imp 9592 89
imp 9553 9593
imp 9594 89
imp 9595 89
imp 357 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 104
imp 9580 9605
all 9606
spec 9607 5 1288
spec 9546 1 9608
= 112 4375
imp 9610 89
imp 9520 9611
mp 9520 1288 1288
intro 9613
intro 9614
mp 9612 1288 9615
intro 9616
dne 9617
mp 9520 9609 9618
mp 9355 1288 1288
intro 9620
intro 9621
mp 9390 1288 9622
intro 9623
dne 9624
mp 9355 9619 9625
refl 4375
law 9627
subst 9496 5 1 9626 9628
subst 9488 4373 17 9495 9629
mp 9610 1288 1288
intro 9631
intro 9632
mp 9612 1288 9633
intro 9634
dne 9635
subst 3645 4375 17 9630 9636
mp 9487 1288 9637
intro 9638
gen 9639
mp 9393 9486 9640
intro 9641
dne 9642
mp 37 1288 9643
intro 9644
gen 9645
mp 9328 9387 9646
intro 9647
dne 9648
intro 9649
intro 9650
gen 9651
gen 9652
intro 9653
gen 9654
mp 9252 9322 9655
gen 9656
mp 589 9222 9657
intro 9658
imp 9328 89
= 112 4373
imp 9661 89
imp 9355 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
s 7822
= 7 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 5
= 112 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
imp 9681 89
all 9682
imp 1585 89
all 9684
imp 9685 89
all 9686
spec 442 5 1288
spec 9687 1 9688
spec 440 112 9689
= 127 4721
imp 9691 89
imp 9423 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
spec 9695 1 1288
= 127 350
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 348 9703
imp 9704 89
= 362 285
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 283 9710
imp 9711 89
= 362 1095
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 1094 9717
imp 9718 89
imp 9712 9719
imp 1297 9720
all 9721
all 9722
= 169 1302
imp 9724 89
all 9725
imp 9726 89
+ 1307 17
= 127 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
imp 9735 89
imp 9723 9736
imp 9737 89
imp 9738 89
imp 9705 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
spec 9353 17 1288
= 342 1654
imp 9746 89
all 9747
imp 9748 89
+ 1659 51
= 112 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
* 366 127
s 9758
= 504 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 502
= 225 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 963 9772
imp 500 9773
all 9774
all 9775
imp 9776 9682
imp 9777 89
imp 9778 89
imp 9757 9779
imp 9780 89
spec 9742 5 1288
mp 9757 1288 1288
= 386 1083
imp 9784 89
all 9785
imp 9786 89
* 1698 225
s 9788
= 1090 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 1088
= 362 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
imp 2428 9802
imp 9787 9803
* 366 362
s 9805
= 1170 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 1168
= 449 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
imp 820 9819
imp 1166 9820
all 9821
spec 9822 5 1288
spec 9804 1 9823
= 2660 1020
imp 9825 89
all 9826
imp 9827 89
imp 2680 1745
imp 2977 9829
spec 3196 362 3197
spec 9830 444 9831
mp 500 9832 1288
spec 102 362 1288
mp 9828 9833 9834
mp 1024 9824 9835
mp 963 9836 1288
intro 9837
intro 9838
gen 9839
gen 9840
mp 9776 1288 9841
mp 9681 9842 1288
intro 9843
mp 9778 9783 9844
intro 9845
mp 9781 9782 9846
intro 9847
mp 9744 9745 9848
intro 9849
mp 9355 1288 9850
* 1031 17
s 9852
= 365 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 363
= 112 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
= 224 9853
imp 9867 89
all 9868
imp 9869 89
+ 9858 127
= 112 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
* 1107 112
s 9879
= 2736 9880
imp 9881 89
all 9882
imp 9883 89
* 1 9880
+ 9885 225
= 127 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9884 9891
imp 9892 89
= 7 9880
imp 9894 89
all 9895
imp 9896 89
+ 9885 5
= 127 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9897 9903
imp 9904 89
imp 9905 3645
imp 9893 9906
* 1187 127
s 9908
= 169 9909
imp 9910 89
all 9911
imp 9912 89
* 1 9909
+ 9914 17
= 225 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9913 9920
imp 9921 89
= 7 9909
imp 9923 89
all 9924
imp 9925 89
+ 9914 5
= 225 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
imp 9934 104
imp 9922 9935
all 9936
imp 2428 104
imp 2416 9938
all 9939
all 9940
= 449 314
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 312 9946
imp 9947 89
= 449 326
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 325 9953
imp 9954 89
imp 9955 104
imp 9948 9956
all 9957
all 9958
all 9959
spec 339 17 1288
spec 9960 5 9961
spec 9941 223 9962
spec 9937 112 9963
spec 9907 4373 9964
mp 9878 9965 1288
= 2736 226
imp 9967 89
all 9968
imp 9969 89
= 2931 444
imp 9971 89
all 9972
imp 9973 89
* 444 112
s 9975
= 7 9976
imp 9977 89
all 9978
imp 9979 89
* 1 9976
+ 9981 5
= 127 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9980 9987
imp 9988 89
= 452 9880
imp 9990 89
all 9991
imp 9992 89
+ 9885 450
= 127 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9993 9999
imp 10000 89
imp 9989 10001
imp 9974 10002
imp 1024 9773
all 10004
spec 10005 127 1288
spec 10003 1 10006
spec 92 223 1288
mp 9970 10007 10008
mp 9681 10009 1288
mp 9866 9966 10010
mp 9661 9851 10011
intro 10012
mp 9664 9698 10013
intro 10014
mp 9697 1288 10015
intro 10016
gen 10017
mp 9683 9690 10018
intro 10019
dne 10020
intro 10021
mp 484 1288 1288
intro 10023
intro 10024
mp 486 1288 10025
intro 10026
dne 10027
mp 484 10022 10028
intro 10029
mp 468 1288 1288
intro 10031
intro 10032
mp 486 1288 10033
intro 10034
dne 10035
mp 468 10030 10036
intro 10037
mp 487 1288 1288
intro 10039
intro 10040
mp 489 1288 10041
intro 10042
dne 10043
mp 487 10038 10044
intro 10045
mp 489 1288 2318
intro 10047
dne 10048
mp 357 10046 10049
intro 10050
mp 490 10051 1288
mp 9667 1288 10052
intro 10053
gen 10054
mp 492 1288 10055
intro 10056
dne 10057
mp 9660 1288 10058
intro 10059
gen 10060
mp 495 1288 10061
intro 10062
dne 10063
intro 10064
gen 10065
gen 10066
gen 10067
mp 559 9659 10068
intro 10069
imp 301 89
all 10071
+ 764 5
= 10073 17
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 325 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
* 193 5
spec 431 10084 1288
spec 10083 17 10085
imp 333 89
all 10087
imp 10088 89
spec 10087 1 1288
= 10073 225
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 325 10095
imp 10096 89
imp 10097 333
* 690 1
+ 10099 5
= 10100 362
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 1444 10105
imp 10106 89
imp 10107 1453
all 10108
= 294 449
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 283 10114
imp 10115 89
= 449 285
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 283 10121
imp 10122 89
imp 10116 10123
all 10124
all 10125
spec 436 112 1288
spec 10126 17 10127
spec 10109 5 10128
spec 10098 1 10129
mp 301 10130 1288
mp 292 10090 10131
intro 10132
mp 10089 1288 10133
intro 10134
gen 10135
mp 10072 10086 10136
intro 10137
dne 10138
gen 10139
gen 10140
gen 10141
mp 443 10070 10142
intro 10143
mp 283 1288 1288
intro 10145
intro 10146
mp 300 1288 10147
intro 10148
dne 10149
mp 283 1288 10150
mp 298 1288 1288
intro 10152
intro 10153
mp 300 1288 10154
intro 10155
dne 10156
spec 316 1 1288
= 225 1
+ 3930 17
= 10160 42
= 764 313
spec 66 279 1288
spec 10162 1 10163
refl 294
law 10165
subst 10161 293 284 10164 10166
= 1 10160
subst 10168 294 127 1288 10166
subst 10159 294 285 10167 10169
mp 286 10158 10170
intro 10171
mp 318 1288 10172
intro 10173
gen 10174
mp 297 10157 10175
intro 10176
dne 10177
mp 289 10151 10178
intro 10179
intro 10180
gen 10181
gen 10182
gen 10183
gen 10184
mp 437 10144 10185
intro 10186
= 264 168
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 263 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 430 10197
all 10198
= 7 168
imp 10200 89
all 10201
imp 10202 89
+ 7954 5
= 10204 0
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
ind 430
+ 58 0
= 10216 0
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 419 10221
imp 10222 89
spec 10212 0 1288
* 193 0
+ 10225 0
= 10226 0
spec 10218 0 1288
* 6 0
+ 10229 0
= 10230 1
mul0 193
law 10232
add0 10225
law 10234
subst 10231 10225 0 10233 10235
mp 10227 10228 10236
intro 10237
mp 10220 8794 10238
intro 10239
mp 10223 10224 10240
intro 10241
mp 10214 10215 10242
+ 234 5
= 10244 246
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 6212 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
mp 424 1288 1288
intro 10255
intro 10256
mp 426 1288 10257
intro 10258
dne 10259
+ 7343 5
= 10261 223
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 6303 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
= 6 246
imp 10272 89
= 1693 223
imp 10274 89
all 10275
imp 10276 89
+ 234 168
= 10278 246
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
spec 10269 6 1288
imp 7162 89
= 1699 5
imp 10288 89
all 10289
imp 10290 89
imp 10287 10291
imp 1745 10292
spec 210 6 1288
spec 10293 246 10294
mp 3141 10295 1288
mp 10273 10296 1288
mp 10277 1288 10297
+ 251 6
= 10299 168
spec 10280 1 1288
+ 231 168
= 10302 1
s 264
+ 231 17
s 10305
= 10306 193
refl 10304
law 10308
subst 10307 264 17 1288 10309
addS 251 5
law 10311
subst 10303 10304 168 10310 10312
mp 10300 10301 10313
intro 10314
mp 10282 10298 10315
intro 10316
mp 10285 10286 10317
intro 10318
mp 10271 1288 10319
intro 10320
+ 234 0
= 10322 246
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 4054 10327
imp 10328 89
spec 10269 0 1288
spec 419 112 1288
mp 4054 1288 10331
* 246 193
+ 10333 0
= 10334 168
spec 10324 193 1288
* 223 6
+ 10337 0
= 10338 1
+ 251 246
+ 231 223
= 10341 1
+ 64 1
+ 64 168
= 10343 10344
= 1 223
subst 8872 6 246 1288 9103
refl 246
law 10348
subst 10346 246 6 10347 10349
+ 58 6
refl 10351
law 10352
subst 10345 6 246 10350 10353
subst 10342 10299 168 10313 10354
mulS 246 1
law 10356
add0 10333
law 10358
subst 10339 10333 10340 10357 10359
subst 10339 10340 168 10355 10360
mp 10335 10336 10361
intro 10362
mp 10326 10332 10363
intro 10364
mp 10329 10330 10365
intro 10366
mp 10271 1288 10367
intro 10368
mp 10273 10321 10369
intro 10370
dne 10371
mp 10271 1288 10372
intro 10373
gen 10374
mp 423 10260 10375
intro 10376
dne 10377
intro 10378
mp 263 1288 1288
intro 10380
intro 10381
mp 426 1288 10382
intro 10383
dne 10384
mp 263 10379 10385
mp 10254 1288 10386
intro 10387
gen 10388
mp 429 1288 10389
intro 10390
dne 10391
intro 10392
gen 10393
mp 10199 10243 10394
gen 10395
mp 432 10187 10396
intro 10397
imp 97 419
spec 175 0 1288
spec 10399 1 10400
mp 97 10401 6194
gen 10402
mp 420 10398 10403
intro 10404
= 5 51
= 17 51
= 224 1654
imp 10408 89
all 10409
imp 10410 89
+ 1659 127
= 112 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
= 112 1
imp 1667 10420
imp 10419 10421
= 169 1616
imp 10423 89
all 10424
imp 10425 89
+ 1621 17
= 127 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
= 7 1616
imp 10435 89
all 10436
imp 10437 89
+ 1621 5
= 127 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10438 10444
imp 10445 89
imp 10446 104
imp 10434 10447
all 10448
= 362 314
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 312 10454
imp 10455 89
= 362 326
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 325 10461
imp 10462 89
imp 10463 104
imp 10456 10464
all 10465
all 10466
all 10467
spec 339 5 1288
spec 10468 1 10469
spec 337 0 10470
spec 10449 17 10471
spec 10422 51 10472
mp 398 10473 1288
mp 357 10474 1288
intro 10475
mp 398 1288 1288
intro 10477
intro 10478
mp 400 1288 10479
intro 10480
dne 10481
mp 398 10476 10482
intro 10483
mp 385 1288 1288
intro 10485
intro 10486
mp 400 1288 10487
intro 10488
dne 10489
mp 385 10484 10490
intro 10491
mp 401 1288 1288
intro 10493
intro 10494
mp 403 1288 10495
intro 10496
dne 10497
mp 401 10492 10498
intro 10499
mp 403 1288 2318
intro 10501
dne 10502
mp 357 10500 10503
intro 10504
mp 404 10505 1288
mp 10407 1288 10506
intro 10507
gen 10508
mp 406 1288 10509
intro 10510
dne 10511
mp 10406 1288 10512
intro 10513
gen 10514
mp 409 1288 10515
intro 10516
dne 10517
intro 10518
gen 10519
gen 10520
mp 414 10405 10521
intro 10522
+ 764 17
= 10524 225
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 312 10529
imp 10530 89
+ 4107 112
= 10532 362
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 3911 10537
imp 10538 89
= 7 3253
imp 10540 89
all 10541
imp 10542 89
+ 4107 5
= 10544 362
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
imp 10551 1992
imp 10539 10552
+ 4119 17
= 10554 449
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 3292 10559
imp 10560 89
= 7 3288
imp 10562 89
all 10563
imp 10564 89
+ 4119 5
= 10566 449
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 10573 104
imp 10561 10574
all 10575
= 252 501
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 250 10581
imp 10582 89
= 264 501
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 263 10588
imp 10589 89
imp 10590 104
imp 10583 10591
all 10592
all 10593
spec 276 127 1288
spec 10594 278 10595
spec 10576 5 10596
spec 10553 1 10597
+ 3258 5
= 362 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10543 10604
imp 10605 89
imp 10606 10551
+ 4141 5
= 10608 449
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 811 10613
imp 10614 89
imp 820 10615
all 10616
= 501 285
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 283 10622
imp 10623 89
= 294 501
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 283 10629
imp 10630 89
imp 10624 10631
all 10632
all 10633
spec 305 127 1288
spec 10634 112 10635
spec 10617 17 10636
spec 10607 5 10637
mp 321 10638 1288
mp 10531 10598 10639
spec 10607 1 10637
mp 333 10641 1288
mp 10097 10640 10642
intro 10643
intro 10644
gen 10645
gen 10646
gen 10647
gen 10648
gen 10649
mp 340 10523 10650
intro 10651
mp 291 1288 10147
intro 10653
dne 10654
mp 283 1288 10655
spec 10526 1 1288
= 10160 1
subst 10658 285 127 3848 10167
mp 295 10657 10659
intro 10660
mp 10528 1288 10661
intro 10662
gen 10663
mp 288 3838 10664
intro 10665
dne 10666
mp 298 10656 10667
intro 10668
intro 10669
gen 10670
gen 10671
gen 10672
gen 10673
mp 306 10652 10674
intro 10675
imp 236 89
all 10677
= 232 10305
= 4495 2922
= 127 112
imp 10680 10681
= 4725 13
= 225 5
imp 10683 10684
all 10685
spec 46 112 1288
spec 10686 17 10687
spec 10682 231 10688
+ 7822 127
= 10690 1
= 362 1
+ 7343 112
+ 7822 112
= 10693 10694
imp 632 1992
imp 121 10696
spec 214 5 1288
spec 10697 1 10698
= 386 226
imp 10700 89
all 10701
imp 10702 89
= 224 444
imp 10704 89
all 10705
imp 10706 89
+ 521 112
= 10708 362
+ 7343 127
= 10710 362
imp 10711 204
imp 10709 10712
imp 10707 10713
= 2736 1020
imp 10715 89
all 10716
imp 10717 89
+ 1301 127
= 10719 449
* 444 1
+ 10721 225
= 10722 449
imp 10723 204
imp 10720 10724
imp 10718 10725
all 10726
= 2931 1083
imp 10728 89
all 10729
imp 10730 89
+ 2932 225
= 10732 501
* 1020 1
+ 10734 17
= 10735 501
imp 10736 204
imp 10733 10737
imp 10731 10738
all 10739
all 10740
= 224 1162
imp 10742 89
all 10743
imp 10744 89
+ 9397 112
= 10746 939
* 1083 1
+ 10748 17
= 10749 939
imp 10750 204
imp 10747 10751
imp 10745 10752
all 10753
all 10754
all 10755
= 232 1167
= 235 1167
imp 10758 204
imp 10757 10759
imp 230 10760
all 10761
all 10762
all 10763
all 10764
spec 244 225 1288
spec 10765 127 10766
spec 10756 17 10767
spec 10741 112 10768
spec 10727 1 10769
spec 10714 5 10770
mp 10703 10771 1288
mp 236 10772 1288
mp 233 10773 1288
mp 108 10699 10774
= 2736 444
imp 10776 89
all 10777
imp 10778 89
= 10690 362
= 10693 362
imp 10781 632
imp 10780 10782
imp 10779 10783
= 2931 1020
imp 10785 89
all 10786
imp 10787 89
+ 1301 225
= 10789 449
+ 10721 127
= 10791 449
imp 10792 204
imp 10790 10793
imp 10788 10794
all 10795
= 2065 1083
imp 10797 89
all 10798
imp 10799 89
+ 2932 362
= 10801 501
imp 10802 10737
imp 10800 10803
all 10804
all 10805
spec 10756 112 10767
spec 10806 17 10807
spec 10796 5 10808
spec 10784 1 10809
mp 230 10810 1288
mp 233 10811 1288
mp 236 10812 1288
mp 204 10775 10813
subst 2030 5 1 10814 2032
subst 6443 1 5 10815 6445
refl 10305
law 10817
subst 10695 5 1 10816 10818
= 1 10708
refl 235
law 10821
subst 10820 235 225 1288 10822
subst 10692 235 10305 10819 10823
subst 10691 225 10305 10824 1288
mp 10679 10689 10825
mp 9487 1288 10826
intro 10827
gen 10828
mp 10678 1288 10829
intro 10830
dne 10831
mp 37 1288 10832
intro 10833
gen 10834
mp 255 1288 10835
intro 10836
dne 10837
intro 10838
mp 268 1288 1288
intro 10840
intro 10841
mp 270 1288 10842
intro 10843
dne 10844
mp 268 10839 10845
intro 10846
mp 270 1288 10382
intro 10848
dne 10849
mp 263 10847 10850
intro 10851
mp 271 10852 1288
intro 10853
mp 256 1288 1288
intro 10855
intro 10856
mp 258 1288 10857
intro 10858
dne 10859
mp 256 10854 10860
intro 10861
mp 250 1288 1288
intro 10863
intro 10864
mp 258 1288 10865
intro 10866
dne 10867
mp 250 10862 10868
intro 10869
mp 259 10870 1288
intro 10871
intro 10872
gen 10873
gen 10874
gen 10875
gen 10876
mp 277 10676 10877
intro 10878
s 10690
+ 10880 1
= 10881 10690
imp 10882 89
all 10883
imp 10884 89
spec 181 232 1288
+ 10708 1
= 10887 10690
imp 10888 89
all 10889
imp 10890 89
= 10881 10708
imp 10892 89
all 10893
imp 10894 89
+ 9975 225
s 10896
+ 10897 1
* 444 17
+ 10899 127
= 10898 10900
imp 10901 89
all 10902
imp 10903 89
+ 10900 1
= 10905 5
imp 10906 89
all 10907
imp 10908 89
= 10898 5
imp 10910 89
all 10911
imp 10912 89
imp 10909 10913
imp 10904 10914
* 1020 127
+ 10916 362
s 10917
+ 10918 1
= 10919 17
imp 10920 89
all 10921
imp 10922 89
= 10919 5
imp 10924 89
all 10925
imp 10926 89
imp 108 10927
imp 10923 10928
all 10929
s 232
spec 125 10931 1288
spec 10930 235 10932
spec 10915 232 10933
+ 7822 226
+ 10935 1
= 10936 10708
imp 10937 89
all 10938
imp 10939 89
= 10881 10935
imp 10941 89
all 10942
imp 10943 89
+ 9975 444
= 10898 10945
imp 10946 89
all 10947
imp 10948 89
+ 10945 1
= 10950 5
imp 10951 89
all 10952
imp 10953 89
imp 10954 10913
imp 10949 10955
spec 10930 10341 10932
spec 10956 235 10957
+ 7822 223
+ 10959 1
= 10960 10935
imp 10961 89
all 10962
imp 10963 89
= 10881 10959
imp 10965 89
all 10966
imp 10967 89
+ 9975 226
= 10898 10969
imp 10970 89
all 10971
imp 10972 89
+ 10969 1
= 10974 5
imp 10975 89
all 10976
imp 10977 89
imp 10978 10913
imp 10973 10979
+ 231 246
spec 10930 10981 10932
spec 10980 10341 10982
= 10931 10981
= 10880 1
imp 10985 10913
spec 110 10931 1288
spec 10986 10981 10987
= 1 10959
addS 231 112
law 10990
refl 10981
law 10992
subst 10989 10981 10931 10991 10993
mp 10984 10988 10994
mp 10968 10983 10995
+ 7822 1
= 10997 7822
imp 10998 89
all 10999
imp 11000 89
+ 9975 1
= 11002 9975
imp 11003 89
all 11004
imp 11005 89
= 2736 5
imp 11007 89
all 11008
imp 11009 89
+ 9975 5
= 10974 11011
imp 11012 89
all 11013
imp 11014 89
imp 11010 11015
imp 11006 11016
+ 10916 1
= 11018 10916
imp 11019 89
all 11020
imp 11021 89
+ 10916 17
+ 11023 1
+ 10916 5
= 11024 11025
imp 11026 89
all 11027
imp 11028 89
imp 108 11029
imp 11022 11030
all 11031
+ 2179 1
= 11033 112
imp 11034 89
all 11035
imp 11036 89
+ 2179 17
+ 11038 1
= 11039 135
imp 11040 89
all 11041
imp 11042 89
imp 108 11043
imp 11037 11044
all 11045
all 11046
spec 144 231 1288
spec 11047 231 11048
spec 11032 246 11049
spec 11017 223 11050
spec 92 231 1288
mp 11001 11051 11052
mp 230 11053 1288
mp 10964 10996 11054
mp 10944 10958 11055
+ 521 1
= 11057 10708
imp 11058 89
all 11059
imp 11060 89
= 10936 521
imp 11062 89
all 11063
imp 11064 89
= 10950 10899
imp 11066 89
all 11067
imp 11068 89
+ 10899 1
= 11070 5
imp 11071 89
all 11072
imp 11073 89
imp 11074 10954
imp 11069 11075
+ 10916 1020
+ 11077 1
= 11078 17
imp 11079 89
all 11080
imp 11081 89
= 11078 5
imp 11083 89
all 11084
imp 11085 89
imp 108 11086
imp 11082 11087
all 11088
spec 125 10341 1288
spec 11089 234 11090
spec 11076 235 11091
* 226 168
+ 11093 1
= 11094 521
imp 11095 89
all 11096
imp 11097 89
= 10936 11093
imp 11099 89
all 11100
imp 11101 89
* 444 246
= 10950 11103
imp 11104 89
all 11105
imp 11106 89
+ 11103 1
= 11108 5
imp 11109 89
all 11110
imp 11111 89
imp 11112 10954
imp 11107 11113
spec 11089 10337 11090
spec 11114 234 11115
= 10341 10337
= 10935 1
imp 11118 10954
spec 110 10341 1288
spec 11119 10337 11120
= 1 11093
mulS 223 5
law 11123
refl 10337
law 11125
subst 11122 10337 10341 11124 11126
mp 11117 11121 11127
mp 11102 11116 11128
= 11108 1301
imp 11130 89
all 11131
imp 11132 89
imp 1745 11133
imp 9974 11134
= 2065 1020
imp 11136 89
all 11137
imp 11138 89
* 1020 17
+ 11140 1
= 11141 2932
imp 11142 89
all 11143
imp 11144 89
imp 108 11145
imp 11139 11146
all 11147
= 2078 112
imp 11149 89
all 11150
imp 11151 89
* 1083 17
+ 11153 1
= 11154 148
imp 11155 89
all 11156
imp 11157 89
imp 108 11158
imp 11152 11159
all 11160
all 11161
spec 157 223 1288
spec 11162 223 11163
spec 11148 6 11164
spec 11135 1 11165
mp 9970 11166 10008
mp 186 11167 1288
mp 11098 11129 11168
mp 11065 11092 11169
= 235 235
spec 11059 17 1288
mp 11171 11172 10822
intro 11173
mp 11061 11170 11174
mp 10940 11056 11175
mp 10895 10934 11176
= 235 232
= 10708 1
imp 11179 10909
spec 110 235 1288
spec 11180 232 11181
= 1 10690
refl 232
law 11184
subst 11183 232 225 1288 11185
subst 11179 225 232 11186 1288
mp 11178 11182 11187
mp 10891 11177 11188
mp 10885 10886 11189
intro 11190
imp 204 89
spec 221 1 1288
spec 220 5 11193
mp 11192 11194 1288
mp 186 11191 11195
intro 11196
dne 11197
intro 11198
intro 11199
intro 11200
gen 11201
gen 11202
gen 11203
gen 11204
gen 11205
gen 11206
mp 245 10879 11207
intro 11208
imp 6443 89
spec 209 5 6425
imp 640 632
spec 206 5 1288
spec 11212 1 11213
mp 200 11214 1288
mp 204 11211 11215
spec 9002 1 9003
subst 6443 1 5 1288 6445
mp 104 11217 11218
mp 108 1288 11219
intro 11220
mp 11210 11216 11221
intro 11222
gen 11223
gen 11224
mp 222 11209 11225
intro 11226
spec 3196 1 3197
spec 6188 5 11228
spec 1995 1 1996
mp 108 11230 1288
mp 187 11231 1288
mp 186 11229 11232
mp 204 11233 1288
mp 3178 3179 11234
intro 11235
dne 11236
intro 11237
intro 11238
gen 11239
gen 11240
mp 215 11227 11241
intro 11242
mp 192 8732 1288
= 224 112
imp 11245 89
all 11246
imp 11247 89
spec 11246 1 1288
+ 223 5
= 11250 1
= 1 133
refl 135
law 11253
subst 11252 135 17 1288 11254
subst 4360 17 135 11255 4367
= 11250 128
+ 51 2922
+ 112 193
+ 127 6
= 1 11260
= 11260 1
+ 112 415
+ 127 4711
= 11264 1
+ 51 113
+ 51 2723
= 11267 415
spec 4949 1 4950
refl 11266
law 11270
subst 11268 113 2922 11269 11271
+ 127 415
+ 51 128
= 11273 11274
spec 4961 51 4962
spec 11275 1 11276
subst 11265 11266 11258 11272 11277
= 11260 128
refl 11259
law 11280
subst 11279 193 415 7214 11281
subst 11262 11263 11258 11278 11282
subst 11261 11259 11258 11283 11281
+ 5351 1
+ 4692 5
= 11286 1
+ 4692 1
= 11288 11274
spec 6598 112 6599
spec 11289 1 11290
subst 11287 11266 11258 11272 11291
= 11250 13
refl 386
law 11294
subst 11293 246 5351 5577 11295
subst 11251 11285 11258 11292 11296
subst 11251 11258 11259 11284 11297
subst 11257 193 5 7971 11298
subst 11251 135 17 11256 11299
mp 6183 11249 11300
intro 11301
mp 11248 1288 11302
intro 11303
gen 11304
mp 196 11244 11305
intro 11306
dne 11307
mp 6186 1288 11308
intro 11309
= 112 113
= 1 5563
refl 7170
law 11313
subst 11312 7170 17 7587 11314
subst 11311 0 1 8739 11315
subst 10420 25 5 1288 11316
mp 37 1288 11317
intro 11318
dne 11319
mp 6186 1288 11320
intro 11321
mp 192 11310 11322
intro 11323
dne 11324
mp 6186 1288 11325
intro 11326
gen 11327
mp 107 1288 11328
intro 11329
dne 11330
intro 11331
intro 11332
gen 11333
gen 11334
mp 211 11243 11335
intro 11336
imp 186 89
= 8 168
imp 11339 89
all 11340
imp 11341 89
imp 11338 11342
all 11343
imp 206 11344
all 11345
imp 97 89
imp 11347 8767
all 11348
ind 206
mp 97 1288 6194
intro 11351
dne 11352
intro 11353
gen 11354
mp 11349 11350 11355
= 25 246
imp 11357 89
all 11358
imp 11359 89
spec 175 1 1288
spec 174 17 11361
imp 8829 677
spec 11363 1 1288
= 224 6
imp 11365 89
all 11366
imp 11367 89
imp 853 11368
spec 175 17 1288
spec 11369 1 11370
mp 121 11371 1288
subst 3193 193 5 7971 11372
mp 6186 1288 11373
intro 11374
mp 640 11364 11375
mp 632 11362 11376
subst 8825 193 5 7971 11377
mp 11360 1288 11378
intro 11379
gen 11380
mp 196 11244 11381
intro 11382
dne 11383
mp 11342 1288 11384
intro 11385
spec 97 6 1288
subst 8750 0 1 8739 11387
mp 11342 1288 11388
intro 11389
mp 192 11386 11390
intro 11391
dne 11392
intro 11393
gen 11394
intro 11395
gen 11396
mp 11346 11356 11397
mp 207 11337 11398
intro 11399
= 193 0
imp 11401 89
= 6 193
imp 11403 89
all 11404
imp 11405 89
imp 11402 11406
imp 198 11407
all 11408
= 0 0
imp 11410 89
= 0 193
imp 11412 89
all 11413
imp 11414 89
imp 11411 11415
ind 198
refl 0
law 11418
mp 11410 1288 11419
intro 11420
dne 11421
intro 11422
mp 11416 11417 11423
= 193 193
spec 11404 1 1288
refl 193
law 11427
mp 11425 11426 11428
intro 11429
intro 11430
intro 11431
gen 11432
mp 11409 11424 11433
mp 199 11400 11434
intro 11435
mp 186 11229 1288
spec 110 1 1288
spec 109 5 11438
subst 2030 5 1 1288 2032
mp 6443 11439 11440
mp 204 11437 11441
mp 3178 3179 11442
intro 11443
intro 11444
gen 11445
gen 11446
mp 190 11436 11447
intro 11448
nz 1
law 11450
+ 5 193
= 11452 7168
+ 1 6
= 11454 7200
= 6 0
imp 11455 11456
+ 1 168
= 11458 13
= 168 5
imp 11459 11460
all 11461
spec 46 193 1288
spec 11462 0 11463
spec 11457 5 11464
+ 17 6
= 11466 1
= 1 7170
refl 7168
law 11469
subst 11468 7168 5 7174 11470
subst 7146 5 7168 11471 1288
+ 17 4711
= 11473 1
+ 17 415
= 11475 7156
spec 4803 51 4804
spec 11476 1 11477
subst 11474 6042 7143 7154 11478
= 11466 25
refl 11452
law 11481
subst 11480 193 415 7214 11482
subst 11467 6041 7143 11479 11483
subst 11467 7143 7 7189 11484
subst 11467 7 7168 11472 11485
mp 11453 11465 11486
mp 11401 11451 11487
mp 89 1288 11488
intro 11489
gen 11490
mp 179 1288 11491
intro 11492
dne 11493
intro 11494
gen 11495
mp 182 11449 11496
intro 11497
spec 9113 1 1288
+ 246 5
= 11500 193
= 1 135
refl 25
law 11503
subst 11502 25 5 1288 11504
subst 2030 5 25 11505 2032
= 11500 1
+ 51 42
s 25
s 135
= 1 11510
= 11510 1
+ 42 51
+ 5 112
+ 11514 51
= 11515 1
+ 1 7147
spec 6043 17 6045
+ 1 7165
+ 5 5559
= 11520 8
refl 11519
law 11522
subst 11521 7165 7147 7582 11523
+ 11514 1
= 11525 4801
spec 22 17 4491
spec 11526 51 11527
subst 11516 11519 11517 11524 11528
subst 11516 11517 11508 11518 11529
s 42
= 1 11515
+ 42 0
s 11533
+ 11514 0
s 11535
= 11536 193
add0 42
law 11538
refl 11534
law 11540
subst 11537 11533 42 11539 11541
addS 42 0
law 11543
subst 11516 11534 11531 11542 11544
refl 11513
law 11546
subst 11532 11513 11531 11545 11547
= 11510 193
spec 2923 1 2924
refl 11509
law 11551
subst 11549 25 42 11550 11552
subst 11512 11531 11513 11548 11553
subst 11512 11513 11508 11530 11554
subst 11511 11509 11508 11555 11552
+ 5351 5
= 11557 1
+ 51 135
= 11559 415
refl 7156
law 11561
subst 11560 25 42 11550 11562
= 11285 11266
spec 6598 17 6599
spec 11564 1 11565
subst 11558 7156 11508 11563 11566
= 11500 13
refl 169
law 11569
subst 11568 168 7147 7597 11570
subst 11507 7155 11508 11567 11571
subst 11507 11508 11509 11556 11572
subst 11501 25 5 11506 11573
mp 170 11499 11574
intro 11575
mp 9115 1288 11576
intro 11577
gen 11578
mp 107 1288 11579
intro 11580
dne 11581
intro 11582
gen 11583
gen 11584
mp 176 11498 11585
intro 11586
spec 130 1 1288
+ 113 5
= 11589 18
= 5275 113
= 2723 112
imp 11591 11592
= 2584 8
= 2583 5
imp 11594 11595
all 11596
spec 40 113 1288
spec 11597 17 11598
spec 11593 5 11599
+ 2723 17
= 11601 1
+ 1 11514
+ 133 5
= 1 11604
= 11604 1
+ 17 127
+ 11607 5
= 11608 1
+ 5 2922
spec 32 112 4819
+ 17 2723
= 11612 25
refl 4801
law 11614
subst 11613 113 2922 11269 11615
+ 11607 1
+ 17 128
= 11617 11618
spec 4448 112 4449
spec 11619 1 11620
subst 11609 4801 11610 11616 11621
subst 11609 11610 11603 11611 11622
= 11604 13
spec 4949 5 4950
refl 159
law 11626
subst 11624 135 11514 11625 11627
subst 11606 11525 11603 11623 11628
subst 11605 159 11603 11629 11627
+ 2922 5
+ 5 127
+ 11632 17
= 11633 1
+ 1 135
+ 5 133
= 11636 8
refl 11635
law 11638
subst 11637 135 11514 11625 11639
+ 11632 1
= 11641 4970
spec 22 112 4491
spec 11642 5 11643
subst 11634 11635 11603 11640 11644
= 11601 42
refl 11589
law 11647
subst 11646 113 2922 11269 11648
subst 11602 11631 11603 11645 11649
subst 11602 11603 159 11630 11650
subst 11602 159 18 1288 11651
mp 11590 11600 11652
mp 114 11588 11653
intro 11654
mp 132 1288 11655
intro 11656
gen 11657
mp 162 1288 11658
intro 11659
dne 11660
intro 11661
gen 11662
gen 11663
gen 11664
mp 167 11587 11665
intro 11666
* 225 112
+ 11668 1
= 11669 146
imp 11670 89
all 11671
imp 11672 89
* 362 127
+ 11674 1
= 11675 11668
imp 11676 89
all 11677
imp 11678 89
+ 1161 5056
+ 11668 11680
= 11681 146
spec 11677 11680 1288
+ 1479 64
+ 11674 11684
= 11685 548
= 1 4329
refl 769
law 11688
subst 11687 769 127 1288 11689
subst 3845 127 769 11690 3847
* 4329 5
+ 1479 11692
+ 11674 11693
* 4329 1
= 11694 11695
= 1 2723
refl 113
law 11698
subst 11697 113 17 1288 11699
subst 4360 17 113 11700 4367
= 11694 1
+ 1161 989
+ 4373 11703
+ 64 11704
* 769 113
* 4329 2723
= 1 11707
= 11707 1
+ 5 225
* 11710 2922
+ 17 362
* 11712 11632
= 11713 1
+ 64 1161
+ 4373 989
+ 11715 11716
+ 5208 1479
+ 363 1028
+ 11718 11719
= 11720 1
+ 1161 11716
+ 64 11722
+ 1479 11719
+ 5208 11724
= 11725 5226
+ 1479 4418
+ 363 6583
= 11727 11728
spec 7641 4373 7642
spec 11729 989 11730
refl 11723
law 11732
subst 11726 11722 11704 11731 11733
+ 11718 1
+ 5208 6583
= 11735 11736
spec 5342 1161 5343
spec 11737 11716 11738
subst 11721 11723 11705 11734 11739
* 5 2922
* 225 2922
+ 11741 11742
* 17 11632
* 362 11632
+ 11744 11745
= 11746 1
+ 11715 11742
+ 11718 11745
= 11749 11735
= 11745 1
+ 4708 11668
+ 5029 11674
= 11753 1
+ 4373 11668
+ 363 11674
= 11756 4418
spec 5036 112 5037
refl 11755
law 11759
subst 11757 11668 989 11758 11760
+ 1 11674
= 11753 11762
refl 11752
law 11764
subst 11763 4708 4373 5038 11765
subst 11754 11755 11716 11761 11766
* 362 8
+ 5029 5035
= 11768 11769
* 449 8
* 449 5
+ 11772 7785
= 11771 11773
all 11774
spec 74 225 1288
spec 11775 1 11776
spec 11770 112 11777
subst 11751 11752 11716 11767 11778
refl 11748
law 11780
subst 11750 11742 11716 11779 11781
+ 1 11745
= 11746 11783
= 11744 1
+ 59 1161
+ 69 1479
= 11787 7461
refl 11786
law 11789
subst 11788 59 64 6643 11790
spec 4560 1 4561
spec 72 112 11792
subst 11785 11786 11715 11791 11793
refl 11743
law 11795
subst 11784 11741 11715 11794 11796
subst 11747 11748 11717 11782 11797
* 11712 1
+ 70 5035
= 11799 11800
* 135 1
+ 606 59
= 11802 11803
all 11804
spec 80 5 1288
spec 11805 225 11806
spec 11801 2922 11807
subst 11714 11743 11717 11798 11808
subst 11714 11717 11705 11740 11809
* 11710 113
* 11712 2723
= 11812 11799
refl 11811
law 11814
subst 11813 113 2922 11269 11815
* 1 2723
= 11707 11817
spec 4654 5 4655
refl 11706
law 11820
subst 11818 769 11710 11819 11821
subst 11709 11811 11711 11816 11822
subst 11709 11711 11705 11810 11823
subst 11708 11706 11705 11824 11821
+ 4373 1161
+ 64 11826
+ 989 11827
+ 363 1479
+ 5208 11829
+ 1028 11830
= 11831 1
+ 989 11826
+ 64 11833
+ 1028 11829
+ 5208 11835
= 11836 5226
= 11835 1
+ 989 1161
+ 4373 11839
+ 1028 1479
+ 363 11841
= 11842 4418
+ 1028 1
+ 1 1028
= 11844 11845
spec 15 989 1288
spec 11846 1161 11847
refl 11840
law 11849
subst 11843 11839 11703 11848 11850
+ 1028 4418
+ 363 11844
= 11852 11853
+ 1414 8
+ 1414 1
+ 5 11856
= 11855 11857
all 11858
spec 34 989 1288
spec 11859 4373 11860
spec 11854 1161 11861
subst 11838 11840 11704 11851 11862
refl 11834
law 11864
subst 11837 11833 11704 11863 11865
+ 1028 5226
+ 5208 11844
= 11867 11868
spec 11859 64 11860
spec 11869 11826 11870
subst 11832 11834 11705 11866 11871
* 769 1
+ 1161 11873
+ 989 11874
+ 1028 11693
= 11876 11844
= 11693 1
+ 64 4373
+ 1161 11879
+ 5208 363
+ 1479 11881
= 11882 1
+ 1161 4373
+ 64 11884
+ 1479 363
+ 5208 11886
= 11887 5226
spec 7462 4373 7463
refl 11885
law 11890
subst 11888 11884 11826 11889 11891
+ 1479 5226
= 11893 11736
spec 7641 64 7642
spec 11894 4373 11895
subst 11883 11885 11827 11892 11896
= 11693 6583
= 11692 1
* 11710 1
* 11712 5
= 11901 1
+ 59 4708
+ 69 5029
= 11904 1
+ 64 4708
+ 5208 5029
= 11907 5226
refl 11906
law 11909
subst 11908 4708 4373 5038 11910
= 11904 5042
refl 11903
law 11913
subst 11912 59 64 6643 11914
subst 11905 11906 11879 11911 11915
spec 11801 1 11807
subst 11902 11903 11879 11916 11917
= 11692 64
refl 11873
law 11920
subst 11919 769 11710 11819 11921
subst 11899 11900 11879 11918 11922
refl 11874
law 11924
subst 11898 11873 11879 11923 11925
subst 11878 11880 11827 11897 11926
refl 11875
law 11928
subst 11877 11874 11827 11927 11929
+ 1 11693
= 11694 11931
+ 11668 11874
refl 11933
law 11934
subst 11932 11668 989 11758 11935
subst 11702 11875 11828 11930 11936
subst 11702 11828 11705 11872 11937
subst 11702 11705 11706 11825 11938
subst 11696 113 17 11701 11939
subst 11686 769 127 11691 11940
mp 11682 11683 11941
intro 11942
mp 11679 1288 11943
intro 11944
gen 11945
mp 116 1288 11946
intro 11947
dne 11948
mp 11673 1288 11949
intro 11950
gen 11951
mp 131 1288 11952
intro 11953
dne 11954
intro 11955
intro 11956
gen 11957
gen 11958
gen 11959
gen 11960
mp 158 11667 11961
intro 11962
+ 225 112
+ 11964 1
= 11965 133
imp 11966 89
all 11967
imp 11968 89
+ 362 127
+ 11970 1
= 11971 11964
imp 11972 89
all 11973
imp 11974 89
+ 11964 8
= 11976 133
spec 11973 8 1288
+ 11970 18
= 11979 2922
+ 4329 1
= 11979 11981
= 11979 1
+ 112 225
+ 5 11984
+ 1 11985
+ 769 113
+ 4329 2723
= 1 11988
= 11988 1
+ 11710 2922
+ 11712 11632
= 11992 1
+ 1 11984
+ 5 11994
spec 32 11984 4819
+ 225 2922
+ 5 11997
+ 362 11632
+ 17 11999
= 12000 25
= 11999 1
+ 1 11964
+ 5 11970
= 12004 8
spec 4654 112 4655
refl 12003
law 12007
subst 12005 11964 11984 12006 12008
+ 362 8
+ 5 2645
= 12010 12011
+ 449 8
+ 5 2660
= 12013 12014
all 12015
spec 34 225 1288
spec 12016 1 12017
spec 12012 112 12018
subst 12002 12003 11994 12009 12019
refl 11998
law 12021
subst 12001 11997 11994 12020 12022
+ 11712 1
+ 17 2645
= 12024 12025
spec 4448 225 4449
spec 12026 2922 12027
subst 11993 11998 11995 12023 12028
subst 11993 11995 11986 11996 12029
+ 11710 113
+ 11712 2723
= 12032 12024
refl 12031
law 12034
subst 12033 113 2922 11269 12035
+ 1 2723
= 11988 12037
refl 11987
law 12039
subst 12038 769 11710 11819 12040
subst 11990 12031 11991 12036 12041
subst 11990 11991 11986 12030 12042
subst 11989 11987 11986 12043 12040
+ 11984 13
+ 127 362
+ 12046 4501
= 12047 1
+ 1 11710
+ 112 12049
+ 5 11712
+ 127 12051
= 12052 1
+ 112 11710
+ 1 12054
+ 127 11712
+ 5 12056
= 12057 8
+ 127 25
= 12059 11618
spec 4961 5 4962
spec 12060 225 12061
refl 12055
law 12063
subst 12058 12054 11985 12062 12064
spec 4971 11710 4972
subst 12053 12055 11986 12065 12066
+ 225 13
+ 112 12068
+ 362 4501
+ 127 12070
= 12071 128
= 12070 1
+ 1 769
+ 5 4329
= 12075 8
refl 12074
law 12077
subst 12076 769 11710 11819 12078
spec 12012 5 12018
subst 12073 12074 12049 12079 12080
refl 12069
law 12082
subst 12072 12068 12049 12081 12083
+ 12046 1
+ 127 2645
= 12085 12086
+ 769 1
= 12088 4958
all 12089
spec 23 112 1288
spec 12090 225 12091
spec 12087 13 12092
subst 12048 12069 12050 12084 12093
subst 12048 12050 11986 12067 12094
+ 11984 8
+ 12046 18
= 12097 12085
refl 12096
law 12099
subst 12098 8 13 4761 12100
+ 1 18
= 11979 12102
refl 11976
law 12104
subst 12103 11964 11984 12006 12105
subst 11983 12096 12045 12101 12106
subst 11983 12045 11986 12095 12107
subst 11983 11986 11987 12044 12108
subst 11982 113 17 11701 12109
subst 11980 769 127 11691 12110
mp 11977 11978 12111
intro 12112
mp 11975 1288 12113
intro 12114
gen 12115
mp 116 1288 12116
intro 12117
dne 12118
mp 11969 1288 12119
intro 12120
gen 12121
mp 131 1288 12122
intro 12123
dne 12124
intro 12125
intro 12126
gen 12127
gen 12128
gen 12129
gen 12130
mp 145 11963 12131
intro 12132
= 4969 17
spec 9025 8 1288
+ 225 18
= 12136 1
= 12136 13
= 1 2583
subst 12139 2723 112 1288 2730
refl 112
law 12141
subst 6381 112 2723 12140 12142
+ 1 11632
+ 2583 5
= 1 12145
= 12145 1
+ 2919 5
= 12148 1
+ 5 4495
spec 32 127 4819
+ 17 769
= 12152 25
spec 4726 1 4727
refl 4970
law 12155
subst 12153 128 4495 12154 12156
+ 2919 1
+ 17 2633
= 12158 12159
spec 4448 127 4449
spec 12160 1 12161
subst 12149 4970 12150 12157 12162
subst 12149 12150 12144 12151 12163
= 12145 13
spec 4726 5 4727
refl 5275
law 12167
subst 12165 2723 11632 12166 12168
subst 12147 11641 12144 12164 12169
subst 12146 5275 12144 12170 12168
+ 127 13
+ 225 4501
= 12173 1
+ 5 2583
= 12175 8
refl 12037
law 12177
subst 12176 2723 11632 12166 12178
all 12012
spec 34 127 1288
spec 12180 1 12181
spec 4960 5 12182
subst 12174 12037 12144 12179 12183
= 12136 2633
refl 4969
law 12186
subst 12185 8 13 4761 12187
subst 12137 12172 12144 12184 12188
subst 12137 12144 5275 12171 12189
subst 12138 2723 112 12143 12190
subst 12137 113 17 11701 12191
mp 12134 12135 12192
intro 12193
mp 9027 1288 12194
intro 12195
gen 12196
mp 116 1288 12197
intro 12198
dne 12199
mp 3993 1288 12200
intro 12201
gen 12202
mp 116 1288 12203
intro 12204
dne 12205
intro 12206
intro 12207
gen 12208
gen 12209
gen 12210
mp 126 12133 12211
intro 12212
= 7168 1
spec 106 0 1288
= 7170 1
subst 12216 5 1 1288 7174
mp 12214 12215 12217
intro 12218
intro 12219
gen 12220
gen 12221
mp 111 12213 12222
intro 12223
= 7195 193
spec 100 51 1288
= 1 6
subst 12227 193 415 7214 11428
subst 7199 415 193 12228 7197
mp 12225 12226 12229
intro 12230
gen 12231
mp 103 12224 12232
intro 12233
spec 95 1 1288
spec 3 1 1288
mp 3 12235 12236
intro 12237
gen 12238
mp 98 12234 12239
intro 12240
= 7200 1
spec 90 0 1288
mp 12242 12243 7204
intro 12244
gen 12245
mp 93 12241 12246
intro 12247
* 69 193
* 5 193
* 17 12250
= 12249 12251
imp 84 12252
all 12253
* 59 0
* 1 0
* 5 12256
= 12255 12257
ind 84
* 69 0
= 12260 1
* 5 0
* 17 0
= 12263 70
= 1 12262
mul0 1
law 12266
refl 12256
law 12268
subst 12265 12256 0 12267 12269
refl 12262
law 12271
subst 12264 0 12256 12270 12272
= 1 12263
mul0 5
law 12275
subst 12274 12262 0 12276 12272
subst 8733 12262 12257 12273 12277
mul0 59
law 12279
subst 12261 0 12257 12278 12280
mp 12258 12259 12281
* 662 6
= 12283 1
+ 82 69
* 662 5
+ 12286 662
= 12287 1
+ 83 69
+ 7893 662
= 12290 1
+ 59 5
* 17 12292
+ 69 17
* 112 12294
= 12295 606
* 17 6
= 1 12297
mulS 5 1
law 12299
refl 12250
law 12301
subst 12298 12250 12292 12300 12302
refl 12293
law 12304
subst 12296 12292 12250 12303 12305
= 1 12295
+ 69 1
* 112 12308
+ 7893 606
= 12309 12310
spec 5410 59 5411
spec 12311 5 12312
subst 12307 12293 12289 12313 12305
subst 12291 12293 12251 12306 12314
= 12287 6948
refl 12285
law 12317
subst 12316 82 83 1288 12318
subst 12288 12289 12251 12315 12319
mulS 69 1
law 12321
subst 12284 12285 12251 12320 12322
intro 12323
gen 12324
mp 12254 12282 12325
gen 12326
gen 12327
mp 87 12248 12328
intro 12329
+ 112 17
* 12331 5
= 12332 1
* 1 18
* 5 12331
= 12335 1
+ 6551 64
+ 1161 5208
= 12338 1
+ 70 64
+ 148 5208
+ 148 1
= 12341 12342
spec 66 1 1288
spec 65 5 12344
refl 12340
law 12346
subst 12343 64 59 12345 12347
+ 1 5208
= 12338 12349
spec 65 17 12344
refl 12337
law 12352
subst 12350 6551 70 12351 12353
subst 12339 12340 77 12348 12354
* 5 113
+ 1161 59
= 12356 12357
spec 73 17 4597
spec 12358 5 12359
subst 12336 12337 77 12355 12360
* 12331 1
* 1 12331
= 12362 12363
spec 66 18 1288
spec 12364 1 12365
subst 12333 12334 77 12361 12366
gen 12367
gen 12368
gen 12369
mp 81 12330 12370
intro 12371
* 17 11452
* 17 193
+ 69 12374
= 12373 12375
imp 72 12376
all 12377
* 5 7200
+ 59 12262
= 12379 12380
ind 72
* 17 7168
= 12383 1
= 69 1
+ 59 0
+ 69 0
= 12387 12308
refl 12386
law 12389
subst 12388 0 12262 12277 12390
= 1 12387
add0 59
law 12393
subst 12392 12386 59 12394 12390
subst 12385 12386 12380 12391 12395
= 12383 70
refl 12379
law 12398
subst 12397 7200 1 7204 12399
subst 12384 59 12380 12396 12400
mp 12381 12382 12401
* 112 11466
= 12403 1
* 17 9
s 18
* 112 12406
= 12407 1
+ 68 17
* 112 18
+ 12410 112
= 12411 1
+ 71 17
+ 662 148
+ 12414 112
= 12415 1
+ 70 17
+ 69 12417
+ 148 112
+ 662 12419
+ 662 1
= 12420 12421
* 112 6
= 1 12423
mulS 17 1
law 12425
refl 12374
law 12427
subst 12424 12374 12417 12426 12428
refl 12418
law 12430
subst 12422 12417 12374 12429 12431
+ 12414 1
+ 662 12342
= 12433 12434
+ 5180 5
+ 12436 1
+ 5180 8
= 12437 12438
all 12439
spec 23 69 1288
spec 12440 70 12441
spec 12435 17 12442
subst 12416 12418 12375 12432 12443
= 12411 2922
refl 12409
law 12446
subst 12445 68 71 1288 12447
subst 12412 12413 12375 12444 12448
mulS 17 8
law 12450
subst 12408 12409 12375 12449 12451
= 12403 606
addS 5 1
law 12454
refl 12373
law 12456
subst 12453 11452 9 12455 12457
subst 12404 12405 12375 12452 12458
intro 12459
gen 12460
mp 12378 12402 12461
gen 12462
gen 12463
mp 75 12372 12464
intro 12465
= 12250 10084
imp 65 12467
all 12468
= 12256 48
ind 65
= 12262 1
* 0 5
= 1 12473
spec 49 1 1288
refl 48
law 12476
subst 12474 48 0 12475 12477
subst 12472 0 48 12478 12267
mp 12470 12471 12479
= 12297 1
= 12294 1
+ 64 5
* 6 17
= 1 12484
spec 62 1 1288
spec 61 5 12486
refl 10084
law 12488
subst 12485 10084 12483 12487 12489
= 12294 42
refl 12292
law 12492
subst 12491 59 64 1288 12493
subst 12482 12483 10084 12490 12494
subst 12481 12292 10084 12495 12300
intro 12496
gen 12497
mp 12469 12480 12498
gen 12499
mp 67 12466 12500
intro 12501
* 6 193
+ 12250 193
= 12503 12504
imp 61 12505
all 12506
+ 12256 0
= 10225 12508
ind 61
= 10229 1
+ 12262 0
= 1 12512
add0 12256
law 12514
refl 12508
law 12516
subst 12513 12508 12256 12515 12517
subst 8733 12256 12508 12518 12270
subst 12511 0 12508 12519 10233
mp 12509 12510 12520
* 168 6
= 12522 1
+ 7426 168
= 12524 1
+ 60 6
+ 69 5
+ 12527 168
= 12528 1
+ 60 5
s 12530
+ 12527 17
s 12532
= 12533 1
+ 12292 1
s 12535
+ 12294 5
s 12537
= 12538 1
+ 12292 193
+ 12294 6
= 12541 11454
refl 12540
law 12543
subst 12542 12292 12250 12303 12544
= 1 12541
addS 12292 1
law 12547
subst 12546 12540 12536 12548 12544
subst 12539 12540 12504 12545 12549
= 12533 193
+ 12527 1
+ 12308 5
= 12552 12553
+ 752 1
+ 12421 5
= 12555 12556
all 12557
spec 29 59 1288
spec 12558 1 12559
spec 12554 5 12560
refl 12531
law 12562
subst 12551 12530 12535 12561 12563
subst 12534 12536 12504 12550 12564
addS 60 5
law 12566
subst 12529 12531 12504 12565 12567
= 12524 11458
subst 12569 58 60 1288 10353
subst 12525 12526 12504 12568 12570
mulS 6 1
law 12572
subst 12523 10351 12504 12571 12573
intro 12574
gen 12575
mp 12507 12521 12576
gen 12577
mp 63 12502 12578
intro 12579
* 51 193
= 12581 193
imp 56 12582
all 12583
* 51 0
= 12585 0
ind 56
mul0 51
law 12588
mp 12586 12587 12589
* 51 6
= 12591 1
+ 55 51
+ 343 51
= 12594 1
+ 55 0
s 12596
+ 343 0
s 12598
= 12599 1
s 55
= 344 193
refl 12601
law 12603
subst 12602 55 1 1288 12604
= 12599 193
add0 55
law 12607
refl 12597
law 12609
subst 12606 12596 55 12608 12610
subst 12600 12601 193 12605 12611
addS 55 0
law 12613
subst 12595 12597 193 12612 12614
mulS 51 1
law 12616
subst 12592 12593 193 12615 12617
intro 12618
gen 12619
mp 12584 12590 12620
mp 57 12580 12621
intro 12622
= 4543 1
+ 12256 1
+ 12262 5
= 12626 1
= 12626 13
refl 12625
law 12629
subst 12628 12256 0 12267 12630
subst 12627 2 1 12236 12631
mulS 1 0
law 12633
subst 12624 12625 1 12632 12634
gen 12635
mp 54 12623 12636
intro 12637
* 0 193
= 12639 0
imp 49 12640
all 12641
* 0 0
= 12643 0
ind 49
mul0 0
law 12646
mp 12644 12645 12647
* 0 6
= 12649 1
+ 48 0
+ 12473 0
= 12652 1
add0 48
law 12654
subst 12653 48 0 1288 12655
mulS 0 1
law 12657
subst 12650 12651 0 12656 12658
intro 12659
gen 12660
mp 12642 12648 12661
mp 50 12638 12662
intro 12663
= 113 25
imp 12665 9487
= 128 8
= 127 5
imp 12667 12668
all 12669
spec 40 17 1288
spec 12670 5 12671
spec 12666 1 12672
= 135 1
= 11514 1
spec 14 5 7196
subst 12675 13 8 12676 1288
subst 12674 42 8 12677 11550
mp 36 12673 12678
intro 12679
gen 12680
gen 12681
gen 12682
mp 47 12664 12683
intro 12684
+ 17 193
= 12686 11452
imp 12687 37
imp 38 12688
all 12689
= 7168 7200
imp 12691 104
ind 38
subst 12216 7200 1 7204 1288
subst 1992 7168 1 12694 11471
intro 12695
mp 12692 12693 12696
= 11509 9
inj 25 8
law 12699
+ 112 6
= 12701 1
subst 12702 11452 9 12455 1288
= 1 12701
addS 17 1
law 12705
refl 12686
law 12707
subst 12704 12686 11509 12706 12708
subst 11512 12686 9 12703 12709
mp 12698 12700 12710
mp 36 1288 12711
intro 12712
intro 12713
gen 12714
mp 12690 12697 12715
gen 12716
gen 12717
mp 41 12685 12718
intro 12719
+ 112 18
= 12721 1
+ 12331 5
= 12723 1
+ 4501 1
+ 17 112
+ 12726 1
= 12727 5253
spec 4448 17 4449
spec 12728 1 12729
= 12723 13
spec 2923 5 2924
refl 19
law 12733
subst 12731 18 4501 12732 12734
subst 12724 12725 31 12730 12735
= 1 12723
+ 12331 1
= 12738 5252
spec 5277 5 5278
spec 12739 1 12740
subst 12737 19 20 12741 12734
subst 12722 19 31 12736 12742
gen 12743
gen 12744
gen 12745
mp 35 12720 12746
intro 12747
+ 17 13
+ 135 17
= 1 12750
spec 5277 1 5278
spec 4447 5 12752
refl 26
law 12754
subst 12751 26 12749 12753 12755
= 12721 113
refl 20
law 12758
subst 12757 8 13 4761 12759
subst 12722 12749 26 12756 12760
subst 12724 20 26 12761 12741
gen 12762
gen 12763
gen 12764
mp 30 12748 12765
intro 12766
+ 18 193
+ 17 11452
= 12768 12769
imp 21 12770
all 12771
+ 8 0
+ 5 7200
= 12773 12774
ind 21
+ 18 0
= 12777 1
= 18 25
= 1 7168
refl 7200
law 12781
subst 12780 7200 1 7204 12782
refl 8
law 12784
subst 12779 1 7200 12783 12785
add0 8
law 12787
subst 12778 8 12774 12786 12788
mp 12775 12776 12789
+ 12331 6
= 12791 1
s 19
s 12723
= 12794 1
s 20
s 12721
= 12797 1
+ 17 9
+ 112 12406
= 12800 113
= 1 11466
subst 12802 11452 9 12455 11482
refl 12799
law 12804
subst 12801 9 11452 12803 12805
= 1 12800
addS 17 8
law 12808
subst 12807 12799 12796 12809 12805
subst 12798 12799 12769 12806 12810
= 12794 193
refl 12793
law 12813
subst 12812 19 20 1288 12814
subst 12795 12796 12769 12811 12815
addS 18 1
law 12817
subst 12792 12793 12769 12816 12818
intro 12819
gen 12820
mp 12772 12790 12821
gen 12822
gen 12823
mp 24 12767 12824
intro 12825
= 11452 7138
imp 14 12827
all 12828
= 7200 2
ind 14
+ 0 5
= 1 12832
refl 2
law 12834
subst 12833 2 1 12236 12835
subst 12214 1 2 12836 7204
mp 12830 12831 12837
= 12406 1
s 13
= 1 7141
spec 11 1 1288
spec 10 5 12842
subst 12841 7138 12840 12843 7216
= 12406 193
refl 9
law 12846
subst 12845 8 13 1288 12847
subst 12839 12840 7138 12844 12848
subst 11467 9 7138 12849 12455
intro 12850
gen 12851
mp 12829 12838 12852
gen 12853
mp 16 12826 12854
intro 12855
+ 6 193
s 11452
= 12857 12858
imp 10 12859
all 12860
+ 193 0
= 12862 7201
ind 10
+ 6 0
= 12865 1
subst 11403 1 7200 12783 11428
add0 193
law 12868
subst 12866 193 7201 12867 12869
mp 12863 12864 12870
+ 168 6
= 12872 1
s 7
s 7144
= 12875 1
s 9
s 12406
= 12878 193
refl 12877
law 12880
subst 12879 9 11452 12803 12881
= 12875 193
refl 12874
law 12884
subst 12883 7 9 1288 12885
subst 12876 12877 12858 12882 12886
addS 6 1
law 12888
subst 12873 12874 12858 12887 12889
intro 12890
gen 12891
mp 12861 12871 12892
gen 12893
mp 12 12856 12894
intro 12895
+ 0 193
= 12897 193
imp 3 12898
all 12899
+ 0 0
= 12901 0
ind 3
add0 0
law 12904
mp 12902 12903 12905
+ 0 6
= 12907 1
s 2
s 12832
= 12910 193
refl 12909
law 12912
subst 12911 2 1 1288 12913
addS 0 1
law 12915
subst 12908 12909 193 12914 12916
intro 12917
gen 12918
mp 12900 12906 12919
mp 4 12896 12920"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n2 * n0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (n3 = (n2 * n0)))))))) :=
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
