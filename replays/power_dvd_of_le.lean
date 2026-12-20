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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
v n2
* 1 15
+ 21 10
= 20 22
imp 23 5
all 24
imp 25 5
imp 26 5
imp 19 27
imp 28 5
s 20
+ 30 1
v n8
= 31 32
imp 33 5
all 34
imp 35 5
s 13
+ 37 1
* 30 3
s 39
= 38 40
imp 41 5
all 42
imp 43 5
* 1 40
+ 45 13
= 0 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 44 51
imp 52 5
v n9
* 13 54
s 55
+ 56 1
s 30
* 58 3
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 0 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 36 74
all 75
all 76
s 0
+ 78 1
v n6
s 80
* 81 13
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 0
= 20 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 29 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n7
= 31 109
imp 110 5
all 111
imp 112 5
imp 113 74
all 114
all 115
s 3
+ 117 1
v n5
s 119
* 120 13
s 121
= 118 122
imp 123 5
all 124
imp 125 5
* 1 122
+ 127 3
= 20 128
imp 129 5
all 130
imp 131 5
imp 132 5
imp 126 133
imp 134 5
imp 135 5
imp 116 136
imp 137 5
imp 138 5
imp 29 139
imp 140 5
imp 141 5
all 142
imp 143 5
imp 144 5
all 145
imp 146 5
* 20 1
= 148 13
imp 149 5
all 150
imp 151 5
imp 147 152
imp 108 153
imp 8 154
all 155
all 156
all 157
all 158
all 159"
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
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
* 5 780
s 1057
+ 1058 1
= 1059 258
imp 1060 89
all 1061
imp 1062 89
+ 263 1057
= 127 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 251 1071
imp 740 1072
all 1073
all 1074
imp 1075 834
imp 1076 89
imp 1077 89
imp 232 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
+ 747 569
= 169 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 1072
all 1092
all 1093
* 252 112
s 1095
+ 1096 1
+ 569 127
s 1098
* 1099 5
s 1100
= 1097 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 1095
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1094 1115
imp 1116 89
imp 1117 89
imp 232 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1086 1126
all 1127
all 1128
imp 845 1129
all 1130
all 1131
all 1132
hyp
v n11
* 5 1135
s 1136
+ 1137 1
= 1138 258
imp 1139 89
all 1140
imp 1141 89
+ 263 1136
= 127 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 251 1150
imp 740 1151
all 1152
all 1153
imp 1154 834
imp 1155 89
imp 1156 89
imp 232 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
v n12
* 5 1168
s 1169
+ 1170 1
= 1171 258
imp 1172 89
all 1173
imp 1174 89
+ 263 1169
= 127 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
imp 251 1183
imp 740 1184
all 1185
all 1186
imp 1187 834
imp 1188 89
imp 1189 89
imp 232 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
spec 892 252 1134
spec 1201 1 1202
* 127 1
= 1204 112
imp 1205 89
all 1206
imp 1207 89
* 252 1
= 1209 5
imp 1210 89
all 1211
imp 1212 89
= 169 780
imp 1214 89
all 1215
imp 1216 89
imp 1217 1151
all 1218
all 1219
+ 620 1
s 576
* 1222 5
s 1223
= 1221 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 252
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1220 1238
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 569 112
s 1250
+ 1251 1
= 1252 1224
imp 1253 89
all 1254
imp 1255 89
+ 1229 1250
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 1264 89
imp 1220 1265
imp 1266 89
imp 1267 89
imp 232 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
v n10
= 169 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 1184
all 1282
all 1283
* 576 127
s 1285
+ 1286 1
s 747
* 1288 5
s 1289
= 1287 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 1285
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1284 1304
imp 1305 89
imp 1306 89
imp 232 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 722 1290
imp 1316 89
all 1317
imp 1318 89
+ 1295 112
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1327 89
imp 1284 1328
imp 1329 89
imp 1330 89
imp 232 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
* 127 5
= 1340 1
imp 1339 1341
imp 1315 1342
= 169 1135
imp 1344 89
all 1345
imp 1346 89
v n13
* 5 1348
s 1349
+ 1350 1
= 1351 258
imp 1352 89
all 1353
imp 1354 89
+ 263 1349
= 127 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 251 1363
imp 1347 1364
all 1365
all 1366
s 780
* 1368 5
s 1369
= 619 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 127
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1367 1384
imp 1385 89
imp 1386 89
imp 232 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
= 722 1370
imp 1396 89
all 1397
imp 1398 89
+ 1375 112
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 1407 89
imp 1367 1408
imp 1409 89
imp 1410 89
imp 232 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 104
imp 1395 1420
all 1421
v n14
* 5 1423
s 1424
+ 1425 1
= 1426 258
imp 1427 89
all 1428
imp 1429 89
+ 263 1424
= 127 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 251 1438
imp 968 1439
all 1440
all 1441
imp 1442 1039
imp 1443 89
imp 1444 89
imp 232 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1442 1003
imp 1454 89
imp 1455 89
imp 232 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 104
imp 1453 1465
all 1466
all 1467
spec 1055 569 1134
spec 1468 127 1469
spec 1422 311 1470
spec 1343 17 1471
imp 568 1184
all 1473
all 1474
* 356 5
s 1476
= 1287 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 1285
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 232 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 968 1184
all 1503
all 1504
imp 1505 1003
imp 1506 89
imp 1507 89
imp 232 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
+ 1135 576
= 169 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 1184
all 1522
all 1523
* 576 112
s 1525
+ 1526 1
+ 780 252
s 1528
* 1529 5
s 1530
= 1527 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 1525
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 89
imp 1524 1545
imp 1546 89
imp 1547 89
imp 232 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1516 1556
imp 740 1364
all 1558
all 1559
imp 1560 834
imp 1561 89
imp 1562 89
imp 232 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
+ 1168 569
= 169 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 1364
all 1577
all 1578
* 747 112
s 1580
+ 1581 1
+ 1277 127
s 1583
* 1584 5
s 1585
= 1582 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 1580
= 17 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
imp 1599 89
imp 1579 1600
imp 1601 89
imp 1602 89
imp 232 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1571 1611
all 1612
imp 1281 1151
all 1614
all 1615
+ 846 1
= 1617 1290
imp 1618 89
all 1619
imp 1620 89
+ 1295 569
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1616 1630
imp 1631 89
imp 1632 89
imp 232 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1347 1184
all 1642
all 1643
imp 1644 1408
imp 1645 89
imp 1646 89
imp 232 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 740 1439
all 1656
all 1657
imp 1658 834
imp 1659 89
imp 1660 89
imp 232 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
+ 1348 569
= 169 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 1439
all 1675
all 1676
+ 1135 127
s 1678
* 1679 5
s 1680
= 1097 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 1095
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1677 1695
imp 1696 89
imp 1697 89
imp 232 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1669 1706
all 1707
all 1708
imp 1655 1709
v n15
* 5 1711
s 1712
+ 1713 1
= 1714 258
imp 1715 89
all 1716
imp 1717 89
+ 263 1712
= 127 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 251 1726
imp 740 1727
all 1728
all 1729
imp 1730 834
imp 1731 89
imp 1732 89
imp 232 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1091 1727
all 1742
all 1743
imp 1744 1115
imp 1745 89
imp 1746 89
imp 232 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1741 1755
all 1756
all 1757
imp 1571 1758
all 1759
spec 1132 569 1134
spec 1760 252 1761
spec 1710 112 1762
mp 1641 1763 1134
spec 1613 5 1764
spec 1557 1 1765
mp 1165 1766 1134
subst 1502 532 127 1134 1767
mp 1276 1472 1768
mp 1249 1769 1134
= 311 311
= 1204 1340
imp 1772 89
spec 1773 1 1134
refl 311
law 1775
mp 1771 1774 1776
intro 1777
subst 1213 311 17 1770 1778
mp 1208 1134 1779
intro 1780
gen 1781
mp 1167 1203 1782
intro 1783
dne 1784
mp 315 1134 1785
intro 1786
gen 1787
mp 131 1134 1788
intro 1789
dne 1790
intro 1791
intro 1792
intro 1793
gen 1794
gen 1795
gen 1796
gen 1797
gen 1798
intro 1799
imp 850 1072
all 1801
all 1802
imp 1803 953
imp 1804 89
imp 1805 89
imp 232 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
+ 747 846
= 169 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 1072
all 1820
all 1821
+ 569 618
s 1823
* 1824 5
s 1825
= 1097 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 1095
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1839 89
imp 1822 1840
imp 1841 89
imp 1842 89
imp 232 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1814 1851
all 1852
imp 1128 1853
all 1854
imp 236 984
all 1856
all 1857
imp 1858 925
imp 1859 89
imp 1860 89
imp 232 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
+ 576 0
= 169 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 984
all 1875
all 1876
* 127 112
s 1878
+ 1879 1
+ 252 0
s 1881
* 1882 5
s 1883
= 1880 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 1878
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1877 1898
imp 1899 89
imp 1900 89
imp 232 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1869 1909
all 1910
ind 1128
+ 747 0
= 169 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 1072
all 1918
all 1919
+ 569 0
s 1921
* 1922 5
s 1923
= 722 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 112
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1920 1938
imp 1939 89
imp 1940 89
imp 232 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
= 1 69
= 70 17
= 1 5
imp 236 1072
all 1953
all 1954
imp 1955 925
imp 1956 89
imp 1957 89
imp 232 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 937
spec 939 112 1134
spec 1967 1 1968
mp 1869 1969 1134
refl 1
law 1971
subst 1952 1 51 1970 1972
spec 53 5 1134
subst 1951 51 1 1973 1974
refl 59
law 1976
subst 1950 59 5 1975 1977
imp 568 1072
all 1979
all 1980
= 1221 1477
imp 1982 89
all 1983
imp 1984 89
+ 1482 252
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 1993 89
imp 1981 1994
imp 1995 89
imp 1996 89
imp 232 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
+ 17 0
+ 112 0
= 1 2007
add0 17
law 2009
refl 2006
law 2011
subst 2008 2006 17 2010 2012
subst 2005 17 2006 2013 1134
subst 1949 5 59 1978 2014
intro 2015
gen 2016
mp 1911 1912 2017
* 5 1277
s 2019
+ 2020 1
= 2021 258
imp 2022 89
all 2023
imp 2024 89
+ 263 2019
= 127 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 251 2033
imp 968 2034
all 2035
all 2036
imp 2037 1003
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
* 1 252
= 5 2049
imp 2050 89
imp 2048 2051
imp 2052 89
imp 2053 89
all 2054
= 169 1222
imp 2056 89
all 2057
imp 2058 89
imp 2059 2034
all 2060
all 2061
s 620
* 2063 5
s 2064
= 722 2065
imp 2066 89
all 2067
imp 2068 89
* 1 2065
+ 2070 112
= 17 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2069 2076
imp 2077 89
imp 2078 89
imp 2062 2079
imp 2080 89
imp 2081 89
imp 232 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
= 169 747
imp 2091 89
all 2092
imp 2093 89
imp 2094 1151
all 2095
all 2096
* 846 5
s 2098
= 722 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 112
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 232 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
* 1 569
= 5 2125
imp 2126 89
imp 2124 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2090 2132
imp 850 1151
all 2134
all 2135
imp 2136 953
imp 2137 89
imp 2138 89
imp 232 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
* 1 576
= 5 2148
imp 2149 89
imp 1516 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2147 2155
all 2156
spec 1025 127 1134
spec 2157 5 2158
spec 2133 1 2159
mp 1814 2160 1134
+ 780 1222
= 169 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 2034
all 2167
all 2168
* 569 127
s 2170
+ 2171 1
+ 576 620
s 2173
* 2174 5
s 2175
= 2172 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 2170
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
imp 2189 89
imp 2169 2190
imp 2191 89
imp 2192 89
imp 232 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
+ 1277 1288
= 169 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 1151
all 2207
all 2208
s 1815
* 2210 5
s 2211
= 722 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 112
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 2209 2226
imp 2227 89
imp 2228 89
imp 232 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
* 311 252
* 1340 569
= 2239 1
* 112 2049
* 127 894
= 2242 1204
= 1 17
refl 5
law 2245
subst 2244 5 2049 1134 2246
refl 2241
law 2248
subst 2243 2049 5 2247 2249
* 1 854
= 1 2242
= 2242 1
* 1015 252
* 5 127
* 2255 1
* 5 1204
= 2256 2257
spec 86 1 1134
spec 85 112 2259
spec 2258 252 2260
= 2239 2125
* 1 127
= 1204 2263
spec 66 112 1134
spec 2264 1 2265
refl 2238
law 2267
subst 2262 311 1015 2266 2268
= 1 2239
* 1340 1
* 127 59
= 2271 2272
* 252 5
* 2274 1
* 252 59
= 2275 2276
all 2277
spec 86 112 1134
spec 2278 1 2279
spec 2273 252 2280
subst 2270 2238 2241 2281 2268
subst 2253 2238 2254 2269 2282
subst 2253 2254 2251 2261 2283
subst 2252 2241 2251 2284 2249
subst 2240 2254 2251 2261 2269
subst 2240 2251 2241 2285 2286
subst 2240 2241 148 2250 2287
imp 568 1151
all 2289
all 2290
* 1285 780
s 2292
+ 2293 1
= 2294 1477
imp 2295 89
all 2296
imp 2297 89
+ 1482 2292
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 2291 2307
imp 2308 89
imp 2309 89
imp 232 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
s 133
+ 127 168
+ 252 112
s 2321
= 2322 1
+ 17 127
+ 51 2324
+ 252 356
= 1 2326
= 2326 1
+ 51 17
+ 127 2329
+ 51 112
+ 252 2331
= 2332 1
+ 51 133
+ 51 2321
= 2335 289
+ 252 1
+ 1 252
= 2337 2338
spec 15 127 1134
spec 2339 17 2340
refl 2334
law 2342
subst 2336 133 2324 2341 2343
+ 252 289
+ 51 2337
= 2345 2346
+ 569 8
+ 569 1
+ 5 2349
= 2348 2350
all 2351
spec 34 127 1134
spec 2352 51 2353
spec 2347 17 2354
subst 2333 2334 2325 2344 2355
= 2326 2337
= 356 1
+ 17 51
+ 1 112
= 113 2360
spec 15 17 1134
spec 2361 51 2362
+ 112 51
= 1 2364
= 2364 1
s 2006
s 2007
= 2368 193
refl 2367
law 2370
subst 2369 2006 17 2010 2371
addS 17 0
law 2373
subst 2366 2367 168 2372 2374
refl 2359
law 2376
subst 2365 2359 168 2375 2377
subst 2358 2359 2329 2363 2378
refl 2320
law 2380
subst 2357 168 2329 2379 2381
subst 2328 2330 2325 2356 2382
subst 2327 2320 2325 2383 2381
+ 2324 51
+ 112 252
+ 2386 51
= 2387 1
+ 51 127
+ 17 2389
+ 112 289
+ 51 113
= 2391 2392
+ 127 8
+ 5 128
= 2394 2395
all 2396
spec 34 17 1134
spec 2397 51 2398
spec 2393 127 2399
+ 127 51
+ 17 2401
+ 252 51
+ 112 2403
= 2404 113
spec 2339 51 2340
refl 2402
law 2407
subst 2405 2401 2389 2406 2408
+ 2386 1
+ 112 2337
= 2410 2411
+ 127 5
+ 2413 1
= 2414 2394
all 2415
spec 23 17 1134
spec 2416 127 2417
spec 2412 51 2418
subst 2388 2402 2390 2409 2419
subst 2388 2390 2325 2400 2420
s 2324
= 1 2387
+ 2324 0
s 2424
+ 2386 0
s 2426
= 2427 193
add0 2324
law 2429
refl 2425
law 2431
subst 2428 2424 2324 2430 2432
addS 2324 0
law 2434
subst 2388 2425 2422 2433 2435
refl 2385
law 2437
subst 2423 2385 2422 2436 2438
= 2322 193
refl 2319
law 2441
subst 2440 133 2324 2341 2442
subst 2323 2422 2385 2439 2443
subst 2323 2385 2325 2421 2444
subst 2323 2325 2320 2384 2445
+ 780 576
= 169 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 2034
all 2452
all 2453
+ 576 252
s 2455
* 2456 5
s 2457
= 1252 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 1250
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2454 2472
imp 2473 89
imp 2474 89
imp 232 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
+ 1277 747
= 169 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 1151
all 2489
all 2490
s 1087
* 2492 5
s 2493
= 722 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 112
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
imp 2507 89
imp 2491 2508
imp 2509 89
imp 2510 89
imp 232 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
s 2484
= 169 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 1151
all 2525
all 2526
* 112 780
s 2528
+ 2529 1
s 2492
* 2531 5
s 2532
= 2530 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 2528
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2527 2547
imp 2548 89
imp 2549 89
imp 232 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2519 2558
imp 850 1184
all 2560
all 2561
* 112 1277
s 2563
+ 2564 1
= 2565 859
imp 2566 89
all 2567
imp 2568 89
+ 864 2563
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 2562 2578
imp 2579 89
imp 2580 89
imp 232 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 1198 2589
all 2590
spec 887 252 1134
spec 2591 133 2592
spec 2559 311 2593
= 1527 2494
imp 2595 89
all 2596
imp 2597 89
+ 2499 1525
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2491 2607
imp 2608 89
imp 2609 89
imp 232 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2124 2618
spec 2619 1 1134
mp 2048 2620 1134
mp 2483 2594 2621
subst 2318 2319 2320 2446 2622
subst 2237 2238 148 2288 2623
intro 2624
mp 2050 1134 1134
intro 2626
intro 2627
mp 2052 1134 2628
intro 2629
dne 2630
mp 2050 2625 2631
intro 2632
mp 2048 1134 1134
intro 2634
intro 2635
mp 2052 1134 2636
intro 2637
dne 2638
mp 2048 2633 2639
intro 2640
mp 2053 2641 1134
mp 2201 1134 2642
intro 2643
gen 2644
mp 2055 2161 2645
intro 2646
dne 2647
intro 2648
gen 2649
intro 2650
gen 2651
mp 1855 2018 2652
intro 2653
gen 2654
gen 2655
gen 2656
mp 1133 1800 2657
intro 2658
imp 2059 984
all 2660
all 2661
= 619 2065
imp 2663 89
all 2664
imp 2665 89
+ 2070 127
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
imp 2674 89
imp 2662 2675
imp 2676 89
imp 2677 89
imp 232 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2662 2079
imp 2687 89
imp 2688 89
imp 232 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 104
imp 2686 2698
all 2699
all 2700
imp 1054 2701
all 2702
imp 236 830
all 2704
all 2705
= 619 219
imp 2707 89
all 2708
imp 2709 89
+ 224 127
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 2718 89
imp 2706 2719
imp 2720 89
imp 2721 89
imp 232 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2706 925
imp 2731 89
imp 2732 89
imp 232 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 104
imp 2730 2742
all 2743
all 2744
ind 1054
= 17 1
imp 1869 937
spec 939 17 1134
spec 2748 1 2749
mp 2741 2750 1134
subst 1952 1 51 2751 1972
spec 2748 5 2749
mp 2730 2753 1134
subst 2747 51 1 2752 2754
intro 2755
intro 2756
gen 2757
gen 2758
mp 2745 2746 2759
imp 2094 1072
all 2761
all 2762
imp 2763 2113
imp 2764 89
imp 2765 89
imp 232 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 17 2263
imp 2775 89
imp 2774 2776
imp 2777 89
imp 2778 89
all 2779
= 169 1288
imp 2781 89
all 2782
imp 2783 89
imp 2784 1072
all 2785
all 2786
s 846
* 2788 5
s 2789
= 722 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 112
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2787 2804
imp 2805 89
imp 2806 89
imp 232 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 1217 2034
all 2816
all 2817
= 722 1224
imp 2819 89
all 2820
imp 2821 89
+ 1229 112
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 2830 89
imp 2818 2831
imp 2832 89
imp 2833 89
imp 232 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 2051
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2815 2847
imp 850 2034
all 2849
all 2850
imp 2851 953
imp 2852 89
imp 2853 89
imp 232 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 968 1151
all 2863
all 2864
imp 2865 1003
imp 2866 89
imp 2867 89
imp 232 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 2127
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2862 2881
all 2882
spec 1025 112 1134
spec 2883 17 2884
spec 2848 5 2885
mp 2686 2886 1134
= 17 2049
imp 2888 89
imp 2842 2889
imp 2890 89
imp 2891 89
all 2892
= 619 2790
imp 2894 89
all 2895
imp 2896 89
+ 2795 127
= 17 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 2905 89
imp 2787 2906
imp 2907 89
imp 2908 89
imp 232 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 169 1368
imp 2918 89
all 2919
imp 2920 89
imp 2921 2034
all 2922
all 2923
s 1222
* 2925 5
s 2926
= 722 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 112
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
imp 2940 89
imp 2924 2941
imp 2942 89
imp 2943 89
imp 232 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 1616 1328
imp 2953 89
imp 2954 89
imp 232 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 2127
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2952 2968
spec 2157 112 2158
spec 2969 5 2970
mp 2917 2971 1134
= 112 17
= 127 1
* 17 569
= 2975 1
= 1 112
mp 2888 1134 1134
intro 2978
intro 2979
mp 2890 1134 2980
intro 2981
dne 2982
refl 17
law 2984
subst 2977 17 2049 2983 2985
= 2975 2125
= 619 1224
imp 2988 89
all 2989
imp 2990 89
+ 1229 127
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
imp 2818 3000
imp 3001 89
imp 3002 89
imp 232 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 1221 1290
imp 3012 89
all 3013
imp 3014 89
+ 1295 252
= 17 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3015 3021
imp 3022 89
imp 3023 89
imp 1616 3024
imp 3025 89
imp 3026 89
imp 232 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2963 2747
imp 3035 3036
imp 1644 1384
imp 3038 89
imp 3039 89
imp 232 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 1655 104
imp 3048 3049
all 3050
spec 3051 5 1134
spec 3037 1 3052
= 112 253
imp 3054 89
imp 3011 3055
mp 3011 1134 1134
intro 3057
intro 3058
mp 3056 1134 3059
intro 3060
dne 3061
mp 3011 3053 3062
mp 2842 1134 1134
intro 3064
intro 3065
mp 2890 1134 3066
intro 3067
dne 3068
mp 2842 3063 3069
refl 253
law 3071
subst 2987 5 1 3070 3072
subst 2976 2049 17 2986 3073
mp 3054 1134 1134
intro 3075
intro 3076
mp 3056 1134 3077
intro 3078
dne 3079
subst 2974 253 17 3074 3080
mp 2973 1134 3081
intro 3082
gen 3083
mp 2893 2972 3084
intro 3085
dne 3086
mp 37 1134 3087
intro 3088
gen 3089
mp 2780 2887 3090
intro 3091
dne 3092
intro 3093
intro 3094
gen 3095
gen 3096
intro 3097
gen 3098
mp 2703 2760 3099
gen 3100
mp 1056 2659 3101
intro 3102
imp 2780 89
= 112 2049
imp 3105 89
imp 2842 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
* 620 17
s 3112
= 7 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 5
= 112 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
all 3127
= 252 244
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 242 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
all 3138
spec 393 5 1134
spec 3139 1 3140
spec 391 112 3141
= 127 2125
imp 3143 89
imp 2963 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
spec 3147 1 1134
= 127 225
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 223 3155
imp 3156 89
= 569 244
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 242 3162
imp 3163 89
= 569 1064
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 1063 3169
imp 3170 89
imp 3164 3171
imp 2094 3172
all 3173
all 3174
= 169 2099
imp 3176 89
all 3177
imp 3178 89
+ 2104 17
= 127 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3175 3188
imp 3189 89
imp 3190 89
imp 3157 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
spec 2840 17 1134
* 51 17
s 3198
= 217 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 51
= 112 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
* 256 127
s 3213
= 971 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 969
= 252 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
imp 804 3227
imp 968 3228
all 3229
all 3230
imp 3231 3127
imp 3232 89
imp 3233 89
imp 3212 3234
imp 3235 89
spec 3194 5 1134
mp 3212 1134 1134
= 722 1288
imp 3239 89
all 3240
imp 3241 89
= 7 441
imp 3243 89
all 3244
imp 3245 89
* 1 441
+ 3247 5
= 569 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
s 356
* 3256 252
s 3257
= 1059 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 1057
= 569 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
imp 3255 3271
imp 3242 3272
* 256 569
s 3274
= 2021 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 2019
= 576 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 585 3288
imp 2921 3289
all 3290
spec 3291 5 1134
spec 3273 1 3292
+ 576 1
= 3294 1222
imp 3295 89
all 3296
imp 3297 89
= 722 747
imp 3299 89
all 3300
imp 3301 89
+ 747 1
= 3303 5
imp 3304 89
all 3305
imp 3306 89
= 722 5
imp 3308 89
all 3309
imp 3310 89
imp 3307 3311
imp 3302 3312
= 619 17
imp 3314 89
all 3315
imp 3316 89
= 619 5
imp 3318 89
all 3319
imp 3320 89
imp 108 3321
imp 3317 3322
all 3323
spec 125 6 1134
spec 3324 569 3325
spec 3313 846 3326
mp 968 3327 1134
spec 102 569 1134
mp 3298 3328 3329
mp 2059 3293 3330
mp 804 3331 1134
intro 3332
intro 3333
gen 3334
gen 3335
mp 3231 1134 3336
mp 3126 3337 1134
intro 3338
mp 3233 3238 3339
intro 3340
mp 3236 3237 3341
intro 3342
mp 3196 3197 3343
intro 3344
mp 2842 1134 3345
* 2063 17
s 3347
= 896 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 894
= 112 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
= 619 3348
imp 3362 89
all 3363
imp 3364 89
+ 3353 127
= 112 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
* 2788 112
s 3374
= 1221 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 252
= 127 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
= 7 3375
imp 3389 89
all 3390
imp 3391 89
+ 3380 5
= 127 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 2974
imp 3388 3401
* 2925 127
s 3403
= 169 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 17
= 252 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
= 7 3404
imp 3418 89
all 3419
imp 3420 89
+ 3409 5
= 252 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3421 3427
imp 3428 89
imp 3429 104
imp 3417 3430
all 3431
= 169 441
imp 3433 89
all 3434
imp 3435 89
+ 3247 17
= 569 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3255 104
imp 3444 3445
all 3446
all 3447
= 576 519
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 517 3453
imp 3454 89
= 576 674
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 673 3460
imp 3461 89
imp 3462 104
imp 3455 3463
all 3464
all 3465
all 3466
spec 687 17 1134
spec 3467 5 3468
spec 3448 618 3469
spec 3432 112 3470
spec 3402 2049 3471
mp 3373 3472 1134
= 1221 620
imp 3474 89
all 3475
imp 3476 89
= 1617 846
imp 3478 89
all 3479
imp 3480 89
* 846 112
s 3482
= 7 3483
imp 3484 89
all 3485
imp 3486 89
* 1 3483
+ 3488 5
= 127 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3487 3494
imp 3495 89
= 817 3375
imp 3497 89
all 3498
imp 3499 89
+ 3380 815
= 127 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3496 3508
imp 3481 3509
imp 2059 3228
all 3511
spec 3512 127 1134
spec 3510 1 3513
spec 92 618 1134
mp 3477 3514 3515
mp 3126 3516 1134
mp 3361 3473 3517
mp 3105 3346 3518
intro 3519
mp 3108 3150 3520
intro 3521
mp 3149 1134 3522
intro 3523
gen 3524
mp 3128 3142 3525
intro 3526
dne 3527
intro 3528
mp 952 1134 1134
intro 3530
intro 3531
mp 954 1134 3532
intro 3533
dne 3534
mp 952 3529 3535
intro 3536
mp 853 1134 1134
intro 3538
intro 3539
mp 954 1134 3540
intro 3541
dne 3542
mp 853 3537 3543
intro 3544
mp 955 1134 1134
intro 3546
intro 3547
mp 957 1134 3548
intro 3549
dne 3550
mp 955 3545 3551
intro 3552
mp 232 1134 1134
intro 3554
intro 3555
mp 957 1134 3556
intro 3557
dne 3558
mp 232 3553 3559
intro 3560
mp 958 3561 1134
mp 3111 1134 3562
intro 3563
gen 3564
mp 960 1134 3565
intro 3566
dne 3567
mp 3104 1134 3568
intro 3569
gen 3570
mp 963 1134 3571
intro 3572
dne 3573
intro 3574
gen 3575
gen 3576
gen 3577
mp 1026 3103 3578
intro 3579
= 5 51
= 17 51
= 619 3199
imp 3583 89
all 3584
imp 3585 89
+ 3204 127
= 112 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
= 7 3199
imp 3595 89
all 3596
imp 3597 89
+ 3204 5
= 112 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3598 3604
imp 3605 89
= 112 1
imp 3606 3607
imp 3594 3608
* 51 112
s 3610
= 169 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 17
= 127 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
= 7 3611
imp 3625 89
all 3626
imp 3627 89
+ 3616 5
= 127 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3635 89
imp 3636 104
imp 3624 3637
all 3638
= 569 519
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 517 3644
imp 3645 89
= 569 674
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 673 3651
imp 3652 89
imp 3653 104
imp 3646 3654
all 3655
all 3656
all 3657
spec 687 5 1134
spec 3658 1 3659
spec 685 0 3660
spec 3639 17 3661
spec 3609 51 3662
mp 924 3663 1134
mp 232 3664 1134
intro 3665
mp 924 1134 1134
intro 3667
intro 3668
mp 926 1134 3669
intro 3670
dne 3671
mp 924 3666 3672
intro 3673
mp 912 1134 1134
intro 3675
intro 3676
mp 926 1134 3677
intro 3678
dne 3679
mp 912 3674 3680
intro 3681
mp 927 1134 1134
intro 3683
intro 3684
mp 929 1134 3685
intro 3686
dne 3687
mp 927 3682 3688
intro 3689
mp 929 1134 3556
intro 3691
dne 3692
mp 232 3690 3693
intro 3694
mp 930 3695 1134
mp 3582 1134 3696
intro 3697
gen 3698
mp 932 1134 3699
intro 3700
dne 3701
mp 3581 1134 3702
intro 3703
gen 3704
mp 935 1134 3705
intro 3706
dne 3707
intro 3708
gen 3709
gen 3710
mp 940 3580 3711
intro 3712
imp 964 89
all 3714
imp 3715 89
imp 891 3716
all 3717
imp 936 89
all 3719
imp 3720 89
ind 891
spec 3719 51 1134
spec 287 1 1134
mp 287 3723 3724
intro 3725
mp 3721 3722 3726
imp 2697 89
all 3728
imp 3729 89
* 1 17
spec 3728 3731 1134
* 112 569
s 3733
+ 3734 1
= 3735 2065
imp 3736 89
all 3737
imp 3738 89
+ 2070 3733
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 89
imp 2662 3748
imp 3749 89
imp 3750 89
imp 232 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 1014 3759
* 112 576
s 3761
+ 3762 1
= 3763 859
imp 3764 89
all 3765
imp 3766 89
+ 864 3761
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
imp 3775 89
imp 1803 3776
imp 3777 89
imp 3778 89
imp 232 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 1086 3787
all 3788
spec 887 17 1134
spec 3789 5 3790
spec 3760 1 3791
mp 845 3792 1134
mp 884 3732 3793
intro 3794
mp 3730 1134 3795
intro 3796
gen 3797
mp 890 1134 3798
intro 3799
dne 3800
intro 3801
gen 3802
mp 3718 3727 3803
gen 3804
mp 893 3713 3805
intro 3806
* 127 569
s 3808
+ 3809 1
= 3810 2065
imp 3811 89
all 3812
imp 3813 89
+ 2070 3808
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 89
imp 2662 3823
imp 3824 89
imp 3825 89
imp 232 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
* 252 576
s 3835
+ 3836 1
= 3837 2790
imp 3838 89
all 3839
imp 3840 89
+ 2795 3835
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 89
imp 2787 3850
imp 3851 89
imp 3852 89
imp 232 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
= 7 438
imp 3862 89
all 3863
imp 3864 89
* 1 438
+ 3866 5
= 569 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3865 3872
imp 3873 89
imp 3874 251
imp 2784 3875
all 3876
all 3877
imp 3878 89
imp 3849 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 585 251
imp 2921 3887
all 3888
all 3889
imp 3890 89
imp 2940 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
* 17 127
= 780 749
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 746 3905
imp 3906 89
imp 3907 251
imp 740 3908
all 3909
all 3910
imp 3911 89
imp 736 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
all 3920
all 3921
spec 772 5 1134
spec 3922 1 3923
spec 770 356 3924
spec 3899 3900 3925
* 569 747
s 3927
+ 3928 1
= 3929 2927
imp 3930 89
all 3931
imp 3932 89
+ 2932 3927
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 2924 3942
imp 3943 89
imp 3944 89
imp 232 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
s 1277
= 169 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 1151
all 3959
all 3960
* 576 780
s 3962
+ 3963 1
s 1288
* 3965 5
s 3966
= 3964 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 3962
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3961 3981
imp 3982 89
imp 3983 89
imp 232 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
= 112 225
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 223 3997
imp 3998 89
= 252 2026
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 2025 4004
imp 4005 89
imp 3135 4006
imp 2921 4007
all 4008
all 4009
= 112 3934
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 3933 4015
imp 4016 89
imp 4017 89
imp 4010 4018
imp 4019 89
imp 4020 89
imp 3999 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
spec 3990 5 1134
spec 4024 1 1134
= 217 3611
imp 4029 89
all 4030
imp 4031 89
+ 3616 51
= 127 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
= 289 846
imp 4041 89
all 4042
imp 4043 89
= 289 1222
imp 4045 89
all 4046
imp 4047 89
* 51 127
s 4049
= 7 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 5
= 252 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 3606
imp 4048 4064
spec 3877 0 1134
spec 4065 51 4066
spec 293 252 1134
mp 4044 4067 4068
mp 4040 4069 1134
mp 232 1134 4070
= 5 576
imp 4072 89
* 256 252
s 4074
= 1059 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 1057
= 569 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
+ 256 1
= 4089 1288
imp 4090 89
all 4091
imp 4092 89
+ 3256 1
= 4094 1368
imp 4095 89
all 4096
imp 4097 89
* 3256 569
s 4099
= 7 4100
imp 4101 89
all 4102
imp 4103 89
* 1 4100
+ 4105 5
= 576 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
* 3256 127
s 4114
= 7 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 5
= 252 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4113 4128
imp 4098 4129
* 1 747
imp 756 3874
imp 3958 4132
all 4133
spec 4134 6 1134
spec 4130 4131 4135
= 4094 6
imp 4137 89
all 4138
imp 4139 89
imp 3311 4140
spec 175 6 1134
spec 4141 576 4142
mp 2094 4143 1134
mp 4093 4136 4144
= 722 780
imp 4146 89
all 4147
imp 4148 89
* 356 569
s 4150
= 7 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 5
= 576 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
= 2021 4100
imp 4165 89
all 4166
imp 4167 89
+ 4105 2019
= 576 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4164 4176
imp 4149 4177
* 256 576
s 4179
= 1138 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 1136
= 747 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 756 4193
imp 1281 4194
all 4195
spec 4196 5 1134
spec 4178 1 4197
mp 2094 4198 1134
all 4134
s 1135
= 169 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 790
all 4206
all 4207
= 722 1368
imp 4209 89
all 4210
imp 4211 89
imp 681 4164
imp 4212 4213
imp 4208 4214
s 1168
= 169 4216
imp 4217 89
all 4218
imp 4219 89
* 168 780
s 4221
= 7 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 5
= 1277 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 756
imp 4220 4236
all 4237
all 4238
imp 3874 756
imp 3958 4240
imp 4239 4241
all 4242
* 168 1277
s 4244
= 7 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 5
= 1135 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
imp 4258 789
imp 568 4259
all 4260
all 4261
imp 585 789
imp 797 4263
imp 4262 4264
all 4265
all 4266
* 168 1135
s 4268
= 7 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 5
= 1168 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
= 1277 578
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 575 4287
imp 4288 89
imp 4282 4289
imp 568 4290
all 4291
all 4292
= 747 700
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 698 4298
imp 4299 89
imp 4300 4235
imp 797 4301
imp 4293 4302
all 4303
all 4304
all 4305
* 168 1168
s 4307
= 7 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 5
= 1348 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
imp 4321 585
imp 568 4322
all 4323
all 4324
imp 804 4258
imp 797 4326
imp 4325 4327
all 4328
all 4329
all 4330
all 4331
= 1423 782
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 779 4337
imp 4338 89
imp 4339 585
imp 568 4340
all 4341
all 4342
= 1168 578
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 575 4348
imp 4349 89
imp 804 4350
imp 797 4351
imp 4343 4352
all 4353
all 4354
all 4355
all 4356
all 4357
spec 813 252 1134
spec 4358 127 4359
spec 4332 112 4360
spec 4306 17 4361
spec 4267 1222 4362
spec 4243 5 4363
spec 4215 1 4364
mp 4200 4365 1134
mp 2784 4366 1134
mp 251 4367 1134
mp 3874 4199 4368
mp 4088 4145 4369
intro 4370
= 25 747
imp 4372 89
all 4373
imp 4374 89
imp 2747 89
imp 4376 3311
imp 121 4377
spec 210 5 1134
spec 4378 576 4379
= 722 6
imp 4381 89
all 4382
imp 4383 89
imp 4384 121
spec 325 5 1134
spec 4385 576 4386
mp 2784 4387 1134
mp 4375 4380 4388
mp 4073 4389 1134
mp 2094 4371 4390
mp 1071 1134 4391
intro 4392
* 17 1277
s 4394
+ 4395 1
s 6
* 4397 127
s 4398
= 4396 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 4394
= 252 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
subst 2244 5 576 1134 2246
s 1368
* 4414 127
s 4415
= 2021 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 2019
= 252 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
* 1288 112
s 4430
= 7 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 5
= 127 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
+ 1222 1
= 4445 4431
imp 4446 89
all 4447
imp 4448 89
+ 4436 576
= 127 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
+ 1288 1
* 1368 127
s 4459
= 4458 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 747
= 252 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
= 7 4460
imp 4474 89
all 4475
imp 4476 89
+ 4465 5
= 252 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
= 576 1
imp 4485 4486
imp 4473 4487
* 3954 252
s 4489
= 169 4490
imp 4491 89
all 4492
imp 4493 89
* 1 4490
+ 4495 17
= 569 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4494 4501
imp 4502 89
= 7 4490
imp 4504 89
all 4505
imp 4506 89
+ 4495 5
= 569 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4507 4513
imp 4514 89
imp 4515 104
imp 4503 4516
all 4517
= 169 4151
imp 4519 89
all 4520
imp 4521 89
+ 4156 17
= 576 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4164 104
imp 4530 4531
all 4532
all 4533
= 747 519
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 517 4539
imp 4540 89
= 747 674
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 673 4546
imp 4547 89
imp 4548 104
imp 4541 4549
all 4550
all 4551
all 4552
spec 687 112 1134
spec 4553 17 4554
spec 4534 576 4555
spec 4518 569 4556
spec 4488 1 4557
* 1288 252
s 4559
= 4445 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 576
= 569 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
= 4458 1288
imp 4574 89
all 4575
imp 4576 89
+ 1368 1
= 4578 1368
imp 4579 89
all 4580
imp 4581 89
* 1368 569
s 4583
= 7 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 5
= 576 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 4485
imp 4582 4598
spec 4134 576 1134
spec 4599 569 4600
spec 92 1222 1134
mp 4577 4601 4602
mp 4573 4603 1134
mp 4457 4558 4604
= 169 482
imp 4606 89
all 4607
imp 4608 89
* 1 482
+ 4610 17
= 252 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
subst 4618 5 576 1134 1134
mp 4444 4605 4619
subst 4429 569 1 4620 1134
subst 4412 576 5 4413 4621
mp 1071 1134 4622
intro 4623
mp 4073 4393 4624
intro 4625
dne 4626
intro 4627
intro 4628
gen 4629
gen 4630
mp 2787 1134 4631
mp 3849 4632 1134
intro 4633
mp 3852 4071 4634
intro 4635
mp 3855 4028 4636
intro 4637
mp 4026 4027 4638
intro 4639
intro 4640
mp 3878 1134 1134
intro 4642
intro 4643
mp 3880 1134 4644
intro 4645
dne 4646
mp 3878 4641 4647
intro 4648
mp 3849 1134 1134
intro 4650
intro 4651
mp 3880 1134 4652
intro 4653
dne 4654
mp 3849 4649 4655
intro 4656
mp 3881 4657 1134
mp 3992 1134 4658
intro 4659
gen 4660
mp 3883 1134 4661
intro 4662
dne 4663
mp 3953 1134 4664
intro 4665
gen 4666
mp 3886 3926 4667
intro 4668
dne 4669
intro 4670
mp 736 1134 1134
intro 4672
intro 4673
mp 835 1134 4674
intro 4675
dne 4676
mp 736 4671 4677
intro 4678
mp 833 1134 1134
intro 4680
intro 4681
mp 835 1134 4682
intro 4683
dne 4684
mp 833 4679 4685
intro 4686
mp 836 1134 1134
intro 4688
intro 4689
mp 838 1134 4690
intro 4691
dne 4692
mp 836 4687 4693
intro 4694
mp 838 1134 3556
intro 4696
dne 4697
mp 232 4695 4698
intro 4699
mp 839 4700 1134
mp 3861 1134 4701
intro 4702
gen 4703
mp 841 1134 4704
intro 4705
dne 4706
mp 3834 1134 4707
intro 4708
gen 4709
mp 844 1134 4710
intro 4711
dne 4712
intro 4713
gen 4714
gen 4715
gen 4716
mp 888 3807 4717
intro 4718
* 356 576
s 4720
= 7 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 5
= 747 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
all 4735
imp 789 89
all 4737
imp 4738 89
= 1277 244
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 242 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
all 4749
spec 393 569 1134
spec 4750 252 4751
spec 4739 5 4752
= 169 4721
imp 4754 89
all 4755
imp 4756 89
+ 4726 17
= 747 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4757 4763
imp 4764 89
* 618 747
s 4766
= 7 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 5
= 780 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
* 618 569
s 4781
= 169 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 17
= 576 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
= 7 4782
imp 4796 89
all 4797
imp 4798 89
+ 4787 5
= 576 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4799 4805
imp 4806 89
imp 4807 104
imp 4795 4808
* 620 576
s 4810
= 169 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 17
= 747 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
= 7 4811
imp 4825 89
all 4826
imp 4827 89
+ 4816 5
= 747 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 104
imp 4824 4837
all 4838
* 356 747
s 4840
= 169 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 17
= 780 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
= 7 4841
imp 4855 89
all 4856
imp 4857 89
+ 4846 5
= 780 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 104
imp 4854 4867
all 4868
all 4869
= 1277 519
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 517 4875
imp 4876 89
= 1277 674
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 673 4882
imp 4883 89
imp 4884 104
imp 4877 4885
all 4886
all 4887
all 4888
spec 687 252 1134
spec 4889 127 4890
spec 4870 17 4891
spec 4839 1 4892
spec 4809 5 4893
= 722 127
imp 4895 89
all 4896
imp 4897 89
= 619 252
imp 4899 89
all 4900
imp 4901 89
imp 4780 4807
imp 4902 4903
imp 740 4236
all 4905
spec 4906 17 1134
spec 4904 1 4907
mp 4898 4908 1134
mp 4734 4909 1134
mp 3255 4894 4910
mp 3444 4911 1134
subst 4780 1 5 4912 1134
mp 4765 1134 4913
intro 4914
gen 4915
mp 4736 4753 4916
intro 4917
dne 4918
intro 4919
intro 4920
intro 4921
gen 4922
gen 4923
gen 4924
gen 4925
gen 4926
gen 4927
gen 4928
mp 814 4719 4929
intro 4930
imp 421 341
imp 302 4932
all 4933
+ 252 17
+ 4935 1
= 4936 5
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
imp 4943 89
imp 302 4944
imp 4945 89
imp 4946 89
all 4947
+ 569 112
+ 4949 1
= 4950 5
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 344 4955
imp 4956 89
imp 4957 89
imp 302 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
spec 354 113 1134
spec 4963 5 4964
imp 789 251
imp 968 4966
all 4967
all 4968
imp 4969 89
imp 1038 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 756 707
imp 740 4979
all 4980
all 4981
imp 4982 89
all 4983
= 2337 5
imp 4985 89
all 4986
imp 4987 89
= 8 252
imp 4989 89
all 4990
imp 4991 89
imp 4992 341
imp 302 4993
all 4994
= 2349 5
imp 4996 89
all 4997
imp 4998 89
imp 789 707
imp 968 5000
all 5001
all 5002
imp 5003 89
all 5004
imp 5005 89
imp 4999 5006
imp 4995 5007
imp 302 5008
= 3294 5
imp 5010 89
all 5011
imp 5012 89
imp 4235 707
imp 568 5014
all 5015
all 5016
imp 5017 89
all 5018
imp 5019 89
imp 5013 5020
imp 344 5021
imp 302 5022
all 5023
= 1135 578
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 575 5029
imp 5030 89
imp 5031 707
imp 568 5032
all 5033
all 5034
imp 5035 89
all 5036
imp 5037 89
imp 3307 5038
imp 344 5039
imp 302 5040
all 5041
all 5042
spec 720 127 1134
spec 5043 112 5044
spec 5024 17 5045
spec 5009 1 5046
mp 302 5047 1134
mp 4934 5048 1134
= 2337 4935
imp 5050 89
all 5051
imp 5052 89
= 2349 4949
imp 5054 89
all 5055
imp 5056 89
imp 4954 4999
imp 5057 5058
= 3294 17
imp 5060 89
all 5061
imp 5062 89
imp 108 5013
imp 5063 5064
all 5065
spec 125 127 1134
spec 5066 2413 5067
spec 5059 1 5068
= 2413 2413
spec 5051 5 1134
refl 2413
law 5072
mp 5070 5071 5073
intro 5074
mp 5053 5069 5075
mp 4940 5076 1134
mp 4988 5049 5077
= 1221 2099
imp 5079 89
all 5080
imp 5081 89
+ 2104 252
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 4235 251
imp 2094 5091
all 5092
all 5093
imp 5094 89
imp 5090 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
* 620 112
s 5104
= 619 5105
imp 5106 89
all 5107
imp 5108 89
* 1 5105
+ 5110 127
= 5 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
= 127 3867
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 3865 5123
imp 5124 89
= 112 3867
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 3865 5130
imp 5131 89
imp 5125 5132
imp 968 5133
all 5134
all 5135
imp 5136 89
imp 5118 5137
imp 5138 89
imp 5139 89
all 5140
imp 4992 473
imp 302 5142
all 5143
= 8 569
imp 5145 89
all 5146
imp 5147 89
imp 5148 554
imp 302 5149
all 5150
* 846 127
s 5152
= 169 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 17
= 5 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
= 252 578
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 575 5171
imp 5172 89
imp 5173 592
imp 2094 5174
all 5175
all 5176
imp 5177 89
imp 5166 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 337 5183
imp 5151 5184
imp 550 5185
imp 337 425
imp 302 5187
all 5188
= 5 3437
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 3436 5194
imp 5195 89
= 569 749
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 746 5201
imp 5202 89
= 112 749
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 746 5208
imp 5209 89
imp 5203 5210
imp 568 5211
all 5212
all 5213
imp 5214 89
imp 5196 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 421 5220
imp 5189 5221
imp 417 5222
all 5223
spec 608 1 1134
spec 607 5 5225
spec 5224 112 5226
spec 5186 17 5227
mp 298 5228 1134
mp 5144 5229 1134
= 4950 17
imp 5231 89
all 5232
imp 5233 89
= 113 4949
imp 5235 89
all 5236
imp 5237 89
+ 576 127
= 128 5239
imp 5240 89
all 5241
imp 5242 89
+ 5239 1
= 5244 5
imp 5245 89
all 5246
imp 5247 89
imp 5248 692
imp 5243 5249
= 2337 17
imp 5251 89
all 5252
imp 5253 89
imp 108 4988
imp 5254 5255
all 5256
spec 125 17 1134
spec 5257 4935 5258
spec 5250 5 5259
+ 17 252
= 5261 4935
spec 5236 252 1134
spec 2361 252 2362
mp 5262 5263 5264
intro 5265
mp 5238 5260 5266
mp 5234 5267 1134
mp 117 5230 5268
= 1617 1224
imp 5270 89
all 5271
imp 5272 89
+ 1229 569
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 4258 251
imp 1217 5282
all 5283
all 5284
imp 5285 89
imp 5281 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
spec 5292 1 1134
imp 789 5132
imp 968 5296
all 5297
all 5298
imp 5299 89
imp 5118 5300
imp 5301 89
spec 5098 17 1134
mp 5118 1134 1134
= 252 4157
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 4155 5309
imp 5310 89
= 127 4157
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 4155 5316
imp 5317 89
imp 5311 5318
imp 3302 5319
= 252 749
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 746 5325
imp 5326 89
imp 5203 5327
imp 1217 5328
all 5329
spec 5330 5 1134
spec 5320 1 5331
mp 968 5332 1134
* 356 780
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 1277 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
imp 5348 5311
imp 3302 5349
imp 4258 5203
imp 1217 5351
all 5352
spec 5353 5 1134
spec 5350 1 5354
mp 968 5355 1134
mp 789 5356 1134
mp 5125 5333 5357
intro 5358
intro 5359
gen 5360
gen 5361
mp 5299 5304 5362
intro 5363
mp 5302 5303 5364
intro 5365
mp 5100 5295 5366
intro 5367
intro 5368
mp 5136 1134 1134
intro 5370
intro 5371
mp 5138 1134 5372
intro 5373
dne 5374
mp 5136 5369 5375
intro 5376
intro 5304
intro 5378
mp 5138 1134 5379
intro 5380
dne 5381
mp 5118 5377 5382
intro 5383
mp 5139 5384 1134
mp 5294 1134 5385
intro 5386
gen 5387
mp 5141 5269 5388
intro 5389
dne 5390
mp 5103 1134 5391
intro 5392
gen 5393
mp 4984 5078 5394
intro 5395
dne 5396
intro 5397
mp 4940 1134 1134
intro 5399
intro 5400
mp 4942 1134 5401
intro 5402
dne 5403
mp 4940 5398 5404
intro 5405
mp 4934 1134 1134
intro 5407
intro 5408
mp 4942 1134 5409
intro 5410
dne 5411
mp 4934 5406 5412
intro 5413
mp 4943 1134 1134
intro 5415
intro 5416
mp 4945 1134 5417
intro 5418
dne 5419
mp 4943 5414 5420
intro 5421
mp 302 1134 1134
intro 5423
intro 5424
mp 4945 1134 5425
intro 5426
dne 5427
mp 302 5422 5428
intro 5429
mp 4946 5430 1134
mp 4978 1134 5431
intro 5432
gen 5433
mp 4948 4965 5434
intro 5435
dne 5436
gen 5437
gen 5438
gen 5439
gen 5440
mp 773 4931 5441
intro 5442
= 169 127
imp 5444 89
all 5445
imp 5446 89
imp 756 5132
imp 5447 5448
all 5449
all 5450
imp 5451 89
all 5452
imp 5453 89
imp 337 5454
all 5455
= 25 17
imp 5457 89
all 5458
imp 5459 89
spec 5455 5 1134
spec 92 5 1134
mp 5460 5461 5462
intro 5463
= 169 618
imp 5465 89
all 5466
imp 5467 89
imp 5468 5448
all 5469
all 5470
imp 5471 89
all 5472
imp 5473 89
imp 480 5474
imp 5455 5475
all 5476
= 2 17
imp 5478 89
all 5479
imp 5480 89
imp 236 708
all 5482
all 5483
imp 5484 89
all 5485
imp 5486 89
imp 5481 5487
ind 5455
= 0 244
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 242 5494
imp 5495 89
imp 3874 5496
imp 236 5497
all 5498
all 5499
spec 5485 0 1134
= 169 17
imp 5502 89
all 5503
imp 5504 89
spec 181 5 1134
= 722 0
imp 5507 89
all 5508
imp 5509 89
imp 97 3311
imp 5510 5511
spec 3324 0 3325
spec 5512 5 5513
mp 236 5514 1134
spec 97 5 1134
mp 5481 5515 5516
mp 5505 5506 5517
intro 5518
dne 5519
intro 5520
intro 5521
gen 5522
gen 5523
mp 5500 5501 5524
intro 5525
intro 5526
mp 5488 5489 5527
mp 337 1134 1134
= 169 620
imp 5530 89
all 5531
imp 5532 89
imp 789 592
imp 5533 5534
all 5535
all 5536
imp 5537 89
all 5538
imp 5539 89
imp 4164 89
all 5541
imp 756 89
all 5543
imp 5544 89
= 780 244
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 242 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
all 5555
spec 393 252 1134
spec 5556 127 5557
spec 5545 5 5558
imp 4235 5210
imp 850 5560
all 5561
all 5562
imp 5563 89
all 5564
imp 5565 89
* 618 252
s 5567
= 169 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 17
= 5 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5327 5210
imp 740 5582
all 5583
all 5584
imp 5585 89
imp 5581 5586
imp 5587 89
imp 5588 89
all 5589
= 289 252
imp 5591 89
all 5592
imp 5593 89
= 59 569
imp 5595 89
all 5596
imp 5597 89
imp 4992 5598
imp 302 5599
all 5600
* 620 569
s 5602
= 169 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 17
= 5 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
= 569 782
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 779 5621
imp 5622 89
= 112 782
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 779 5628
imp 5629 89
imp 5623 5630
imp 968 5631
all 5632
all 5633
imp 5634 89
imp 5616 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 4992 5640
imp 5601 5641
imp 5594 5642
= 289 569
imp 5644 89
all 5645
imp 5646 89
= 59 576
imp 5648 89
all 5649
imp 5650 89
imp 337 5651
imp 302 5652
all 5653
= 5 4758
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 4757 5659
imp 5660 89
= 576 4228
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 4226 5666
imp 5667 89
= 112 4228
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 4226 5673
imp 5674 89
imp 5668 5675
imp 568 5676
all 5677
all 5678
imp 5679 89
imp 5661 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5148 5685
imp 5654 5686
imp 5647 5687
all 5688
= 747 578
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 575 5694
imp 5695 89
imp 5696 592
imp 568 5697
all 5698
all 5699
imp 5700 89
imp 564 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 337 5706
imp 557 5707
imp 550 5708
all 5709
all 5710
spec 608 5 1134
spec 5711 112 5712
spec 5689 17 5713
spec 5643 1 5714
mp 417 5715 1134
= 8 576
imp 5717 89
all 5718
imp 5719 89
imp 5720 5598
imp 302 5721
spec 5722 1 1134
mp 302 5723 1134
= 128 569
imp 5725 89
all 5726
imp 5727 89
= 25 252
imp 5729 89
all 5730
imp 5731 89
imp 4988 108
imp 5732 5733
spec 125 1 1134
spec 124 112 5735
spec 5734 252 5736
mp 421 5737 1134
mp 5728 5738 1134
mp 5148 5724 5739
intro 5740
intro 5741
gen 5742
mp 428 5716 5743
= 3294 127
imp 5745 89
all 5746
imp 5747 89
imp 3307 108
imp 4375 5749
spec 124 569 5735
spec 5750 112 5751
* 618 576
s 5753
= 7 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 5
= 747 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
= 8 747
imp 5768 89
all 5769
imp 5770 89
imp 5767 5771
= 8 780
imp 5773 89
all 5774
imp 5775 89
imp 789 5776
all 5777
= 8 1277
imp 5779 89
all 5780
imp 5781 89
imp 4746 5782
all 5783
all 5784
spec 613 569 1134
spec 5785 252 5786
spec 5778 17 5787
spec 5772 1 5788
mp 4164 5789 1134
mp 5720 5752 5790
mp 5748 5791 1134
mp 421 5744 5792
imp 4258 5630
imp 2059 5794
all 5795
all 5796
imp 5797 89
all 5798
imp 5799 89
spec 5798 1 1134
= 5 252
imp 5802 89
= 722 576
imp 5804 89
all 5805
imp 5806 89
= 569 4859
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 4858 5812
imp 5813 89
= 127 4859
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 4858 5819
imp 5820 89
imp 5814 5821
imp 5807 5822
= 252 4228
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 4226 5828
imp 5829 89
imp 5668 5830
imp 2094 5831
all 5832
spec 5833 5 1134
spec 5823 1 5834
mp 740 5835 1134
* 356 1277
s 5837
= 7 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 5
= 1135 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
imp 5851 5814
imp 5807 5852
imp 4282 5668
imp 2094 5854
all 5855
spec 5856 5 1134
spec 5853 1 5857
mp 740 5858 1134
mp 4235 5859 1134
mp 5327 5836 5860
intro 5861
= 25 569
imp 5863 89
all 5864
imp 5865 89
spec 4378 252 4379
spec 4385 252 4386
mp 850 5868 1134
mp 5866 5867 5869
mp 5803 5870 1134
mp 740 5862 5871
mp 5210 1134 5872
intro 5873
* 6 747
s 5875
= 169 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 17
= 127 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
subst 2244 5 252 1134 2246
* 846 780
s 5891
= 7 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 5
= 1277 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
* 1222 747
s 5906
= 7 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 5
= 127 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
= 619 5892
imp 5921 89
all 5922
imp 5923 89
+ 5897 127
= 1277 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
* 1222 1277
s 5933
= 1221 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 252
= 1135 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
= 7 5934
imp 5948 89
all 5949
imp 5950 89
+ 5939 5
= 1135 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 2974
imp 5947 5960
* 1288 1135
s 5962
= 169 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 17
= 1168 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
= 7 5963
imp 5977 89
all 5978
imp 5979 89
+ 5968 5
= 1168 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 104
imp 5976 5989
all 5990
* 356 1168
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 1348 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 1348 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 104
imp 6006 6019
all 6020
all 6021
= 1423 519
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 517 6027
imp 6028 89
= 1423 674
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 673 6034
imp 6035 89
imp 6036 104
imp 6029 6037
all 6038
all 6039
all 6040
spec 687 780 1134
spec 6041 747 6042
spec 6022 252 6043
spec 5991 112 6044
spec 5961 1 6045
mp 5932 6046 1134
mp 5905 6047 1134
subst 5920 112 1 6048 1134
intro 6049
* 6 1277
s 6051
= 169 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 17
= 1135 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
= 1 569
refl 252
law 6067
subst 6066 252 5 5890 6068
subst 6065 5 252 6069 1134
mp 5905 6050 6070
subst 5889 252 5 5890 6071
mp 5210 1134 6072
intro 6073
mp 5803 5874 6074
intro 6075
dne 6076
intro 6077
intro 6078
gen 6079
gen 6080
mp 5563 5801 6081
intro 6082
intro 6083
mp 5585 1134 1134
intro 6085
intro 6086
mp 5587 1134 6087
intro 6088
dne 6089
mp 5585 6084 6090
intro 6091
mp 5581 1134 1134
intro 6093
intro 6094
mp 5587 1134 6095
intro 6096
dne 6097
mp 5581 6092 6098
intro 6099
mp 5588 6100 1134
mp 5800 1134 6101
intro 6102
gen 6103
mp 5590 5793 6104
intro 6105
dne 6106
mp 5566 1134 6107
intro 6108
gen 6109
mp 5542 5559 6110
intro 6111
dne 6112
mp 5540 1134 6113
intro 6114
gen 6115
mp 5453 5529 6116
intro 6117
dne 6118
intro 6119
= 25 168
imp 6121 89
all 6122
imp 6123 89
imp 186 108
imp 6124 6125
spec 124 193 5735
spec 6126 17 6127
spec 102 1 1134
mp 102 6128 6129
mp 480 6130 1134
mp 337 6120 6131
intro 6132
intro 6133
gen 6134
mp 5477 5528 6135
mp 5456 5464 6136
intro 6137
intro 6138
intro 6139
gen 6140
gen 6141
gen 6142
gen 6143
mp 721 5443 6144
intro 6145
+ 527 5
= 6147 252
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 673 6152
imp 6153 89
+ 527 17
= 6155 252
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 517 6160
imp 6161 89
= 722 5568
imp 6163 89
all 6164
imp 6165 89
* 5568 1
+ 6167 112
= 6168 569
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
= 7 5568
imp 6176 89
all 6177
imp 6178 89
+ 6167 5
= 6180 569
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 2747
imp 6175 6188
* 5603 1
+ 6190 17
= 6191 576
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 5607 6196
imp 6197 89
= 7 5603
imp 6199 89
all 6200
imp 6201 89
+ 6190 5
= 6203 576
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 104
imp 6198 6211
all 6212
= 644 747
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 643 6218
imp 6219 89
= 362 747
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 360 6225
imp 6226 89
imp 6227 104
imp 6220 6228
all 6229
all 6230
spec 663 127 1134
spec 6231 237 6232
spec 6213 5 6233
spec 6189 1 6234
+ 5573 5
= 569 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6179 6241
imp 6242 89
imp 6243 6187
* 571 1
+ 6245 5
= 6246 576
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 575 6251
imp 6252 89
imp 585 6253
all 6254
= 747 244
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 242 6260
imp 6261 89
= 376 747
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 242 6267
imp 6268 89
imp 6262 6269
all 6270
all 6271
spec 668 127 1134
spec 6272 112 6273
spec 6255 17 6274
spec 6244 5 6275
mp 526 6276 1134
mp 6162 6235 6277
spec 6244 1 6275
mp 681 6279 1134
mp 6154 6278 6280
intro 6281
intro 6282
gen 6283
gen 6284
gen 6285
gen 6286
gen 6287
mp 688 6146 6288
intro 6289
mp 242 1134 1134
intro 6291
intro 6292
mp 250 1134 6293
intro 6294
dne 6295
mp 242 1134 6296
mp 248 1134 1134
intro 6298
intro 6299
mp 250 1134 6300
intro 6301
dne 6302
spec 6157 1 1134
* 485 5
+ 6305 17
= 6306 1
= 1 252
refl 127
law 6309
subst 6308 127 244 1134 6310
= 6306 42
= 527 518
spec 66 238 1134
spec 6313 1 6314
refl 376
law 6316
subst 6312 375 243 6315 6317
subst 6307 244 127 6311 6318
mp 377 6304 6319
intro 6320
mp 6159 1134 6321
intro 6322
gen 6323
mp 247 6303 6324
intro 6325
dne 6326
mp 380 6297 6327
intro 6328
intro 6329
gen 6330
gen 6331
gen 6332
gen 6333
mp 669 6290 6334
intro 6335
imp 630 89
all 6337
+ 625 17
= 626 6339
+ 1 127
= 6341 2360
= 127 112
imp 6342 6343
= 2338 13
= 252 5
imp 6345 6346
all 6347
spec 46 112 1134
spec 6348 17 6349
spec 6344 625 6350
+ 3112 127
= 6352 1
= 569 1
* 620 1
+ 6355 112
+ 3112 112
= 6356 6357
imp 337 2747
imp 121 6359
spec 214 5 1134
spec 6360 1 6361
= 722 620
imp 6363 89
all 6364
imp 6365 89
= 619 846
imp 6367 89
all 6368
imp 6369 89
+ 988 112
= 6371 569
+ 6355 127
= 6373 569
imp 6374 204
imp 6372 6375
imp 6370 6376
= 1221 1222
imp 6378 89
all 6379
imp 6380 89
+ 2098 127
= 6382 576
* 846 1
+ 6384 252
= 6385 576
imp 6386 204
imp 6383 6387
imp 6381 6388
all 6389
= 1617 1288
imp 6391 89
all 6392
imp 6393 89
+ 1223 252
= 6395 747
* 1222 1
+ 6397 17
= 6398 747
imp 6399 204
imp 6396 6400
imp 6394 6401
all 6402
all 6403
= 619 1368
imp 6405 89
all 6406
imp 6407 89
+ 1289 112
= 6409 780
* 1288 1
+ 6411 17
= 6412 780
imp 6413 204
imp 6410 6414
imp 6408 6415
all 6416
all 6417
all 6418
= 626 1277
= 629 1277
imp 6421 204
imp 6420 6422
imp 624 6423
all 6424
all 6425
all 6426
all 6427
spec 638 252 1134
spec 6428 127 6429
spec 6419 17 6430
spec 6404 112 6431
spec 6390 1 6432
spec 6377 5 6433
mp 6366 6434 1134
mp 630 6435 1134
mp 627 6436 1134
mp 108 6362 6437
= 1221 846
imp 6439 89
all 6440
imp 6441 89
= 6352 569
= 6356 569
imp 6444 337
imp 6443 6445
imp 6442 6446
= 1617 1222
imp 6448 89
all 6449
imp 6450 89
+ 2098 252
= 6452 576
+ 6384 127
= 6454 576
imp 6455 204
imp 6453 6456
imp 6451 6457
all 6458
= 4445 1288
imp 6460 89
all 6461
imp 6462 89
+ 1223 569
= 6464 747
imp 6465 6400
imp 6463 6466
all 6467
all 6468
spec 6419 112 6430
spec 6469 17 6470
spec 6459 5 6471
spec 6447 1 6472
mp 624 6473 1134
mp 627 6474 1134
mp 630 6475 1134
mp 204 6438 6476
subst 2244 5 1 6477 2246
subst 1952 1 5 6478 1972
refl 6339
law 6480
subst 6358 5 1 6479 6481
= 1 6371
refl 629
law 6484
subst 6483 629 252 1134 6485
subst 6354 629 6339 6482 6486
subst 6353 252 6339 6487 1134
mp 6340 6351 6488
mp 2973 1134 6489
intro 6490
gen 6491
mp 6338 1134 6492
intro 6493
dne 6494
mp 37 1134 6495
intro 6496
gen 6497
mp 647 1134 6498
intro 6499
dne 6500
intro 6501
mp 655 1134 1134
intro 6503
intro 6504
mp 657 1134 6505
intro 6506
dne 6507
mp 655 6502 6508
intro 6509
mp 360 1134 1134
intro 6511
intro 6512
mp 657 1134 6513
intro 6514
dne 6515
mp 360 6510 6516
intro 6517
mp 658 6518 1134
intro 6519
mp 648 1134 1134
intro 6521
intro 6522
mp 650 1134 6523
intro 6524
dne 6525
mp 648 6520 6526
intro 6527
mp 643 1134 1134
intro 6529
intro 6530
mp 650 1134 6531
intro 6532
dne 6533
mp 643 6528 6534
intro 6535
mp 651 6536 1134
intro 6537
intro 6538
gen 6539
gen 6540
gen 6541
gen 6542
mp 664 6336 6543
intro 6544
s 6352
+ 6546 1
= 6547 6352
imp 6548 89
all 6549
imp 6550 89
spec 181 626 1134
+ 6371 1
= 6553 6352
imp 6554 89
all 6555
imp 6556 89
= 6547 6371
imp 6558 89
all 6559
imp 6560 89
+ 3482 252
s 6562
+ 6563 1
* 846 17
+ 6565 127
= 6564 6566
imp 6567 89
all 6568
imp 6569 89
+ 6566 1
= 6571 5
imp 6572 89
all 6573
imp 6574 89
= 6564 5
imp 6576 89
all 6577
imp 6578 89
imp 6575 6579
imp 6570 6580
* 1222 127
+ 6582 569
s 6583
+ 6584 1
= 6585 17
imp 6586 89
all 6587
imp 6588 89
= 6585 5
imp 6590 89
all 6591
imp 6592 89
imp 108 6593
imp 6589 6594
all 6595
s 626
spec 125 6597 1134
spec 6596 629 6598
spec 6581 626 6599
+ 3112 620
+ 6601 1
= 6602 6371
imp 6603 89
all 6604
imp 6605 89
= 6547 6601
imp 6607 89
all 6608
imp 6609 89
+ 3482 846
= 6564 6611
imp 6612 89
all 6613
imp 6614 89
+ 6611 1
= 6616 5
imp 6617 89
all 6618
imp 6619 89
imp 6620 6579
imp 6615 6621
+ 625 618
spec 6596 6623 6598
spec 6622 629 6624
+ 3112 618
+ 6626 1
= 6627 6601
imp 6628 89
all 6629
imp 6630 89
= 6547 6626
imp 6632 89
all 6633
imp 6634 89
+ 3482 620
= 6564 6636
imp 6637 89
all 6638
imp 6639 89
+ 6636 1
= 6641 5
imp 6642 89
all 6643
imp 6644 89
imp 6645 6579
imp 6640 6646
+ 625 356
spec 6596 6648 6598
spec 6647 6623 6649
= 6597 6648
= 6546 1
imp 6652 6579
spec 110 6597 1134
spec 6653 6648 6654
= 1 6626
addS 625 112
law 6657
refl 6648
law 6659
subst 6656 6648 6597 6658 6660
mp 6651 6655 6661
mp 6635 6650 6662
+ 3112 1
= 6664 3112
imp 6665 89
all 6666
imp 6667 89
+ 3482 1
= 6669 3482
imp 6670 89
all 6671
imp 6672 89
= 1221 5
imp 6674 89
all 6675
imp 6676 89
+ 3482 5
= 6641 6678
imp 6679 89
all 6680
imp 6681 89
imp 6677 6682
imp 6673 6683
+ 6582 1
= 6685 6582
imp 6686 89
all 6687
imp 6688 89
+ 6582 17
+ 6690 1
+ 6582 5
= 6691 6692
imp 6693 89
all 6694
imp 6695 89
imp 108 6696
imp 6689 6697
all 6698
+ 4559 1
= 6700 112
imp 6701 89
all 6702
imp 6703 89
+ 4559 17
+ 6705 1
= 6706 135
imp 6707 89
all 6708
imp 6709 89
imp 108 6710
imp 6704 6711
all 6712
all 6713
spec 144 625 1134
spec 6714 625 6715
spec 6699 356 6716
spec 6684 618 6717
spec 92 625 1134
mp 6668 6718 6719
mp 624 6720 1134
mp 6631 6663 6721
mp 6610 6625 6722
+ 988 1
= 6724 6371
imp 6725 89
all 6726
imp 6727 89
= 6602 988
imp 6729 89
all 6730
imp 6731 89
= 6616 6565
imp 6733 89
all 6734
imp 6735 89
+ 6565 1
= 6737 5
imp 6738 89
all 6739
imp 6740 89
imp 6741 6620
imp 6736 6742
+ 6582 1222
+ 6744 1
= 6745 17
imp 6746 89
all 6747
imp 6748 89
= 6745 5
imp 6750 89
all 6751
imp 6752 89
imp 108 6753
imp 6749 6754
all 6755
spec 125 6623 1134
spec 6756 628 6757
spec 6743 629 6758
* 620 168
+ 6760 1
= 6761 988
imp 6762 89
all 6763
imp 6764 89
= 6602 6760
imp 6766 89
all 6767
imp 6768 89
* 846 356
= 6616 6770
imp 6771 89
all 6772
imp 6773 89
+ 6770 1
= 6775 5
imp 6776 89
all 6777
imp 6778 89
imp 6779 6620
imp 6774 6780
* 618 6
spec 6756 6782 6757
spec 6781 628 6783
= 6623 6782
= 6601 1
imp 6786 6620
spec 110 6623 1134
spec 6787 6782 6788
= 1 6760
mulS 618 5
law 6791
refl 6782
law 6793
subst 6790 6782 6623 6792 6794
mp 6785 6789 6795
mp 6769 6784 6796
= 6775 2098
imp 6798 89
all 6799
imp 6800 89
imp 3311 6801
imp 3481 6802
= 4445 1222
imp 6804 89
all 6805
imp 6806 89
* 1222 17
+ 6808 1
= 6809 1223
imp 6810 89
all 6811
imp 6812 89
imp 108 6813
imp 6807 6814
all 6815
= 4458 112
imp 6817 89
all 6818
imp 6819 89
* 1288 17
+ 6821 1
= 6822 148
imp 6823 89
all 6824
imp 6825 89
imp 108 6826
imp 6820 6827
all 6828
all 6829
spec 157 618 1134
spec 6830 618 6831
spec 6816 6 6832
spec 6803 1 6833
mp 3477 6834 3515
mp 186 6835 1134
mp 6765 6797 6836
mp 6732 6759 6837
= 629 629
spec 6726 17 1134
mp 6839 6840 6485
intro 6841
mp 6728 6838 6842
mp 6606 6723 6843
mp 6561 6600 6844
= 629 626
= 6371 1
imp 6847 6575
spec 110 629 1134
spec 6848 626 6849
= 1 6352
refl 626
law 6852
subst 6851 626 252 1134 6853
subst 6847 252 626 6854 1134
mp 6846 6850 6855
mp 6557 6845 6856
mp 6551 6552 6857
intro 6858
imp 204 89
spec 616 1 1134
spec 615 5 6861
mp 6860 6862 1134
mp 186 6859 6863
intro 6864
dne 6865
intro 6866
intro 6867
intro 6868
gen 6869
gen 6870
gen 6871
gen 6872
gen 6873
gen 6874
mp 639 6545 6875
intro 6876
imp 1952 89
spec 210 1 1134
spec 209 5 6879
imp 345 337
spec 206 5 1134
spec 6881 1 6882
mp 200 6883 1134
mp 204 6880 6884
imp 2747 121
spec 110 5 1134
spec 6886 1 6887
subst 1952 1 5 1134 1972
mp 104 6888 6889
mp 108 1134 6890
intro 6891
mp 6878 6885 6892
intro 6893
gen 6894
gen 6895
mp 617 6877 6896
intro 6897
+ 5 243
= 6899 127
spec 5730 243 1134
* 5 485
+ 17 6902
= 6903 1
= 25 42
spec 15 5 1134
spec 6905 243 6906
subst 6904 244 127 6311 6907
mp 6900 6901 6908
intro 6909
mp 5732 1134 6910
intro 6911
gen 6912
mp 247 6303 6913
intro 6914
dne 6915
intro 6916
gen 6917
gen 6918
gen 6919
gen 6920
mp 614 6898 6921
intro 6922
= 7 127
imp 6924 89
all 6925
imp 6926 89
* 6 252
s 6928
* 6929 1
* 5568 17
s 6931
= 6930 6932
imp 6933 89
all 6934
imp 6935 89
imp 6927 6936
all 6937
imp 6938 89
all 6939
imp 204 425
imp 302 6941
all 6942
* 6 569
s 6944
* 6945 1
* 4151 17
s 6947
= 6946 6948
imp 6949 89
all 6950
imp 6951 89
imp 480 6952
all 6953
imp 6954 89
all 6955
imp 6956 89
imp 6943 6957
imp 417 6958
spec 499 17 1134
spec 6959 5 6960
mp 550 6961 1134
mp 557 6962 1134
+ 5573 112
= 5 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6166 6969
imp 6970 89
imp 756 5210
imp 740 6972
all 6973
all 6974
imp 6975 89
imp 6971 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
s 6305
* 484 252
+ 6983 17
* 6982 6984
+ 252 6985
= 6986 519
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 517 6991
imp 6992 89
* 5603 112
s 6994
* 5602 576
+ 6996 127
* 6995 6997
+ 576 6998
= 6999 578
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 575 7004
imp 7005 89
imp 585 7006
imp 568 7007
all 7008
all 7009
imp 7010 89
imp 6993 7011
imp 7012 89
s 375
* 237 127
+ 7015 5
* 7014 7016
+ 127 7017
spec 6979 7018 1134
= 25 484
imp 7020 89
all 7021
imp 7022 89
imp 121 4384
spec 175 5 1134
spec 7024 237 7025
= 128 484
imp 7027 89
all 7028
imp 7029 89
= 25 127
imp 7031 89
all 7032
imp 7033 89
= 113 252
imp 7035 89
all 7036
imp 7037 89
imp 4988 121
imp 7038 7039
= 128 17
imp 7041 89
all 7042
imp 7043 89
imp 108 692
imp 7044 7045
all 7046
spec 125 5 1134
spec 7047 112 7048
spec 7040 237 7049
mp 7034 7050 1134
+ 4049 1
= 7052 484
imp 7053 89
all 7054
imp 7055 89
= 128 4049
imp 7057 89
all 7058
imp 7059 89
* 51 252
= 2337 7061
imp 7062 89
all 7063
imp 7064 89
+ 7061 1
= 7066 5
imp 7067 89
all 7068
imp 7069 89
imp 7070 4988
imp 7065 7071
= 2349 17
imp 7073 89
all 7074
imp 7075 89
imp 108 4999
imp 7076 7077
all 7078
spec 125 112 1134
spec 7079 3610 7080
spec 7072 237 7081
= 112 3610
imp 2974 4988
spec 110 112 1134
spec 7084 3610 7085
= 1 4049
spec 56 112 1134
refl 3610
law 7089
subst 7087 3610 112 7088 7090
mp 7083 7086 7091
mp 7060 7082 7092
= 128 127
imp 7094 89
all 7095
imp 7096 89
= 289 356
imp 7098 89
all 7099
imp 7100 89
= 289 618
imp 7102 89
all 7103
imp 7104 89
= 7066 625
imp 7106 89
all 7107
imp 7108 89
imp 4988 7109
imp 7105 7110
= 289 620
imp 7112 89
all 7113
imp 7114 89
+ 3198 1
= 7116 988
imp 7117 89
all 7118
imp 7119 89
imp 108 7120
imp 7115 7121
all 7122
= 7116 148
imp 7124 89
all 7125
imp 7126 89
imp 108 7127
imp 550 7128
all 7129
all 7130
spec 157 51 1134
spec 7131 168 7132
spec 7123 112 7133
spec 7111 112 7134
spec 293 17 1134
mp 7101 7135 7136
spec 92 112 1134
mp 7097 7137 7138
mp 7056 7093 7139
mp 7030 7051 7140
mp 7023 7026 7141
mp 517 1134 7142
* 1 7016
+ 7144 127
* 7145 238
+ 7146 5
= 7018 7147
spec 6988 7145 1134
s 527
* 7150 6984
+ 252 7151
* 1 6984
+ 7153 252
* 7154 485
+ 7155 17
= 7152 7156
s 6167
* 5567 569
+ 7159 5
* 7158 7160
+ 569 7161
* 1 7160
+ 7163 569
* 7164 5568
+ 7165 5
= 7162 7166
all 7167
s 6190
* 5602 17
+ 7170 5
* 7169 7171
+ 17 7172
* 1 7171
+ 7174 17
* 7175 5603
+ 7176 5
= 7173 7177
all 7178
all 7179
spec 512 237 1134
spec 7180 127 7181
spec 7168 5 7182
spec 7157 1 7183
mp 7148 7149 7184
intro 7185
mp 6990 7143 7186
intro 7187
mp 6993 1134 7188
= 6245 6998
imp 7190 89
all 7191
imp 7192 89
* 4721 1
= 7194 5
imp 7195 89
all 7196
imp 7197 89
+ 747 5
= 7199 4758
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 4757 7204
imp 7205 89
imp 7198 7206
imp 4765 7207
+ 7159 112
* 6932 7209
= 169 4767
imp 7211 89
all 7212
imp 7213 89
+ 4772 17
= 780 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
* 4767 1
= 7223 5
imp 7224 89
all 7225
imp 7226 89
+ 780 5
= 7228 7215
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7214 7233
imp 7234 89
imp 7227 7235
imp 7222 7236
all 7237
= 169 5335
imp 7239 89
all 7240
imp 7241 89
+ 5340 17
= 1277 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
* 5335 1
= 7251 5
imp 7252 89
all 7253
imp 7254 89
+ 1277 5
= 7256 7243
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7242 7261
imp 7262 89
imp 7255 7263
imp 7250 7264
all 7265
all 7266
= 1135 519
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 517 7272
imp 7273 89
+ 1135 5
= 7275 519
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 517 7280
imp 7281 89
imp 531 7282
imp 7274 7283
all 7284
all 7285
all 7286
spec 545 569 1134
spec 7287 252 7288
spec 7267 5 7289
spec 7238 1 7290
spec 7208 7210 7291
mp 585 7292 1134
= 6245 6995
imp 7294 89
all 7295
imp 7296 89
* 846 576
s 7298
* 7299 127
s 7300
= 7194 7301
imp 7302 89
all 7303
imp 7304 89
* 7301 5
= 7194 7306
imp 7307 89
all 7308
imp 7309 89
imp 7305 7310
= 7223 17
imp 7312 89
all 7313
imp 7314 89
= 7223 69
imp 7316 89
all 7317
imp 7318 89
imp 7315 7319
all 7320
spec 322 6929 1134
spec 7321 6932 7322
spec 7311 7209 7323
= 7 569
imp 7325 89
all 7326
imp 7327 89
* 6 576
s 7329
* 7330 1
= 7331 7301
imp 7332 89
all 7333
imp 7334 89
imp 7328 7335
spec 7336 5 1134
mp 568 7337 1134
mp 7297 7324 7338
mp 7193 7293 7339
intro 7340
intro 7341
gen 7342
gen 7343
mp 7010 7189 7344
intro 7345
mp 7013 7019 7346
intro 7347
mp 6981 1134 7348
intro 7349
gen 7350
mp 6940 6963 7351
intro 7352
dne 7353
intro 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
gen 7360
mp 609 6923 7361
intro 7362
mp 517 1134 1134
intro 7364
intro 7365
mp 525 1134 7366
intro 7367
dne 7368
mp 517 1134 7369
mp 523 1134 1134
intro 7371
intro 7372
mp 525 1134 7373
intro 7374
dne 7375
+ 569 17
= 7377 6964
imp 7378 89
all 7379
imp 7380 89
= 6167 17
imp 7382 89
all 7383
+ 576 112
+ 5608 127
= 7385 7386
imp 7387 89
all 7388
imp 7389 89
* 8 5568
+ 7391 112
= 7377 7392
spec 7388 8 1134
* 18 5603
+ 7395 127
= 2360 7396
* 5 5568
+ 7398 112
= 1 576
refl 569
law 7401
subst 7400 569 7399 1134 7402
* 17 5603
+ 7404 127
+ 7405 1
= 7406 7396
* 5603 5
= 1 7408
refl 6167
law 7410
subst 7409 6167 17 1134 7411
subst 2977 17 6167 7412 2985
+ 7405 7408
= 7414 1
* 127 252
* 1 7416
* 5 7416
+ 253 112
+ 7418 7419
+ 5 7420
+ 2049 7421
+ 7417 7422
+ 1 7423
= 1 7396
= 7396 1
+ 7418 253
+ 5 7427
+ 2049 7428
+ 7417 7429
+ 1 7430
+ 7431 112
* 252 569
* 5 7433
* 17 7433
+ 7435 2975
+ 17 7436
+ 894 7437
+ 7434 7438
+ 5 7439
+ 7440 127
= 7441 1
+ 7430 112
+ 1 7443
+ 7439 127
+ 5 7445
= 7446 8
= 7445 1
+ 7429 112
+ 7417 7449
+ 7438 127
+ 7434 7451
+ 7434 1
= 7452 7453
= 7451 1
+ 7428 112
+ 2049 7456
+ 7437 127
+ 894 7458
+ 894 1
= 7459 7460
= 7458 1
+ 7427 112
+ 5 7463
+ 7436 127
+ 17 7465
= 7466 25
+ 7436 1
+ 2975 1
+ 7435 7469
= 7468 7470
* 569 576
* 112 7472
+ 7473 5
+ 7474 1
+ 7473 8
= 7475 7476
all 7477
spec 23 7418 1134
spec 7478 253 7479
spec 7471 112 7480
refl 7464
law 7482
subst 7467 7463 7420 7481 7483
+ 7437 1
+ 17 7468
= 7485 7486
+ 112 8
= 159 7488
all 7489
spec 23 5 1134
spec 7490 7427 7491
spec 7487 112 7492
subst 7462 7464 7421 7484 7493
refl 7457
law 7495
subst 7461 7456 7421 7494 7496
+ 7438 1
+ 894 7485
= 7498 7499
* 17 576
+ 7501 5
+ 7502 1
+ 7501 8
= 7503 7504
all 7505
spec 23 2049 1134
spec 7506 7428 7507
spec 7500 112 7508
subst 7455 7457 7422 7497 7509
refl 7450
law 7511
subst 7454 7449 7422 7510 7512
+ 7439 1
+ 7434 7498
= 7514 7515
* 17 7472
+ 7517 5
+ 7518 1
+ 7517 8
= 7519 7520
all 7521
spec 23 7417 1134
spec 7522 7429 7523
spec 7516 112 7524
subst 7448 7450 7423 7513 7525
refl 7444
law 7527
subst 7447 7443 7423 7526 7528
+ 7440 1
+ 5 7514
= 7530 7531
spec 23 1 1134
spec 22 7430 7533
spec 7532 112 7534
subst 7442 7444 7424 7529 7535
= 7396 6341
= 7395 1
+ 7416 252
+ 51 7539
* 13 7540
+ 5 17
+ 7433 569
+ 51 7543
* 7542 7544
= 7545 1
+ 7417 2049
+ 1 7547
+ 7548 7428
+ 7434 894
+ 5 7550
+ 7551 7437
= 7552 1
+ 7547 7428
+ 1 7554
+ 7550 7437
+ 5 7556
= 7557 8
+ 7550 1
+ 7434 7460
= 7559 7560
spec 7522 2049 7523
spec 7561 7428 7562
refl 7555
law 7564
subst 7558 7554 7430 7563 7565
+ 7551 1
+ 5 7559
= 7567 7568
spec 22 7547 7533
spec 7569 7428 7570
subst 7553 7555 7431 7566 7571
* 1 7540
* 5 7540
+ 7573 7574
* 5 7544
* 17 7544
+ 7576 7577
= 7578 1
+ 7548 7574
+ 7551 7577
= 7581 7567
= 7577 1
* 5 51
* 5 7539
+ 7584 7585
* 17 51
* 17 7543
+ 7587 7588
= 7589 1
+ 5 7585
+ 17 7588
= 7592 25
+ 7433 1
* 17 7594
+ 7435 70
= 7595 7596
* 112 8
+ 148 311
= 7598 7599
all 7600
spec 74 5 1134
spec 7601 7416 7602
spec 7597 252 7603
refl 7591
law 7605
subst 7593 7585 7427 7604 7606
+ 1 7588
= 7589 7608
refl 7586
law 7610
subst 7609 7584 5 1974 7611
subst 7590 7591 7428 7607 7612
* 17 289
+ 7587 70
= 7614 7615
spec 7601 51 7602
spec 7616 7539 7617
subst 7583 7586 7428 7613 7618
refl 7580
law 7620
subst 7582 7574 7428 7619 7621
+ 1 7577
= 7578 7623
= 7576 1
* 1 7539
+ 52 7626
* 5 7543
+ 7584 7628
= 7629 1
+ 1 7626
+ 5 7628
= 7632 8
* 5 7594
+ 7434 59
= 7634 7635
spec 74 1 1134
spec 73 7416 7637
spec 7636 252 7638
refl 7631
law 7640
subst 7633 7626 7547 7639 7641
+ 1 7628
= 7629 7643
spec 53 1 1134
refl 7627
law 7646
subst 7644 52 1 7645 7647
subst 7630 7631 7548 7642 7648
* 5 289
+ 7584 59
= 7650 7651
spec 73 51 7637
spec 7652 7539 7653
subst 7625 7627 7548 7649 7654
refl 7575
law 7656
subst 7624 7573 7548 7655 7657
subst 7579 7580 7549 7622 7658
* 7542 1
+ 59 70
= 7660 7661
spec 80 1 1134
spec 79 5 7663
spec 7662 7540 7664
subst 7546 7575 7549 7659 7665
subst 7546 7549 7431 7572 7666
* 13 5568
* 7542 5603
= 7669 7660
= 5603 1
+ 7539 51
+ 7543 51
= 7673 1
+ 51 252
+ 7416 7675
+ 7433 289
+ 51 7594
= 7677 7678
+ 7472 8
+ 7472 1
+ 5 7681
= 7680 7682
all 7683
spec 34 7416 1134
spec 7684 51 7685
spec 7679 252 7686
+ 7416 2403
+ 569 51
+ 7433 7689
= 7690 7594
+ 1 569
= 2349 7692
spec 15 252 1134
spec 7693 51 7694
refl 7688
law 7696
subst 7691 2403 7675 7695 7697
+ 7543 1
+ 7433 2349
= 7699 7700
+ 7472 5
+ 7702 1
= 7703 7680
all 7704
spec 23 7416 1134
spec 7705 252 7706
spec 7701 51 7707
subst 7674 7688 7676 7698 7708
subst 7674 7676 7540 7687 7709
s 7539
= 1 7673
+ 7539 0
s 7713
+ 7543 0
s 7715
= 7716 193
add0 7539
law 7718
refl 7714
law 7720
subst 7717 7713 7539 7719 7721
addS 7539 0
law 7723
subst 7674 7714 7711 7722 7724
refl 7672
law 7726
subst 7712 7672 7711 7725 7727
= 5603 193
= 5602 1
* 2389 252
* 7675 569
= 7732 1
+ 252 7416
spec 7693 7416 7694
+ 7061 7416
* 51 569
+ 7737 7433
+ 1 7433
= 7738 7739
spec 56 252 1134
refl 7736
law 7742
subst 7740 7061 252 7741 7743
* 7675 1
+ 55 1209
= 7745 7746
+ 51 5
* 7748 1
+ 55 59
= 7749 7750
all 7751
spec 80 51 1134
spec 7752 127 7753
spec 7747 252 7754
subst 7733 7736 7734 7744 7755
subst 7733 7734 7539 7735 7756
= 5602 2125
= 620 1
= 1 2403
= 2403 1
+ 127 0
s 7762
= 1882 193
add0 127
law 7765
refl 7763
law 7767
subst 7764 7762 127 7766 7768
addS 127 0
law 7770
subst 7761 7763 618 7769 7771
refl 2401
law 7773
subst 7760 2401 618 7772 7774
subst 7759 2401 2389 2406 7775
refl 5567
law 7777
subst 7758 618 2389 7776 7778
subst 7730 7731 7539 7757 7779
refl 5568
law 7781
subst 7729 5567 7539 7780 7782
subst 7671 7711 7672 7728 7783
subst 7671 7672 7540 7710 7784
refl 7668
law 7786
subst 7670 5568 7540 7785 7787
= 7395 5608
spec 6905 1 6906
refl 7391
law 7791
subst 7789 8 13 7790 7792
subst 7538 7668 7541 7788 7793
subst 7538 7541 7431 7667 7794
refl 7392
law 7796
subst 7537 7391 7431 7795 7797
subst 7426 7432 7424 7536 7798
subst 7425 7392 7424 7799 7797
+ 7421 7548
+ 2975 127
+ 7435 7802
+ 17 7803
+ 7804 7551
= 7805 1
+ 2049 7420
+ 7417 7807
+ 1 7808
+ 5 7809
+ 894 7803
+ 7434 7811
+ 5 7812
+ 17 7813
= 7814 1
+ 5 7808
+ 1 7816
+ 17 7812
+ 5 7818
= 7819 8
= 7818 1
+ 5 7807
+ 7417 7822
+ 17 7811
+ 7434 7824
= 7825 7453
+ 17 7460
+ 894 25
= 7827 7828
+ 5 113
= 7488 7830
all 7831
spec 34 5 1134
spec 7832 2049 7833
spec 7829 7420 7834
refl 7823
law 7836
subst 7826 7822 7422 7835 7837
+ 17 7453
+ 7434 25
= 7839 7840
spec 7832 7417 7833
spec 7841 7807 7842
subst 7821 7823 7423 7838 7843
refl 7817
law 7845
subst 7820 7816 7423 7844 7846
spec 7832 1 7833
spec 32 7808 7848
subst 7815 7817 7424 7847 7849
+ 7420 7548
+ 5 7851
+ 7803 7551
+ 17 7853
= 7854 25
= 7853 1
+ 2049 7419
+ 7417 7857
+ 1 7858
+ 7418 7859
+ 894 7802
+ 7434 7861
+ 5 7862
+ 7435 7863
= 7864 1
+ 7418 7858
+ 1 7866
+ 7435 7862
+ 5 7868
= 7869 8
= 7868 1
+ 7418 7857
+ 7417 7872
+ 7435 7861
+ 7434 7874
= 7875 7453
+ 7435 7460
+ 7435 1
+ 894 7878
= 7877 7879
+ 7473 1
+ 5 7881
= 7476 7882
all 7883
spec 34 7418 1134
spec 7884 2049 7885
spec 7880 7419 7886
refl 7873
law 7888
subst 7876 7872 7807 7887 7889
+ 7435 7453
+ 7434 7878
= 7891 7892
spec 7884 7417 7885
spec 7893 7857 7894
subst 7871 7873 7808 7890 7895
refl 7867
law 7897
subst 7870 7866 7808 7896 7898
+ 7435 8
+ 5 7878
= 7900 7901
spec 7884 1 7885
spec 7902 7858 7903
subst 7865 7867 7809 7899 7904
+ 7419 7548
+ 7418 7906
+ 7802 7551
+ 7435 7908
= 7909 7878
= 7908 1
+ 2049 112
+ 7417 7912
+ 1 7913
+ 253 7914
+ 894 127
+ 7434 7916
+ 5 7917
+ 2975 7918
= 7919 1
+ 253 7913
+ 1 7921
+ 2975 7917
+ 5 7923
= 7924 8
= 7923 1
+ 253 7912
+ 7417 7927
+ 2975 7916
+ 7434 7929
= 7930 7453
+ 2975 7460
+ 894 7469
= 7932 7933
+ 3761 8
+ 3761 1
+ 5 7936
= 7935 7937
all 7938
spec 34 253 1134
spec 7939 2049 7940
spec 7934 112 7941
refl 7928
law 7943
subst 7931 7927 7857 7942 7944
+ 2975 7453
+ 7434 7469
= 7946 7947
spec 7939 7417 7940
spec 7948 7912 7949
subst 7926 7928 7858 7945 7950
refl 7922
law 7952
subst 7925 7921 7858 7951 7953
+ 2975 8
+ 5 7469
= 7955 7956
spec 7939 1 7940
spec 7957 7913 7958
subst 7920 7922 7859 7954 7959
+ 112 7548
+ 253 7961
+ 127 7551
+ 2975 7963
= 7964 7469
= 7963 1
+ 112 7547
+ 1 7967
+ 127 7550
+ 5 7969
= 7970 8
= 7969 1
+ 112 2049
+ 7417 7973
+ 127 894
+ 7434 7975
= 7976 7453
= 128 6341
spec 15 112 1134
spec 7978 2049 7979
refl 7974
law 7981
subst 7977 7973 7912 7980 7982
+ 127 7453
+ 7434 128
= 7984 7985
+ 252 8
+ 5 2337
= 7987 7988
all 7989
spec 34 112 1134
spec 7990 7417 7991
spec 7986 2049 7992
subst 7972 7974 7913 7983 7993
refl 7968
law 7995
subst 7971 7967 7913 7994 7996
spec 7990 1 7991
spec 2396 7547 7998
subst 7966 7968 7914 7997 7999
refl 7962
law 8001
subst 7965 7961 7914 8000 8002
+ 7802 1
+ 2975 128
= 8004 8005
+ 3761 5
+ 8007 1
= 8008 7935
all 8009
spec 23 253 1134
spec 8010 112 8011
spec 8006 7548 8012
subst 7911 7962 7915 8003 8013
subst 7911 7915 7859 7960 8014
refl 7907
law 8016
subst 7910 7906 7859 8015 8017
+ 7803 1
+ 7435 8004
= 8019 8020
spec 7478 7419 7479
spec 8021 7548 8022
subst 7856 7907 7860 8018 8023
subst 7856 7860 7809 7905 8024
refl 7852
law 8026
subst 7855 7851 7809 8025 8027
+ 7804 1
+ 17 8019
= 8029 8030
spec 7490 7420 7491
spec 8031 7548 8032
subst 7806 7852 7810 8028 8033
subst 7806 7810 7424 7850 8034
+ 7421 6167
+ 7804 7408
= 8037 8029
= 7408 1
* 7540 1
* 7544 5
= 8041 1
* 7539 1
+ 55 8043
* 7543 5
+ 218 8045
= 8046 1
+ 1 8043
+ 5 8045
= 8049 8
= 8045 1
* 7416 1
+ 8052 1209
* 7433 5
* 569 5
+ 8054 8055
= 8056 1
+ 7417 1209
+ 7434 8055
= 8059 7453
* 569 1
= 8061 2125
spec 66 252 1134
spec 8062 1 8063
refl 8058
law 8065
subst 8060 1209 2049 8064 8066
+ 1 8055
= 8056 8068
= 8054 1
* 127 2049
* 252 894
= 8072 1
* 2263 252
* 253 1
* 5 1209
= 8075 8076
spec 85 127 2259
spec 8077 252 8078
* 1204 252
* 2274 569
= 8081 2125
= 1209 2049
spec 66 127 1134
spec 8083 1 8084
refl 8080
law 8086
subst 8082 1204 2263 8085 8087
= 1 8081
* 8055 1
* 569 59
= 8090 8091
all 8092
spec 86 127 1134
spec 8093 1 8094
spec 2277 252 8095
subst 8089 8080 8071 8096 8087
subst 8073 8080 8074 8088 8097
subst 8073 8074 7417 8079 8098
* 127 1209
* 252 8055
= 8101 1209
refl 8100
law 8103
subst 8102 1209 2049 8064 8104
* 7433 1
* 252 8061
= 8106 8107
spec 8093 252 8094
spec 8108 1 8109
subst 8070 8100 8071 8105 8110
subst 8070 8071 7417 8099 8111
refl 8053
law 8113
subst 8069 8052 7417 8112 8114
subst 8057 8058 7547 8067 8115
* 7543 1
+ 8106 8061
= 8117 8118
* 7702 1
* 7472 1
+ 8121 59
= 8120 8122
all 8123
spec 80 7416 1134
spec 8124 252 8125
spec 8119 1 8126
subst 8051 8053 7547 8116 8127
refl 8048
law 8129
subst 8050 8043 7547 8128 8130
+ 1 8045
= 8046 8132
spec 56 1 1134
refl 8044
law 8135
subst 8133 55 1 8134 8136
subst 8047 8048 7548 8131 8137
* 7544 1
+ 55 8117
= 8139 8140
spec 7752 7539 7753
spec 8141 1 8142
subst 8042 8044 7548 8138 8143
= 7408 64
subst 8145 5568 7540 7785 7411
subst 8039 8040 7548 8144 8146
refl 8036
law 8148
subst 8038 6167 7548 8147 8149
+ 1 7408
= 7414 8151
= 7405 1
= 7405 6341
= 7404 1
= 7404 70
refl 7398
law 8157
subst 8156 5568 7540 7785 8158
subst 8155 7574 7428 7619 8159
refl 7399
law 8161
subst 8154 7398 7428 8160 8162
subst 8153 7456 7421 7494 8163
+ 7399 6167
refl 8165
law 8166
subst 8152 7399 7421 8164 8167
subst 7415 8036 7801 8150 8168
subst 7415 7801 7424 8035 8169
subst 7415 7424 7392 7800 8170
subst 7407 6167 17 7413 8171
subst 7397 7399 569 7403 8172
mp 7393 7394 8173
intro 8174
mp 7390 1134 8175
intro 8176
gen 8177
mp 7384 1134 8178
intro 8179
dne 8180
mp 7381 1134 8181
intro 8182
gen 8183
mp 522 7376 8184
intro 8185
dne 8186
mp 536 7370 8187
intro 8188
intro 8189
intro 8190
gen 8191
gen 8192
gen 8193
gen 8194
gen 8195
mp 546 7363 8196
intro 8197
+ 1878 17
* 723 8199
+ 112 8200
= 8201 1
* 5 112
* 1 8203
* 17 112
* 1 8205
* 112 112
* 17 8207
* 1 8208
+ 17 8205
+ 5 8210
+ 8209 8211
+ 8206 8212
+ 8204 8213
+ 64 8214
* 5 8199
+ 8216 112
* 8217 618
+ 8218 17
= 1 8219
= 8219 1
+ 8209 8210
+ 8206 8222
+ 8204 8223
+ 64 8224
+ 8225 5
* 5 17
* 5 3900
* 112 127
* 5 8229
* 127 127
* 112 8231
* 5 8232
+ 112 8229
+ 8233 8234
+ 8230 8235
+ 8228 8236
+ 8227 8237
+ 8238 17
= 8239 1
+ 8224 5
+ 64 8241
+ 8237 17
+ 8227 8243
+ 8227 1
= 8244 8245
= 8243 1
+ 8223 5
+ 8204 8248
+ 8236 17
+ 8228 8250
+ 8228 1
= 8251 8252
= 8250 1
+ 8222 5
+ 8206 8255
+ 8235 17
+ 8230 8257
+ 8230 1
= 8258 8259
= 8257 1
+ 8210 5
+ 8209 8262
+ 8234 17
+ 8233 8264
+ 8233 1
= 8265 8266
= 8264 1
+ 5 8205
+ 17 8269
+ 112 25
+ 17 113
= 8271 8272
spec 2397 5 2398
spec 8273 8205 8274
+ 8205 5
+ 17 8276
+ 8229 17
+ 112 8278
= 8279 113
+ 8229 1
+ 1 8229
= 8281 8282
spec 15 8205 1134
spec 8283 5 8284
refl 8277
law 8286
subst 8280 8276 8269 8285 8287
+ 8234 1
+ 112 8281
= 8289 8290
spec 2416 8205 2417
spec 8291 5 8292
subst 8268 8277 8270 8288 8293
subst 8268 8270 8211 8275 8294
refl 8263
law 8296
subst 8267 8262 8211 8295 8297
+ 8235 1
+ 8233 8289
= 8299 8300
* 252 252
* 127 8302
* 17 8303
+ 8304 5
+ 8305 1
+ 8304 8
= 8306 8307
all 8308
spec 23 8209 1134
spec 8309 8210 8310
spec 8301 5 8311
subst 8261 8263 8212 8298 8312
refl 8256
law 8314
subst 8260 8255 8212 8313 8315
+ 8236 1
+ 8230 8299
= 8317 8318
* 17 7416
+ 8320 5
+ 8321 1
+ 8320 8
= 8322 8323
all 8324
spec 23 8206 1134
spec 8325 8222 8326
spec 8319 5 8327
subst 8254 8256 8213 8316 8328
refl 8249
law 8330
subst 8253 8248 8213 8329 8331
+ 8237 1
+ 8228 8317
= 8333 8334
* 17 854
+ 8336 5
+ 8337 1
+ 8336 8
= 8338 8339
all 8340
spec 23 8204 1134
spec 8341 8223 8342
spec 8335 5 8343
subst 8247 8249 8214 8332 8344
refl 8242
law 8346
subst 8246 8241 8214 8345 8347
+ 8238 1
+ 8227 8333
= 8349 8350
+ 8276 1
+ 8205 8
= 8352 8353
all 8354
spec 23 64 1134
spec 8355 8224 8356
spec 8351 5 8357
subst 8240 8242 8215 8348 8358
= 8219 42
= 8218 1
+ 8206 17
+ 64 8362
* 8363 2331
+ 8230 112
+ 8227 8365
* 8366 2389
= 8367 1
+ 64 8204
+ 8369 8223
+ 8227 8228
+ 8371 1
+ 8227 8252
= 8372 8373
spec 8355 8204 8356
spec 8374 8223 8375
* 64 2331
* 8362 2331
+ 8377 8378
* 8227 2389
* 8365 2389
+ 8380 8381
= 8382 1
+ 8369 8378
+ 8371 8381
= 8385 8372
= 8381 1
+ 8206 8209
+ 8388 8210
+ 8230 8233
+ 8390 1
+ 8230 8266
= 8391 8392
spec 8325 8209 8326
spec 8393 8210 8394
* 8206 2331
* 17 2331
+ 8396 8397
* 8230 2389
* 112 2389
+ 8399 8400
= 8401 1
+ 8388 8397
+ 8390 8400
= 8404 8391
= 8400 1
+ 7587 8205
* 112 51
+ 8408 8229
= 8409 8282
spec 53 17 1134
refl 8407
law 8412
subst 8410 7587 17 8411 8413
* 112 289
+ 8408 311
= 8415 8416
* 127 8
+ 1340 1204
= 8418 8419
all 8420
spec 74 17 1134
spec 8421 51 8422
spec 8417 112 8423
subst 8406 8407 8210 8414 8424
refl 8403
law 8426
subst 8405 8397 8210 8425 8427
+ 1 8400
= 8401 8429
= 8399 1
* 8206 51
* 8206 112
+ 8432 8433
* 8230 51
* 8230 127
+ 8435 8436
= 8437 1
+ 8206 8433
+ 8230 8436
= 8440 8259
= 8436 1
* 8205 112
* 1 8443
* 8229 127
* 5 8445
= 8446 59
* 8229 1
* 112 1204
= 8448 8449
all 2273
spec 86 17 1134
spec 8451 112 8452
spec 8450 112 8453
refl 8444
law 8455
subst 8447 8443 8208 8454 8456
* 8230 1
* 5 8448
= 8458 8459
spec 85 8205 2259
spec 8460 112 8461
subst 8442 8444 8209 8457 8462
refl 8439
law 8464
subst 8441 8433 8209 8463 8465
+ 1 8436
= 8437 8467
spec 53 8206 1134
refl 8434
law 8470
subst 8468 8432 8206 8469 8471
subst 8438 8439 8388 8466 8472
* 8230 289
+ 8435 8458
= 8474 8475
* 8320 8
* 8320 5
* 8320 1
+ 8478 8479
= 8477 8480
all 8481
spec 74 8206 1134
spec 8482 51 8483
spec 8476 112 8484
subst 8431 8434 8388 8473 8485
refl 8398
law 8487
subst 8430 8396 8388 8486 8488
subst 8402 8403 8389 8428 8489
* 8365 1
+ 8458 311
= 8491 8492
* 8321 1
+ 8479 59
= 8494 8495
all 8496
spec 80 8206 1134
spec 8497 17 8498
spec 8493 2331 8499
subst 8387 8398 8389 8490 8500
subst 8387 8389 8223 8395 8501
refl 8384
law 8503
subst 8386 8378 8223 8502 8504
+ 1 8381
= 8382 8506
= 8380 1
* 64 51
* 64 112
+ 8509 8510
* 8227 51
* 8227 127
+ 8512 8513
= 8514 1
+ 64 8510
+ 8227 8513
= 8517 8245
* 8227 1
* 5 70
= 8519 8520
spec 85 5 2259
spec 8521 112 8522
refl 8516
law 8524
subst 8518 8510 8204 8523 8525
+ 1 8513
= 8514 8527
spec 53 64 1134
refl 8511
law 8530
subst 8528 8509 64 8529 8531
subst 8515 8516 8369 8526 8532
* 8227 289
+ 8512 8519
= 8534 8535
* 8205 8
* 8205 5
* 8205 1
+ 8538 8539
= 8537 8540
all 8541
spec 74 64 1134
spec 8542 51 8543
spec 8536 112 8544
subst 8508 8511 8369 8533 8545
refl 8379
law 8547
subst 8507 8377 8369 8546 8548
subst 8383 8384 8370 8505 8549
* 8366 1
+ 8519 8491
= 8551 8552
* 8276 1
+ 8539 59
= 8554 8555
all 8556
spec 80 64 1134
spec 8557 8362 8558
spec 8553 2331 8559
subst 8368 8379 8370 8550 8560
subst 8368 8370 8225 8376 8561
* 8363 356
* 8366 618
= 8564 8551
= 618 1
spec 7978 51 7979
= 1 2401
= 2401 1
= 7763 193
add0 112
law 8571
refl 2368
law 8573
subst 8570 2007 112 8572 8574
addS 112 0
law 8576
subst 8569 2368 356 8575 8577
refl 2364
law 8579
subst 8568 2364 356 8578 8580
subst 8566 2364 2331 8567 8581
refl 8563
law 8583
subst 8565 356 2331 8582 8584
* 1 618
= 8218 8586
= 8217 1
+ 64 8206
+ 8589 17
+ 8227 8230
+ 8591 1
+ 8227 8259
= 8592 8593
spec 8355 8206 8356
spec 8594 17 8595
= 8217 2360
= 8216 1
* 1 8269
* 5 25
+ 8227 59
= 8600 8601
spec 73 5 7637
spec 8602 8205 8603
= 8216 59
= 8199 1
= 8199 42
spec 2264 17 2265
refl 502
law 8609
subst 8607 406 8205 8608 8610
subst 8606 8276 8269 8285 8611
refl 505
law 8613
subst 8605 502 8269 8612 8614
subst 8598 8599 8589 8604 8615
refl 506
law 8617
subst 8597 505 8589 8616 8618
subst 8588 8590 8363 8596 8619
refl 507
law 8621
subst 8587 506 8363 8620 8622
subst 8361 8563 8364 8585 8623
subst 8361 8364 8225 8562 8624
refl 508
law 8626
subst 8360 507 8225 8625 8627
subst 8221 8226 8215 8359 8628
subst 8220 508 8215 8629 8627
+ 8209 8269
+ 8206 8631
+ 8204 8632
+ 64 8633
+ 17 8634
+ 17 8229
+ 8233 8636
+ 8230 8637
+ 8228 8638
+ 8227 8639
+ 112 8640
= 8641 1
+ 17 8633
+ 64 8643
+ 112 8639
+ 8227 8645
= 8646 8245
= 8645 1
+ 17 8632
+ 8204 8649
+ 112 8638
+ 8228 8651
= 8652 8252
= 8651 1
+ 17 8631
+ 8206 8655
+ 112 8637
+ 8230 8657
= 8658 8259
= 8657 1
+ 8209 8270
+ 112 8636
+ 8233 8662
= 8663 8266
refl 8661
law 8665
subst 8664 8270 8211 8275 8666
+ 112 8266
+ 8233 113
= 8668 8669
spec 2397 8209 2398
spec 8670 8269 8671
subst 8660 8661 8212 8667 8672
refl 8656
law 8674
subst 8659 8655 8212 8673 8675
+ 112 8259
+ 8230 113
= 8677 8678
spec 2397 8206 2398
spec 8679 8631 8680
subst 8654 8656 8213 8676 8681
refl 8650
law 8683
subst 8653 8649 8213 8682 8684
+ 112 8252
+ 8228 113
= 8686 8687
spec 2397 8204 2398
spec 8688 8632 8689
subst 8648 8650 8214 8685 8690
refl 8644
law 8692
subst 8647 8643 8214 8691 8693
+ 112 8245
+ 8227 113
= 8695 8696
spec 2397 64 2398
spec 8697 8633 8698
subst 8642 8644 8215 8694 8699
= 8201 113
= 8200 1
+ 1 1015
+ 51 8703
* 8704 8269
+ 5 2255
+ 51 8706
* 8707 8636
= 8708 1
+ 8204 8388
+ 64 8710
+ 8269 8711
+ 8228 8390
+ 8227 8713
+ 8636 8714
= 8715 1
+ 8209 8205
+ 8206 8717
+ 8204 8718
+ 64 8719
+ 5 8720
+ 8233 8229
+ 8230 8722
+ 8228 8723
+ 8227 8724
+ 17 8725
= 8726 1
+ 5 8719
+ 64 8728
+ 17 8724
+ 8227 8730
= 8731 8245
= 8730 1
+ 5 8718
+ 8204 8734
+ 17 8723
+ 8228 8736
= 8737 8252
= 8736 1
+ 5 8717
+ 8206 8740
+ 17 8722
+ 8230 8742
= 8743 8259
+ 17 8266
+ 8233 25
= 8745 8746
spec 7832 8209 7833
spec 8747 8205 8748
refl 8741
law 8750
subst 8744 8740 8631 8749 8751
+ 17 8259
+ 8230 25
= 8753 8754
spec 7832 8206 7833
spec 8755 8717 8756
subst 8739 8741 8632 8752 8757
refl 8735
law 8759
subst 8738 8734 8632 8758 8760
+ 17 8252
+ 8228 25
= 8762 8763
spec 7832 8204 7833
spec 8764 8718 8765
subst 8733 8735 8633 8761 8766
refl 8729
law 8768
subst 8732 8728 8633 8767 8769
+ 17 8245
+ 8227 25
= 8771 8772
spec 7832 64 7833
spec 8773 8719 8774
subst 8727 8729 8634 8770 8775
+ 8205 8711
+ 5 8777
+ 8229 8714
+ 17 8779
= 8780 25
= 8779 1
+ 8205 8710
+ 64 8783
+ 8229 8713
+ 8227 8785
= 8786 8245
= 8785 1
+ 8205 8388
+ 8204 8789
+ 8229 8390
+ 8228 8791
= 8792 8252
= 8791 1
+ 8205 8209
+ 8206 8795
+ 8229 8233
+ 8230 8797
= 8798 8259
spec 8283 8209 8284
refl 8796
law 8801
subst 8799 8795 8717 8800 8802
+ 8229 8259
+ 8230 8281
= 8804 8805
+ 7416 8
+ 7416 1
+ 5 8808
= 8807 8809
all 8810
spec 34 8205 1134
spec 8811 8206 8812
spec 8806 8209 8813
subst 8794 8796 8718 8803 8814
refl 8790
law 8816
subst 8793 8789 8718 8815 8817
+ 8229 8252
+ 8228 8281
= 8819 8820
spec 8811 8204 8812
spec 8821 8388 8822
subst 8788 8790 8719 8818 8823
refl 8784
law 8825
subst 8787 8783 8719 8824 8826
+ 8229 8245
+ 8227 8281
= 8828 8829
spec 8811 64 8812
spec 8830 8710 8831
subst 8782 8784 8720 8827 8832
refl 8778
law 8834
subst 8781 8777 8720 8833 8835
+ 8636 1
+ 17 8281
= 8837 8838
spec 7490 8205 7491
spec 8839 8711 8840
subst 8716 8778 8721 8836 8841
subst 8716 8721 8634 8776 8842
* 51 8269
* 8703 8269
+ 8844 8845
* 51 8636
* 8706 8636
+ 8847 8848
= 8849 1
+ 8269 8845
+ 8636 8848
= 8852 8837
= 8848 1
+ 8204 8209
+ 8589 8855
+ 8228 8233
+ 8591 8857
= 8858 1
+ 8206 8855
+ 64 8860
+ 8230 8857
+ 8227 8862
= 8863 8245
+ 8230 8252
+ 8228 8259
= 8865 8866
+ 8320 1
+ 5 8868
= 8323 8869
all 8870
spec 34 8206 1134
spec 8871 8204 8872
spec 8867 8209 8873
refl 8861
law 8875
subst 8864 8860 8710 8874 8876
spec 8594 8855 8595
subst 8859 8861 8711 8877 8878
* 1015 8269
+ 8599 8880
* 5 8636
* 2255 8636
+ 8882 8883
= 8884 1
+ 8589 8880
+ 8591 8883
= 8887 8592
= 8883 1
* 1015 5
* 1015 8205
+ 8890 8891
* 2255 17
* 2255 8229
+ 8893 8894
= 8895 1
+ 8204 8891
+ 8228 8894
= 8898 8252
= 8894 1
* 112 8205
* 1 8901
* 127 8229
* 5 8903
= 8904 59
= 8903 1
* 406 112
* 1878 127
= 8908 2263
refl 8907
law 8910
subst 8909 406 8205 8608 8911
= 1 8908
* 1878 1
* 127 311
= 8914 8915
spec 2278 17 2279
spec 8916 112 8917
subst 8913 8907 8901 8918 8911
subst 8906 8907 8443 8912 8919
subst 8906 8443 8208 8454 8920
refl 8902
law 8922
subst 8905 8901 8208 8921 8923
spec 2258 8205 2260
subst 8900 8902 8209 8924 8925
refl 8897
law 8927
subst 8899 8891 8209 8926 8928
+ 1 8894
= 8895 8930
= 8893 1
* 1 148
* 5 146
= 8934 59
spec 2264 5 2265
refl 8933
law 8937
subst 8935 148 8203 8936 8938
spec 2258 5 2260
subst 8932 8933 8204 8939 8940
refl 8892
law 8942
subst 8931 8890 8204 8941 8943
subst 8896 8897 8855 8929 8944
* 2255 25
+ 8893 2256
= 8946 8947
* 17 252
* 8949 8
* 8949 5
* 8949 1
+ 8951 8952
= 8950 8953
all 8954
spec 74 1015 1134
spec 8955 5 8956
spec 8948 8205 8957
subst 8889 8892 8855 8945 8958
refl 8886
law 8960
subst 8888 8880 8855 8959 8961
+ 1 8883
= 8884 8963
refl 8881
law 8965
subst 8964 8599 8589 8604 8966
subst 8885 8886 8856 8962 8967
* 8706 1
+ 59 2256
= 8969 8970
spec 79 1015 7663
spec 8971 8269 8972
subst 8854 8881 8856 8968 8973
subst 8854 8856 8711 8879 8974
refl 8851
law 8976
subst 8853 8845 8711 8975 8977
+ 1 8848
= 8849 8979
= 8847 1
* 51 8205
+ 218 8982
* 51 8229
+ 3198 8984
= 8985 1
+ 5 8982
+ 17 8984
= 8988 25
spec 56 8205 1134
refl 8987
law 8991
subst 8989 8982 8205 8990 8992
+ 1 8984
= 8985 8994
spec 56 5 1134
refl 8983
law 8997
subst 8995 218 5 8996 8998
subst 8986 8987 8269 8993 8999
* 51 25
+ 3198 55
= 9001 9002
* 51 8
+ 218 55
= 9004 9005
all 9006
spec 74 51 1134
spec 9007 5 9008
spec 9003 8205 9009
subst 8981 8983 8269 9000 9010
refl 8846
law 9012
subst 8980 8844 8269 9011 9013
subst 8850 8851 8712 8978 9014
* 8707 1
+ 55 8969
= 9016 9017
spec 7752 8703 7753
spec 9018 8269 9019
subst 8709 8846 8712 9015 9020
subst 8709 8712 8634 8843 9021
* 8704 502
* 8707 8199
= 9024 9016
refl 9023
law 9026
subst 9025 502 8269 8612 9027
* 1 8199
= 8200 9029
= 723 1
+ 8703 51
+ 8706 51
= 9033 1
+ 51 1015
+ 1 9035
+ 5 289
+ 51 8
= 9037 9038
spec 34 1 1134
spec 33 51 9040
spec 9039 1015 9041
+ 1015 51
+ 1 9043
+ 2255 51
+ 5 9045
= 9046 8
+ 2255 1
+ 1 2255
= 9048 9049
spec 15 1015 1134
spec 9050 51 9051
refl 9044
law 9053
subst 9047 9043 9035 9052 9054
+ 8706 1
+ 5 9048
= 9056 9057
spec 22 1015 7533
spec 9058 51 9059
subst 9034 9044 9036 9055 9060
subst 9034 9036 8704 9042 9061
s 8703
= 1 9033
+ 8703 0
s 9065
+ 8706 0
s 9067
= 9068 193
add0 8703
law 9070
refl 9066
law 9072
subst 9069 9065 8703 9071 9073
addS 8703 0
law 9075
subst 9034 9066 9063 9074 9076
refl 9032
law 9078
subst 9064 9032 9063 9077 9079
= 723 193
= 625 1
* 2331 1
* 2389 5
= 9084 1
+ 55 311
+ 218 1340
= 9087 1
+ 1 311
+ 5 1340
= 9090 8
refl 9089
law 9092
subst 9091 311 1015 2266 9093
+ 1 1340
= 9087 9095
refl 9086
law 9097
subst 9096 55 1 8134 9098
subst 9088 9089 8703 9094 9099
* 2389 1
+ 55 1204
= 9101 9102
spec 7752 112 7753
spec 9103 1 9104
subst 9085 9086 8703 9100 9105
= 625 64
refl 361
law 9108
subst 9107 356 2331 8582 9109
subst 9082 9083 8703 9106 9110
refl 501
law 9112
subst 9081 361 8703 9111 9113
subst 9031 9063 9032 9080 9114
subst 9031 9032 8704 9062 9115
refl 503
law 9117
subst 9030 501 8704 9116 9118
subst 8702 9023 8705 9028 9119
subst 8702 8705 8634 9022 9120
refl 504
law 9122
subst 8701 503 8634 9121 9123
subst 8202 8635 8215 8700 9124
subst 8202 8215 508 8630 9125
gen 9126
gen 9127
gen 9128
gen 9129
mp 513 8198 9130
intro 9131
imp 480 6936
all 9133
imp 9134 89
all 9135
imp 9136 89
imp 204 9137
all 9138
spec 9138 1 1134
spec 92 1 1134
mp 92 9140 9141
intro 9142
imp 360 6936
all 9144
imp 9145 89
all 9146
imp 9147 89
imp 436 9148
imp 9138 9149
all 9150
= 7 0
imp 9152 89
all 9153
imp 9154 89
imp 9155 491
all 9156
imp 9157 89
all 9158
imp 9159 89
imp 97 9160
ind 9138
* 6 112
s 9163
* 9164 1
* 238 0
s 9166
= 9165 9167
imp 9168 89
all 9169
imp 9170 89
imp 9155 9171
all 9172
spec 9158 0 1134
spec 181 1 1134
imp 97 186
imp 236 9176
= 722 17
imp 9178 89
all 9179
imp 9180 89
imp 108 3311
imp 9181 9182
all 9183
spec 125 193 1134
spec 9184 0 9185
spec 9177 1 9186
mp 9155 9187 1134
spec 97 1 1134
mp 97 9188 9189
mp 180 9175 9190
intro 9191
dne 9192
intro 9193
gen 9194
mp 9173 9174 9195
intro 9196
intro 9197
mp 9161 9162 9198
spec 6126 5 6127
mp 102 9200 6129
mp 436 9201 1134
mp 204 1134 9202
= 7 618
imp 9204 89
all 9205
imp 9206 89
* 5603 17
s 9208
= 6946 9209
imp 9210 89
all 9211
imp 9212 89
imp 9207 9213
all 9214
imp 9215 89
all 9216
imp 9217 89
* 441 5
= 9219 7158
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
= 113 112
imp 9226 89
all 9227
imp 9228 89
* 571 5
= 9230 7169
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 6927 9237
imp 7097 9238
imp 5601 9239
imp 5594 9240
imp 5148 5651
imp 302 9242
all 9243
* 742 5
s 7194
= 9245 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 436 9253
imp 5732 9254
imp 9244 9255
imp 5647 9256
all 9257
= 289 576
imp 9259 89
all 9260
imp 9261 89
= 59 747
imp 9263 89
all 9264
imp 9265 89
imp 421 9266
imp 302 9267
all 9268
* 775 5
* 4841 1
s 9271
= 9270 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 436 9279
imp 432 9280
imp 9269 9281
imp 9262 9282
all 9283
all 9284
spec 457 112 1134
spec 9285 17 9286
spec 9258 17 9287
spec 9241 5 9288
mp 417 9289 1134
mp 428 9290 1134
spec 92 17 1134
mp 9229 9291 9292
mp 797 9293 1134
= 7 620
imp 9295 89
all 9296
imp 9297 89
* 7299 17
s 9299
= 7331 9300
imp 9301 89
all 9302
imp 9303 89
imp 9298 9304
all 9305
imp 9306 89
all 9307
imp 9308 89
= 7 846
imp 9310 89
all 9311
imp 9312 89
* 5876 1
* 5907 17
s 9315
= 9314 9316
imp 9317 89
all 9318
imp 9319 89
imp 9313 9320
all 9321
imp 9322 89
all 9323
imp 9324 89
* 127 9300
+ 9326 17
* 7299 9327
s 9328
= 7331 9329
imp 9330 89
all 9331
imp 9332 89
imp 9298 9333
all 9334
* 17 7158
+ 9336 1
spec 9323 9337 1134
* 775 1
= 9339 5
imp 9340 89
all 9341
imp 9342 89
s 7408
* 6995 9344
* 112 9344
+ 9346 5
* 5603 9347
s 9348
= 1 9329
* 7299 1
s 9351
* 127 9352
+ 9353 1
* 7299 9354
s 9355
* 7301 9352
= 9356 9357
* 5907 1
s 9359
* 5 9360
+ 9361 1
* 5907 9362
s 9363
* 5907 5
s 9365
* 9366 9360
= 9364 9367
all 9368
spec 468 5603 1134
spec 9369 112 9370
spec 9358 5 9371
refl 9349
law 9373
subst 9350 9349 9345 9372 9374
= 1 127
imp 9376 89
* 7301 9300
= 7331 9378
imp 9379 89
all 9380
imp 9381 89
* 5907 252
s 9383
= 9339 9384
imp 9385 89
all 9386
imp 9387 89
* 9384 5
= 9339 9389
imp 9390 89
all 9391
imp 9392 89
imp 9388 9393
= 7251 17
imp 9395 89
all 9396
imp 9397 89
= 7251 69
imp 9399 89
all 9400
imp 9401 89
imp 9398 9402
all 9403
* 193 569
s 9405
spec 322 9406 1134
spec 9404 6995 9407
spec 9394 9344 9408
= 7 252
imp 9410 89
all 9411
imp 9412 89
= 9314 9384
imp 9414 89
all 9415
imp 9416 89
imp 7328 9417
spec 9418 1 1134
spec 209 127 6879
spec 325 1 1134
spec 324 127 9421
mp 9298 9422 1134
mp 4992 9420 9423
mp 9377 9424 1134
mp 9413 9419 9425
mp 7335 9409 9426
mp 9382 1134 9427
intro 9428
* 5907 112
s 9430
* 9384 9431
= 9314 9432
imp 9433 89
all 9434
imp 9435 89
subst 1952 1 127 1134 1972
* 846 747
s 9438
* 9439 1
= 9440 5
imp 9441 89
all 9442
imp 9443 89
* 9344 6995
= 1 9378
* 7301 1
* 1 7301
= 9447 9448
spec 66 6995 1134
spec 9449 9344 9450
refl 9345
law 9452
subst 9446 9345 9445 9451 9453
* 4811 1
= 9455 9300
imp 9456 89
all 9457
imp 9458 89
= 9440 9431
imp 9460 89
all 9461
imp 9462 89
* 9431 5
= 9440 9464
imp 9465 89
all 9466
imp 9467 89
imp 9463 9468
* 1222 780
s 9470
* 9471 1
= 9472 17
imp 9473 89
all 9474
imp 9475 89
= 9472 69
imp 9477 89
all 9478
imp 9479 89
imp 9476 9480
all 9481
spec 322 4782 1134
spec 9482 9344 9483
spec 9469 6995 9484
* 4782 17
= 9486 9344
spec 9457 17 1134
mp 9487 9488 1134
intro 9489
mp 9459 9485 9490
subst 9444 9445 9345 9454 9491
subst 9436 127 1 9437 9492
mp 9382 1134 9493
intro 9494
mp 9377 9429 9495
intro 9496
dne 9497
subst 9343 9345 9349 9375 9498
intro 9499
gen 9500
mp 9335 9338 9501
intro 9502
mp 9325 1134 9503
intro 9504
gen 9505
mp 9222 1134 9506
intro 9507
dne 9508
mp 9309 1134 9509
intro 9510
gen 9511
mp 9225 9294 9512
intro 9513
dne 9514
mp 9218 1134 9515
intro 9516
gen 9517
mp 9136 9203 9518
intro 9519
dne 9520
intro 9521
intro 9522
gen 9523
mp 9151 9199 9524
mp 9139 9143 9525
intro 9526
intro 9527
gen 9528
gen 9529
mp 500 9132 9530
intro 9531
s 148
* 17 9533
+ 9534 5
* 112 9535
s 9536
= 9537 1
* 17 17
* 5 9539
* 1 9540
+ 3731 8227
+ 9541 9542
+ 51 9543
s 406
* 9545 9533
= 1 9546
= 9546 1
+ 51 8227
+ 51 3731
* 9549 9550
+ 51 8205
+ 51 8203
* 9552 9553
= 9554 1
+ 9541 8227
+ 9550 9556
* 5 8208
+ 9558 8205
+ 9553 9559
= 9560 1
+ 3731 9556
+ 51 9562
+ 8203 9559
+ 51 9564
= 9565 289
+ 9558 1
+ 8203 9567
+ 8203 1
+ 9558 9569
= 9568 9570
+ 3900 8
+ 3900 1
+ 5 9573
= 9572 9574
all 9575
spec 34 3731 1134
spec 9576 9541 9577
spec 9571 8227 9578
refl 9563
law 9580
subst 9566 9562 9543 9579 9581
+ 9553 1
+ 51 9569
= 9583 9584
+ 7748 1
= 9586 9038
all 9587
spec 23 51 1134
spec 9588 3731 9589
spec 9585 9556 9590
subst 9561 9563 9544 9582 9591
* 51 9550
* 8227 9550
+ 9593 9594
* 51 9553
* 8205 9553
+ 9596 9597
= 9598 1
+ 9550 9594
+ 9553 9597
= 9601 9583
= 9597 1
+ 8227 9541
+ 8205 1
+ 1 8205
= 9605 9606
spec 15 8227 1134
spec 9607 9541 9608
* 8227 3731
+ 8512 9610
* 8205 51
* 8205 8203
+ 9612 9613
= 9614 1
+ 8227 9610
+ 8205 9613
= 9617 9605
= 9613 1
* 1 9539
* 5 9620
* 5 8207
* 17 9622
= 9623 1
* 64 9539
spec 8521 9539 8522
* 59 9539
* 69 8207
* 1 8207
= 9628 9629
= 70 3731
spec 66 5 1134
spec 9631 1 9632
refl 9627
law 9634
subst 9630 59 64 9633 9635
= 1 9628
* 148 1
* 112 59
= 9638 9639
all 9640
spec 86 5 1134
spec 9641 1 9642
spec 84 9539 9643
subst 9637 9627 9621 9644 9635
subst 9624 9627 9625 9636 9645
subst 9624 9625 9541 9626 9646
* 17 3731
* 5 9648
* 112 8203
* 17 9650
= 9651 70
= 9650 1
* 3731 17
* 8203 1
* 5 311
= 9655 9656
spec 85 17 2259
spec 9657 17 9658
* 70 17
* 148 112
= 9661 1015
= 311 1015
spec 66 17 1134
spec 9663 1 9664
refl 9660
law 9666
subst 9662 70 3731 9665 9667
= 1 9661
spec 8451 1 8452
spec 9640 17 9670
subst 9669 9660 9648 9671 9667
subst 9653 9660 9654 9668 9672
subst 9653 9654 9620 9659 9673
refl 9649
law 9675
subst 9652 9648 9620 9674 9676
* 17 311
= 8539 9678
spec 9641 17 9642
spec 9679 3731 9680
subst 9619 9649 9621 9677 9681
subst 9619 9621 9541 9647 9682
refl 9616
law 9684
subst 9618 9610 9541 9683 9685
+ 1 9613
= 9614 9687
spec 53 8227 1134
refl 9611
law 9690
subst 9688 8512 8227 9689 9691
subst 9615 9616 9604 9686 9692
* 8205 289
+ 9612 8539
= 9694 9695
* 8229 8
* 8229 5
+ 9698 8448
= 9697 9699
all 9700
spec 74 8227 1134
spec 9701 51 9702
spec 9696 3731 9703
subst 9603 9611 9604 9693 9704
subst 9603 9604 9556 9609 9705
refl 9600
law 9707
subst 9602 9594 9556 9706 9708
+ 1 9597
= 9598 9710
= 9596 1
* 51 51
* 51 3731
+ 9713 9714
* 51 8203
+ 9713 9716
= 9717 1
+ 51 9714
+ 51 9716
= 9720 289
spec 56 3731 1134
refl 9719
law 9723
subst 9721 9714 3731 9722 9724
+ 1 9716
= 9717 9726
spec 56 51 1134
refl 9715
law 9729
subst 9727 9713 51 9728 9730
subst 9718 9719 9550 9725 9731
* 51 289
+ 9713 55
= 9733 9734
spec 9007 51 9008
spec 9735 3731 9736
subst 9712 9715 9550 9732 9737
refl 9595
law 9739
subst 9711 9593 9550 9738 9740
subst 9599 9600 9557 9709 9741
* 9552 1
+ 55 8539
= 9743 9744
spec 7752 8227 7753
spec 9745 9550 9746
subst 9555 9595 9557 9742 9747
subst 9555 9557 9544 9592 9748
* 9549 459
* 9552 9533
= 9751 9743
= 9533 1
+ 3731 51
+ 1 8203
= 9569 9755
spec 15 3731 1134
spec 9756 51 9757
s 3731
+ 8203 51
= 1 9760
= 9760 1
+ 3731 0
s 9763
+ 8203 0
s 9765
= 9766 193
add0 3731
law 9768
refl 9764
law 9770
subst 9767 9763 3731 9769 9771
addS 3731 0
law 9773
subst 9762 9764 9759 9772 9774
refl 9754
law 9776
subst 9761 9754 9759 9775 9777
= 9533 193
refl 459
law 9780
subst 9779 70 3731 9665 9781
subst 9753 9759 9754 9778 9782
subst 9753 9754 9550 9758 9783
refl 9750
law 9785
subst 9752 459 9550 9784 9786
* 1 9533
= 9546 9788
= 9545 1
+ 8227 51
spec 9607 51 9608
s 8227
+ 8205 51
= 1 9794
= 9794 1
+ 8227 0
s 9797
+ 8205 0
s 9799
= 9800 193
add0 8227
law 9802
refl 9798
law 9804
subst 9801 9797 8227 9803 9805
addS 8227 0
law 9807
subst 9796 9798 9793 9806 9808
refl 9791
law 9810
subst 9795 9791 9793 9809 9811
= 9545 193
spec 9663 5 9664
refl 464
law 9815
subst 9813 69 8227 9814 9816
subst 9790 9793 9791 9812 9817
subst 9790 9791 9549 9792 9818
refl 465
law 9820
subst 9789 464 9549 9819 9821
subst 9548 9750 9551 9787 9822
subst 9548 9551 9544 9749 9823
subst 9547 465 9544 9824 9821
+ 9543 51
+ 8203 8205
+ 9558 9827
+ 9828 51
= 9829 1
+ 51 9542
+ 9541 9831
+ 9558 289
+ 51 9567
= 9833 9834
* 17 8232
+ 9836 8
+ 9836 1
+ 5 9838
= 9837 9839
all 9840
spec 34 9541 1134
spec 9841 51 9842
spec 9835 9542 9843
+ 9542 51
+ 9541 9845
+ 9827 51
+ 9558 9847
= 9848 9567
= 9847 1
+ 3731 9549
+ 8203 289
= 9852 9584
spec 9576 51 9577
spec 9853 8227 9854
+ 3731 9791
+ 8203 9794
= 9857 9569
refl 9856
law 9859
subst 9858 9791 9549 9792 9860
+ 9827 1
+ 8203 9605
= 9862 9863
+ 3900 5
+ 9865 1
= 9866 9572
all 9867
spec 23 3731 1134
spec 9868 8227 9869
spec 9864 51 9870
subst 9850 9856 9851 9861 9871
subst 9850 9851 9831 9855 9872
refl 9846
law 9874
subst 9849 9845 9831 9873 9875
+ 9828 1
+ 9558 9862
= 9877 9878
+ 9836 5
+ 9880 1
= 9881 9837
all 9882
spec 23 9541 1134
spec 9883 9542 9884
spec 9879 51 9885
subst 9830 9846 9832 9876 9886
subst 9830 9832 9544 9844 9887
s 9543
= 1 9829
+ 9543 0
s 9891
+ 9828 0
s 9893
= 9894 193
add0 9543
law 9896
refl 9892
law 9898
subst 9895 9891 9543 9897 9899
addS 9543 0
law 9901
subst 9830 9892 9889 9900 9902
refl 9826
law 9904
subst 9890 9826 9889 9903 9905
= 9537 193
= 9536 1
* 1 8227
+ 9909 5
+ 1 9910
* 17 9911
* 5 8205
+ 9913 17
+ 5 9914
* 112 9915
= 9916 1
* 17 9910
+ 70 9918
* 112 9914
+ 148 9920
= 9921 1
+ 3731 9918
+ 8203 9920
= 9924 9569
= 9920 1
* 17 9909
+ 9927 69
* 112 9913
+ 9929 406
= 9930 1
+ 9541 69
+ 9558 406
= 9933 9567
refl 9932
law 9935
subst 9934 69 8227 9814 9936
+ 1 406
= 9930 9938
= 9929 1
* 17 8227
* 1 9941
* 5 8901
= 9943 59
= 8901 1
* 8227 17
spec 9679 17 9680
* 69 17
= 8907 1015
refl 9948
law 9950
subst 9949 69 8227 9814 9951
= 1 8907
* 406 1
* 112 70
= 9954 9955
spec 8451 5 8452
spec 9956 17 9957
subst 9953 9948 9941 9958 9951
subst 9945 9948 9946 9952 9959
subst 9945 9946 9540 9947 9960
refl 9942
law 9962
subst 9944 9941 9540 9961 9963
* 3731 8227
spec 9657 8227 9658
* 70 8227
* 148 8205
= 9968 8206
refl 9967
law 9970
subst 9969 70 3731 9665 9971
= 1 9968
spec 9640 8227 9670
subst 9973 9967 9927 9974 9971
subst 9940 9967 9965 9972 9975
subst 9940 9965 9942 9966 9976
subst 9940 9942 9541 9964 9977
refl 9928
law 9979
subst 9939 9927 9541 9978 9980
subst 9931 9932 9556 9937 9981
+ 9913 1
* 112 9983
+ 9929 311
= 9984 9985
spec 8421 9909 8422
spec 9986 5 9987
subst 9926 9928 9556 9982 9988
refl 9923
law 9990
subst 9925 9918 9556 9989 9991
+ 1 9920
= 9921 9993
refl 9919
law 9995
subst 9994 70 3731 9665 9996
subst 9922 9923 9562 9992 9997
spec 8421 1 8422
spec 7600 9910 9999
subst 9917 9919 9562 9998 10000
subst 9917 9562 9543 9579 10001
= 9536 311
= 9535 1
+ 9910 1
+ 9914 5
= 10006 1
+ 9909 13
+ 9913 8
+ 5 9983
= 10009 10010
* 17 8229
+ 10012 8
+ 10012 1
+ 5 10014
= 10013 10015
all 10016
spec 34 9909 1134
spec 10017 1 10018
spec 10011 5 10019
+ 9909 8
+ 9913 18
= 10022 9983
refl 10021
law 10024
subst 10023 8 13 7790 10025
+ 9914 1
+ 9913 25
= 10027 10028
+ 10012 5
+ 10030 1
= 10031 10013
all 10032
spec 23 9909 1134
spec 10033 5 10034
spec 10029 1 10035
subst 10007 10021 10008 10026 10036
subst 10007 10008 9911 10020 10037
= 9535 13
= 9534 1
* 5 9550
* 17 9553
= 10042 1
+ 5 9909
spec 6905 9909 6906
* 5 3731
+ 7584 10046
* 17 8203
+ 7587 10048
= 10049 1
+ 5 10046
+ 17 10048
= 10052 25
= 10048 1
* 64 17
spec 8521 17 8522
* 59 17
* 69 112
= 10058 1015
refl 10057
law 10060
subst 10059 59 64 9633 10061
= 1 10058
spec 84 17 9643
subst 10063 10057 10046 10064 10061
subst 10054 10057 10055 10062 10065
subst 10054 10055 9909 10056 10066
refl 10051
law 10068
subst 10053 10046 9909 10067 10069
+ 1 10048
= 10049 10071
refl 10047
law 10073
subst 10072 7584 5 1974 10074
subst 10050 10051 10044 10070 10075
spec 7616 3731 7617
subst 10043 10047 10044 10076 10077
subst 10043 10044 9910 10045 10078
= 9534 70
refl 460
law 10081
subst 10080 459 9550 9784 10082
subst 10040 10041 9910 10079 10083
refl 461
law 10085
subst 10039 460 9910 10084 10086
subst 10004 10005 9911 10038 10087
refl 462
law 10089
subst 10003 461 9911 10088 10090
subst 9908 9912 9543 10002 10091
refl 463
law 10093
subst 9907 462 9543 10092 10094
subst 9538 9889 9826 9906 10095
subst 9538 9826 9544 9888 10096
subst 9538 9544 465 9825 10097
gen 10098
gen 10099
gen 10100
mp 469 9532 10101
intro 10102
* 4151 5
* 4782 1
s 10105
= 10104 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
= 58 252
imp 10114 89
all 10115
spec 5600 193 1134
spec 293 1 1134
mp 293 10117 10118
= 113 127
imp 10120 89
all 10121
imp 10122 89
imp 692 186
imp 5447 10124
spec 9184 17 9185
spec 10125 112 10126
+ 193 5
= 10128 17
spec 478 5 1134
+ 6 17
= 10131 1
+ 51 13
+ 168 5
= 1 10134
= 10134 1
+ 2329 5
= 10137 1
+ 51 18
= 10139 289
refl 9038
law 10141
subst 10140 8 13 7790 10142
+ 2329 1
+ 51 25
= 10144 10145
spec 9588 5 9589
spec 10146 1 10147
subst 10138 9038 10133 10143 10148
= 10134 13
= 168 1
+ 5 51
spec 6905 51 6906
= 1 2359
= 2359 1
+ 5 0
s 10156
= 2367 193
add0 5
law 10159
refl 10157
law 10161
subst 10158 10156 5 10160 10162
addS 5 0
law 10164
subst 10155 10157 6 10163 10165
refl 10152
law 10167
subst 10154 10152 6 10166 10168
subst 10151 10152 7748 10153 10169
refl 7
law 10171
subst 10150 6 7748 10170 10172
subst 10136 9586 10133 10149 10173
subst 10135 7 10133 10174 10172
+ 289 5
spec 9588 1 9589
spec 9587 5 10177
= 10131 42
= 6 1
+ 1 51
spec 15 1 1134
spec 14 51 10182
= 1 10152
= 10152 1
+ 1 0
s 10186
= 10157 193
add0 1
law 10189
refl 10187
law 10191
subst 10188 10186 1 10190 10192
addS 1 0
law 10194
subst 10185 10187 193 10193 10195
refl 10181
law 10197
subst 10184 10181 193 10196 10198
subst 10180 10181 289 10183 10199
refl 10128
law 10201
subst 10179 193 289 10200 10202
subst 10132 10176 10133 10178 10203
subst 10132 10133 7 10175 10204
subst 10132 7 17 1134 10205
mp 10129 10130 10206
intro 10207
mp 480 10127 10208
mp 10123 10209 1134
mp 6927 10119 10210
* 5754 5
s 9455
= 10212 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
* 4151 1
* 4150 4150
* 4150 10222
s 10223
= 10221 10224
imp 10225 89
all 10226
= 289 4150
imp 10228 89
all 10229
imp 10230 89
spec 404 437 1134
= 289 625
imp 10233 89
all 10234
imp 10235 89
imp 302 10236
imp 7105 10237
spec 309 168 1134
spec 10238 252 10239
mp 7101 10240 7136
mp 5647 10241 1134
mp 10231 10232 10242
* 620 747
s 10244
* 10245 5
s 9440
= 10246 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
* 618 17
* 618 5753
* 10255 10256
+ 10257 5
* 5754 10258
= 10259 10213
imp 10260 89
all 10261
imp 10262 89
* 356 4150
* 1476 10264
+ 10265 1
spec 10252 10266 1134
* 4151 10266
* 4782 10265
s 10269
= 10268 10270
spec 10261 10265 1134
= 10259 1
* 4151 10265
+ 10274 10221
* 5754 10257
+ 10276 10212
= 10277 1
+ 10274 10224
* 5753 5753
* 5753 10280
s 10281
+ 10276 10282
= 10283 1
* 570 10265
s 10285
+ 10274 10286
* 4720 10257
s 10288
+ 10276 10289
= 10290 1
+ 4151 570
* 10292 10265
s 10293
+ 5754 4720
* 10295 10257
s 10296
* 1 10257
s 10298
= 10297 10299
= 1 4811
= 4811 1
+ 356 168
* 10303 569
s 10304
+ 618 356
* 10306 576
s 10307
= 10308 1
+ 4150 570
s 10310
= 1 10295
+ 5754 1
+ 5753 1
s 10314
= 10313 10315
spec 11 4150 1134
spec 10316 570 10317
refl 10292
law 10319
subst 10312 10292 10311 10318 10320
= 10308 193
* 10306 1
+ 628 361
= 10323 10324
+ 620 5
* 10326 1
+ 6355 59
= 10327 10328
all 10329
spec 80 356 1134
spec 10330 168 10331
spec 10325 569 10332
refl 10305
law 10334
subst 10322 10304 10310 10333 10335
subst 10309 10311 10292 10321 10336
s 2148
= 4811 10338
+ 356 17
s 10340
= 1 10306
addS 356 17
law 10343
refl 10303
law 10345
subst 10342 10303 10341 10344 10346
= 620 193
+ 618 112
= 1 10349
refl 10340
law 10351
subst 10350 10340 127 1134 10352
refl 618
law 10354
subst 10348 127 10340 10353 10355
subst 7759 10341 10303 10347 10356
refl 4782
law 10358
subst 10339 618 10303 10357 10359
subst 10302 10305 10292 10337 10360
subst 10301 4782 10292 10361 10359
refl 10294
law 10363
subst 10300 10292 4782 10362 10364
+ 10274 10285
s 10366
+ 10276 10288
s 10368
= 10369 193
= 1 10296
* 10295 1
* 5754 1
* 4720 1
+ 10373 10374
= 10372 10375
+ 10245 5
* 10377 1
* 10245 1
+ 10379 59
= 10378 10380
all 10381
spec 80 4151 1134
spec 10382 570 10383
spec 10376 10265 10384
refl 10293
law 10386
subst 10371 10293 10366 10385 10387
refl 10367
law 10389
subst 10370 10366 10293 10388 10390
addS 10274 10285
law 10392
subst 10291 10367 10294 10391 10393
subst 10291 10294 10270 10365 10394
+ 10276 193
= 10283 10396
= 1 10288
= 10288 1
* 168 1476
* 569 10264
* 10400 10401
* 576 10256
* 1 10403
= 10404 10281
* 356 10255
= 1 10406
= 10406 1
* 168 5
* 356 10409
* 356 17
* 618 10411
= 10412 628
refl 10410
law 10414
subst 10413 10409 569 1134 10415
+ 9913 8203
+ 8227 10417
+ 5 10418
= 1 10412
= 10412 1
+ 5 8227
* 2331 10422
* 2389 8210
= 10424 1
+ 10422 10417
+ 8210 1
+ 17 9605
= 10427 10428
spec 7490 8227 7491
spec 10429 10417 10430
* 51 10422
* 112 10422
+ 10432 10433
* 51 8210
* 127 8210
+ 10435 10436
= 10437 1
+ 10422 10433
+ 8210 10436
= 10440 10427
= 10436 1
+ 8203 9913
+ 1 3900
= 9573 10444
spec 15 8203 1134
spec 10445 9913 10446
* 112 8227
+ 148 10448
* 127 8205
+ 146 10450
= 10451 1
+ 8203 10448
+ 3900 10450
= 10454 9573
= 10450 1
* 5 406
* 17 1878
= 10458 70
refl 10457
law 10460
subst 10459 406 8205 8608 10461
* 8203 17
* 3900 1
* 17 1204
= 10464 10465
spec 9641 112 9642
spec 10466 17 10467
* 148 17
* 146 112
= 10470 1015
refl 10469
law 10472
subst 10471 148 8203 8936 10473
= 1 10470
* 146 1
* 127 70
= 10476 10477
spec 2278 5 2279
spec 10478 17 10479
subst 10475 10469 10448 10480 10473
subst 10456 10469 10463 10474 10481
subst 10456 10463 10457 10468 10482
subst 10456 10457 9913 10462 10483
refl 10453
law 10485
subst 10455 10448 9913 10484 10486
+ 1 10450
= 10451 10488
refl 10449
law 10490
subst 10489 148 8203 8936 10491
subst 10452 10453 10443 10487 10492
* 127 25
+ 146 1204
= 10494 10495
* 252 8
+ 2274 1209
= 10497 10498
all 10499
spec 74 112 1134
spec 10500 5 10501
spec 10496 8227 10502
subst 10442 10449 10443 10493 10503
subst 10442 10443 10417 10447 10504
refl 10439
law 10506
subst 10441 10433 10417 10505 10507
+ 1 10436
= 10437 10509
= 10435 1
* 51 8227
+ 218 10512
+ 3198 8982
= 10514 1
+ 5 10512
+ 17 8982
= 10517 25
spec 56 8227 1134
refl 10516
law 10520
subst 10518 10512 8227 10519 10521
+ 1 8982
= 10514 10523
refl 10513
law 10525
subst 10524 218 5 8996 10526
subst 10515 10516 10422 10522 10527
spec 9003 8227 9009
subst 10511 10513 10422 10528 10529
refl 10434
law 10531
subst 10510 10432 10422 10530 10532
subst 10438 10439 10426 10508 10533
spec 9103 10422 9104
subst 10425 10434 10426 10534 10535
subst 10425 10426 10419 10431 10536
* 2331 10409
* 2389 10411
= 10539 9101
= 10411 1
* 2329 5
* 2331 17
= 10543 1
+ 218 69
+ 3198 406
= 10546 1
+ 5 69
+ 17 406
= 10549 25
refl 10548
law 10551
subst 10550 69 8227 9814 10552
= 10546 9938
refl 10545
law 10555
subst 10554 218 5 8996 10556
subst 10547 10548 10422 10553 10557
= 9083 9086
spec 7752 17 7753
spec 10559 5 10560
subst 10544 10545 10422 10558 10561
= 10411 3731
refl 10409
law 10564
subst 10563 168 2329 2379 10565
subst 10541 10542 10422 10562 10566
refl 10538
law 10568
subst 10540 10409 10422 10567 10569
* 1 10411
= 10412 10571
subst 10572 356 2331 8582 10415
subst 10421 10538 10423 10570 10573
subst 10421 10423 10419 10537 10574
subst 10420 10410 10419 10575 10415
+ 5 8203
* 2329 10577
+ 17 3900
* 2331 10579
= 10580 1
+ 8227 9913
+ 10577 10582
+ 8205 10012
+ 10579 10584
= 10585 1
+ 8203 10582
+ 5 10587
+ 3900 10584
+ 17 10589
= 10590 25
= 10589 1
+ 8227 10443
+ 3900 10012
+ 8205 10594
= 10595 9605
refl 10593
law 10597
subst 10596 10443 10417 10447 10598
+ 3900 9605
+ 8205 9573
= 10600 10601
+ 854 8
+ 854 1
+ 5 10604
= 10603 10605
all 10606
spec 34 8203 1134
spec 10607 8227 10608
spec 10602 9913 10609
subst 10592 10593 10418 10599 10610
refl 10588
law 10612
subst 10591 10587 10418 10611 10613
+ 10579 1
+ 17 9573
= 10615 10616
spec 7490 8203 7491
spec 10617 10582 10618
subst 10586 10588 10419 10614 10619
* 51 10577
* 17 10577
+ 10621 10622
* 51 10579
* 112 10579
+ 10624 10625
= 10626 1
+ 10577 10622
+ 10579 10625
= 10629 10615
= 10625 1
+ 69 10048
* 112 3900
+ 406 10633
= 10634 1
+ 8227 10048
+ 8205 10633
= 10637 9605
= 10633 1
* 8227 112
spec 9679 112 9680
* 406 127
= 10642 2263
refl 10058
law 10644
subst 10643 69 8227 9814 10645
= 1 10642
spec 9956 112 9957
subst 10647 10058 10048 10648 10645
subst 10639 10058 10640 10646 10649
subst 10639 10640 9913 10641 10650
refl 10636
law 10652
subst 10638 10048 9913 10651 10653
+ 1 10633
= 10634 10655
refl 10632
law 10657
subst 10656 69 8227 9814 10658
subst 10635 10636 10582 10654 10659
* 112 25
+ 406 311
= 10661 10662
spec 8421 5 8422
spec 10663 8203 10664
subst 10631 10632 10582 10660 10665
refl 10628
law 10667
subst 10630 10622 10582 10666 10668
+ 1 10625
= 10626 10670
= 10624 1
+ 218 9716
* 51 3900
+ 3198 10674
= 10675 1
+ 5 9716
+ 17 10674
= 10678 25
spec 56 8203 1134
refl 10677
law 10681
subst 10679 9716 8203 10680 10682
+ 1 10674
= 10675 10684
refl 10673
law 10686
subst 10685 218 5 8996 10687
subst 10676 10677 10577 10683 10688
spec 9003 8203 9009
subst 10672 10673 10577 10689 10690
refl 10623
law 10692
subst 10671 10621 10577 10691 10693
subst 10627 10628 10583 10669 10694
spec 10559 10577 10560
subst 10581 10623 10583 10695 10696
subst 10581 10583 10419 10620 10697
* 2329 1476
* 2331 10255
= 10700 9083
= 10255 1
* 2331 5
* 2389 17
= 10704 1
+ 218 148
+ 3198 146
= 10707 1
+ 5 148
+ 17 146
= 10710 25
refl 10709
law 10712
subst 10711 148 8203 8936 10713
+ 1 146
= 10707 10715
refl 10706
law 10717
subst 10716 218 5 8996 10718
subst 10708 10709 10577 10714 10719
spec 9103 5 9104
subst 10705 10706 10577 10720 10721
= 10255 3731
refl 1476
law 10724
subst 10723 356 2331 8582 10725
subst 10702 10703 10577 10722 10726
refl 10699
law 10728
subst 10701 1476 10577 10727 10729
* 1 10255
= 10406 10731
refl 10400
law 10733
subst 10732 168 2329 2379 10734
subst 10408 10699 10578 10730 10735
subst 10408 10578 10419 10698 10736
subst 10408 10419 10410 10576 10737
subst 10408 10410 4150 10416 10738
subst 10407 10400 4150 10739 10734
* 5753 1
= 10741 10281
= 1 10403
= 10403 1
* 569 356
* 10745 4150
* 576 618
* 10747 5753
* 1 5753
= 10748 10749
* 576 1
= 10751 2148
spec 66 569 1134
spec 10752 356 10753
refl 10746
law 10755
subst 10750 10745 4150 10754 10756
= 1 10748
* 10747 1
* 576 628
= 10759 10760
* 747 5
* 10762 1
* 747 59
= 10763 10764
all 10765
spec 86 569 1134
spec 10766 356 10767
spec 10761 4150 10768
subst 10758 10746 10401 10769 10756
subst 10744 10746 10222 10757 10770
refl 10401
law 10772
subst 10743 10401 10222 10771 10773
refl 10223
law 10775
subst 10742 10222 10401 10774 10776
subst 10405 4150 10400 10740 10777
* 10255 1
* 4720 10779
* 10406 10751
= 10780 10781
* 4766 59
* 747 1
* 625 10784
= 10783 10785
all 10786
* 3112 59
* 988 70
= 10788 10789
all 10790
all 10791
spec 412 168 1134
spec 10792 569 10793
spec 10787 1476 10794
spec 10782 10264 10795
subst 10399 10402 10223 10778 10796
refl 10285
law 10798
subst 10398 10285 10223 10797 10799
refl 10279
law 10801
subst 10397 10223 10285 10800 10802
subst 10284 10287 10270 10395 10803
+ 10276 1
= 10277 10805
refl 10275
law 10807
subst 10806 10221 10224 1134 10808
subst 10278 10279 10270 10804 10809
+ 10257 1
* 5754 10811
+ 10276 10373
= 10812 10813
* 10245 8
+ 10246 10379
= 10815 10816
all 10817
spec 74 4151 1134
spec 10818 10265 10819
spec 10814 1 10820
subst 10273 10275 10270 10810 10821
mp 10271 10272 10822
intro 10823
mp 10263 10267 10824
intro 10825
mp 10254 1134 10826
intro 10827
gen 10828
mp 10227 10243 10829
intro 10830
dne 10831
mp 10220 1134 10832
intro 10833
gen 10834
mp 10116 10211 10835
intro 10836
dne 10837
mp 10113 1134 10838
intro 10839
gen 10840
mp 435 1134 10841
intro 10842
dne 10843
intro 10844
intro 10845
intro 10846
intro 10847
gen 10848
gen 10849
gen 10850
gen 10851
mp 458 10103 10852
intro 10853
* 1878 69
= 10855 1
* 112 83
* 112 69
* 127 10858
= 10859 1
* 112 8520
* 146 148
= 1 10862
spec 10478 70 10479
refl 408
law 10865
subst 10863 408 10861 10864 10866
= 10859 1204
= 10858 1
* 17 148
= 1 10870
= 10870 1
= 10870 70
refl 8520
law 10874
subst 10873 70 3731 9665 10875
subst 10872 10046 9909 10067 10876
subst 10871 8520 9909 10877 10875
* 17 64
= 10448 1
* 1 69
= 10457 59
refl 10881
law 10883
subst 10882 69 8227 9814 10884
* 3731 5
spec 9657 5 9658
* 70 5
= 10469 3731
refl 10888
law 10890
subst 10889 70 3731 9665 10891
= 1 10469
spec 9640 5 9670
subst 10893 10888 10879 10894 10891
subst 10880 10888 10886 10892 10895
subst 10880 10886 10881 10887 10896
subst 10880 10881 9909 10885 10897
= 10858 311
refl 83
law 10900
subst 10899 59 64 9633 10901
subst 10869 10879 9909 10898 10902
subst 10869 9909 8520 10878 10903
refl 10857
law 10905
subst 10868 83 8520 10904 10906
subst 10860 10861 408 10867 10907
spec 8916 59 8917
subst 10856 10857 408 10908 10909
gen 10910
gen 10911
gen 10912
gen 10913
mp 413 10854 10914
intro 10915
spec 395 1 1134
mp 302 10917 1134
* 168 1
* 17 9539
s 10920
= 10919 10921
imp 10922 89
all 10923
imp 10924 89
s 59
* 6 10926
= 10927 399
spec 10923 10926 1134
s 64
* 193 10930
* 1 1
* 1 10932
s 10933
= 10931 10934
subst 2244 5 193 1134 2246
* 6 5
s 10937
* 4397 10938
= 10939 1
+ 10932 10933
+ 10932 10941
+ 10932 10942
+ 1 10943
+ 1 10944
+ 1 10945
+ 51 10946
+ 51 10947
* 193 193
* 193 10949
s 10950
* 6 6
* 6 10952
s 10953
= 1 10954
= 10954 1
+ 10947 51
+ 397 398
+ 397 10958
+ 397 10959
+ 5 10960
+ 5 10961
+ 5 10962
+ 51 10963
+ 10964 51
= 10965 1
+ 10946 51
+ 51 10967
+ 10963 51
+ 51 10969
= 10970 289
= 10969 1
+ 51 10945
+ 1 10973
spec 9039 10945 9041
+ 10945 51
+ 1 10976
+ 10962 51
+ 5 10978
= 10979 8
= 10978 1
+ 51 10944
+ 1 10982
spec 9039 10944 9041
+ 10944 51
+ 1 10985
+ 10961 51
+ 5 10987
= 10988 8
= 10987 1
+ 51 10943
+ 1 10991
spec 9039 10943 9041
+ 10943 51
+ 1 10994
+ 10960 51
+ 5 10996
= 10997 8
= 10996 1
+ 51 10942
+ 10932 11000
+ 397 289
+ 397 1
+ 51 11003
= 11002 11004
+ 9539 8
+ 9539 1
+ 5 11007
= 11006 11008
all 11009
spec 34 10932 1134
spec 11010 51 11011
spec 11005 10942 11012
+ 10942 51
+ 10932 11014
+ 10959 51
+ 397 11016
= 11017 11003
= 11016 1
+ 51 10941
+ 10932 11020
spec 11005 10941 11012
+ 10941 51
+ 10932 11023
+ 10958 51
+ 397 11025
= 11026 11003
= 11025 1
+ 51 10933
+ 10932 11029
spec 11005 10933 11012
+ 10933 51
+ 10932 11032
+ 398 51
+ 397 11034
= 11035 11003
+ 398 1
+ 1 398
= 11037 11038
spec 15 10933 1134
spec 11039 51 11040
refl 11033
law 11042
subst 11036 11032 11029 11041 11043
+ 10958 1
+ 397 11037
= 11045 11046
+ 9539 5
+ 11048 1
= 11049 11006
all 11050
spec 23 10932 1134
spec 11051 10933 11052
spec 11047 51 11053
subst 11028 11033 11030 11044 11054
subst 11028 11030 11020 11031 11055
refl 11024
law 11057
subst 11027 11023 11020 11056 11058
+ 10959 1
+ 397 11045
= 11060 11061
spec 11051 10941 11052
spec 11062 51 11063
subst 11019 11024 11021 11059 11064
subst 11019 11021 11000 11022 11065
refl 11015
law 11067
subst 11018 11014 11000 11066 11068
+ 10960 1
+ 397 11060
= 11070 11071
spec 11051 10942 11052
spec 11072 51 11073
subst 10999 11015 11001 11069 11074
subst 10999 11001 10991 11013 11075
refl 10995
law 11077
subst 10998 10994 10991 11076 11078
+ 10961 1
+ 5 11070
= 11080 11081
spec 22 10943 7533
spec 11082 51 11083
subst 10990 10995 10992 11079 11084
subst 10990 10992 10982 10993 11085
refl 10986
law 11087
subst 10989 10985 10982 11086 11088
+ 10962 1
+ 5 11080
= 11090 11091
spec 22 10944 7533
spec 11092 51 11093
subst 10981 10986 10983 11089 11094
subst 10981 10983 10973 10984 11095
refl 10977
law 11097
subst 10980 10976 10973 11096 11098
+ 10963 1
+ 5 11090
= 11100 11101
spec 22 10945 7533
spec 11102 51 11103
subst 10972 10977 10974 11099 11104
subst 10972 10974 10947 10975 11105
refl 10968
law 11107
subst 10971 10967 10947 11106 11108
+ 10964 1
+ 51 11100
= 11110 11111
spec 9588 10946 9589
spec 11112 51 11113
subst 10966 10968 10948 11109 11114
s 10947
= 1 10965
+ 10947 0
s 11118
+ 10964 0
s 11120
= 11121 193
add0 10947
law 11123
refl 11119
law 11125
subst 11122 11118 10947 11124 11126
addS 10947 0
law 11128
subst 10966 11119 11116 11127 11129
refl 10957
law 11131
subst 11117 10957 11116 11130 11132
= 10954 193
= 10953 1
+ 1 10932
+ 1 11136
+ 51 11137
* 289 11138
+ 5 397
+ 5 11140
+ 51 11141
* 7748 11142
= 11143 1
+ 1 10942
+ 11138 11145
+ 5 10959
+ 11142 11147
= 11148 1
+ 11137 11145
+ 51 11150
+ 11141 11147
+ 51 11152
= 11153 289
= 11152 1
+ 11136 11145
+ 1 11156
+ 11140 11147
+ 5 11158
= 11159 8
= 11158 1
+ 10932 11145
+ 1 11162
+ 397 11147
+ 5 11164
= 11165 8
+ 397 8
+ 5 11003
= 11167 11168
spec 11010 1 11011
spec 11169 10942 11170
refl 11163
law 11172
subst 11166 11162 10944 11171 11173
+ 11140 1
= 11175 11168
spec 22 10932 7533
spec 11176 11145 11177
subst 11161 11163 10945 11174 11178
refl 11157
law 11180
subst 11160 11156 10945 11179 11181
+ 11141 1
+ 5 11175
= 11183 11184
spec 22 11136 7533
spec 11185 11145 11186
subst 11155 11157 10946 11182 11187
refl 11151
law 11189
subst 11154 11150 10946 11188 11190
+ 11142 1
+ 51 11183
= 11192 11193
spec 9588 11137 9589
spec 11194 11145 11195
subst 11149 11151 10947 11191 11196
* 51 11138
* 1 11138
+ 11198 11199
* 51 11142
* 5 11142
+ 11201 11202
= 11203 1
+ 11138 11199
+ 11142 11202
= 11206 11192
= 11202 1
* 1 11137
+ 52 11209
* 5 11141
+ 7584 11211
= 11212 1
+ 1 11209
+ 5 11211
= 11215 8
= 11211 1
* 1 11136
+ 10932 11218
* 5 11140
+ 397 11220
= 11221 11003
* 5 8
+ 397 59
= 11223 11224
spec 73 1 7637
spec 11225 10932 11226
refl 11219
law 11228
subst 11222 11218 10941 11227 11229
spec 11225 11136 11226
subst 11217 11219 10942 11230 11231
refl 11214
law 11233
subst 11216 11209 10942 11232 11234
+ 1 11211
= 11212 11236
refl 11210
law 11238
subst 11237 52 1 7645 11239
subst 11213 11214 11145 11235 11240
spec 7652 11137 7653
subst 11208 11210 11145 11241 11242
refl 11205
law 11244
subst 11207 11199 11145 11243 11245
+ 1 11202
= 11203 11247
= 11201 1
* 51 11137
+ 9713 11250
* 51 11141
+ 9713 11252
= 11253 1
+ 51 11250
+ 51 11252
= 11256 289
= 11252 1
* 51 11136
+ 55 11259
* 51 11140
+ 218 11261
= 11262 1
+ 1 11259
+ 5 11261
= 11265 8
= 11261 1
* 51 10932
+ 55 11268
* 51 397
+ 218 11270
= 11271 1
+ 1 11268
+ 5 11270
= 11274 8
spec 56 10932 1134
refl 11273
law 11277
subst 11275 11268 10932 11276 11278
+ 1 11270
= 11271 11280
refl 11269
law 11282
subst 11281 55 1 8134 11283
subst 11272 11273 11136 11279 11284
spec 9007 1 9008
spec 9006 10932 11286
subst 11267 11269 11136 11285 11287
refl 11264
law 11289
subst 11266 11259 11136 11288 11290
+ 1 11261
= 11262 11292
refl 11260
law 11294
subst 11293 55 1 8134 11295
subst 11263 11264 11137 11291 11296
spec 9006 11136 11286
subst 11258 11260 11137 11297 11298
refl 11255
law 11300
subst 11257 11250 11137 11299 11301
+ 1 11252
= 11253 11303
refl 11251
law 11305
subst 11304 9713 51 9728 11306
subst 11254 11255 11138 11302 11307
spec 9735 11137 9736
subst 11249 11251 11138 11308 11309
refl 11200
law 11311
subst 11248 11198 11138 11310 11312
subst 11204 11205 11146 11246 11313
spec 7752 1 7753
spec 7751 11138 11315
subst 11144 11200 11146 11314 11316
subst 11144 11146 10947 11197 11317
* 289 10949
* 7748 10952
= 11320 7749
= 10952 1
* 289 289
* 7748 7748
= 11324 1
+ 289 11136
spec 9587 11136 10177
* 1 289
+ 9733 11328
* 51 7748
* 5 7748
+ 11330 11331
= 11332 1
+ 289 11328
+ 7748 11331
= 11335 9586
= 11331 1
+ 52 10932
+ 7584 397
+ 1 397
= 11339 11340
refl 11338
law 11342
subst 11341 52 1 7645 11343
spec 7652 1 7653
subst 11337 11338 11136 11344 11345
refl 11334
law 11347
subst 11336 11328 11136 11346 11348
+ 1 11331
= 11332 11350
= 11330 1
+ 9713 218
= 11353 1
+ 51 55
+ 51 218
= 11356 289
refl 11355
law 11358
subst 11357 55 1 8134 11359
+ 1 218
= 11353 11361
refl 9734
law 11363
subst 11362 9713 51 9728 11364
subst 11354 11355 289 11360 11365
spec 9735 1 9736
subst 11352 9734 289 11366 11367
refl 11329
law 11369
subst 11351 9733 289 11368 11370
subst 11333 11334 11326 11349 11371
spec 7751 289 11315
subst 11325 11329 11326 11372 11373
subst 11325 11326 11138 11327 11374
* 289 193
* 7748 6
= 11377 7749
refl 11376
law 11379
subst 11378 193 289 10200 11380
* 1 6
= 10952 11382
refl 10949
law 11384
subst 11383 193 289 10200 11385
subst 11322 11376 11323 11381 11386
subst 11322 11323 11138 11375 11387
refl 11319
law 11389
subst 11321 10949 11138 11388 11390
* 1 10952
= 10953 11392
refl 10950
law 11394
subst 11393 193 289 10200 11395
subst 11135 11319 11139 11391 11396
subst 11135 11139 10947 11318 11397
refl 10951
law 11399
subst 11134 10950 10947 11398 11400
subst 10956 11116 10957 11133 11401
subst 10956 10957 10948 11115 11402
subst 10955 10951 10948 11403 11400
+ 51 289
+ 51 11136
* 11405 11406
+ 51 7748
+ 51 11140
* 11408 11409
= 11410 1
+ 1 11145
+ 51 11412
+ 11406 11413
+ 5 11147
+ 51 11415
+ 11409 11416
= 11417 1
+ 11136 11413
+ 51 11419
+ 11140 11416
+ 51 11421
= 11422 289
= 11421 1
+ 10932 11413
+ 1 11425
+ 397 11416
+ 5 11427
= 11428 8
= 11427 1
+ 10932 11412
+ 51 11431
+ 397 11415
+ 51 11433
= 11434 289
= 11433 1
spec 11169 11145 11170
subst 11436 11163 10945 11174 11437
refl 11432
law 11439
subst 11435 11431 10945 11438 11440
spec 11005 11412 11012
subst 11430 11432 10973 11441 11442
refl 11426
law 11444
subst 11429 11425 10973 11443 11445
spec 11176 11413 11177
subst 11424 11426 10974 11446 11447
subst 11424 10974 10947 10975 11448
refl 11420
law 11450
subst 11423 11419 10947 11449 11451
+ 11409 1
+ 51 11175
= 11453 11454
spec 9588 11136 9589
spec 11455 11413 11456
subst 11418 11420 10948 11452 11457
* 51 11406
* 289 11406
+ 11459 11460
* 51 11409
* 7748 11409
+ 11462 11463
= 11464 1
+ 11406 11460
+ 11409 11463
= 11467 11453
= 11463 1
+ 1 10941
+ 11406 11470
+ 5 10958
+ 11409 11472
= 11473 1
+ 11136 11470
+ 51 11475
+ 11140 11472
+ 51 11477
= 11478 289
= 11477 1
+ 10932 11470
+ 1 11481
+ 397 11472
+ 5 11483
= 11484 8
spec 11169 10941 11170
refl 11482
law 11487
subst 11485 11481 11145 11486 11488
spec 11176 11470 11177
subst 11480 11482 11412 11489 11490
refl 11476
law 11492
subst 11479 11475 11412 11491 11493
spec 11455 11470 11456
subst 11474 11476 11413 11494 11495
* 1 11406
+ 11459 11497
* 5 11409
+ 11462 11499
= 11500 1
+ 11406 11497
+ 11409 11499
= 11503 11453
= 11499 1
+ 52 11218
+ 7584 11220
= 11507 1
+ 1 11218
+ 5 11220
= 11510 8
refl 11509
law 11512
subst 11511 11218 10941 11227 11513
+ 1 11220
= 11507 11515
refl 11506
law 11517
subst 11516 52 1 7645 11518
subst 11508 11509 11470 11514 11519
spec 7652 11136 7653
subst 11505 11506 11470 11520 11521
refl 11502
law 11523
subst 11504 11497 11470 11522 11524
+ 1 11499
= 11500 11526
= 11462 1
+ 9713 11259
+ 9713 11261
= 11530 1
+ 51 11259
+ 51 11261
= 11533 289
refl 11532
law 11535
subst 11534 11259 11136 11288 11536
= 11530 11292
refl 11529
law 11539
subst 11538 9713 51 9728 11540
subst 11531 11532 11406 11537 11541
spec 9735 11136 9736
subst 11528 11529 11406 11542 11543
refl 11498
law 11545
subst 11527 11459 11406 11544 11546
subst 11501 11502 11471 11525 11547
spec 7751 11406 11315
subst 11469 11498 11471 11548 11549
subst 11469 11471 11413 11496 11550
refl 11466
law 11552
subst 11468 11460 11413 11551 11553
+ 1 11463
= 11464 11555
refl 11461
law 11557
subst 11556 11459 11406 11544 11558
subst 11465 11466 11414 11554 11559
* 11408 1
+ 55 7749
= 11561 11562
spec 7752 289 7753
spec 11563 11406 11564
subst 11411 11461 11414 11560 11565
subst 11411 11414 10948 11458 11566
* 193 1
s 11568
* 11405 11569
* 11408 10938
= 11571 11561
= 10938 1
+ 11136 51
+ 11140 51
= 11575 1
+ 51 10932
+ 1 11577
spec 9039 10932 9041
+ 10932 51
+ 1 11580
+ 397 51
+ 5 11582
= 11583 8
= 11003 11340
spec 15 10932 1134
spec 11585 51 11586
refl 11581
law 11588
subst 11584 11580 11577 11587 11589
spec 11176 51 11177
subst 11576 11581 11578 11590 11591
subst 11576 11578 11406 11579 11592
s 11136
= 1 11575
+ 11136 0
s 11596
+ 11140 0
s 11598
= 11599 193
add0 11136
law 11601
refl 11597
law 11603
subst 11600 11596 11136 11602 11604
addS 11136 0
law 11606
subst 11576 11597 11594 11605 11607
refl 11574
law 11609
subst 11595 11574 11594 11608 11610
= 10938 193
= 10937 1
* 289 1
* 7748 5
= 11615 1
+ 55 10932
+ 218 397
= 11618 11340
refl 11617
law 11620
subst 11619 55 1 8134 11621
spec 7751 1 11315
subst 11616 11617 11136 11622 11623
= 10937 64
refl 11568
law 11626
subst 11625 193 289 10200 11627
subst 11613 11614 11136 11624 11628
refl 11569
law 11630
subst 11612 11568 11136 11629 11631
subst 11573 11594 11574 11611 11632
subst 11573 11574 11406 11593 11633
refl 11570
law 11635
subst 11572 11569 11406 11634 11636
* 1 10938
= 10939 11638
s 193
= 4397 1
+ 289 51
+ 7748 51
= 11643 1
+ 51 10181
+ 51 10152
= 11646 289
refl 11645
law 11648
subst 11647 10181 289 10183 11649
spec 9587 51 10177
subst 11644 11645 11405 11650 11651
s 289
= 1 11643
+ 289 0
s 11655
+ 7748 0
s 11657
= 11658 193
add0 289
law 11660
refl 11656
law 11662
subst 11659 11655 289 11661 11663
addS 289 0
law 11665
subst 11644 11656 11653 11664 11666
refl 11642
law 11668
subst 11654 11642 11653 11667 11669
= 4397 193
refl 11640
law 11672
subst 11671 193 289 10200 11673
subst 11641 11653 11642 11670 11674
subst 11641 11642 11405 11652 11675
* 11640 11569
refl 11677
law 11678
subst 11639 11640 11405 11676 11679
subst 10940 11570 11407 11637 11680
subst 10940 11407 10948 11567 11681
subst 10940 10948 10951 11404 11682
subst 10935 193 5 10936 11683
mp 10928 10929 11684
intro 11685
mp 10925 1134 11686
intro 11687
gen 11688
mp 196 10918 11689
intro 11690
dne 11691
intro 11692
gen 11693
mp 405 10916 11694
intro 11695
spec 198 1 1134
= 0 1
imp 11698 89
imp 302 11699
spec 189 0 1134
spec 11700 1 11701
mp 302 11702 1134
subst 1952 1 0 1134 1972
mp 11698 11703 11704
intro 11705
mp 192 11697 11706
intro 11707
gen 11708
mp 396 11696 11709
intro 11710
imp 383 89
all 11712
= 6147 17
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 673 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
* 193 5
spec 373 11724 1134
spec 11723 17 11725
imp 681 89
all 11727
imp 11728 89
spec 11727 1 1134
imp 6154 681
* 438 1
+ 11732 5
= 11733 569
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 3865 11738
imp 11739 89
imp 11740 3874
all 11741
= 376 576
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 242 11747
imp 11748 89
= 576 244
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 242 11754
imp 11755 89
imp 11749 11756
all 11757
all 11758
spec 387 112 1134
spec 11759 17 11760
spec 11742 5 11761
spec 11731 1 11762
mp 383 11763 1134
mp 251 11730 11764
intro 11765
mp 11729 1134 11766
intro 11767
gen 11768
mp 11713 11726 11769
intro 11770
dne 11771
gen 11772
gen 11773
gen 11774
mp 394 11711 11775
intro 11776
mp 382 1134 6293
intro 11778
dne 11779
mp 242 1134 11780
mp 380 1134 1134
intro 11782
intro 11783
mp 382 1134 11784
intro 11785
dne 11786
spec 521 1 1134
= 252 1
= 1 6306
subst 11790 376 127 1134 6317
subst 11789 376 244 6318 11791
mp 245 11788 11792
intro 11793
mp 523 1134 11794
intro 11795
gen 11796
mp 379 11787 11797
intro 11798
dne 11799
mp 248 11781 11800
intro 11801
intro 11802
gen 11803
gen 11804
gen 11805
gen 11806
mp 388 11777 11807
intro 11808
= 362 168
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 360 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 372 11819
all 11820
= 7 168
imp 11822 89
all 11823
imp 11824 89
+ 10919 5
= 11826 0
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
ind 372
+ 58 0
= 11838 0
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 293 11843
imp 11844 89
spec 11834 0 1134
mp 293 1134 10118
* 193 0
+ 11848 0
= 11849 0
spec 11840 0 1134
* 6 0
+ 11852 0
= 11853 1
mul0 193
law 11855
add0 11848
law 11857
subst 11854 11848 0 11856 11858
mp 11850 11851 11859
intro 11860
mp 11842 11847 11861
intro 11862
mp 11845 11846 11863
intro 11864
mp 11836 11837 11865
+ 628 5
= 11867 356
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 9207 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
mp 366 1134 1134
intro 11878
intro 11879
mp 368 1134 11880
intro 11881
dne 11882
+ 6355 5
= 11884 618
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 9298 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
= 6 356
imp 11895 89
= 4089 618
imp 11897 89
all 11898
imp 11899 89
+ 628 168
= 11901 356
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11900 11906
imp 11907 89
spec 11892 6 1134
imp 10151 89
= 4094 5
imp 11911 89
all 11912
imp 11913 89
imp 11910 11914
imp 3311 11915
spec 210 6 1134
spec 11916 356 11917
mp 5468 11918 1134
mp 11896 11919 1134
mp 11900 1134 11920
+ 361 6
= 11922 168
spec 11903 1 1134
+ 625 168
= 11925 1
s 362
s 6339
= 11928 193
refl 11927
law 11930
subst 11929 362 17 1134 11931
addS 361 5
law 11933
subst 11926 11927 168 11932 11934
mp 11923 11924 11935
intro 11936
mp 11905 11921 11937
intro 11938
mp 11908 11909 11939
intro 11940
mp 11894 1134 11941
intro 11942
+ 628 0
= 11944 356
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 7105 11949
imp 11950 89
spec 11892 0 1134
spec 293 112 1134
mp 7105 1134 11953
* 356 193
+ 11955 0
= 11956 168
spec 11946 193 1134
+ 6782 0
= 11959 1
+ 361 356
= 6623 1
+ 64 1
+ 64 168
= 11963 11964
= 1 618
= 1 168
refl 6
law 11968
subst 11967 6 356 1134 11969
refl 356
law 11971
subst 11966 356 6 11970 11972
+ 58 6
refl 11974
law 11975
subst 11965 6 356 11973 11976
subst 11962 11922 168 11935 11977
mulS 356 1
law 11979
add0 11955
law 11981
subst 11960 11955 11961 11980 11982
subst 11960 11961 168 11978 11983
mp 11957 11958 11984
intro 11985
mp 11948 11954 11986
intro 11987
mp 11951 11952 11988
intro 11989
mp 11894 1134 11990
intro 11991
mp 11896 11943 11992
intro 11993
dne 11994
mp 11894 1134 11995
intro 11996
gen 11997
mp 365 11883 11998
intro 11999
dne 12000
intro 12001
mp 368 1134 6513
intro 12003
dne 12004
mp 360 12002 12005
mp 11877 1134 12006
intro 12007
gen 12008
mp 371 1134 12009
intro 12010
dne 12011
intro 12012
gen 12013
mp 11821 11866 12014
gen 12015
mp 374 11809 12016
intro 12017
= 8 356
imp 12019 89
all 12020
imp 12021 89
imp 12022 341
imp 302 12023
all 12024
imp 12025 345
imp 12026 89
imp 12027 89
imp 302 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 353 12033
all 12034
= 8 0
imp 12036 89
all 12037
imp 12038 89
imp 12039 341
imp 302 12040
all 12041
imp 12042 200
imp 12043 89
imp 12044 89
imp 302 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
ind 353
= 59 168
imp 12052 89
all 12053
imp 12054 89
imp 12039 12055
imp 302 12056
all 12057
imp 102 89
imp 12058 12059
imp 12060 89
imp 12061 89
imp 293 12062
imp 12063 89
spec 12048 193 1134
= 289 0
imp 12066 89
all 12067
imp 12068 89
spec 181 0 1134
imp 108 302
imp 298 12071
all 12072
spec 125 51 1134
spec 12073 1 12074
spec 12072 0 12075
mp 302 12076 1134
mp 12039 12077 1134
mp 12069 12070 12078
intro 12079
dne 12080
intro 12081
intro 12082
gen 12083
mp 12058 1134 12084
mp 102 12085 6129
intro 12086
mp 12061 11847 12087
intro 12088
mp 12064 12065 12089
intro 12090
mp 12050 12051 12091
= 8 618
imp 12093 89
all 12094
imp 12095 89
imp 12096 341
imp 302 12097
all 12098
imp 692 89
imp 12099 12100
imp 12101 89
imp 12102 89
imp 302 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
* 5 168
= 289 12109
imp 12110 89
all 12111
imp 12112 89
* 17 356
= 59 12114
imp 12115 89
all 12116
imp 12117 89
imp 12022 12118
imp 302 12119
all 12120
= 113 12109
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12121 12126
imp 12127 89
imp 12128 89
imp 12113 12129
imp 12130 89
spec 12106 11382 1134
= 289 168
imp 12133 89
all 12134
imp 12135 89
spec 309 1 1134
spec 308 6 12137
mp 302 12138 1134
spec 293 5 1134
mp 12136 12139 12140
mp 12113 1134 12141
imp 11967 89
= 70 112
imp 12144 89
all 12145
imp 12146 89
= 70 148
imp 12148 89
all 12149
imp 12150 89
imp 12147 12151
spec 322 1 1134
spec 321 5 12153
spec 12152 168 12154
imp 421 473
imp 302 12156
spec 12157 1 1134
mp 302 12158 1134
spec 324 17 9421
spec 209 168 6879
mp 12022 12161 1134
mp 12143 12162 1134
mp 360 12160 12163
mp 337 12159 12164
mp 341 12155 12165
mp 12118 1134 12166
intro 12167
= 64 12109
spec 12116 5 1134
= 3731 12114
subst 1952 1 168 1134 1972
* 1 356
= 361 12173
spec 66 168 1134
spec 12174 5 12175
subst 12171 168 1 12172 12176
mp 12169 12170 12177
intro 12178
mp 12118 1134 12179
intro 12180
mp 12143 12168 12181
intro 12182
dne 12183
intro 12184
intro 12185
gen 12186
mp 12121 1134 12187
= 8 12109
imp 12189 89
all 12190
imp 12191 89
spec 5257 1 5258
spec 7046 11382 12193
mp 121 12194 1134
spec 332 1 1134
spec 331 6 12196
mp 12136 12197 12140
mp 12192 12195 12198
mp 12125 12188 12199
intro 12200
mp 12128 12142 12201
intro 12202
mp 12131 12132 12203
intro 12204
intro 12205
mp 121 1134 1134
intro 12207
intro 12208
mp 346 1134 12209
intro 12210
dne 12211
mp 121 12206 12212
intro 12213
mp 344 1134 1134
intro 12215
intro 12216
mp 346 1134 12217
intro 12218
dne 12219
mp 344 12214 12220
intro 12221
mp 347 1134 1134
intro 12223
intro 12224
mp 349 1134 12225
intro 12226
dne 12227
mp 347 12222 12228
intro 12229
mp 349 1134 5425
intro 12231
dne 12232
mp 302 12230 12233
intro 12234
mp 350 12235 1134
mp 12108 1134 12236
intro 12237
gen 12238
mp 352 1134 12239
intro 12240
dne 12241
intro 12242
gen 12243
mp 12035 12092 12244
gen 12245
mp 355 12018 12246
intro 12247
+ 7587 1
= 12249 69
imp 12250 89
all 12251
imp 12252 89
= 25 7587
imp 12254 89
all 12255
imp 12256 89
= 113 8408
imp 12258 89
all 12259
imp 12260 89
+ 8408 1
= 12262 5
imp 12263 89
all 12264
imp 12265 89
imp 12266 121
imp 12261 12267
spec 7047 7584 7048
spec 12268 59 12269
= 5 7584
spec 6886 7584 6887
= 1 7587
refl 7584
law 12274
subst 12273 7584 5 1974 12275
mp 12271 12272 12276
mp 12257 12270 12277
= 12262 148
imp 12279 89
all 12280
imp 12281 89
imp 302 12282
imp 9229 12283
= 147 1340
imp 12285 89
all 12286
imp 12287 89
imp 108 12288
imp 7097 12289
all 12290
= 2337 112
imp 12292 89
all 12293
imp 12294 89
* 252 17
+ 12296 1
= 12297 148
imp 12298 89
all 12299
imp 12300 89
imp 108 12301
imp 12295 12302
all 12303
all 12304
spec 157 5 1134
spec 12305 5 12306
spec 12291 51 12307
spec 12284 1 12308
mp 5460 12309 5462
mp 302 12310 1134
mp 12253 12278 12311
intro 12312
gen 12313
gen 12314
mp 333 12248 12315
intro 12316
+ 2359 1
= 12318 10152
imp 12319 89
all 12320
imp 12321 89
= 2414 18
imp 12323 89
all 12324
imp 12325 89
imp 12326 7044
all 12327
spec 166 5 1134
spec 12328 1 12329
spec 164 51 12330
= 169 10152
imp 12332 89
all 12333
imp 12334 89
= 12318 168
imp 12336 89
all 12337
imp 12338 89
+ 2364 1
= 12340 356
imp 12341 89
all 12342
imp 12343 89
= 12340 5
imp 12345 89
all 12346
imp 12347 89
imp 3311 12348
imp 12344 12349
+ 2401 1
= 12351 17
imp 12352 89
all 12353
imp 12354 89
= 12351 5
imp 12356 89
all 12357
imp 12358 89
imp 108 12359
imp 12355 12360
all 12361
spec 125 10152 1134
spec 12362 6 12363
spec 12350 10181 12364
= 10152 6
imp 10155 12348
spec 110 10152 1134
spec 12367 6 12368
subst 11967 6 7748 10170 11969
subst 10155 7748 6 12370 10153
mp 12366 12369 12371
mp 12339 12365 12372
= 7 10152
imp 12374 89
all 12375
imp 12376 89
= 722 168
imp 12378 89
all 12379
imp 12380 89
imp 186 3311
imp 12381 12382
spec 3324 193 3325
spec 12383 10181 12384
mp 173 12385 1134
= 193 10181
imp 10180 186
spec 110 193 1134
spec 12388 10181 12389
subst 10184 10181 289 10183 10198
subst 10180 289 10181 12391 10200
mp 12387 12390 12392
mp 12377 12386 12393
mp 12335 12373 12394
mp 12322 12331 12395
intro 12396
gen 12397
gen 12398
mp 326 12317 12399
intro 12400
= 1204 406
imp 12402 89
all 12403
imp 12404 89
* 112 64
= 12406 69
spec 12403 64 1134
* 127 8227
= 12409 1
* 311 5
* 1340 17
= 12412 3731
refl 12411
law 12414
subst 12413 311 17 1134 12415
= 1 12412
spec 2273 5 2280
subst 12417 12411 12406 12418 12415
subst 12410 12411 69 12416 12419
mp 12407 12408 12420
intro 12421
mp 12405 1134 12422
intro 12423
gen 12424
mp 314 1134 12425
intro 12426
dne 12427
intro 12428
gen 12429
gen 12430
gen 12431
mp 323 12401 12432
intro 12433
+ 9713 1
= 12435 69
imp 12436 89
all 12437
imp 12438 89
= 289 9713
imp 12440 89
all 12441
imp 12442 89
= 12435 5
imp 12444 89
all 12445
imp 12446 89
imp 12447 302
imp 12443 12448
spec 12073 9713 12074
spec 12449 59 12450
= 51 9713
= 51 1
imp 12453 302
spec 110 51 1134
spec 12454 9713 12455
= 1 9713
refl 9713
law 12458
subst 12457 9713 51 9728 12459
mp 12452 12456 12460
mp 12443 12451 12461
= 12435 148
imp 12463 89
all 12464
imp 12465 89
imp 302 12466
imp 550 12467
= 7116 1340
imp 12469 89
all 12470
imp 12471 89
imp 108 12472
imp 417 12473
all 12474
spec 7131 5 7132
spec 12475 51 12476
spec 12468 1 12477
mp 298 12478 1134
mp 302 12479 1134
mp 12439 12462 12480
intro 12481
intro 12482
gen 12483
gen 12484
mp 310 12434 12485
intro 12486
imp 97 293
spec 175 0 1134
spec 12488 1 12489
mp 97 12490 9189
gen 12491
mp 294 12487 12492
intro 12493
= 51 225
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 223 12499
imp 12500 89
= 51 244
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 242 12506
imp 12507 89
s 2255
+ 12509 1
= 12510 258
imp 12511 89
all 12512
imp 12513 89
+ 263 2255
= 51 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12508 12522
imp 236 12523
all 12524
all 12525
imp 12501 89
imp 12526 12527
imp 12528 89
imp 12529 89
imp 12501 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
spec 285 51 1134
s 9713
= 217 12537
imp 12538 89
all 12539
imp 12540 89
* 1 12537
+ 12542 51
= 51 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12541 12548
imp 12549 89
* 168 51
s 12551
= 7 12552
imp 12553 89
all 12554
imp 12555 89
* 1 12552
+ 12557 5
= 51 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12556 12563
imp 12564 89
s 8203
+ 12566 1
* 256 51
s 12568
= 12567 12569
imp 12570 89
all 12571
imp 12572 89
* 1 12569
+ 12574 8203
= 51 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12573 12580
imp 12581 89
imp 12565 12582
imp 236 12583
all 12584
all 12585
imp 12550 89
imp 12586 12587
imp 12588 89
imp 12589 89
imp 12550 12590
imp 12591 89
spec 12533 51 1134
+ 216 0
= 12594 12537
spec 12539 0 1134
= 12594 1
+ 51 51
= 1 12537
= 12537 1
= 1 12598
= 12598 1
+ 51 0
s 12603
= 12604 193
add0 51
law 12606
refl 12604
law 12608
subst 12605 12603 51 12607 12609
addS 51 0
law 12611
subst 12602 12604 216 12610 12612
refl 12598
law 12614
subst 12601 12598 216 12613 12615
= 12537 193
refl 12537
law 12618
subst 12617 9713 51 9728 12619
subst 12600 216 12598 12616 12620
subst 12599 12537 12598 12621 12619
+ 12598 0
add0 12598
law 12624
= 12594 10186
refl 12594
law 12627
subst 12626 216 12598 12616 12628
subst 12597 12623 12598 12625 12629
subst 12597 12598 12537 12622 12630
mp 12595 12596 12631
intro 12632
mp 12541 1134 12633
* 0 12537
+ 12635 51
= 51 12636
spec 12545 0 1134
= 1 12636
= 12636 1
+ 0 51
spec 3 51 1134
= 12636 10181
= 12635 1
* 0 12598
spec 49 12598 1134
= 12635 48
refl 12635
law 12648
subst 12647 12537 12598 12621 12649
subst 12644 12645 0 12646 12650
refl 12636
law 12652
subst 12643 12635 0 12651 12653
subst 12640 12641 51 12642 12654
subst 12639 12636 51 12655 12653
mp 12637 12638 12656
intro 12657
mp 12547 12634 12658
intro 12659
mp 12550 1134 12660
mp 12586 1134 5524
mp 12550 12662 12660
intro 12663
mp 12589 12661 12664
intro 12665
mp 12592 12593 12666
intro 12667
mp 12535 12536 12668
intro 12669
gen 12670
mp 288 12494 12671
intro 12672
spec 3324 1 3325
spec 9183 5 12674
spec 4378 1 4379
mp 108 12676 1134
mp 187 12677 1134
mp 186 12675 12678
mp 204 12679 1134
mp 5505 5506 12680
intro 12681
dne 12682
intro 12683
intro 12684
gen 12685
gen 12686
mp 215 12673 12687
intro 12688
mp 192 11697 1134
= 619 112
imp 12691 89
all 12692
imp 12693 89
spec 12692 1 1134
+ 618 5
= 12696 1
= 1 133
refl 135
law 12699
subst 12698 135 17 1134 12700
subst 2977 17 135 12701 2985
= 12696 128
+ 51 2360
+ 112 193
+ 127 6
= 1 12706
= 12706 1
+ 127 7748
= 12709 1
+ 51 2413
= 12711 289
spec 7978 1 7979
refl 2392
law 12714
subst 12712 113 2360 12713 12715
+ 127 289
+ 51 128
= 12717 12718
spec 7990 51 7991
spec 12719 1 12720
subst 12710 2392 12704 12716 12721
= 12706 128
refl 12705
law 12724
subst 12723 193 289 10200 12725
subst 12708 2391 12704 12722 12726
subst 12707 12705 12704 12727 12725
+ 2331 1
+ 2389 5
= 12730 1
+ 2389 1
= 12732 12718
spec 9588 112 9589
spec 12733 1 12734
subst 12731 2392 12704 12716 12735
= 12696 13
refl 722
law 12738
subst 12737 356 2331 8582 12739
subst 12697 12729 12704 12736 12740
subst 12697 12704 12705 12728 12741
subst 12703 193 5 10936 12742
subst 12697 135 17 12702 12743
mp 9178 12695 12744
intro 12745
mp 12694 1134 12746
intro 12747
gen 12748
mp 196 12690 12749
intro 12750
dne 12751
mp 9181 1134 12752
intro 12753
= 112 113
subst 12755 0 1 11704 2013
subst 3607 25 5 1134 12756
mp 37 1134 12757
intro 12758
dne 12759
mp 9181 1134 12760
intro 12761
mp 192 12754 12762
intro 12763
dne 12764
mp 9181 1134 12765
intro 12766
gen 12767
mp 107 1134 12768
intro 12769
dne 12770
intro 12771
intro 12772
gen 12773
gen 12774
mp 211 12689 12775
intro 12776
imp 186 89
= 8 168
imp 12779 89
all 12780
imp 12781 89
imp 12778 12782
all 12783
imp 206 12784
all 12785
imp 97 89
imp 12787 12039
all 12788
ind 206
mp 97 1134 9189
intro 12791
dne 12792
intro 12793
gen 12794
mp 12789 12790 12795
= 25 356
imp 12797 89
all 12798
imp 12799 89
spec 175 1 1134
spec 174 17 12801
imp 12100 421
spec 12803 1 1134
= 619 6
imp 12805 89
all 12806
imp 12807 89
imp 692 12808
spec 175 17 1134
spec 12809 1 12810
mp 121 12811 1134
subst 3321 193 5 10936 12812
mp 9181 1134 12813
intro 12814
mp 345 12804 12815
mp 337 12802 12816
subst 12096 193 5 10936 12817
mp 12800 1134 12818
intro 12819
gen 12820
mp 196 12690 12821
intro 12822
dne 12823
mp 12782 1134 12824
intro 12825
spec 97 6 1134
subst 12022 0 1 11704 12827
mp 12782 1134 12828
intro 12829
mp 192 12826 12830
intro 12831
dne 12832
intro 12833
gen 12834
intro 12835
gen 12836
mp 12786 12796 12837
mp 207 12777 12838
intro 12839
= 193 0
imp 12841 89
= 6 193
imp 12843 89
all 12844
imp 12845 89
imp 12842 12846
imp 198 12847
all 12848
= 0 0
imp 12850 89
= 0 193
imp 12852 89
all 12853
imp 12854 89
imp 12851 12855
ind 198
refl 0
law 12858
mp 12850 1134 12859
intro 12860
dne 12861
intro 12862
mp 12856 12857 12863
= 193 193
spec 12844 1 1134
refl 193
law 12867
mp 12865 12866 12868
intro 12869
intro 12870
intro 12871
gen 12872
mp 12849 12864 12873
mp 199 12840 12874
intro 12875
mp 186 12675 1134
spec 110 1 1134
spec 109 5 12878
subst 2244 5 1 1134 2246
mp 1952 12879 12880
mp 204 12877 12881
mp 5505 5506 12882
intro 12883
intro 12884
gen 12885
gen 12886
mp 190 12876 12887
intro 12888
nz 1
law 12890
+ 5 193
= 12892 10156
+ 1 6
= 12894 10186
= 6 0
imp 12895 12896
+ 1 168
= 12898 13
= 168 5
imp 12899 12900
all 12901
spec 46 193 1134
spec 12902 0 12903
spec 12897 5 12904
+ 17 6
= 12906 1
= 1 2006
refl 10156
law 12909
subst 12908 10156 5 10160 12910
subst 10136 5 10156 12911 1134
+ 17 7748
= 12913 1
+ 17 289
= 12915 10145
spec 7832 51 7833
spec 12916 1 12917
subst 12914 9038 10133 10143 12918
= 12906 25
refl 12892
law 12921
subst 12920 193 289 10200 12922
subst 12907 9037 10133 12919 12923
subst 12907 10133 7 10175 12924
subst 12907 7 10156 12912 12925
mp 12893 12905 12926
mp 12841 12891 12927
mp 89 1134 12928
intro 12929
gen 12930
mp 179 1134 12931
intro 12932
dne 12933
intro 12934
gen 12935
mp 182 12889 12936
intro 12937
spec 12379 1 1134
+ 356 5
= 12940 193
= 1 135
refl 25
law 12943
subst 12942 25 5 1134 12944
subst 2244 5 25 12945 2246
= 12940 1
+ 51 42
s 25
s 135
= 1 12950
= 12950 1
+ 42 51
+ 5 112
+ 12954 51
= 12955 1
+ 1 2329
spec 9039 17 9041
+ 1 2359
+ 5 2364
= 12960 8
refl 12959
law 12962
subst 12961 2359 2329 2363 12963
+ 12954 1
= 12965 7830
spec 22 17 7533
spec 12966 51 12967
subst 12956 12959 12957 12964 12968
subst 12956 12957 12948 12958 12969
s 42
= 1 12955
+ 42 0
s 12973
+ 12954 0
s 12975
= 12976 193
add0 42
law 12978
refl 12974
law 12980
subst 12977 12973 42 12979 12981
addS 42 0
law 12983
subst 12956 12974 12971 12982 12984
refl 12953
law 12986
subst 12972 12953 12971 12985 12987
= 12950 193
spec 2361 1 2362
refl 12949
law 12991
subst 12989 25 42 12990 12992
subst 12952 12971 12953 12988 12993
subst 12952 12953 12948 12970 12994
subst 12951 12949 12948 12995 12992
+ 2331 5
= 12997 1
+ 51 135
= 12999 289
refl 10145
law 13001
subst 13000 25 42 12990 13002
= 12729 2392
spec 9588 17 9589
spec 13004 1 13005
subst 12998 10145 12948 13003 13006
= 12940 13
refl 169
law 13009
subst 13008 168 2329 2379 13010
subst 12947 10144 12948 13007 13011
subst 12947 12948 12949 12996 13012
subst 12941 25 5 12946 13013
mp 170 12939 13014
intro 13015
mp 12381 1134 13016
intro 13017
gen 13018
mp 107 1134 13019
intro 13020
dne 13021
intro 13022
gen 13023
gen 13024
mp 176 12938 13025
intro 13026
spec 130 1 1134
+ 113 5
= 13029 18
= 2414 113
= 2413 112
imp 13031 13032
= 4936 8
= 4935 5
imp 13034 13035
all 13036
spec 40 113 1134
spec 13037 17 13038
spec 13033 5 13039
+ 2413 17
= 13041 1
+ 1 12954
+ 133 5
= 1 13044
= 13044 1
+ 2324 5
= 13047 1
+ 5 2360
spec 32 112 7848
+ 17 2413
= 13051 25
refl 7830
law 13053
subst 13052 113 2360 12713 13054
+ 2324 1
+ 17 128
= 13056 13057
spec 7490 112 7491
spec 13058 1 13059
subst 13048 7830 13049 13055 13060
subst 13048 13049 13043 13050 13061
= 13044 13
spec 7978 5 7979
refl 159
law 13065
subst 13063 135 12954 13064 13066
subst 13046 12965 13043 13062 13067
subst 13045 159 13043 13068 13066
+ 2360 5
+ 5 127
+ 13071 17
= 13072 1
+ 1 135
+ 5 133
= 13075 8
refl 13074
law 13077
subst 13076 135 12954 13064 13078
+ 13071 1
= 13080 2395
spec 22 112 7533
spec 13081 5 13082
subst 13073 13074 13043 13079 13083
= 13041 42
refl 13029
law 13086
subst 13085 113 2360 12713 13087
subst 13042 13070 13043 13084 13088
subst 13042 13043 159 13069 13089
subst 13042 159 18 1134 13090
mp 13030 13040 13091
mp 114 13028 13092
intro 13093
mp 132 1134 13094
intro 13095
gen 13096
mp 162 1134 13097
intro 13098
dne 13099
intro 13100
gen 13101
gen 13102
gen 13103
mp 167 13027 13104
intro 13105
+ 1095 1
= 13107 146
imp 13108 89
all 13109
imp 13110 89
+ 2170 1
= 13112 1095
imp 13113 89
all 13114
imp 13115 89
+ 8203 1204
+ 1095 13117
= 13118 146
spec 13114 13117 1134
+ 3900 64
+ 2170 13121
= 13122 1015
= 1 7377
refl 532
law 13125
subst 13124 532 127 1134 13126
subst 6308 127 532 13127 6310
* 7377 5
+ 3900 13129
+ 2170 13130
* 7377 1
= 13131 13132
= 1 2413
refl 113
law 13135
subst 13134 113 17 1134 13136
subst 2977 17 113 13137 2985
= 13131 1
+ 8203 854
+ 2049 13140
+ 64 13141
* 532 113
* 7377 2413
= 1 13144
= 13144 1
+ 5 252
* 13147 2360
+ 17 569
* 13149 13071
= 13150 1
+ 64 8203
+ 2049 854
+ 13152 13153
+ 8227 3900
+ 894 3808
+ 13155 13156
= 13157 1
+ 8203 13153
+ 64 13159
+ 3900 13156
+ 8227 13161
= 13162 8245
+ 3900 7460
+ 894 9573
= 13164 13165
spec 10607 2049 10608
spec 13166 854 13167
refl 13160
law 13169
subst 13163 13159 13141 13168 13170
+ 13155 1
+ 8227 9573
= 13172 13173
spec 8355 8203 8356
spec 13174 13153 13175
subst 13158 13160 13142 13171 13176
* 5 2360
* 252 2360
+ 13178 13179
* 17 13071
* 569 13071
+ 13181 13182
= 13183 1
+ 13152 13179
+ 13155 13182
= 13186 13172
= 13182 1
+ 1209 1095
+ 8055 2170
= 13190 1
+ 2049 1095
+ 894 2170
= 13193 7460
spec 8062 112 8063
refl 13192
law 13196
subst 13194 1095 854 13195 13197
+ 1 2170
= 13190 13199
refl 13189
law 13201
subst 13200 1209 2049 8064 13202
subst 13191 13192 13153 13198 13203
* 569 8
+ 8055 8061
= 13205 13206
* 576 8
* 576 5
+ 13209 10751
= 13208 13210
all 13211
spec 74 252 1134
spec 13212 1 13213
spec 13207 112 13214
subst 13188 13189 13153 13204 13215
refl 13185
law 13217
subst 13187 13179 13153 13216 13218
+ 1 13182
= 13183 13220
= 13181 1
+ 59 8203
+ 69 3900
= 13224 10444
refl 13223
law 13226
subst 13225 59 64 9633 13227
spec 7601 1 7602
spec 72 112 13229
subst 13222 13223 13152 13228 13230
refl 13180
law 13232
subst 13221 13178 13152 13231 13233
subst 13184 13185 13154 13219 13234
* 13149 1
+ 70 8061
= 13236 13237
* 135 1
+ 311 59
= 13239 13240
all 13241
spec 80 5 1134
spec 13242 252 13243
spec 13238 2360 13244
subst 13151 13180 13154 13235 13245
subst 13151 13154 13142 13177 13246
* 13147 113
* 13149 2413
= 13249 13236
refl 13248
law 13251
subst 13250 113 2360 12713 13252
* 1 2413
= 13144 13254
spec 7693 5 7694
refl 13143
law 13257
subst 13255 532 13147 13256 13258
subst 13146 13248 13148 13253 13259
subst 13146 13148 13142 13247 13260
subst 13145 13143 13142 13261 13258
+ 2049 8203
+ 64 13263
+ 854 13264
+ 894 3900
+ 8227 13266
+ 3808 13267
= 13268 1
+ 854 13263
+ 64 13270
+ 3808 13266
+ 8227 13272
= 13273 8245
= 13272 1
+ 854 8203
+ 2049 13276
+ 3808 3900
+ 894 13278
= 13279 7460
+ 3808 1
+ 1 3808
= 13281 13282
spec 15 854 1134
spec 13283 8203 13284
refl 13277
law 13286
subst 13280 13276 13140 13285 13287
+ 3808 7460
+ 894 13281
= 13289 13290
+ 3835 8
+ 3835 1
+ 5 13293
= 13292 13294
all 13295
spec 34 854 1134
spec 13296 2049 13297
spec 13291 8203 13298
subst 13275 13277 13141 13288 13299
refl 13271
law 13301
subst 13274 13270 13141 13300 13302
+ 3808 8245
+ 8227 13281
= 13304 13305
spec 13296 64 13297
spec 13306 13263 13307
subst 13269 13271 13142 13303 13308
* 532 1
+ 8203 13310
+ 854 13311
+ 3808 13130
= 13313 13281
= 13130 1
+ 64 2049
+ 8203 13316
+ 8227 894
+ 3900 13318
= 13319 1
+ 8203 2049
+ 64 13321
+ 3900 894
+ 8227 13323
= 13324 8245
spec 10445 2049 10446
refl 13322
law 13327
subst 13325 13321 13263 13326 13328
+ 3900 8245
= 13330 13173
spec 10607 64 10608
spec 13331 2049 13332
subst 13320 13322 13264 13329 13333
= 13130 9573
= 13129 1
* 13147 1
* 13149 5
= 13338 1
+ 59 1209
+ 69 8055
= 13341 1
+ 64 1209
+ 8227 8055
= 13344 8245
refl 13343
law 13346
subst 13345 1209 2049 8064 13347
= 13341 8068
refl 13340
law 13350
subst 13349 59 64 9633 13351
subst 13342 13343 13316 13348 13352
spec 13238 1 13244
subst 13339 13340 13316 13353 13354
= 13129 64
refl 13310
law 13357
subst 13356 532 13147 13256 13358
subst 13336 13337 13316 13355 13359
refl 13311
law 13361
subst 13335 13310 13316 13360 13362
subst 13315 13317 13264 13334 13363
refl 13312
law 13365
subst 13314 13311 13264 13364 13366
+ 1 13130
= 13131 13368
+ 1095 13311
refl 13370
law 13371
subst 13369 1095 854 13195 13372
subst 13139 13312 13265 13367 13373
subst 13139 13265 13142 13309 13374
subst 13139 13142 13143 13262 13375
subst 13133 113 17 13138 13376
subst 13123 532 127 13128 13377
mp 13119 13120 13378
intro 13379
mp 13116 1134 13380
intro 13381
gen 13382
mp 116 1134 13383
intro 13384
dne 13385
mp 13111 1134 13386
intro 13387
gen 13388
mp 131 1134 13389
intro 13390
dne 13391
intro 13392
intro 13393
gen 13394
gen 13395
gen 13396
gen 13397
mp 158 13106 13398
intro 13399
+ 2321 1
= 13401 133
imp 13402 89
all 13403
imp 13404 89
+ 1098 1
= 13406 2321
imp 13407 89
all 13408
imp 13409 89
+ 2321 8
= 13411 133
spec 13408 8 1134
+ 1098 18
= 13414 2360
+ 7377 1
= 13414 13416
= 13414 1
+ 5 2386
+ 1 13419
+ 532 113
+ 7377 2413
= 1 13422
= 13422 1
+ 13147 2360
+ 13149 13071
= 13426 1
+ 1 2386
+ 5 13428
spec 32 2386 7848
+ 252 2360
+ 5 13431
+ 569 13071
+ 17 13433
= 13434 25
= 13433 1
+ 1 2321
+ 5 1098
= 13438 8
spec 7693 112 7694
refl 13437
law 13441
subst 13439 2321 2386 13440 13442
+ 576 8
+ 5 3294
= 13444 13445
all 13446
spec 34 252 1134
spec 13447 1 13448
spec 2351 112 13449
subst 13436 13437 13428 13443 13450
refl 13432
law 13452
subst 13435 13431 13428 13451 13453
+ 13149 1
+ 17 2349
= 13455 13456
spec 7490 252 7491
spec 13457 2360 13458
subst 13427 13432 13429 13454 13459
subst 13427 13429 13420 13430 13460
+ 13147 113
+ 13149 2413
= 13463 13455
refl 13462
law 13465
subst 13464 113 2360 12713 13466
+ 1 2413
= 13422 13468
refl 13421
law 13470
subst 13469 532 13147 13256 13471
subst 13424 13462 13425 13467 13472
subst 13424 13425 13420 13461 13473
subst 13423 13421 13420 13474 13471
+ 2386 13
+ 127 569
+ 13477 7542
= 13478 1
+ 1 13147
+ 112 13480
+ 5 13149
+ 127 13482
= 13483 1
+ 112 13147
+ 1 13485
+ 127 13149
+ 5 13487
= 13488 8
+ 127 25
= 13490 13057
spec 7990 5 7991
spec 13491 252 13492
refl 13486
law 13494
subst 13489 13485 13419 13493 13495
spec 2396 13147 7998
subst 13484 13486 13420 13496 13497
+ 252 13
+ 112 13499
+ 569 7542
+ 127 13501
= 13502 128
= 13501 1
+ 1 532
+ 5 7377
= 13506 8
refl 13505
law 13508
subst 13507 532 13147 13256 13509
spec 2351 5 13449
subst 13504 13505 13480 13510 13511
refl 13500
law 13513
subst 13503 13499 13480 13512 13514
+ 13477 1
+ 127 2349
= 13516 13517
+ 532 1
= 13519 7987
all 13520
spec 23 112 1134
spec 13521 252 13522
spec 13518 13 13523
subst 13479 13500 13481 13515 13524
subst 13479 13481 13420 13498 13525
+ 2386 8
+ 13477 18
= 13528 13516
refl 13527
law 13530
subst 13529 8 13 7790 13531
+ 1 18
= 13414 13533
refl 13411
law 13535
subst 13534 2321 2386 13440 13536
subst 13418 13527 13476 13532 13537
subst 13418 13476 13420 13526 13538
subst 13418 13420 13421 13475 13539
subst 13417 113 17 13138 13540
subst 13415 532 127 13128 13541
mp 13412 13413 13542
intro 13543
mp 13410 1134 13544
intro 13545
gen 13546
mp 116 1134 13547
intro 13548
dne 13549
mp 13405 1134 13550
intro 13551
gen 13552
mp 131 1134 13553
intro 13554
dne 13555
intro 13556
intro 13557
gen 13558
gen 13559
gen 13560
gen 13561
mp 145 13400 13562
intro 13563
= 2394 17
spec 12293 8 1134
+ 252 18
= 13567 1
= 13567 13
= 1 4935
subst 13570 2413 112 1134 5073
refl 112
law 13572
subst 9376 112 2413 13571 13573
+ 1 13071
+ 4935 5
= 1 13576
= 13576 1
+ 5261 5
= 13579 1
+ 5 6341
spec 32 127 7848
+ 17 532
= 13583 25
spec 2339 1 2340
refl 2395
law 13586
subst 13584 128 6341 13585 13587
+ 5261 1
+ 17 2337
= 13589 13590
spec 7490 127 7491
spec 13591 1 13592
subst 13580 2395 13581 13588 13593
subst 13580 13581 13575 13582 13594
= 13576 13
spec 2339 5 2340
refl 2414
law 13598
subst 13596 2413 13071 13597 13599
subst 13578 13080 13575 13595 13600
subst 13577 2414 13575 13601 13599
+ 127 13
+ 252 7542
= 13604 1
+ 5 4935
= 13606 8
refl 13468
law 13608
subst 13607 2413 13071 13597 13609
spec 2352 1 2353
spec 7989 5 13611
subst 13605 13468 13575 13610 13612
= 13567 2337
refl 2394
law 13615
subst 13614 8 13 7790 13616
subst 13568 13603 13575 13613 13617
subst 13568 13575 2414 13602 13618
subst 13569 2413 112 13574 13619
subst 13568 113 17 13138 13620
mp 13565 13566 13621
intro 13622
mp 12295 1134 13623
intro 13624
gen 13625
mp 116 1134 13626
intro 13627
dne 13628
mp 7044 1134 13629
intro 13630
gen 13631
mp 116 1134 13632
intro 13633
dne 13634
intro 13635
intro 13636
gen 13637
gen 13638
gen 13639
mp 126 13564 13640
intro 13641
= 10156 1
spec 106 0 1134
= 2006 1
subst 13645 5 1 1134 10160
mp 13643 13644 13646
intro 13647
intro 13648
gen 13649
gen 13650
mp 111 13642 13651
intro 13652
= 10181 193
spec 100 51 1134
= 1 6
subst 13656 193 289 10200 12868
subst 10185 289 193 13657 10183
mp 13654 13655 13658
intro 13659
gen 13660
mp 103 13653 13661
intro 13662
spec 95 1 1134
spec 3 1 1134
mp 3 13664 13665
intro 13666
gen 13667
mp 98 13663 13668
intro 13669
= 10186 1
spec 90 0 1134
mp 13671 13672 10190
intro 13673
gen 13674
mp 93 13670 13675
intro 13676
* 69 193
* 5 193
* 17 13679
= 13678 13680
imp 84 13681
all 13682
* 59 0
* 1 0
* 5 13685
= 13684 13686
ind 84
* 69 0
= 13689 1
* 5 0
* 17 0
= 13692 70
= 1 13691
mul0 1
law 13695
refl 13685
law 13697
subst 13694 13685 0 13696 13698
refl 13691
law 13700
subst 13693 0 13685 13699 13701
= 1 13692
mul0 5
law 13704
subst 13703 13691 0 13705 13701
subst 11698 13691 13686 13702 13706
mul0 59
law 13708
subst 13690 0 13686 13707 13709
mp 13687 13688 13710
* 406 6
= 13712 1
+ 82 69
* 406 5
+ 13715 406
= 13716 1
+ 83 69
+ 10858 406
= 13719 1
+ 59 5
* 17 13721
+ 69 17
* 112 13723
= 13724 311
* 17 6
= 1 13726
mulS 5 1
law 13728
refl 13679
law 13730
subst 13727 13679 13721 13729 13731
refl 13722
law 13733
subst 13725 13721 13679 13732 13734
= 1 13724
+ 69 1
* 112 13737
+ 10858 311
= 13738 13739
spec 8421 59 8422
spec 13740 5 13741
subst 13736 13722 13718 13742 13734
subst 13720 13722 13680 13735 13743
= 13716 9938
refl 13714
law 13746
subst 13745 82 83 1134 13747
subst 13717 13718 13680 13744 13748
mulS 69 1
law 13750
subst 13713 13714 13680 13749 13751
intro 13752
gen 13753
mp 13683 13711 13754
gen 13755
gen 13756
mp 87 13677 13757
intro 13758
+ 112 17
* 13760 5
= 13761 1
* 1 18
* 5 13760
= 13764 1
+ 3731 64
+ 8203 8227
= 13767 1
+ 70 64
+ 148 8227
+ 148 1
= 13770 13771
spec 66 1 1134
spec 65 5 13773
refl 13769
law 13775
subst 13772 64 59 13774 13776
+ 1 8227
= 13767 13778
spec 65 17 13773
refl 13766
law 13781
subst 13779 3731 70 13780 13782
subst 13768 13769 77 13777 13783
* 5 113
+ 8203 59
= 13785 13786
spec 73 17 7637
spec 13787 5 13788
subst 13765 13766 77 13784 13789
* 13760 1
* 1 13760
= 13791 13792
spec 66 18 1134
spec 13793 1 13794
subst 13762 13763 77 13790 13795
gen 13796
gen 13797
gen 13798
mp 81 13759 13799
intro 13800
* 17 12892
* 17 193
+ 69 13803
= 13802 13804
imp 72 13805
all 13806
* 5 10186
+ 59 13691
= 13808 13809
ind 72
* 17 10156
= 13812 1
= 69 1
+ 59 0
+ 69 0
= 13816 13737
refl 13815
law 13818
subst 13817 0 13691 13706 13819
= 1 13816
add0 59
law 13822
subst 13821 13815 59 13823 13819
subst 13814 13815 13809 13820 13824
= 13812 70
refl 13808
law 13827
subst 13826 10186 1 10190 13828
subst 13813 59 13809 13825 13829
mp 13810 13811 13830
* 112 12906
= 13832 1
* 17 9
s 18
* 112 13835
= 13836 1
+ 68 17
* 112 18
+ 13839 112
= 13840 1
+ 71 17
+ 406 148
+ 13843 112
= 13844 1
+ 70 17
+ 69 13846
+ 148 112
+ 406 13848
+ 406 1
= 13849 13850
* 112 6
= 1 13852
mulS 17 1
law 13854
refl 13803
law 13856
subst 13853 13803 13846 13855 13857
refl 13847
law 13859
subst 13851 13846 13803 13858 13860
+ 13843 1
+ 406 13771
= 13862 13863
+ 1878 5
+ 13865 1
+ 1878 8
= 13866 13867
all 13868
spec 23 69 1134
spec 13869 70 13870
spec 13864 17 13871
subst 13845 13847 13804 13861 13872
= 13840 2360
refl 13838
law 13875
subst 13874 68 71 1134 13876
subst 13841 13842 13804 13873 13877
mulS 17 8
law 13879
subst 13837 13838 13804 13878 13880
= 13832 311
addS 5 1
law 13883
refl 13802
law 13885
subst 13882 12892 9 13884 13886
subst 13833 13834 13804 13881 13887
intro 13888
gen 13889
mp 13807 13831 13890
gen 13891
gen 13892
mp 75 13801 13893
intro 13894
= 13679 11724
imp 65 13896
all 13897
= 13685 48
ind 65
= 13691 1
* 0 5
= 1 13902
spec 49 1 1134
refl 48
law 13905
subst 13903 48 0 13904 13906
subst 13901 0 48 13907 13696
mp 13899 13900 13908
= 13726 1
= 13723 1
+ 64 5
* 6 17
= 1 13913
spec 62 1 1134
spec 61 5 13915
refl 11724
law 13917
subst 13914 11724 13912 13916 13918
= 13723 42
refl 13721
law 13921
subst 13920 59 64 1134 13922
subst 13911 13912 11724 13919 13923
subst 13910 13721 11724 13924 13729
intro 13925
gen 13926
mp 13898 13909 13927
gen 13928
mp 67 13895 13929
intro 13930
* 6 193
+ 13679 193
= 13932 13933
imp 61 13934
all 13935
+ 13685 0
= 11848 13937
ind 61
= 11852 1
+ 13691 0
= 1 13941
add0 13685
law 13943
refl 13937
law 13945
subst 13942 13937 13685 13944 13946
subst 11698 13685 13937 13947 13699
subst 13940 0 13937 13948 11856
mp 13938 13939 13949
* 168 6
= 13951 1
+ 10409 168
= 13953 1
+ 60 6
+ 69 5
+ 13956 168
= 13957 1
+ 60 5
s 13959
+ 13956 17
s 13961
= 13962 1
+ 13721 1
s 13964
+ 13723 5
s 13966
= 13967 1
+ 13721 193
+ 13723 6
= 13970 12894
refl 13969
law 13972
subst 13971 13721 13679 13732 13973
= 1 13970
addS 13721 1
law 13976
subst 13975 13969 13965 13977 13973
subst 13968 13969 13933 13974 13978
= 13962 193
+ 13956 1
+ 13737 5
= 13981 13982
+ 502 1
+ 13850 5
= 13984 13985
all 13986
spec 29 59 1134
spec 13987 1 13988
spec 13983 5 13989
refl 13960
law 13991
subst 13980 13959 13964 13990 13992
subst 13963 13965 13933 13979 13993
addS 60 5
law 13995
subst 13958 13960 13933 13994 13996
= 13953 12898
subst 13998 58 60 1134 11976
subst 13954 13955 13933 13997 13999
mulS 6 1
law 14001
subst 13952 11974 13933 14000 14002
intro 14003
gen 14004
mp 13936 13950 14005
gen 14006
mp 63 13931 14007
intro 14008
* 51 193
= 14010 193
imp 56 14011
all 14012
* 51 0
= 14014 0
ind 56
mul0 51
law 14017
mp 14015 14016 14018
* 51 6
= 14020 1
+ 55 51
+ 218 51
= 14023 1
+ 55 0
s 14025
+ 218 0
s 14027
= 14028 1
s 55
= 219 193
refl 14030
law 14032
subst 14031 55 1 1134 14033
= 14028 193
add0 55
law 14036
refl 14026
law 14038
subst 14035 14025 55 14037 14039
subst 14029 14030 193 14034 14040
addS 55 0
law 14042
subst 14024 14026 193 14041 14043
mulS 51 1
law 14045
subst 14021 14022 193 14044 14046
intro 14047
gen 14048
mp 14013 14019 14049
mp 57 14009 14050
intro 14051
= 7584 1
+ 13685 1
+ 13691 5
= 14055 1
= 14055 13
refl 14054
law 14058
subst 14057 13685 0 13696 14059
subst 14056 2 1 13665 14060
mulS 1 0
law 14062
subst 14053 14054 1 14061 14063
gen 14064
mp 54 14052 14065
intro 14066
* 0 193
= 14068 0
imp 49 14069
all 14070
* 0 0
= 14072 0
ind 49
mul0 0
law 14075
mp 14073 14074 14076
* 0 6
= 14078 1
+ 48 0
+ 13902 0
= 14081 1
add0 48
law 14083
subst 14082 48 0 1134 14084
mulS 0 1
law 14086
subst 14079 14080 0 14085 14087
intro 14088
gen 14089
mp 14071 14077 14090
mp 50 14067 14091
intro 14092
= 113 25
imp 14094 2973
= 128 8
= 127 5
imp 14096 14097
all 14098
spec 40 17 1134
spec 14099 5 14100
spec 14095 1 14101
= 135 1
= 12954 1
spec 14 5 10182
subst 14104 13 8 14105 1134
subst 14103 42 8 14106 12990
mp 36 14102 14107
intro 14108
gen 14109
gen 14110
gen 14111
mp 47 14093 14112
intro 14113
+ 17 193
= 14115 12892
imp 14116 37
imp 38 14117
all 14118
= 10156 10186
imp 14120 104
ind 38
subst 13645 10186 1 10190 1134
subst 2747 10156 1 14123 12911
intro 14124
mp 14121 14122 14125
= 12949 9
inj 25 8
law 14128
+ 112 6
= 14130 1
subst 14131 12892 9 13884 1134
= 1 14130
addS 17 1
law 14134
refl 14115
law 14136
subst 14133 14115 12949 14135 14137
subst 12952 14115 9 14132 14138
mp 14127 14129 14139
mp 36 1134 14140
intro 14141
intro 14142
gen 14143
mp 14119 14126 14144
gen 14145
gen 14146
mp 41 14114 14147
intro 14148
+ 112 18
= 14150 1
+ 13760 5
= 14152 1
+ 7542 1
+ 17 112
+ 14155 1
= 14156 8272
spec 7490 17 7491
spec 14157 1 14158
= 14152 13
spec 2361 5 2362
refl 19
law 14162
subst 14160 18 7542 14161 14163
subst 14153 14154 31 14159 14164
= 1 14152
+ 13760 1
= 14167 8271
spec 2416 5 2417
spec 14168 1 14169
subst 14166 19 20 14170 14163
subst 14151 19 31 14165 14171
gen 14172
gen 14173
gen 14174
mp 35 14149 14175
intro 14176
+ 17 13
+ 135 17
= 1 14179
spec 2416 1 2417
spec 7489 5 14181
refl 26
law 14183
subst 14180 26 14178 14182 14184
= 14150 113
refl 20
law 14187
subst 14186 8 13 7790 14188
subst 14151 14178 26 14185 14189
subst 14153 20 26 14190 14170
gen 14191
gen 14192
gen 14193
mp 30 14177 14194
intro 14195
+ 18 193
+ 17 12892
= 14197 14198
imp 21 14199
all 14200
+ 8 0
+ 5 10186
= 14202 14203
ind 21
+ 18 0
= 14206 1
= 18 25
= 1 10156
refl 10186
law 14210
subst 14209 10186 1 10190 14211
refl 8
law 14213
subst 14208 1 10186 14212 14214
add0 8
law 14216
subst 14207 8 14203 14215 14217
mp 14204 14205 14218
+ 13760 6
= 14220 1
s 19
s 14152
= 14223 1
s 20
s 14150
= 14226 1
+ 17 9
+ 112 13835
= 14229 113
= 1 12906
subst 14231 12892 9 13884 12922
refl 14228
law 14233
subst 14230 9 12892 14232 14234
= 1 14229
addS 17 8
law 14237
subst 14236 14228 14225 14238 14234
subst 14227 14228 14198 14235 14239
= 14223 193
refl 14222
law 14242
subst 14241 19 20 1134 14243
subst 14224 14225 14198 14240 14244
addS 18 1
law 14246
subst 14221 14222 14198 14245 14247
intro 14248
gen 14249
mp 14201 14219 14250
gen 14251
gen 14252
mp 24 14196 14253
intro 14254
= 12892 10128
imp 14 14256
all 14257
= 10186 2
ind 14
+ 0 5
= 1 14261
refl 2
law 14263
subst 14262 2 1 13665 14264
subst 13643 1 2 14265 10190
mp 14259 14260 14266
= 13835 1
s 13
= 1 10131
spec 11 1 1134
spec 10 5 14271
subst 14270 10128 14269 14272 10202
= 13835 193
refl 9
law 14275
subst 14274 8 13 1134 14276
subst 14268 14269 10128 14273 14277
subst 12907 9 10128 14278 13884
intro 14279
gen 14280
mp 14258 14267 14281
gen 14282
mp 16 14255 14283
intro 14284
+ 6 193
s 12892
= 14286 14287
imp 10 14288
all 14289
+ 193 0
= 14291 10187
ind 10
+ 6 0
= 14294 1
subst 12843 1 10186 14212 12868
add0 193
law 14297
subst 14295 193 10187 14296 14298
mp 14292 14293 14299
+ 168 6
= 14301 1
s 7
s 10134
= 14304 1
s 9
s 13835
= 14307 193
refl 14306
law 14309
subst 14308 9 12892 14232 14310
= 14304 193
refl 14303
law 14313
subst 14312 7 9 1134 14314
subst 14305 14306 14287 14311 14315
addS 6 1
law 14317
subst 14302 14303 14287 14316 14318
intro 14319
gen 14320
mp 14290 14300 14321
gen 14322
mp 12 14285 14323
intro 14324
+ 0 193
= 14326 193
imp 3 14327
all 14328
+ 0 0
= 14330 0
ind 3
add0 0
law 14333
mp 14331 14332 14334
+ 0 6
= 14336 1
s 2
s 14261
= 14339 193
refl 14338
law 14341
subst 14340 2 1 1134 14342
addS 0 1
law 14344
subst 14337 14338 193 14343 14345
intro 14346
gen 14347
mp 14329 14335 14348
mp 4 14325 14349"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 * n5) = n4)))))))))) :=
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
