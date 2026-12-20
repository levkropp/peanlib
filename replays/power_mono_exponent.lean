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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
s 1
+ 17 2
v n1
* 1 19
s 20
= 18 21
imp 22 6
all 23
imp 24 6
v n2
* 2 21
+ 27 1
= 26 28
imp 29 6
all 30
imp 31 6
imp 32 6
imp 25 33
imp 34 6
s 26
+ 36 2
v n8
= 37 38
imp 39 6
all 40
imp 41 6
s 19
+ 43 2
* 36 12
s 45
= 44 46
imp 47 6
all 48
imp 49 6
* 2 46
+ 51 19
= 10 52
imp 53 6
all 54
imp 55 6
imp 56 6
imp 50 57
imp 58 6
v n9
* 19 60
s 61
+ 62 2
s 36
* 64 12
s 65
= 63 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 61
= 10 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
imp 59 79
imp 42 80
all 81
all 82
s 10
+ 84 2
v n6
s 86
* 87 19
s 88
= 85 89
imp 90 6
all 91
imp 92 6
* 2 89
+ 94 10
= 26 95
imp 96 6
all 97
imp 98 6
imp 99 6
imp 93 100
imp 101 6
imp 102 6
imp 83 103
imp 104 6
imp 105 6
imp 35 106
imp 107 6
imp 108 6
all 109
imp 110 6
imp 111 6
all 112
imp 113 6
v n7
= 37 115
imp 116 6
all 117
imp 118 6
imp 119 80
all 120
all 121
s 12
+ 123 2
s 4
* 125 19
s 126
= 124 127
imp 128 6
all 129
imp 130 6
* 2 127
+ 132 12
= 26 133
imp 134 6
all 135
imp 136 6
imp 137 6
imp 131 138
imp 139 6
imp 140 6
imp 122 141
imp 142 6
imp 143 6
imp 35 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 149 6
all 150
imp 151 6
+ 26 2
= 153 19
imp 154 6
all 155
imp 156 6
imp 152 157
imp 114 158
imp 16 159
imp 9 160
all 161
all 162
all 163
all 164
all 165"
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
= 216 5
imp 217 89
all 218
imp 219 89
= 25 69
imp 221 89
all 222
imp 223 89
imp 220 224
all 225
all 226
= 70 5
imp 228 89
all 229
imp 230 89
imp 192 108
imp 231 232
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 169 0
imp 253 89
all 254
imp 255 89
* 168 112
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
= 216 6
imp 309 89
all 310
imp 311 89
all 312
= 216 17
imp 314 89
all 315
imp 316 89
= 216 69
imp 318 89
all 319
imp 320 89
imp 220 321
imp 317 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 8 112
imp 342 89
all 343
imp 344 89
= 59 17
imp 346 89
all 347
imp 348 89
imp 345 349
imp 220 350
all 351
imp 121 89
imp 352 353
imp 354 89
imp 355 89
imp 220 356
imp 357 89
imp 358 89
all 359
imp 360 89
all 361
all 362
s 112
= 7 364
imp 365 89
all 366
imp 367 89
* 364 1
+ 369 5
= 370 17
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
* 258 1
+ 383 5
= 384 127
imp 385 89
all 386
imp 387 89
imp 388 89
imp 262 389
imp 390 89
imp 391 271
all 392
all 393
all 394
all 395
imp 271 89
all 397
imp 398 89
all 399
all 400
all 401
imp 220 197
all 403
* 5 5
* 5 405
s 406
= 58 407
imp 408 89
all 409
imp 410 89
imp 220 411
all 412
* 112 17
* 414 59
* 148 70
= 415 416
all 417
all 418
all 419
all 420
= 216 127
imp 422 89
all 423
imp 424 89
= 8 127
imp 426 89
all 427
imp 428 89
= 59 272
imp 430 89
all 431
imp 432 89
imp 429 433
imp 220 434
all 435
= 25 112
imp 437 89
all 438
imp 439 89
= 7 17
imp 441 89
all 442
imp 443 89
* 168 272
s 445
* 446 5
* 364 272
s 448
* 449 1
s 450
= 447 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 444 458
imp 440 459
imp 436 460
imp 425 461
all 462
all 463
all 464
all 465
s 70
* 5 467
+ 468 1
* 17 469
s 470
s 69
* 472 467
= 471 473
all 474
all 475
all 476
= 59 112
imp 478 89
all 479
imp 480 89
imp 204 481
imp 220 482
all 483
= 7 112
imp 485 89
all 486
imp 487 89
* 6 127
s 489
* 490 1
* 364 127
s 492
* 493 17
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 488 499
all 500
imp 501 89
all 502
imp 503 89
imp 484 504
imp 317 505
all 506
all 507
s 369
+ 414 5
* 509 510
+ 17 511
* 1 510
+ 513 17
* 514 364
+ 515 5
= 512 516
all 517
all 518
all 519
all 520
= 169 493
imp 522 89
all 523
imp 524 89
* 1 493
+ 526 17
= 272 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
* 493 1
= 535 5
imp 536 89
all 537
imp 538 89
+ 272 5
= 540 527
imp 541 89
all 542
imp 543 89
imp 544 89
imp 525 545
imp 546 89
imp 539 547
imp 534 548
all 549
all 550
all 551
all 552
all 553
= 216 112
imp 555 89
all 556
imp 557 89
= 59 127
imp 559 89
all 560
imp 561 89
imp 345 562
imp 220 563
all 564
= 5 527
imp 566 89
all 567
imp 568 89
imp 569 89
imp 525 570
imp 571 89
= 169 272
imp 573 89
all 574
imp 575 89
v n6
* 168 577
s 578
= 7 579
imp 580 89
all 581
imp 582 89
v n7
* 1 579
+ 585 5
= 584 586
imp 587 89
all 588
imp 589 89
imp 590 89
imp 583 591
imp 592 89
= 112 586
imp 594 89
all 595
imp 596 89
imp 597 89
imp 583 598
imp 599 89
imp 593 600
imp 576 601
all 602
all 603
imp 604 89
imp 572 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 345 610
imp 565 611
imp 558 612
all 613
all 614
all 615
all 616
imp 271 429
all 618
all 619
all 620
all 621
imp 200 444
all 623
all 624
s 127
+ 626 1
s 272
= 627 628
imp 629 89
all 630
imp 631 89
* 626 5
+ 633 112
= 634 272
* 626 1
+ 636 17
= 637 272
imp 638 204
imp 635 639
imp 632 640
all 641
all 642
all 643
all 644
all 645
all 646
= 169 364
imp 648 89
all 649
imp 650 89
+ 369 17
= 652 127
imp 653 89
all 654
imp 655 89
imp 656 89
imp 651 657
imp 658 89
= 370 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 368 664
imp 665 89
imp 666 104
imp 659 667
all 668
all 669
all 670
all 671
imp 271 391
all 673
all 674
all 675
all 676
= 7 493
imp 678 89
all 679
imp 680 89
+ 526 5
= 272 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
imp 689 104
imp 534 690
all 691
all 692
all 693
all 694
all 695
= 128 5
imp 697 89
all 698
imp 699 89
* 168 127
s 701
= 7 702
imp 703 89
all 704
imp 705 89
* 1 702
+ 707 5
= 112 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 706 713
imp 714 89
imp 593 715
imp 576 716
all 717
all 718
imp 719 89
all 720
imp 721 89
imp 700 722
imp 352 723
imp 220 724
all 725
all 726
all 727
all 728
+ 364 1
s 633
= 730 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 112
= 17 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 169 577
imp 745 89
all 746
imp 747 89
* 168 584
s 749
= 7 750
imp 751 89
all 752
imp 753 89
v n8
* 1 750
+ 756 5
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
imp 764 271
imp 748 765
all 766
all 767
imp 768 89
imp 744 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
all 779
all 780
* 168 755
s 782
= 7 783
imp 784 89
all 785
imp 786 89
v n9
* 1 783
+ 789 5
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
imp 797 593
imp 576 798
all 799
all 800
= 169 112
imp 802 89
all 803
imp 804 89
= 272 708
imp 806 89
all 807
imp 808 89
imp 809 89
imp 706 810
imp 811 89
imp 812 593
imp 805 813
imp 801 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
* 5 584
s 823
+ 824 1
= 825 278
imp 826 89
all 827
imp 828 89
+ 283 823
= 127 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 271 837
imp 748 838
all 839
all 840
imp 744 89
imp 841 842
imp 843 89
imp 844 89
imp 252 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
s 577
= 169 854
imp 855 89
all 856
imp 857 89
imp 858 838
all 859
all 860
* 112 272
s 862
+ 863 1
s 626
* 865 5
s 866
= 864 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 862
= 17 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
imp 880 89
imp 861 881
imp 882 89
imp 883 89
imp 252 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 853 892
all 893
all 894
all 895
imp 853 89
all 897
imp 898 89
all 899
all 900
* 5 577
s 902
+ 903 1
= 904 278
imp 905 89
all 906
imp 907 89
+ 283 902
= 127 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 271 916
imp 256 917
all 918
all 919
= 730 239
imp 921 89
all 922
imp 923 89
+ 244 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 920 933
imp 934 89
imp 935 89
imp 252 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
all 947
= 730 867
imp 949 89
all 950
imp 951 89
+ 872 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 861 961
imp 962 89
imp 963 89
imp 252 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 169 584
imp 973 89
all 974
imp 975 89
* 5 755
s 977
+ 978 1
= 979 278
imp 980 89
all 981
imp 982 89
+ 283 977
= 127 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 271 991
imp 976 992
all 993
all 994
* 628 5
s 996
= 730 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 252 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 1 112
= 5 1023
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 972 1030
all 1031
all 1032
all 1033
= 627 997
imp 1035 89
all 1036
imp 1037 89
+ 1002 127
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 89
imp 252 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1022 104
imp 1058 1059
all 1060
all 1061
all 1062
all 1063
* 5 788
s 1065
+ 1066 1
= 1067 278
imp 1068 89
all 1069
imp 1070 89
+ 283 1065
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 271 1079
imp 748 1080
all 1081
all 1082
imp 1083 842
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 755 577
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1080
all 1100
all 1101
* 272 112
s 1103
+ 1104 1
+ 577 127
s 1106
* 1107 5
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 1103
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 252 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1094 1134
all 1135
all 1136
imp 853 1137
all 1138
all 1139
all 1140
= 169 755
imp 1142 89
all 1143
imp 1144 89
imp 1145 1080
all 1146
all 1147
* 854 5
s 1149
= 627 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 252 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 976 1080
all 1176
all 1177
imp 1178 1011
imp 1179 89
imp 1180 89
imp 252 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 231
imp 1175 1190
imp 132 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 853 220
all 1198
all 1199
imp 220 1200
all 1201
= 326 5
imp 1203 89
all 1204
imp 1205 89
imp 192 121
imp 1206 1207
hyp
spec 234 5 1209
spec 1208 1 1210
+ 272 1
= 1212 127
imp 1213 89
all 1214
imp 1215 89
= 169 788
imp 1217 89
all 1218
imp 1219 89
v n10
* 5 1221
s 1222
+ 1223 1
= 1224 278
imp 1225 89
all 1226
imp 1227 89
+ 283 1222
= 127 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 271 1236
imp 1220 1237
all 1238
all 1239
+ 628 1
s 584
* 1242 5
s 1243
= 1241 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 272
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1240 1258
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1145 1237
all 1270
all 1271
= 730 1150
imp 1273 89
all 1274
imp 1275 89
+ 1155 112
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 1284 89
imp 1272 1285
imp 1286 89
imp 1287 89
imp 252 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 1206
imp 1269 1297
imp 1216 1298
+ 577 1
= 1300 272
imp 1301 89
all 1302
imp 1303 89
= 169 1221
imp 1305 89
all 1306
imp 1307 89
v n11
* 5 1309
s 1310
+ 1311 1
= 1312 278
imp 1313 89
all 1314
imp 1315 89
+ 283 1310
= 127 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 271 1324
imp 1308 1325
all 1326
all 1327
s 755
* 1329 5
s 1330
= 627 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 252 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1220 1325
all 1357
all 1358
= 730 1244
imp 1360 89
all 1361
imp 1362 89
+ 1249 112
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1359 1372
imp 1373 89
imp 1374 89
imp 252 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 231
imp 1356 1384
imp 1304 1385
all 1386
+ 584 1
= 1388 112
imp 1389 89
all 1390
imp 1391 89
= 169 1309
imp 1393 89
all 1394
imp 1395 89
v n12
* 5 1397
s 1398
+ 1399 1
= 1400 278
imp 1401 89
all 1402
imp 1403 89
+ 283 1398
= 127 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1404 1410
imp 1411 89
imp 271 1412
imp 1396 1413
all 1414
all 1415
s 788
* 1417 5
s 1418
= 627 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 127
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1416 1433
imp 1434 89
imp 1435 89
imp 252 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 976 1413
all 1445
all 1446
imp 1447 1011
imp 1448 89
imp 1449 89
imp 252 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 231
imp 1444 1459
imp 1392 1460
all 1461
all 1462
v n13
* 5 1464
s 1465
+ 1466 1
= 1467 278
imp 1468 89
all 1469
imp 1470 89
+ 283 1465
= 127 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
imp 271 1479
imp 1145 1480
all 1481
all 1482
imp 1483 1164
imp 1484 89
imp 1485 89
imp 252 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 976 1480
all 1495
all 1496
imp 1497 1011
imp 1498 89
imp 1499 89
imp 252 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 231
imp 1494 1509
imp 132 1510
all 1511
all 1512
all 1513
spec 1196 127 1209
spec 1514 112 1515
spec 1463 17 1516
spec 1387 5 1517
spec 1299 1 1518
mp 132 1519 1209
mp 1175 1520 1209
mp 1189 1521 1209
mp 231 1211 1522
= 0 1
imp 1524 89
imp 220 1525
spec 189 0 1209
spec 1526 1 1527
imp 1296 220
imp 748 1325
all 1530
all 1531
imp 1532 842
imp 1533 89
imp 1534 89
imp 252 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 220
all 1544
= 216 272
imp 1546 89
all 1547
imp 1548 89
spec 1201 127 1209
mp 1549 1550 1209
spec 1545 17 1551
spec 1529 1 1552
mp 1189 1553 1209
mp 220 1528 1554
= 1 5
refl 1
law 1557
subst 1556 1 0 1209 1558
mp 1524 1555 1559
intro 1560
mp 192 1523 1561
intro 1562
intro 1563
intro 1564
intro 1565
gen 1566
gen 1567
gen 1568
gen 1569
gen 1570
intro 1571
imp 972 220
all 1573
imp 1199 1574
all 1575
imp 944 220
all 1577
ind 1199
imp 256 838
all 1580
all 1581
imp 1582 933
imp 1583 89
imp 1584 89
imp 252 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 945
spec 947 5 1209
spec 1594 1 1595
mp 944 1596 1209
subst 1556 1 51 1597 1558
spec 92 51 1209
subst 220 51 1 1598 1599
intro 1600
gen 1601
mp 1578 1579 1602
= 169 1242
imp 1604 89
all 1605
imp 1606 89
imp 1607 992
all 1608
all 1609
s 628
* 1611 5
s 1612
= 730 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 112
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 252 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1148 1285
imp 1639 89
imp 1640 89
imp 252 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
* 1 127
= 5 1650
imp 1651 89
imp 1649 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1638 1657
imp 858 1080
all 1659
all 1660
imp 1661 961
imp 1662 89
imp 1663 89
imp 252 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 976 1237
all 1673
all 1674
imp 1675 1011
imp 1676 89
imp 1677 89
imp 252 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
* 1 272
= 5 1687
imp 1688 89
imp 1686 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1672 1694
all 1695
spec 1033 17 1209
spec 1696 5 1697
spec 1658 1 1698
mp 972 1699 1209
= 1 17
mp 1024 1209 1209
intro 1702
intro 1703
mp 1026 1209 1704
intro 1705
dne 1706
refl 5
law 1708
subst 1701 5 1023 1707 1709
spec 324 1 1209
spec 323 112 1711
imp 1649 220
spec 1713 1 1209
mp 1022 1209 1209
intro 1715
intro 1716
mp 1026 1209 1717
intro 1718
dne 1719
mp 1022 1714 1720
mp 220 1712 1721
mp 425 1722 1209
subst 220 1023 5 1710 1723
mp 317 1209 1724
intro 1725
gen 1726
mp 1029 1700 1727
intro 1728
dne 1729
intro 1730
gen 1731
intro 1732
gen 1733
mp 1576 1603 1734
intro 1735
gen 1736
mp 1202 1572 1737
intro 1738
imp 1543 89
all 1740
imp 748 1413
all 1742
all 1743
imp 1744 842
imp 1745 89
imp 1746 89
imp 252 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
spec 900 272 1209
spec 1758 1 1759
* 127 1
= 1761 112
imp 1762 89
all 1763
imp 1764 89
* 272 1
= 1766 5
imp 1767 89
all 1768
imp 1769 89
imp 1359 1258
imp 1771 89
imp 1772 89
imp 252 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
* 577 112
s 1782
+ 1783 1
= 1784 1244
imp 1785 89
all 1786
imp 1787 89
+ 1249 1782
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
imp 1796 89
imp 1359 1797
imp 1798 89
imp 1799 89
imp 252 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1308 1413
all 1809
all 1810
* 584 127
s 1812
+ 1813 1
= 1814 1331
imp 1815 89
all 1816
imp 1817 89
+ 1336 1812
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 89
imp 1811 1827
imp 1828 89
imp 1829 89
imp 252 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
= 730 1331
imp 1839 89
all 1840
imp 1841 89
+ 1336 112
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1850 89
imp 1811 1851
imp 1852 89
imp 1853 89
imp 252 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
* 127 5
= 1863 1
imp 1862 1864
imp 1838 1865
imp 1396 1480
all 1867
all 1868
imp 1869 1433
imp 1870 89
imp 1871 89
imp 252 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
= 730 1419
imp 1881 89
all 1882
imp 1883 89
+ 1424 112
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 1869 1893
imp 1894 89
imp 1895 89
imp 252 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 104
imp 1880 1905
all 1906
v n14
* 5 1908
s 1909
+ 1910 1
= 1911 278
imp 1912 89
all 1913
imp 1914 89
+ 283 1909
= 127 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1915 1921
imp 1922 89
imp 271 1923
imp 976 1924
all 1925
all 1926
imp 1927 1047
imp 1928 89
imp 1929 89
imp 252 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1927 1011
imp 1939 89
imp 1940 89
imp 252 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 104
imp 1938 1950
all 1951
all 1952
spec 1063 577 1209
spec 1953 127 1954
spec 1907 326 1955
spec 1866 17 1956
imp 576 1413
all 1958
all 1959
* 364 5
s 1961
= 1814 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 1812
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1960 1976
imp 1977 89
imp 1978 89
imp 252 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
+ 1309 584
= 169 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 1413
all 1993
all 1994
* 584 112
s 1996
+ 1997 1
+ 788 272
s 1999
* 2000 5
s 2001
= 1998 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 1996
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 1995 2016
imp 2017 89
imp 2018 89
imp 252 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1458 2027
imp 748 1480
all 2029
all 2030
imp 2031 842
imp 2032 89
imp 2033 89
imp 252 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
+ 1397 577
= 169 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 1480
all 2048
all 2049
* 755 112
s 2051
+ 2052 1
+ 1221 127
s 2054
* 2055 5
s 2056
= 2053 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 2051
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
imp 2050 2071
imp 2072 89
imp 2073 89
imp 252 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2042 2082
all 2083
+ 854 1
= 2085 1331
imp 2086 89
all 2087
imp 2088 89
+ 1336 577
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 1328 2098
imp 2099 89
imp 2100 89
imp 252 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1416 1893
imp 2110 89
imp 2111 89
imp 252 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 748 1924
all 2121
all 2122
imp 2123 842
imp 2124 89
imp 2125 89
imp 252 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
+ 1464 577
= 169 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 1924
all 2140
all 2141
+ 1309 127
s 2143
* 2144 5
s 2145
= 1105 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 1103
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2142 2160
imp 2161 89
imp 2162 89
imp 252 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2134 2171
all 2172
all 2173
imp 2120 2174
v n15
* 5 2176
s 2177
+ 2178 1
= 2179 278
imp 2180 89
all 2181
imp 2182 89
+ 283 2177
= 127 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 271 2191
imp 748 2192
all 2193
all 2194
imp 2195 842
imp 2196 89
imp 2197 89
imp 252 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 1099 2192
all 2207
all 2208
imp 2209 1123
imp 2210 89
imp 2211 89
imp 252 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2206 2220
all 2221
all 2222
imp 2042 2223
all 2224
spec 1140 577 1209
spec 2225 272 2226
spec 2175 112 2227
mp 2109 2228 1209
spec 2084 5 2229
spec 2028 1 2230
mp 1543 2231 1209
subst 1987 540 127 1209 2232
mp 1808 1957 2233
mp 1781 2234 1209
= 326 326
= 1761 1863
imp 2237 89
spec 2238 1 1209
refl 326
law 2240
mp 2236 2239 2241
intro 2242
subst 1770 326 17 2235 2243
mp 1765 1209 2244
intro 2245
gen 2246
mp 1741 1760 2247
intro 2248
dne 2249
mp 330 1209 2250
intro 2251
gen 2252
mp 131 1209 2253
intro 2254
dne 2255
intro 2256
intro 2257
intro 2258
gen 2259
gen 2260
gen 2261
gen 2262
gen 2263
mp 1197 1739 2264
intro 2265
+ 755 854
= 169 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 1080
all 2272
all 2273
+ 577 626
s 2275
* 2276 5
s 2277
= 1105 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 1103
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 89
imp 2274 2292
imp 2293 89
imp 2294 89
imp 252 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 1672 2303
all 2304
imp 1136 2305
all 2306
imp 256 992
all 2308
all 2309
imp 2310 933
imp 2311 89
imp 2312 89
imp 252 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
+ 584 0
= 169 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 992
all 2327
all 2328
* 127 112
s 2330
+ 2331 1
+ 272 0
s 2333
* 2334 5
s 2335
= 2332 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 2330
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
imp 2349 89
imp 2329 2350
imp 2351 89
imp 2352 89
imp 252 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2321 2361
all 2362
ind 1136
+ 755 0
= 169 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 1080
all 2370
all 2371
+ 577 0
s 2373
* 2374 5
s 2375
= 730 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 112
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2372 2390
imp 2391 89
imp 2392 89
imp 252 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 1 69
= 70 17
imp 256 1080
all 2404
all 2405
imp 2406 933
imp 2407 89
imp 2408 89
imp 252 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 945
spec 947 112 1209
spec 2418 1 2419
mp 2321 2420 1209
subst 1556 1 51 2421 1558
spec 53 5 1209
subst 2403 51 1 2422 2423
refl 59
law 2425
subst 2402 59 5 2424 2426
imp 576 1080
all 2428
all 2429
= 1241 1962
imp 2431 89
all 2432
imp 2433 89
+ 1967 272
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 2442 89
imp 2430 2443
imp 2444 89
imp 2445 89
imp 252 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
+ 17 0
+ 112 0
= 1 2456
add0 17
law 2458
refl 2455
law 2460
subst 2457 2455 17 2459 2461
subst 2454 17 2455 2462 1209
subst 2401 5 59 2427 2463
intro 2464
gen 2465
mp 2363 2364 2466
imp 1607 1237
all 2468
all 2469
imp 2470 1627
imp 2471 89
imp 2472 89
imp 252 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 1145 1325
all 2482
all 2483
imp 2484 1285
imp 2485 89
imp 2486 89
imp 252 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
* 1 577
= 5 2496
imp 2497 89
imp 2495 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2481 2503
imp 858 1325
all 2505
all 2506
imp 2507 961
imp 2508 89
imp 2509 89
imp 252 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
* 1 584
= 5 2519
imp 2520 89
imp 1458 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2518 2526
all 2527
spec 1033 127 1209
spec 2528 5 2529
spec 2504 1 2530
mp 1672 2531 1209
+ 788 1242
= 169 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 1237
all 2538
all 2539
* 577 127
s 2541
+ 2542 1
+ 584 628
s 2544
* 2545 5
s 2546
= 2543 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 2541
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 2540 2561
imp 2562 89
imp 2563 89
imp 252 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
+ 1221 1329
= 169 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 1325
all 2578
all 2579
s 2267
* 2581 5
s 2582
= 730 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 112
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 252 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
* 326 272
* 1863 577
= 2610 1
* 112 1687
* 127 902
= 2613 1761
subst 1701 5 1687 1209 1709
refl 2612
law 2616
subst 2614 1687 5 2615 2617
* 1 862
= 1 2613
= 2613 1
* 1023 272
* 5 127
* 2623 1
* 5 1761
= 2624 2625
spec 86 1 1209
spec 85 112 2627
spec 2626 272 2628
= 2610 2496
= 1761 1650
spec 66 112 1209
spec 2631 1 2632
refl 2609
law 2634
subst 2630 326 1023 2633 2635
= 1 2610
* 1863 1
* 127 59
= 2638 2639
* 272 5
* 2641 1
* 272 59
= 2642 2643
all 2644
spec 86 112 1209
spec 2645 1 2646
spec 2640 272 2647
subst 2637 2609 2612 2648 2635
subst 2621 2609 2622 2636 2649
subst 2621 2622 2619 2629 2650
subst 2620 2612 2619 2651 2617
subst 2611 2622 2619 2629 2636
subst 2611 2619 2612 2652 2653
subst 2611 2612 148 2618 2654
imp 576 1325
all 2656
all 2657
* 1812 788
s 2659
+ 2660 1
= 2661 1962
imp 2662 89
all 2663
imp 2664 89
+ 1967 2659
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2673 89
imp 2658 2674
imp 2675 89
imp 2676 89
imp 252 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
s 133
+ 127 168
+ 272 112
s 2688
= 2689 1
+ 17 127
+ 51 2691
+ 272 364
= 1 2693
= 2693 1
+ 51 17
+ 127 2696
+ 51 112
+ 272 2698
= 2699 1
+ 51 133
+ 51 2688
= 2702 216
+ 1 272
= 1212 2704
spec 15 127 1209
spec 2705 17 2706
refl 2701
law 2708
subst 2703 133 2691 2707 2709
+ 272 216
+ 51 1212
= 2711 2712
+ 577 8
+ 5 1300
= 2714 2715
all 2716
spec 34 127 1209
spec 2717 51 2718
spec 2713 17 2719
subst 2700 2701 2692 2710 2720
= 2693 1212
= 364 1
+ 17 51
+ 1 112
= 113 2725
spec 15 17 1209
spec 2726 51 2727
+ 112 51
= 1 2729
= 2729 1
s 2455
s 2456
= 2733 193
refl 2732
law 2735
subst 2734 2455 17 2459 2736
addS 17 0
law 2738
subst 2731 2732 168 2737 2739
refl 2724
law 2741
subst 2730 2724 168 2740 2742
subst 2723 2724 2696 2728 2743
refl 2687
law 2745
subst 2722 168 2696 2744 2746
subst 2695 2697 2692 2721 2747
subst 2694 2687 2692 2748 2746
+ 2691 51
+ 112 272
+ 2751 51
= 2752 1
+ 51 127
+ 17 2754
+ 112 216
+ 51 113
= 2756 2757
+ 127 8
+ 5 128
= 2759 2760
all 2761
spec 34 17 1209
spec 2762 51 2763
spec 2758 127 2764
+ 127 51
+ 17 2766
+ 272 51
+ 112 2768
= 2769 113
spec 2705 51 2706
refl 2767
law 2772
subst 2770 2766 2754 2771 2773
+ 2751 1
+ 112 1212
= 2775 2776
+ 127 5
+ 2778 1
= 2779 2759
all 2780
spec 23 17 1209
spec 2781 127 2782
spec 2777 51 2783
subst 2753 2767 2755 2774 2784
subst 2753 2755 2692 2765 2785
s 2691
= 1 2752
+ 2691 0
s 2789
+ 2751 0
s 2791
= 2792 193
add0 2691
law 2794
refl 2790
law 2796
subst 2793 2789 2691 2795 2797
addS 2691 0
law 2799
subst 2753 2790 2787 2798 2800
refl 2750
law 2802
subst 2788 2750 2787 2801 2803
= 2689 193
refl 2686
law 2806
subst 2805 133 2691 2707 2807
subst 2690 2787 2750 2804 2808
subst 2690 2750 2692 2786 2809
subst 2690 2692 2687 2749 2810
+ 788 584
= 169 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 1237
all 2817
all 2818
+ 584 272
s 2820
* 2821 5
s 2822
= 1784 2823
imp 2824 89
all 2825
imp 2826 89
* 1 2823
+ 2828 1782
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2827 2834
imp 2835 89
imp 2836 89
imp 2819 2837
imp 2838 89
imp 2839 89
imp 252 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
+ 1221 755
= 169 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 1325
all 2854
all 2855
s 1095
* 2857 5
s 2858
= 730 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 112
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2856 2873
imp 2874 89
imp 2875 89
imp 252 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
s 2849
= 169 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 1325
all 2890
all 2891
* 112 788
s 2893
+ 2894 1
s 2857
* 2896 5
s 2897
= 2895 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 2893
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 2892 2912
imp 2913 89
imp 2914 89
imp 252 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2884 2923
imp 858 1413
all 2925
all 2926
* 112 1221
s 2928
+ 2929 1
= 2930 867
imp 2931 89
all 2932
imp 2933 89
+ 872 2928
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2942 89
imp 2927 2943
imp 2944 89
imp 2945 89
imp 252 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 1755 2954
all 2955
spec 895 272 1209
spec 2956 133 2957
spec 2924 326 2958
= 1998 2859
imp 2960 89
all 2961
imp 2962 89
+ 2864 1996
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2856 2972
imp 2973 89
imp 2974 89
imp 252 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2495 2983
spec 2984 1 1209
mp 1686 2985 1209
mp 2848 2959 2986
subst 2685 2686 2687 2811 2987
subst 2608 2609 148 2655 2988
intro 2989
mp 1688 1209 1209
intro 2991
intro 2992
mp 1690 1209 2993
intro 2994
dne 2995
mp 1688 2990 2996
intro 2997
mp 1686 1209 1209
intro 2999
intro 3000
mp 1690 1209 3001
intro 3002
dne 3003
mp 1686 2998 3004
intro 3005
mp 1691 3006 1209
mp 2572 1209 3007
intro 3008
gen 3009
mp 1693 2532 3010
intro 3011
dne 3012
intro 3013
gen 3014
intro 3015
gen 3016
mp 2307 2467 3017
intro 3018
gen 3019
gen 3020
gen 3021
mp 1141 2266 3022
intro 3023
= 627 1613
imp 3025 89
all 3026
imp 3027 89
+ 1618 127
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 1610 3037
imp 3038 89
imp 3039 89
imp 252 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 1638 104
imp 3048 3049
all 3050
all 3051
imp 1062 3052
all 3053
= 627 239
imp 3055 89
all 3056
imp 3057 89
+ 244 127
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3066 89
imp 1582 3067
imp 3068 89
imp 3069 89
imp 252 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 1593 104
imp 3078 3079
all 3080
all 3081
ind 1062
= 17 1
imp 2321 945
spec 947 17 1209
spec 3085 1 3086
mp 1593 3087 1209
subst 1556 1 51 3088 1558
spec 3085 5 3086
mp 3078 3090 1209
subst 3084 51 1 3089 3091
intro 3092
intro 3093
gen 3094
gen 3095
mp 3082 3083 3096
= 17 1650
imp 3098 89
imp 1649 3099
imp 3100 89
imp 3101 89
all 3102
= 169 1329
imp 3104 89
all 3105
imp 3106 89
imp 3107 1080
all 3108
all 3109
s 854
* 3111 5
s 3112
= 730 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 112
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
imp 3110 3127
imp 3128 89
imp 3129 89
imp 252 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 1240 1372
imp 3139 89
imp 3140 89
imp 252 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 1689
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3138 3154
imp 858 1237
all 3156
all 3157
imp 3158 961
imp 3159 89
imp 3160 89
imp 252 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 976 1325
all 3170
all 3171
imp 3172 1011
imp 3173 89
imp 3174 89
imp 252 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 2498
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3169 3188
all 3189
spec 1033 112 1209
spec 3190 17 3191
spec 3155 5 3192
mp 3048 3193 1209
= 17 1687
imp 3195 89
imp 3149 3196
imp 3197 89
imp 3198 89
all 3199
= 627 3113
imp 3201 89
all 3202
imp 3203 89
+ 3118 127
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 3110 3213
imp 3214 89
imp 3215 89
imp 252 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 169 1417
imp 3225 89
all 3226
imp 3227 89
imp 3228 1237
all 3229
all 3230
s 1242
* 3232 5
s 3233
= 730 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 112
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3231 3248
imp 3249 89
imp 3250 89
imp 252 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 1328 1851
imp 3260 89
imp 3261 89
imp 252 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 2498
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3259 3275
spec 2528 112 2529
spec 3276 5 3277
mp 3224 3278 1209
= 112 17
= 127 1
* 17 577
= 3282 1
= 1 112
mp 3195 1209 1209
intro 3285
intro 3286
mp 3197 1209 3287
intro 3288
dne 3289
refl 17
law 3291
subst 3284 17 1687 3290 3292
= 3282 2496
= 627 1244
imp 3295 89
all 3296
imp 3297 89
+ 1249 127
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 1240 3307
imp 3308 89
imp 3309 89
imp 252 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 1241 1331
imp 3319 89
all 3320
imp 3321 89
+ 1336 272
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
imp 3330 89
imp 1328 3331
imp 3332 89
imp 3333 89
imp 252 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3270 3084
imp 3342 3343
imp 2120 104
imp 1444 3345
all 3346
spec 3347 5 1209
spec 3344 1 3348
= 112 273
imp 3350 89
imp 3318 3351
mp 3318 1209 1209
intro 3353
intro 3354
mp 3352 1209 3355
intro 3356
dne 3357
mp 3318 3349 3358
mp 3149 1209 1209
intro 3360
intro 3361
mp 3197 1209 3362
intro 3363
dne 3364
mp 3149 3359 3365
refl 273
law 3367
subst 3294 5 1 3366 3368
subst 3283 1687 17 3293 3369
mp 3350 1209 1209
intro 3371
intro 3372
mp 3352 1209 3373
intro 3374
dne 3375
subst 3281 273 17 3370 3376
mp 3280 1209 3377
intro 3378
gen 3379
mp 3200 3279 3380
intro 3381
dne 3382
mp 37 1209 3383
intro 3384
gen 3385
mp 3103 3194 3386
intro 3387
dne 3388
intro 3389
intro 3390
gen 3391
gen 3392
intro 3393
gen 3394
mp 3054 3097 3395
gen 3396
mp 1064 3024 3397
intro 3398
imp 3103 89
= 112 1687
imp 3401 89
imp 3149 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
* 628 17
s 3408
= 7 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 5
= 112 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
imp 3422 89
all 3423
= 272 264
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 262 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
all 3434
spec 401 5 1209
spec 3435 1 3436
spec 399 112 3437
= 127 2496
imp 3439 89
imp 3270 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
spec 3443 1 1209
= 127 245
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 243 3451
imp 3452 89
= 577 264
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 262 3458
imp 3459 89
= 577 1072
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 1071 3465
imp 3466 89
imp 3460 3467
imp 1145 3468
all 3469
all 3470
= 169 1150
imp 3472 89
all 3473
imp 3474 89
+ 1155 17
= 127 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3475 3481
imp 3482 89
imp 3483 89
imp 3471 3484
imp 3485 89
imp 3486 89
imp 3453 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
spec 3147 17 1209
* 51 17
s 3494
= 237 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 51
= 112 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
* 276 127
s 3509
= 979 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 977
= 272 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
imp 812 3523
imp 976 3524
all 3525
all 3526
imp 3527 3423
imp 3528 89
imp 3529 89
imp 3508 3530
imp 3531 89
spec 3490 5 1209
mp 3508 1209 1209
= 730 1329
imp 3535 89
all 3536
imp 3537 89
= 7 449
imp 3539 89
all 3540
imp 3541 89
* 1 449
+ 3543 5
= 577 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
s 364
* 3552 272
s 3553
= 1067 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 1065
= 577 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
imp 3551 3567
imp 3538 3568
* 276 577
s 3570
= 1224 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 1222
= 584 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 593 3584
imp 3228 3585
all 3586
spec 3587 5 1209
spec 3569 1 3588
= 1388 1242
imp 3590 89
all 3591
imp 3592 89
= 730 755
imp 3594 89
all 3595
imp 3596 89
+ 755 1
= 3598 5
imp 3599 89
all 3600
imp 3601 89
= 730 5
imp 3603 89
all 3604
imp 3605 89
imp 3602 3606
imp 3597 3607
= 627 17
imp 3609 89
all 3610
imp 3611 89
= 627 5
imp 3613 89
all 3614
imp 3615 89
imp 108 3616
imp 3612 3617
all 3618
spec 125 6 1209
spec 3619 577 3620
spec 3608 854 3621
mp 976 3622 1209
spec 102 577 1209
mp 3593 3623 3624
mp 1607 3589 3625
mp 812 3626 1209
intro 3627
intro 3628
gen 3629
gen 3630
mp 3527 1209 3631
mp 3422 3632 1209
intro 3633
mp 3529 3534 3634
intro 3635
mp 3532 3533 3636
intro 3637
mp 3492 3493 3638
intro 3639
mp 3149 1209 3640
* 1611 17
s 3642
= 904 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 902
= 112 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 627 3643
imp 3657 89
all 3658
imp 3659 89
+ 3648 127
= 112 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
* 3111 112
s 3669
= 1241 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 272
= 127 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 7 3670
imp 3684 89
all 3685
imp 3686 89
+ 3675 5
= 127 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 3281
imp 3683 3696
* 3232 127
s 3698
= 169 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 17
= 272 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
= 7 3699
imp 3713 89
all 3714
imp 3715 89
+ 3704 5
= 272 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 104
imp 3712 3725
all 3726
= 169 449
imp 3728 89
all 3729
imp 3730 89
+ 3543 17
= 577 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3551 104
imp 3739 3740
all 3741
all 3742
= 584 527
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 525 3748
imp 3749 89
= 584 682
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 681 3755
imp 3756 89
imp 3757 104
imp 3750 3758
all 3759
all 3760
all 3761
spec 695 17 1209
spec 3762 5 3763
spec 3743 626 3764
spec 3727 112 3765
spec 3697 1687 3766
mp 3668 3767 1209
= 1241 628
imp 3769 89
all 3770
imp 3771 89
= 2085 854
imp 3773 89
all 3774
imp 3775 89
* 854 112
s 3777
= 7 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 5
= 127 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
= 825 3670
imp 3792 89
all 3793
imp 3794 89
+ 3675 823
= 127 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3791 3803
imp 3776 3804
imp 1607 3524
all 3806
spec 3807 127 1209
spec 3805 1 3808
spec 92 626 1209
mp 3772 3809 3810
mp 3422 3811 1209
mp 3656 3768 3812
mp 3401 3641 3813
intro 3814
mp 3404 3446 3815
intro 3816
mp 3445 1209 3817
intro 3818
gen 3819
mp 3424 3438 3820
intro 3821
dne 3822
intro 3823
mp 960 1209 1209
intro 3825
intro 3826
mp 962 1209 3827
intro 3828
dne 3829
mp 960 3824 3830
intro 3831
mp 861 1209 1209
intro 3833
intro 3834
mp 962 1209 3835
intro 3836
dne 3837
mp 861 3832 3838
intro 3839
mp 963 1209 1209
intro 3841
intro 3842
mp 965 1209 3843
intro 3844
dne 3845
mp 963 3840 3846
intro 3847
mp 252 1209 1209
intro 3849
intro 3850
mp 965 1209 3851
intro 3852
dne 3853
mp 252 3848 3854
intro 3855
mp 966 3856 1209
mp 3407 1209 3857
intro 3858
gen 3859
mp 968 1209 3860
intro 3861
dne 3862
mp 3400 1209 3863
intro 3864
gen 3865
mp 971 1209 3866
intro 3867
dne 3868
intro 3869
gen 3870
gen 3871
gen 3872
mp 1034 3399 3873
intro 3874
= 5 51
= 17 51
= 627 3495
imp 3878 89
all 3879
imp 3880 89
+ 3500 127
= 112 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
= 7 3495
imp 3890 89
all 3891
imp 3892 89
+ 3500 5
= 112 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
= 112 1
imp 3901 3902
imp 3889 3903
* 51 112
s 3905
= 169 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 17
= 127 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
= 7 3906
imp 3920 89
all 3921
imp 3922 89
+ 3911 5
= 127 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 104
imp 3919 3932
all 3933
= 577 527
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 525 3939
imp 3940 89
= 577 682
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 681 3946
imp 3947 89
imp 3948 104
imp 3941 3949
all 3950
all 3951
all 3952
spec 695 5 1209
spec 3953 1 3954
spec 693 0 3955
spec 3934 17 3956
spec 3904 51 3957
mp 932 3958 1209
mp 252 3959 1209
intro 3960
mp 932 1209 1209
intro 3962
intro 3963
mp 934 1209 3964
intro 3965
dne 3966
mp 932 3961 3967
intro 3968
mp 920 1209 1209
intro 3970
intro 3971
mp 934 1209 3972
intro 3973
dne 3974
mp 920 3969 3975
intro 3976
mp 935 1209 1209
intro 3978
intro 3979
mp 937 1209 3980
intro 3981
dne 3982
mp 935 3977 3983
intro 3984
mp 937 1209 3851
intro 3986
dne 3987
mp 252 3985 3988
intro 3989
mp 938 3990 1209
mp 3877 1209 3991
intro 3992
gen 3993
mp 940 1209 3994
intro 3995
dne 3996
mp 3876 1209 3997
intro 3998
gen 3999
mp 943 1209 4000
intro 4001
dne 4002
intro 4003
gen 4004
gen 4005
mp 948 3875 4006
intro 4007
imp 972 89
all 4009
imp 4010 89
imp 899 4011
all 4012
imp 944 89
all 4014
imp 4015 89
ind 899
spec 4014 51 1209
spec 307 1 1209
mp 307 4018 4019
intro 4020
mp 4016 4017 4021
imp 1638 89
all 4023
imp 4024 89
* 1 17
spec 4023 4026 1209
* 112 577
s 4028
+ 4029 1
= 4030 1613
imp 4031 89
all 4032
imp 4033 89
+ 1618 4028
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4034 4040
imp 4041 89
imp 4042 89
imp 1610 4043
imp 4044 89
imp 4045 89
imp 252 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 1022 4054
* 112 584
s 4056
+ 4057 1
= 4058 867
imp 4059 89
all 4060
imp 4061 89
+ 872 4056
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 89
imp 1661 4071
imp 4072 89
imp 4073 89
imp 252 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 1094 4082
all 4083
spec 895 17 1209
spec 4084 5 4085
spec 4055 1 4086
mp 853 4087 1209
mp 892 4027 4088
intro 4089
mp 4025 1209 4090
intro 4091
gen 4092
mp 898 1209 4093
intro 4094
dne 4095
intro 4096
gen 4097
mp 4013 4022 4098
gen 4099
mp 901 4008 4100
intro 4101
* 127 577
s 4103
+ 4104 1
= 4105 1613
imp 4106 89
all 4107
imp 4108 89
+ 1618 4103
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 1610 4118
imp 4119 89
imp 4120 89
imp 252 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
* 272 584
s 4130
+ 4131 1
= 4132 3113
imp 4133 89
all 4134
imp 4135 89
+ 3118 4130
= 17 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4136 4142
imp 4143 89
imp 4144 89
imp 3110 4145
imp 4146 89
imp 4147 89
imp 252 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
= 7 446
imp 4157 89
all 4158
imp 4159 89
* 1 446
+ 4161 5
= 577 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 271
imp 3107 4170
all 4171
all 4172
imp 4173 89
imp 4144 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 593 271
imp 3228 4182
all 4183
all 4184
imp 4185 89
imp 3247 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
* 17 127
= 788 757
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 754 4200
imp 4201 89
imp 4202 271
imp 748 4203
all 4204
all 4205
imp 4206 89
imp 744 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
all 4215
all 4216
spec 780 5 1209
spec 4217 1 4218
spec 778 364 4219
spec 4194 4195 4220
* 577 755
s 4222
+ 4223 1
= 4224 3234
imp 4225 89
all 4226
imp 4227 89
+ 3239 4222
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 4236 89
imp 3231 4237
imp 4238 89
imp 4239 89
imp 252 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
s 1221
= 169 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 1325
all 4254
all 4255
* 584 788
s 4257
+ 4258 1
s 1329
* 4260 5
s 4261
= 4259 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 4257
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 4256 4276
imp 4277 89
imp 4278 89
imp 252 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
= 112 245
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 243 4292
imp 4293 89
= 272 1229
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 1228 4299
imp 4300 89
imp 3431 4301
imp 3228 4302
all 4303
all 4304
= 112 4229
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4228 4310
imp 4311 89
imp 4312 89
imp 4305 4313
imp 4314 89
imp 4315 89
imp 4294 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
spec 4285 5 1209
spec 4319 1 1209
= 237 3906
imp 4324 89
all 4325
imp 4326 89
+ 3911 51
= 127 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
= 216 854
imp 4336 89
all 4337
imp 4338 89
= 216 1242
imp 4340 89
all 4341
imp 4342 89
* 51 127
s 4344
= 7 4345
imp 4346 89
all 4347
imp 4348 89
* 1 4345
+ 4350 5
= 272 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4349 4356
imp 4357 89
imp 4358 3901
imp 4343 4359
spec 4172 0 1209
spec 4360 51 4361
spec 312 272 1209
mp 4339 4362 4363
mp 4335 4364 1209
mp 252 1209 4365
= 5 584
imp 4367 89
* 276 272
s 4369
= 1067 4370
imp 4371 89
all 4372
imp 4373 89
* 1 4370
+ 4375 1065
= 577 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
+ 276 1
= 4384 1329
imp 4385 89
all 4386
imp 4387 89
+ 3552 1
= 4389 1417
imp 4390 89
all 4391
imp 4392 89
* 3552 577
s 4394
= 7 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 5
= 584 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
* 3552 127
s 4409
= 7 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 5
= 272 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4408 4423
imp 4393 4424
* 1 755
imp 764 4169
imp 4253 4427
all 4428
spec 4429 6 1209
spec 4425 4426 4430
= 4389 6
imp 4432 89
all 4433
imp 4434 89
imp 3606 4435
spec 175 6 1209
spec 4436 584 4437
mp 1145 4438 1209
mp 4388 4431 4439
= 730 788
imp 4441 89
all 4442
imp 4443 89
* 364 577
s 4445
= 7 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 5
= 584 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
= 1224 4395
imp 4460 89
all 4461
imp 4462 89
+ 4400 1222
= 584 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4459 4471
imp 4444 4472
* 276 584
s 4474
= 1312 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 1310
= 755 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
imp 764 4488
imp 1308 4489
all 4490
spec 4491 5 1209
spec 4473 1 4492
mp 1145 4493 1209
all 4429
s 1309
= 169 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 798
all 4501
all 4502
= 730 1417
imp 4504 89
all 4505
imp 4506 89
imp 689 4459
imp 4507 4508
imp 4503 4509
s 1397
= 169 4511
imp 4512 89
all 4513
imp 4514 89
* 168 788
s 4516
= 7 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 5
= 1221 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
imp 4530 764
imp 4515 4531
all 4532
all 4533
imp 4169 764
imp 4253 4535
imp 4534 4536
all 4537
* 168 1221
s 4539
= 7 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 5
= 1309 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 797
imp 576 4554
all 4555
all 4556
imp 593 797
imp 805 4558
imp 4557 4559
all 4560
all 4561
* 168 1309
s 4563
= 7 4564
imp 4565 89
all 4566
imp 4567 89
* 1 4564
+ 4569 5
= 1397 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
= 1221 586
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 583 4582
imp 4583 89
imp 4577 4584
imp 576 4585
all 4586
all 4587
= 755 708
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 706 4593
imp 4594 89
imp 4595 4530
imp 805 4596
imp 4588 4597
all 4598
all 4599
all 4600
* 168 1397
s 4602
= 7 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 5
= 1464 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 593
imp 576 4617
all 4618
all 4619
imp 812 4553
imp 805 4621
imp 4620 4622
all 4623
all 4624
all 4625
all 4626
= 1908 790
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 787 4632
imp 4633 89
imp 4634 593
imp 576 4635
all 4636
all 4637
= 1397 586
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 583 4643
imp 4644 89
imp 812 4645
imp 805 4646
imp 4638 4647
all 4648
all 4649
all 4650
all 4651
all 4652
spec 821 272 1209
spec 4653 127 4654
spec 4627 112 4655
spec 4601 17 4656
spec 4562 1242 4657
spec 4538 5 4658
spec 4510 1 4659
mp 4495 4660 1209
mp 3107 4661 1209
mp 271 4662 1209
mp 4169 4494 4663
mp 4383 4440 4664
intro 4665
= 25 755
imp 4667 89
all 4668
imp 4669 89
imp 3084 89
imp 4671 3606
imp 121 4672
spec 210 5 1209
spec 4673 584 4674
= 730 6
imp 4676 89
all 4677
imp 4678 89
imp 4679 121
spec 340 5 1209
spec 4680 584 4681
mp 3107 4682 1209
mp 4670 4675 4683
mp 4368 4684 1209
mp 1145 4666 4685
mp 1079 1209 4686
intro 4687
* 17 1221
s 4689
+ 4690 1
s 6
* 4692 127
s 4693
= 4691 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 4689
= 272 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
subst 1701 5 584 1209 1709
s 1417
* 4709 127
s 4710
= 1224 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 1222
= 272 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
* 1329 112
s 4725
= 7 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 5
= 127 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
+ 1242 1
= 4740 4726
imp 4741 89
all 4742
imp 4743 89
+ 4731 584
= 127 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
+ 1329 1
* 1417 127
s 4754
= 4753 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 755
= 272 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
= 7 4755
imp 4769 89
all 4770
imp 4771 89
+ 4760 5
= 272 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
= 584 1
imp 4780 4781
imp 4768 4782
* 4249 272
s 4784
= 169 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 17
= 577 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
= 7 4785
imp 4799 89
all 4800
imp 4801 89
+ 4790 5
= 577 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 104
imp 4798 4811
all 4812
= 169 4446
imp 4814 89
all 4815
imp 4816 89
+ 4451 17
= 584 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 4459 104
imp 4825 4826
all 4827
all 4828
= 755 527
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 525 4834
imp 4835 89
= 755 682
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 681 4841
imp 4842 89
imp 4843 104
imp 4836 4844
all 4845
all 4846
all 4847
spec 695 112 1209
spec 4848 17 4849
spec 4829 584 4850
spec 4813 577 4851
spec 4783 1 4852
* 1329 272
s 4854
= 4740 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 584
= 577 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
= 4753 1329
imp 4869 89
all 4870
imp 4871 89
+ 1417 1
= 4873 1417
imp 4874 89
all 4875
imp 4876 89
* 1417 577
s 4878
= 7 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 5
= 584 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 4780
imp 4877 4893
spec 4429 584 1209
spec 4894 577 4895
spec 92 1242 1209
mp 4872 4896 4897
mp 4868 4898 1209
mp 4752 4853 4899
= 169 490
imp 4901 89
all 4902
imp 4903 89
* 1 490
+ 4905 17
= 272 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
subst 4913 5 584 1209 1209
mp 4739 4900 4914
subst 4724 577 1 4915 1209
subst 4707 584 5 4708 4916
mp 1079 1209 4917
intro 4918
mp 4368 4688 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
mp 3110 1209 4926
mp 4144 4927 1209
intro 4928
mp 4147 4366 4929
intro 4930
mp 4150 4323 4931
intro 4932
mp 4321 4322 4933
intro 4934
intro 4935
mp 4173 1209 1209
intro 4937
intro 4938
mp 4175 1209 4939
intro 4940
dne 4941
mp 4173 4936 4942
intro 4943
mp 4144 1209 1209
intro 4945
intro 4946
mp 4175 1209 4947
intro 4948
dne 4949
mp 4144 4944 4950
intro 4951
mp 4176 4952 1209
mp 4287 1209 4953
intro 4954
gen 4955
mp 4178 1209 4956
intro 4957
dne 4958
mp 4248 1209 4959
intro 4960
gen 4961
mp 4181 4221 4962
intro 4963
dne 4964
intro 4965
mp 744 1209 1209
intro 4967
intro 4968
mp 843 1209 4969
intro 4970
dne 4971
mp 744 4966 4972
intro 4973
mp 841 1209 1209
intro 4975
intro 4976
mp 843 1209 4977
intro 4978
dne 4979
mp 841 4974 4980
intro 4981
mp 844 1209 1209
intro 4983
intro 4984
mp 846 1209 4985
intro 4986
dne 4987
mp 844 4982 4988
intro 4989
mp 846 1209 3851
intro 4991
dne 4992
mp 252 4990 4993
intro 4994
mp 847 4995 1209
mp 4156 1209 4996
intro 4997
gen 4998
mp 849 1209 4999
intro 5000
dne 5001
mp 4129 1209 5002
intro 5003
gen 5004
mp 852 1209 5005
intro 5006
dne 5007
intro 5008
gen 5009
gen 5010
gen 5011
mp 896 4102 5012
intro 5013
* 364 584
s 5015
= 7 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 5
= 755 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
all 5030
imp 797 89
all 5032
imp 5033 89
= 1221 264
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 262 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
all 5044
spec 401 577 1209
spec 5045 272 5046
spec 5034 5 5047
= 169 5016
imp 5049 89
all 5050
imp 5051 89
+ 5021 17
= 755 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
* 626 755
s 5061
= 7 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 5
= 788 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
* 626 577
s 5076
= 169 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 17
= 584 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
= 7 5077
imp 5091 89
all 5092
imp 5093 89
+ 5082 5
= 584 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5094 5100
imp 5101 89
imp 5102 104
imp 5090 5103
* 628 584
s 5105
= 169 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 17
= 755 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
= 7 5106
imp 5120 89
all 5121
imp 5122 89
+ 5111 5
= 755 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 104
imp 5119 5132
all 5133
* 364 755
s 5135
= 169 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 17
= 788 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
= 7 5136
imp 5150 89
all 5151
imp 5152 89
+ 5141 5
= 788 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 104
imp 5149 5162
all 5163
all 5164
= 1221 527
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 525 5170
imp 5171 89
= 1221 682
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 681 5177
imp 5178 89
imp 5179 104
imp 5172 5180
all 5181
all 5182
all 5183
spec 695 272 1209
spec 5184 127 5185
spec 5165 17 5186
spec 5134 1 5187
spec 5104 5 5188
= 730 127
imp 5190 89
all 5191
imp 5192 89
= 627 272
imp 5194 89
all 5195
imp 5196 89
imp 5075 5102
imp 5197 5198
imp 748 4531
all 5200
spec 5201 17 1209
spec 5199 1 5202
mp 5193 5203 1209
mp 5029 5204 1209
mp 3551 5189 5205
mp 3739 5206 1209
subst 5075 1 5 5207 1209
mp 5060 1209 5208
intro 5209
gen 5210
mp 5031 5048 5211
intro 5212
dne 5213
intro 5214
intro 5215
intro 5216
gen 5217
gen 5218
gen 5219
gen 5220
gen 5221
gen 5222
gen 5223
mp 822 5014 5224
intro 5225
imp 429 349
imp 220 5227
all 5228
+ 272 17
+ 5230 1
= 5231 5
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5229 5236
imp 5237 89
imp 5238 89
imp 220 5239
imp 5240 89
imp 5241 89
all 5242
+ 577 112
+ 5244 1
= 5245 5
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 352 5250
imp 5251 89
imp 5252 89
imp 220 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
spec 362 113 1209
spec 5258 5 5259
imp 797 271
imp 976 5261
all 5262
all 5263
imp 5264 89
imp 1046 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 764 715
imp 748 5274
all 5275
all 5276
imp 5277 89
all 5278
= 1212 5
imp 5280 89
all 5281
imp 5282 89
= 8 272
imp 5284 89
all 5285
imp 5286 89
imp 5287 349
imp 220 5288
all 5289
= 1300 5
imp 5291 89
all 5292
imp 5293 89
imp 797 715
imp 976 5295
all 5296
all 5297
imp 5298 89
all 5299
imp 5300 89
imp 5294 5301
imp 5290 5302
imp 220 5303
= 1388 5
imp 5305 89
all 5306
imp 5307 89
imp 4530 715
imp 576 5309
all 5310
all 5311
imp 5312 89
all 5313
imp 5314 89
imp 5308 5315
imp 352 5316
imp 220 5317
all 5318
= 1309 586
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 583 5324
imp 5325 89
imp 5326 715
imp 576 5327
all 5328
all 5329
imp 5330 89
all 5331
imp 5332 89
imp 3602 5333
imp 352 5334
imp 220 5335
all 5336
all 5337
spec 728 127 1209
spec 5338 112 5339
spec 5319 17 5340
spec 5304 1 5341
mp 220 5342 1209
mp 5229 5343 1209
= 1212 5230
imp 5345 89
all 5346
imp 5347 89
= 1300 5244
imp 5349 89
all 5350
imp 5351 89
imp 5249 5294
imp 5352 5353
= 1388 17
imp 5355 89
all 5356
imp 5357 89
imp 108 5308
imp 5358 5359
all 5360
spec 125 127 1209
spec 5361 2778 5362
spec 5354 1 5363
= 2778 2778
spec 5346 5 1209
refl 2778
law 5367
mp 5365 5366 5368
intro 5369
mp 5348 5364 5370
mp 5235 5371 1209
mp 5283 5344 5372
= 1241 1150
imp 5374 89
all 5375
imp 5376 89
+ 1155 272
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 4530 271
imp 1145 5386
all 5387
all 5388
imp 5389 89
imp 5385 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
* 628 112
s 5399
= 627 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 127
= 5 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
= 127 4162
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 4160 5418
imp 5419 89
= 112 4162
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 4160 5425
imp 5426 89
imp 5420 5427
imp 976 5428
all 5429
all 5430
imp 5431 89
imp 5413 5432
imp 5433 89
imp 5434 89
all 5435
imp 5287 481
imp 220 5437
all 5438
= 8 577
imp 5440 89
all 5441
imp 5442 89
imp 5443 562
imp 220 5444
all 5445
* 854 127
s 5447
= 169 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 17
= 5 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
= 272 586
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 583 5466
imp 5467 89
imp 5468 600
imp 1145 5469
all 5470
all 5471
imp 5472 89
imp 5461 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 345 5478
imp 5446 5479
imp 558 5480
imp 345 433
imp 220 5482
all 5483
= 5 3732
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 3731 5489
imp 5490 89
= 577 757
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 754 5496
imp 5497 89
= 112 757
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 754 5503
imp 5504 89
imp 5498 5505
imp 576 5506
all 5507
all 5508
imp 5509 89
imp 5491 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 429 5515
imp 5484 5516
imp 425 5517
all 5518
spec 616 1 1209
spec 615 5 5520
spec 5519 112 5521
spec 5481 17 5522
mp 317 5523 1209
mp 5439 5524 1209
= 5245 17
imp 5526 89
all 5527
imp 5528 89
= 113 5244
imp 5530 89
all 5531
imp 5532 89
+ 584 127
= 128 5534
imp 5535 89
all 5536
imp 5537 89
+ 5534 1
= 5539 5
imp 5540 89
all 5541
imp 5542 89
imp 5543 700
imp 5538 5544
= 1212 17
imp 5546 89
all 5547
imp 5548 89
imp 108 5283
imp 5549 5550
all 5551
spec 125 17 1209
spec 5552 5230 5553
spec 5545 5 5554
+ 17 272
= 5556 5230
spec 5531 272 1209
spec 2726 272 2727
mp 5557 5558 5559
intro 5560
mp 5533 5555 5561
mp 5529 5562 1209
mp 117 5525 5563
= 2085 1244
imp 5565 89
all 5566
imp 5567 89
+ 1249 577
= 17 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 4553 271
imp 1220 5577
all 5578
all 5579
imp 5580 89
imp 5576 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
spec 5587 1 1209
imp 797 5427
imp 976 5591
all 5592
all 5593
imp 5594 89
imp 5413 5595
imp 5596 89
spec 5393 17 1209
mp 5413 1209 1209
= 272 4452
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 4450 5604
imp 5605 89
= 127 4452
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 4450 5611
imp 5612 89
imp 5606 5613
imp 3597 5614
= 272 757
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 754 5620
imp 5621 89
imp 5498 5622
imp 1220 5623
all 5624
spec 5625 5 1209
spec 5615 1 5626
mp 976 5627 1209
* 364 788
s 5629
= 7 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 5
= 1221 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
imp 5643 5606
imp 3597 5644
imp 4553 5498
imp 1220 5646
all 5647
spec 5648 5 1209
spec 5645 1 5649
mp 976 5650 1209
mp 797 5651 1209
mp 5420 5628 5652
intro 5653
intro 5654
gen 5655
gen 5656
mp 5594 5599 5657
intro 5658
mp 5597 5598 5659
intro 5660
mp 5395 5590 5661
intro 5662
intro 5663
mp 5431 1209 1209
intro 5665
intro 5666
mp 5433 1209 5667
intro 5668
dne 5669
mp 5431 5664 5670
intro 5671
intro 5599
intro 5673
mp 5433 1209 5674
intro 5675
dne 5676
mp 5413 5672 5677
intro 5678
mp 5434 5679 1209
mp 5589 1209 5680
intro 5681
gen 5682
mp 5436 5564 5683
intro 5684
dne 5685
mp 5398 1209 5686
intro 5687
gen 5688
mp 5279 5373 5689
intro 5690
dne 5691
intro 5692
mp 5235 1209 1209
intro 5694
intro 5695
mp 5237 1209 5696
intro 5697
dne 5698
mp 5235 5693 5699
intro 5700
mp 5229 1209 1209
intro 5702
intro 5703
mp 5237 1209 5704
intro 5705
dne 5706
mp 5229 5701 5707
intro 5708
mp 5238 1209 1209
intro 5710
intro 5711
mp 5240 1209 5712
intro 5713
dne 5714
mp 5238 5709 5715
intro 5716
mp 220 1209 1209
intro 5718
intro 5719
mp 5240 1209 5720
intro 5721
dne 5722
mp 220 5717 5723
intro 5724
mp 5241 5725 1209
mp 5273 1209 5726
intro 5727
gen 5728
mp 5243 5260 5729
intro 5730
dne 5731
gen 5732
gen 5733
gen 5734
gen 5735
mp 781 5226 5736
intro 5737
= 169 127
imp 5739 89
all 5740
imp 5741 89
imp 764 5427
imp 5742 5743
all 5744
all 5745
imp 5746 89
all 5747
imp 5748 89
imp 345 5749
all 5750
= 25 17
imp 5752 89
all 5753
imp 5754 89
spec 5750 5 1209
spec 92 5 1209
mp 5755 5756 5757
intro 5758
= 169 626
imp 5760 89
all 5761
imp 5762 89
imp 5763 5743
all 5764
all 5765
imp 5766 89
all 5767
imp 5768 89
imp 488 5769
imp 5750 5770
all 5771
= 2 17
imp 5773 89
all 5774
imp 5775 89
imp 256 716
all 5777
all 5778
imp 5779 89
all 5780
imp 5781 89
imp 5776 5782
ind 5750
= 0 264
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 262 5789
imp 5790 89
imp 4169 5791
imp 256 5792
all 5793
all 5794
spec 5780 0 1209
= 169 17
imp 5797 89
all 5798
imp 5799 89
spec 181 5 1209
= 730 0
imp 5802 89
all 5803
imp 5804 89
imp 97 3606
imp 5805 5806
spec 3619 0 3620
spec 5807 5 5808
mp 256 5809 1209
spec 97 5 1209
mp 5776 5810 5811
mp 5800 5801 5812
intro 5813
dne 5814
intro 5815
intro 5816
gen 5817
gen 5818
mp 5795 5796 5819
intro 5820
intro 5821
mp 5783 5784 5822
mp 345 1209 1209
= 169 628
imp 5825 89
all 5826
imp 5827 89
imp 797 600
imp 5828 5829
all 5830
all 5831
imp 5832 89
all 5833
imp 5834 89
imp 4459 89
all 5836
imp 764 89
all 5838
imp 5839 89
= 788 264
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 262 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
all 5850
spec 401 272 1209
spec 5851 127 5852
spec 5840 5 5853
imp 4530 5505
imp 858 5855
all 5856
all 5857
imp 5858 89
all 5859
imp 5860 89
* 626 272
s 5862
= 169 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 17
= 5 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
imp 5622 5505
imp 748 5877
all 5878
all 5879
imp 5880 89
imp 5876 5881
imp 5882 89
imp 5883 89
all 5884
= 59 577
imp 5886 89
all 5887
imp 5888 89
imp 5287 5889
imp 220 5890
all 5891
* 628 577
s 5893
= 169 5894
imp 5895 89
all 5896
imp 5897 89
* 1 5894
+ 5899 17
= 5 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5898 5905
imp 5906 89
= 577 790
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 787 5912
imp 5913 89
= 112 790
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 787 5919
imp 5920 89
imp 5914 5921
imp 976 5922
all 5923
all 5924
imp 5925 89
imp 5907 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5287 5931
imp 5892 5932
imp 1549 5933
= 216 577
imp 5935 89
all 5936
imp 5937 89
= 59 584
imp 5939 89
all 5940
imp 5941 89
imp 345 5942
imp 220 5943
all 5944
= 5 5053
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5052 5950
imp 5951 89
= 584 4523
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 4521 5957
imp 5958 89
= 112 4523
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 4521 5964
imp 5965 89
imp 5959 5966
imp 576 5967
all 5968
all 5969
imp 5970 89
imp 5952 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5443 5976
imp 5945 5977
imp 5938 5978
all 5979
= 755 586
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 583 5985
imp 5986 89
imp 5987 600
imp 576 5988
all 5989
all 5990
imp 5991 89
imp 572 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 345 5997
imp 565 5998
imp 558 5999
all 6000
all 6001
spec 616 5 1209
spec 6002 112 6003
spec 5980 17 6004
spec 5934 1 6005
mp 425 6006 1209
= 8 584
imp 6008 89
all 6009
imp 6010 89
imp 6011 5889
imp 220 6012
spec 6013 1 1209
mp 220 6014 1209
= 128 577
imp 6016 89
all 6017
imp 6018 89
= 25 272
imp 6020 89
all 6021
imp 6022 89
imp 5283 108
imp 6023 6024
spec 125 1 1209
spec 124 112 6026
spec 6025 272 6027
mp 429 6028 1209
mp 6019 6029 1209
mp 5443 6015 6030
intro 6031
intro 6032
gen 6033
mp 436 6007 6034
= 1388 127
imp 6036 89
all 6037
imp 6038 89
imp 3602 108
imp 4670 6040
spec 124 577 6026
spec 6041 112 6042
* 626 584
s 6044
= 7 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 5
= 755 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
= 8 755
imp 6059 89
all 6060
imp 6061 89
imp 6058 6062
= 8 788
imp 6064 89
all 6065
imp 6066 89
imp 797 6067
all 6068
= 8 1221
imp 6070 89
all 6071
imp 6072 89
imp 5041 6073
all 6074
all 6075
spec 621 577 1209
spec 6076 272 6077
spec 6069 17 6078
spec 6063 1 6079
mp 4459 6080 1209
mp 6011 6043 6081
mp 6039 6082 1209
mp 429 6035 6083
imp 4553 5921
imp 1607 6085
all 6086
all 6087
imp 6088 89
all 6089
imp 6090 89
spec 6089 1 1209
= 5 272
imp 6093 89
= 730 584
imp 6095 89
all 6096
imp 6097 89
= 577 5154
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 5153 6103
imp 6104 89
= 127 5154
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 5153 6110
imp 6111 89
imp 6105 6112
imp 6098 6113
= 272 4523
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 4521 6119
imp 6120 89
imp 5959 6121
imp 1145 6122
all 6123
spec 6124 5 1209
spec 6114 1 6125
mp 748 6126 1209
* 364 1221
s 6128
= 7 6129
imp 6130 89
all 6131
imp 6132 89
* 1 6129
+ 6134 5
= 1309 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
imp 6142 6105
imp 6098 6143
imp 4577 5959
imp 1145 6145
all 6146
spec 6147 5 1209
spec 6144 1 6148
mp 748 6149 1209
mp 4530 6150 1209
mp 5622 6127 6151
intro 6152
= 25 577
imp 6154 89
all 6155
imp 6156 89
spec 4673 272 4674
spec 4680 272 4681
mp 858 6159 1209
mp 6157 6158 6160
mp 6094 6161 1209
mp 748 6153 6162
mp 5505 1209 6163
intro 6164
* 6 755
s 6166
= 169 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 17
= 127 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
subst 1701 5 272 1209 1709
* 854 788
s 6182
= 7 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 5
= 1221 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
* 1242 755
s 6197
= 7 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 5
= 127 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
= 627 6183
imp 6212 89
all 6213
imp 6214 89
+ 6188 127
= 1221 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
* 1242 1221
s 6224
= 1241 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 272
= 1309 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
= 7 6225
imp 6239 89
all 6240
imp 6241 89
+ 6230 5
= 1309 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 3281
imp 6238 6251
* 1329 1309
s 6253
= 169 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 17
= 1397 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
= 7 6254
imp 6268 89
all 6269
imp 6270 89
+ 6259 5
= 1397 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 104
imp 6267 6280
all 6281
* 364 1397
s 6283
= 169 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 17
= 1464 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
= 7 6284
imp 6298 89
all 6299
imp 6300 89
+ 6289 5
= 1464 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
imp 6309 104
imp 6297 6310
all 6311
all 6312
= 1908 527
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 525 6318
imp 6319 89
= 1908 682
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 681 6325
imp 6326 89
imp 6327 104
imp 6320 6328
all 6329
all 6330
all 6331
spec 695 788 1209
spec 6332 755 6333
spec 6313 272 6334
spec 6282 112 6335
spec 6252 1 6336
mp 6223 6337 1209
mp 6196 6338 1209
subst 6211 112 1 6339 1209
intro 6340
* 6 1221
s 6342
= 169 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 17
= 1309 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
= 1 577
refl 272
law 6358
subst 6357 272 5 6181 6359
subst 6356 5 272 6360 1209
mp 6196 6341 6361
subst 6180 272 5 6181 6362
mp 5505 1209 6363
intro 6364
mp 6094 6165 6365
intro 6366
dne 6367
intro 6368
intro 6369
gen 6370
gen 6371
mp 5858 6092 6372
intro 6373
intro 6374
mp 5880 1209 1209
intro 6376
intro 6377
mp 5882 1209 6378
intro 6379
dne 6380
mp 5880 6375 6381
intro 6382
mp 5876 1209 1209
intro 6384
intro 6385
mp 5882 1209 6386
intro 6387
dne 6388
mp 5876 6383 6389
intro 6390
mp 5883 6391 1209
mp 6091 1209 6392
intro 6393
gen 6394
mp 5885 6084 6395
intro 6396
dne 6397
mp 5861 1209 6398
intro 6399
gen 6400
mp 5837 5854 6401
intro 6402
dne 6403
mp 5835 1209 6404
intro 6405
gen 6406
mp 5748 5824 6407
intro 6408
dne 6409
intro 6410
= 25 168
imp 6412 89
all 6413
imp 6414 89
imp 186 108
imp 6415 6416
spec 124 193 6026
spec 6417 17 6418
spec 102 1 1209
mp 102 6419 6420
mp 488 6421 1209
mp 345 6411 6422
intro 6423
intro 6424
gen 6425
mp 5772 5823 6426
mp 5751 5759 6427
intro 6428
intro 6429
intro 6430
gen 6431
gen 6432
gen 6433
gen 6434
mp 729 5738 6435
intro 6436
+ 535 5
= 6438 272
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 681 6443
imp 6444 89
+ 535 17
= 6446 272
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 525 6451
imp 6452 89
= 730 5863
imp 6454 89
all 6455
imp 6456 89
* 5863 1
+ 6458 112
= 6459 577
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
= 7 5863
imp 6467 89
all 6468
imp 6469 89
+ 6458 5
= 6471 577
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 3084
imp 6466 6479
* 5894 1
+ 6481 17
= 6482 584
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 5898 6487
imp 6488 89
= 7 5894
imp 6490 89
all 6491
imp 6492 89
+ 6481 5
= 6494 584
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 6501 104
imp 6489 6502
all 6503
= 652 755
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 651 6509
imp 6510 89
= 370 755
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 368 6516
imp 6517 89
imp 6518 104
imp 6511 6519
all 6520
all 6521
spec 671 127 1209
spec 6522 257 6523
spec 6504 5 6524
spec 6480 1 6525
+ 5868 5
= 577 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6470 6532
imp 6533 89
imp 6534 6478
* 579 1
+ 6536 5
= 6537 584
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 583 6542
imp 6543 89
imp 593 6544
all 6545
= 755 264
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 262 6551
imp 6552 89
= 384 755
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 262 6558
imp 6559 89
imp 6553 6560
all 6561
all 6562
spec 676 127 1209
spec 6563 112 6564
spec 6546 17 6565
spec 6535 5 6566
mp 534 6567 1209
mp 6453 6526 6568
spec 6535 1 6566
mp 689 6570 1209
mp 6445 6569 6571
intro 6572
intro 6573
gen 6574
gen 6575
gen 6576
gen 6577
gen 6578
mp 696 6437 6579
intro 6580
mp 262 1209 1209
intro 6582
intro 6583
mp 270 1209 6584
intro 6585
dne 6586
mp 262 1209 6587
mp 268 1209 1209
intro 6589
intro 6590
mp 270 1209 6591
intro 6592
dne 6593
spec 6448 1 1209
* 493 5
+ 6596 17
= 6597 1
= 1 272
refl 127
law 6600
subst 6599 127 264 1209 6601
= 6597 42
= 535 526
spec 66 258 1209
spec 6604 1 6605
refl 384
law 6607
subst 6603 383 263 6606 6608
subst 6598 264 127 6602 6609
mp 385 6595 6610
intro 6611
mp 6450 1209 6612
intro 6613
gen 6614
mp 267 6594 6615
intro 6616
dne 6617
mp 388 6588 6618
intro 6619
intro 6620
gen 6621
gen 6622
gen 6623
gen 6624
mp 677 6581 6625
intro 6626
imp 638 89
all 6628
+ 633 17
= 634 6630
+ 1 127
= 6632 2725
= 127 112
imp 6633 6634
= 2704 13
= 272 5
imp 6636 6637
all 6638
spec 46 112 1209
spec 6639 17 6640
spec 6635 633 6641
+ 3408 127
= 6643 1
= 577 1
* 628 1
+ 6646 112
+ 3408 112
= 6647 6648
imp 345 3084
imp 121 6650
spec 214 5 1209
spec 6651 1 6652
= 730 628
imp 6654 89
all 6655
imp 6656 89
= 627 854
imp 6658 89
all 6659
imp 6660 89
+ 996 112
= 6662 577
+ 6646 127
= 6664 577
imp 6665 204
imp 6663 6666
imp 6661 6667
= 1241 1242
imp 6669 89
all 6670
imp 6671 89
+ 1149 127
= 6673 584
* 854 1
+ 6675 272
= 6676 584
imp 6677 204
imp 6674 6678
imp 6672 6679
all 6680
= 2085 1329
imp 6682 89
all 6683
imp 6684 89
+ 1243 272
= 6686 755
* 1242 1
+ 6688 17
= 6689 755
imp 6690 204
imp 6687 6691
imp 6685 6692
all 6693
all 6694
= 627 1417
imp 6696 89
all 6697
imp 6698 89
+ 1330 112
= 6700 788
* 1329 1
+ 6702 17
= 6703 788
imp 6704 204
imp 6701 6705
imp 6699 6706
all 6707
all 6708
all 6709
= 634 1221
= 637 1221
imp 6712 204
imp 6711 6713
imp 632 6714
all 6715
all 6716
all 6717
all 6718
spec 646 272 1209
spec 6719 127 6720
spec 6710 17 6721
spec 6695 112 6722
spec 6681 1 6723
spec 6668 5 6724
mp 6657 6725 1209
mp 638 6726 1209
mp 635 6727 1209
mp 108 6653 6728
= 1241 854
imp 6730 89
all 6731
imp 6732 89
= 6643 577
= 6647 577
imp 6735 345
imp 6734 6736
imp 6733 6737
= 2085 1242
imp 6739 89
all 6740
imp 6741 89
+ 1149 272
= 6743 584
+ 6675 127
= 6745 584
imp 6746 204
imp 6744 6747
imp 6742 6748
all 6749
= 4740 1329
imp 6751 89
all 6752
imp 6753 89
+ 1243 577
= 6755 755
imp 6756 6691
imp 6754 6757
all 6758
all 6759
spec 6710 112 6721
spec 6760 17 6761
spec 6750 5 6762
spec 6738 1 6763
mp 632 6764 1209
mp 635 6765 1209
mp 638 6766 1209
mp 204 6729 6767
subst 1701 5 1 6768 1709
subst 1556 1 5 6769 1558
refl 6630
law 6771
subst 6649 5 1 6770 6772
= 1 6662
refl 637
law 6775
subst 6774 637 272 1209 6776
subst 6645 637 6630 6773 6777
subst 6644 272 6630 6778 1209
mp 6631 6642 6779
mp 3280 1209 6780
intro 6781
gen 6782
mp 6629 1209 6783
intro 6784
dne 6785
mp 37 1209 6786
intro 6787
gen 6788
mp 655 1209 6789
intro 6790
dne 6791
intro 6792
mp 663 1209 1209
intro 6794
intro 6795
mp 665 1209 6796
intro 6797
dne 6798
mp 663 6793 6799
intro 6800
mp 368 1209 1209
intro 6802
intro 6803
mp 665 1209 6804
intro 6805
dne 6806
mp 368 6801 6807
intro 6808
mp 666 6809 1209
intro 6810
mp 656 1209 1209
intro 6812
intro 6813
mp 658 1209 6814
intro 6815
dne 6816
mp 656 6811 6817
intro 6818
mp 651 1209 1209
intro 6820
intro 6821
mp 658 1209 6822
intro 6823
dne 6824
mp 651 6819 6825
intro 6826
mp 659 6827 1209
intro 6828
intro 6829
gen 6830
gen 6831
gen 6832
gen 6833
mp 672 6627 6834
intro 6835
s 6643
+ 6837 1
= 6838 6643
imp 6839 89
all 6840
imp 6841 89
spec 181 634 1209
+ 6662 1
= 6844 6643
imp 6845 89
all 6846
imp 6847 89
= 6838 6662
imp 6849 89
all 6850
imp 6851 89
+ 3777 272
s 6853
+ 6854 1
* 854 17
+ 6856 127
= 6855 6857
imp 6858 89
all 6859
imp 6860 89
+ 6857 1
= 6862 5
imp 6863 89
all 6864
imp 6865 89
= 6855 5
imp 6867 89
all 6868
imp 6869 89
imp 6866 6870
imp 6861 6871
* 1242 127
+ 6873 577
s 6874
+ 6875 1
= 6876 17
imp 6877 89
all 6878
imp 6879 89
= 6876 5
imp 6881 89
all 6882
imp 6883 89
imp 108 6884
imp 6880 6885
all 6886
s 634
spec 125 6888 1209
spec 6887 637 6889
spec 6872 634 6890
+ 3408 628
+ 6892 1
= 6893 6662
imp 6894 89
all 6895
imp 6896 89
= 6838 6892
imp 6898 89
all 6899
imp 6900 89
+ 3777 854
= 6855 6902
imp 6903 89
all 6904
imp 6905 89
+ 6902 1
= 6907 5
imp 6908 89
all 6909
imp 6910 89
imp 6911 6870
imp 6906 6912
+ 633 626
spec 6887 6914 6889
spec 6913 637 6915
+ 3408 626
+ 6917 1
= 6918 6892
imp 6919 89
all 6920
imp 6921 89
= 6838 6917
imp 6923 89
all 6924
imp 6925 89
+ 3777 628
= 6855 6927
imp 6928 89
all 6929
imp 6930 89
+ 6927 1
= 6932 5
imp 6933 89
all 6934
imp 6935 89
imp 6936 6870
imp 6931 6937
+ 633 364
spec 6887 6939 6889
spec 6938 6914 6940
= 6888 6939
= 6837 1
imp 6943 6870
spec 110 6888 1209
spec 6944 6939 6945
= 1 6917
addS 633 112
law 6948
refl 6939
law 6950
subst 6947 6939 6888 6949 6951
mp 6942 6946 6952
mp 6926 6941 6953
+ 3408 1
= 6955 3408
imp 6956 89
all 6957
imp 6958 89
+ 3777 1
= 6960 3777
imp 6961 89
all 6962
imp 6963 89
= 1241 5
imp 6965 89
all 6966
imp 6967 89
+ 3777 5
= 6932 6969
imp 6970 89
all 6971
imp 6972 89
imp 6968 6973
imp 6964 6974
+ 6873 1
= 6976 6873
imp 6977 89
all 6978
imp 6979 89
+ 6873 17
+ 6981 1
+ 6873 5
= 6982 6983
imp 6984 89
all 6985
imp 6986 89
imp 108 6987
imp 6980 6988
all 6989
+ 4854 1
= 6991 112
imp 6992 89
all 6993
imp 6994 89
+ 4854 17
+ 6996 1
= 6997 135
imp 6998 89
all 6999
imp 7000 89
imp 108 7001
imp 6995 7002
all 7003
all 7004
spec 144 633 1209
spec 7005 633 7006
spec 6990 364 7007
spec 6975 626 7008
spec 92 633 1209
mp 6959 7009 7010
mp 632 7011 1209
mp 6922 6954 7012
mp 6901 6916 7013
+ 996 1
= 7015 6662
imp 7016 89
all 7017
imp 7018 89
= 6893 996
imp 7020 89
all 7021
imp 7022 89
= 6907 6856
imp 7024 89
all 7025
imp 7026 89
+ 6856 1
= 7028 5
imp 7029 89
all 7030
imp 7031 89
imp 7032 6911
imp 7027 7033
+ 6873 1242
+ 7035 1
= 7036 17
imp 7037 89
all 7038
imp 7039 89
= 7036 5
imp 7041 89
all 7042
imp 7043 89
imp 108 7044
imp 7040 7045
all 7046
spec 125 6914 1209
spec 7047 636 7048
spec 7034 637 7049
* 628 168
+ 7051 1
= 7052 996
imp 7053 89
all 7054
imp 7055 89
= 6893 7051
imp 7057 89
all 7058
imp 7059 89
* 854 364
= 6907 7061
imp 7062 89
all 7063
imp 7064 89
+ 7061 1
= 7066 5
imp 7067 89
all 7068
imp 7069 89
imp 7070 6911
imp 7065 7071
* 626 6
spec 7047 7073 7048
spec 7072 636 7074
= 6914 7073
= 6892 1
imp 7077 6911
spec 110 6914 1209
spec 7078 7073 7079
= 1 7051
mulS 626 5
law 7082
refl 7073
law 7084
subst 7081 7073 6914 7083 7085
mp 7076 7080 7086
mp 7060 7075 7087
= 7066 1149
imp 7089 89
all 7090
imp 7091 89
imp 3606 7092
imp 3776 7093
= 4740 1242
imp 7095 89
all 7096
imp 7097 89
* 1242 17
+ 7099 1
= 7100 1243
imp 7101 89
all 7102
imp 7103 89
imp 108 7104
imp 7098 7105
all 7106
= 4753 112
imp 7108 89
all 7109
imp 7110 89
* 1329 17
+ 7112 1
= 7113 148
imp 7114 89
all 7115
imp 7116 89
imp 108 7117
imp 7111 7118
all 7119
all 7120
spec 157 626 1209
spec 7121 626 7122
spec 7107 6 7123
spec 7094 1 7124
mp 3772 7125 3810
mp 186 7126 1209
mp 7056 7088 7127
mp 7023 7050 7128
= 637 637
spec 7017 17 1209
mp 7130 7131 6776
intro 7132
mp 7019 7129 7133
mp 6897 7014 7134
mp 6852 6891 7135
= 637 634
= 6662 1
imp 7138 6866
spec 110 637 1209
spec 7139 634 7140
= 1 6643
refl 634
law 7143
subst 7142 634 272 1209 7144
subst 7138 272 634 7145 1209
mp 7137 7141 7146
mp 6848 7136 7147
mp 6842 6843 7148
intro 7149
imp 204 89
spec 624 1 1209
spec 623 5 7152
mp 7151 7153 1209
mp 186 7150 7154
intro 7155
dne 7156
intro 7157
intro 7158
intro 7159
gen 7160
gen 7161
gen 7162
gen 7163
gen 7164
gen 7165
mp 647 6836 7166
intro 7167
imp 1556 89
spec 210 1 1209
spec 209 5 7170
imp 353 345
spec 206 5 1209
spec 7172 1 7173
mp 200 7174 1209
mp 204 7171 7175
imp 3084 121
spec 110 5 1209
spec 7177 1 7178
subst 1556 1 5 1209 1558
mp 104 7179 7180
mp 108 1209 7181
intro 7182
mp 7169 7176 7183
intro 7184
gen 7185
gen 7186
mp 625 7168 7187
intro 7188
+ 5 263
= 7190 127
spec 6021 263 1209
* 5 493
+ 17 7193
= 7194 1
= 25 42
spec 15 5 1209
spec 7196 263 7197
subst 7195 264 127 6602 7198
mp 7191 7192 7199
intro 7200
mp 6023 1209 7201
intro 7202
gen 7203
mp 267 6594 7204
intro 7205
dne 7206
intro 7207
gen 7208
gen 7209
gen 7210
gen 7211
mp 622 7189 7212
intro 7213
= 7 127
imp 7215 89
all 7216
imp 7217 89
* 6 272
s 7219
* 7220 1
* 5863 17
s 7222
= 7221 7223
imp 7224 89
all 7225
imp 7226 89
imp 7218 7227
all 7228
imp 7229 89
all 7230
imp 204 433
imp 220 7232
all 7233
* 6 577
s 7235
* 7236 1
* 4446 17
s 7238
= 7237 7239
imp 7240 89
all 7241
imp 7242 89
imp 488 7243
all 7244
imp 7245 89
all 7246
imp 7247 89
imp 7234 7248
imp 425 7249
spec 507 17 1209
spec 7250 5 7251
mp 558 7252 1209
mp 565 7253 1209
+ 5868 112
= 5 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 6457 7260
imp 7261 89
imp 764 5505
imp 748 7263
all 7264
all 7265
imp 7266 89
imp 7262 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
s 6596
* 492 272
+ 7274 17
* 7273 7275
+ 272 7276
= 7277 527
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 525 7282
imp 7283 89
* 5894 112
s 7285
* 5893 584
+ 7287 127
* 7286 7288
+ 584 7289
= 7290 586
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 583 7295
imp 7296 89
imp 593 7297
imp 576 7298
all 7299
all 7300
imp 7301 89
imp 7284 7302
imp 7303 89
s 383
* 257 127
+ 7306 5
* 7305 7307
+ 127 7308
spec 7270 7309 1209
= 25 492
imp 7311 89
all 7312
imp 7313 89
imp 121 4679
spec 175 5 1209
spec 7315 257 7316
= 128 492
imp 7318 89
all 7319
imp 7320 89
= 25 127
imp 7322 89
all 7323
imp 7324 89
= 113 272
imp 7326 89
all 7327
imp 7328 89
imp 5283 121
imp 7329 7330
= 128 17
imp 7332 89
all 7333
imp 7334 89
imp 108 700
imp 7335 7336
all 7337
spec 125 5 1209
spec 7338 112 7339
spec 7331 257 7340
mp 7325 7341 1209
+ 4344 1
= 7343 492
imp 7344 89
all 7345
imp 7346 89
= 128 4344
imp 7348 89
all 7349
imp 7350 89
* 51 272
= 1212 7352
imp 7353 89
all 7354
imp 7355 89
+ 7352 1
= 7357 5
imp 7358 89
all 7359
imp 7360 89
imp 7361 5283
imp 7356 7362
= 1300 17
imp 7364 89
all 7365
imp 7366 89
imp 108 5294
imp 7367 7368
all 7369
spec 125 112 1209
spec 7370 3905 7371
spec 7363 257 7372
= 112 3905
imp 3281 5283
spec 110 112 1209
spec 7375 3905 7376
= 1 4344
spec 56 112 1209
refl 3905
law 7380
subst 7378 3905 112 7379 7381
mp 7374 7377 7382
mp 7351 7373 7383
= 128 127
imp 7385 89
all 7386
imp 7387 89
= 216 364
imp 7389 89
all 7390
imp 7391 89
= 216 626
imp 7393 89
all 7394
imp 7395 89
= 7357 633
imp 7397 89
all 7398
imp 7399 89
imp 5283 7400
imp 7396 7401
= 216 628
imp 7403 89
all 7404
imp 7405 89
+ 3494 1
= 7407 996
imp 7408 89
all 7409
imp 7410 89
imp 108 7411
imp 7406 7412
all 7413
= 7407 148
imp 7415 89
all 7416
imp 7417 89
imp 108 7418
imp 558 7419
all 7420
all 7421
spec 157 51 1209
spec 7422 168 7423
spec 7414 112 7424
spec 7402 112 7425
spec 312 17 1209
mp 7392 7426 7427
spec 92 112 1209
mp 7388 7428 7429
mp 7347 7384 7430
mp 7321 7342 7431
mp 7314 7317 7432
mp 525 1209 7433
* 1 7307
+ 7435 127
* 7436 258
+ 7437 5
= 7309 7438
spec 7279 7436 1209
s 535
* 7441 7275
+ 272 7442
* 1 7275
+ 7444 272
* 7445 493
+ 7446 17
= 7443 7447
s 6458
* 5862 577
+ 7450 5
* 7449 7451
+ 577 7452
* 1 7451
+ 7454 577
* 7455 5863
+ 7456 5
= 7453 7457
all 7458
s 6481
* 5893 17
+ 7461 5
* 7460 7462
+ 17 7463
* 1 7462
+ 7465 17
* 7466 5894
+ 7467 5
= 7464 7468
all 7469
all 7470
spec 520 257 1209
spec 7471 127 7472
spec 7459 5 7473
spec 7448 1 7474
mp 7439 7440 7475
intro 7476
mp 7281 7434 7477
intro 7478
mp 7284 1209 7479
= 6536 7289
imp 7481 89
all 7482
imp 7483 89
* 5016 1
= 7485 5
imp 7486 89
all 7487
imp 7488 89
+ 755 5
= 7490 5053
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 5052 7495
imp 7496 89
imp 7489 7497
imp 5060 7498
+ 7450 112
* 7223 7500
= 169 5062
imp 7502 89
all 7503
imp 7504 89
+ 5067 17
= 788 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
* 5062 1
= 7514 5
imp 7515 89
all 7516
imp 7517 89
+ 788 5
= 7519 7506
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7505 7524
imp 7525 89
imp 7518 7526
imp 7513 7527
all 7528
= 169 5630
imp 7530 89
all 7531
imp 7532 89
+ 5635 17
= 1221 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7533 7539
imp 7540 89
* 5630 1
= 7542 5
imp 7543 89
all 7544
imp 7545 89
+ 1221 5
= 7547 7534
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7533 7552
imp 7553 89
imp 7546 7554
imp 7541 7555
all 7556
all 7557
= 1309 527
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 525 7563
imp 7564 89
+ 1309 5
= 7566 527
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 525 7571
imp 7572 89
imp 539 7573
imp 7565 7574
all 7575
all 7576
all 7577
spec 553 577 1209
spec 7578 272 7579
spec 7558 5 7580
spec 7529 1 7581
spec 7499 7501 7582
mp 593 7583 1209
= 6536 7286
imp 7585 89
all 7586
imp 7587 89
* 854 584
s 7589
* 7590 127
s 7591
= 7485 7592
imp 7593 89
all 7594
imp 7595 89
* 7592 5
= 7485 7597
imp 7598 89
all 7599
imp 7600 89
imp 7596 7601
= 7514 17
imp 7603 89
all 7604
imp 7605 89
= 7514 69
imp 7607 89
all 7608
imp 7609 89
imp 7606 7610
all 7611
spec 337 7220 1209
spec 7612 7223 7613
spec 7602 7500 7614
= 7 577
imp 7616 89
all 7617
imp 7618 89
* 6 584
s 7620
* 7621 1
= 7622 7592
imp 7623 89
all 7624
imp 7625 89
imp 7619 7626
spec 7627 5 1209
mp 576 7628 1209
mp 7588 7615 7629
mp 7484 7584 7630
intro 7631
intro 7632
gen 7633
gen 7634
mp 7301 7480 7635
intro 7636
mp 7304 7310 7637
intro 7638
mp 7272 1209 7639
intro 7640
gen 7641
mp 7231 7254 7642
intro 7643
dne 7644
intro 7645
intro 7646
intro 7647
gen 7648
gen 7649
gen 7650
gen 7651
mp 617 7214 7652
intro 7653
mp 525 1209 1209
intro 7655
intro 7656
mp 533 1209 7657
intro 7658
dne 7659
mp 525 1209 7660
mp 531 1209 1209
intro 7662
intro 7663
mp 533 1209 7664
intro 7665
dne 7666
+ 577 17
= 7668 7255
imp 7669 89
all 7670
imp 7671 89
= 6458 17
imp 7673 89
all 7674
+ 584 112
+ 5899 127
= 7676 7677
imp 7678 89
all 7679
imp 7680 89
* 8 5863
+ 7682 112
= 7668 7683
spec 7679 8 1209
* 18 5894
+ 7686 127
= 2725 7687
* 5 5863
+ 7689 112
= 1 584
refl 577
law 7692
subst 7691 577 7690 1209 7693
* 17 5894
+ 7695 127
+ 7696 1
= 7697 7687
* 5894 5
= 1 7699
refl 6458
law 7701
subst 7700 6458 17 1209 7702
subst 3284 17 6458 7703 3292
+ 7696 7699
= 7705 1
* 127 272
* 1 7707
* 5 7707
+ 273 112
+ 7709 7710
+ 5 7711
+ 1687 7712
+ 7708 7713
+ 1 7714
= 1 7687
= 7687 1
+ 7709 273
+ 5 7718
+ 1687 7719
+ 7708 7720
+ 1 7721
+ 7722 112
* 272 577
* 5 7724
* 17 7724
+ 7726 3282
+ 17 7727
+ 902 7728
+ 7725 7729
+ 5 7730
+ 7731 127
= 7732 1
+ 7721 112
+ 1 7734
+ 7730 127
+ 5 7736
= 7737 8
= 7736 1
+ 7720 112
+ 7708 7740
+ 7729 127
+ 7725 7742
+ 7725 1
= 7743 7744
= 7742 1
+ 7719 112
+ 1687 7747
+ 7728 127
+ 902 7749
+ 902 1
= 7750 7751
= 7749 1
+ 7718 112
+ 5 7754
+ 7727 127
+ 17 7756
= 7757 25
+ 7727 1
+ 3282 1
+ 7726 7760
= 7759 7761
* 577 584
* 112 7763
+ 7764 5
+ 7765 1
+ 7764 8
= 7766 7767
all 7768
spec 23 7709 1209
spec 7769 273 7770
spec 7762 112 7771
refl 7755
law 7773
subst 7758 7754 7711 7772 7774
+ 7728 1
+ 17 7759
= 7776 7777
+ 112 8
= 159 7779
all 7780
spec 23 5 1209
spec 7781 7718 7782
spec 7778 112 7783
subst 7753 7755 7712 7775 7784
refl 7748
law 7786
subst 7752 7747 7712 7785 7787
+ 7729 1
+ 902 7776
= 7789 7790
* 17 584
+ 7792 5
+ 7793 1
+ 7792 8
= 7794 7795
all 7796
spec 23 1687 1209
spec 7797 7719 7798
spec 7791 112 7799
subst 7746 7748 7713 7788 7800
refl 7741
law 7802
subst 7745 7740 7713 7801 7803
+ 7730 1
+ 7725 7789
= 7805 7806
* 17 7763
+ 7808 5
+ 7809 1
+ 7808 8
= 7810 7811
all 7812
spec 23 7708 1209
spec 7813 7720 7814
spec 7807 112 7815
subst 7739 7741 7714 7804 7816
refl 7735
law 7818
subst 7738 7734 7714 7817 7819
+ 7731 1
+ 5 7805
= 7821 7822
spec 23 1 1209
spec 22 7721 7824
spec 7823 112 7825
subst 7733 7735 7715 7820 7826
= 7687 6632
= 7686 1
+ 7707 272
+ 51 7830
* 13 7831
+ 5 17
+ 7724 577
+ 51 7834
* 7833 7835
= 7836 1
+ 7708 1687
+ 1 7838
+ 7839 7719
+ 7725 902
+ 5 7841
+ 7842 7728
= 7843 1
+ 7838 7719
+ 1 7845
+ 7841 7728
+ 5 7847
= 7848 8
+ 7841 1
+ 7725 7751
= 7850 7851
spec 7813 1687 7814
spec 7852 7719 7853
refl 7846
law 7855
subst 7849 7845 7721 7854 7856
+ 7842 1
+ 5 7850
= 7858 7859
spec 22 7838 7824
spec 7860 7719 7861
subst 7844 7846 7722 7857 7862
* 1 7831
* 5 7831
+ 7864 7865
* 5 7835
* 17 7835
+ 7867 7868
= 7869 1
+ 7839 7865
+ 7842 7868
= 7872 7858
= 7868 1
* 5 51
* 5 7830
+ 7875 7876
* 17 51
* 17 7834
+ 7878 7879
= 7880 1
+ 5 7876
+ 17 7879
= 7883 25
+ 7724 1
* 17 7885
+ 7726 70
= 7886 7887
* 112 8
+ 148 326
= 7889 7890
all 7891
spec 74 5 1209
spec 7892 7707 7893
spec 7888 272 7894
refl 7882
law 7896
subst 7884 7876 7718 7895 7897
+ 1 7879
= 7880 7899
refl 7877
law 7901
subst 7900 7875 5 2423 7902
subst 7881 7882 7719 7898 7903
* 17 216
+ 7878 70
= 7905 7906
spec 7892 51 7893
spec 7907 7830 7908
subst 7874 7877 7719 7904 7909
refl 7871
law 7911
subst 7873 7865 7719 7910 7912
+ 1 7868
= 7869 7914
= 7867 1
* 1 7830
+ 52 7917
* 5 7834
+ 7875 7919
= 7920 1
+ 1 7917
+ 5 7919
= 7923 8
* 5 7885
+ 7725 59
= 7925 7926
spec 74 1 1209
spec 73 7707 7928
spec 7927 272 7929
refl 7922
law 7931
subst 7924 7917 7838 7930 7932
+ 1 7919
= 7920 7934
spec 53 1 1209
refl 7918
law 7937
subst 7935 52 1 7936 7938
subst 7921 7922 7839 7933 7939
* 5 216
+ 7875 59
= 7941 7942
spec 73 51 7928
spec 7943 7830 7944
subst 7916 7918 7839 7940 7945
refl 7866
law 7947
subst 7915 7864 7839 7946 7948
subst 7870 7871 7840 7913 7949
* 7833 1
+ 59 70
= 7951 7952
spec 80 1 1209
spec 79 5 7954
spec 7953 7831 7955
subst 7837 7866 7840 7950 7956
subst 7837 7840 7722 7863 7957
* 13 5863
* 7833 5894
= 7960 7951
= 5894 1
+ 7830 51
+ 7834 51
= 7964 1
+ 51 272
+ 7707 7966
+ 7724 216
+ 51 7885
= 7968 7969
+ 7763 8
+ 7763 1
+ 5 7972
= 7971 7973
all 7974
spec 34 7707 1209
spec 7975 51 7976
spec 7970 272 7977
+ 7707 2768
+ 577 51
+ 7724 7980
= 7981 7885
+ 1 577
= 1300 7983
spec 15 272 1209
spec 7984 51 7985
refl 7979
law 7987
subst 7982 2768 7966 7986 7988
+ 7834 1
+ 7724 1300
= 7990 7991
+ 7763 5
+ 7993 1
= 7994 7971
all 7995
spec 23 7707 1209
spec 7996 272 7997
spec 7992 51 7998
subst 7965 7979 7967 7989 7999
subst 7965 7967 7831 7978 8000
s 7830
= 1 7964
+ 7830 0
s 8004
+ 7834 0
s 8006
= 8007 193
add0 7830
law 8009
refl 8005
law 8011
subst 8008 8004 7830 8010 8012
addS 7830 0
law 8014
subst 7965 8005 8002 8013 8015
refl 7963
law 8017
subst 8003 7963 8002 8016 8018
= 5894 193
= 5893 1
* 2754 272
* 7966 577
= 8023 1
+ 272 7707
spec 7984 7707 7985
+ 7352 7707
* 51 577
+ 8028 7724
+ 1 7724
= 8029 8030
spec 56 272 1209
refl 8027
law 8033
subst 8031 7352 272 8032 8034
* 7966 1
+ 55 1766
= 8036 8037
+ 51 5
* 8039 1
+ 55 59
= 8040 8041
all 8042
spec 80 51 1209
spec 8043 127 8044
spec 8038 272 8045
subst 8024 8027 8025 8035 8046
subst 8024 8025 7830 8026 8047
= 5893 2496
= 628 1
= 1 2768
= 2768 1
+ 127 0
s 8053
= 2334 193
add0 127
law 8056
refl 8054
law 8058
subst 8055 8053 127 8057 8059
addS 127 0
law 8061
subst 8052 8054 626 8060 8062
refl 2766
law 8064
subst 8051 2766 626 8063 8065
subst 8050 2766 2754 2771 8066
refl 5862
law 8068
subst 8049 626 2754 8067 8069
subst 8021 8022 7830 8048 8070
refl 5863
law 8072
subst 8020 5862 7830 8071 8073
subst 7962 8002 7963 8019 8074
subst 7962 7963 7831 8001 8075
refl 7959
law 8077
subst 7961 5863 7831 8076 8078
= 7686 5899
spec 7196 1 7197
refl 7682
law 8082
subst 8080 8 13 8081 8083
subst 7829 7959 7832 8079 8084
subst 7829 7832 7722 7958 8085
refl 7683
law 8087
subst 7828 7682 7722 8086 8088
subst 7717 7723 7715 7827 8089
subst 7716 7683 7715 8090 8088
+ 7712 7839
+ 3282 127
+ 7726 8093
+ 17 8094
+ 8095 7842
= 8096 1
+ 1687 7711
+ 7708 8098
+ 1 8099
+ 5 8100
+ 902 8094
+ 7725 8102
+ 5 8103
+ 17 8104
= 8105 1
+ 5 8099
+ 1 8107
+ 17 8103
+ 5 8109
= 8110 8
= 8109 1
+ 5 8098
+ 7708 8113
+ 17 8102
+ 7725 8115
= 8116 7744
+ 17 7751
+ 902 25
= 8118 8119
+ 5 113
= 7779 8121
all 8122
spec 34 5 1209
spec 8123 1687 8124
spec 8120 7711 8125
refl 8114
law 8127
subst 8117 8113 7713 8126 8128
+ 17 7744
+ 7725 25
= 8130 8131
spec 8123 7708 8124
spec 8132 8098 8133
subst 8112 8114 7714 8129 8134
refl 8108
law 8136
subst 8111 8107 7714 8135 8137
spec 8123 1 8124
spec 32 8099 8139
subst 8106 8108 7715 8138 8140
+ 7711 7839
+ 5 8142
+ 8094 7842
+ 17 8144
= 8145 25
= 8144 1
+ 1687 7710
+ 7708 8148
+ 1 8149
+ 7709 8150
+ 902 8093
+ 7725 8152
+ 5 8153
+ 7726 8154
= 8155 1
+ 7709 8149
+ 1 8157
+ 7726 8153
+ 5 8159
= 8160 8
= 8159 1
+ 7709 8148
+ 7708 8163
+ 7726 8152
+ 7725 8165
= 8166 7744
+ 7726 7751
+ 7726 1
+ 902 8169
= 8168 8170
+ 7764 1
+ 5 8172
= 7767 8173
all 8174
spec 34 7709 1209
spec 8175 1687 8176
spec 8171 7710 8177
refl 8164
law 8179
subst 8167 8163 8098 8178 8180
+ 7726 7744
+ 7725 8169
= 8182 8183
spec 8175 7708 8176
spec 8184 8148 8185
subst 8162 8164 8099 8181 8186
refl 8158
law 8188
subst 8161 8157 8099 8187 8189
+ 7726 8
+ 5 8169
= 8191 8192
spec 8175 1 8176
spec 8193 8149 8194
subst 8156 8158 8100 8190 8195
+ 7710 7839
+ 7709 8197
+ 8093 7842
+ 7726 8199
= 8200 8169
= 8199 1
+ 1687 112
+ 7708 8203
+ 1 8204
+ 273 8205
+ 902 127
+ 7725 8207
+ 5 8208
+ 3282 8209
= 8210 1
+ 273 8204
+ 1 8212
+ 3282 8208
+ 5 8214
= 8215 8
= 8214 1
+ 273 8203
+ 7708 8218
+ 3282 8207
+ 7725 8220
= 8221 7744
+ 3282 7751
+ 902 7760
= 8223 8224
+ 4056 8
+ 4056 1
+ 5 8227
= 8226 8228
all 8229
spec 34 273 1209
spec 8230 1687 8231
spec 8225 112 8232
refl 8219
law 8234
subst 8222 8218 8148 8233 8235
+ 3282 7744
+ 7725 7760
= 8237 8238
spec 8230 7708 8231
spec 8239 8203 8240
subst 8217 8219 8149 8236 8241
refl 8213
law 8243
subst 8216 8212 8149 8242 8244
+ 3282 8
+ 5 7760
= 8246 8247
spec 8230 1 8231
spec 8248 8204 8249
subst 8211 8213 8150 8245 8250
+ 112 7839
+ 273 8252
+ 127 7842
+ 3282 8254
= 8255 7760
= 8254 1
+ 112 7838
+ 1 8258
+ 127 7841
+ 5 8260
= 8261 8
= 8260 1
+ 112 1687
+ 7708 8264
+ 127 902
+ 7725 8266
= 8267 7744
= 128 6632
spec 15 112 1209
spec 8269 1687 8270
refl 8265
law 8272
subst 8268 8264 8203 8271 8273
+ 127 7744
+ 7725 128
= 8275 8276
+ 272 8
+ 5 1212
= 8278 8279
all 8280
spec 34 112 1209
spec 8281 7708 8282
spec 8277 1687 8283
subst 8263 8265 8204 8274 8284
refl 8259
law 8286
subst 8262 8258 8204 8285 8287
spec 8281 1 8282
spec 2761 7838 8289
subst 8257 8259 8205 8288 8290
refl 8253
law 8292
subst 8256 8252 8205 8291 8293
+ 8093 1
+ 3282 128
= 8295 8296
+ 4056 5
+ 8298 1
= 8299 8226
all 8300
spec 23 273 1209
spec 8301 112 8302
spec 8297 7839 8303
subst 8202 8253 8206 8294 8304
subst 8202 8206 8150 8251 8305
refl 8198
law 8307
subst 8201 8197 8150 8306 8308
+ 8094 1
+ 7726 8295
= 8310 8311
spec 7769 7710 7770
spec 8312 7839 8313
subst 8147 8198 8151 8309 8314
subst 8147 8151 8100 8196 8315
refl 8143
law 8317
subst 8146 8142 8100 8316 8318
+ 8095 1
+ 17 8310
= 8320 8321
spec 7781 7711 7782
spec 8322 7839 8323
subst 8097 8143 8101 8319 8324
subst 8097 8101 7715 8141 8325
+ 7712 6458
+ 8095 7699
= 8328 8320
= 7699 1
* 7831 1
* 7835 5
= 8332 1
* 7830 1
+ 55 8334
* 7834 5
+ 238 8336
= 8337 1
+ 1 8334
+ 5 8336
= 8340 8
= 8336 1
* 7707 1
+ 8343 1766
* 7724 5
* 577 5
+ 8345 8346
= 8347 1
+ 7708 1766
+ 7725 8346
= 8350 7744
* 577 1
= 8352 2496
spec 66 272 1209
spec 8353 1 8354
refl 8349
law 8356
subst 8351 1766 1687 8355 8357
+ 1 8346
= 8347 8359
= 8345 1
* 127 1687
* 272 902
= 8363 1
* 1650 272
* 273 1
* 5 1766
= 8366 8367
spec 85 127 2627
spec 8368 272 8369
* 1761 272
* 2641 577
= 8372 2496
= 1766 1687
spec 66 127 1209
spec 8374 1 8375
refl 8371
law 8377
subst 8373 1761 1650 8376 8378
= 1 8372
* 8346 1
* 577 59
= 8381 8382
all 8383
spec 86 127 1209
spec 8384 1 8385
spec 2644 272 8386
subst 8380 8371 8362 8387 8378
subst 8364 8371 8365 8379 8388
subst 8364 8365 7708 8370 8389
* 127 1766
* 272 8346
= 8392 1766
refl 8391
law 8394
subst 8393 1766 1687 8355 8395
* 7724 1
* 272 8352
= 8397 8398
spec 8384 272 8385
spec 8399 1 8400
subst 8361 8391 8362 8396 8401
subst 8361 8362 7708 8390 8402
refl 8344
law 8404
subst 8360 8343 7708 8403 8405
subst 8348 8349 7838 8358 8406
* 7834 1
+ 8397 8352
= 8408 8409
* 7993 1
* 7763 1
+ 8412 59
= 8411 8413
all 8414
spec 80 7707 1209
spec 8415 272 8416
spec 8410 1 8417
subst 8342 8344 7838 8407 8418
refl 8339
law 8420
subst 8341 8334 7838 8419 8421
+ 1 8336
= 8337 8423
spec 56 1 1209
refl 8335
law 8426
subst 8424 55 1 8425 8427
subst 8338 8339 7839 8422 8428
* 7835 1
+ 55 8408
= 8430 8431
spec 8043 7830 8044
spec 8432 1 8433
subst 8333 8335 7839 8429 8434
= 7699 64
subst 8436 5863 7831 8076 7702
subst 8330 8331 7839 8435 8437
refl 8327
law 8439
subst 8329 6458 7839 8438 8440
+ 1 7699
= 7705 8442
= 7696 1
= 7696 6632
= 7695 1
= 7695 70
refl 7689
law 8448
subst 8447 5863 7831 8076 8449
subst 8446 7865 7719 7910 8450
refl 7690
law 8452
subst 8445 7689 7719 8451 8453
subst 8444 7747 7712 7785 8454
+ 7690 6458
refl 8456
law 8457
subst 8443 7690 7712 8455 8458
subst 7706 8327 8092 8441 8459
subst 7706 8092 7715 8326 8460
subst 7706 7715 7683 8091 8461
subst 7698 6458 17 7704 8462
subst 7688 7690 577 7694 8463
mp 7684 7685 8464
intro 8465
mp 7681 1209 8466
intro 8467
gen 8468
mp 7675 1209 8469
intro 8470
dne 8471
mp 7672 1209 8472
intro 8473
gen 8474
mp 530 7667 8475
intro 8476
dne 8477
mp 544 7661 8478
intro 8479
intro 8480
intro 8481
gen 8482
gen 8483
gen 8484
gen 8485
gen 8486
mp 554 7654 8487
intro 8488
+ 2330 17
* 731 8490
+ 112 8491
= 8492 1
* 5 112
* 1 8494
* 17 112
* 1 8496
* 112 112
* 17 8498
* 1 8499
+ 17 8496
+ 5 8501
+ 8500 8502
+ 8497 8503
+ 8495 8504
+ 64 8505
* 5 8490
+ 8507 112
* 8508 626
+ 8509 17
= 1 8510
= 8510 1
+ 8500 8501
+ 8497 8513
+ 8495 8514
+ 64 8515
+ 8516 5
* 5 17
* 5 4195
* 112 127
* 5 8520
* 127 127
* 112 8522
* 5 8523
+ 112 8520
+ 8524 8525
+ 8521 8526
+ 8519 8527
+ 8518 8528
+ 8529 17
= 8530 1
+ 8515 5
+ 64 8532
+ 8528 17
+ 8518 8534
+ 8518 1
= 8535 8536
= 8534 1
+ 8514 5
+ 8495 8539
+ 8527 17
+ 8519 8541
+ 8519 1
= 8542 8543
= 8541 1
+ 8513 5
+ 8497 8546
+ 8526 17
+ 8521 8548
+ 8521 1
= 8549 8550
= 8548 1
+ 8501 5
+ 8500 8553
+ 8525 17
+ 8524 8555
+ 8524 1
= 8556 8557
= 8555 1
+ 5 8496
+ 17 8560
+ 112 25
+ 17 113
= 8562 8563
spec 2762 5 2763
spec 8564 8496 8565
+ 8496 5
+ 17 8567
+ 8520 17
+ 112 8569
= 8570 113
+ 8520 1
+ 1 8520
= 8572 8573
spec 15 8496 1209
spec 8574 5 8575
refl 8568
law 8577
subst 8571 8567 8560 8576 8578
+ 8525 1
+ 112 8572
= 8580 8581
spec 2781 8496 2782
spec 8582 5 8583
subst 8559 8568 8561 8579 8584
subst 8559 8561 8502 8566 8585
refl 8554
law 8587
subst 8558 8553 8502 8586 8588
+ 8526 1
+ 8524 8580
= 8590 8591
* 272 272
* 127 8593
* 17 8594
+ 8595 5
+ 8596 1
+ 8595 8
= 8597 8598
all 8599
spec 23 8500 1209
spec 8600 8501 8601
spec 8592 5 8602
subst 8552 8554 8503 8589 8603
refl 8547
law 8605
subst 8551 8546 8503 8604 8606
+ 8527 1
+ 8521 8590
= 8608 8609
* 17 7707
+ 8611 5
+ 8612 1
+ 8611 8
= 8613 8614
all 8615
spec 23 8497 1209
spec 8616 8513 8617
spec 8610 5 8618
subst 8545 8547 8504 8607 8619
refl 8540
law 8621
subst 8544 8539 8504 8620 8622
+ 8528 1
+ 8519 8608
= 8624 8625
* 17 862
+ 8627 5
+ 8628 1
+ 8627 8
= 8629 8630
all 8631
spec 23 8495 1209
spec 8632 8514 8633
spec 8626 5 8634
subst 8538 8540 8505 8623 8635
refl 8533
law 8637
subst 8537 8532 8505 8636 8638
+ 8529 1
+ 8518 8624
= 8640 8641
+ 8567 1
+ 8496 8
= 8643 8644
all 8645
spec 23 64 1209
spec 8646 8515 8647
spec 8642 5 8648
subst 8531 8533 8506 8639 8649
= 8510 42
= 8509 1
+ 8497 17
+ 64 8653
* 8654 2698
+ 8521 112
+ 8518 8656
* 8657 2754
= 8658 1
+ 64 8495
+ 8660 8514
+ 8518 8519
+ 8662 1
+ 8518 8543
= 8663 8664
spec 8646 8495 8647
spec 8665 8514 8666
* 64 2698
* 8653 2698
+ 8668 8669
* 8518 2754
* 8656 2754
+ 8671 8672
= 8673 1
+ 8660 8669
+ 8662 8672
= 8676 8663
= 8672 1
+ 8497 8500
+ 8679 8501
+ 8521 8524
+ 8681 1
+ 8521 8557
= 8682 8683
spec 8616 8500 8617
spec 8684 8501 8685
* 8497 2698
* 17 2698
+ 8687 8688
* 8521 2754
* 112 2754
+ 8690 8691
= 8692 1
+ 8679 8688
+ 8681 8691
= 8695 8682
= 8691 1
+ 7878 8496
* 112 51
+ 8699 8520
= 8700 8573
spec 53 17 1209
refl 8698
law 8703
subst 8701 7878 17 8702 8704
* 112 216
+ 8699 326
= 8706 8707
* 127 8
+ 1863 1761
= 8709 8710
all 8711
spec 74 17 1209
spec 8712 51 8713
spec 8708 112 8714
subst 8697 8698 8501 8705 8715
refl 8694
law 8717
subst 8696 8688 8501 8716 8718
+ 1 8691
= 8692 8720
= 8690 1
* 8497 51
* 8497 112
+ 8723 8724
* 8521 51
* 8521 127
+ 8726 8727
= 8728 1
+ 8497 8724
+ 8521 8727
= 8731 8550
= 8727 1
* 8496 112
* 1 8734
* 8520 127
* 5 8736
= 8737 59
* 8520 1
* 112 1761
= 8739 8740
all 2640
spec 86 17 1209
spec 8742 112 8743
spec 8741 112 8744
refl 8735
law 8746
subst 8738 8734 8499 8745 8747
* 8521 1
* 5 8739
= 8749 8750
spec 85 8496 2627
spec 8751 112 8752
subst 8733 8735 8500 8748 8753
refl 8730
law 8755
subst 8732 8724 8500 8754 8756
+ 1 8727
= 8728 8758
spec 53 8497 1209
refl 8725
law 8761
subst 8759 8723 8497 8760 8762
subst 8729 8730 8679 8757 8763
* 8521 216
+ 8726 8749
= 8765 8766
* 8611 8
* 8611 5
* 8611 1
+ 8769 8770
= 8768 8771
all 8772
spec 74 8497 1209
spec 8773 51 8774
spec 8767 112 8775
subst 8722 8725 8679 8764 8776
refl 8689
law 8778
subst 8721 8687 8679 8777 8779
subst 8693 8694 8680 8719 8780
* 8656 1
+ 8749 326
= 8782 8783
* 8612 1
+ 8770 59
= 8785 8786
all 8787
spec 80 8497 1209
spec 8788 17 8789
spec 8784 2698 8790
subst 8678 8689 8680 8781 8791
subst 8678 8680 8514 8686 8792
refl 8675
law 8794
subst 8677 8669 8514 8793 8795
+ 1 8672
= 8673 8797
= 8671 1
* 64 51
* 64 112
+ 8800 8801
* 8518 51
* 8518 127
+ 8803 8804
= 8805 1
+ 64 8801
+ 8518 8804
= 8808 8536
* 8518 1
* 5 70
= 8810 8811
spec 85 5 2627
spec 8812 112 8813
refl 8807
law 8815
subst 8809 8801 8495 8814 8816
+ 1 8804
= 8805 8818
spec 53 64 1209
refl 8802
law 8821
subst 8819 8800 64 8820 8822
subst 8806 8807 8660 8817 8823
* 8518 216
+ 8803 8810
= 8825 8826
* 8496 8
* 8496 5
* 8496 1
+ 8829 8830
= 8828 8831
all 8832
spec 74 64 1209
spec 8833 51 8834
spec 8827 112 8835
subst 8799 8802 8660 8824 8836
refl 8670
law 8838
subst 8798 8668 8660 8837 8839
subst 8674 8675 8661 8796 8840
* 8657 1
+ 8810 8782
= 8842 8843
* 8567 1
+ 8830 59
= 8845 8846
all 8847
spec 80 64 1209
spec 8848 8653 8849
spec 8844 2698 8850
subst 8659 8670 8661 8841 8851
subst 8659 8661 8516 8667 8852
* 8654 364
* 8657 626
= 8855 8842
= 626 1
spec 8269 51 8270
= 1 2766
= 2766 1
= 8054 193
add0 112
law 8862
refl 2733
law 8864
subst 8861 2456 112 8863 8865
addS 112 0
law 8867
subst 8860 2733 364 8866 8868
refl 2729
law 8870
subst 8859 2729 364 8869 8871
subst 8857 2729 2698 8858 8872
refl 8854
law 8874
subst 8856 364 2698 8873 8875
* 1 626
= 8509 8877
= 8508 1
+ 64 8497
+ 8880 17
+ 8518 8521
+ 8882 1
+ 8518 8550
= 8883 8884
spec 8646 8497 8647
spec 8885 17 8886
= 8508 2725
= 8507 1
* 1 8560
* 5 25
+ 8518 59
= 8891 8892
spec 73 5 7928
spec 8893 8496 8894
= 8507 59
= 8490 1
= 8490 42
spec 2631 17 2632
refl 510
law 8900
subst 8898 414 8496 8899 8901
subst 8897 8567 8560 8576 8902
refl 513
law 8904
subst 8896 510 8560 8903 8905
subst 8889 8890 8880 8895 8906
refl 514
law 8908
subst 8888 513 8880 8907 8909
subst 8879 8881 8654 8887 8910
refl 515
law 8912
subst 8878 514 8654 8911 8913
subst 8652 8854 8655 8876 8914
subst 8652 8655 8516 8853 8915
refl 516
law 8917
subst 8651 515 8516 8916 8918
subst 8512 8517 8506 8650 8919
subst 8511 516 8506 8920 8918
+ 8500 8560
+ 8497 8922
+ 8495 8923
+ 64 8924
+ 17 8925
+ 17 8520
+ 8524 8927
+ 8521 8928
+ 8519 8929
+ 8518 8930
+ 112 8931
= 8932 1
+ 17 8924
+ 64 8934
+ 112 8930
+ 8518 8936
= 8937 8536
= 8936 1
+ 17 8923
+ 8495 8940
+ 112 8929
+ 8519 8942
= 8943 8543
= 8942 1
+ 17 8922
+ 8497 8946
+ 112 8928
+ 8521 8948
= 8949 8550
= 8948 1
+ 8500 8561
+ 112 8927
+ 8524 8953
= 8954 8557
refl 8952
law 8956
subst 8955 8561 8502 8566 8957
+ 112 8557
+ 8524 113
= 8959 8960
spec 2762 8500 2763
spec 8961 8560 8962
subst 8951 8952 8503 8958 8963
refl 8947
law 8965
subst 8950 8946 8503 8964 8966
+ 112 8550
+ 8521 113
= 8968 8969
spec 2762 8497 2763
spec 8970 8922 8971
subst 8945 8947 8504 8967 8972
refl 8941
law 8974
subst 8944 8940 8504 8973 8975
+ 112 8543
+ 8519 113
= 8977 8978
spec 2762 8495 2763
spec 8979 8923 8980
subst 8939 8941 8505 8976 8981
refl 8935
law 8983
subst 8938 8934 8505 8982 8984
+ 112 8536
+ 8518 113
= 8986 8987
spec 2762 64 2763
spec 8988 8924 8989
subst 8933 8935 8506 8985 8990
= 8492 113
= 8491 1
+ 1 1023
+ 51 8994
* 8995 8560
+ 5 2623
+ 51 8997
* 8998 8927
= 8999 1
+ 8495 8679
+ 64 9001
+ 8560 9002
+ 8519 8681
+ 8518 9004
+ 8927 9005
= 9006 1
+ 8500 8496
+ 8497 9008
+ 8495 9009
+ 64 9010
+ 5 9011
+ 8524 8520
+ 8521 9013
+ 8519 9014
+ 8518 9015
+ 17 9016
= 9017 1
+ 5 9010
+ 64 9019
+ 17 9015
+ 8518 9021
= 9022 8536
= 9021 1
+ 5 9009
+ 8495 9025
+ 17 9014
+ 8519 9027
= 9028 8543
= 9027 1
+ 5 9008
+ 8497 9031
+ 17 9013
+ 8521 9033
= 9034 8550
+ 17 8557
+ 8524 25
= 9036 9037
spec 8123 8500 8124
spec 9038 8496 9039
refl 9032
law 9041
subst 9035 9031 8922 9040 9042
+ 17 8550
+ 8521 25
= 9044 9045
spec 8123 8497 8124
spec 9046 9008 9047
subst 9030 9032 8923 9043 9048
refl 9026
law 9050
subst 9029 9025 8923 9049 9051
+ 17 8543
+ 8519 25
= 9053 9054
spec 8123 8495 8124
spec 9055 9009 9056
subst 9024 9026 8924 9052 9057
refl 9020
law 9059
subst 9023 9019 8924 9058 9060
+ 17 8536
+ 8518 25
= 9062 9063
spec 8123 64 8124
spec 9064 9010 9065
subst 9018 9020 8925 9061 9066
+ 8496 9002
+ 5 9068
+ 8520 9005
+ 17 9070
= 9071 25
= 9070 1
+ 8496 9001
+ 64 9074
+ 8520 9004
+ 8518 9076
= 9077 8536
= 9076 1
+ 8496 8679
+ 8495 9080
+ 8520 8681
+ 8519 9082
= 9083 8543
= 9082 1
+ 8496 8500
+ 8497 9086
+ 8520 8524
+ 8521 9088
= 9089 8550
spec 8574 8500 8575
refl 9087
law 9092
subst 9090 9086 9008 9091 9093
+ 8520 8550
+ 8521 8572
= 9095 9096
+ 7707 8
+ 7707 1
+ 5 9099
= 9098 9100
all 9101
spec 34 8496 1209
spec 9102 8497 9103
spec 9097 8500 9104
subst 9085 9087 9009 9094 9105
refl 9081
law 9107
subst 9084 9080 9009 9106 9108
+ 8520 8543
+ 8519 8572
= 9110 9111
spec 9102 8495 9103
spec 9112 8679 9113
subst 9079 9081 9010 9109 9114
refl 9075
law 9116
subst 9078 9074 9010 9115 9117
+ 8520 8536
+ 8518 8572
= 9119 9120
spec 9102 64 9103
spec 9121 9001 9122
subst 9073 9075 9011 9118 9123
refl 9069
law 9125
subst 9072 9068 9011 9124 9126
+ 8927 1
+ 17 8572
= 9128 9129
spec 7781 8496 7782
spec 9130 9002 9131
subst 9007 9069 9012 9127 9132
subst 9007 9012 8925 9067 9133
* 51 8560
* 8994 8560
+ 9135 9136
* 51 8927
* 8997 8927
+ 9138 9139
= 9140 1
+ 8560 9136
+ 8927 9139
= 9143 9128
= 9139 1
+ 8495 8500
+ 8880 9146
+ 8519 8524
+ 8882 9148
= 9149 1
+ 8497 9146
+ 64 9151
+ 8521 9148
+ 8518 9153
= 9154 8536
+ 8521 8543
+ 8519 8550
= 9156 9157
+ 8611 1
+ 5 9159
= 8614 9160
all 9161
spec 34 8497 1209
spec 9162 8495 9163
spec 9158 8500 9164
refl 9152
law 9166
subst 9155 9151 9001 9165 9167
spec 8885 9146 8886
subst 9150 9152 9002 9168 9169
* 1023 8560
+ 8890 9171
* 5 8927
* 2623 8927
+ 9173 9174
= 9175 1
+ 8880 9171
+ 8882 9174
= 9178 8883
= 9174 1
* 1023 5
* 1023 8496
+ 9181 9182
* 2623 17
* 2623 8520
+ 9184 9185
= 9186 1
+ 8495 9182
+ 8519 9185
= 9189 8543
= 9185 1
* 112 8496
* 1 9192
* 127 8520
* 5 9194
= 9195 59
= 9194 1
* 414 112
* 2330 127
= 9199 1650
refl 9198
law 9201
subst 9200 414 8496 8899 9202
= 1 9199
* 2330 1
* 127 326
= 9205 9206
spec 2645 17 2646
spec 9207 112 9208
subst 9204 9198 9192 9209 9202
subst 9197 9198 8734 9203 9210
subst 9197 8734 8499 8745 9211
refl 9193
law 9213
subst 9196 9192 8499 9212 9214
spec 2626 8496 2628
subst 9191 9193 8500 9215 9216
refl 9188
law 9218
subst 9190 9182 8500 9217 9219
+ 1 9185
= 9186 9221
= 9184 1
* 1 148
* 5 146
= 9225 59
spec 2631 5 2632
refl 9224
law 9228
subst 9226 148 8494 9227 9229
spec 2626 5 2628
subst 9223 9224 8495 9230 9231
refl 9183
law 9233
subst 9222 9181 8495 9232 9234
subst 9187 9188 9146 9220 9235
* 2623 25
+ 9184 2624
= 9237 9238
* 17 272
* 9240 8
* 9240 5
* 9240 1
+ 9242 9243
= 9241 9244
all 9245
spec 74 1023 1209
spec 9246 5 9247
spec 9239 8496 9248
subst 9180 9183 9146 9236 9249
refl 9177
law 9251
subst 9179 9171 9146 9250 9252
+ 1 9174
= 9175 9254
refl 9172
law 9256
subst 9255 8890 8880 8895 9257
subst 9176 9177 9147 9253 9258
* 8997 1
+ 59 2624
= 9260 9261
spec 79 1023 7954
spec 9262 8560 9263
subst 9145 9172 9147 9259 9264
subst 9145 9147 9002 9170 9265
refl 9142
law 9267
subst 9144 9136 9002 9266 9268
+ 1 9139
= 9140 9270
= 9138 1
* 51 8496
+ 238 9273
* 51 8520
+ 3494 9275
= 9276 1
+ 5 9273
+ 17 9275
= 9279 25
spec 56 8496 1209
refl 9278
law 9282
subst 9280 9273 8496 9281 9283
+ 1 9275
= 9276 9285
spec 56 5 1209
refl 9274
law 9288
subst 9286 238 5 9287 9289
subst 9277 9278 8560 9284 9290
* 51 25
+ 3494 55
= 9292 9293
* 51 8
+ 238 55
= 9295 9296
all 9297
spec 74 51 1209
spec 9298 5 9299
spec 9294 8496 9300
subst 9272 9274 8560 9291 9301
refl 9137
law 9303
subst 9271 9135 8560 9302 9304
subst 9141 9142 9003 9269 9305
* 8998 1
+ 55 9260
= 9307 9308
spec 8043 8994 8044
spec 9309 8560 9310
subst 9000 9137 9003 9306 9311
subst 9000 9003 8925 9134 9312
* 8995 510
* 8998 8490
= 9315 9307
refl 9314
law 9317
subst 9316 510 8560 8903 9318
* 1 8490
= 8491 9320
= 731 1
+ 8994 51
+ 8997 51
= 9324 1
+ 51 1023
+ 1 9326
+ 5 216
+ 51 8
= 9328 9329
spec 34 1 1209
spec 33 51 9331
spec 9330 1023 9332
+ 1023 51
+ 1 9334
+ 2623 51
+ 5 9336
= 9337 8
+ 2623 1
+ 1 2623
= 9339 9340
spec 15 1023 1209
spec 9341 51 9342
refl 9335
law 9344
subst 9338 9334 9326 9343 9345
+ 8997 1
+ 5 9339
= 9347 9348
spec 22 1023 7824
spec 9349 51 9350
subst 9325 9335 9327 9346 9351
subst 9325 9327 8995 9333 9352
s 8994
= 1 9324
+ 8994 0
s 9356
+ 8997 0
s 9358
= 9359 193
add0 8994
law 9361
refl 9357
law 9363
subst 9360 9356 8994 9362 9364
addS 8994 0
law 9366
subst 9325 9357 9354 9365 9367
refl 9323
law 9369
subst 9355 9323 9354 9368 9370
= 731 193
= 633 1
* 2698 1
* 2754 5
= 9375 1
+ 55 326
+ 238 1863
= 9378 1
+ 1 326
+ 5 1863
= 9381 8
refl 9380
law 9383
subst 9382 326 1023 2633 9384
+ 1 1863
= 9378 9386
refl 9377
law 9388
subst 9387 55 1 8425 9389
subst 9379 9380 8994 9385 9390
* 2754 1
+ 55 1761
= 9392 9393
spec 8043 112 8044
spec 9394 1 9395
subst 9376 9377 8994 9391 9396
= 633 64
refl 369
law 9399
subst 9398 364 2698 8873 9400
subst 9373 9374 8994 9397 9401
refl 509
law 9403
subst 9372 369 8994 9402 9404
subst 9322 9354 9323 9371 9405
subst 9322 9323 8995 9353 9406
refl 511
law 9408
subst 9321 509 8995 9407 9409
subst 8993 9314 8996 9319 9410
subst 8993 8996 8925 9313 9411
refl 512
law 9413
subst 8992 511 8925 9412 9414
subst 8493 8926 8506 8991 9415
subst 8493 8506 516 8921 9416
gen 9417
gen 9418
gen 9419
gen 9420
mp 521 8489 9421
intro 9422
imp 488 7227
all 9424
imp 9425 89
all 9426
imp 9427 89
imp 204 9428
all 9429
spec 9429 1 1209
spec 92 1 1209
mp 92 9431 9432
intro 9433
imp 368 7227
all 9435
imp 9436 89
all 9437
imp 9438 89
imp 444 9439
imp 9429 9440
all 9441
= 7 0
imp 9443 89
all 9444
imp 9445 89
imp 9446 499
all 9447
imp 9448 89
all 9449
imp 9450 89
imp 97 9451
ind 9429
* 6 112
s 9454
* 9455 1
* 258 0
s 9457
= 9456 9458
imp 9459 89
all 9460
imp 9461 89
imp 9446 9462
all 9463
spec 9449 0 1209
spec 181 1 1209
imp 97 186
imp 256 9467
= 730 17
imp 9469 89
all 9470
imp 9471 89
imp 108 3606
imp 9472 9473
all 9474
spec 125 193 1209
spec 9475 0 9476
spec 9468 1 9477
mp 9446 9478 1209
spec 97 1 1209
mp 97 9479 9480
mp 180 9466 9481
intro 9482
dne 9483
intro 9484
gen 9485
mp 9464 9465 9486
intro 9487
intro 9488
mp 9452 9453 9489
spec 6417 5 6418
mp 102 9491 6420
mp 444 9492 1209
mp 204 1209 9493
= 7 626
imp 9495 89
all 9496
imp 9497 89
* 5894 17
s 9499
= 7237 9500
imp 9501 89
all 9502
imp 9503 89
imp 9498 9504
all 9505
imp 9506 89
all 9507
imp 9508 89
* 449 5
= 9510 7449
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
= 113 112
imp 9517 89
all 9518
imp 9519 89
* 579 5
= 9521 7460
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 7218 9528
imp 7388 9529
imp 5892 9530
imp 1549 9531
imp 5443 5942
imp 220 9533
all 9534
* 750 5
s 7485
= 9536 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 444 9544
imp 6023 9545
imp 9535 9546
imp 5938 9547
all 9548
= 216 584
imp 9550 89
all 9551
imp 9552 89
= 59 755
imp 9554 89
all 9555
imp 9556 89
imp 429 9557
imp 220 9558
all 9559
* 783 5
* 5136 1
s 9562
= 9561 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 444 9570
imp 440 9571
imp 9560 9572
imp 9553 9573
all 9574
all 9575
spec 465 112 1209
spec 9576 17 9577
spec 9549 17 9578
spec 9532 5 9579
mp 425 9580 1209
mp 436 9581 1209
spec 92 17 1209
mp 9520 9582 9583
mp 805 9584 1209
= 7 628
imp 9586 89
all 9587
imp 9588 89
* 7590 17
s 9590
= 7622 9591
imp 9592 89
all 9593
imp 9594 89
imp 9589 9595
all 9596
imp 9597 89
all 9598
imp 9599 89
= 7 854
imp 9601 89
all 9602
imp 9603 89
* 6167 1
* 6198 17
s 9606
= 9605 9607
imp 9608 89
all 9609
imp 9610 89
imp 9604 9611
all 9612
imp 9613 89
all 9614
imp 9615 89
* 127 9591
+ 9617 17
* 7590 9618
s 9619
= 7622 9620
imp 9621 89
all 9622
imp 9623 89
imp 9589 9624
all 9625
* 17 7449
+ 9627 1
spec 9614 9628 1209
* 783 1
= 9630 5
imp 9631 89
all 9632
imp 9633 89
s 7699
* 7286 9635
* 112 9635
+ 9637 5
* 5894 9638
s 9639
= 1 9620
* 7590 1
s 9642
* 127 9643
+ 9644 1
* 7590 9645
s 9646
* 7592 9643
= 9647 9648
* 6198 1
s 9650
* 5 9651
+ 9652 1
* 6198 9653
s 9654
* 6198 5
s 9656
* 9657 9651
= 9655 9658
all 9659
spec 476 5894 1209
spec 9660 112 9661
spec 9649 5 9662
refl 9640
law 9664
subst 9641 9640 9636 9663 9665
= 1 127
imp 9667 89
* 7592 9591
= 7622 9669
imp 9670 89
all 9671
imp 9672 89
* 6198 272
s 9674
= 9630 9675
imp 9676 89
all 9677
imp 9678 89
* 9675 5
= 9630 9680
imp 9681 89
all 9682
imp 9683 89
imp 9679 9684
= 7542 17
imp 9686 89
all 9687
imp 9688 89
= 7542 69
imp 9690 89
all 9691
imp 9692 89
imp 9689 9693
all 9694
* 193 577
s 9696
spec 337 9697 1209
spec 9695 7286 9698
spec 9685 9635 9699
= 7 272
imp 9701 89
all 9702
imp 9703 89
= 9605 9675
imp 9705 89
all 9706
imp 9707 89
imp 7619 9708
spec 9709 1 1209
spec 209 127 7170
spec 340 1 1209
spec 339 127 9712
mp 9589 9713 1209
mp 5287 9711 9714
mp 9668 9715 1209
mp 9704 9710 9716
mp 7626 9700 9717
mp 9673 1209 9718
intro 9719
* 6198 112
s 9721
* 9675 9722
= 9605 9723
imp 9724 89
all 9725
imp 9726 89
subst 1556 1 127 1209 1558
* 854 755
s 9729
* 9730 1
= 9731 5
imp 9732 89
all 9733
imp 9734 89
* 9635 7286
= 1 9669
* 7592 1
* 1 7592
= 9738 9739
spec 66 7286 1209
spec 9740 9635 9741
refl 9636
law 9743
subst 9737 9636 9736 9742 9744
* 5106 1
= 9746 9591
imp 9747 89
all 9748
imp 9749 89
= 9731 9722
imp 9751 89
all 9752
imp 9753 89
* 9722 5
= 9731 9755
imp 9756 89
all 9757
imp 9758 89
imp 9754 9759
* 1242 788
s 9761
* 9762 1
= 9763 17
imp 9764 89
all 9765
imp 9766 89
= 9763 69
imp 9768 89
all 9769
imp 9770 89
imp 9767 9771
all 9772
spec 337 5077 1209
spec 9773 9635 9774
spec 9760 7286 9775
* 5077 17
= 9777 9635
spec 9748 17 1209
mp 9778 9779 1209
intro 9780
mp 9750 9776 9781
subst 9735 9736 9636 9745 9782
subst 9727 127 1 9728 9783
mp 9673 1209 9784
intro 9785
mp 9668 9720 9786
intro 9787
dne 9788
subst 9634 9636 9640 9666 9789
intro 9790
gen 9791
mp 9626 9629 9792
intro 9793
mp 9616 1209 9794
intro 9795
gen 9796
mp 9513 1209 9797
intro 9798
dne 9799
mp 9600 1209 9800
intro 9801
gen 9802
mp 9516 9585 9803
intro 9804
dne 9805
mp 9509 1209 9806
intro 9807
gen 9808
mp 9427 9494 9809
intro 9810
dne 9811
intro 9812
intro 9813
gen 9814
mp 9442 9490 9815
mp 9430 9434 9816
intro 9817
intro 9818
gen 9819
gen 9820
mp 508 9423 9821
intro 9822
s 148
* 17 9824
+ 9825 5
* 112 9826
s 9827
= 9828 1
* 17 17
* 5 9830
* 1 9831
+ 4026 8518
+ 9832 9833
+ 51 9834
s 414
* 9836 9824
= 1 9837
= 9837 1
+ 51 8518
+ 51 4026
* 9840 9841
+ 51 8496
+ 51 8494
* 9843 9844
= 9845 1
+ 9832 8518
+ 9841 9847
* 5 8499
+ 9849 8496
+ 9844 9850
= 9851 1
+ 4026 9847
+ 51 9853
+ 8494 9850
+ 51 9855
= 9856 216
+ 9849 1
+ 8494 9858
+ 8494 1
+ 9849 9860
= 9859 9861
+ 4195 8
+ 4195 1
+ 5 9864
= 9863 9865
all 9866
spec 34 4026 1209
spec 9867 9832 9868
spec 9862 8518 9869
refl 9854
law 9871
subst 9857 9853 9834 9870 9872
+ 9844 1
+ 51 9860
= 9874 9875
+ 8039 1
= 9877 9329
all 9878
spec 23 51 1209
spec 9879 4026 9880
spec 9876 9847 9881
subst 9852 9854 9835 9873 9882
* 51 9841
* 8518 9841
+ 9884 9885
* 51 9844
* 8496 9844
+ 9887 9888
= 9889 1
+ 9841 9885
+ 9844 9888
= 9892 9874
= 9888 1
+ 8518 9832
+ 8496 1
+ 1 8496
= 9896 9897
spec 15 8518 1209
spec 9898 9832 9899
* 8518 4026
+ 8803 9901
* 8496 51
* 8496 8494
+ 9903 9904
= 9905 1
+ 8518 9901
+ 8496 9904
= 9908 9896
= 9904 1
* 1 9830
* 5 9911
* 5 8498
* 17 9913
= 9914 1
* 64 9830
spec 8812 9830 8813
* 59 9830
* 69 8498
* 1 8498
= 9919 9920
= 70 4026
spec 66 5 1209
spec 9922 1 9923
refl 9918
law 9925
subst 9921 59 64 9924 9926
= 1 9919
* 148 1
* 112 59
= 9929 9930
all 9931
spec 86 5 1209
spec 9932 1 9933
spec 84 9830 9934
subst 9928 9918 9912 9935 9926
subst 9915 9918 9916 9927 9936
subst 9915 9916 9832 9917 9937
* 17 4026
* 5 9939
* 112 8494
* 17 9941
= 9942 70
= 9941 1
* 4026 17
* 8494 1
* 5 326
= 9946 9947
spec 85 17 2627
spec 9948 17 9949
* 70 17
* 148 112
= 9952 1023
= 326 1023
spec 66 17 1209
spec 9954 1 9955
refl 9951
law 9957
subst 9953 70 4026 9956 9958
= 1 9952
spec 8742 1 8743
spec 9931 17 9961
subst 9960 9951 9939 9962 9958
subst 9944 9951 9945 9959 9963
subst 9944 9945 9911 9950 9964
refl 9940
law 9966
subst 9943 9939 9911 9965 9967
* 17 326
= 8830 9969
spec 9932 17 9933
spec 9970 4026 9971
subst 9910 9940 9912 9968 9972
subst 9910 9912 9832 9938 9973
refl 9907
law 9975
subst 9909 9901 9832 9974 9976
+ 1 9904
= 9905 9978
spec 53 8518 1209
refl 9902
law 9981
subst 9979 8803 8518 9980 9982
subst 9906 9907 9895 9977 9983
* 8496 216
+ 9903 8830
= 9985 9986
* 8520 8
* 8520 5
+ 9989 8739
= 9988 9990
all 9991
spec 74 8518 1209
spec 9992 51 9993
spec 9987 4026 9994
subst 9894 9902 9895 9984 9995
subst 9894 9895 9847 9900 9996
refl 9891
law 9998
subst 9893 9885 9847 9997 9999
+ 1 9888
= 9889 10001
= 9887 1
* 51 51
* 51 4026
+ 10004 10005
* 51 8494
+ 10004 10007
= 10008 1
+ 51 10005
+ 51 10007
= 10011 216
spec 56 4026 1209
refl 10010
law 10014
subst 10012 10005 4026 10013 10015
+ 1 10007
= 10008 10017
spec 56 51 1209
refl 10006
law 10020
subst 10018 10004 51 10019 10021
subst 10009 10010 9841 10016 10022
* 51 216
+ 10004 55
= 10024 10025
spec 9298 51 9299
spec 10026 4026 10027
subst 10003 10006 9841 10023 10028
refl 9886
law 10030
subst 10002 9884 9841 10029 10031
subst 9890 9891 9848 10000 10032
* 9843 1
+ 55 8830
= 10034 10035
spec 8043 8518 8044
spec 10036 9841 10037
subst 9846 9886 9848 10033 10038
subst 9846 9848 9835 9883 10039
* 9840 467
* 9843 9824
= 10042 10034
= 9824 1
+ 4026 51
+ 1 8494
= 9860 10046
spec 15 4026 1209
spec 10047 51 10048
s 4026
+ 8494 51
= 1 10051
= 10051 1
+ 4026 0
s 10054
+ 8494 0
s 10056
= 10057 193
add0 4026
law 10059
refl 10055
law 10061
subst 10058 10054 4026 10060 10062
addS 4026 0
law 10064
subst 10053 10055 10050 10063 10065
refl 10045
law 10067
subst 10052 10045 10050 10066 10068
= 9824 193
refl 467
law 10071
subst 10070 70 4026 9956 10072
subst 10044 10050 10045 10069 10073
subst 10044 10045 9841 10049 10074
refl 10041
law 10076
subst 10043 467 9841 10075 10077
* 1 9824
= 9837 10079
= 9836 1
+ 8518 51
spec 9898 51 9899
s 8518
+ 8496 51
= 1 10085
= 10085 1
+ 8518 0
s 10088
+ 8496 0
s 10090
= 10091 193
add0 8518
law 10093
refl 10089
law 10095
subst 10092 10088 8518 10094 10096
addS 8518 0
law 10098
subst 10087 10089 10084 10097 10099
refl 10082
law 10101
subst 10086 10082 10084 10100 10102
= 9836 193
spec 9954 5 9955
refl 472
law 10106
subst 10104 69 8518 10105 10107
subst 10081 10084 10082 10103 10108
subst 10081 10082 9840 10083 10109
refl 473
law 10111
subst 10080 472 9840 10110 10112
subst 9839 10041 9842 10078 10113
subst 9839 9842 9835 10040 10114
subst 9838 473 9835 10115 10112
+ 9834 51
+ 8494 8496
+ 9849 10118
+ 10119 51
= 10120 1
+ 51 9833
+ 9832 10122
+ 9849 216
+ 51 9858
= 10124 10125
* 17 8523
+ 10127 8
+ 10127 1
+ 5 10129
= 10128 10130
all 10131
spec 34 9832 1209
spec 10132 51 10133
spec 10126 9833 10134
+ 9833 51
+ 9832 10136
+ 10118 51
+ 9849 10138
= 10139 9858
= 10138 1
+ 4026 9840
+ 8494 216
= 10143 9875
spec 9867 51 9868
spec 10144 8518 10145
+ 4026 10082
+ 8494 10085
= 10148 9860
refl 10147
law 10150
subst 10149 10082 9840 10083 10151
+ 10118 1
+ 8494 9896
= 10153 10154
+ 4195 5
+ 10156 1
= 10157 9863
all 10158
spec 23 4026 1209
spec 10159 8518 10160
spec 10155 51 10161
subst 10141 10147 10142 10152 10162
subst 10141 10142 10122 10146 10163
refl 10137
law 10165
subst 10140 10136 10122 10164 10166
+ 10119 1
+ 9849 10153
= 10168 10169
+ 10127 5
+ 10171 1
= 10172 10128
all 10173
spec 23 9832 1209
spec 10174 9833 10175
spec 10170 51 10176
subst 10121 10137 10123 10167 10177
subst 10121 10123 9835 10135 10178
s 9834
= 1 10120
+ 9834 0
s 10182
+ 10119 0
s 10184
= 10185 193
add0 9834
law 10187
refl 10183
law 10189
subst 10186 10182 9834 10188 10190
addS 9834 0
law 10192
subst 10121 10183 10180 10191 10193
refl 10117
law 10195
subst 10181 10117 10180 10194 10196
= 9828 193
= 9827 1
* 1 8518
+ 10200 5
+ 1 10201
* 17 10202
* 5 8496
+ 10204 17
+ 5 10205
* 112 10206
= 10207 1
* 17 10201
+ 70 10209
* 112 10205
+ 148 10211
= 10212 1
+ 4026 10209
+ 8494 10211
= 10215 9860
= 10211 1
* 17 10200
+ 10218 69
* 112 10204
+ 10220 414
= 10221 1
+ 9832 69
+ 9849 414
= 10224 9858
refl 10223
law 10226
subst 10225 69 8518 10105 10227
+ 1 414
= 10221 10229
= 10220 1
* 17 8518
* 1 10232
* 5 9192
= 10234 59
= 9192 1
* 8518 17
spec 9970 17 9971
* 69 17
= 9198 1023
refl 10239
law 10241
subst 10240 69 8518 10105 10242
= 1 9198
* 414 1
* 112 70
= 10245 10246
spec 8742 5 8743
spec 10247 17 10248
subst 10244 10239 10232 10249 10242
subst 10236 10239 10237 10243 10250
subst 10236 10237 9831 10238 10251
refl 10233
law 10253
subst 10235 10232 9831 10252 10254
* 4026 8518
spec 9948 8518 9949
* 70 8518
* 148 8496
= 10259 8497
refl 10258
law 10261
subst 10260 70 4026 9956 10262
= 1 10259
spec 9931 8518 9961
subst 10264 10258 10218 10265 10262
subst 10231 10258 10256 10263 10266
subst 10231 10256 10233 10257 10267
subst 10231 10233 9832 10255 10268
refl 10219
law 10270
subst 10230 10218 9832 10269 10271
subst 10222 10223 9847 10228 10272
+ 10204 1
* 112 10274
+ 10220 326
= 10275 10276
spec 8712 10200 8713
spec 10277 5 10278
subst 10217 10219 9847 10273 10279
refl 10214
law 10281
subst 10216 10209 9847 10280 10282
+ 1 10211
= 10212 10284
refl 10210
law 10286
subst 10285 70 4026 9956 10287
subst 10213 10214 9853 10283 10288
spec 8712 1 8713
spec 7891 10201 10290
subst 10208 10210 9853 10289 10291
subst 10208 9853 9834 9870 10292
= 9827 326
= 9826 1
+ 10201 1
+ 10205 5
= 10297 1
+ 10200 13
+ 10204 8
+ 5 10274
= 10300 10301
* 17 8520
+ 10303 8
+ 10303 1
+ 5 10305
= 10304 10306
all 10307
spec 34 10200 1209
spec 10308 1 10309
spec 10302 5 10310
+ 10200 8
+ 10204 18
= 10313 10274
refl 10312
law 10315
subst 10314 8 13 8081 10316
+ 10205 1
+ 10204 25
= 10318 10319
+ 10303 5
+ 10321 1
= 10322 10304
all 10323
spec 23 10200 1209
spec 10324 5 10325
spec 10320 1 10326
subst 10298 10312 10299 10317 10327
subst 10298 10299 10202 10311 10328
= 9826 13
= 9825 1
* 5 9841
* 17 9844
= 10333 1
+ 5 10200
spec 7196 10200 7197
* 5 4026
+ 7875 10337
* 17 8494
+ 7878 10339
= 10340 1
+ 5 10337
+ 17 10339
= 10343 25
= 10339 1
* 64 17
spec 8812 17 8813
* 59 17
* 69 112
= 10349 1023
refl 10348
law 10351
subst 10350 59 64 9924 10352
= 1 10349
spec 84 17 9934
subst 10354 10348 10337 10355 10352
subst 10345 10348 10346 10353 10356
subst 10345 10346 10200 10347 10357
refl 10342
law 10359
subst 10344 10337 10200 10358 10360
+ 1 10339
= 10340 10362
refl 10338
law 10364
subst 10363 7875 5 2423 10365
subst 10341 10342 10335 10361 10366
spec 7907 4026 7908
subst 10334 10338 10335 10367 10368
subst 10334 10335 10201 10336 10369
= 9825 70
refl 468
law 10372
subst 10371 467 9841 10075 10373
subst 10331 10332 10201 10370 10374
refl 469
law 10376
subst 10330 468 10201 10375 10377
subst 10295 10296 10202 10329 10378
refl 470
law 10380
subst 10294 469 10202 10379 10381
subst 10199 10203 9834 10293 10382
refl 471
law 10384
subst 10198 470 9834 10383 10385
subst 9829 10180 10117 10197 10386
subst 9829 10117 9835 10179 10387
subst 9829 9835 473 10116 10388
gen 10389
gen 10390
gen 10391
mp 477 9823 10392
intro 10393
* 4446 5
* 5077 1
s 10396
= 10395 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
= 58 272
imp 10405 89
all 10406
spec 5891 193 1209
spec 312 1 1209
mp 312 10408 10409
= 113 127
imp 10411 89
all 10412
imp 10413 89
imp 700 186
imp 5742 10415
spec 9475 17 9476
spec 10416 112 10417
+ 193 5
= 10419 17
spec 486 5 1209
+ 6 17
= 10422 1
+ 51 13
+ 168 5
= 1 10425
= 10425 1
+ 2696 5
= 10428 1
+ 51 18
= 10430 216
refl 9329
law 10432
subst 10431 8 13 8081 10433
+ 2696 1
+ 51 25
= 10435 10436
spec 9879 5 9880
spec 10437 1 10438
subst 10429 9329 10424 10434 10439
= 10425 13
= 168 1
+ 5 51
spec 7196 51 7197
= 1 2724
= 2724 1
+ 5 0
s 10447
= 2732 193
add0 5
law 10450
refl 10448
law 10452
subst 10449 10447 5 10451 10453
addS 5 0
law 10455
subst 10446 10448 6 10454 10456
refl 10443
law 10458
subst 10445 10443 6 10457 10459
subst 10442 10443 8039 10444 10460
refl 7
law 10462
subst 10441 6 8039 10461 10463
subst 10427 9877 10424 10440 10464
subst 10426 7 10424 10465 10463
+ 216 5
spec 9879 1 9880
spec 9878 5 10468
= 10422 42
= 6 1
+ 1 51
spec 15 1 1209
spec 14 51 10473
= 1 10443
= 10443 1
+ 1 0
s 10477
= 10448 193
add0 1
law 10480
refl 10478
law 10482
subst 10479 10477 1 10481 10483
addS 1 0
law 10485
subst 10476 10478 193 10484 10486
refl 10472
law 10488
subst 10475 10472 193 10487 10489
subst 10471 10472 216 10474 10490
refl 10419
law 10492
subst 10470 193 216 10491 10493
subst 10423 10467 10424 10469 10494
subst 10423 10424 7 10466 10495
subst 10423 7 17 1209 10496
mp 10420 10421 10497
intro 10498
mp 488 10418 10499
mp 10414 10500 1209
mp 7218 10410 10501
* 6045 5
s 9746
= 10503 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
* 4446 1
* 4445 4445
* 4445 10513
s 10514
= 10512 10515
imp 10516 89
all 10517
= 216 4445
imp 10519 89
all 10520
imp 10521 89
spec 412 445 1209
= 216 633
imp 10524 89
all 10525
imp 10526 89
imp 220 10527
imp 7396 10528
spec 324 168 1209
spec 10529 272 10530
mp 7392 10531 7427
mp 5938 10532 1209
mp 10522 10523 10533
* 628 755
s 10535
* 10536 5
s 9731
= 10537 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
* 626 17
* 626 6044
* 10546 10547
+ 10548 5
* 6045 10549
= 10550 10504
imp 10551 89
all 10552
imp 10553 89
* 364 4445
* 1961 10555
+ 10556 1
spec 10543 10557 1209
* 4446 10557
* 5077 10556
s 10560
= 10559 10561
spec 10552 10556 1209
= 10550 1
* 4446 10556
+ 10565 10512
* 6045 10548
+ 10567 10503
= 10568 1
+ 10565 10515
* 6044 6044
* 6044 10571
s 10572
+ 10567 10573
= 10574 1
* 578 10556
s 10576
+ 10565 10577
* 5015 10548
s 10579
+ 10567 10580
= 10581 1
+ 4446 578
* 10583 10556
s 10584
+ 6045 5015
* 10586 10548
s 10587
* 1 10548
s 10589
= 10588 10590
= 1 5106
= 5106 1
+ 364 168
* 10594 577
s 10595
+ 626 364
* 10597 584
s 10598
= 10599 1
+ 4445 578
s 10601
= 1 10586
+ 6045 1
+ 6044 1
s 10605
= 10604 10606
spec 11 4445 1209
spec 10607 578 10608
refl 10583
law 10610
subst 10603 10583 10602 10609 10611
= 10599 193
* 10597 1
+ 636 369
= 10614 10615
+ 628 5
* 10617 1
+ 6646 59
= 10618 10619
all 10620
spec 80 364 1209
spec 10621 168 10622
spec 10616 577 10623
refl 10596
law 10625
subst 10613 10595 10601 10624 10626
subst 10600 10602 10583 10612 10627
s 2519
= 5106 10629
+ 364 17
s 10631
= 1 10597
addS 364 17
law 10634
refl 10594
law 10636
subst 10633 10594 10632 10635 10637
= 628 193
+ 626 112
= 1 10640
refl 10631
law 10642
subst 10641 10631 127 1209 10643
refl 626
law 10645
subst 10639 127 10631 10644 10646
subst 8050 10632 10594 10638 10647
refl 5077
law 10649
subst 10630 626 10594 10648 10650
subst 10593 10596 10583 10628 10651
subst 10592 5077 10583 10652 10650
refl 10585
law 10654
subst 10591 10583 5077 10653 10655
+ 10565 10576
s 10657
+ 10567 10579
s 10659
= 10660 193
= 1 10587
* 10586 1
* 6045 1
* 5015 1
+ 10664 10665
= 10663 10666
+ 10536 5
* 10668 1
* 10536 1
+ 10670 59
= 10669 10671
all 10672
spec 80 4446 1209
spec 10673 578 10674
spec 10667 10556 10675
refl 10584
law 10677
subst 10662 10584 10657 10676 10678
refl 10658
law 10680
subst 10661 10657 10584 10679 10681
addS 10565 10576
law 10683
subst 10582 10658 10585 10682 10684
subst 10582 10585 10561 10656 10685
+ 10567 193
= 10574 10687
= 1 10579
= 10579 1
* 168 1961
* 577 10555
* 10691 10692
* 584 10547
* 1 10694
= 10695 10572
* 364 10546
= 1 10697
= 10697 1
* 168 5
* 364 10700
* 364 17
* 626 10702
= 10703 636
refl 10701
law 10705
subst 10704 10700 577 1209 10706
+ 10204 8494
+ 8518 10708
+ 5 10709
= 1 10703
= 10703 1
+ 5 8518
* 2698 10713
* 2754 8501
= 10715 1
+ 10713 10708
+ 8501 1
+ 17 9896
= 10718 10719
spec 7781 8518 7782
spec 10720 10708 10721
* 51 10713
* 112 10713
+ 10723 10724
* 51 8501
* 127 8501
+ 10726 10727
= 10728 1
+ 10713 10724
+ 8501 10727
= 10731 10718
= 10727 1
+ 8494 10204
+ 1 4195
= 9864 10735
spec 15 8494 1209
spec 10736 10204 10737
* 112 8518
+ 148 10739
* 127 8496
+ 146 10741
= 10742 1
+ 8494 10739
+ 4195 10741
= 10745 9864
= 10741 1
* 5 414
* 17 2330
= 10749 70
refl 10748
law 10751
subst 10750 414 8496 8899 10752
* 8494 17
* 4195 1
* 17 1761
= 10755 10756
spec 9932 112 9933
spec 10757 17 10758
* 148 17
* 146 112
= 10761 1023
refl 10760
law 10763
subst 10762 148 8494 9227 10764
= 1 10761
* 146 1
* 127 70
= 10767 10768
spec 2645 5 2646
spec 10769 17 10770
subst 10766 10760 10739 10771 10764
subst 10747 10760 10754 10765 10772
subst 10747 10754 10748 10759 10773
subst 10747 10748 10204 10753 10774
refl 10744
law 10776
subst 10746 10739 10204 10775 10777
+ 1 10741
= 10742 10779
refl 10740
law 10781
subst 10780 148 8494 9227 10782
subst 10743 10744 10734 10778 10783
* 127 25
+ 146 1761
= 10785 10786
* 272 8
+ 2641 1766
= 10788 10789
all 10790
spec 74 112 1209
spec 10791 5 10792
spec 10787 8518 10793
subst 10733 10740 10734 10784 10794
subst 10733 10734 10708 10738 10795
refl 10730
law 10797
subst 10732 10724 10708 10796 10798
+ 1 10727
= 10728 10800
= 10726 1
* 51 8518
+ 238 10803
+ 3494 9273
= 10805 1
+ 5 10803
+ 17 9273
= 10808 25
spec 56 8518 1209
refl 10807
law 10811
subst 10809 10803 8518 10810 10812
+ 1 9273
= 10805 10814
refl 10804
law 10816
subst 10815 238 5 9287 10817
subst 10806 10807 10713 10813 10818
spec 9294 8518 9300
subst 10802 10804 10713 10819 10820
refl 10725
law 10822
subst 10801 10723 10713 10821 10823
subst 10729 10730 10717 10799 10824
spec 9394 10713 9395
subst 10716 10725 10717 10825 10826
subst 10716 10717 10710 10722 10827
* 2698 10700
* 2754 10702
= 10830 9392
= 10702 1
* 2696 5
* 2698 17
= 10834 1
+ 238 69
+ 3494 414
= 10837 1
+ 5 69
+ 17 414
= 10840 25
refl 10839
law 10842
subst 10841 69 8518 10105 10843
= 10837 10229
refl 10836
law 10846
subst 10845 238 5 9287 10847
subst 10838 10839 10713 10844 10848
= 9374 9377
spec 8043 17 8044
spec 10850 5 10851
subst 10835 10836 10713 10849 10852
= 10702 4026
refl 10700
law 10855
subst 10854 168 2696 2744 10856
subst 10832 10833 10713 10853 10857
refl 10829
law 10859
subst 10831 10700 10713 10858 10860
* 1 10702
= 10703 10862
subst 10863 364 2698 8873 10706
subst 10712 10829 10714 10861 10864
subst 10712 10714 10710 10828 10865
subst 10711 10701 10710 10866 10706
+ 5 8494
* 2696 10868
+ 17 4195
* 2698 10870
= 10871 1
+ 8518 10204
+ 10868 10873
+ 8496 10303
+ 10870 10875
= 10876 1
+ 8494 10873
+ 5 10878
+ 4195 10875
+ 17 10880
= 10881 25
= 10880 1
+ 8518 10734
+ 4195 10303
+ 8496 10885
= 10886 9896
refl 10884
law 10888
subst 10887 10734 10708 10738 10889
+ 4195 9896
+ 8496 9864
= 10891 10892
+ 862 8
+ 862 1
+ 5 10895
= 10894 10896
all 10897
spec 34 8494 1209
spec 10898 8518 10899
spec 10893 10204 10900
subst 10883 10884 10709 10890 10901
refl 10879
law 10903
subst 10882 10878 10709 10902 10904
+ 10870 1
+ 17 9864
= 10906 10907
spec 7781 8494 7782
spec 10908 10873 10909
subst 10877 10879 10710 10905 10910
* 51 10868
* 17 10868
+ 10912 10913
* 51 10870
* 112 10870
+ 10915 10916
= 10917 1
+ 10868 10913
+ 10870 10916
= 10920 10906
= 10916 1
+ 69 10339
* 112 4195
+ 414 10924
= 10925 1
+ 8518 10339
+ 8496 10924
= 10928 9896
= 10924 1
* 8518 112
spec 9970 112 9971
* 414 127
= 10933 1650
refl 10349
law 10935
subst 10934 69 8518 10105 10936
= 1 10933
spec 10247 112 10248
subst 10938 10349 10339 10939 10936
subst 10930 10349 10931 10937 10940
subst 10930 10931 10204 10932 10941
refl 10927
law 10943
subst 10929 10339 10204 10942 10944
+ 1 10924
= 10925 10946
refl 10923
law 10948
subst 10947 69 8518 10105 10949
subst 10926 10927 10873 10945 10950
* 112 25
+ 414 326
= 10952 10953
spec 8712 5 8713
spec 10954 8494 10955
subst 10922 10923 10873 10951 10956
refl 10919
law 10958
subst 10921 10913 10873 10957 10959
+ 1 10916
= 10917 10961
= 10915 1
+ 238 10007
* 51 4195
+ 3494 10965
= 10966 1
+ 5 10007
+ 17 10965
= 10969 25
spec 56 8494 1209
refl 10968
law 10972
subst 10970 10007 8494 10971 10973
+ 1 10965
= 10966 10975
refl 10964
law 10977
subst 10976 238 5 9287 10978
subst 10967 10968 10868 10974 10979
spec 9294 8494 9300
subst 10963 10964 10868 10980 10981
refl 10914
law 10983
subst 10962 10912 10868 10982 10984
subst 10918 10919 10874 10960 10985
spec 10850 10868 10851
subst 10872 10914 10874 10986 10987
subst 10872 10874 10710 10911 10988
* 2696 1961
* 2698 10546
= 10991 9374
= 10546 1
* 2698 5
* 2754 17
= 10995 1
+ 238 148
+ 3494 146
= 10998 1
+ 5 148
+ 17 146
= 11001 25
refl 11000
law 11003
subst 11002 148 8494 9227 11004
+ 1 146
= 10998 11006
refl 10997
law 11008
subst 11007 238 5 9287 11009
subst 10999 11000 10868 11005 11010
spec 9394 5 9395
subst 10996 10997 10868 11011 11012
= 10546 4026
refl 1961
law 11015
subst 11014 364 2698 8873 11016
subst 10993 10994 10868 11013 11017
refl 10990
law 11019
subst 10992 1961 10868 11018 11020
* 1 10546
= 10697 11022
refl 10691
law 11024
subst 11023 168 2696 2744 11025
subst 10699 10990 10869 11021 11026
subst 10699 10869 10710 10989 11027
subst 10699 10710 10701 10867 11028
subst 10699 10701 4445 10707 11029
subst 10698 10691 4445 11030 11025
* 6044 1
= 11032 10572
= 1 10694
= 10694 1
* 577 364
* 11036 4445
* 584 626
* 11038 6044
* 1 6044
= 11039 11040
* 584 1
= 11042 2519
spec 66 577 1209
spec 11043 364 11044
refl 11037
law 11046
subst 11041 11036 4445 11045 11047
= 1 11039
* 11038 1
* 584 636
= 11050 11051
* 755 5
* 11053 1
* 755 59
= 11054 11055
all 11056
spec 86 577 1209
spec 11057 364 11058
spec 11052 4445 11059
subst 11049 11037 10692 11060 11047
subst 11035 11037 10513 11048 11061
refl 10692
law 11063
subst 11034 10692 10513 11062 11064
refl 10514
law 11066
subst 11033 10513 10692 11065 11067
subst 10696 4445 10691 11031 11068
* 10546 1
* 5015 11070
* 10697 11042
= 11071 11072
* 5061 59
* 755 1
* 633 11075
= 11074 11076
all 11077
* 3408 59
* 996 70
= 11079 11080
all 11081
all 11082
spec 420 168 1209
spec 11083 577 11084
spec 11078 1961 11085
spec 11073 10555 11086
subst 10690 10693 10514 11069 11087
refl 10576
law 11089
subst 10689 10576 10514 11088 11090
refl 10570
law 11092
subst 10688 10514 10576 11091 11093
subst 10575 10578 10561 10686 11094
+ 10567 1
= 10568 11096
refl 10566
law 11098
subst 11097 10512 10515 1209 11099
subst 10569 10570 10561 11095 11100
+ 10548 1
* 6045 11102
+ 10567 10664
= 11103 11104
* 10536 8
+ 10537 10670
= 11106 11107
all 11108
spec 74 4446 1209
spec 11109 10556 11110
spec 11105 1 11111
subst 10564 10566 10561 11101 11112
mp 10562 10563 11113
intro 11114
mp 10554 10558 11115
intro 11116
mp 10545 1209 11117
intro 11118
gen 11119
mp 10518 10534 11120
intro 11121
dne 11122
mp 10511 1209 11123
intro 11124
gen 11125
mp 10407 10502 11126
intro 11127
dne 11128
mp 10404 1209 11129
intro 11130
gen 11131
mp 443 1209 11132
intro 11133
dne 11134
intro 11135
intro 11136
intro 11137
intro 11138
gen 11139
gen 11140
gen 11141
gen 11142
mp 466 10394 11143
intro 11144
* 2330 69
= 11146 1
* 112 83
* 112 69
* 127 11149
= 11150 1
* 112 8811
* 146 148
= 1 11153
spec 10769 70 10770
refl 416
law 11156
subst 11154 416 11152 11155 11157
= 11150 1761
= 11149 1
* 17 148
= 1 11161
= 11161 1
= 11161 70
refl 8811
law 11165
subst 11164 70 4026 9956 11166
subst 11163 10337 10200 10358 11167
subst 11162 8811 10200 11168 11166
* 17 64
= 10739 1
* 1 69
= 10748 59
refl 11172
law 11174
subst 11173 69 8518 10105 11175
* 4026 5
spec 9948 5 9949
* 70 5
= 10760 4026
refl 11179
law 11181
subst 11180 70 4026 9956 11182
= 1 10760
spec 9931 5 9961
subst 11184 11179 11170 11185 11182
subst 11171 11179 11177 11183 11186
subst 11171 11177 11172 11178 11187
subst 11171 11172 10200 11176 11188
= 11149 326
refl 83
law 11191
subst 11190 59 64 9924 11192
subst 11160 11170 10200 11189 11193
subst 11160 10200 8811 11169 11194
refl 11148
law 11196
subst 11159 83 8811 11195 11197
subst 11151 11152 416 11158 11198
spec 9207 59 9208
subst 11147 11148 416 11199 11200
gen 11201
gen 11202
gen 11203
gen 11204
mp 421 11145 11205
intro 11206
spec 403 1 1209
mp 220 11208 1209
* 168 1
* 17 9830
s 11211
= 11210 11212
imp 11213 89
all 11214
imp 11215 89
s 59
* 6 11217
= 11218 407
spec 11214 11217 1209
s 64
* 193 11221
* 1 1
* 1 11223
s 11224
= 11222 11225
subst 1701 5 193 1209 1709
* 6 5
s 11228
* 4692 11229
= 11230 1
+ 11223 11224
+ 11223 11232
+ 11223 11233
+ 1 11234
+ 1 11235
+ 1 11236
+ 51 11237
+ 51 11238
* 193 193
* 193 11240
s 11241
* 6 6
* 6 11243
s 11244
= 1 11245
= 11245 1
+ 11238 51
+ 405 406
+ 405 11249
+ 405 11250
+ 5 11251
+ 5 11252
+ 5 11253
+ 51 11254
+ 11255 51
= 11256 1
+ 11237 51
+ 51 11258
+ 11254 51
+ 51 11260
= 11261 216
= 11260 1
+ 51 11236
+ 1 11264
spec 9330 11236 9332
+ 11236 51
+ 1 11267
+ 11253 51
+ 5 11269
= 11270 8
= 11269 1
+ 51 11235
+ 1 11273
spec 9330 11235 9332
+ 11235 51
+ 1 11276
+ 11252 51
+ 5 11278
= 11279 8
= 11278 1
+ 51 11234
+ 1 11282
spec 9330 11234 9332
+ 11234 51
+ 1 11285
+ 11251 51
+ 5 11287
= 11288 8
= 11287 1
+ 51 11233
+ 11223 11291
+ 405 216
+ 405 1
+ 51 11294
= 11293 11295
+ 9830 8
+ 9830 1
+ 5 11298
= 11297 11299
all 11300
spec 34 11223 1209
spec 11301 51 11302
spec 11296 11233 11303
+ 11233 51
+ 11223 11305
+ 11250 51
+ 405 11307
= 11308 11294
= 11307 1
+ 51 11232
+ 11223 11311
spec 11296 11232 11303
+ 11232 51
+ 11223 11314
+ 11249 51
+ 405 11316
= 11317 11294
= 11316 1
+ 51 11224
+ 11223 11320
spec 11296 11224 11303
+ 11224 51
+ 11223 11323
+ 406 51
+ 405 11325
= 11326 11294
+ 406 1
+ 1 406
= 11328 11329
spec 15 11224 1209
spec 11330 51 11331
refl 11324
law 11333
subst 11327 11323 11320 11332 11334
+ 11249 1
+ 405 11328
= 11336 11337
+ 9830 5
+ 11339 1
= 11340 11297
all 11341
spec 23 11223 1209
spec 11342 11224 11343
spec 11338 51 11344
subst 11319 11324 11321 11335 11345
subst 11319 11321 11311 11322 11346
refl 11315
law 11348
subst 11318 11314 11311 11347 11349
+ 11250 1
+ 405 11336
= 11351 11352
spec 11342 11232 11343
spec 11353 51 11354
subst 11310 11315 11312 11350 11355
subst 11310 11312 11291 11313 11356
refl 11306
law 11358
subst 11309 11305 11291 11357 11359
+ 11251 1
+ 405 11351
= 11361 11362
spec 11342 11233 11343
spec 11363 51 11364
subst 11290 11306 11292 11360 11365
subst 11290 11292 11282 11304 11366
refl 11286
law 11368
subst 11289 11285 11282 11367 11369
+ 11252 1
+ 5 11361
= 11371 11372
spec 22 11234 7824
spec 11373 51 11374
subst 11281 11286 11283 11370 11375
subst 11281 11283 11273 11284 11376
refl 11277
law 11378
subst 11280 11276 11273 11377 11379
+ 11253 1
+ 5 11371
= 11381 11382
spec 22 11235 7824
spec 11383 51 11384
subst 11272 11277 11274 11380 11385
subst 11272 11274 11264 11275 11386
refl 11268
law 11388
subst 11271 11267 11264 11387 11389
+ 11254 1
+ 5 11381
= 11391 11392
spec 22 11236 7824
spec 11393 51 11394
subst 11263 11268 11265 11390 11395
subst 11263 11265 11238 11266 11396
refl 11259
law 11398
subst 11262 11258 11238 11397 11399
+ 11255 1
+ 51 11391
= 11401 11402
spec 9879 11237 9880
spec 11403 51 11404
subst 11257 11259 11239 11400 11405
s 11238
= 1 11256
+ 11238 0
s 11409
+ 11255 0
s 11411
= 11412 193
add0 11238
law 11414
refl 11410
law 11416
subst 11413 11409 11238 11415 11417
addS 11238 0
law 11419
subst 11257 11410 11407 11418 11420
refl 11248
law 11422
subst 11408 11248 11407 11421 11423
= 11245 193
= 11244 1
+ 1 11223
+ 1 11427
+ 51 11428
* 216 11429
+ 5 405
+ 5 11431
+ 51 11432
* 8039 11433
= 11434 1
+ 1 11233
+ 11429 11436
+ 5 11250
+ 11433 11438
= 11439 1
+ 11428 11436
+ 51 11441
+ 11432 11438
+ 51 11443
= 11444 216
= 11443 1
+ 11427 11436
+ 1 11447
+ 11431 11438
+ 5 11449
= 11450 8
= 11449 1
+ 11223 11436
+ 1 11453
+ 405 11438
+ 5 11455
= 11456 8
+ 405 8
+ 5 11294
= 11458 11459
spec 11301 1 11302
spec 11460 11233 11461
refl 11454
law 11463
subst 11457 11453 11235 11462 11464
+ 11431 1
= 11466 11459
spec 22 11223 7824
spec 11467 11436 11468
subst 11452 11454 11236 11465 11469
refl 11448
law 11471
subst 11451 11447 11236 11470 11472
+ 11432 1
+ 5 11466
= 11474 11475
spec 22 11427 7824
spec 11476 11436 11477
subst 11446 11448 11237 11473 11478
refl 11442
law 11480
subst 11445 11441 11237 11479 11481
+ 11433 1
+ 51 11474
= 11483 11484
spec 9879 11428 9880
spec 11485 11436 11486
subst 11440 11442 11238 11482 11487
* 51 11429
* 1 11429
+ 11489 11490
* 51 11433
* 5 11433
+ 11492 11493
= 11494 1
+ 11429 11490
+ 11433 11493
= 11497 11483
= 11493 1
* 1 11428
+ 52 11500
* 5 11432
+ 7875 11502
= 11503 1
+ 1 11500
+ 5 11502
= 11506 8
= 11502 1
* 1 11427
+ 11223 11509
* 5 11431
+ 405 11511
= 11512 11294
* 5 8
+ 405 59
= 11514 11515
spec 73 1 7928
spec 11516 11223 11517
refl 11510
law 11519
subst 11513 11509 11232 11518 11520
spec 11516 11427 11517
subst 11508 11510 11233 11521 11522
refl 11505
law 11524
subst 11507 11500 11233 11523 11525
+ 1 11502
= 11503 11527
refl 11501
law 11529
subst 11528 52 1 7936 11530
subst 11504 11505 11436 11526 11531
spec 7943 11428 7944
subst 11499 11501 11436 11532 11533
refl 11496
law 11535
subst 11498 11490 11436 11534 11536
+ 1 11493
= 11494 11538
= 11492 1
* 51 11428
+ 10004 11541
* 51 11432
+ 10004 11543
= 11544 1
+ 51 11541
+ 51 11543
= 11547 216
= 11543 1
* 51 11427
+ 55 11550
* 51 11431
+ 238 11552
= 11553 1
+ 1 11550
+ 5 11552
= 11556 8
= 11552 1
* 51 11223
+ 55 11559
* 51 405
+ 238 11561
= 11562 1
+ 1 11559
+ 5 11561
= 11565 8
spec 56 11223 1209
refl 11564
law 11568
subst 11566 11559 11223 11567 11569
+ 1 11561
= 11562 11571
refl 11560
law 11573
subst 11572 55 1 8425 11574
subst 11563 11564 11427 11570 11575
spec 9298 1 9299
spec 9297 11223 11577
subst 11558 11560 11427 11576 11578
refl 11555
law 11580
subst 11557 11550 11427 11579 11581
+ 1 11552
= 11553 11583
refl 11551
law 11585
subst 11584 55 1 8425 11586
subst 11554 11555 11428 11582 11587
spec 9297 11427 11577
subst 11549 11551 11428 11588 11589
refl 11546
law 11591
subst 11548 11541 11428 11590 11592
+ 1 11543
= 11544 11594
refl 11542
law 11596
subst 11595 10004 51 10019 11597
subst 11545 11546 11429 11593 11598
spec 10026 11428 10027
subst 11540 11542 11429 11599 11600
refl 11491
law 11602
subst 11539 11489 11429 11601 11603
subst 11495 11496 11437 11537 11604
spec 8043 1 8044
spec 8042 11429 11606
subst 11435 11491 11437 11605 11607
subst 11435 11437 11238 11488 11608
* 216 11240
* 8039 11243
= 11611 8040
= 11243 1
* 216 216
* 8039 8039
= 11615 1
+ 216 11427
spec 9878 11427 10468
* 1 216
+ 10024 11619
* 51 8039
* 5 8039
+ 11621 11622
= 11623 1
+ 216 11619
+ 8039 11622
= 11626 9877
= 11622 1
+ 52 11223
+ 7875 405
+ 1 405
= 11630 11631
refl 11629
law 11633
subst 11632 52 1 7936 11634
spec 7943 1 7944
subst 11628 11629 11427 11635 11636
refl 11625
law 11638
subst 11627 11619 11427 11637 11639
+ 1 11622
= 11623 11641
= 11621 1
+ 10004 238
= 11644 1
+ 51 55
+ 51 238
= 11647 216
refl 11646
law 11649
subst 11648 55 1 8425 11650
+ 1 238
= 11644 11652
refl 10025
law 11654
subst 11653 10004 51 10019 11655
subst 11645 11646 216 11651 11656
spec 10026 1 10027
subst 11643 10025 216 11657 11658
refl 11620
law 11660
subst 11642 10024 216 11659 11661
subst 11624 11625 11617 11640 11662
spec 8042 216 11606
subst 11616 11620 11617 11663 11664
subst 11616 11617 11429 11618 11665
* 216 193
* 8039 6
= 11668 8040
refl 11667
law 11670
subst 11669 193 216 10491 11671
* 1 6
= 11243 11673
refl 11240
law 11675
subst 11674 193 216 10491 11676
subst 11613 11667 11614 11672 11677
subst 11613 11614 11429 11666 11678
refl 11610
law 11680
subst 11612 11240 11429 11679 11681
* 1 11243
= 11244 11683
refl 11241
law 11685
subst 11684 193 216 10491 11686
subst 11426 11610 11430 11682 11687
subst 11426 11430 11238 11609 11688
refl 11242
law 11690
subst 11425 11241 11238 11689 11691
subst 11247 11407 11248 11424 11692
subst 11247 11248 11239 11406 11693
subst 11246 11242 11239 11694 11691
+ 51 216
+ 51 11427
* 11696 11697
+ 51 8039
+ 51 11431
* 11699 11700
= 11701 1
+ 1 11436
+ 51 11703
+ 11697 11704
+ 5 11438
+ 51 11706
+ 11700 11707
= 11708 1
+ 11427 11704
+ 51 11710
+ 11431 11707
+ 51 11712
= 11713 216
= 11712 1
+ 11223 11704
+ 1 11716
+ 405 11707
+ 5 11718
= 11719 8
= 11718 1
+ 11223 11703
+ 51 11722
+ 405 11706
+ 51 11724
= 11725 216
= 11724 1
spec 11460 11436 11461
subst 11727 11454 11236 11465 11728
refl 11723
law 11730
subst 11726 11722 11236 11729 11731
spec 11296 11703 11303
subst 11721 11723 11264 11732 11733
refl 11717
law 11735
subst 11720 11716 11264 11734 11736
spec 11467 11704 11468
subst 11715 11717 11265 11737 11738
subst 11715 11265 11238 11266 11739
refl 11711
law 11741
subst 11714 11710 11238 11740 11742
+ 11700 1
+ 51 11466
= 11744 11745
spec 9879 11427 9880
spec 11746 11704 11747
subst 11709 11711 11239 11743 11748
* 51 11697
* 216 11697
+ 11750 11751
* 51 11700
* 8039 11700
+ 11753 11754
= 11755 1
+ 11697 11751
+ 11700 11754
= 11758 11744
= 11754 1
+ 1 11232
+ 11697 11761
+ 5 11249
+ 11700 11763
= 11764 1
+ 11427 11761
+ 51 11766
+ 11431 11763
+ 51 11768
= 11769 216
= 11768 1
+ 11223 11761
+ 1 11772
+ 405 11763
+ 5 11774
= 11775 8
spec 11460 11232 11461
refl 11773
law 11778
subst 11776 11772 11436 11777 11779
spec 11467 11761 11468
subst 11771 11773 11703 11780 11781
refl 11767
law 11783
subst 11770 11766 11703 11782 11784
spec 11746 11761 11747
subst 11765 11767 11704 11785 11786
* 1 11697
+ 11750 11788
* 5 11700
+ 11753 11790
= 11791 1
+ 11697 11788
+ 11700 11790
= 11794 11744
= 11790 1
+ 52 11509
+ 7875 11511
= 11798 1
+ 1 11509
+ 5 11511
= 11801 8
refl 11800
law 11803
subst 11802 11509 11232 11518 11804
+ 1 11511
= 11798 11806
refl 11797
law 11808
subst 11807 52 1 7936 11809
subst 11799 11800 11761 11805 11810
spec 7943 11427 7944
subst 11796 11797 11761 11811 11812
refl 11793
law 11814
subst 11795 11788 11761 11813 11815
+ 1 11790
= 11791 11817
= 11753 1
+ 10004 11550
+ 10004 11552
= 11821 1
+ 51 11550
+ 51 11552
= 11824 216
refl 11823
law 11826
subst 11825 11550 11427 11579 11827
= 11821 11583
refl 11820
law 11830
subst 11829 10004 51 10019 11831
subst 11822 11823 11697 11828 11832
spec 10026 11427 10027
subst 11819 11820 11697 11833 11834
refl 11789
law 11836
subst 11818 11750 11697 11835 11837
subst 11792 11793 11762 11816 11838
spec 8042 11697 11606
subst 11760 11789 11762 11839 11840
subst 11760 11762 11704 11787 11841
refl 11757
law 11843
subst 11759 11751 11704 11842 11844
+ 1 11754
= 11755 11846
refl 11752
law 11848
subst 11847 11750 11697 11835 11849
subst 11756 11757 11705 11845 11850
* 11699 1
+ 55 8040
= 11852 11853
spec 8043 216 8044
spec 11854 11697 11855
subst 11702 11752 11705 11851 11856
subst 11702 11705 11239 11749 11857
* 193 1
s 11859
* 11696 11860
* 11699 11229
= 11862 11852
= 11229 1
+ 11427 51
+ 11431 51
= 11866 1
+ 51 11223
+ 1 11868
spec 9330 11223 9332
+ 11223 51
+ 1 11871
+ 405 51
+ 5 11873
= 11874 8
= 11294 11631
spec 15 11223 1209
spec 11876 51 11877
refl 11872
law 11879
subst 11875 11871 11868 11878 11880
spec 11467 51 11468
subst 11867 11872 11869 11881 11882
subst 11867 11869 11697 11870 11883
s 11427
= 1 11866
+ 11427 0
s 11887
+ 11431 0
s 11889
= 11890 193
add0 11427
law 11892
refl 11888
law 11894
subst 11891 11887 11427 11893 11895
addS 11427 0
law 11897
subst 11867 11888 11885 11896 11898
refl 11865
law 11900
subst 11886 11865 11885 11899 11901
= 11229 193
= 11228 1
* 216 1
* 8039 5
= 11906 1
+ 55 11223
+ 238 405
= 11909 11631
refl 11908
law 11911
subst 11910 55 1 8425 11912
spec 8042 1 11606
subst 11907 11908 11427 11913 11914
= 11228 64
refl 11859
law 11917
subst 11916 193 216 10491 11918
subst 11904 11905 11427 11915 11919
refl 11860
law 11921
subst 11903 11859 11427 11920 11922
subst 11864 11885 11865 11902 11923
subst 11864 11865 11697 11884 11924
refl 11861
law 11926
subst 11863 11860 11697 11925 11927
* 1 11229
= 11230 11929
s 193
= 4692 1
+ 216 51
+ 8039 51
= 11934 1
+ 51 10472
+ 51 10443
= 11937 216
refl 11936
law 11939
subst 11938 10472 216 10474 11940
spec 9878 51 10468
subst 11935 11936 11696 11941 11942
s 216
= 1 11934
+ 216 0
s 11946
+ 8039 0
s 11948
= 11949 193
add0 216
law 11951
refl 11947
law 11953
subst 11950 11946 216 11952 11954
addS 216 0
law 11956
subst 11935 11947 11944 11955 11957
refl 11933
law 11959
subst 11945 11933 11944 11958 11960
= 4692 193
refl 11931
law 11963
subst 11962 193 216 10491 11964
subst 11932 11944 11933 11961 11965
subst 11932 11933 11696 11943 11966
* 11931 11860
refl 11968
law 11969
subst 11930 11931 11696 11967 11970
subst 11231 11861 11698 11928 11971
subst 11231 11698 11239 11858 11972
subst 11231 11239 11242 11695 11973
subst 11226 193 5 11227 11974
mp 11219 11220 11975
intro 11976
mp 11216 1209 11977
intro 11978
gen 11979
mp 196 11209 11980
intro 11981
dne 11982
intro 11983
gen 11984
mp 413 11207 11985
intro 11986
spec 198 1 1209
mp 220 1528 1209
mp 1524 11989 1559
intro 11990
mp 192 11988 11991
intro 11992
gen 11993
mp 404 11987 11994
intro 11995
imp 391 89
all 11997
= 6438 17
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 681 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
* 193 5
spec 381 12009 1209
spec 12008 17 12010
imp 689 89
all 12012
imp 12013 89
spec 12012 1 1209
imp 6445 689
* 446 1
+ 12017 5
= 12018 577
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 4160 12023
imp 12024 89
imp 12025 4169
all 12026
= 384 584
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 262 12032
imp 12033 89
= 584 264
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 262 12039
imp 12040 89
imp 12034 12041
all 12042
all 12043
spec 395 112 1209
spec 12044 17 12045
spec 12027 5 12046
spec 12016 1 12047
mp 391 12048 1209
mp 271 12015 12049
intro 12050
mp 12014 1209 12051
intro 12052
gen 12053
mp 11998 12011 12054
intro 12055
dne 12056
gen 12057
gen 12058
gen 12059
mp 402 11996 12060
intro 12061
mp 390 1209 6584
intro 12063
dne 12064
mp 262 1209 12065
mp 388 1209 1209
intro 12067
intro 12068
mp 390 1209 12069
intro 12070
dne 12071
spec 529 1 1209
= 272 1
= 1 6597
subst 12075 384 127 1209 6608
subst 12074 384 264 6609 12076
mp 265 12073 12077
intro 12078
mp 531 1209 12079
intro 12080
gen 12081
mp 387 12072 12082
intro 12083
dne 12084
mp 268 12066 12085
intro 12086
intro 12087
gen 12088
gen 12089
gen 12090
gen 12091
mp 396 12062 12092
intro 12093
= 370 168
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 368 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 380 12104
all 12105
= 7 168
imp 12107 89
all 12108
imp 12109 89
+ 11210 5
= 12111 0
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
ind 380
+ 58 0
= 12123 0
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 312 12128
imp 12129 89
spec 12119 0 1209
mp 312 1209 10409
* 193 0
+ 12133 0
= 12134 0
spec 12125 0 1209
* 6 0
+ 12137 0
= 12138 1
mul0 193
law 12140
add0 12133
law 12142
subst 12139 12133 0 12141 12143
mp 12135 12136 12144
intro 12145
mp 12127 12132 12146
intro 12147
mp 12130 12131 12148
intro 12149
mp 12121 12122 12150
+ 636 5
= 12152 364
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 9498 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
mp 374 1209 1209
intro 12163
intro 12164
mp 376 1209 12165
intro 12166
dne 12167
+ 6646 5
= 12169 626
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 9589 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
= 6 364
imp 12180 89
= 4384 626
imp 12182 89
all 12183
imp 12184 89
+ 636 168
= 12186 364
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12185 12191
imp 12192 89
spec 12177 6 1209
imp 10442 89
= 4389 5
imp 12196 89
all 12197
imp 12198 89
imp 12195 12199
imp 3606 12200
spec 210 6 1209
spec 12201 364 12202
mp 5763 12203 1209
mp 12181 12204 1209
mp 12185 1209 12205
+ 369 6
= 12207 168
spec 12188 1 1209
+ 633 168
= 12210 1
s 370
s 6630
= 12213 193
refl 12212
law 12215
subst 12214 370 17 1209 12216
addS 369 5
law 12218
subst 12211 12212 168 12217 12219
mp 12208 12209 12220
intro 12221
mp 12190 12206 12222
intro 12223
mp 12193 12194 12224
intro 12225
mp 12179 1209 12226
intro 12227
+ 636 0
= 12229 364
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 7396 12234
imp 12235 89
spec 12177 0 1209
spec 312 112 1209
mp 7396 1209 12238
* 364 193
+ 12240 0
= 12241 168
spec 12231 193 1209
+ 7073 0
= 12244 1
+ 369 364
= 6914 1
+ 64 1
+ 64 168
= 12248 12249
= 1 626
= 1 168
refl 6
law 12253
subst 12252 6 364 1209 12254
refl 364
law 12256
subst 12251 364 6 12255 12257
+ 58 6
refl 12259
law 12260
subst 12250 6 364 12258 12261
subst 12247 12207 168 12220 12262
mulS 364 1
law 12264
add0 12240
law 12266
subst 12245 12240 12246 12265 12267
subst 12245 12246 168 12263 12268
mp 12242 12243 12269
intro 12270
mp 12233 12239 12271
intro 12272
mp 12236 12237 12273
intro 12274
mp 12179 1209 12275
intro 12276
mp 12181 12228 12277
intro 12278
dne 12279
mp 12179 1209 12280
intro 12281
gen 12282
mp 373 12168 12283
intro 12284
dne 12285
intro 12286
mp 376 1209 6804
intro 12288
dne 12289
mp 368 12287 12290
mp 12162 1209 12291
intro 12292
gen 12293
mp 379 1209 12294
intro 12295
dne 12296
intro 12297
gen 12298
mp 12106 12151 12299
gen 12300
mp 382 12094 12301
intro 12302
= 8 364
imp 12304 89
all 12305
imp 12306 89
imp 12307 349
imp 220 12308
all 12309
imp 12310 353
imp 12311 89
imp 12312 89
imp 220 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 361 12318
all 12319
= 8 0
imp 12321 89
all 12322
imp 12323 89
imp 12324 349
imp 220 12325
all 12326
imp 12327 200
imp 12328 89
imp 12329 89
imp 220 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
ind 361
= 59 168
imp 12337 89
all 12338
imp 12339 89
imp 12324 12340
imp 220 12341
all 12342
imp 102 89
imp 12343 12344
imp 12345 89
imp 12346 89
imp 312 12347
imp 12348 89
spec 12333 193 1209
= 216 0
imp 12351 89
all 12352
imp 12353 89
spec 181 0 1209
imp 108 220
imp 317 12356
all 12357
spec 125 51 1209
spec 12358 1 12359
spec 12357 0 12360
mp 220 12361 1209
mp 12324 12362 1209
mp 12354 12355 12363
intro 12364
dne 12365
intro 12366
intro 12367
gen 12368
mp 12343 1209 12369
mp 102 12370 6420
intro 12371
mp 12346 12132 12372
intro 12373
mp 12349 12350 12374
intro 12375
mp 12335 12336 12376
= 8 626
imp 12378 89
all 12379
imp 12380 89
imp 12381 349
imp 220 12382
all 12383
imp 700 89
imp 12384 12385
imp 12386 89
imp 12387 89
imp 220 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
* 5 168
= 216 12394
imp 12395 89
all 12396
imp 12397 89
* 17 364
= 59 12399
imp 12400 89
all 12401
imp 12402 89
imp 12307 12403
imp 220 12404
all 12405
= 113 12394
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12406 12411
imp 12412 89
imp 12413 89
imp 12398 12414
imp 12415 89
spec 12391 11673 1209
= 216 168
imp 12418 89
all 12419
imp 12420 89
spec 323 6 1711
mp 220 12422 1209
spec 312 5 1209
mp 12421 12423 12424
mp 12398 1209 12425
imp 12252 89
= 70 112
imp 12428 89
all 12429
imp 12430 89
= 70 148
imp 12432 89
all 12433
imp 12434 89
imp 12431 12435
spec 337 1 1209
spec 336 5 12437
spec 12436 168 12438
imp 429 481
imp 220 12440
spec 12441 1 1209
mp 220 12442 1209
spec 339 17 9712
spec 209 168 7170
mp 12307 12445 1209
mp 12427 12446 1209
mp 368 12444 12447
mp 345 12443 12448
mp 349 12439 12449
mp 12403 1209 12450
intro 12451
= 64 12394
spec 12401 5 1209
= 4026 12399
subst 1556 1 168 1209 1558
* 1 364
= 369 12457
spec 66 168 1209
spec 12458 5 12459
subst 12455 168 1 12456 12460
mp 12453 12454 12461
intro 12462
mp 12403 1209 12463
intro 12464
mp 12427 12452 12465
intro 12466
dne 12467
intro 12468
intro 12469
gen 12470
mp 12406 1209 12471
= 8 12394
imp 12473 89
all 12474
imp 12475 89
spec 5552 1 5553
spec 7337 11673 12477
mp 121 12478 1209
spec 226 1 1209
spec 225 6 12480
mp 12421 12481 12424
mp 12476 12479 12482
mp 12410 12472 12483
intro 12484
mp 12413 12426 12485
intro 12486
mp 12416 12417 12487
intro 12488
intro 12489
mp 121 1209 1209
intro 12491
intro 12492
mp 354 1209 12493
intro 12494
dne 12495
mp 121 12490 12496
intro 12497
mp 352 1209 1209
intro 12499
intro 12500
mp 354 1209 12501
intro 12502
dne 12503
mp 352 12498 12504
intro 12505
mp 355 1209 1209
intro 12507
intro 12508
mp 357 1209 12509
intro 12510
dne 12511
mp 355 12506 12512
intro 12513
mp 357 1209 5720
intro 12515
dne 12516
mp 220 12514 12517
intro 12518
mp 358 12519 1209
mp 12393 1209 12520
intro 12521
gen 12522
mp 360 1209 12523
intro 12524
dne 12525
intro 12526
gen 12527
mp 12320 12377 12528
gen 12529
mp 363 12303 12530
intro 12531
+ 2724 1
= 12533 10443
imp 12534 89
all 12535
imp 12536 89
= 2779 18
imp 12538 89
all 12539
imp 12540 89
imp 12541 7335
all 12542
spec 166 5 1209
spec 12543 1 12544
spec 164 51 12545
= 169 10443
imp 12547 89
all 12548
imp 12549 89
= 12533 168
imp 12551 89
all 12552
imp 12553 89
+ 2729 1
= 12555 364
imp 12556 89
all 12557
imp 12558 89
= 12555 5
imp 12560 89
all 12561
imp 12562 89
imp 3606 12563
imp 12559 12564
+ 2766 1
= 12566 17
imp 12567 89
all 12568
imp 12569 89
= 12566 5
imp 12571 89
all 12572
imp 12573 89
imp 108 12574
imp 12570 12575
all 12576
spec 125 10443 1209
spec 12577 6 12578
spec 12565 10472 12579
= 10443 6
imp 10446 12563
spec 110 10443 1209
spec 12582 6 12583
subst 12252 6 8039 10461 12254
subst 10446 8039 6 12585 10444
mp 12581 12584 12586
mp 12554 12580 12587
= 7 10443
imp 12589 89
all 12590
imp 12591 89
= 730 168
imp 12593 89
all 12594
imp 12595 89
imp 186 3606
imp 12596 12597
spec 3619 193 3620
spec 12598 10472 12599
mp 173 12600 1209
= 193 10472
imp 10471 186
spec 110 193 1209
spec 12603 10472 12604
subst 10475 10472 216 10474 10489
subst 10471 216 10472 12606 10491
mp 12602 12605 12607
mp 12592 12601 12608
mp 12550 12588 12609
mp 12537 12546 12610
intro 12611
gen 12612
gen 12613
mp 341 12532 12614
intro 12615
= 1761 414
imp 12617 89
all 12618
imp 12619 89
* 112 64
= 12621 69
spec 12618 64 1209
* 127 8518
= 12624 1
* 326 5
* 1863 17
= 12627 4026
refl 12626
law 12629
subst 12628 326 17 1209 12630
= 1 12627
spec 2640 5 2647
subst 12632 12626 12621 12633 12630
subst 12625 12626 69 12631 12634
mp 12622 12623 12635
intro 12636
mp 12620 1209 12637
intro 12638
gen 12639
mp 329 1209 12640
intro 12641
dne 12642
intro 12643
gen 12644
gen 12645
gen 12646
mp 338 12616 12647
intro 12648
+ 10004 1
= 12650 69
imp 12651 89
all 12652
imp 12653 89
= 216 10004
imp 12655 89
all 12656
imp 12657 89
= 12650 5
imp 12659 89
all 12660
imp 12661 89
imp 12662 220
imp 12658 12663
spec 12358 10004 12359
spec 12664 59 12665
= 51 10004
= 51 1
imp 12668 220
spec 110 51 1209
spec 12669 10004 12670
= 1 10004
refl 10004
law 12673
subst 12672 10004 51 10019 12674
mp 12667 12671 12675
mp 12658 12666 12676
= 12650 148
imp 12678 89
all 12679
imp 12680 89
imp 220 12681
imp 558 12682
= 7407 1863
imp 12684 89
all 12685
imp 12686 89
imp 108 12687
imp 425 12688
all 12689
spec 7422 5 7423
spec 12690 51 12691
spec 12683 1 12692
mp 317 12693 1209
mp 220 12694 1209
mp 12654 12677 12695
intro 12696
intro 12697
gen 12698
gen 12699
mp 325 12649 12700
intro 12701
imp 97 312
spec 175 0 1209
spec 12703 1 12704
mp 97 12705 9480
gen 12706
mp 313 12702 12707
intro 12708
= 51 245
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 243 12714
imp 12715 89
= 51 264
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 262 12721
imp 12722 89
s 2623
+ 12724 1
= 12725 278
imp 12726 89
all 12727
imp 12728 89
+ 283 2623
= 51 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 12729 12735
imp 12736 89
imp 12723 12737
imp 256 12738
all 12739
all 12740
imp 12716 89
imp 12741 12742
imp 12743 89
imp 12744 89
imp 12716 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
spec 305 51 1209
s 10004
= 237 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 51
= 51 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
* 168 51
s 12766
= 7 12767
imp 12768 89
all 12769
imp 12770 89
* 1 12767
+ 12772 5
= 51 12773
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 12771 12778
imp 12779 89
s 8494
+ 12781 1
* 276 51
s 12783
= 12782 12784
imp 12785 89
all 12786
imp 12787 89
* 1 12784
+ 12789 8494
= 51 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12788 12795
imp 12796 89
imp 12780 12797
imp 256 12798
all 12799
all 12800
imp 12765 89
imp 12801 12802
imp 12803 89
imp 12804 89
imp 12765 12805
imp 12806 89
spec 12748 51 1209
+ 236 0
= 12809 12752
spec 12754 0 1209
= 12809 1
+ 51 51
= 1 12752
= 12752 1
= 1 12813
= 12813 1
+ 51 0
s 12818
= 12819 193
add0 51
law 12821
refl 12819
law 12823
subst 12820 12818 51 12822 12824
addS 51 0
law 12826
subst 12817 12819 236 12825 12827
refl 12813
law 12829
subst 12816 12813 236 12828 12830
= 12752 193
refl 12752
law 12833
subst 12832 10004 51 10019 12834
subst 12815 236 12813 12831 12835
subst 12814 12752 12813 12836 12834
+ 12813 0
add0 12813
law 12839
= 12809 10477
refl 12809
law 12842
subst 12841 236 12813 12831 12843
subst 12812 12838 12813 12840 12844
subst 12812 12813 12752 12837 12845
mp 12810 12811 12846
intro 12847
mp 12756 1209 12848
* 0 12752
+ 12850 51
= 51 12851
spec 12760 0 1209
= 1 12851
= 12851 1
+ 0 51
spec 3 51 1209
= 12851 10472
= 12850 1
* 0 12813
spec 49 12813 1209
= 12850 48
refl 12850
law 12863
subst 12862 12752 12813 12836 12864
subst 12859 12860 0 12861 12865
refl 12851
law 12867
subst 12858 12850 0 12866 12868
subst 12855 12856 51 12857 12869
subst 12854 12851 51 12870 12868
mp 12852 12853 12871
intro 12872
mp 12762 12849 12873
intro 12874
mp 12765 1209 12875
mp 12801 1209 5819
mp 12765 12877 12875
intro 12878
mp 12804 12876 12879
intro 12880
mp 12807 12808 12881
intro 12882
mp 12750 12751 12883
intro 12884
gen 12885
mp 308 12709 12886
intro 12887
+ 148 1
= 12889 17
imp 12890 89
all 12891
imp 12892 89
= 113 148
imp 12894 89
all 12895
imp 12896 89
= 128 146
imp 12898 89
all 12899
imp 12900 89
= 147 5
imp 12902 89
all 12903
imp 12904 89
imp 12905 700
imp 12901 12906
spec 5552 70 5553
spec 12907 5 12908
= 128 1863
imp 12910 89
all 12911
imp 12912 89
imp 220 12913
spec 226 17 1209
spec 12914 1 12915
imp 1525 220
imp 97 12917
spec 210 0 1209
spec 12918 1 12919
mp 97 12920 9480
refl 0
law 12922
subst 191 0 1 1209 12923
mp 191 1209 12924
intro 12925
mp 1525 12921 12926
mp 220 12916 12927
mp 12897 12909 12928
= 148 1
imp 12930 12905
spec 110 70 1209
spec 12931 5 12932
mp 228 12933 1209
mp 12893 12929 12934
intro 12935
= 5 0
* 17 0
mul0 17
law 12939
= 148 326
refl 70
law 12942
subst 12941 1 0 1209 12943
subst 12930 12938 0 12940 12944
= 1 148
subst 12946 70 5 1209 12943
subst 3084 70 0 12945 12947
mp 12937 1209 12948
intro 12949
mp 192 12936 12950
mp 117 1209 12951
intro 12952
gen 12953
mp 230 1209 12954
intro 12955
dne 12956
intro 12957
intro 12958
gen 12959
gen 12960
mp 235 12888 12961
intro 12962
+ 7878 1
= 12964 69
imp 12965 89
all 12966
imp 12967 89
= 25 7878
imp 12969 89
all 12970
imp 12971 89
= 113 8699
imp 12973 89
all 12974
imp 12975 89
+ 8699 1
= 12977 5
imp 12978 89
all 12979
imp 12980 89
imp 12981 121
imp 12976 12982
spec 7338 7875 7339
spec 12983 59 12984
= 5 7875
spec 7177 7875 7178
= 1 7878
refl 7875
law 12989
subst 12988 7875 5 2423 12990
mp 12986 12987 12991
mp 12972 12985 12992
= 12977 148
imp 12994 89
all 12995
imp 12996 89
imp 220 12997
imp 9520 12998
= 147 1863
imp 13000 89
all 13001
imp 13002 89
imp 108 13003
imp 7388 13004
all 13005
= 1212 112
imp 13007 89
all 13008
imp 13009 89
* 272 17
+ 13011 1
= 13012 148
imp 13013 89
all 13014
imp 13015 89
imp 108 13016
imp 13010 13017
all 13018
all 13019
spec 157 5 1209
spec 13020 5 13021
spec 13006 51 13022
spec 12999 1 13023
mp 5755 13024 5757
mp 220 13025 1209
mp 12968 12993 13026
intro 13027
gen 13028
gen 13029
mp 227 12963 13030
intro 13031
spec 3619 1 3620
spec 9474 5 13033
spec 4673 1 4674
mp 108 13035 1209
mp 187 13036 1209
mp 186 13034 13037
mp 204 13038 1209
mp 5800 5801 13039
intro 13040
dne 13041
intro 13042
intro 13043
gen 13044
gen 13045
mp 215 13032 13046
intro 13047
mp 192 11988 1209
= 627 112
imp 13050 89
all 13051
imp 13052 89
spec 13051 1 1209
+ 626 5
= 13055 1
= 1 133
refl 135
law 13058
subst 13057 135 17 1209 13059
subst 3284 17 135 13060 3292
= 13055 128
+ 51 2725
+ 112 193
+ 127 6
= 1 13065
= 13065 1
+ 127 8039
= 13068 1
+ 51 2778
= 13070 216
spec 8269 1 8270
refl 2757
law 13073
subst 13071 113 2725 13072 13074
+ 127 216
+ 51 128
= 13076 13077
spec 8281 51 8282
spec 13078 1 13079
subst 13069 2757 13063 13075 13080
= 13065 128
refl 13064
law 13083
subst 13082 193 216 10491 13084
subst 13067 2756 13063 13081 13085
subst 13066 13064 13063 13086 13084
+ 2698 1
+ 2754 5
= 13089 1
+ 2754 1
= 13091 13077
spec 9879 112 9880
spec 13092 1 13093
subst 13090 2757 13063 13075 13094
= 13055 13
refl 730
law 13097
subst 13096 364 2698 8873 13098
subst 13056 13088 13063 13095 13099
subst 13056 13063 13064 13087 13100
subst 13062 193 5 11227 13101
subst 13056 135 17 13061 13102
mp 9469 13054 13103
intro 13104
mp 13053 1209 13105
intro 13106
gen 13107
mp 196 13049 13108
intro 13109
dne 13110
mp 9472 1209 13111
intro 13112
= 112 113
subst 13114 0 1 1559 2462
subst 3902 25 5 1209 13115
mp 37 1209 13116
intro 13117
dne 13118
mp 9472 1209 13119
intro 13120
mp 192 13113 13121
intro 13122
dne 13123
mp 9472 1209 13124
intro 13125
gen 13126
mp 107 1209 13127
intro 13128
dne 13129
intro 13130
intro 13131
gen 13132
gen 13133
mp 211 13048 13134
intro 13135
imp 186 89
= 8 168
imp 13138 89
all 13139
imp 13140 89
imp 13137 13141
all 13142
imp 206 13143
all 13144
imp 97 89
imp 13146 12324
all 13147
ind 206
mp 97 1209 9480
intro 13150
dne 13151
intro 13152
gen 13153
mp 13148 13149 13154
= 25 364
imp 13156 89
all 13157
imp 13158 89
spec 175 1 1209
spec 174 17 13160
imp 12385 429
spec 13162 1 1209
= 627 6
imp 13164 89
all 13165
imp 13166 89
imp 700 13167
spec 175 17 1209
spec 13168 1 13169
mp 121 13170 1209
subst 3616 193 5 11227 13171
mp 9472 1209 13172
intro 13173
mp 353 13163 13174
mp 345 13161 13175
subst 12381 193 5 11227 13176
mp 13159 1209 13177
intro 13178
gen 13179
mp 196 13049 13180
intro 13181
dne 13182
mp 13141 1209 13183
intro 13184
spec 97 6 1209
subst 12307 0 1 1559 13186
mp 13141 1209 13187
intro 13188
mp 192 13185 13189
intro 13190
dne 13191
intro 13192
gen 13193
intro 13194
gen 13195
mp 13145 13155 13196
mp 207 13136 13197
intro 13198
= 193 0
imp 13200 89
= 6 193
imp 13202 89
all 13203
imp 13204 89
imp 13201 13205
imp 198 13206
all 13207
= 0 0
imp 13209 89
= 0 193
imp 13211 89
all 13212
imp 13213 89
imp 13210 13214
ind 198
mp 13209 1209 12923
intro 13217
dne 13218
intro 13219
mp 13215 13216 13220
= 193 193
spec 13203 1 1209
refl 193
law 13224
mp 13222 13223 13225
intro 13226
intro 13227
intro 13228
gen 13229
mp 13208 13221 13230
mp 199 13199 13231
intro 13232
mp 186 13034 1209
spec 110 1 1209
spec 109 5 13235
subst 1701 5 1 1209 1709
mp 1556 13236 13237
mp 204 13234 13238
mp 5800 5801 13239
intro 13240
intro 13241
gen 13242
gen 13243
mp 190 13233 13244
intro 13245
nz 1
law 13247
+ 5 193
= 13249 10447
+ 1 6
= 13251 10477
= 6 0
imp 13252 13253
+ 1 168
= 13255 13
= 168 5
imp 13256 13257
all 13258
spec 46 193 1209
spec 13259 0 13260
spec 13254 5 13261
+ 17 6
= 13263 1
= 1 2455
refl 10447
law 13266
subst 13265 10447 5 10451 13267
subst 10427 5 10447 13268 1209
+ 17 8039
= 13270 1
+ 17 216
= 13272 10436
spec 8123 51 8124
spec 13273 1 13274
subst 13271 9329 10424 10434 13275
= 13263 25
refl 13249
law 13278
subst 13277 193 216 10491 13279
subst 13264 9328 10424 13276 13280
subst 13264 10424 7 10466 13281
subst 13264 7 10447 13269 13282
mp 13250 13262 13283
mp 13200 13248 13284
mp 89 1209 13285
intro 13286
gen 13287
mp 179 1209 13288
intro 13289
dne 13290
intro 13291
gen 13292
mp 182 13246 13293
intro 13294
spec 12594 1 1209
+ 364 5
= 13297 193
= 1 135
refl 25
law 13300
subst 13299 25 5 1209 13301
subst 1701 5 25 13302 1709
= 13297 1
+ 51 42
s 25
s 135
= 1 13307
= 13307 1
+ 42 51
+ 5 112
+ 13311 51
= 13312 1
+ 1 2696
spec 9330 17 9332
+ 1 2724
+ 5 2729
= 13317 8
refl 13316
law 13319
subst 13318 2724 2696 2728 13320
+ 13311 1
= 13322 8121
spec 22 17 7824
spec 13323 51 13324
subst 13313 13316 13314 13321 13325
subst 13313 13314 13305 13315 13326
s 42
= 1 13312
+ 42 0
s 13330
+ 13311 0
s 13332
= 13333 193
add0 42
law 13335
refl 13331
law 13337
subst 13334 13330 42 13336 13338
addS 42 0
law 13340
subst 13313 13331 13328 13339 13341
refl 13310
law 13343
subst 13329 13310 13328 13342 13344
= 13307 193
spec 2726 1 2727
refl 13306
law 13348
subst 13346 25 42 13347 13349
subst 13309 13328 13310 13345 13350
subst 13309 13310 13305 13327 13351
subst 13308 13306 13305 13352 13349
+ 2698 5
= 13354 1
+ 51 135
= 13356 216
refl 10436
law 13358
subst 13357 25 42 13347 13359
= 13088 2757
spec 9879 17 9880
spec 13361 1 13362
subst 13355 10436 13305 13360 13363
= 13297 13
refl 169
law 13366
subst 13365 168 2696 2744 13367
subst 13304 10435 13305 13364 13368
subst 13304 13305 13306 13353 13369
subst 13298 25 5 13303 13370
mp 170 13296 13371
intro 13372
mp 12596 1209 13373
intro 13374
gen 13375
mp 107 1209 13376
intro 13377
dne 13378
intro 13379
gen 13380
gen 13381
mp 176 13295 13382
intro 13383
spec 130 1 1209
+ 113 5
= 13386 18
= 2779 113
= 2778 112
imp 13388 13389
= 5231 8
= 5230 5
imp 13391 13392
all 13393
spec 40 113 1209
spec 13394 17 13395
spec 13390 5 13396
+ 2778 17
= 13398 1
+ 1 13311
+ 133 5
= 1 13401
= 13401 1
+ 2691 5
= 13404 1
+ 5 2725
spec 32 112 8139
+ 17 2778
= 13408 25
refl 8121
law 13410
subst 13409 113 2725 13072 13411
+ 2691 1
+ 17 128
= 13413 13414
spec 7781 112 7782
spec 13415 1 13416
subst 13405 8121 13406 13412 13417
subst 13405 13406 13400 13407 13418
= 13401 13
spec 8269 5 8270
refl 159
law 13422
subst 13420 135 13311 13421 13423
subst 13403 13322 13400 13419 13424
subst 13402 159 13400 13425 13423
+ 2725 5
+ 5 127
+ 13428 17
= 13429 1
+ 1 135
+ 5 133
= 13432 8
refl 13431
law 13434
subst 13433 135 13311 13421 13435
+ 13428 1
= 13437 2760
spec 22 112 7824
spec 13438 5 13439
subst 13430 13431 13400 13436 13440
= 13398 42
refl 13386
law 13443
subst 13442 113 2725 13072 13444
subst 13399 13427 13400 13441 13445
subst 13399 13400 159 13426 13446
subst 13399 159 18 1209 13447
mp 13387 13397 13448
mp 114 13385 13449
intro 13450
mp 132 1209 13451
intro 13452
gen 13453
mp 162 1209 13454
intro 13455
dne 13456
intro 13457
gen 13458
gen 13459
gen 13460
mp 167 13384 13461
intro 13462
+ 1103 1
= 13464 146
imp 13465 89
all 13466
imp 13467 89
+ 2541 1
= 13469 1103
imp 13470 89
all 13471
imp 13472 89
+ 8494 1761
+ 1103 13474
= 13475 146
spec 13471 13474 1209
+ 4195 64
+ 2541 13478
= 13479 1023
= 1 7668
refl 540
law 13482
subst 13481 540 127 1209 13483
subst 6599 127 540 13484 6601
* 7668 5
+ 4195 13486
+ 2541 13487
* 7668 1
= 13488 13489
= 1 2778
refl 113
law 13492
subst 13491 113 17 1209 13493
subst 3284 17 113 13494 3292
= 13488 1
+ 8494 862
+ 1687 13497
+ 64 13498
* 540 113
* 7668 2778
= 1 13501
= 13501 1
+ 5 272
* 13504 2725
+ 17 577
* 13506 13428
= 13507 1
+ 64 8494
+ 1687 862
+ 13509 13510
+ 8518 4195
+ 902 4103
+ 13512 13513
= 13514 1
+ 8494 13510
+ 64 13516
+ 4195 13513
+ 8518 13518
= 13519 8536
+ 4195 7751
+ 902 9864
= 13521 13522
spec 10898 1687 10899
spec 13523 862 13524
refl 13517
law 13526
subst 13520 13516 13498 13525 13527
+ 13512 1
+ 8518 9864
= 13529 13530
spec 8646 8494 8647
spec 13531 13510 13532
subst 13515 13517 13499 13528 13533
* 5 2725
* 272 2725
+ 13535 13536
* 17 13428
* 577 13428
+ 13538 13539
= 13540 1
+ 13509 13536
+ 13512 13539
= 13543 13529
= 13539 1
+ 1766 1103
+ 8346 2541
= 13547 1
+ 1687 1103
+ 902 2541
= 13550 7751
spec 8353 112 8354
refl 13549
law 13553
subst 13551 1103 862 13552 13554
+ 1 2541
= 13547 13556
refl 13546
law 13558
subst 13557 1766 1687 8355 13559
subst 13548 13549 13510 13555 13560
* 577 8
+ 8346 8352
= 13562 13563
* 584 8
* 584 5
+ 13566 11042
= 13565 13567
all 13568
spec 74 272 1209
spec 13569 1 13570
spec 13564 112 13571
subst 13545 13546 13510 13561 13572
refl 13542
law 13574
subst 13544 13536 13510 13573 13575
+ 1 13539
= 13540 13577
= 13538 1
+ 59 8494
+ 69 4195
= 13581 10735
refl 13580
law 13583
subst 13582 59 64 9924 13584
spec 7892 1 7893
spec 72 112 13586
subst 13579 13580 13509 13585 13587
refl 13537
law 13589
subst 13578 13535 13509 13588 13590
subst 13541 13542 13511 13576 13591
* 13506 1
+ 70 8352
= 13593 13594
* 135 1
+ 326 59
= 13596 13597
all 13598
spec 80 5 1209
spec 13599 272 13600
spec 13595 2725 13601
subst 13508 13537 13511 13592 13602
subst 13508 13511 13499 13534 13603
* 13504 113
* 13506 2778
= 13606 13593
refl 13605
law 13608
subst 13607 113 2725 13072 13609
* 1 2778
= 13501 13611
spec 7984 5 7985
refl 13500
law 13614
subst 13612 540 13504 13613 13615
subst 13503 13605 13505 13610 13616
subst 13503 13505 13499 13604 13617
subst 13502 13500 13499 13618 13615
+ 1687 8494
+ 64 13620
+ 862 13621
+ 902 4195
+ 8518 13623
+ 4103 13624
= 13625 1
+ 862 13620
+ 64 13627
+ 4103 13623
+ 8518 13629
= 13630 8536
= 13629 1
+ 862 8494
+ 1687 13633
+ 4103 4195
+ 902 13635
= 13636 7751
+ 4103 1
+ 1 4103
= 13638 13639
spec 15 862 1209
spec 13640 8494 13641
refl 13634
law 13643
subst 13637 13633 13497 13642 13644
+ 4103 7751
+ 902 13638
= 13646 13647
+ 4130 8
+ 4130 1
+ 5 13650
= 13649 13651
all 13652
spec 34 862 1209
spec 13653 1687 13654
spec 13648 8494 13655
subst 13632 13634 13498 13645 13656
refl 13628
law 13658
subst 13631 13627 13498 13657 13659
+ 4103 8536
+ 8518 13638
= 13661 13662
spec 13653 64 13654
spec 13663 13620 13664
subst 13626 13628 13499 13660 13665
* 540 1
+ 8494 13667
+ 862 13668
+ 4103 13487
= 13670 13638
= 13487 1
+ 64 1687
+ 8494 13673
+ 8518 902
+ 4195 13675
= 13676 1
+ 8494 1687
+ 64 13678
+ 4195 902
+ 8518 13680
= 13681 8536
spec 10736 1687 10737
refl 13679
law 13684
subst 13682 13678 13620 13683 13685
+ 4195 8536
= 13687 13530
spec 10898 64 10899
spec 13688 1687 13689
subst 13677 13679 13621 13686 13690
= 13487 9864
= 13486 1
* 13504 1
* 13506 5
= 13695 1
+ 59 1766
+ 69 8346
= 13698 1
+ 64 1766
+ 8518 8346
= 13701 8536
refl 13700
law 13703
subst 13702 1766 1687 8355 13704
= 13698 8359
refl 13697
law 13707
subst 13706 59 64 9924 13708
subst 13699 13700 13673 13705 13709
spec 13595 1 13601
subst 13696 13697 13673 13710 13711
= 13486 64
refl 13667
law 13714
subst 13713 540 13504 13613 13715
subst 13693 13694 13673 13712 13716
refl 13668
law 13718
subst 13692 13667 13673 13717 13719
subst 13672 13674 13621 13691 13720
refl 13669
law 13722
subst 13671 13668 13621 13721 13723
+ 1 13487
= 13488 13725
+ 1103 13668
refl 13727
law 13728
subst 13726 1103 862 13552 13729
subst 13496 13669 13622 13724 13730
subst 13496 13622 13499 13666 13731
subst 13496 13499 13500 13619 13732
subst 13490 113 17 13495 13733
subst 13480 540 127 13485 13734
mp 13476 13477 13735
intro 13736
mp 13473 1209 13737
intro 13738
gen 13739
mp 116 1209 13740
intro 13741
dne 13742
mp 13468 1209 13743
intro 13744
gen 13745
mp 131 1209 13746
intro 13747
dne 13748
intro 13749
intro 13750
gen 13751
gen 13752
gen 13753
gen 13754
mp 158 13463 13755
intro 13756
+ 2688 1
= 13758 133
imp 13759 89
all 13760
imp 13761 89
+ 1106 1
= 13763 2688
imp 13764 89
all 13765
imp 13766 89
+ 2688 8
= 13768 133
spec 13765 8 1209
+ 1106 18
= 13771 2725
+ 7668 1
= 13771 13773
= 13771 1
+ 5 2751
+ 1 13776
+ 540 113
+ 7668 2778
= 1 13779
= 13779 1
+ 13504 2725
+ 13506 13428
= 13783 1
+ 1 2751
+ 5 13785
spec 32 2751 8139
+ 272 2725
+ 5 13788
+ 577 13428
+ 17 13790
= 13791 25
= 13790 1
+ 1 2688
+ 5 1106
= 13795 8
spec 7984 112 7985
refl 13794
law 13798
subst 13796 2688 2751 13797 13799
+ 584 8
+ 5 1388
= 13801 13802
all 13803
spec 34 272 1209
spec 13804 1 13805
spec 2716 112 13806
subst 13793 13794 13785 13800 13807
refl 13789
law 13809
subst 13792 13788 13785 13808 13810
+ 13506 1
+ 17 1300
= 13812 13813
spec 7781 272 7782
spec 13814 2725 13815
subst 13784 13789 13786 13811 13816
subst 13784 13786 13777 13787 13817
+ 13504 113
+ 13506 2778
= 13820 13812
refl 13819
law 13822
subst 13821 113 2725 13072 13823
+ 1 2778
= 13779 13825
refl 13778
law 13827
subst 13826 540 13504 13613 13828
subst 13781 13819 13782 13824 13829
subst 13781 13782 13777 13818 13830
subst 13780 13778 13777 13831 13828
+ 2751 13
+ 127 577
+ 13834 7833
= 13835 1
+ 1 13504
+ 112 13837
+ 5 13506
+ 127 13839
= 13840 1
+ 112 13504
+ 1 13842
+ 127 13506
+ 5 13844
= 13845 8
+ 127 25
= 13847 13414
spec 8281 5 8282
spec 13848 272 13849
refl 13843
law 13851
subst 13846 13842 13776 13850 13852
spec 2761 13504 8289
subst 13841 13843 13777 13853 13854
+ 272 13
+ 112 13856
+ 577 7833
+ 127 13858
= 13859 128
= 13858 1
+ 1 540
+ 5 7668
= 13863 8
refl 13862
law 13865
subst 13864 540 13504 13613 13866
spec 2716 5 13806
subst 13861 13862 13837 13867 13868
refl 13857
law 13870
subst 13860 13856 13837 13869 13871
+ 13834 1
+ 127 1300
= 13873 13874
+ 540 1
= 13876 8278
all 13877
spec 23 112 1209
spec 13878 272 13879
spec 13875 13 13880
subst 13836 13857 13838 13872 13881
subst 13836 13838 13777 13855 13882
+ 2751 8
+ 13834 18
= 13885 13873
refl 13884
law 13887
subst 13886 8 13 8081 13888
+ 1 18
= 13771 13890
refl 13768
law 13892
subst 13891 2688 2751 13797 13893
subst 13775 13884 13833 13889 13894
subst 13775 13833 13777 13883 13895
subst 13775 13777 13778 13832 13896
subst 13774 113 17 13495 13897
subst 13772 540 127 13485 13898
mp 13769 13770 13899
intro 13900
mp 13767 1209 13901
intro 13902
gen 13903
mp 116 1209 13904
intro 13905
dne 13906
mp 13762 1209 13907
intro 13908
gen 13909
mp 131 1209 13910
intro 13911
dne 13912
intro 13913
intro 13914
gen 13915
gen 13916
gen 13917
gen 13918
mp 145 13757 13919
intro 13920
= 2759 17
spec 13008 8 1209
+ 272 18
= 13924 1
= 13924 13
= 1 5230
subst 13927 2778 112 1209 5368
refl 112
law 13929
subst 9667 112 2778 13928 13930
+ 1 13428
+ 5230 5
= 1 13933
= 13933 1
+ 5556 5
= 13936 1
+ 5 6632
spec 32 127 8139
+ 17 540
= 13940 25
spec 2705 1 2706
refl 2760
law 13943
subst 13941 128 6632 13942 13944
+ 5556 1
+ 17 1212
= 13946 13947
spec 7781 127 7782
spec 13948 1 13949
subst 13937 2760 13938 13945 13950
subst 13937 13938 13932 13939 13951
= 13933 13
spec 2705 5 2706
refl 2779
law 13955
subst 13953 2778 13428 13954 13956
subst 13935 13437 13932 13952 13957
subst 13934 2779 13932 13958 13956
+ 127 13
+ 272 7833
= 13961 1
+ 5 5230
= 13963 8
refl 13825
law 13965
subst 13964 2778 13428 13954 13966
spec 2717 1 2718
spec 8280 5 13968
subst 13962 13825 13932 13967 13969
= 13924 1212
refl 2759
law 13972
subst 13971 8 13 8081 13973
subst 13925 13960 13932 13970 13974
subst 13925 13932 2779 13959 13975
subst 13926 2778 112 13931 13976
subst 13925 113 17 13495 13977
mp 13922 13923 13978
intro 13979
mp 13010 1209 13980
intro 13981
gen 13982
mp 116 1209 13983
intro 13984
dne 13985
mp 7335 1209 13986
intro 13987
gen 13988
mp 116 1209 13989
intro 13990
dne 13991
intro 13992
intro 13993
gen 13994
gen 13995
gen 13996
mp 126 13921 13997
intro 13998
= 10447 1
spec 106 0 1209
= 2455 1
subst 14002 5 1 1209 10451
mp 14000 14001 14003
intro 14004
intro 14005
gen 14006
gen 14007
mp 111 13999 14008
intro 14009
= 10472 193
spec 100 51 1209
= 1 6
subst 14013 193 216 10491 13225
subst 10476 216 193 14014 10474
mp 14011 14012 14015
intro 14016
gen 14017
mp 103 14010 14018
intro 14019
spec 95 1 1209
spec 3 1 1209
mp 3 14021 14022
intro 14023
gen 14024
mp 98 14020 14025
intro 14026
= 10477 1
spec 90 0 1209
mp 14028 14029 10481
intro 14030
gen 14031
mp 93 14027 14032
intro 14033
* 69 193
* 5 193
* 17 14036
= 14035 14037
imp 84 14038
all 14039
* 59 0
* 1 0
* 5 14042
= 14041 14043
ind 84
* 69 0
= 14046 1
* 5 0
= 12938 70
= 1 14048
mul0 1
law 14051
refl 14042
law 14053
subst 14050 14042 0 14052 14054
refl 14048
law 14056
subst 14049 0 14042 14055 14057
= 1 12938
mul0 5
law 14060
subst 14059 14048 0 14061 14057
subst 1524 14048 14043 14058 14062
mul0 59
law 14064
subst 14047 0 14043 14063 14065
mp 14044 14045 14066
* 414 6
= 14068 1
+ 82 69
* 414 5
+ 14071 414
= 14072 1
+ 83 69
+ 11149 414
= 14075 1
+ 59 5
* 17 14077
+ 69 17
* 112 14079
= 14080 326
* 17 6
= 1 14082
mulS 5 1
law 14084
refl 14036
law 14086
subst 14083 14036 14077 14085 14087
refl 14078
law 14089
subst 14081 14077 14036 14088 14090
= 1 14080
+ 69 1
* 112 14093
+ 11149 326
= 14094 14095
spec 8712 59 8713
spec 14096 5 14097
subst 14092 14078 14074 14098 14090
subst 14076 14078 14037 14091 14099
= 14072 10229
refl 14070
law 14102
subst 14101 82 83 1209 14103
subst 14073 14074 14037 14100 14104
mulS 69 1
law 14106
subst 14069 14070 14037 14105 14107
intro 14108
gen 14109
mp 14040 14067 14110
gen 14111
gen 14112
mp 87 14034 14113
intro 14114
+ 112 17
* 14116 5
= 14117 1
* 1 18
* 5 14116
= 14120 1
+ 4026 64
+ 8494 8518
= 14123 1
+ 70 64
+ 148 8518
= 14126 12889
spec 66 1 1209
spec 65 5 14128
refl 14125
law 14130
subst 14127 64 59 14129 14131
+ 1 8518
= 14123 14133
spec 65 17 14128
refl 14122
law 14136
subst 14134 4026 70 14135 14137
subst 14124 14125 77 14132 14138
* 5 113
+ 8494 59
= 14140 14141
spec 73 17 7928
spec 14142 5 14143
subst 14121 14122 77 14139 14144
* 14116 1
* 1 14116
= 14146 14147
spec 66 18 1209
spec 14148 1 14149
subst 14118 14119 77 14145 14150
gen 14151
gen 14152
gen 14153
mp 81 14115 14154
intro 14155
* 17 13249
* 17 193
+ 69 14158
= 14157 14159
imp 72 14160
all 14161
* 5 10477
+ 59 14048
= 14163 14164
ind 72
* 17 10447
= 14167 1
= 69 1
+ 59 0
+ 69 0
= 14171 14093
refl 14170
law 14173
subst 14172 0 14048 14062 14174
= 1 14171
add0 59
law 14177
subst 14176 14170 59 14178 14174
subst 14169 14170 14164 14175 14179
= 14167 70
refl 14163
law 14182
subst 14181 10477 1 10481 14183
subst 14168 59 14164 14180 14184
mp 14165 14166 14185
* 112 13263
= 14187 1
* 17 9
s 18
* 112 14190
= 14191 1
+ 68 17
* 112 18
+ 14194 112
= 14195 1
+ 71 17
+ 414 148
+ 14198 112
= 14199 1
+ 70 17
+ 69 14201
+ 148 112
+ 414 14203
+ 414 1
= 14204 14205
* 112 6
= 1 14207
mulS 17 1
law 14209
refl 14158
law 14211
subst 14208 14158 14201 14210 14212
refl 14202
law 14214
subst 14206 14201 14158 14213 14215
+ 14198 1
+ 414 12889
= 14217 14218
+ 2330 5
+ 14220 1
+ 2330 8
= 14221 14222
all 14223
spec 23 69 1209
spec 14224 70 14225
spec 14219 17 14226
subst 14200 14202 14159 14216 14227
= 14195 2725
refl 14193
law 14230
subst 14229 68 71 1209 14231
subst 14196 14197 14159 14228 14232
mulS 17 8
law 14234
subst 14192 14193 14159 14233 14235
= 14187 326
addS 5 1
law 14238
refl 14157
law 14240
subst 14237 13249 9 14239 14241
subst 14188 14189 14159 14236 14242
intro 14243
gen 14244
mp 14162 14186 14245
gen 14246
gen 14247
mp 75 14156 14248
intro 14249
= 14036 12009
imp 65 14251
all 14252
= 14042 48
ind 65
= 14048 1
* 0 5
= 1 14257
spec 49 1 1209
refl 48
law 14260
subst 14258 48 0 14259 14261
subst 14256 0 48 14262 14052
mp 14254 14255 14263
= 14082 1
= 14079 1
+ 64 5
* 6 17
= 1 14268
spec 62 1 1209
spec 61 5 14270
refl 12009
law 14272
subst 14269 12009 14267 14271 14273
= 14079 42
refl 14077
law 14276
subst 14275 59 64 1209 14277
subst 14266 14267 12009 14274 14278
subst 14265 14077 12009 14279 14085
intro 14280
gen 14281
mp 14253 14264 14282
gen 14283
mp 67 14250 14284
intro 14285
* 6 193
+ 14036 193
= 14287 14288
imp 61 14289
all 14290
+ 14042 0
= 12133 14292
ind 61
= 12137 1
+ 14048 0
= 1 14296
add0 14042
law 14298
refl 14292
law 14300
subst 14297 14292 14042 14299 14301
subst 1524 14042 14292 14302 14055
subst 14295 0 14292 14303 12141
mp 14293 14294 14304
* 168 6
= 14306 1
+ 10700 168
= 14308 1
+ 60 6
+ 69 5
+ 14311 168
= 14312 1
+ 60 5
s 14314
+ 14311 17
s 14316
= 14317 1
+ 14077 1
s 14319
+ 14079 5
s 14321
= 14322 1
+ 14077 193
+ 14079 6
= 14325 13251
refl 14324
law 14327
subst 14326 14077 14036 14088 14328
= 1 14325
addS 14077 1
law 14331
subst 14330 14324 14320 14332 14328
subst 14323 14324 14288 14329 14333
= 14317 193
+ 14311 1
+ 14093 5
= 14336 14337
+ 510 1
+ 14205 5
= 14339 14340
all 14341
spec 29 59 1209
spec 14342 1 14343
spec 14338 5 14344
refl 14315
law 14346
subst 14335 14314 14319 14345 14347
subst 14318 14320 14288 14334 14348
addS 60 5
law 14350
subst 14313 14315 14288 14349 14351
= 14308 13255
subst 14353 58 60 1209 12261
subst 14309 14310 14288 14352 14354
mulS 6 1
law 14356
subst 14307 12259 14288 14355 14357
intro 14358
gen 14359
mp 14291 14305 14360
gen 14361
mp 63 14286 14362
intro 14363
* 51 193
= 14365 193
imp 56 14366
all 14367
* 51 0
= 14369 0
ind 56
mul0 51
law 14372
mp 14370 14371 14373
* 51 6
= 14375 1
+ 55 51
+ 238 51
= 14378 1
+ 55 0
s 14380
+ 238 0
s 14382
= 14383 1
s 55
= 239 193
refl 14385
law 14387
subst 14386 55 1 1209 14388
= 14383 193
add0 55
law 14391
refl 14381
law 14393
subst 14390 14380 55 14392 14394
subst 14384 14385 193 14389 14395
addS 55 0
law 14397
subst 14379 14381 193 14396 14398
mulS 51 1
law 14400
subst 14376 14377 193 14399 14401
intro 14402
gen 14403
mp 14368 14374 14404
mp 57 14364 14405
intro 14406
= 7875 1
+ 14042 1
+ 14048 5
= 14410 1
= 14410 13
refl 14409
law 14413
subst 14412 14042 0 14052 14414
subst 14411 2 1 14022 14415
mulS 1 0
law 14417
subst 14408 14409 1 14416 14418
gen 14419
mp 54 14407 14420
intro 14421
* 0 193
= 14423 0
imp 49 14424
all 14425
* 0 0
= 14427 0
ind 49
mul0 0
law 14430
mp 14428 14429 14431
* 0 6
= 14433 1
+ 48 0
+ 14257 0
= 14436 1
add0 48
law 14438
subst 14437 48 0 1209 14439
mulS 0 1
law 14441
subst 14434 14435 0 14440 14442
intro 14443
gen 14444
mp 14426 14432 14445
mp 50 14422 14446
intro 14447
= 113 25
imp 14449 3280
= 128 8
= 127 5
imp 14451 14452
all 14453
spec 40 17 1209
spec 14454 5 14455
spec 14450 1 14456
= 135 1
= 13311 1
spec 14 5 10473
subst 14459 13 8 14460 1209
subst 14458 42 8 14461 13347
mp 36 14457 14462
intro 14463
gen 14464
gen 14465
gen 14466
mp 47 14448 14467
intro 14468
+ 17 193
= 14470 13249
imp 14471 37
imp 38 14472
all 14473
= 10447 10477
imp 14475 104
ind 38
subst 14002 10477 1 10481 1209
subst 3084 10447 1 14478 13268
intro 14479
mp 14476 14477 14480
= 13306 9
inj 25 8
law 14483
+ 112 6
= 14485 1
subst 14486 13249 9 14239 1209
= 1 14485
addS 17 1
law 14489
refl 14470
law 14491
subst 14488 14470 13306 14490 14492
subst 13309 14470 9 14487 14493
mp 14482 14484 14494
mp 36 1209 14495
intro 14496
intro 14497
gen 14498
mp 14474 14481 14499
gen 14500
gen 14501
mp 41 14469 14502
intro 14503
+ 112 18
= 14505 1
+ 14116 5
= 14507 1
+ 7833 1
+ 17 112
+ 14510 1
= 14511 8563
spec 7781 17 7782
spec 14512 1 14513
= 14507 13
spec 2726 5 2727
refl 19
law 14517
subst 14515 18 7833 14516 14518
subst 14508 14509 31 14514 14519
= 1 14507
+ 14116 1
= 14522 8562
spec 2781 5 2782
spec 14523 1 14524
subst 14521 19 20 14525 14518
subst 14506 19 31 14520 14526
gen 14527
gen 14528
gen 14529
mp 35 14504 14530
intro 14531
+ 17 13
+ 135 17
= 1 14534
spec 2781 1 2782
spec 7780 5 14536
refl 26
law 14538
subst 14535 26 14533 14537 14539
= 14505 113
refl 20
law 14542
subst 14541 8 13 8081 14543
subst 14506 14533 26 14540 14544
subst 14508 20 26 14545 14525
gen 14546
gen 14547
gen 14548
mp 30 14532 14549
intro 14550
+ 18 193
+ 17 13249
= 14552 14553
imp 21 14554
all 14555
+ 8 0
+ 5 10477
= 14557 14558
ind 21
+ 18 0
= 14561 1
= 18 25
= 1 10447
refl 10477
law 14565
subst 14564 10477 1 10481 14566
refl 8
law 14568
subst 14563 1 10477 14567 14569
add0 8
law 14571
subst 14562 8 14558 14570 14572
mp 14559 14560 14573
+ 14116 6
= 14575 1
s 19
s 14507
= 14578 1
s 20
s 14505
= 14581 1
+ 17 9
+ 112 14190
= 14584 113
= 1 13263
subst 14586 13249 9 14239 13279
refl 14583
law 14588
subst 14585 9 13249 14587 14589
= 1 14584
addS 17 8
law 14592
subst 14591 14583 14580 14593 14589
subst 14582 14583 14553 14590 14594
= 14578 193
refl 14577
law 14597
subst 14596 19 20 1209 14598
subst 14579 14580 14553 14595 14599
addS 18 1
law 14601
subst 14576 14577 14553 14600 14602
intro 14603
gen 14604
mp 14556 14574 14605
gen 14606
gen 14607
mp 24 14551 14608
intro 14609
= 13249 10419
imp 14 14611
all 14612
= 10477 2
ind 14
+ 0 5
= 1 14616
refl 2
law 14618
subst 14617 2 1 14022 14619
subst 14000 1 2 14620 10481
mp 14614 14615 14621
= 14190 1
s 13
= 1 10422
spec 11 1 1209
spec 10 5 14626
subst 14625 10419 14624 14627 10493
= 14190 193
refl 9
law 14630
subst 14629 8 13 1209 14631
subst 14623 14624 10419 14628 14632
subst 13264 9 10419 14633 14239
intro 14634
gen 14635
mp 14613 14622 14636
gen 14637
mp 16 14610 14638
intro 14639
+ 6 193
s 13249
= 14641 14642
imp 10 14643
all 14644
+ 193 0
= 14646 10478
ind 10
+ 6 0
= 14649 1
subst 13202 1 10477 14567 13225
add0 193
law 14652
subst 14650 193 10478 14651 14653
mp 14647 14648 14654
+ 168 6
= 14656 1
s 7
s 10425
= 14659 1
s 9
s 14190
= 14662 193
refl 14661
law 14664
subst 14663 9 13249 14587 14665
= 14659 193
refl 14658
law 14668
subst 14667 7 9 1209 14669
subst 14660 14661 14642 14666 14670
addS 6 1
law 14672
subst 14657 14658 14642 14671 14673
intro 14674
gen 14675
mp 14645 14655 14676
gen 14677
mp 12 14640 14678
intro 14679
+ 0 193
= 14681 193
imp 3 14682
all 14683
+ 0 0
= 14685 0
ind 3
add0 0
law 14688
mp 14686 14687 14689
+ 0 6
= 14691 1
s 2
s 14616
= 14694 193
refl 14693
law 14696
subst 14695 2 1 1209 14697
addS 0 1
law 14699
subst 14692 14693 193 14698 14700
intro 14701
gen 14702
mp 14684 14690 14703
mp 4 14680 14704"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
