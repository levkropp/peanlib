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
v n5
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
* 5 1
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
* 72 5
s 73
= 4 74
imp 75 9
all 76
imp 77 9
* 3 74
+ 79 1
= 13 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 87 9
imp 71 88
imp 89 9
imp 90 9
imp 22 91
imp 92 9
imp 93 9
all 94
imp 95 9
imp 96 9
all 97
imp 98 9
all 99"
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
* 5 51
s 889
+ 890 1
= 891 258
imp 892 89
all 893
imp 894 89
+ 263 889
= 127 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 895 901
imp 902 89
imp 251 903
imp 568 904
all 905
all 906
* 356 5
s 908
= 217 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 51
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 907 923
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
= 169 620
imp 935 89
all 936
imp 937 89
imp 938 904
all 939
all 940
s 356
* 942 5
s 943
= 217 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 51
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
imp 941 958
imp 959 89
imp 960 89
imp 232 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 934 969
all 970
imp 236 904
all 972
all 973
imp 974 276
imp 975 89
imp 976 89
imp 232 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
ind 934
hyp
spec 287 51 987
mp 985 986 988
imp 850 904
all 990
all 991
= 722 859
imp 993 89
all 994
imp 995 89
+ 864 112
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 992 1005
imp 1006 89
imp 1007 89
imp 232 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
* 51 51
spec 56 51 987
imp 740 904
all 1019
all 1020
imp 1021 834
imp 1022 89
imp 1023 89
imp 232 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
* 112 51
s 1033
+ 1034 1
= 1035 859
imp 1036 89
all 1037
imp 1038 89
+ 864 1033
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 992 1048
imp 1049 89
imp 1050 89
imp 232 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1032 1059
all 1060
spec 887 51 987
spec 1061 1 1062
spec 1060 51 1063
mp 934 1064 987
subst 1016 1017 51 1018 1065
intro 1066
gen 1067
mp 971 989 1068
intro 1069
s 576
= 169 1071
imp 1072 89
all 1073
imp 1074 89
* 5 747
s 1076
+ 1077 1
= 1078 258
imp 1079 89
all 1080
imp 1081 89
+ 263 1076
= 127 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 251 1090
imp 1075 1091
all 1092
all 1093
* 127 569
s 1095
+ 1096 1
s 620
* 1098 5
s 1099
= 1097 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 1095
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1094 1114
imp 1115 89
imp 1116 89
imp 232 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
s 747
= 169 1126
imp 1127 89
all 1128
imp 1129 89
* 5 780
s 1131
+ 1132 1
= 1133 258
imp 1134 89
all 1135
imp 1136 89
+ 263 1131
= 127 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1137 1143
imp 1144 89
imp 251 1145
imp 1130 1146
all 1147
all 1148
* 252 576
s 1150
+ 1151 1
s 846
* 1153 5
s 1154
= 1152 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 1150
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1149 1169
imp 1170 89
imp 1171 89
imp 232 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 7 438
imp 1181 89
all 1182
imp 1183 89
* 1 438
+ 1185 5
= 569 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 251
imp 1130 1194
all 1195
all 1196
imp 1197 89
imp 1168 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
s 1071
* 1206 5
s 1207
= 722 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 112
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
s 780
= 169 1222
imp 1223 89
all 1224
imp 1225 89
imp 585 251
imp 1226 1227
all 1228
all 1229
imp 1230 89
imp 1221 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
* 17 127
= 780 749
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 746 1245
imp 1246 89
imp 1247 251
imp 740 1248
all 1249
all 1250
imp 1251 89
imp 736 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
all 1260
all 1261
spec 772 5 987
spec 1262 1 1263
spec 770 356 1264
spec 1239 1240 1265
v n10
* 5 1267
s 1268
+ 1269 1
= 1270 258
imp 1271 89
all 1272
imp 1273 89
+ 263 1268
= 127 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1274 1280
imp 1281 89
imp 251 1282
imp 1226 1283
all 1284
all 1285
* 569 747
s 1287
+ 1288 1
= 1289 1208
imp 1290 89
all 1291
imp 1292 89
+ 1213 1287
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 1301 89
imp 1286 1302
imp 1303 89
imp 1304 89
imp 232 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
s 1267
= 169 1314
imp 1315 89
all 1316
imp 1317 89
v n11
* 5 1319
s 1320
+ 1321 1
= 1322 258
imp 1323 89
all 1324
imp 1325 89
+ 263 1320
= 127 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 251 1334
imp 1318 1335
all 1336
all 1337
* 576 780
s 1339
+ 1340 1
s 1126
* 1342 5
s 1343
= 1341 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 1339
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
imp 1338 1358
imp 1359 89
imp 1360 89
imp 232 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
= 112 225
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 223 1374
imp 1375 89
= 252 244
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 242 1381
imp 1382 89
= 252 1275
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1274 1388
imp 1389 89
imp 1383 1390
imp 1226 1391
all 1392
all 1393
= 112 1294
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1293 1399
imp 1400 89
imp 1401 89
imp 1394 1402
imp 1403 89
imp 1404 89
imp 1376 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
spec 1367 5 987
spec 1408 1 987
* 51 112
s 1413
= 217 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 51
= 127 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
= 289 846
imp 1428 89
all 1429
imp 1430 89
= 289 1071
imp 1432 89
all 1433
imp 1434 89
* 51 127
s 1436
= 7 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 5
= 252 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
* 51 17
s 1451
= 7 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 5
= 112 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1450 1465
imp 1435 1466
spec 1196 0 987
spec 1467 51 1468
spec 293 252 987
mp 1431 1469 1470
mp 1427 1471 987
mp 232 987 1472
= 5 576
imp 1474 89
= 169 747
imp 1476 89
all 1477
imp 1478 89
* 256 252
s 1480
= 1133 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 1131
= 569 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
+ 256 1
= 1495 1126
imp 1496 89
all 1497
imp 1498 89
+ 942 1
= 1500 1222
imp 1501 89
all 1502
imp 1503 89
* 942 569
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 576 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
* 942 127
s 1520
= 7 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 5
= 252 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
imp 1519 1534
imp 1504 1535
* 1 747
imp 756 1193
imp 1318 1538
all 1539
spec 1540 6 987
spec 1536 1537 1541
= 722 5
imp 1543 89
all 1544
imp 1545 89
= 1500 6
imp 1547 89
all 1548
imp 1549 89
imp 1546 1550
spec 175 6 987
spec 1551 576 1552
mp 1479 1553 987
mp 1499 1542 1554
= 722 780
imp 1556 89
all 1557
imp 1558 89
* 356 569
s 1560
= 7 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 5
= 576 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
= 1270 1506
imp 1575 89
all 1576
imp 1577 89
+ 1511 1268
= 576 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 1574 1586
imp 1559 1587
= 169 1267
imp 1589 89
all 1590
imp 1591 89
* 256 576
s 1593
= 1322 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 1320
= 747 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 756 1607
imp 1592 1608
all 1609
spec 1610 5 987
spec 1588 1 1611
mp 1479 1612 987
all 1540
s 1319
= 169 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 790
all 1620
all 1621
= 722 1222
imp 1623 89
all 1624
imp 1625 89
imp 681 1574
imp 1626 1627
imp 1622 1628
v n12
s 1630
= 169 1631
imp 1632 89
all 1633
imp 1634 89
* 168 780
s 1636
= 7 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 5
= 1267 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
imp 1650 756
imp 1635 1651
all 1652
all 1653
imp 1193 756
imp 1318 1655
imp 1654 1656
all 1657
* 168 1267
s 1659
= 7 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 5
= 1319 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 789
imp 568 1674
all 1675
all 1676
imp 585 789
imp 797 1678
imp 1677 1679
all 1680
all 1681
* 168 1319
s 1683
= 7 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 5
= 1630 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
= 1267 578
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 575 1702
imp 1703 89
imp 1697 1704
imp 568 1705
all 1706
all 1707
= 747 700
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 698 1713
imp 1714 89
imp 1715 1650
imp 797 1716
imp 1708 1717
all 1718
all 1719
all 1720
* 168 1630
s 1722
= 7 1723
imp 1724 89
all 1725
imp 1726 89
v n13
* 1 1723
+ 1729 5
= 1728 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1727 1735
imp 1736 89
imp 1737 585
imp 568 1738
all 1739
all 1740
imp 804 1673
imp 797 1742
imp 1741 1743
all 1744
all 1745
all 1746
all 1747
v n14
= 1749 782
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 779 1754
imp 1755 89
imp 1756 585
imp 568 1757
all 1758
all 1759
= 1630 578
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 575 1765
imp 1766 89
imp 804 1767
imp 797 1768
imp 1760 1769
all 1770
all 1771
all 1772
all 1773
all 1774
spec 813 252 987
spec 1775 127 1776
spec 1748 112 1777
spec 1721 17 1778
spec 1682 1071 1779
spec 1658 5 1780
spec 1629 1 1781
mp 1614 1782 987
mp 1130 1783 987
mp 251 1784 987
mp 1193 1613 1785
mp 1494 1555 1786
intro 1787
= 25 747
imp 1789 89
all 1790
imp 1791 89
= 17 1
imp 1793 89
imp 1794 1546
imp 121 1795
spec 210 5 987
spec 1796 576 1797
= 722 6
imp 1799 89
all 1800
imp 1801 89
imp 1802 121
spec 325 5 987
spec 1803 576 1804
mp 1130 1805 987
mp 1792 1798 1806
mp 1475 1807 987
mp 1479 1788 1808
mp 1145 987 1809
intro 1810
* 17 1267
s 1812
+ 1813 1
s 6
* 1815 127
s 1816
= 1814 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 1812
= 252 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
= 1 17
refl 5
law 1832
subst 1831 5 576 987 1833
s 1222
* 1835 127
s 1836
= 1270 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 1268
= 252 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
* 1126 112
s 1851
= 7 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 5
= 127 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
+ 1071 1
= 1866 1852
imp 1867 89
all 1868
imp 1869 89
+ 1857 576
= 127 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
+ 1126 1
* 1222 127
s 1880
= 1879 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 747
= 252 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
= 7 1881
imp 1895 89
all 1896
imp 1897 89
+ 1886 5
= 252 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
= 576 1
imp 1906 1907
imp 1894 1908
* 1314 252
s 1910
= 169 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 17
= 569 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
= 7 1911
imp 1925 89
all 1926
imp 1927 89
+ 1916 5
= 569 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 104
imp 1924 1937
all 1938
= 169 1561
imp 1940 89
all 1941
imp 1942 89
+ 1566 17
= 576 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1574 104
imp 1951 1952
all 1953
all 1954
= 747 519
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 517 1960
imp 1961 89
= 747 674
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 673 1967
imp 1968 89
imp 1969 104
imp 1962 1970
all 1971
all 1972
all 1973
spec 687 112 987
spec 1974 17 1975
spec 1955 576 1976
spec 1939 569 1977
spec 1909 1 1978
* 1126 252
s 1980
= 1866 1981
imp 1982 89
all 1983
imp 1984 89
* 1 1981
+ 1986 576
= 569 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1985 1992
imp 1993 89
= 1879 1126
imp 1995 89
all 1996
imp 1997 89
+ 1222 1
= 1999 1222
imp 2000 89
all 2001
imp 2002 89
* 1222 569
s 2004
= 7 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 5
= 576 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
imp 2018 1906
imp 2003 2019
spec 1540 576 987
spec 2020 569 2021
spec 92 1071 987
mp 1998 2022 2023
mp 1994 2024 987
mp 1878 1979 2025
= 169 482
imp 2027 89
all 2028
imp 2029 89
* 1 482
+ 2031 17
= 252 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
subst 2039 5 576 987 987
mp 1865 2026 2040
subst 1850 569 1 2041 987
subst 1830 576 5 1834 2042
mp 1145 987 2043
intro 2044
mp 1475 1811 2045
intro 2046
dne 2047
intro 2048
intro 2049
gen 2050
gen 2051
mp 1149 987 2052
mp 1168 2053 987
intro 2054
mp 1171 1473 2055
intro 2056
mp 1174 1412 2057
intro 2058
mp 1410 1411 2059
intro 2060
intro 2061
mp 1197 987 987
intro 2063
intro 2064
mp 1199 987 2065
intro 2066
dne 2067
mp 1197 2062 2068
intro 2069
mp 1168 987 987
intro 2071
intro 2072
mp 1199 987 2073
intro 2074
dne 2075
mp 1168 2070 2076
intro 2077
mp 1200 2078 987
mp 1369 987 2079
intro 2080
gen 2081
mp 1202 987 2082
intro 2083
dne 2084
mp 1313 987 2085
intro 2086
gen 2087
mp 1205 1266 2088
intro 2089
dne 2090
intro 2091
mp 736 987 987
intro 2093
intro 2094
mp 835 987 2095
intro 2096
dne 2097
mp 736 2092 2098
intro 2099
mp 833 987 987
intro 2101
intro 2102
mp 835 987 2103
intro 2104
dne 2105
mp 833 2100 2106
intro 2107
mp 836 987 987
intro 2109
intro 2110
mp 838 987 2111
intro 2112
dne 2113
mp 836 2108 2114
intro 2115
mp 232 987 987
intro 2117
intro 2118
mp 838 987 2119
intro 2120
dne 2121
mp 232 2116 2122
intro 2123
mp 839 2124 987
mp 1180 987 2125
intro 2126
gen 2127
mp 841 987 2128
intro 2129
dne 2130
mp 1125 987 2131
intro 2132
gen 2133
mp 844 987 2134
intro 2135
dne 2136
intro 2137
gen 2138
gen 2139
gen 2140
mp 888 1070 2141
intro 2142
* 356 576
s 2144
= 7 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 5
= 747 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
all 2159
imp 789 89
all 2161
imp 2162 89
= 1267 244
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 242 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
all 2173
spec 393 569 987
spec 2174 252 2175
spec 2163 5 2176
= 169 2145
imp 2178 89
all 2179
imp 2180 89
+ 2150 17
= 747 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
* 618 747
s 2190
= 7 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 5
= 780 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
= 169 441
imp 2205 89
all 2206
imp 2207 89
* 1 441
+ 2209 17
= 569 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
= 7 441
imp 2218 89
all 2219
imp 2220 89
+ 2209 5
= 569 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
* 618 569
s 2230
= 169 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 17
= 576 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
= 7 2231
imp 2245 89
all 2246
imp 2247 89
+ 2236 5
= 576 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 104
imp 2244 2257
* 620 576
s 2259
= 169 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 17
= 747 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
= 7 2260
imp 2274 89
all 2275
imp 2276 89
+ 2265 5
= 747 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2277 2283
imp 2284 89
imp 2285 104
imp 2273 2286
all 2287
* 356 747
s 2289
= 169 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 17
= 780 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 7 2290
imp 2304 89
all 2305
imp 2306 89
+ 2295 5
= 780 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2315 104
imp 2303 2316
all 2317
all 2318
= 1267 519
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 517 2324
imp 2325 89
= 1267 674
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 673 2331
imp 2332 89
imp 2333 104
imp 2326 2334
all 2335
all 2336
all 2337
spec 687 252 987
spec 2338 127 2339
spec 2319 17 2340
spec 2288 1 2341
spec 2258 5 2342
= 722 127
imp 2344 89
all 2345
imp 2346 89
= 619 252
imp 2348 89
all 2349
imp 2350 89
imp 2204 2256
imp 2351 2352
imp 740 1651
all 2354
spec 2355 17 987
spec 2353 1 2356
mp 2347 2357 987
mp 2158 2358 987
mp 2229 2343 2359
mp 2217 2360 987
subst 2204 1 5 2361 987
mp 2189 987 2362
intro 2363
gen 2364
mp 2160 2177 2365
intro 2366
dne 2367
intro 2368
intro 2369
intro 2370
gen 2371
gen 2372
gen 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 814 2143 2378
intro 2379
imp 421 341
imp 302 2381
all 2382
+ 252 17
+ 2384 1
= 2385 5
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 302 2393
imp 2394 89
imp 2395 89
all 2396
+ 569 112
+ 2398 1
= 2399 5
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 344 2404
imp 2405 89
imp 2406 89
imp 302 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
spec 354 113 987
spec 2412 5 2413
* 620 5
s 2415
= 619 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
= 169 576
imp 2430 89
all 2431
imp 2432 89
imp 789 251
imp 2433 2434
all 2435
all 2436
imp 2437 89
imp 2429 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 756 707
imp 740 2447
all 2448
all 2449
imp 2450 89
all 2451
+ 252 1
= 2453 5
imp 2454 89
all 2455
imp 2456 89
= 8 252
imp 2458 89
all 2459
imp 2460 89
imp 2461 341
imp 302 2462
all 2463
+ 569 1
= 2465 5
imp 2466 89
all 2467
imp 2468 89
imp 789 707
imp 2433 2470
all 2471
all 2472
imp 2473 89
all 2474
imp 2475 89
imp 2469 2476
imp 2464 2477
imp 302 2478
+ 576 1
= 2480 5
imp 2481 89
all 2482
imp 2483 89
imp 1650 707
imp 568 2485
all 2486
all 2487
imp 2488 89
all 2489
imp 2490 89
imp 2484 2491
imp 344 2492
imp 302 2493
all 2494
+ 747 1
= 2496 5
imp 2497 89
all 2498
imp 2499 89
= 1319 578
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 575 2505
imp 2506 89
imp 2507 707
imp 568 2508
all 2509
all 2510
imp 2511 89
all 2512
imp 2513 89
imp 2500 2514
imp 344 2515
imp 302 2516
all 2517
all 2518
spec 720 127 987
spec 2519 112 2520
spec 2495 17 2521
spec 2479 1 2522
mp 302 2523 987
mp 2383 2524 987
= 2453 2384
imp 2526 89
all 2527
imp 2528 89
= 2465 2398
imp 2530 89
all 2531
imp 2532 89
imp 2403 2469
imp 2533 2534
= 2480 17
imp 2536 89
all 2537
imp 2538 89
imp 108 2484
imp 2539 2540
all 2541
+ 127 5
spec 125 127 987
spec 2542 2543 2544
spec 2535 1 2545
= 2543 2543
spec 2527 5 987
refl 2543
law 2549
mp 2547 2548 2550
intro 2551
mp 2529 2546 2552
mp 2389 2553 987
mp 2457 2525 2554
+ 620 1
* 846 5
s 2557
= 2556 2558
imp 2559 89
all 2560
imp 2561 89
* 1 2558
+ 2563 252
= 17 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2562 2569
imp 2570 89
imp 1650 251
imp 1479 2572
all 2573
all 2574
imp 2575 89
imp 2571 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
* 620 112
s 2585
= 619 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 127
= 5 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
= 127 1186
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 1184 2604
imp 2605 89
= 112 1186
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 1184 2611
imp 2612 89
imp 2606 2613
imp 2433 2614
all 2615
all 2616
imp 2617 89
imp 2599 2618
imp 2619 89
imp 2620 89
all 2621
imp 2461 473
imp 302 2623
all 2624
= 8 569
imp 2626 89
all 2627
imp 2628 89
imp 2629 554
imp 302 2630
all 2631
* 846 127
s 2633
= 169 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 17
= 5 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
= 252 578
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 575 2652
imp 2653 89
imp 2654 592
imp 1479 2655
all 2656
all 2657
imp 2658 89
imp 2647 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 337 2664
imp 2632 2665
imp 550 2666
imp 337 425
imp 302 2668
all 2669
= 5 2210
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2208 2675
imp 2676 89
= 569 749
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 746 2682
imp 2683 89
= 112 749
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 746 2689
imp 2690 89
imp 2684 2691
imp 568 2692
all 2693
all 2694
imp 2695 89
imp 2677 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 421 2701
imp 2670 2702
imp 417 2703
all 2704
spec 608 1 987
spec 607 5 2706
spec 2705 112 2707
spec 2667 17 2708
mp 298 2709 987
mp 2625 2710 987
= 2399 17
imp 2712 89
all 2713
imp 2714 89
= 113 2398
imp 2716 89
all 2717
imp 2718 89
+ 576 127
= 128 2720
imp 2721 89
all 2722
imp 2723 89
+ 2720 1
= 2725 5
imp 2726 89
all 2727
imp 2728 89
imp 2729 692
imp 2724 2730
= 2453 17
imp 2732 89
all 2733
imp 2734 89
imp 108 2457
imp 2735 2736
all 2737
spec 125 17 987
spec 2738 2384 2739
spec 2731 5 2740
+ 17 252
= 2742 2384
spec 2717 252 987
+ 1 112
= 113 2745
spec 15 17 987
spec 2746 252 2747
mp 2743 2744 2748
intro 2749
mp 2719 2741 2750
mp 2715 2751 987
mp 117 2711 2752
+ 846 1
* 1071 5
s 2755
= 2754 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 569
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
= 169 780
imp 2770 89
all 2771
imp 2772 89
imp 1673 251
imp 2773 2774
all 2775
all 2776
imp 2777 89
imp 2769 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
spec 2784 1 987
imp 789 2613
imp 2433 2788
all 2789
all 2790
imp 2791 89
imp 2599 2792
imp 2793 89
spec 2579 17 987
mp 2599 987 987
= 722 747
imp 2797 89
all 2798
imp 2799 89
= 252 1567
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 1565 2805
imp 2806 89
= 127 1567
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 1565 2812
imp 2813 89
imp 2807 2814
imp 2800 2815
= 252 749
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 746 2821
imp 2822 89
imp 2684 2823
imp 2773 2824
all 2825
spec 2826 5 987
spec 2816 1 2827
mp 2433 2828 987
* 356 780
s 2830
= 7 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 5
= 1267 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 2807
imp 2800 2845
imp 1673 2684
imp 2773 2847
all 2848
spec 2849 5 987
spec 2846 1 2850
mp 2433 2851 987
mp 789 2852 987
mp 2606 2829 2853
intro 2854
intro 2855
gen 2856
gen 2857
mp 2791 2796 2858
intro 2859
mp 2794 2795 2860
intro 2861
mp 2581 2787 2862
intro 2863
intro 2864
mp 2617 987 987
intro 2866
intro 2867
mp 2619 987 2868
intro 2869
dne 2870
mp 2617 2865 2871
intro 2872
intro 2796
intro 2874
mp 2619 987 2875
intro 2876
dne 2877
mp 2599 2873 2878
intro 2879
mp 2620 2880 987
mp 2786 987 2881
intro 2882
gen 2883
mp 2622 2753 2884
intro 2885
dne 2886
mp 2584 987 2887
intro 2888
gen 2889
mp 2452 2555 2890
intro 2891
dne 2892
intro 2893
mp 2389 987 987
intro 2895
intro 2896
mp 2391 987 2897
intro 2898
dne 2899
mp 2389 2894 2900
intro 2901
mp 2383 987 987
intro 2903
intro 2904
mp 2391 987 2905
intro 2906
dne 2907
mp 2383 2902 2908
intro 2909
mp 2392 987 987
intro 2911
intro 2912
mp 2394 987 2913
intro 2914
dne 2915
mp 2392 2910 2916
intro 2917
mp 302 987 987
intro 2919
intro 2920
mp 2394 987 2921
intro 2922
dne 2923
mp 302 2918 2924
intro 2925
mp 2395 2926 987
mp 2446 987 2927
intro 2928
gen 2929
mp 2397 2414 2930
intro 2931
dne 2932
gen 2933
gen 2934
gen 2935
gen 2936
mp 773 2380 2937
intro 2938
= 169 127
imp 2940 89
all 2941
imp 2942 89
imp 756 2613
imp 2943 2944
all 2945
all 2946
imp 2947 89
all 2948
imp 2949 89
imp 337 2950
all 2951
= 25 17
imp 2953 89
all 2954
imp 2955 89
spec 2951 5 987
spec 92 5 987
mp 2956 2957 2958
intro 2959
= 169 618
imp 2961 89
all 2962
imp 2963 89
imp 2964 2944
all 2965
all 2966
imp 2967 89
all 2968
imp 2969 89
imp 480 2970
imp 2951 2971
all 2972
= 2 17
imp 2974 89
all 2975
imp 2976 89
imp 236 708
all 2978
all 2979
imp 2980 89
all 2981
imp 2982 89
imp 2977 2983
ind 2951
= 0 244
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 242 2990
imp 2991 89
imp 1193 2992
imp 236 2993
all 2994
all 2995
spec 2981 0 987
= 169 17
imp 2998 89
all 2999
imp 3000 89
spec 181 5 987
= 722 0
imp 3003 89
all 3004
imp 3005 89
imp 97 1546
imp 3006 3007
= 619 17
imp 3009 89
all 3010
imp 3011 89
= 619 5
imp 3013 89
all 3014
imp 3015 89
imp 108 3016
imp 3012 3017
all 3018
spec 125 6 987
spec 3019 0 3020
spec 3008 5 3021
mp 236 3022 987
spec 97 5 987
mp 2977 3023 3024
mp 3001 3002 3025
intro 3026
dne 3027
intro 3028
intro 3029
gen 3030
gen 3031
mp 2996 2997 3032
intro 3033
intro 3034
mp 2984 2985 3035
mp 337 987 987
imp 789 592
imp 938 3038
all 3039
all 3040
imp 3041 89
all 3042
imp 3043 89
imp 1574 89
all 3045
imp 756 89
all 3047
imp 3048 89
= 780 244
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 242 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
all 3059
spec 393 252 987
spec 3060 127 3061
spec 3049 5 3062
imp 1650 2691
imp 850 3064
all 3065
all 3066
imp 3067 89
all 3068
imp 3069 89
* 618 252
s 3071
= 169 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 17
= 5 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 2823 2691
imp 740 3086
all 3087
all 3088
imp 3089 89
imp 3085 3090
imp 3091 89
imp 3092 89
all 3093
= 289 252
imp 3095 89
all 3096
imp 3097 89
= 59 569
imp 3099 89
all 3100
imp 3101 89
imp 2461 3102
imp 302 3103
all 3104
* 620 569
s 3106
= 169 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 17
= 5 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
= 569 782
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 779 3125
imp 3126 89
= 112 782
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 779 3132
imp 3133 89
imp 3127 3134
imp 2433 3135
all 3136
all 3137
imp 3138 89
imp 3120 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 2461 3144
imp 3105 3145
imp 3098 3146
= 289 569
imp 3148 89
all 3149
imp 3150 89
= 59 576
imp 3152 89
all 3153
imp 3154 89
imp 337 3155
imp 302 3156
all 3157
= 5 2182
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 2181 3163
imp 3164 89
= 576 1643
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 1641 3170
imp 3171 89
= 112 1643
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 1641 3177
imp 3178 89
imp 3172 3179
imp 568 3180
all 3181
all 3182
imp 3183 89
imp 3165 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 2629 3189
imp 3158 3190
imp 3151 3191
all 3192
= 747 578
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 575 3198
imp 3199 89
imp 3200 592
imp 568 3201
all 3202
all 3203
imp 3204 89
imp 564 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 337 3210
imp 557 3211
imp 550 3212
all 3213
all 3214
spec 608 5 987
spec 3215 112 3216
spec 3193 17 3217
spec 3147 1 3218
mp 417 3219 987
= 8 576
imp 3221 89
all 3222
imp 3223 89
imp 3224 3102
imp 302 3225
spec 3226 1 987
mp 302 3227 987
= 128 569
imp 3229 89
all 3230
imp 3231 89
= 25 252
imp 3233 89
all 3234
imp 3235 89
imp 2457 108
imp 3236 3237
spec 125 1 987
spec 124 112 3239
spec 3238 252 3240
mp 421 3241 987
mp 3232 3242 987
mp 2629 3228 3243
intro 3244
intro 3245
gen 3246
mp 428 3220 3247
= 2480 127
imp 3249 89
all 3250
imp 3251 89
imp 2500 108
imp 1792 3253
spec 124 569 3239
spec 3254 112 3255
* 618 576
s 3257
= 7 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 5
= 747 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
= 8 747
imp 3272 89
all 3273
imp 3274 89
imp 3271 3275
= 8 780
imp 3277 89
all 3278
imp 3279 89
imp 789 3280
all 3281
= 8 1267
imp 3283 89
all 3284
imp 3285 89
imp 2170 3286
all 3287
all 3288
spec 613 569 987
spec 3289 252 3290
spec 3282 17 3291
spec 3276 1 3292
mp 1574 3293 987
mp 3224 3256 3294
mp 3252 3295 987
mp 421 3248 3296
imp 1673 3134
imp 1075 3298
all 3299
all 3300
imp 3301 89
all 3302
imp 3303 89
spec 3302 1 987
= 5 252
imp 3306 89
= 722 576
imp 3308 89
all 3309
imp 3310 89
= 569 2308
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 2307 3316
imp 3317 89
= 127 2308
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 2307 3323
imp 3324 89
imp 3318 3325
imp 3311 3326
= 252 1643
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 1641 3332
imp 3333 89
imp 3172 3334
imp 1479 3335
all 3336
spec 3337 5 987
spec 3327 1 3338
mp 740 3339 987
* 356 1267
s 3341
= 7 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 5
= 1319 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 3355 3318
imp 3311 3356
imp 1697 3172
imp 1479 3358
all 3359
spec 3360 5 987
spec 3357 1 3361
mp 740 3362 987
mp 1650 3363 987
mp 2823 3340 3364
intro 3365
= 25 569
imp 3367 89
all 3368
imp 3369 89
spec 1796 252 1797
spec 1803 252 1804
mp 850 3372 987
mp 3370 3371 3373
mp 3307 3374 987
mp 740 3366 3375
mp 2691 987 3376
intro 3377
* 6 747
s 3379
= 169 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 17
= 127 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
subst 1831 5 252 987 1833
* 846 780
s 3395
= 7 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 5
= 1267 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
* 1071 747
s 3410
= 7 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 5
= 127 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
= 619 3396
imp 3425 89
all 3426
imp 3427 89
+ 3401 127
= 1267 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
* 1071 1267
s 3437
= 2556 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 252
= 1319 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
= 7 3438
imp 3452 89
all 3453
imp 3454 89
+ 3443 5
= 1319 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
= 127 1
imp 3463 3464
imp 3451 3465
* 1126 1319
s 3467
= 169 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 17
= 1630 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 7 3468
imp 3482 89
all 3483
imp 3484 89
+ 3473 5
= 1630 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 104
imp 3481 3494
all 3495
* 356 1630
s 3497
= 169 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 17
= 1728 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
= 7 3498
imp 3512 89
all 3513
imp 3514 89
+ 3503 5
= 1728 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 104
imp 3511 3524
all 3525
all 3526
= 1749 519
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 517 3532
imp 3533 89
= 1749 674
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 673 3539
imp 3540 89
imp 3541 104
imp 3534 3542
all 3543
all 3544
all 3545
spec 687 780 987
spec 3546 747 3547
spec 3527 252 3548
spec 3496 112 3549
spec 3466 1 3550
mp 3436 3551 987
mp 3409 3552 987
subst 3424 112 1 3553 987
intro 3554
* 6 1267
s 3556
= 169 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 17
= 1319 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
= 1 569
refl 252
law 3572
subst 3571 252 5 3394 3573
subst 3570 5 252 3574 987
mp 3409 3555 3575
subst 3393 252 5 3394 3576
mp 2691 987 3577
intro 3578
mp 3307 3378 3579
intro 3580
dne 3581
intro 3582
intro 3583
gen 3584
gen 3585
mp 3067 3305 3586
intro 3587
intro 3588
mp 3089 987 987
intro 3590
intro 3591
mp 3091 987 3592
intro 3593
dne 3594
mp 3089 3589 3595
intro 3596
mp 3085 987 987
intro 3598
intro 3599
mp 3091 987 3600
intro 3601
dne 3602
mp 3085 3597 3603
intro 3604
mp 3092 3605 987
mp 3304 987 3606
intro 3607
gen 3608
mp 3094 3297 3609
intro 3610
dne 3611
mp 3070 987 3612
intro 3613
gen 3614
mp 3046 3063 3615
intro 3616
dne 3617
mp 3044 987 3618
intro 3619
gen 3620
mp 2949 3037 3621
intro 3622
dne 3623
intro 3624
= 25 168
imp 3626 89
all 3627
imp 3628 89
imp 186 108
imp 3629 3630
spec 124 193 3239
spec 3631 17 3632
spec 102 1 987
mp 102 3633 3634
mp 480 3635 987
mp 337 3625 3636
intro 3637
intro 3638
gen 3639
mp 2973 3036 3640
mp 2952 2960 3641
intro 3642
intro 3643
intro 3644
gen 3645
gen 3646
gen 3647
gen 3648
mp 721 2939 3649
intro 3650
+ 527 5
= 3652 252
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 673 3657
imp 3658 89
+ 527 17
= 3660 252
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 517 3665
imp 3666 89
= 722 3072
imp 3668 89
all 3669
imp 3670 89
* 3072 1
+ 3672 112
= 3673 569
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
= 7 3072
imp 3681 89
all 3682
imp 3683 89
+ 3672 5
= 3685 569
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
imp 3692 1793
imp 3680 3693
* 3107 1
+ 3695 17
= 3696 576
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3111 3701
imp 3702 89
= 7 3107
imp 3704 89
all 3705
imp 3706 89
+ 3695 5
= 3708 576
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 3715 104
imp 3703 3716
all 3717
= 644 747
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 643 3723
imp 3724 89
= 362 747
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 360 3730
imp 3731 89
imp 3732 104
imp 3725 3733
all 3734
all 3735
spec 663 127 987
spec 3736 237 3737
spec 3718 5 3738
spec 3694 1 3739
+ 3077 5
= 569 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3684 3746
imp 3747 89
imp 3748 3692
* 571 1
+ 3750 5
= 3751 576
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 575 3756
imp 3757 89
imp 585 3758
all 3759
= 747 244
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 242 3765
imp 3766 89
= 376 747
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 242 3772
imp 3773 89
imp 3767 3774
all 3775
all 3776
spec 668 127 987
spec 3777 112 3778
spec 3760 17 3779
spec 3749 5 3780
mp 526 3781 987
mp 3667 3740 3782
spec 3749 1 3780
mp 681 3784 987
mp 3659 3783 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
gen 3792
mp 688 3651 3793
intro 3794
mp 242 987 987
intro 3796
intro 3797
mp 250 987 3798
intro 3799
dne 3800
mp 242 987 3801
mp 248 987 987
intro 3803
intro 3804
mp 250 987 3805
intro 3806
dne 3807
spec 3662 1 987
* 485 5
+ 3810 17
= 3811 1
= 1 252
refl 127
law 3814
subst 3813 127 244 987 3815
= 3811 42
= 527 518
spec 66 238 987
spec 3818 1 3819
refl 376
law 3821
subst 3817 375 243 3820 3822
subst 3812 244 127 3816 3823
mp 377 3809 3824
intro 3825
mp 3664 987 3826
intro 3827
gen 3828
mp 247 3808 3829
intro 3830
dne 3831
mp 380 3802 3832
intro 3833
intro 3834
gen 3835
gen 3836
gen 3837
gen 3838
mp 669 3795 3839
intro 3840
imp 630 89
all 3842
= 112 17
+ 625 17
= 626 3845
+ 1 127
= 3847 2745
= 127 112
imp 3848 3849
+ 1 252
= 3851 13
= 252 5
imp 3852 3853
all 3854
spec 46 112 987
spec 3855 17 3856
spec 3850 625 3857
* 620 17
+ 3859 127
= 3860 1
= 569 1
* 620 1
+ 3863 112
+ 3859 112
= 3864 3865
= 1 5
imp 337 1793
imp 121 3868
spec 214 5 987
spec 3869 1 3870
= 722 620
imp 3872 89
all 3873
imp 3874 89
= 619 846
imp 3876 89
all 3877
imp 3878 89
+ 2415 112
= 3880 569
+ 3863 127
= 3882 569
imp 3883 204
imp 3881 3884
imp 3879 3885
= 2556 1071
imp 3887 89
all 3888
imp 3889 89
+ 2557 127
= 3891 576
* 846 1
+ 3893 252
= 3894 576
imp 3895 204
imp 3892 3896
imp 3890 3897
all 3898
= 2754 1126
imp 3900 89
all 3901
imp 3902 89
+ 2755 252
= 3904 747
* 1071 1
+ 3906 17
= 3907 747
imp 3908 204
imp 3905 3909
imp 3903 3910
all 3911
all 3912
= 619 1222
imp 3914 89
all 3915
imp 3916 89
* 1126 5
+ 3918 112
= 3919 780
* 1126 1
+ 3921 17
= 3922 780
imp 3923 204
imp 3920 3924
imp 3917 3925
all 3926
all 3927
all 3928
= 626 1267
= 629 1267
imp 3931 204
imp 3930 3932
imp 624 3933
all 3934
all 3935
all 3936
all 3937
spec 638 252 987
spec 3938 127 3939
spec 3929 17 3940
spec 3913 112 3941
spec 3899 1 3942
spec 3886 5 3943
mp 3875 3944 987
mp 630 3945 987
mp 627 3946 987
mp 108 3871 3947
= 2556 846
imp 3949 89
all 3950
imp 3951 89
= 3860 569
= 3864 569
imp 3954 337
imp 3953 3955
imp 3952 3956
= 2754 1071
imp 3958 89
all 3959
imp 3960 89
+ 2557 252
= 3962 576
+ 3893 127
= 3964 576
imp 3965 204
imp 3963 3966
imp 3961 3967
all 3968
= 1866 1126
imp 3970 89
all 3971
imp 3972 89
+ 2755 569
= 3974 747
imp 3975 3909
imp 3973 3976
all 3977
all 3978
spec 3929 112 3940
spec 3979 17 3980
spec 3969 5 3981
spec 3957 1 3982
mp 624 3983 987
mp 627 3984 987
mp 630 3985 987
mp 204 3948 3986
subst 1831 5 1 3987 1833
refl 1
law 3989
subst 3867 1 5 3988 3990
refl 3845
law 3992
subst 3866 5 1 3991 3993
= 1 3880
refl 629
law 3996
subst 3995 629 252 987 3997
subst 3862 629 3845 3994 3998
subst 3861 252 3845 3999 987
mp 3846 3858 4000
mp 3844 987 4001
intro 4002
gen 4003
mp 3843 987 4004
intro 4005
dne 4006
mp 37 987 4007
intro 4008
gen 4009
mp 647 987 4010
intro 4011
dne 4012
intro 4013
mp 655 987 987
intro 4015
intro 4016
mp 657 987 4017
intro 4018
dne 4019
mp 655 4014 4020
intro 4021
mp 360 987 987
intro 4023
intro 4024
mp 657 987 4025
intro 4026
dne 4027
mp 360 4022 4028
intro 4029
mp 658 4030 987
intro 4031
mp 648 987 987
intro 4033
intro 4034
mp 650 987 4035
intro 4036
dne 4037
mp 648 4032 4038
intro 4039
mp 643 987 987
intro 4041
intro 4042
mp 650 987 4043
intro 4044
dne 4045
mp 643 4040 4046
intro 4047
mp 651 4048 987
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 664 3841 4055
intro 4056
s 3860
+ 4058 1
= 4059 3860
imp 4060 89
all 4061
imp 4062 89
spec 181 626 987
+ 3880 1
= 4065 3860
imp 4066 89
all 4067
imp 4068 89
= 4059 3880
imp 4070 89
all 4071
imp 4072 89
* 846 112
+ 4074 252
s 4075
+ 4076 1
* 846 17
+ 4078 127
= 4077 4079
imp 4080 89
all 4081
imp 4082 89
+ 4079 1
= 4084 5
imp 4085 89
all 4086
imp 4087 89
= 4077 5
imp 4089 89
all 4090
imp 4091 89
imp 4088 4092
imp 4083 4093
* 1071 127
+ 4095 569
s 4096
+ 4097 1
= 4098 17
imp 4099 89
all 4100
imp 4101 89
= 4098 5
imp 4103 89
all 4104
imp 4105 89
imp 108 4106
imp 4102 4107
all 4108
s 626
spec 125 4110 987
spec 4109 629 4111
spec 4094 626 4112
+ 3859 620
+ 4114 1
= 4115 3880
imp 4116 89
all 4117
imp 4118 89
= 4059 4114
imp 4120 89
all 4121
imp 4122 89
+ 4074 846
= 4077 4124
imp 4125 89
all 4126
imp 4127 89
+ 4124 1
= 4129 5
imp 4130 89
all 4131
imp 4132 89
imp 4133 4092
imp 4128 4134
+ 625 618
spec 4109 4136 4111
spec 4135 629 4137
+ 3859 618
+ 4139 1
= 4140 4114
imp 4141 89
all 4142
imp 4143 89
= 4059 4139
imp 4145 89
all 4146
imp 4147 89
+ 4074 620
= 4077 4149
imp 4150 89
all 4151
imp 4152 89
+ 4149 1
= 4154 5
imp 4155 89
all 4156
imp 4157 89
imp 4158 4092
imp 4153 4159
+ 625 356
spec 4109 4161 4111
spec 4160 4136 4162
= 4110 4161
= 4058 1
imp 4165 4092
spec 110 4110 987
spec 4166 4161 4167
= 1 4139
addS 625 112
law 4170
refl 4161
law 4172
subst 4169 4161 4110 4171 4173
mp 4164 4168 4174
mp 4148 4163 4175
+ 3859 1
= 4177 3859
imp 4178 89
all 4179
imp 4180 89
+ 4074 1
= 4182 4074
imp 4183 89
all 4184
imp 4185 89
= 2556 5
imp 4187 89
all 4188
imp 4189 89
+ 4074 5
= 4154 4191
imp 4192 89
all 4193
imp 4194 89
imp 4190 4195
imp 4186 4196
+ 4095 1
= 4198 4095
imp 4199 89
all 4200
imp 4201 89
+ 4095 17
+ 4203 1
+ 4095 5
= 4204 4205
imp 4206 89
all 4207
imp 4208 89
imp 108 4209
imp 4202 4210
all 4211
+ 1980 1
= 4213 112
imp 4214 89
all 4215
imp 4216 89
+ 1980 17
+ 4218 1
= 4219 135
imp 4220 89
all 4221
imp 4222 89
imp 108 4223
imp 4217 4224
all 4225
all 4226
spec 144 625 987
spec 4227 625 4228
spec 4212 356 4229
spec 4197 618 4230
spec 92 625 987
mp 4181 4231 4232
mp 624 4233 987
mp 4144 4176 4234
mp 4123 4138 4235
+ 2415 1
= 4237 3880
imp 4238 89
all 4239
imp 4240 89
= 4115 2415
imp 4242 89
all 4243
imp 4244 89
= 4129 4078
imp 4246 89
all 4247
imp 4248 89
+ 4078 1
= 4250 5
imp 4251 89
all 4252
imp 4253 89
imp 4254 4133
imp 4249 4255
+ 4095 1071
+ 4257 1
= 4258 17
imp 4259 89
all 4260
imp 4261 89
= 4258 5
imp 4263 89
all 4264
imp 4265 89
imp 108 4266
imp 4262 4267
all 4268
spec 125 4136 987
spec 4269 628 4270
spec 4256 629 4271
* 620 168
+ 4273 1
= 4274 2415
imp 4275 89
all 4276
imp 4277 89
= 4115 4273
imp 4279 89
all 4280
imp 4281 89
* 846 356
= 4129 4283
imp 4284 89
all 4285
imp 4286 89
+ 4283 1
= 4288 5
imp 4289 89
all 4290
imp 4291 89
imp 4292 4133
imp 4287 4293
* 618 6
spec 4269 4295 4270
spec 4294 628 4296
= 4136 4295
= 4114 1
imp 4299 4133
spec 110 4136 987
spec 4300 4295 4301
= 1 4273
mulS 618 5
law 4304
refl 4295
law 4306
subst 4303 4295 4136 4305 4307
mp 4298 4302 4308
mp 4282 4297 4309
= 2556 620
imp 4311 89
all 4312
imp 4313 89
= 2754 846
imp 4315 89
all 4316
imp 4317 89
= 4288 2557
imp 4319 89
all 4320
imp 4321 89
imp 1546 4322
imp 4318 4323
= 1866 1071
imp 4325 89
all 4326
imp 4327 89
* 1071 17
+ 4329 1
= 4330 2755
imp 4331 89
all 4332
imp 4333 89
imp 108 4334
imp 4328 4335
all 4336
= 1879 112
imp 4338 89
all 4339
imp 4340 89
* 1126 17
+ 4342 1
= 4343 148
imp 4344 89
all 4345
imp 4346 89
imp 108 4347
imp 4341 4348
all 4349
all 4350
spec 157 618 987
spec 4351 618 4352
spec 4337 6 4353
spec 4324 1 4354
spec 92 618 987
mp 4314 4355 4356
mp 186 4357 987
mp 4278 4310 4358
mp 4245 4272 4359
= 629 629
spec 4239 17 987
mp 4361 4362 3997
intro 4363
mp 4241 4360 4364
mp 4119 4236 4365
mp 4073 4113 4366
= 629 626
= 3880 1
imp 4369 4088
spec 110 629 987
spec 4370 626 4371
= 1 3860
refl 626
law 4374
subst 4373 626 252 987 4375
subst 4369 252 626 4376 987
mp 4368 4372 4377
mp 4069 4367 4378
mp 4063 4064 4379
intro 4380
imp 204 89
spec 616 1 987
spec 615 5 4383
mp 4382 4384 987
mp 186 4381 4385
intro 4386
dne 4387
intro 4388
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
gen 4394
gen 4395
gen 4396
mp 639 4057 4397
intro 4398
imp 3867 89
spec 210 1 987
spec 209 5 4401
imp 345 337
spec 206 5 987
spec 4403 1 4404
mp 200 4405 987
mp 204 4402 4406
imp 1793 121
spec 110 5 987
spec 4408 1 4409
subst 3867 1 5 987 3990
mp 104 4410 4411
mp 108 987 4412
intro 4413
mp 4400 4407 4414
intro 4415
gen 4416
gen 4417
mp 617 4399 4418
intro 4419
+ 5 243
= 4421 127
spec 3234 243 987
* 5 485
+ 17 4424
= 4425 1
= 25 42
spec 15 5 987
spec 4427 243 4428
subst 4426 244 127 3816 4429
mp 4422 4423 4430
intro 4431
mp 3236 987 4432
intro 4433
gen 4434
mp 247 3808 4435
intro 4436
dne 4437
intro 4438
gen 4439
gen 4440
gen 4441
gen 4442
mp 614 4420 4443
intro 4444
= 7 127
imp 4446 89
all 4447
imp 4448 89
* 6 252
s 4450
* 4451 1
* 3072 17
s 4453
= 4452 4454
imp 4455 89
all 4456
imp 4457 89
imp 4449 4458
all 4459
imp 4460 89
all 4461
imp 204 425
imp 302 4463
all 4464
* 6 569
s 4466
* 4467 1
* 1561 17
s 4469
= 4468 4470
imp 4471 89
all 4472
imp 4473 89
imp 480 4474
all 4475
imp 4476 89
all 4477
imp 4478 89
imp 4465 4479
imp 417 4480
spec 499 17 987
spec 4481 5 4482
mp 550 4483 987
mp 557 4484 987
+ 3077 112
= 5 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 3671 4491
imp 4492 89
imp 756 2691
imp 740 4494
all 4495
all 4496
imp 4497 89
imp 4493 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
s 3810
* 484 252
+ 4505 17
* 4504 4506
+ 252 4507
= 4508 519
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 517 4513
imp 4514 89
* 3107 112
s 4516
* 3106 576
+ 4518 127
* 4517 4519
+ 576 4520
= 4521 578
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 575 4526
imp 4527 89
imp 585 4528
imp 568 4529
all 4530
all 4531
imp 4532 89
imp 4515 4533
imp 4534 89
s 375
* 237 127
+ 4537 5
* 4536 4538
+ 127 4539
spec 4501 4540 987
= 25 484
imp 4542 89
all 4543
imp 4544 89
imp 121 1802
spec 175 5 987
spec 4546 237 4547
= 128 484
imp 4549 89
all 4550
imp 4551 89
= 25 127
imp 4553 89
all 4554
imp 4555 89
= 113 252
imp 4557 89
all 4558
imp 4559 89
imp 2457 121
imp 4560 4561
= 128 17
imp 4563 89
all 4564
imp 4565 89
imp 108 692
imp 4566 4567
all 4568
spec 125 5 987
spec 4569 112 4570
spec 4562 237 4571
mp 4556 4572 987
+ 1436 1
= 4574 484
imp 4575 89
all 4576
imp 4577 89
= 128 1436
imp 4579 89
all 4580
imp 4581 89
* 51 252
= 2453 4583
imp 4584 89
all 4585
imp 4586 89
+ 4583 1
= 4588 5
imp 4589 89
all 4590
imp 4591 89
imp 4592 2457
imp 4587 4593
= 2465 17
imp 4595 89
all 4596
imp 4597 89
imp 108 2469
imp 4598 4599
all 4600
spec 125 112 987
spec 4601 1413 4602
spec 4594 237 4603
= 112 1413
imp 3464 2457
spec 110 112 987
spec 4606 1413 4607
= 1 1436
spec 56 112 987
refl 1413
law 4611
subst 4609 1413 112 4610 4612
mp 4605 4608 4613
mp 4582 4604 4614
= 128 127
imp 4616 89
all 4617
imp 4618 89
= 289 356
imp 4620 89
all 4621
imp 4622 89
= 289 618
imp 4624 89
all 4625
imp 4626 89
= 4588 625
imp 4628 89
all 4629
imp 4630 89
imp 2457 4631
imp 4627 4632
= 289 620
imp 4634 89
all 4635
imp 4636 89
+ 1451 1
= 4638 2415
imp 4639 89
all 4640
imp 4641 89
imp 108 4642
imp 4637 4643
all 4644
= 4638 148
imp 4646 89
all 4647
imp 4648 89
imp 108 4649
imp 550 4650
all 4651
all 4652
spec 157 51 987
spec 4653 168 4654
spec 4645 112 4655
spec 4633 112 4656
spec 293 17 987
mp 4623 4657 4658
spec 92 112 987
mp 4619 4659 4660
mp 4578 4615 4661
mp 4552 4573 4662
mp 4545 4548 4663
mp 517 987 4664
* 1 4538
+ 4666 127
* 4667 238
+ 4668 5
= 4540 4669
spec 4510 4667 987
s 527
* 4672 4506
+ 252 4673
* 1 4506
+ 4675 252
* 4676 485
+ 4677 17
= 4674 4678
s 3672
* 3071 569
+ 4681 5
* 4680 4682
+ 569 4683
* 1 4682
+ 4685 569
* 4686 3072
+ 4687 5
= 4684 4688
all 4689
s 3695
* 3106 17
+ 4692 5
* 4691 4693
+ 17 4694
* 1 4693
+ 4696 17
* 4697 3107
+ 4698 5
= 4695 4699
all 4700
all 4701
spec 512 237 987
spec 4702 127 4703
spec 4690 5 4704
spec 4679 1 4705
mp 4670 4671 4706
intro 4707
mp 4512 4665 4708
intro 4709
mp 4515 987 4710
= 3750 4520
imp 4712 89
all 4713
imp 4714 89
* 2145 1
= 4716 5
imp 4717 89
all 4718
imp 4719 89
+ 747 5
= 4721 2182
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 2181 4726
imp 4727 89
imp 4720 4728
imp 2189 4729
+ 4681 112
* 4454 4731
= 169 2191
imp 4733 89
all 4734
imp 4735 89
+ 2196 17
= 780 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
* 2191 1
= 4745 5
imp 4746 89
all 4747
imp 4748 89
+ 780 5
= 4750 4737
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4736 4755
imp 4756 89
imp 4749 4757
imp 4744 4758
all 4759
= 169 2831
imp 4761 89
all 4762
imp 4763 89
+ 2836 17
= 1267 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
* 2831 1
= 4773 5
imp 4774 89
all 4775
imp 4776 89
+ 1267 5
= 4778 4765
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4764 4783
imp 4784 89
imp 4777 4785
imp 4772 4786
all 4787
all 4788
= 1319 519
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 517 4794
imp 4795 89
+ 1319 5
= 4797 519
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 517 4802
imp 4803 89
imp 531 4804
imp 4796 4805
all 4806
all 4807
all 4808
spec 545 569 987
spec 4809 252 4810
spec 4789 5 4811
spec 4760 1 4812
spec 4730 4732 4813
mp 585 4814 987
= 3750 4517
imp 4816 89
all 4817
imp 4818 89
* 846 576
s 4820
* 4821 127
s 4822
= 4716 4823
imp 4824 89
all 4825
imp 4826 89
* 4823 5
= 4716 4828
imp 4829 89
all 4830
imp 4831 89
imp 4827 4832
= 4745 17
imp 4834 89
all 4835
imp 4836 89
= 4745 69
imp 4838 89
all 4839
imp 4840 89
imp 4837 4841
all 4842
spec 322 4451 987
spec 4843 4454 4844
spec 4833 4731 4845
= 7 569
imp 4847 89
all 4848
imp 4849 89
* 6 576
s 4851
* 4852 1
= 4853 4823
imp 4854 89
all 4855
imp 4856 89
imp 4850 4857
spec 4858 5 987
mp 568 4859 987
mp 4819 4846 4860
mp 4715 4815 4861
intro 4862
intro 4863
gen 4864
gen 4865
mp 4532 4711 4866
intro 4867
mp 4535 4541 4868
intro 4869
mp 4503 987 4870
intro 4871
gen 4872
mp 4462 4485 4873
intro 4874
dne 4875
intro 4876
intro 4877
intro 4878
gen 4879
gen 4880
gen 4881
gen 4882
mp 609 4445 4883
intro 4884
mp 517 987 987
intro 4886
intro 4887
mp 525 987 4888
intro 4889
dne 4890
mp 517 987 4891
mp 523 987 987
intro 4893
intro 4894
mp 525 987 4895
intro 4896
dne 4897
+ 569 17
= 4899 4486
imp 4900 89
all 4901
imp 4902 89
= 3672 17
imp 4904 89
all 4905
+ 576 112
+ 3112 127
= 4907 4908
imp 4909 89
all 4910
imp 4911 89
* 8 3072
+ 4913 112
= 4899 4914
spec 4910 8 987
* 18 3107
+ 4917 127
= 2745 4918
* 5 3072
+ 4920 112
= 1 576
refl 569
law 4923
subst 4922 569 4921 987 4924
* 17 3107
+ 4926 127
+ 4927 1
= 4928 4918
= 1 112
* 3107 5
= 1 4931
refl 3672
law 4933
subst 4932 3672 17 987 4934
refl 17
law 4936
subst 4930 17 3672 4935 4937
+ 4927 4931
= 4939 1
* 127 252
* 1 4941
* 1 252
* 5 4941
+ 253 112
+ 4944 4945
+ 5 4946
+ 4943 4947
+ 4942 4948
+ 1 4949
= 1 4918
= 4918 1
+ 4944 253
+ 5 4953
+ 4943 4954
+ 4942 4955
+ 1 4956
+ 4957 112
* 252 569
* 5 4959
* 5 569
* 17 4959
* 17 569
+ 4962 4963
+ 17 4964
+ 4961 4965
+ 4960 4966
+ 5 4967
+ 4968 127
= 4969 1
+ 4956 112
+ 1 4971
+ 4967 127
+ 5 4973
= 4974 8
= 4973 1
+ 4955 112
+ 4942 4977
+ 4966 127
+ 4960 4979
+ 4960 1
= 4980 4981
= 4979 1
+ 4954 112
+ 4943 4984
+ 4965 127
+ 4961 4986
+ 4961 1
= 4987 4988
= 4986 1
+ 4953 112
+ 5 4991
+ 4964 127
+ 17 4993
= 4994 25
+ 4964 1
+ 4963 1
+ 4962 4997
= 4996 4998
* 569 576
* 112 5000
+ 5001 5
+ 5002 1
+ 5001 8
= 5003 5004
all 5005
spec 23 4944 987
spec 5006 253 5007
spec 4999 112 5008
refl 4992
law 5010
subst 4995 4991 4946 5009 5011
+ 4965 1
+ 17 4996
= 5013 5014
+ 112 8
= 159 5016
all 5017
spec 23 5 987
spec 5018 4953 5019
spec 5015 112 5020
subst 4990 4992 4947 5012 5021
refl 4985
law 5023
subst 4989 4984 4947 5022 5024
+ 4966 1
+ 4961 5013
= 5026 5027
* 17 576
+ 5029 5
+ 5030 1
+ 5029 8
= 5031 5032
all 5033
spec 23 4943 987
spec 5034 4954 5035
spec 5028 112 5036
subst 4983 4985 4948 5025 5037
refl 4978
law 5039
subst 4982 4977 4948 5038 5040
+ 4967 1
+ 4960 5026
= 5042 5043
* 17 5000
+ 5045 5
+ 5046 1
+ 5045 8
= 5047 5048
all 5049
spec 23 4942 987
spec 5050 4955 5051
spec 5044 112 5052
subst 4976 4978 4949 5041 5053
refl 4972
law 5055
subst 4975 4971 4949 5054 5056
+ 4968 1
+ 5 5042
= 5058 5059
spec 23 1 987
spec 22 4956 5061
spec 5060 112 5062
subst 4970 4972 4950 5057 5063
= 4918 3847
= 4917 1
+ 4941 252
+ 51 5067
* 13 5068
+ 5 17
+ 4959 569
+ 51 5071
* 5070 5072
= 5073 1
+ 4942 4943
+ 1 5075
+ 5076 4954
+ 4960 4961
+ 5 5078
+ 5079 4965
= 5080 1
+ 5075 4954
+ 1 5082
+ 5078 4965
+ 5 5084
= 5085 8
+ 5078 1
+ 4960 4988
= 5087 5088
spec 5050 4943 5051
spec 5089 4954 5090
refl 5083
law 5092
subst 5086 5082 4956 5091 5093
+ 5079 1
+ 5 5087
= 5095 5096
spec 22 5075 5061
spec 5097 4954 5098
subst 5081 5083 4957 5094 5099
* 1 5068
* 5 5068
+ 5101 5102
* 5 5072
* 17 5072
+ 5104 5105
= 5106 1
+ 5076 5102
+ 5079 5105
= 5109 5095
= 5105 1
* 5 5067
+ 889 5112
* 17 51
* 17 5071
+ 5114 5115
= 5116 1
+ 5 5112
+ 17 5115
= 5119 25
+ 4959 1
* 17 5121
+ 4962 70
= 5122 5123
* 112 8
+ 148 311
= 5125 5126
all 5127
spec 74 5 987
spec 5128 4941 5129
spec 5124 252 5130
refl 5118
law 5132
subst 5120 5112 4953 5131 5133
+ 1 5115
= 5116 5135
spec 53 5 987
refl 5113
law 5138
subst 5136 889 5 5137 5139
subst 5117 5118 4954 5134 5140
* 17 289
+ 5114 70
= 5142 5143
spec 5128 51 5129
spec 5144 5067 5145
subst 5111 5113 4954 5141 5146
refl 5108
law 5148
subst 5110 5102 4954 5147 5149
+ 1 5105
= 5106 5151
= 5104 1
* 1 5067
+ 52 5154
* 5 5071
+ 889 5156
= 5157 1
+ 1 5154
+ 5 5156
= 5160 8
* 5 5121
+ 4960 59
= 5162 5163
spec 74 1 987
spec 73 4941 5165
spec 5164 252 5166
refl 5159
law 5168
subst 5161 5154 5075 5167 5169
+ 1 5156
= 5157 5171
spec 53 1 987
refl 5155
law 5174
subst 5172 52 1 5173 5175
subst 5158 5159 5076 5170 5176
* 5 289
+ 889 59
= 5178 5179
spec 73 51 5165
spec 5180 5067 5181
subst 5153 5155 5076 5177 5182
refl 5103
law 5184
subst 5152 5101 5076 5183 5185
subst 5107 5108 5077 5150 5186
* 5070 1
+ 59 70
= 5188 5189
spec 80 1 987
spec 79 5 5191
spec 5190 5068 5192
subst 5074 5103 5077 5187 5193
subst 5074 5077 4957 5100 5194
* 13 3072
* 5070 3107
= 5197 5188
= 3107 1
+ 5067 51
+ 5071 51
= 5201 1
+ 51 252
+ 4941 5203
+ 4959 289
+ 51 5121
= 5205 5206
+ 5000 8
+ 5000 1
+ 5 5209
= 5208 5210
all 5211
spec 34 4941 987
spec 5212 51 5213
spec 5207 252 5214
+ 252 51
+ 4941 5216
+ 569 51
+ 4959 5218
= 5219 5121
+ 1 569
= 2465 5221
spec 15 252 987
spec 5222 51 5223
refl 5217
law 5225
subst 5220 5216 5203 5224 5226
+ 5071 1
+ 4959 2465
= 5228 5229
+ 5000 5
+ 5231 1
= 5232 5208
all 5233
spec 23 4941 987
spec 5234 252 5235
spec 5230 51 5236
subst 5202 5217 5204 5227 5237
subst 5202 5204 5068 5215 5238
s 5067
= 1 5201
+ 5067 0
s 5242
+ 5071 0
s 5244
= 5245 193
add0 5067
law 5247
refl 5243
law 5249
subst 5246 5242 5067 5248 5250
addS 5067 0
law 5252
subst 5202 5243 5240 5251 5253
refl 5200
law 5255
subst 5241 5200 5240 5254 5256
= 3107 193
= 3106 1
+ 51 127
* 5260 252
* 5203 569
= 5262 1
+ 252 4941
spec 5222 4941 5223
+ 4583 4941
* 51 569
+ 5267 4959
+ 1 4959
= 5268 5269
spec 56 252 987
refl 5266
law 5272
subst 5270 4583 252 5271 5273
* 5203 1
* 252 1
+ 55 5276
= 5275 5277
+ 51 5
* 5279 1
+ 55 59
= 5280 5281
all 5282
spec 80 51 987
spec 5283 127 5284
spec 5278 252 5285
subst 5263 5266 5264 5274 5286
subst 5263 5264 5067 5265 5287
* 1 569
= 3106 5289
= 620 1
+ 127 51
= 2453 3851
spec 15 127 987
spec 5293 51 5294
= 1 5216
= 5216 1
+ 127 0
s 5298
+ 252 0
s 5300
= 5301 193
add0 127
law 5303
refl 5299
law 5305
subst 5302 5298 127 5304 5306
addS 127 0
law 5308
subst 5297 5299 618 5307 5309
refl 5292
law 5311
subst 5296 5292 618 5310 5312
subst 5291 5292 5260 5295 5313
refl 3071
law 5315
subst 5290 618 5260 5314 5316
subst 5259 5261 5067 5288 5317
refl 3072
law 5319
subst 5258 3071 5067 5318 5320
subst 5199 5240 5200 5257 5321
subst 5199 5200 5068 5239 5322
refl 5196
law 5324
subst 5198 3072 5068 5323 5325
= 4917 3112
spec 4427 1 4428
refl 4913
law 5329
subst 5327 8 13 5328 5330
subst 5066 5196 5069 5326 5331
subst 5066 5069 4957 5195 5332
refl 4914
law 5334
subst 5065 4913 4957 5333 5335
subst 4952 4958 4950 5064 5336
subst 4951 4914 4950 5337 5335
+ 4947 5076
+ 4963 127
+ 4962 5340
+ 17 5341
+ 5342 5079
= 5343 1
+ 4943 4946
+ 4942 5345
+ 1 5346
+ 5 5347
+ 4961 5341
+ 4960 5349
+ 5 5350
+ 17 5351
= 5352 1
+ 5 5346
+ 1 5354
+ 17 5350
+ 5 5356
= 5357 8
= 5356 1
+ 5 5345
+ 4942 5360
+ 17 5349
+ 4960 5362
= 5363 4981
+ 17 4988
+ 4961 25
= 5365 5366
+ 5 113
= 5016 5368
all 5369
spec 34 5 987
spec 5370 4943 5371
spec 5367 4946 5372
refl 5361
law 5374
subst 5364 5360 4948 5373 5375
+ 17 4981
+ 4960 25
= 5377 5378
spec 5370 4942 5371
spec 5379 5345 5380
subst 5359 5361 4949 5376 5381
refl 5355
law 5383
subst 5358 5354 4949 5382 5384
spec 5370 1 5371
spec 32 5346 5386
subst 5353 5355 4950 5385 5387
+ 4946 5076
+ 5 5389
+ 5341 5079
+ 17 5391
= 5392 25
= 5391 1
+ 4943 4945
+ 4942 5395
+ 1 5396
+ 4944 5397
+ 4961 5340
+ 4960 5399
+ 5 5400
+ 4962 5401
= 5402 1
+ 4944 5396
+ 1 5404
+ 4962 5400
+ 5 5406
= 5407 8
= 5406 1
+ 4944 5395
+ 4942 5410
+ 4962 5399
+ 4960 5412
= 5413 4981
+ 4962 4988
+ 4962 1
+ 4961 5416
= 5415 5417
+ 5001 1
+ 5 5419
= 5004 5420
all 5421
spec 34 4944 987
spec 5422 4943 5423
spec 5418 4945 5424
refl 5411
law 5426
subst 5414 5410 5345 5425 5427
+ 4962 4981
+ 4960 5416
= 5429 5430
spec 5422 4942 5423
spec 5431 5395 5432
subst 5409 5411 5346 5428 5433
refl 5405
law 5435
subst 5408 5404 5346 5434 5436
+ 4962 8
+ 5 5416
= 5438 5439
spec 5422 1 5423
spec 5440 5396 5441
subst 5403 5405 5347 5437 5442
+ 4945 5076
+ 4944 5444
+ 5340 5079
+ 4962 5446
= 5447 5416
= 5446 1
+ 4943 112
+ 4942 5450
+ 1 5451
+ 253 5452
+ 4961 127
+ 4960 5454
+ 5 5455
+ 4963 5456
= 5457 1
+ 253 5451
+ 1 5459
+ 4963 5455
+ 5 5461
= 5462 8
= 5461 1
+ 253 5450
+ 4942 5465
+ 4963 5454
+ 4960 5467
= 5468 4981
+ 4963 4988
+ 4961 4997
= 5470 5471
* 112 576
+ 5473 8
+ 5473 1
+ 5 5475
= 5474 5476
all 5477
spec 34 253 987
spec 5478 4943 5479
spec 5472 112 5480
refl 5466
law 5482
subst 5469 5465 5395 5481 5483
+ 4963 4981
+ 4960 4997
= 5485 5486
spec 5478 4942 5479
spec 5487 5450 5488
subst 5464 5466 5396 5484 5489
refl 5460
law 5491
subst 5463 5459 5396 5490 5492
+ 4963 8
+ 5 4997
= 5494 5495
spec 5478 1 5479
spec 5496 5451 5497
subst 5458 5460 5397 5493 5498
+ 112 5076
+ 253 5500
+ 127 5079
+ 4963 5502
= 5503 4997
= 5502 1
+ 112 5075
+ 1 5506
+ 127 5078
+ 5 5508
= 5509 8
= 5508 1
+ 112 4943
+ 4942 5512
+ 127 4961
+ 4960 5514
= 5515 4981
= 128 3847
spec 15 112 987
spec 5517 4943 5518
refl 5513
law 5520
subst 5516 5512 5450 5519 5521
+ 127 4981
+ 4960 128
= 5523 5524
+ 252 8
+ 5 2453
= 5526 5527
all 5528
spec 34 112 987
spec 5529 4942 5530
spec 5525 4943 5531
subst 5511 5513 5451 5522 5532
refl 5507
law 5534
subst 5510 5506 5451 5533 5535
+ 127 8
+ 5 128
= 5537 5538
spec 5529 1 5530
spec 5539 5075 5540
subst 5505 5507 5452 5536 5541
refl 5501
law 5543
subst 5504 5500 5452 5542 5544
+ 5340 1
+ 4963 128
= 5546 5547
+ 5473 5
+ 5549 1
= 5550 5474
all 5551
spec 23 253 987
spec 5552 112 5553
spec 5548 5076 5554
subst 5449 5501 5453 5545 5555
subst 5449 5453 5397 5499 5556
refl 5445
law 5558
subst 5448 5444 5397 5557 5559
+ 5341 1
+ 4962 5546
= 5561 5562
spec 5006 4945 5007
spec 5563 5076 5564
subst 5394 5445 5398 5560 5565
subst 5394 5398 5347 5443 5566
refl 5390
law 5568
subst 5393 5389 5347 5567 5569
+ 5342 1
+ 17 5561
= 5571 5572
spec 5018 4946 5019
spec 5573 5076 5574
subst 5344 5390 5348 5570 5575
subst 5344 5348 4950 5388 5576
+ 4947 3672
+ 5342 4931
= 5579 5571
= 4931 1
* 5068 1
* 5072 5
= 5583 1
* 5067 1
+ 55 5585
* 5071 5
+ 218 5587
= 5588 1
+ 1 5585
+ 5 5587
= 5591 8
= 5587 1
* 4941 1
+ 5594 5276
* 4959 5
* 569 5
+ 5596 5597
= 5598 1
+ 4942 5276
+ 4960 5597
= 5601 4981
* 569 1
= 5603 5289
spec 66 252 987
spec 5604 1 5605
refl 5600
law 5607
subst 5602 5276 4943 5606 5608
+ 1 5597
= 5598 5610
= 5596 1
* 127 4943
* 252 4961
= 5614 1
* 1 127
* 5616 252
* 253 1
* 5 5276
= 5618 5619
spec 86 1 987
spec 85 127 5621
spec 5620 252 5622
* 127 1
* 5624 252
* 252 5
* 5626 569
= 5627 5289
= 5276 4943
spec 66 127 987
spec 5629 1 5630
refl 5625
law 5632
subst 5628 5624 5616 5631 5633
= 1 5627
* 5626 1
* 252 59
= 5636 5637
* 5597 1
* 569 59
= 5639 5640
all 5641
spec 86 127 987
spec 5642 1 5643
spec 5638 252 5644
subst 5635 5625 5613 5645 5633
subst 5615 5625 5617 5634 5646
subst 5615 5617 4942 5623 5647
* 127 5276
* 252 5597
= 5650 5276
refl 5649
law 5652
subst 5651 5276 4943 5606 5653
* 4959 1
* 252 5603
= 5655 5656
spec 5642 252 5643
spec 5657 1 5658
subst 5612 5649 5613 5654 5659
subst 5612 5613 4942 5648 5660
refl 5595
law 5662
subst 5611 5594 4942 5661 5663
subst 5599 5600 5075 5609 5664
* 5071 1
+ 5655 5603
= 5666 5667
* 5231 1
* 5000 1
+ 5670 59
= 5669 5671
all 5672
spec 80 4941 987
spec 5673 252 5674
spec 5668 1 5675
subst 5593 5595 5075 5665 5676
refl 5590
law 5678
subst 5592 5585 5075 5677 5679
+ 1 5587
= 5588 5681
spec 56 1 987
refl 5586
law 5684
subst 5682 55 1 5683 5685
subst 5589 5590 5076 5680 5686
* 5072 1
+ 55 5666
= 5688 5689
spec 5283 5067 5284
spec 5690 1 5691
subst 5584 5586 5076 5687 5692
= 4931 64
subst 5694 3072 5068 5323 4934
subst 5581 5582 5076 5693 5695
refl 5578
law 5697
subst 5580 3672 5076 5696 5698
+ 1 4931
= 4939 5700
= 4927 1
= 4927 3847
= 4926 1
= 4926 70
refl 4920
law 5706
subst 5705 3072 5068 5323 5707
subst 5704 5102 4954 5147 5708
refl 4921
law 5710
subst 5703 4920 4954 5709 5711
subst 5702 4984 4947 5022 5712
+ 4921 3672
refl 5714
law 5715
subst 5701 4921 4947 5713 5716
subst 4940 5578 5339 5699 5717
subst 4940 5339 4950 5577 5718
subst 4940 4950 4914 5338 5719
subst 4929 3672 17 4938 5720
subst 4919 4921 569 4925 5721
mp 4915 4916 5722
intro 5723
mp 4912 987 5724
intro 5725
gen 5726
mp 4906 987 5727
intro 5728
dne 5729
mp 4903 987 5730
intro 5731
gen 5732
mp 522 4898 5733
intro 5734
dne 5735
mp 536 4892 5736
intro 5737
intro 5738
intro 5739
gen 5740
gen 5741
gen 5742
gen 5743
gen 5744
mp 546 4885 5745
intro 5746
* 127 112
+ 5748 17
* 723 5749
+ 112 5750
= 5751 1
* 5 112
* 1 5753
* 17 112
* 1 5755
* 112 112
* 17 5757
* 1 5758
+ 17 5755
+ 5 5760
+ 5759 5761
+ 5756 5762
+ 5754 5763
+ 64 5764
* 5 5749
+ 5766 112
* 5767 618
+ 5768 17
= 1 5769
= 5769 1
+ 5759 5760
+ 5756 5772
+ 5754 5773
+ 64 5774
+ 5775 5
* 5 17
* 5 1240
* 112 127
* 5 5779
* 127 127
* 112 5781
* 5 5782
+ 112 5779
+ 5783 5784
+ 5780 5785
+ 5778 5786
+ 5777 5787
+ 5788 17
= 5789 1
+ 5774 5
+ 64 5791
+ 5787 17
+ 5777 5793
+ 5777 1
= 5794 5795
= 5793 1
+ 5773 5
+ 5754 5798
+ 5786 17
+ 5778 5800
+ 5778 1
= 5801 5802
= 5800 1
+ 5772 5
+ 5756 5805
+ 5785 17
+ 5780 5807
+ 5780 1
= 5808 5809
= 5807 1
+ 5760 5
+ 5759 5812
+ 5784 17
+ 5783 5814
+ 5783 1
= 5815 5816
= 5814 1
+ 5 5755
+ 17 5819
+ 112 25
+ 17 113
= 5821 5822
all 5539
spec 34 17 987
spec 5824 5 5825
spec 5823 5755 5826
+ 5755 5
+ 17 5828
+ 5779 17
+ 112 5830
= 5831 113
+ 5779 1
+ 1 5779
= 5833 5834
spec 15 5755 987
spec 5835 5 5836
refl 5829
law 5838
subst 5832 5828 5819 5837 5839
+ 5784 1
+ 112 5833
= 5841 5842
+ 2543 1
= 5844 5537
all 5845
spec 23 17 987
spec 5846 5755 5847
spec 5843 5 5848
subst 5818 5829 5820 5840 5849
subst 5818 5820 5761 5827 5850
refl 5813
law 5852
subst 5817 5812 5761 5851 5853
+ 5785 1
+ 5783 5841
= 5855 5856
* 252 252
* 127 5858
* 17 5859
+ 5860 5
+ 5861 1
+ 5860 8
= 5862 5863
all 5864
spec 23 5759 987
spec 5865 5760 5866
spec 5857 5 5867
subst 5811 5813 5762 5854 5868
refl 5806
law 5870
subst 5810 5805 5762 5869 5871
+ 5786 1
+ 5780 5855
= 5873 5874
* 17 4941
+ 5876 5
+ 5877 1
+ 5876 8
= 5878 5879
all 5880
spec 23 5756 987
spec 5881 5772 5882
spec 5875 5 5883
subst 5804 5806 5763 5872 5884
refl 5799
law 5886
subst 5803 5798 5763 5885 5887
+ 5787 1
+ 5778 5873
= 5889 5890
* 17 854
+ 5892 5
+ 5893 1
+ 5892 8
= 5894 5895
all 5896
spec 23 5754 987
spec 5897 5773 5898
spec 5891 5 5899
subst 5797 5799 5764 5888 5900
refl 5792
law 5902
subst 5796 5791 5764 5901 5903
+ 5788 1
+ 5777 5889
= 5905 5906
+ 5828 1
+ 5755 8
= 5908 5909
all 5910
spec 23 64 987
spec 5911 5774 5912
spec 5907 5 5913
subst 5790 5792 5765 5904 5914
= 5769 42
= 5768 1
+ 5756 17
+ 64 5918
+ 51 112
* 5919 5920
+ 5780 112
+ 5777 5922
* 5923 5260
= 5924 1
+ 64 5754
+ 5926 5773
+ 5777 5778
+ 5928 1
+ 5777 5802
= 5929 5930
spec 5911 5754 5912
spec 5931 5773 5932
* 64 5920
* 5918 5920
+ 5934 5935
* 5777 5260
* 5922 5260
+ 5937 5938
= 5939 1
+ 5926 5935
+ 5928 5938
= 5942 5929
= 5938 1
+ 5756 5759
+ 5945 5760
+ 5780 5783
+ 5947 1
+ 5780 5816
= 5948 5949
spec 5881 5759 5882
spec 5950 5760 5951
* 5756 5920
* 17 5920
+ 5953 5954
* 5780 5260
* 112 5260
+ 5956 5957
= 5958 1
+ 5945 5954
+ 5947 5957
= 5961 5948
= 5957 1
+ 5114 5755
+ 1033 5779
= 5965 5834
spec 53 17 987
refl 5964
law 5968
subst 5966 5114 17 5967 5969
* 112 289
+ 1033 311
= 5971 5972
* 127 8
* 127 5
+ 5975 5624
= 5974 5976
all 5977
spec 74 17 987
spec 5978 51 5979
spec 5973 112 5980
subst 5963 5964 5760 5970 5981
refl 5960
law 5983
subst 5962 5954 5760 5982 5984
+ 1 5957
= 5958 5986
= 5956 1
* 5756 51
* 5756 112
+ 5989 5990
* 5780 51
* 5780 127
+ 5992 5993
= 5994 1
+ 5756 5990
+ 5780 5993
= 5997 5809
= 5993 1
* 5755 112
* 1 6000
* 5779 127
* 5 6002
= 6003 59
* 5779 1
* 112 5624
= 6005 6006
* 5975 1
* 127 59
= 6008 6009
all 6010
spec 86 17 987
spec 6011 112 6012
spec 6007 112 6013
refl 6001
law 6015
subst 6004 6000 5758 6014 6016
* 5780 1
* 5 6005
= 6018 6019
spec 85 5755 5621
spec 6020 112 6021
subst 5999 6001 5759 6017 6022
refl 5996
law 6024
subst 5998 5990 5759 6023 6025
+ 1 5993
= 5994 6027
spec 53 5756 987
refl 5991
law 6030
subst 6028 5989 5756 6029 6031
subst 5995 5996 5945 6026 6032
* 5780 289
+ 5992 6018
= 6034 6035
* 5876 8
* 5876 5
* 5876 1
+ 6038 6039
= 6037 6040
all 6041
spec 74 5756 987
spec 6042 51 6043
spec 6036 112 6044
subst 5988 5991 5945 6033 6045
refl 5955
law 6047
subst 5987 5953 5945 6046 6048
subst 5959 5960 5946 5985 6049
* 5922 1
+ 6018 311
= 6051 6052
* 5877 1
+ 6039 59
= 6054 6055
all 6056
spec 80 5756 987
spec 6057 17 6058
spec 6053 5920 6059
subst 5944 5955 5946 6050 6060
subst 5944 5946 5773 5952 6061
refl 5941
law 6063
subst 5943 5935 5773 6062 6064
+ 1 5938
= 5939 6066
= 5937 1
* 64 51
* 64 112
+ 6069 6070
* 5777 51
* 5777 127
+ 6072 6073
= 6074 1
+ 64 6070
+ 5777 6073
= 6077 5795
* 5777 1
* 5 70
= 6079 6080
spec 85 5 5621
spec 6081 112 6082
refl 6076
law 6084
subst 6078 6070 5754 6083 6085
+ 1 6073
= 6074 6087
spec 53 64 987
refl 6071
law 6090
subst 6088 6069 64 6089 6091
subst 6075 6076 5926 6086 6092
* 5777 289
+ 6072 6079
= 6094 6095
* 5755 8
* 5755 5
* 5755 1
+ 6098 6099
= 6097 6100
all 6101
spec 74 64 987
spec 6102 51 6103
spec 6096 112 6104
subst 6068 6071 5926 6093 6105
refl 5936
law 6107
subst 6067 5934 5926 6106 6108
subst 5940 5941 5927 6065 6109
* 5923 1
+ 6079 6051
= 6111 6112
* 5828 1
+ 6099 59
= 6114 6115
all 6116
spec 80 64 987
spec 6117 5918 6118
spec 6113 5920 6119
subst 5925 5936 5927 6110 6120
subst 5925 5927 5775 5933 6121
* 5919 356
* 5923 618
= 6124 6111
= 618 1
+ 112 51
spec 5517 51 5518
= 1 5292
= 5292 1
+ 112 0
s 6131
= 5299 193
add0 112
law 6134
refl 6132
law 6136
subst 6133 6131 112 6135 6137
addS 112 0
law 6139
subst 6130 6132 356 6138 6140
refl 6127
law 6142
subst 6129 6127 356 6141 6143
subst 6126 6127 5920 6128 6144
refl 6123
law 6146
subst 6125 356 5920 6145 6147
* 1 618
= 5768 6149
= 5767 1
+ 64 5756
+ 6152 17
+ 5777 5780
+ 6154 1
+ 5777 5809
= 6155 6156
spec 5911 5756 5912
spec 6157 17 6158
= 5767 2745
= 5766 1
* 1 5819
* 5 25
+ 5777 59
= 6163 6164
spec 73 5 5165
spec 6165 5755 6166
= 5766 59
= 5749 1
= 5749 42
= 5624 5616
spec 66 112 987
spec 6171 17 6172
refl 502
law 6174
subst 6170 406 5755 6173 6175
subst 6169 5828 5819 5837 6176
refl 505
law 6178
subst 6168 502 5819 6177 6179
subst 6161 6162 6152 6167 6180
refl 506
law 6182
subst 6160 505 6152 6181 6183
subst 6151 6153 5919 6159 6184
refl 507
law 6186
subst 6150 506 5919 6185 6187
subst 5917 6123 5921 6148 6188
subst 5917 5921 5775 6122 6189
refl 508
law 6191
subst 5916 507 5775 6190 6192
subst 5771 5776 5765 5915 6193
subst 5770 508 5765 6194 6192
+ 5759 5819
+ 5756 6196
+ 5754 6197
+ 64 6198
+ 17 6199
+ 17 5779
+ 5783 6201
+ 5780 6202
+ 5778 6203
+ 5777 6204
+ 112 6205
= 6206 1
+ 17 6198
+ 64 6208
+ 112 6204
+ 5777 6210
= 6211 5795
= 6210 1
+ 17 6197
+ 5754 6214
+ 112 6203
+ 5778 6216
= 6217 5802
= 6216 1
+ 17 6196
+ 5756 6220
+ 112 6202
+ 5780 6222
= 6223 5809
= 6222 1
+ 5759 5820
+ 112 6201
+ 5783 6227
= 6228 5816
refl 6226
law 6230
subst 6229 5820 5761 5827 6231
+ 112 5816
+ 5783 113
= 6233 6234
spec 5824 5759 5825
spec 6235 5819 6236
subst 6225 6226 5762 6232 6237
refl 6221
law 6239
subst 6224 6220 5762 6238 6240
+ 112 5809
+ 5780 113
= 6242 6243
spec 5824 5756 5825
spec 6244 6196 6245
subst 6219 6221 5763 6241 6246
refl 6215
law 6248
subst 6218 6214 5763 6247 6249
+ 112 5802
+ 5778 113
= 6251 6252
spec 5824 5754 5825
spec 6253 6197 6254
subst 6213 6215 5764 6250 6255
refl 6209
law 6257
subst 6212 6208 5764 6256 6258
+ 112 5795
+ 5777 113
= 6260 6261
spec 5824 64 5825
spec 6262 6198 6263
subst 6207 6209 5765 6259 6264
= 5751 113
= 5750 1
* 1 112
+ 1 6268
+ 51 6269
* 6270 5819
* 5 127
+ 5 6272
+ 51 6273
* 6274 6201
= 6275 1
+ 5754 5945
+ 64 6277
+ 5819 6278
+ 5778 5947
+ 5777 6280
+ 6201 6281
= 6282 1
+ 5759 5755
+ 5756 6284
+ 5754 6285
+ 64 6286
+ 5 6287
+ 5783 5779
+ 5780 6289
+ 5778 6290
+ 5777 6291
+ 17 6292
= 6293 1
+ 5 6286
+ 64 6295
+ 17 6291
+ 5777 6297
= 6298 5795
= 6297 1
+ 5 6285
+ 5754 6301
+ 17 6290
+ 5778 6303
= 6304 5802
= 6303 1
+ 5 6284
+ 5756 6307
+ 17 6289
+ 5780 6309
= 6310 5809
+ 17 5816
+ 5783 25
= 6312 6313
spec 5370 5759 5371
spec 6314 5755 6315
refl 6308
law 6317
subst 6311 6307 6196 6316 6318
+ 17 5809
+ 5780 25
= 6320 6321
spec 5370 5756 5371
spec 6322 6284 6323
subst 6306 6308 6197 6319 6324
refl 6302
law 6326
subst 6305 6301 6197 6325 6327
+ 17 5802
+ 5778 25
= 6329 6330
spec 5370 5754 5371
spec 6331 6285 6332
subst 6300 6302 6198 6328 6333
refl 6296
law 6335
subst 6299 6295 6198 6334 6336
+ 17 5795
+ 5777 25
= 6338 6339
spec 5370 64 5371
spec 6340 6286 6341
subst 6294 6296 6199 6337 6342
+ 5755 6278
+ 5 6344
+ 5779 6281
+ 17 6346
= 6347 25
= 6346 1
+ 5755 6277
+ 64 6350
+ 5779 6280
+ 5777 6352
= 6353 5795
= 6352 1
+ 5755 5945
+ 5754 6356
+ 5779 5947
+ 5778 6358
= 6359 5802
= 6358 1
+ 5755 5759
+ 5756 6362
+ 5779 5783
+ 5780 6364
= 6365 5809
spec 5835 5759 5836
refl 6363
law 6368
subst 6366 6362 6284 6367 6369
+ 5779 5809
+ 5780 5833
= 6371 6372
+ 4941 8
+ 4941 1
+ 5 6375
= 6374 6376
all 6377
spec 34 5755 987
spec 6378 5756 6379
spec 6373 5759 6380
subst 6361 6363 6285 6370 6381
refl 6357
law 6383
subst 6360 6356 6285 6382 6384
+ 5779 5802
+ 5778 5833
= 6386 6387
spec 6378 5754 6379
spec 6388 5945 6389
subst 6355 6357 6286 6385 6390
refl 6351
law 6392
subst 6354 6350 6286 6391 6393
+ 5779 5795
+ 5777 5833
= 6395 6396
spec 6378 64 6379
spec 6397 6277 6398
subst 6349 6351 6287 6394 6399
refl 6345
law 6401
subst 6348 6344 6287 6400 6402
+ 6201 1
+ 17 5833
= 6404 6405
spec 5018 5755 5019
spec 6406 6278 6407
subst 6283 6345 6288 6403 6408
subst 6283 6288 6199 6343 6409
* 51 5819
* 6269 5819
+ 6411 6412
* 51 6201
* 6273 6201
+ 6414 6415
= 6416 1
+ 5819 6412
+ 6201 6415
= 6419 6404
= 6415 1
+ 5754 5759
+ 6152 6422
+ 5778 5783
+ 6154 6424
= 6425 1
+ 5756 6422
+ 64 6427
+ 5780 6424
+ 5777 6429
= 6430 5795
+ 5780 5802
+ 5778 5809
= 6432 6433
+ 5876 1
+ 5 6435
= 5879 6436
all 6437
spec 34 5756 987
spec 6438 5754 6439
spec 6434 5759 6440
refl 6428
law 6442
subst 6431 6427 6277 6441 6443
spec 6157 6422 6158
subst 6426 6428 6278 6444 6445
* 6268 5819
+ 6162 6447
* 5 6201
* 6272 6201
+ 6449 6450
= 6451 1
+ 6152 6447
+ 6154 6450
= 6454 6155
= 6450 1
* 6268 5
* 6268 5755
+ 6457 6458
* 6272 17
* 6272 5779
+ 6460 6461
= 6462 1
+ 5754 6458
+ 5778 6461
= 6465 5802
= 6461 1
* 112 5755
* 1 6468
* 127 5779
* 5 6470
= 6471 59
= 6470 1
* 406 112
* 5748 127
= 6475 5616
refl 6474
law 6477
subst 6476 406 5755 6173 6478
= 1 6475
* 5748 1
* 127 311
= 6481 6482
all 5638
spec 86 112 987
spec 6484 17 6485
spec 6483 112 6486
subst 6480 6474 6468 6487 6478
subst 6473 6474 6000 6479 6488
subst 6473 6000 5758 6014 6489
refl 6469
law 6491
subst 6472 6468 5758 6490 6492
* 6272 1
* 5 5624
= 6494 6495
spec 85 112 5621
spec 6496 5755 6497
subst 6467 6469 5759 6493 6498
refl 6464
law 6500
subst 6466 6458 5759 6499 6501
+ 1 6461
= 6462 6503
= 6460 1
* 1 148
* 5 146
= 6507 59
spec 6171 5 6172
refl 6506
law 6510
subst 6508 148 5753 6509 6511
spec 6496 5 6497
subst 6505 6506 5754 6512 6513
refl 6459
law 6515
subst 6504 6457 5754 6514 6516
subst 6463 6464 6422 6502 6517
* 6272 25
+ 6460 6494
= 6519 6520
* 17 252
* 6522 8
* 6522 5
* 6522 1
+ 6524 6525
= 6523 6526
all 6527
spec 74 6268 987
spec 6528 5 6529
spec 6521 5755 6530
subst 6456 6459 6422 6518 6531
refl 6453
law 6533
subst 6455 6447 6422 6532 6534
+ 1 6450
= 6451 6536
refl 6448
law 6538
subst 6537 6162 6152 6167 6539
subst 6452 6453 6423 6535 6540
* 6273 1
+ 59 6494
= 6542 6543
spec 79 6268 5191
spec 6544 5819 6545
subst 6421 6448 6423 6541 6546
subst 6421 6423 6278 6446 6547
refl 6418
law 6549
subst 6420 6412 6278 6548 6550
+ 1 6415
= 6416 6552
= 6414 1
* 51 5755
+ 218 6555
* 51 5779
+ 1451 6557
= 6558 1
+ 5 6555
+ 17 6557
= 6561 25
spec 56 5755 987
refl 6560
law 6564
subst 6562 6555 5755 6563 6565
+ 1 6557
= 6558 6567
spec 56 5 987
refl 6556
law 6570
subst 6568 218 5 6569 6571
subst 6559 6560 5819 6566 6572
* 51 25
+ 1451 55
= 6574 6575
* 51 8
+ 218 55
= 6577 6578
all 6579
spec 74 51 987
spec 6580 5 6581
spec 6576 5755 6582
subst 6554 6556 5819 6573 6583
refl 6413
law 6585
subst 6553 6411 5819 6584 6586
subst 6417 6418 6279 6551 6587
* 6274 1
+ 55 6542
= 6589 6590
spec 5283 6269 5284
spec 6591 5819 6592
subst 6276 6413 6279 6588 6593
subst 6276 6279 6199 6410 6594
* 6270 502
* 6274 5749
= 6597 6589
refl 6596
law 6599
subst 6598 502 5819 6177 6600
* 1 5749
= 5750 6602
= 723 1
+ 6269 51
+ 6273 51
= 6606 1
+ 51 6268
+ 1 6608
+ 5 289
+ 51 8
= 6610 6611
spec 34 1 987
spec 33 51 6613
spec 6612 6268 6614
+ 6268 51
+ 1 6616
+ 6272 51
+ 5 6618
= 6619 8
+ 6272 1
+ 1 6272
= 6621 6622
spec 15 6268 987
spec 6623 51 6624
refl 6617
law 6626
subst 6620 6616 6608 6625 6627
+ 6273 1
+ 5 6621
= 6629 6630
spec 22 6268 5061
spec 6631 51 6632
subst 6607 6617 6609 6628 6633
subst 6607 6609 6270 6615 6634
s 6269
= 1 6606
+ 6269 0
s 6638
+ 6273 0
s 6640
= 6641 193
add0 6269
law 6643
refl 6639
law 6645
subst 6642 6638 6269 6644 6646
addS 6269 0
law 6648
subst 6607 6639 6636 6647 6649
refl 6605
law 6651
subst 6637 6605 6636 6650 6652
= 723 193
= 625 1
* 5920 1
* 5260 5
= 6657 1
+ 55 311
+ 218 5975
= 6660 1
+ 1 311
+ 5 5975
= 6663 8
spec 6171 1 6172
refl 6662
law 6666
subst 6664 311 6268 6665 6667
+ 1 5975
= 6660 6669
refl 6659
law 6671
subst 6670 55 1 5683 6672
subst 6661 6662 6269 6668 6673
* 5260 1
+ 55 5624
= 6675 6676
spec 5283 112 5284
spec 6677 1 6678
subst 6658 6659 6269 6674 6679
= 625 64
refl 361
law 6682
subst 6681 356 5920 6145 6683
subst 6655 6656 6269 6680 6684
refl 501
law 6686
subst 6654 361 6269 6685 6687
subst 6604 6636 6605 6653 6688
subst 6604 6605 6270 6635 6689
refl 503
law 6691
subst 6603 501 6270 6690 6692
subst 6267 6596 6271 6601 6693
subst 6267 6271 6199 6595 6694
refl 504
law 6696
subst 6266 503 6199 6695 6697
subst 5752 6200 5765 6265 6698
subst 5752 5765 508 6195 6699
gen 6700
gen 6701
gen 6702
gen 6703
mp 513 5747 6704
intro 6705
imp 480 4458
all 6707
imp 6708 89
all 6709
imp 6710 89
imp 204 6711
all 6712
spec 6712 1 987
spec 92 1 987
mp 92 6714 6715
intro 6716
imp 360 4458
all 6718
imp 6719 89
all 6720
imp 6721 89
imp 436 6722
imp 6712 6723
all 6724
= 7 0
imp 6726 89
all 6727
imp 6728 89
imp 6729 491
all 6730
imp 6731 89
all 6732
imp 6733 89
imp 97 6734
ind 6712
* 6 112
s 6737
* 6738 1
* 238 0
s 6740
= 6739 6741
imp 6742 89
all 6743
imp 6744 89
imp 6729 6745
all 6746
spec 6732 0 987
spec 181 1 987
imp 97 186
imp 236 6750
= 722 17
imp 6752 89
all 6753
imp 6754 89
imp 108 1546
imp 6755 6756
all 6757
spec 125 193 987
spec 6758 0 6759
spec 6751 1 6760
mp 6729 6761 987
spec 97 1 987
mp 97 6762 6763
mp 180 6749 6764
intro 6765
dne 6766
intro 6767
gen 6768
mp 6747 6748 6769
intro 6770
intro 6771
mp 6735 6736 6772
spec 3631 5 3632
mp 102 6774 3634
mp 436 6775 987
mp 204 987 6776
= 7 618
imp 6778 89
all 6779
imp 6780 89
* 3107 17
s 6782
= 4468 6783
imp 6784 89
all 6785
imp 6786 89
imp 6781 6787
all 6788
imp 6789 89
all 6790
imp 6791 89
* 441 5
= 6793 4680
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
= 113 112
imp 6800 89
all 6801
imp 6802 89
* 571 5
= 6804 4691
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 4449 6811
imp 4619 6812
imp 3105 6813
imp 3098 6814
imp 2629 3155
imp 302 6816
all 6817
* 742 5
s 4716
= 6819 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 436 6827
imp 3236 6828
imp 6818 6829
imp 3151 6830
all 6831
= 289 576
imp 6833 89
all 6834
imp 6835 89
= 59 747
imp 6837 89
all 6838
imp 6839 89
imp 421 6840
imp 302 6841
all 6842
* 775 5
* 2290 1
s 6845
= 6844 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 436 6853
imp 432 6854
imp 6843 6855
imp 6836 6856
all 6857
all 6858
spec 457 112 987
spec 6859 17 6860
spec 6832 17 6861
spec 6815 5 6862
mp 417 6863 987
mp 428 6864 987
spec 92 17 987
mp 6803 6865 6866
mp 797 6867 987
= 7 620
imp 6869 89
all 6870
imp 6871 89
* 4821 17
s 6873
= 4853 6874
imp 6875 89
all 6876
imp 6877 89
imp 6872 6878
all 6879
imp 6880 89
all 6881
imp 6882 89
= 7 846
imp 6884 89
all 6885
imp 6886 89
* 3380 1
* 3411 17
s 6889
= 6888 6890
imp 6891 89
all 6892
imp 6893 89
imp 6887 6894
all 6895
imp 6896 89
all 6897
imp 6898 89
* 127 6874
+ 6900 17
* 4821 6901
s 6902
= 4853 6903
imp 6904 89
all 6905
imp 6906 89
imp 6872 6907
all 6908
* 17 4680
+ 6910 1
spec 6897 6911 987
* 775 1
= 6913 5
imp 6914 89
all 6915
imp 6916 89
s 4931
* 4517 6918
* 112 6918
+ 6920 5
* 3107 6921
s 6922
= 1 6903
* 4821 1
s 6925
* 127 6926
+ 6927 1
* 4821 6928
s 6929
* 4823 6926
= 6930 6931
* 3411 1
s 6933
* 5 6934
+ 6935 1
* 3411 6936
s 6937
* 3411 5
s 6939
* 6940 6934
= 6938 6941
all 6942
spec 468 3107 987
spec 6943 112 6944
spec 6932 5 6945
refl 6923
law 6947
subst 6924 6923 6919 6946 6948
= 1 127
imp 6950 89
* 4823 6874
= 4853 6952
imp 6953 89
all 6954
imp 6955 89
* 3411 252
s 6957
= 6913 6958
imp 6959 89
all 6960
imp 6961 89
* 6958 5
= 6913 6963
imp 6964 89
all 6965
imp 6966 89
imp 6962 6967
= 4773 17
imp 6969 89
all 6970
imp 6971 89
= 4773 69
imp 6973 89
all 6974
imp 6975 89
imp 6972 6976
all 6977
* 193 569
s 6979
spec 322 6980 987
spec 6978 4517 6981
spec 6968 6918 6982
= 7 252
imp 6984 89
all 6985
imp 6986 89
= 6888 6958
imp 6988 89
all 6989
imp 6990 89
imp 4850 6991
spec 6992 1 987
spec 209 127 4401
spec 325 1 987
spec 324 127 6995
mp 6872 6996 987
mp 2461 6994 6997
mp 6951 6998 987
mp 6987 6993 6999
mp 4857 6983 7000
mp 6956 987 7001
intro 7002
* 3411 112
s 7004
* 6958 7005
= 6888 7006
imp 7007 89
all 7008
imp 7009 89
subst 3867 1 127 987 3990
* 846 747
s 7012
* 7013 1
= 7014 5
imp 7015 89
all 7016
imp 7017 89
* 6918 4517
= 1 6952
* 4823 1
* 1 4823
= 7021 7022
spec 66 4517 987
spec 7023 6918 7024
refl 6919
law 7026
subst 7020 6919 7019 7025 7027
* 2260 1
= 7029 6874
imp 7030 89
all 7031
imp 7032 89
= 7014 7005
imp 7034 89
all 7035
imp 7036 89
* 7005 5
= 7014 7038
imp 7039 89
all 7040
imp 7041 89
imp 7037 7042
* 1071 780
s 7044
* 7045 1
= 7046 17
imp 7047 89
all 7048
imp 7049 89
= 7046 69
imp 7051 89
all 7052
imp 7053 89
imp 7050 7054
all 7055
spec 322 2231 987
spec 7056 6918 7057
spec 7043 4517 7058
* 2231 17
= 7060 6918
spec 7031 17 987
mp 7061 7062 987
intro 7063
mp 7033 7059 7064
subst 7018 7019 6919 7028 7065
subst 7010 127 1 7011 7066
mp 6956 987 7067
intro 7068
mp 6951 7003 7069
intro 7070
dne 7071
subst 6917 6919 6923 6949 7072
intro 7073
gen 7074
mp 6909 6912 7075
intro 7076
mp 6899 987 7077
intro 7078
gen 7079
mp 6796 987 7080
intro 7081
dne 7082
mp 6883 987 7083
intro 7084
gen 7085
mp 6799 6868 7086
intro 7087
dne 7088
mp 6792 987 7089
intro 7090
gen 7091
mp 6710 6777 7092
intro 7093
dne 7094
intro 7095
intro 7096
gen 7097
mp 6725 6773 7098
mp 6713 6717 7099
intro 7100
intro 7101
gen 7102
gen 7103
mp 500 6706 7104
intro 7105
s 148
* 17 7107
+ 7108 5
* 112 7109
s 7110
= 7111 1
* 17 17
* 5 7113
* 1 7114
* 1 17
+ 7116 5777
+ 7115 7117
+ 51 7118
s 406
* 7120 7107
= 1 7121
= 7121 1
+ 51 5777
+ 51 7116
* 7124 7125
+ 51 5755
+ 51 5753
* 7127 7128
= 7129 1
+ 7115 5777
+ 7125 7131
* 5 5758
+ 7133 5755
+ 7128 7134
= 7135 1
+ 7116 7131
+ 51 7137
+ 5753 7134
+ 51 7139
= 7140 289
+ 7133 1
+ 5753 7142
+ 5753 1
+ 7133 7144
= 7143 7145
+ 1240 8
+ 1240 1
+ 5 7148
= 7147 7149
all 7150
spec 34 7116 987
spec 7151 7115 7152
spec 7146 5777 7153
refl 7138
law 7155
subst 7141 7137 7118 7154 7156
+ 7128 1
+ 51 7144
= 7158 7159
+ 5279 1
= 7161 6611
all 7162
spec 23 51 987
spec 7163 7116 7164
spec 7160 7131 7165
subst 7136 7138 7119 7157 7166
* 51 7125
* 5777 7125
+ 7168 7169
* 51 7128
* 5755 7128
+ 7171 7172
= 7173 1
+ 7125 7169
+ 7128 7172
= 7176 7158
= 7172 1
+ 5777 7115
+ 5755 1
+ 1 5755
= 7180 7181
spec 15 5777 987
spec 7182 7115 7183
* 5777 7116
+ 6072 7185
* 5755 51
* 5755 5753
+ 7187 7188
= 7189 1
+ 5777 7185
+ 5755 7188
= 7192 7180
= 7188 1
* 1 7113
* 5 7195
* 5 5757
* 17 7197
= 7198 1
* 64 7113
spec 6081 7113 6082
* 59 7113
* 69 5757
* 1 5757
= 7203 7204
= 70 7116
spec 66 5 987
spec 7206 1 7207
refl 7202
law 7209
subst 7205 59 64 7208 7210
= 1 7203
* 148 1
* 112 59
= 7213 7214
all 7215
spec 86 5 987
spec 7216 1 7217
spec 84 7113 7218
subst 7212 7202 7196 7219 7210
subst 7199 7202 7200 7211 7220
subst 7199 7200 7115 7201 7221
* 17 7116
* 5 7223
* 112 5753
* 17 7225
= 7226 70
= 7225 1
* 7116 17
* 5753 1
* 5 311
= 7230 7231
spec 85 17 5621
spec 7232 17 7233
* 70 17
* 148 112
= 7236 6268
= 311 6268
spec 66 17 987
spec 7238 1 7239
refl 7235
law 7241
subst 7237 70 7116 7240 7242
= 1 7236
spec 6011 1 6012
spec 7215 17 7245
subst 7244 7235 7223 7246 7242
subst 7228 7235 7229 7243 7247
subst 7228 7229 7195 7234 7248
refl 7224
law 7250
subst 7227 7223 7195 7249 7251
* 17 311
= 6099 7253
spec 7216 17 7217
spec 7254 7116 7255
subst 7194 7224 7196 7252 7256
subst 7194 7196 7115 7222 7257
refl 7191
law 7259
subst 7193 7185 7115 7258 7260
+ 1 7188
= 7189 7262
spec 53 5777 987
refl 7186
law 7265
subst 7263 6072 5777 7264 7266
subst 7190 7191 7179 7261 7267
* 5755 289
+ 7187 6099
= 7269 7270
* 5779 8
* 5779 5
+ 7273 6005
= 7272 7274
all 7275
spec 74 5777 987
spec 7276 51 7277
spec 7271 7116 7278
subst 7178 7186 7179 7268 7279
subst 7178 7179 7131 7184 7280
refl 7175
law 7282
subst 7177 7169 7131 7281 7283
+ 1 7172
= 7173 7285
= 7171 1
* 51 7116
+ 1017 7288
* 51 5753
+ 1017 7290
= 7291 1
+ 51 7288
+ 51 7290
= 7294 289
spec 56 7116 987
refl 7293
law 7297
subst 7295 7288 7116 7296 7298
+ 1 7290
= 7291 7300
refl 7289
law 7302
subst 7301 1017 51 1018 7303
subst 7292 7293 7125 7299 7304
* 51 289
+ 1017 55
= 7306 7307
spec 6580 51 6581
spec 7308 7116 7309
subst 7287 7289 7125 7305 7310
refl 7170
law 7312
subst 7286 7168 7125 7311 7313
subst 7174 7175 7132 7284 7314
* 7127 1
+ 55 6099
= 7316 7317
spec 5283 5777 5284
spec 7318 7125 7319
subst 7130 7170 7132 7315 7320
subst 7130 7132 7119 7167 7321
* 7124 459
* 7127 7107
= 7324 7316
= 7107 1
+ 7116 51
+ 1 5753
= 7144 7328
spec 15 7116 987
spec 7329 51 7330
s 7116
+ 5753 51
= 1 7333
= 7333 1
+ 7116 0
s 7336
+ 5753 0
s 7338
= 7339 193
add0 7116
law 7341
refl 7337
law 7343
subst 7340 7336 7116 7342 7344
addS 7116 0
law 7346
subst 7335 7337 7332 7345 7347
refl 7327
law 7349
subst 7334 7327 7332 7348 7350
= 7107 193
refl 459
law 7353
subst 7352 70 7116 7240 7354
subst 7326 7332 7327 7351 7355
subst 7326 7327 7125 7331 7356
refl 7323
law 7358
subst 7325 459 7125 7357 7359
* 1 7107
= 7121 7361
= 7120 1
+ 5777 51
spec 7182 51 7183
s 5777
+ 5755 51
= 1 7367
= 7367 1
+ 5777 0
s 7370
+ 5755 0
s 7372
= 7373 193
add0 5777
law 7375
refl 7371
law 7377
subst 7374 7370 5777 7376 7378
addS 5777 0
law 7380
subst 7369 7371 7366 7379 7381
refl 7364
law 7383
subst 7368 7364 7366 7382 7384
= 7120 193
spec 7238 5 7239
refl 464
law 7388
subst 7386 69 5777 7387 7389
subst 7363 7366 7364 7385 7390
subst 7363 7364 7124 7365 7391
refl 465
law 7393
subst 7362 464 7124 7392 7394
subst 7123 7323 7126 7360 7395
subst 7123 7126 7119 7322 7396
subst 7122 465 7119 7397 7394
+ 7118 51
+ 5753 5755
+ 7133 7400
+ 7401 51
= 7402 1
+ 51 7117
+ 7115 7404
+ 7133 289
+ 51 7142
= 7406 7407
* 17 5782
+ 7409 8
+ 7409 1
+ 5 7411
= 7410 7412
all 7413
spec 34 7115 987
spec 7414 51 7415
spec 7408 7117 7416
+ 7117 51
+ 7115 7418
+ 7400 51
+ 7133 7420
= 7421 7142
= 7420 1
+ 7116 7124
+ 5753 289
= 7425 7159
spec 7151 51 7152
spec 7426 5777 7427
+ 7116 7364
+ 5753 7367
= 7430 7144
refl 7429
law 7432
subst 7431 7364 7124 7365 7433
+ 7400 1
+ 5753 7180
= 7435 7436
+ 1240 5
+ 7438 1
= 7439 7147
all 7440
spec 23 7116 987
spec 7441 5777 7442
spec 7437 51 7443
subst 7423 7429 7424 7434 7444
subst 7423 7424 7404 7428 7445
refl 7419
law 7447
subst 7422 7418 7404 7446 7448
+ 7401 1
+ 7133 7435
= 7450 7451
+ 7409 5
+ 7453 1
= 7454 7410
all 7455
spec 23 7115 987
spec 7456 7117 7457
spec 7452 51 7458
subst 7403 7419 7405 7449 7459
subst 7403 7405 7119 7417 7460
s 7118
= 1 7402
+ 7118 0
s 7464
+ 7401 0
s 7466
= 7467 193
add0 7118
law 7469
refl 7465
law 7471
subst 7468 7464 7118 7470 7472
addS 7118 0
law 7474
subst 7403 7465 7462 7473 7475
refl 7399
law 7477
subst 7463 7399 7462 7476 7478
= 7111 193
= 7110 1
* 1 5777
+ 7482 5
+ 1 7483
* 17 7484
* 5 5755
+ 7486 17
+ 5 7487
* 112 7488
= 7489 1
* 17 7483
+ 70 7491
* 112 7487
+ 148 7493
= 7494 1
+ 7116 7491
+ 5753 7493
= 7497 7144
= 7493 1
* 17 7482
+ 7500 69
* 112 7486
+ 7502 406
= 7503 1
+ 7115 69
+ 7133 406
= 7506 7142
refl 7505
law 7508
subst 7507 69 5777 7387 7509
+ 1 406
= 7503 7511
= 7502 1
* 17 5777
* 1 7514
* 5 6468
= 7516 59
= 6468 1
* 5777 17
spec 7254 17 7255
* 69 17
= 6474 6268
refl 7521
law 7523
subst 7522 69 5777 7387 7524
= 1 6474
* 406 1
* 112 70
= 7527 7528
spec 6011 5 6012
spec 7529 17 7530
subst 7526 7521 7514 7531 7524
subst 7518 7521 7519 7525 7532
subst 7518 7519 7114 7520 7533
refl 7515
law 7535
subst 7517 7514 7114 7534 7536
* 7116 5777
spec 7232 5777 7233
* 70 5777
* 148 5755
= 7541 5756
refl 7540
law 7543
subst 7542 70 7116 7240 7544
= 1 7541
spec 7215 5777 7245
subst 7546 7540 7500 7547 7544
subst 7513 7540 7538 7545 7548
subst 7513 7538 7515 7539 7549
subst 7513 7515 7115 7537 7550
refl 7501
law 7552
subst 7512 7500 7115 7551 7553
subst 7504 7505 7131 7510 7554
+ 7486 1
* 112 7556
+ 7502 311
= 7557 7558
spec 5978 7482 5979
spec 7559 5 7560
subst 7499 7501 7131 7555 7561
refl 7496
law 7563
subst 7498 7491 7131 7562 7564
+ 1 7493
= 7494 7566
refl 7492
law 7568
subst 7567 70 7116 7240 7569
subst 7495 7496 7137 7565 7570
spec 5978 1 5979
spec 5127 7483 7572
subst 7490 7492 7137 7571 7573
subst 7490 7137 7118 7154 7574
= 7110 311
= 7109 1
+ 7483 1
+ 7487 5
= 7579 1
+ 7482 13
+ 7486 8
+ 5 7556
= 7582 7583
* 17 5779
+ 7585 8
+ 7585 1
+ 5 7587
= 7586 7588
all 7589
spec 34 7482 987
spec 7590 1 7591
spec 7584 5 7592
+ 7482 8
+ 7486 18
= 7595 7556
refl 7594
law 7597
subst 7596 8 13 5328 7598
+ 7487 1
+ 7486 25
= 7600 7601
+ 7585 5
+ 7603 1
= 7604 7586
all 7605
spec 23 7482 987
spec 7606 5 7607
spec 7602 1 7608
subst 7580 7594 7581 7599 7609
subst 7580 7581 7484 7593 7610
= 7109 13
= 7108 1
* 5 7125
* 17 7128
= 7615 1
+ 5 7482
spec 4427 7482 4428
* 5 7116
+ 889 7619
* 17 5753
+ 5114 7621
= 7622 1
+ 5 7619
+ 17 7621
= 7625 25
= 7621 1
* 64 17
spec 6081 17 6082
* 59 17
* 69 112
= 7631 6268
refl 7630
law 7633
subst 7632 59 64 7208 7634
= 1 7631
spec 84 17 7218
subst 7636 7630 7619 7637 7634
subst 7627 7630 7628 7635 7638
subst 7627 7628 7482 7629 7639
refl 7624
law 7641
subst 7626 7619 7482 7640 7642
+ 1 7621
= 7622 7644
refl 7620
law 7646
subst 7645 889 5 5137 7647
subst 7623 7624 7617 7643 7648
spec 5144 7116 5145
subst 7616 7620 7617 7649 7650
subst 7616 7617 7483 7618 7651
= 7108 70
refl 460
law 7654
subst 7653 459 7125 7357 7655
subst 7613 7614 7483 7652 7656
refl 461
law 7658
subst 7612 460 7483 7657 7659
subst 7577 7578 7484 7611 7660
refl 462
law 7662
subst 7576 461 7484 7661 7663
subst 7481 7485 7118 7575 7664
refl 463
law 7666
subst 7480 462 7118 7665 7667
subst 7112 7462 7399 7479 7668
subst 7112 7399 7119 7461 7669
subst 7112 7119 465 7398 7670
gen 7671
gen 7672
gen 7673
mp 469 7106 7674
intro 7675
* 1561 5
* 2231 1
s 7678
= 7677 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
= 58 252
imp 7687 89
all 7688
spec 3104 193 987
spec 293 1 987
mp 293 7690 7691
= 113 127
imp 7693 89
all 7694
imp 7695 89
imp 692 186
imp 2943 7697
spec 6758 17 6759
spec 7698 112 7699
+ 193 5
= 7701 17
spec 478 5 987
+ 6 17
= 7704 1
+ 51 13
+ 168 5
= 1 7707
= 7707 1
+ 51 17
+ 7710 5
= 7711 1
+ 51 18
= 7713 289
refl 6611
law 7715
subst 7714 8 13 5328 7716
+ 7710 1
+ 51 25
= 7718 7719
spec 7163 5 7164
spec 7720 1 7721
subst 7712 6611 7706 7717 7722
= 7707 13
= 168 1
+ 5 51
spec 4427 51 4428
+ 17 51
= 1 7728
= 7728 1
+ 5 0
s 7731
+ 17 0
s 7733
= 7734 193
add0 5
law 7736
refl 7732
law 7738
subst 7735 7731 5 7737 7739
addS 5 0
law 7741
subst 7730 7732 6 7740 7742
refl 7726
law 7744
subst 7729 7726 6 7743 7745
subst 7725 7726 5279 7727 7746
refl 7
law 7748
subst 7724 6 5279 7747 7749
subst 7709 7161 7706 7723 7750
subst 7708 7 7706 7751 7749
+ 289 5
spec 7163 1 7164
spec 7162 5 7754
= 7704 42
= 6 1
+ 1 51
spec 15 1 987
spec 14 51 7759
= 1 7726
= 7726 1
+ 1 0
s 7763
= 7732 193
add0 1
law 7766
refl 7764
law 7768
subst 7765 7763 1 7767 7769
addS 1 0
law 7771
subst 7762 7764 193 7770 7772
refl 7758
law 7774
subst 7761 7758 193 7773 7775
subst 7757 7758 289 7760 7776
refl 7701
law 7778
subst 7756 193 289 7777 7779
subst 7705 7753 7706 7755 7780
subst 7705 7706 7 7752 7781
subst 7705 7 17 987 7782
mp 7702 7703 7783
intro 7784
mp 480 7700 7785
mp 7696 7786 987
mp 4449 7692 7787
* 3258 5
s 7029
= 7789 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
* 1561 1
* 1560 1560
* 1560 7799
s 7800
= 7798 7801
imp 7802 89
all 7803
= 289 1560
imp 7805 89
all 7806
imp 7807 89
spec 404 437 987
= 289 625
imp 7810 89
all 7811
imp 7812 89
imp 302 7813
imp 4627 7814
spec 309 168 987
spec 7815 252 7816
mp 4623 7817 4658
mp 3151 7818 987
mp 7808 7809 7819
* 620 747
s 7821
* 7822 5
s 7014
= 7823 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
* 618 17
* 618 3257
* 7832 7833
+ 7834 5
* 3258 7835
= 7836 7790
imp 7837 89
all 7838
imp 7839 89
* 356 1560
* 908 7841
+ 7842 1
spec 7829 7843 987
* 1561 7843
* 2231 7842
s 7846
= 7845 7847
spec 7838 7842 987
= 7836 1
* 1561 7842
+ 7851 7798
* 3258 7834
+ 7853 7789
= 7854 1
+ 7851 7801
* 3257 3257
* 3257 7857
s 7858
+ 7853 7859
= 7860 1
* 570 7842
s 7862
+ 7851 7863
* 2144 7834
s 7865
+ 7853 7866
= 7867 1
+ 1561 570
* 7869 7842
s 7870
+ 3258 2144
* 7872 7834
s 7873
* 1 7834
s 7875
= 7874 7876
= 1 2260
= 2260 1
+ 356 168
* 7880 569
s 7881
+ 618 356
* 7883 576
s 7884
= 7885 1
+ 1560 570
s 7887
= 1 7872
+ 3258 1
+ 3257 1
s 7891
= 7890 7892
spec 11 1560 987
spec 7893 570 7894
refl 7869
law 7896
subst 7889 7869 7888 7895 7897
= 7885 193
* 7883 1
+ 628 361
= 7900 7901
+ 620 5
* 7903 1
+ 3863 59
= 7904 7905
all 7906
spec 80 356 987
spec 7907 168 7908
spec 7902 569 7909
refl 7882
law 7911
subst 7899 7881 7887 7910 7912
subst 7886 7888 7869 7898 7913
* 1 576
s 7915
= 2260 7916
+ 356 17
s 7918
= 1 7883
addS 356 17
law 7921
refl 7880
law 7923
subst 7920 7880 7919 7922 7924
= 620 193
+ 618 112
= 1 7927
refl 7918
law 7929
subst 7928 7918 127 987 7930
refl 618
law 7932
subst 7926 127 7918 7931 7933
subst 5291 7919 7880 7925 7934
refl 2231
law 7936
subst 7917 618 7880 7935 7937
subst 7879 7882 7869 7914 7938
subst 7878 2231 7869 7939 7937
refl 7871
law 7941
subst 7877 7869 2231 7940 7942
+ 7851 7862
s 7944
+ 7853 7865
s 7946
= 7947 193
= 1 7873
* 7872 1
* 3258 1
* 2144 1
+ 7951 7952
= 7950 7953
+ 7822 5
* 7955 1
* 7822 1
+ 7957 59
= 7956 7958
all 7959
spec 80 1561 987
spec 7960 570 7961
spec 7954 7842 7962
refl 7870
law 7964
subst 7949 7870 7944 7963 7965
refl 7945
law 7967
subst 7948 7944 7870 7966 7968
addS 7851 7862
law 7970
subst 7868 7945 7871 7969 7971
subst 7868 7871 7847 7943 7972
+ 7853 193
= 7860 7974
= 1 7865
= 7865 1
* 168 908
* 569 7841
* 7978 7979
* 576 7833
* 1 7981
= 7982 7858
* 356 7832
= 1 7984
= 7984 1
* 168 5
* 356 7987
* 356 17
* 618 7989
= 7990 628
refl 7988
law 7992
subst 7991 7987 569 987 7993
+ 7486 5753
+ 5777 7995
+ 5 7996
= 1 7990
= 7990 1
+ 5 5777
* 5920 8000
* 5260 5760
= 8002 1
+ 8000 7995
+ 5760 1
+ 17 7180
= 8005 8006
spec 5018 5777 5019
spec 8007 7995 8008
* 51 8000
* 112 8000
+ 8010 8011
* 51 5760
* 127 5760
+ 8013 8014
= 8015 1
+ 8000 8011
+ 5760 8014
= 8018 8005
= 8014 1
+ 5753 7486
+ 1 1240
= 7148 8022
spec 15 5753 987
spec 8023 7486 8024
* 112 5777
+ 148 8026
* 127 5755
+ 146 8028
= 8029 1
+ 5753 8026
+ 1240 8028
= 8032 7148
= 8028 1
* 5 406
* 17 5748
= 8036 70
refl 8035
law 8038
subst 8037 406 5755 6173 8039
* 5753 17
* 1240 1
* 17 5624
= 8042 8043
spec 7216 112 7217
spec 8044 17 8045
* 148 17
* 146 112
= 8048 6268
refl 8047
law 8050
subst 8049 148 5753 6509 8051
= 1 8048
* 146 1
* 127 70
= 8054 8055
spec 6484 5 6485
spec 8056 17 8057
subst 8053 8047 8026 8058 8051
subst 8034 8047 8041 8052 8059
subst 8034 8041 8035 8046 8060
subst 8034 8035 7486 8040 8061
refl 8031
law 8063
subst 8033 8026 7486 8062 8064
+ 1 8028
= 8029 8066
refl 8027
law 8068
subst 8067 148 5753 6509 8069
subst 8030 8031 8021 8065 8070
* 127 25
+ 146 5624
= 8072 8073
* 252 8
+ 5626 5276
= 8075 8076
all 8077
spec 74 112 987
spec 8078 5 8079
spec 8074 5777 8080
subst 8020 8027 8021 8071 8081
subst 8020 8021 7995 8025 8082
refl 8017
law 8084
subst 8019 8011 7995 8083 8085
+ 1 8014
= 8015 8087
= 8013 1
* 51 5777
+ 218 8090
+ 1451 6555
= 8092 1
+ 5 8090
+ 17 6555
= 8095 25
spec 56 5777 987
refl 8094
law 8098
subst 8096 8090 5777 8097 8099
+ 1 6555
= 8092 8101
refl 8091
law 8103
subst 8102 218 5 6569 8104
subst 8093 8094 8000 8100 8105
spec 6576 5777 6582
subst 8089 8091 8000 8106 8107
refl 8012
law 8109
subst 8088 8010 8000 8108 8110
subst 8016 8017 8004 8086 8111
spec 6677 8000 6678
subst 8003 8012 8004 8112 8113
subst 8003 8004 7997 8009 8114
* 5920 7987
* 5260 7989
= 8117 6675
= 7989 1
* 7710 5
* 5920 17
= 8121 1
+ 218 69
+ 1451 406
= 8124 1
+ 5 69
+ 17 406
= 8127 25
refl 8126
law 8129
subst 8128 69 5777 7387 8130
= 8124 7511
refl 8123
law 8133
subst 8132 218 5 6569 8134
subst 8125 8126 8000 8131 8135
= 6656 6659
spec 5283 17 5284
spec 8137 5 8138
subst 8122 8123 8000 8136 8139
= 7989 7116
= 356 1
spec 2746 51 2747
= 1 6127
= 6127 1
= 6132 193
add0 17
law 8147
refl 7734
law 8149
subst 8146 7733 17 8148 8150
addS 17 0
law 8152
subst 8145 7734 168 8151 8153
refl 7728
law 8155
subst 8144 7728 168 8154 8156
subst 8142 7728 7710 8143 8157
refl 7987
law 8159
subst 8141 168 7710 8158 8160
subst 8119 8120 8000 8140 8161
refl 8116
law 8163
subst 8118 7987 8000 8162 8164
* 1 7989
= 7990 8166
subst 8167 356 5920 6145 7993
subst 7999 8116 8001 8165 8168
subst 7999 8001 7997 8115 8169
subst 7998 7988 7997 8170 7993
+ 5 5753
* 7710 8172
+ 17 1240
* 5920 8174
= 8175 1
+ 5777 7486
+ 8172 8177
+ 5755 7585
+ 8174 8179
= 8180 1
+ 5753 8177
+ 5 8182
+ 1240 8179
+ 17 8184
= 8185 25
= 8184 1
+ 5777 8021
+ 1240 7585
+ 5755 8189
= 8190 7180
refl 8188
law 8192
subst 8191 8021 7995 8025 8193
+ 1240 7180
+ 5755 7148
= 8195 8196
+ 854 8
+ 854 1
+ 5 8199
= 8198 8200
all 8201
spec 34 5753 987
spec 8202 5777 8203
spec 8197 7486 8204
subst 8187 8188 7996 8194 8205
refl 8183
law 8207
subst 8186 8182 7996 8206 8208
+ 8174 1
+ 17 7148
= 8210 8211
spec 5018 5753 5019
spec 8212 8177 8213
subst 8181 8183 7997 8209 8214
* 51 8172
* 17 8172
+ 8216 8217
* 51 8174
* 112 8174
+ 8219 8220
= 8221 1
+ 8172 8217
+ 8174 8220
= 8224 8210
= 8220 1
+ 69 7621
* 112 1240
+ 406 8228
= 8229 1
+ 5777 7621
+ 5755 8228
= 8232 7180
= 8228 1
* 5777 112
spec 7254 112 7255
* 406 127
= 8237 5616
refl 7631
law 8239
subst 8238 69 5777 7387 8240
= 1 8237
spec 7529 112 7530
subst 8242 7631 7621 8243 8240
subst 8234 7631 8235 8241 8244
subst 8234 8235 7486 8236 8245
refl 8231
law 8247
subst 8233 7621 7486 8246 8248
+ 1 8228
= 8229 8250
refl 8227
law 8252
subst 8251 69 5777 7387 8253
subst 8230 8231 8177 8249 8254
* 112 25
+ 406 311
= 8256 8257
spec 5978 5 5979
spec 8258 5753 8259
subst 8226 8227 8177 8255 8260
refl 8223
law 8262
subst 8225 8217 8177 8261 8263
+ 1 8220
= 8221 8265
= 8219 1
+ 218 7290
* 51 1240
+ 1451 8269
= 8270 1
+ 5 7290
+ 17 8269
= 8273 25
spec 56 5753 987
refl 8272
law 8276
subst 8274 7290 5753 8275 8277
+ 1 8269
= 8270 8279
refl 8268
law 8281
subst 8280 218 5 6569 8282
subst 8271 8272 8172 8278 8283
spec 6576 5753 6582
subst 8267 8268 8172 8284 8285
refl 8218
law 8287
subst 8266 8216 8172 8286 8288
subst 8222 8223 8178 8264 8289
spec 8137 8172 8138
subst 8176 8218 8178 8290 8291
subst 8176 8178 7997 8215 8292
* 7710 908
* 5920 7832
= 8295 6656
= 7832 1
* 5920 5
* 5260 17
= 8299 1
+ 218 148
+ 1451 146
= 8302 1
+ 5 148
+ 17 146
= 8305 25
refl 8304
law 8307
subst 8306 148 5753 6509 8308
+ 1 146
= 8302 8310
refl 8301
law 8312
subst 8311 218 5 6569 8313
subst 8303 8304 8172 8309 8314
spec 6677 5 6678
subst 8300 8301 8172 8315 8316
= 7832 7116
refl 908
law 8319
subst 8318 356 5920 6145 8320
subst 8297 8298 8172 8317 8321
refl 8294
law 8323
subst 8296 908 8172 8322 8324
* 1 7832
= 7984 8326
refl 7978
law 8328
subst 8327 168 7710 8158 8329
subst 7986 8294 8173 8325 8330
subst 7986 8173 7997 8293 8331
subst 7986 7997 7988 8171 8332
subst 7986 7988 1560 7994 8333
subst 7985 7978 1560 8334 8329
* 3257 1
= 8336 7858
= 1 7981
= 7981 1
* 569 356
* 8340 1560
* 576 618
* 8342 3257
* 1 3257
= 8343 8344
* 576 1
= 8346 7915
spec 66 569 987
spec 8347 356 8348
refl 8341
law 8350
subst 8345 8340 1560 8349 8351
= 1 8343
* 8342 1
* 576 628
= 8354 8355
* 747 5
* 8357 1
* 747 59
= 8358 8359
all 8360
spec 86 569 987
spec 8361 356 8362
spec 8356 1560 8363
subst 8353 8341 7979 8364 8351
subst 8339 8341 7799 8352 8365
refl 7979
law 8367
subst 8338 7979 7799 8366 8368
refl 7800
law 8370
subst 8337 7799 7979 8369 8371
subst 7983 1560 7978 8335 8372
* 7832 1
* 2144 8374
* 7984 8346
= 8375 8376
* 2190 59
* 747 1
* 625 8379
= 8378 8380
all 8381
* 3859 59
* 2415 70
= 8383 8384
all 8385
all 8386
spec 412 168 987
spec 8387 569 8388
spec 8382 908 8389
spec 8377 7841 8390
subst 7977 7980 7800 8373 8391
refl 7862
law 8393
subst 7976 7862 7800 8392 8394
refl 7856
law 8396
subst 7975 7800 7862 8395 8397
subst 7861 7864 7847 7973 8398
+ 7853 1
= 7854 8400
refl 7852
law 8402
subst 8401 7798 7801 987 8403
subst 7855 7856 7847 8399 8404
+ 7834 1
* 3258 8406
+ 7853 7951
= 8407 8408
* 7822 8
+ 7823 7957
= 8410 8411
all 8412
spec 74 1561 987
spec 8413 7842 8414
spec 8409 1 8415
subst 7850 7852 7847 8405 8416
mp 7848 7849 8417
intro 8418
mp 7840 7844 8419
intro 8420
mp 7831 987 8421
intro 8422
gen 8423
mp 7804 7820 8424
intro 8425
dne 8426
mp 7797 987 8427
intro 8428
gen 8429
mp 7689 7788 8430
intro 8431
dne 8432
mp 7686 987 8433
intro 8434
gen 8435
mp 435 987 8436
intro 8437
dne 8438
intro 8439
intro 8440
intro 8441
intro 8442
gen 8443
gen 8444
gen 8445
gen 8446
mp 458 7676 8447
intro 8448
* 5748 69
= 8450 1
* 112 83
* 112 69
* 127 8453
= 8454 1
* 112 6080
* 146 148
= 1 8457
spec 8056 70 8057
refl 408
law 8460
subst 8458 408 8456 8459 8461
= 8454 5624
= 8453 1
* 17 148
= 1 8465
= 8465 1
= 8465 70
refl 6080
law 8469
subst 8468 70 7116 7240 8470
subst 8467 7619 7482 7640 8471
subst 8466 6080 7482 8472 8470
* 17 64
= 8026 1
* 1 69
= 8035 59
refl 8476
law 8478
subst 8477 69 5777 7387 8479
* 7116 5
spec 7232 5 7233
* 70 5
= 8047 7116
refl 8483
law 8485
subst 8484 70 7116 7240 8486
= 1 8047
spec 7215 5 7245
subst 8488 8483 8474 8489 8486
subst 8475 8483 8481 8487 8490
subst 8475 8481 8476 8482 8491
subst 8475 8476 7482 8480 8492
= 8453 311
refl 83
law 8495
subst 8494 59 64 7208 8496
subst 8464 8474 7482 8493 8497
subst 8464 7482 6080 8473 8498
refl 8452
law 8500
subst 8463 83 6080 8499 8501
subst 8455 8456 408 8462 8502
spec 6483 59 6486
subst 8451 8452 408 8503 8504
gen 8505
gen 8506
gen 8507
gen 8508
mp 413 8449 8509
intro 8510
spec 395 1 987
mp 302 8512 987
* 168 1
* 17 7113
s 8515
= 8514 8516
imp 8517 89
all 8518
imp 8519 89
s 59
* 6 8521
= 8522 399
spec 8518 8521 987
s 64
* 193 8525
* 1 1
* 1 8527
s 8528
= 8526 8529
subst 1831 5 193 987 1833
* 6 5
s 8532
* 1815 8533
= 8534 1
+ 8527 8528
+ 8527 8536
+ 8527 8537
+ 1 8538
+ 1 8539
+ 1 8540
+ 51 8541
+ 51 8542
* 193 193
* 193 8544
s 8545
* 6 6
* 6 8547
s 8548
= 1 8549
= 8549 1
+ 8542 51
+ 397 398
+ 397 8553
+ 397 8554
+ 5 8555
+ 5 8556
+ 5 8557
+ 51 8558
+ 8559 51
= 8560 1
+ 8541 51
+ 51 8562
+ 8558 51
+ 51 8564
= 8565 289
= 8564 1
+ 51 8540
+ 1 8568
spec 6612 8540 6614
+ 8540 51
+ 1 8571
+ 8557 51
+ 5 8573
= 8574 8
= 8573 1
+ 51 8539
+ 1 8577
spec 6612 8539 6614
+ 8539 51
+ 1 8580
+ 8556 51
+ 5 8582
= 8583 8
= 8582 1
+ 51 8538
+ 1 8586
spec 6612 8538 6614
+ 8538 51
+ 1 8589
+ 8555 51
+ 5 8591
= 8592 8
= 8591 1
+ 51 8537
+ 8527 8595
+ 397 289
+ 397 1
+ 51 8598
= 8597 8599
+ 7113 8
+ 7113 1
+ 5 8602
= 8601 8603
all 8604
spec 34 8527 987
spec 8605 51 8606
spec 8600 8537 8607
+ 8537 51
+ 8527 8609
+ 8554 51
+ 397 8611
= 8612 8598
= 8611 1
+ 51 8536
+ 8527 8615
spec 8600 8536 8607
+ 8536 51
+ 8527 8618
+ 8553 51
+ 397 8620
= 8621 8598
= 8620 1
+ 51 8528
+ 8527 8624
spec 8600 8528 8607
+ 8528 51
+ 8527 8627
+ 398 51
+ 397 8629
= 8630 8598
+ 398 1
+ 1 398
= 8632 8633
spec 15 8528 987
spec 8634 51 8635
refl 8628
law 8637
subst 8631 8627 8624 8636 8638
+ 8553 1
+ 397 8632
= 8640 8641
+ 7113 5
+ 8643 1
= 8644 8601
all 8645
spec 23 8527 987
spec 8646 8528 8647
spec 8642 51 8648
subst 8623 8628 8625 8639 8649
subst 8623 8625 8615 8626 8650
refl 8619
law 8652
subst 8622 8618 8615 8651 8653
+ 8554 1
+ 397 8640
= 8655 8656
spec 8646 8536 8647
spec 8657 51 8658
subst 8614 8619 8616 8654 8659
subst 8614 8616 8595 8617 8660
refl 8610
law 8662
subst 8613 8609 8595 8661 8663
+ 8555 1
+ 397 8655
= 8665 8666
spec 8646 8537 8647
spec 8667 51 8668
subst 8594 8610 8596 8664 8669
subst 8594 8596 8586 8608 8670
refl 8590
law 8672
subst 8593 8589 8586 8671 8673
+ 8556 1
+ 5 8665
= 8675 8676
spec 22 8538 5061
spec 8677 51 8678
subst 8585 8590 8587 8674 8679
subst 8585 8587 8577 8588 8680
refl 8581
law 8682
subst 8584 8580 8577 8681 8683
+ 8557 1
+ 5 8675
= 8685 8686
spec 22 8539 5061
spec 8687 51 8688
subst 8576 8581 8578 8684 8689
subst 8576 8578 8568 8579 8690
refl 8572
law 8692
subst 8575 8571 8568 8691 8693
+ 8558 1
+ 5 8685
= 8695 8696
spec 22 8540 5061
spec 8697 51 8698
subst 8567 8572 8569 8694 8699
subst 8567 8569 8542 8570 8700
refl 8563
law 8702
subst 8566 8562 8542 8701 8703
+ 8559 1
+ 51 8695
= 8705 8706
spec 7163 8541 7164
spec 8707 51 8708
subst 8561 8563 8543 8704 8709
s 8542
= 1 8560
+ 8542 0
s 8713
+ 8559 0
s 8715
= 8716 193
add0 8542
law 8718
refl 8714
law 8720
subst 8717 8713 8542 8719 8721
addS 8542 0
law 8723
subst 8561 8714 8711 8722 8724
refl 8552
law 8726
subst 8712 8552 8711 8725 8727
= 8549 193
= 8548 1
+ 1 8527
+ 1 8731
+ 51 8732
* 289 8733
+ 5 397
+ 5 8735
+ 51 8736
* 5279 8737
= 8738 1
+ 1 8537
+ 8733 8740
+ 5 8554
+ 8737 8742
= 8743 1
+ 8732 8740
+ 51 8745
+ 8736 8742
+ 51 8747
= 8748 289
= 8747 1
+ 8731 8740
+ 1 8751
+ 8735 8742
+ 5 8753
= 8754 8
= 8753 1
+ 8527 8740
+ 1 8757
+ 397 8742
+ 5 8759
= 8760 8
+ 397 8
+ 5 8598
= 8762 8763
spec 8605 1 8606
spec 8764 8537 8765
refl 8758
law 8767
subst 8761 8757 8539 8766 8768
+ 8735 1
= 8770 8763
spec 22 8527 5061
spec 8771 8740 8772
subst 8756 8758 8540 8769 8773
refl 8752
law 8775
subst 8755 8751 8540 8774 8776
+ 8736 1
+ 5 8770
= 8778 8779
spec 22 8731 5061
spec 8780 8740 8781
subst 8750 8752 8541 8777 8782
refl 8746
law 8784
subst 8749 8745 8541 8783 8785
+ 8737 1
+ 51 8778
= 8787 8788
spec 7163 8732 7164
spec 8789 8740 8790
subst 8744 8746 8542 8786 8791
* 51 8733
* 1 8733
+ 8793 8794
* 51 8737
* 5 8737
+ 8796 8797
= 8798 1
+ 8733 8794
+ 8737 8797
= 8801 8787
= 8797 1
* 1 8732
+ 52 8804
* 5 8736
+ 889 8806
= 8807 1
+ 1 8804
+ 5 8806
= 8810 8
= 8806 1
* 1 8731
+ 8527 8813
* 5 8735
+ 397 8815
= 8816 8598
* 5 8
+ 397 59
= 8818 8819
spec 73 1 5165
spec 8820 8527 8821
refl 8814
law 8823
subst 8817 8813 8536 8822 8824
spec 8820 8731 8821
subst 8812 8814 8537 8825 8826
refl 8809
law 8828
subst 8811 8804 8537 8827 8829
+ 1 8806
= 8807 8831
refl 8805
law 8833
subst 8832 52 1 5173 8834
subst 8808 8809 8740 8830 8835
spec 5180 8732 5181
subst 8803 8805 8740 8836 8837
refl 8800
law 8839
subst 8802 8794 8740 8838 8840
+ 1 8797
= 8798 8842
= 8796 1
* 51 8732
+ 1017 8845
* 51 8736
+ 1017 8847
= 8848 1
+ 51 8845
+ 51 8847
= 8851 289
= 8847 1
* 51 8731
+ 55 8854
* 51 8735
+ 218 8856
= 8857 1
+ 1 8854
+ 5 8856
= 8860 8
= 8856 1
* 51 8527
+ 55 8863
* 51 397
+ 218 8865
= 8866 1
+ 1 8863
+ 5 8865
= 8869 8
spec 56 8527 987
refl 8868
law 8872
subst 8870 8863 8527 8871 8873
+ 1 8865
= 8866 8875
refl 8864
law 8877
subst 8876 55 1 5683 8878
subst 8867 8868 8731 8874 8879
spec 6580 1 6581
spec 6579 8527 8881
subst 8862 8864 8731 8880 8882
refl 8859
law 8884
subst 8861 8854 8731 8883 8885
+ 1 8856
= 8857 8887
refl 8855
law 8889
subst 8888 55 1 5683 8890
subst 8858 8859 8732 8886 8891
spec 6579 8731 8881
subst 8853 8855 8732 8892 8893
refl 8850
law 8895
subst 8852 8845 8732 8894 8896
+ 1 8847
= 8848 8898
refl 8846
law 8900
subst 8899 1017 51 1018 8901
subst 8849 8850 8733 8897 8902
spec 7308 8732 7309
subst 8844 8846 8733 8903 8904
refl 8795
law 8906
subst 8843 8793 8733 8905 8907
subst 8799 8800 8741 8841 8908
spec 5283 1 5284
spec 5282 8733 8910
subst 8739 8795 8741 8909 8911
subst 8739 8741 8542 8792 8912
* 289 8544
* 5279 8547
= 8915 5280
= 8547 1
* 289 289
* 5279 5279
= 8919 1
+ 289 8731
spec 7162 8731 7754
* 1 289
+ 7306 8923
* 51 5279
* 5 5279
+ 8925 8926
= 8927 1
+ 289 8923
+ 5279 8926
= 8930 7161
= 8926 1
+ 52 8527
+ 889 397
+ 1 397
= 8934 8935
refl 8933
law 8937
subst 8936 52 1 5173 8938
spec 5180 1 5181
subst 8932 8933 8731 8939 8940
refl 8929
law 8942
subst 8931 8923 8731 8941 8943
+ 1 8926
= 8927 8945
= 8925 1
+ 1017 218
= 8948 1
+ 51 55
+ 51 218
= 8951 289
refl 8950
law 8953
subst 8952 55 1 5683 8954
+ 1 218
= 8948 8956
refl 7307
law 8958
subst 8957 1017 51 1018 8959
subst 8949 8950 289 8955 8960
spec 7308 1 7309
subst 8947 7307 289 8961 8962
refl 8924
law 8964
subst 8946 7306 289 8963 8965
subst 8928 8929 8921 8944 8966
spec 5282 289 8910
subst 8920 8924 8921 8967 8968
subst 8920 8921 8733 8922 8969
* 289 193
* 5279 6
= 8972 5280
refl 8971
law 8974
subst 8973 193 289 7777 8975
* 1 6
= 8547 8977
refl 8544
law 8979
subst 8978 193 289 7777 8980
subst 8917 8971 8918 8976 8981
subst 8917 8918 8733 8970 8982
refl 8914
law 8984
subst 8916 8544 8733 8983 8985
* 1 8547
= 8548 8987
refl 8545
law 8989
subst 8988 193 289 7777 8990
subst 8730 8914 8734 8986 8991
subst 8730 8734 8542 8913 8992
refl 8546
law 8994
subst 8729 8545 8542 8993 8995
subst 8551 8711 8552 8728 8996
subst 8551 8552 8543 8710 8997
subst 8550 8546 8543 8998 8995
+ 51 289
+ 51 8731
* 9000 9001
+ 51 5279
+ 51 8735
* 9003 9004
= 9005 1
+ 1 8740
+ 51 9007
+ 9001 9008
+ 5 8742
+ 51 9010
+ 9004 9011
= 9012 1
+ 8731 9008
+ 51 9014
+ 8735 9011
+ 51 9016
= 9017 289
= 9016 1
+ 8527 9008
+ 1 9020
+ 397 9011
+ 5 9022
= 9023 8
= 9022 1
+ 8527 9007
+ 51 9026
+ 397 9010
+ 51 9028
= 9029 289
= 9028 1
spec 8764 8740 8765
subst 9031 8758 8540 8769 9032
refl 9027
law 9034
subst 9030 9026 8540 9033 9035
spec 8600 9007 8607
subst 9025 9027 8568 9036 9037
refl 9021
law 9039
subst 9024 9020 8568 9038 9040
spec 8771 9008 8772
subst 9019 9021 8569 9041 9042
subst 9019 8569 8542 8570 9043
refl 9015
law 9045
subst 9018 9014 8542 9044 9046
+ 9004 1
+ 51 8770
= 9048 9049
spec 7163 8731 7164
spec 9050 9008 9051
subst 9013 9015 8543 9047 9052
* 51 9001
* 289 9001
+ 9054 9055
* 51 9004
* 5279 9004
+ 9057 9058
= 9059 1
+ 9001 9055
+ 9004 9058
= 9062 9048
= 9058 1
+ 1 8536
+ 9001 9065
+ 5 8553
+ 9004 9067
= 9068 1
+ 8731 9065
+ 51 9070
+ 8735 9067
+ 51 9072
= 9073 289
= 9072 1
+ 8527 9065
+ 1 9076
+ 397 9067
+ 5 9078
= 9079 8
spec 8764 8536 8765
refl 9077
law 9082
subst 9080 9076 8740 9081 9083
spec 8771 9065 8772
subst 9075 9077 9007 9084 9085
refl 9071
law 9087
subst 9074 9070 9007 9086 9088
spec 9050 9065 9051
subst 9069 9071 9008 9089 9090
* 1 9001
+ 9054 9092
* 5 9004
+ 9057 9094
= 9095 1
+ 9001 9092
+ 9004 9094
= 9098 9048
= 9094 1
+ 52 8813
+ 889 8815
= 9102 1
+ 1 8813
+ 5 8815
= 9105 8
refl 9104
law 9107
subst 9106 8813 8536 8822 9108
+ 1 8815
= 9102 9110
refl 9101
law 9112
subst 9111 52 1 5173 9113
subst 9103 9104 9065 9109 9114
spec 5180 8731 5181
subst 9100 9101 9065 9115 9116
refl 9097
law 9118
subst 9099 9092 9065 9117 9119
+ 1 9094
= 9095 9121
= 9057 1
+ 1017 8854
+ 1017 8856
= 9125 1
+ 51 8854
+ 51 8856
= 9128 289
refl 9127
law 9130
subst 9129 8854 8731 8883 9131
= 9125 8887
refl 9124
law 9134
subst 9133 1017 51 1018 9135
subst 9126 9127 9001 9132 9136
spec 7308 8731 7309
subst 9123 9124 9001 9137 9138
refl 9093
law 9140
subst 9122 9054 9001 9139 9141
subst 9096 9097 9066 9120 9142
spec 5282 9001 8910
subst 9064 9093 9066 9143 9144
subst 9064 9066 9008 9091 9145
refl 9061
law 9147
subst 9063 9055 9008 9146 9148
+ 1 9058
= 9059 9150
refl 9056
law 9152
subst 9151 9054 9001 9139 9153
subst 9060 9061 9009 9149 9154
* 9003 1
+ 55 5280
= 9156 9157
spec 5283 289 5284
spec 9158 9001 9159
subst 9006 9056 9009 9155 9160
subst 9006 9009 8543 9053 9161
* 193 1
s 9163
* 9000 9164
* 9003 8533
= 9166 9156
= 8533 1
+ 8731 51
+ 8735 51
= 9170 1
+ 51 8527
+ 1 9172
spec 6612 8527 6614
+ 8527 51
+ 1 9175
+ 397 51
+ 5 9177
= 9178 8
= 8598 8935
spec 15 8527 987
spec 9180 51 9181
refl 9176
law 9183
subst 9179 9175 9172 9182 9184
spec 8771 51 8772
subst 9171 9176 9173 9185 9186
subst 9171 9173 9001 9174 9187
s 8731
= 1 9170
+ 8731 0
s 9191
+ 8735 0
s 9193
= 9194 193
add0 8731
law 9196
refl 9192
law 9198
subst 9195 9191 8731 9197 9199
addS 8731 0
law 9201
subst 9171 9192 9189 9200 9202
refl 9169
law 9204
subst 9190 9169 9189 9203 9205
= 8533 193
= 8532 1
* 289 1
* 5279 5
= 9210 1
+ 55 8527
+ 218 397
= 9213 8935
refl 9212
law 9215
subst 9214 55 1 5683 9216
spec 5282 1 8910
subst 9211 9212 8731 9217 9218
= 8532 64
refl 9163
law 9221
subst 9220 193 289 7777 9222
subst 9208 9209 8731 9219 9223
refl 9164
law 9225
subst 9207 9163 8731 9224 9226
subst 9168 9189 9169 9206 9227
subst 9168 9169 9001 9188 9228
refl 9165
law 9230
subst 9167 9164 9001 9229 9231
* 1 8533
= 8534 9233
s 193
= 1815 1
+ 289 51
+ 5279 51
= 9238 1
+ 51 7758
+ 51 7726
= 9241 289
refl 9240
law 9243
subst 9242 7758 289 7760 9244
spec 7162 51 7754
subst 9239 9240 9000 9245 9246
s 289
= 1 9238
+ 289 0
s 9250
+ 5279 0
s 9252
= 9253 193
add0 289
law 9255
refl 9251
law 9257
subst 9254 9250 289 9256 9258
addS 289 0
law 9260
subst 9239 9251 9248 9259 9261
refl 9237
law 9263
subst 9249 9237 9248 9262 9264
= 1815 193
refl 9235
law 9267
subst 9266 193 289 7777 9268
subst 9236 9248 9237 9265 9269
subst 9236 9237 9000 9247 9270
* 9235 9164
refl 9272
law 9273
subst 9234 9235 9000 9271 9274
subst 8535 9165 9002 9232 9275
subst 8535 9002 8543 9162 9276
subst 8535 8543 8546 8999 9277
subst 8530 193 5 8531 9278
mp 8523 8524 9279
intro 9280
mp 8520 987 9281
intro 9282
gen 9283
mp 196 8513 9284
intro 9285
dne 9286
intro 9287
gen 9288
mp 405 8511 9289
intro 9290
spec 198 1 987
= 0 1
imp 9293 89
imp 302 9294
spec 189 0 987
spec 9295 1 9296
mp 302 9297 987
subst 3867 1 0 987 3990
mp 9293 9298 9299
intro 9300
mp 192 9292 9301
intro 9302
gen 9303
mp 396 9291 9304
intro 9305
imp 383 89
all 9307
= 3652 17
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 673 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
* 193 5
spec 373 9319 987
spec 9318 17 9320
imp 681 89
all 9322
imp 9323 89
spec 9322 1 987
imp 3659 681
* 438 1
+ 9327 5
= 9328 569
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 1184 9333
imp 9334 89
imp 9335 1193
all 9336
= 376 576
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 242 9342
imp 9343 89
= 576 244
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 242 9349
imp 9350 89
imp 9344 9351
all 9352
all 9353
spec 387 112 987
spec 9354 17 9355
spec 9337 5 9356
spec 9326 1 9357
mp 383 9358 987
mp 251 9325 9359
intro 9360
mp 9324 987 9361
intro 9362
gen 9363
mp 9308 9321 9364
intro 9365
dne 9366
gen 9367
gen 9368
gen 9369
mp 394 9306 9370
intro 9371
mp 382 987 3798
intro 9373
dne 9374
mp 242 987 9375
mp 380 987 987
intro 9377
intro 9378
mp 382 987 9379
intro 9380
dne 9381
spec 521 1 987
= 252 1
= 1 3811
subst 9385 376 127 987 3822
subst 9384 376 244 3823 9386
mp 245 9383 9387
intro 9388
mp 523 987 9389
intro 9390
gen 9391
mp 379 9382 9392
intro 9393
dne 9394
mp 248 9376 9395
intro 9396
intro 9397
gen 9398
gen 9399
gen 9400
gen 9401
mp 388 9372 9402
intro 9403
= 362 168
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 360 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 372 9414
all 9415
= 7 168
imp 9417 89
all 9418
imp 9419 89
+ 8514 5
= 9421 0
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
ind 372
+ 58 0
= 9433 0
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 293 9438
imp 9439 89
spec 9429 0 987
mp 293 987 7691
* 193 0
+ 9443 0
= 9444 0
spec 9435 0 987
* 6 0
+ 9447 0
= 9448 1
mul0 193
law 9450
add0 9443
law 9452
subst 9449 9443 0 9451 9453
mp 9445 9446 9454
intro 9455
mp 9437 9442 9456
intro 9457
mp 9440 9441 9458
intro 9459
mp 9431 9432 9460
+ 628 5
= 9462 356
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 6781 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
mp 366 987 987
intro 9473
intro 9474
mp 368 987 9475
intro 9476
dne 9477
+ 3863 5
= 9479 618
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 6872 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
= 6 356
imp 9490 89
= 1495 618
imp 9492 89
all 9493
imp 9494 89
+ 628 168
= 9496 356
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
spec 9487 6 987
imp 7725 89
= 1500 5
imp 9506 89
all 9507
imp 9508 89
imp 9505 9509
imp 1546 9510
spec 210 6 987
spec 9511 356 9512
mp 2964 9513 987
mp 9491 9514 987
mp 9495 987 9515
+ 361 6
= 9517 168
spec 9498 1 987
+ 625 168
= 9520 1
s 362
s 3845
= 9523 193
refl 9522
law 9525
subst 9524 362 17 987 9526
addS 361 5
law 9528
subst 9521 9522 168 9527 9529
mp 9518 9519 9530
intro 9531
mp 9500 9516 9532
intro 9533
mp 9503 9504 9534
intro 9535
mp 9489 987 9536
intro 9537
+ 628 0
= 9539 356
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 4627 9544
imp 9545 89
spec 9487 0 987
spec 293 112 987
mp 4627 987 9548
* 356 193
+ 9550 0
= 9551 168
spec 9541 193 987
+ 4295 0
= 9554 1
+ 361 356
= 4136 1
+ 64 1
+ 64 168
= 9558 9559
= 1 618
= 1 168
refl 6
law 9563
subst 9562 6 356 987 9564
refl 356
law 9566
subst 9561 356 6 9565 9567
+ 58 6
refl 9569
law 9570
subst 9560 6 356 9568 9571
subst 9557 9517 168 9530 9572
mulS 356 1
law 9574
add0 9550
law 9576
subst 9555 9550 9556 9575 9577
subst 9555 9556 168 9573 9578
mp 9552 9553 9579
intro 9580
mp 9543 9549 9581
intro 9582
mp 9546 9547 9583
intro 9584
mp 9489 987 9585
intro 9586
mp 9491 9538 9587
intro 9588
dne 9589
mp 9489 987 9590
intro 9591
gen 9592
mp 365 9478 9593
intro 9594
dne 9595
intro 9596
mp 368 987 4025
intro 9598
dne 9599
mp 360 9597 9600
mp 9472 987 9601
intro 9602
gen 9603
mp 371 987 9604
intro 9605
dne 9606
intro 9607
gen 9608
mp 9416 9461 9609
gen 9610
mp 374 9404 9611
intro 9612
= 8 356
imp 9614 89
all 9615
imp 9616 89
imp 9617 341
imp 302 9618
all 9619
imp 9620 345
imp 9621 89
imp 9622 89
imp 302 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 353 9628
all 9629
= 8 0
imp 9631 89
all 9632
imp 9633 89
imp 9634 341
imp 302 9635
all 9636
imp 9637 200
imp 9638 89
imp 9639 89
imp 302 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
ind 353
= 59 168
imp 9647 89
all 9648
imp 9649 89
imp 9634 9650
imp 302 9651
all 9652
imp 102 89
imp 9653 9654
imp 9655 89
imp 9656 89
imp 293 9657
imp 9658 89
spec 9643 193 987
= 289 0
imp 9661 89
all 9662
imp 9663 89
spec 181 0 987
imp 108 302
imp 298 9666
all 9667
spec 125 51 987
spec 9668 1 9669
spec 9667 0 9670
mp 302 9671 987
mp 9634 9672 987
mp 9664 9665 9673
intro 9674
dne 9675
intro 9676
intro 9677
gen 9678
mp 9653 987 9679
mp 102 9680 3634
intro 9681
mp 9656 9442 9682
intro 9683
mp 9659 9660 9684
intro 9685
mp 9645 9646 9686
= 8 618
imp 9688 89
all 9689
imp 9690 89
imp 9691 341
imp 302 9692
all 9693
imp 692 89
imp 9694 9695
imp 9696 89
imp 9697 89
imp 302 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
* 5 168
= 289 9704
imp 9705 89
all 9706
imp 9707 89
* 17 356
= 59 9709
imp 9710 89
all 9711
imp 9712 89
imp 9617 9713
imp 302 9714
all 9715
= 113 9704
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9716 9721
imp 9722 89
imp 9723 89
imp 9708 9724
imp 9725 89
spec 9701 8977 987
= 289 168
imp 9728 89
all 9729
imp 9730 89
spec 309 1 987
spec 308 6 9732
mp 302 9733 987
spec 293 5 987
mp 9731 9734 9735
mp 9708 987 9736
imp 9562 89
= 70 112
imp 9739 89
all 9740
imp 9741 89
= 70 148
imp 9743 89
all 9744
imp 9745 89
imp 9742 9746
spec 322 1 987
spec 321 5 9748
spec 9747 168 9749
imp 421 473
imp 302 9751
spec 9752 1 987
mp 302 9753 987
spec 324 17 6995
spec 209 168 4401
mp 9617 9756 987
mp 9738 9757 987
mp 360 9755 9758
mp 337 9754 9759
mp 341 9750 9760
mp 9713 987 9761
intro 9762
= 64 9704
spec 9711 5 987
= 7116 9709
subst 3867 1 168 987 3990
* 1 356
= 361 9768
spec 66 168 987
spec 9769 5 9770
subst 9766 168 1 9767 9771
mp 9764 9765 9772
intro 9773
mp 9713 987 9774
intro 9775
mp 9738 9763 9776
intro 9777
dne 9778
intro 9779
intro 9780
gen 9781
mp 9716 987 9782
= 8 9704
imp 9784 89
all 9785
imp 9786 89
spec 2738 1 2739
spec 4568 8977 9788
mp 121 9789 987
spec 332 1 987
spec 331 6 9791
mp 9731 9792 9735
mp 9787 9790 9793
mp 9720 9783 9794
intro 9795
mp 9723 9737 9796
intro 9797
mp 9726 9727 9798
intro 9799
intro 9800
mp 121 987 987
intro 9802
intro 9803
mp 346 987 9804
intro 9805
dne 9806
mp 121 9801 9807
intro 9808
mp 344 987 987
intro 9810
intro 9811
mp 346 987 9812
intro 9813
dne 9814
mp 344 9809 9815
intro 9816
mp 347 987 987
intro 9818
intro 9819
mp 349 987 9820
intro 9821
dne 9822
mp 347 9817 9823
intro 9824
mp 349 987 2921
intro 9826
dne 9827
mp 302 9825 9828
intro 9829
mp 350 9830 987
mp 9703 987 9831
intro 9832
gen 9833
mp 352 987 9834
intro 9835
dne 9836
intro 9837
gen 9838
mp 9630 9687 9839
gen 9840
mp 355 9613 9841
intro 9842
+ 5114 1
= 9844 69
imp 9845 89
all 9846
imp 9847 89
= 25 5114
imp 9849 89
all 9850
imp 9851 89
= 113 1033
imp 9853 89
all 9854
imp 9855 89
+ 1033 1
= 9857 5
imp 9858 89
all 9859
imp 9860 89
imp 9861 121
imp 9856 9862
spec 4569 889 4570
spec 9863 59 9864
= 5 889
spec 4408 889 4409
= 1 5114
refl 889
law 9869
subst 9868 889 5 5137 9870
mp 9866 9867 9871
mp 9852 9865 9872
= 9857 148
imp 9874 89
all 9875
imp 9876 89
imp 302 9877
imp 6803 9878
= 147 5975
imp 9880 89
all 9881
imp 9882 89
imp 108 9883
imp 4619 9884
all 9885
= 2453 112
imp 9887 89
all 9888
imp 9889 89
* 252 17
+ 9891 1
= 9892 148
imp 9893 89
all 9894
imp 9895 89
imp 108 9896
imp 9890 9897
all 9898
all 9899
spec 157 5 987
spec 9900 5 9901
spec 9886 51 9902
spec 9879 1 9903
mp 2956 9904 2958
mp 302 9905 987
mp 9848 9873 9906
intro 9907
gen 9908
gen 9909
mp 333 9843 9910
intro 9911
+ 7728 1
= 9913 7726
imp 9914 89
all 9915
imp 9916 89
= 5844 18
imp 9918 89
all 9919
imp 9920 89
imp 9921 4566
all 9922
spec 166 5 987
spec 9923 1 9924
spec 164 51 9925
= 169 7726
imp 9927 89
all 9928
imp 9929 89
= 9913 168
imp 9931 89
all 9932
imp 9933 89
+ 6127 1
= 9935 356
imp 9936 89
all 9937
imp 9938 89
= 9935 5
imp 9940 89
all 9941
imp 9942 89
imp 1546 9943
imp 9939 9944
+ 5292 1
= 9946 17
imp 9947 89
all 9948
imp 9949 89
= 9946 5
imp 9951 89
all 9952
imp 9953 89
imp 108 9954
imp 9950 9955
all 9956
spec 125 7726 987
spec 9957 6 9958
spec 9945 7758 9959
= 7726 6
imp 7730 9943
spec 110 7726 987
spec 9962 6 9963
subst 9562 6 5279 7747 9564
subst 7730 5279 6 9965 7727
mp 9961 9964 9966
mp 9934 9960 9967
= 7 7726
imp 9969 89
all 9970
imp 9971 89
= 722 168
imp 9973 89
all 9974
imp 9975 89
imp 186 1546
imp 9976 9977
spec 3019 193 3020
spec 9978 7758 9979
mp 173 9980 987
= 193 7758
imp 7757 186
spec 110 193 987
spec 9983 7758 9984
subst 7761 7758 289 7760 7775
subst 7757 289 7758 9986 7777
mp 9982 9985 9987
mp 9972 9981 9988
mp 9930 9968 9989
mp 9917 9926 9990
intro 9991
gen 9992
gen 9993
mp 326 9912 9994
intro 9995
= 5624 406
imp 9997 89
all 9998
imp 9999 89
* 112 64
= 10001 69
spec 9998 64 987
* 127 5777
= 10004 1
* 311 5
* 5975 17
= 10007 7116
refl 10006
law 10009
subst 10008 311 17 987 10010
= 1 10007
spec 6484 1 6485
spec 6010 5 10013
subst 10012 10006 10001 10014 10010
subst 10005 10006 69 10011 10015
mp 10002 10003 10016
intro 10017
mp 10000 987 10018
intro 10019
gen 10020
mp 314 987 10021
intro 10022
dne 10023
intro 10024
gen 10025
gen 10026
gen 10027
mp 323 9996 10028
intro 10029
+ 1017 1
= 10031 69
imp 10032 89
all 10033
imp 10034 89
= 289 1017
imp 10036 89
all 10037
imp 10038 89
= 10031 5
imp 10040 89
all 10041
imp 10042 89
imp 10043 302
imp 10039 10044
spec 9668 1017 9669
spec 10045 59 10046
= 51 1017
= 51 1
imp 10049 302
spec 110 51 987
spec 10050 1017 10051
= 1 1017
refl 1017
law 10054
subst 10053 1017 51 1018 10055
mp 10048 10052 10056
mp 10039 10047 10057
= 10031 148
imp 10059 89
all 10060
imp 10061 89
imp 302 10062
imp 550 10063
= 4638 5975
imp 10065 89
all 10066
imp 10067 89
imp 108 10068
imp 417 10069
all 10070
spec 4653 5 4654
spec 10071 51 10072
spec 10064 1 10073
mp 298 10074 987
mp 302 10075 987
mp 10035 10058 10076
intro 10077
intro 10078
gen 10079
gen 10080
mp 310 10030 10081
intro 10082
imp 97 293
spec 175 0 987
spec 10084 1 10085
mp 97 10086 6763
gen 10087
mp 294 10083 10088
intro 10089
= 51 225
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 223 10095
imp 10096 89
= 51 244
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 242 10102
imp 10103 89
s 6272
+ 10105 1
= 10106 258
imp 10107 89
all 10108
imp 10109 89
+ 263 6272
= 51 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10110 10116
imp 10117 89
imp 10104 10118
imp 236 10119
all 10120
all 10121
imp 10097 89
imp 10122 10123
imp 10124 89
imp 10125 89
imp 10097 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
spec 285 51 987
s 1017
= 217 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 51
= 51 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
* 168 51
s 10147
= 7 10148
imp 10149 89
all 10150
imp 10151 89
* 1 10148
+ 10153 5
= 51 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10152 10159
imp 10160 89
s 5753
+ 10162 1
* 256 51
s 10164
= 10163 10165
imp 10166 89
all 10167
imp 10168 89
* 1 10165
+ 10170 5753
= 51 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10169 10176
imp 10177 89
imp 10161 10178
imp 236 10179
all 10180
all 10181
imp 10146 89
imp 10182 10183
imp 10184 89
imp 10185 89
imp 10146 10186
imp 10187 89
spec 10129 51 987
+ 216 0
= 10190 10133
spec 10135 0 987
= 10190 1
+ 51 51
= 1 10133
= 10133 1
= 1 10194
= 10194 1
+ 51 0
s 10199
= 10200 193
add0 51
law 10202
refl 10200
law 10204
subst 10201 10199 51 10203 10205
addS 51 0
law 10207
subst 10198 10200 216 10206 10208
refl 10194
law 10210
subst 10197 10194 216 10209 10211
= 10133 193
refl 10133
law 10214
subst 10213 1017 51 1018 10215
subst 10196 216 10194 10212 10216
subst 10195 10133 10194 10217 10215
+ 10194 0
add0 10194
law 10220
= 10190 7763
refl 10190
law 10223
subst 10222 216 10194 10212 10224
subst 10193 10219 10194 10221 10225
subst 10193 10194 10133 10218 10226
mp 10191 10192 10227
intro 10228
mp 10137 987 10229
* 0 10133
+ 10231 51
= 51 10232
spec 10141 0 987
= 1 10232
= 10232 1
+ 0 51
spec 3 51 987
= 10232 7758
= 10231 1
* 0 10194
spec 49 10194 987
= 10231 48
refl 10231
law 10244
subst 10243 10133 10194 10217 10245
subst 10240 10241 0 10242 10246
refl 10232
law 10248
subst 10239 10231 0 10247 10249
subst 10236 10237 51 10238 10250
subst 10235 10232 51 10251 10249
mp 10233 10234 10252
intro 10253
mp 10143 10230 10254
intro 10255
mp 10146 987 10256
mp 10182 987 3032
mp 10146 10258 10256
intro 10259
mp 10185 10257 10260
intro 10261
mp 10188 10189 10262
intro 10263
mp 10131 10132 10264
intro 10265
gen 10266
mp 288 10090 10267
intro 10268
spec 3019 1 3020
spec 6757 5 10270
spec 1796 1 1797
mp 108 10272 987
mp 187 10273 987
mp 186 10271 10274
mp 204 10275 987
mp 3001 3002 10276
intro 10277
dne 10278
intro 10279
intro 10280
gen 10281
gen 10282
mp 215 10269 10283
intro 10284
mp 192 9292 987
= 619 112
imp 10287 89
all 10288
imp 10289 89
spec 10288 1 987
+ 618 5
= 10292 1
= 1 133
refl 135
law 10295
subst 10294 135 17 987 10296
subst 4930 17 135 10297 4937
= 10292 128
+ 51 2745
+ 112 193
+ 127 6
= 1 10302
= 10302 1
+ 112 289
+ 127 5279
= 10306 1
+ 51 113
+ 51 2543
= 10309 289
spec 5517 1 5518
refl 10308
law 10312
subst 10310 113 2745 10311 10313
+ 127 289
+ 51 128
= 10315 10316
spec 5529 51 5530
spec 10317 1 10318
subst 10307 10308 10300 10314 10319
= 10302 128
refl 10301
law 10322
subst 10321 193 289 7777 10323
subst 10304 10305 10300 10320 10324
subst 10303 10301 10300 10325 10323
+ 5920 1
+ 5260 5
= 10328 1
+ 5260 1
= 10330 10316
spec 7163 112 7164
spec 10331 1 10332
subst 10329 10308 10300 10314 10333
= 10292 13
refl 722
law 10336
subst 10335 356 5920 6145 10337
subst 10293 10327 10300 10334 10338
subst 10293 10300 10301 10326 10339
subst 10299 193 5 8531 10340
subst 10293 135 17 10298 10341
mp 6752 10291 10342
intro 10343
mp 10290 987 10344
intro 10345
gen 10346
mp 196 10286 10347
intro 10348
dne 10349
mp 6755 987 10350
intro 10351
= 112 1
= 112 113
= 1 6131
refl 7733
law 10356
subst 10355 7733 17 8148 10357
subst 10354 0 1 9299 10358
subst 10353 25 5 987 10359
mp 37 987 10360
intro 10361
dne 10362
mp 6755 987 10363
intro 10364
mp 192 10352 10365
intro 10366
dne 10367
mp 6755 987 10368
intro 10369
gen 10370
mp 107 987 10371
intro 10372
dne 10373
intro 10374
intro 10375
gen 10376
gen 10377
mp 211 10285 10378
intro 10379
imp 186 89
= 8 168
imp 10382 89
all 10383
imp 10384 89
imp 10381 10385
all 10386
imp 206 10387
all 10388
imp 97 89
imp 10390 9634
all 10391
ind 206
mp 97 987 6763
intro 10394
dne 10395
intro 10396
gen 10397
mp 10392 10393 10398
= 25 356
imp 10400 89
all 10401
imp 10402 89
spec 175 1 987
spec 174 17 10404
imp 9695 421
spec 10406 1 987
= 619 6
imp 10408 89
all 10409
imp 10410 89
imp 692 10411
spec 175 17 987
spec 10412 1 10413
mp 121 10414 987
subst 3016 193 5 8531 10415
mp 6755 987 10416
intro 10417
mp 345 10407 10418
mp 337 10405 10419
subst 9691 193 5 8531 10420
mp 10403 987 10421
intro 10422
gen 10423
mp 196 10286 10424
intro 10425
dne 10426
mp 10385 987 10427
intro 10428
spec 97 6 987
subst 9617 0 1 9299 10430
mp 10385 987 10431
intro 10432
mp 192 10429 10433
intro 10434
dne 10435
intro 10436
gen 10437
intro 10438
gen 10439
mp 10389 10399 10440
mp 207 10380 10441
intro 10442
= 193 0
imp 10444 89
= 6 193
imp 10446 89
all 10447
imp 10448 89
imp 10445 10449
imp 198 10450
all 10451
= 0 0
imp 10453 89
= 0 193
imp 10455 89
all 10456
imp 10457 89
imp 10454 10458
ind 198
refl 0
law 10461
mp 10453 987 10462
intro 10463
dne 10464
intro 10465
mp 10459 10460 10466
= 193 193
spec 10447 1 987
refl 193
law 10470
mp 10468 10469 10471
intro 10472
intro 10473
intro 10474
gen 10475
mp 10452 10467 10476
mp 199 10443 10477
intro 10478
mp 186 10271 987
spec 110 1 987
spec 109 5 10481
subst 1831 5 1 987 1833
mp 3867 10482 10483
mp 204 10480 10484
mp 3001 3002 10485
intro 10486
intro 10487
gen 10488
gen 10489
mp 190 10479 10490
intro 10491
nz 1
law 10493
+ 5 193
= 10495 7731
+ 1 6
= 10497 7763
= 6 0
imp 10498 10499
+ 1 168
= 10501 13
= 168 5
imp 10502 10503
all 10504
spec 46 193 987
spec 10505 0 10506
spec 10500 5 10507
+ 17 6
= 10509 1
= 1 7733
refl 7731
law 10512
subst 10511 7731 5 7737 10513
subst 7709 5 7731 10514 987
+ 17 5279
= 10516 1
+ 17 289
= 10518 7719
spec 5370 51 5371
spec 10519 1 10520
subst 10517 6611 7706 7717 10521
= 10509 25
refl 10495
law 10524
subst 10523 193 289 7777 10525
subst 10510 6610 7706 10522 10526
subst 10510 7706 7 7752 10527
subst 10510 7 7731 10515 10528
mp 10496 10508 10529
mp 10444 10494 10530
mp 89 987 10531
intro 10532
gen 10533
mp 179 987 10534
intro 10535
dne 10536
intro 10537
gen 10538
mp 182 10492 10539
intro 10540
spec 9974 1 987
+ 356 5
= 10543 193
= 1 135
refl 25
law 10546
subst 10545 25 5 987 10547
subst 1831 5 25 10548 1833
= 10543 1
+ 51 42
s 25
s 135
= 1 10553
= 10553 1
+ 42 51
+ 5 112
+ 10557 51
= 10558 1
+ 1 7710
spec 6612 17 6614
+ 1 7728
+ 5 6127
= 10563 8
refl 10562
law 10565
subst 10564 7728 7710 8143 10566
+ 10557 1
= 10568 5368
spec 22 17 5061
spec 10569 51 10570
subst 10559 10562 10560 10567 10571
subst 10559 10560 10551 10561 10572
s 42
= 1 10558
+ 42 0
s 10576
+ 10557 0
s 10578
= 10579 193
add0 42
law 10581
refl 10577
law 10583
subst 10580 10576 42 10582 10584
addS 42 0
law 10586
subst 10559 10577 10574 10585 10587
refl 10556
law 10589
subst 10575 10556 10574 10588 10590
= 10553 193
spec 2746 1 2747
refl 10552
law 10594
subst 10592 25 42 10593 10595
subst 10555 10574 10556 10591 10596
subst 10555 10556 10551 10573 10597
subst 10554 10552 10551 10598 10595
+ 5920 5
= 10600 1
+ 51 135
= 10602 289
refl 7719
law 10604
subst 10603 25 42 10593 10605
= 10327 10308
spec 7163 17 7164
spec 10607 1 10608
subst 10601 7719 10551 10606 10609
= 10543 13
refl 169
law 10612
subst 10611 168 7710 8158 10613
subst 10550 7718 10551 10610 10614
subst 10550 10551 10552 10599 10615
subst 10544 25 5 10549 10616
mp 170 10542 10617
intro 10618
mp 9976 987 10619
intro 10620
gen 10621
mp 107 987 10622
intro 10623
dne 10624
intro 10625
gen 10626
gen 10627
mp 176 10541 10628
intro 10629
spec 130 1 987
+ 113 5
= 10632 18
= 5844 113
= 2543 112
imp 10634 10635
= 2385 8
= 2384 5
imp 10637 10638
all 10639
spec 40 113 987
spec 10640 17 10641
spec 10636 5 10642
+ 2543 17
= 10644 1
+ 1 10557
+ 133 5
= 1 10647
= 10647 1
+ 17 127
+ 10650 5
= 10651 1
+ 5 2745
spec 32 112 5386
+ 17 2543
= 10655 25
refl 5368
law 10657
subst 10656 113 2745 10311 10658
+ 10650 1
+ 17 128
= 10660 10661
spec 5018 112 5019
spec 10662 1 10663
subst 10652 5368 10653 10659 10664
subst 10652 10653 10646 10654 10665
= 10647 13
spec 5517 5 5518
refl 159
law 10669
subst 10667 135 10557 10668 10670
subst 10649 10568 10646 10666 10671
subst 10648 159 10646 10672 10670
+ 2745 5
+ 5 127
+ 10675 17
= 10676 1
+ 1 135
+ 5 133
= 10679 8
refl 10678
law 10681
subst 10680 135 10557 10668 10682
+ 10675 1
= 10684 5538
spec 22 112 5061
spec 10685 5 10686
subst 10677 10678 10646 10683 10687
= 10644 42
refl 10632
law 10690
subst 10689 113 2745 10311 10691
subst 10645 10674 10646 10688 10692
subst 10645 10646 159 10673 10693
subst 10645 159 18 987 10694
mp 10633 10643 10695
mp 114 10631 10696
intro 10697
mp 132 987 10698
intro 10699
gen 10700
mp 162 987 10701
intro 10702
dne 10703
intro 10704
gen 10705
gen 10706
gen 10707
mp 167 10630 10708
intro 10709
* 252 112
+ 10711 1
= 10712 146
imp 10713 89
all 10714
imp 10715 89
* 569 127
+ 10717 1
= 10718 10711
imp 10719 89
all 10720
imp 10721 89
+ 5753 5624
+ 10711 10723
= 10724 146
spec 10720 10723 987
+ 1240 64
+ 10717 10727
= 10728 6268
= 1 4899
refl 532
law 10731
subst 10730 532 127 987 10732
subst 3813 127 532 10733 3815
* 4899 5
+ 1240 10735
+ 10717 10736
* 4899 1
= 10737 10738
= 1 2543
refl 113
law 10741
subst 10740 113 17 987 10742
subst 4930 17 113 10743 4937
= 10737 1
+ 5753 854
+ 4943 10746
+ 64 10747
* 532 113
* 4899 2543
= 1 10750
= 10750 1
+ 5 252
* 10753 2745
+ 17 569
* 10755 10675
= 10756 1
+ 64 5753
+ 4943 854
+ 10758 10759
+ 5777 1240
+ 4961 1095
+ 10761 10762
= 10763 1
+ 5753 10759
+ 64 10765
+ 1240 10762
+ 5777 10767
= 10768 5795
+ 1240 4988
+ 4961 7148
= 10770 10771
spec 8202 4943 8203
spec 10772 854 10773
refl 10766
law 10775
subst 10769 10765 10747 10774 10776
+ 10761 1
+ 5777 7148
= 10778 10779
spec 5911 5753 5912
spec 10780 10759 10781
subst 10764 10766 10748 10777 10782
* 5 2745
* 252 2745
+ 10784 10785
* 17 10675
* 569 10675
+ 10787 10788
= 10789 1
+ 10758 10785
+ 10761 10788
= 10792 10778
= 10788 1
+ 5276 10711
+ 5597 10717
= 10796 1
+ 4943 10711
+ 4961 10717
= 10799 4988
spec 5604 112 5605
refl 10798
law 10802
subst 10800 10711 854 10801 10803
+ 1 10717
= 10796 10805
refl 10795
law 10807
subst 10806 5276 4943 5606 10808
subst 10797 10798 10759 10804 10809
* 569 8
+ 5597 5603
= 10811 10812
* 576 8
* 576 5
+ 10815 8346
= 10814 10816
all 10817
spec 74 252 987
spec 10818 1 10819
spec 10813 112 10820
subst 10794 10795 10759 10810 10821
refl 10791
law 10823
subst 10793 10785 10759 10822 10824
+ 1 10788
= 10789 10826
= 10787 1
+ 59 5753
+ 69 1240
= 10830 8022
refl 10829
law 10832
subst 10831 59 64 7208 10833
spec 5128 1 5129
spec 72 112 10835
subst 10828 10829 10758 10834 10836
refl 10786
law 10838
subst 10827 10784 10758 10837 10839
subst 10790 10791 10760 10825 10840
* 10755 1
+ 70 5603
= 10842 10843
* 135 1
+ 311 59
= 10845 10846
all 10847
spec 80 5 987
spec 10848 252 10849
spec 10844 2745 10850
subst 10757 10786 10760 10841 10851
subst 10757 10760 10748 10783 10852
* 10753 113
* 10755 2543
= 10855 10842
refl 10854
law 10857
subst 10856 113 2745 10311 10858
* 1 2543
= 10750 10860
spec 5222 5 5223
refl 10749
law 10863
subst 10861 532 10753 10862 10864
subst 10752 10854 10754 10859 10865
subst 10752 10754 10748 10853 10866
subst 10751 10749 10748 10867 10864
+ 4943 5753
+ 64 10869
+ 854 10870
+ 4961 1240
+ 5777 10872
+ 1095 10873
= 10874 1
+ 854 10869
+ 64 10876
+ 1095 10872
+ 5777 10878
= 10879 5795
= 10878 1
+ 854 5753
+ 4943 10882
+ 1095 1240
+ 4961 10884
= 10885 4988
+ 1095 1
+ 1 1095
= 10887 10888
spec 15 854 987
spec 10889 5753 10890
refl 10883
law 10892
subst 10886 10882 10746 10891 10893
+ 1095 4988
+ 4961 10887
= 10895 10896
+ 1150 8
+ 1150 1
+ 5 10899
= 10898 10900
all 10901
spec 34 854 987
spec 10902 4943 10903
spec 10897 5753 10904
subst 10881 10883 10747 10894 10905
refl 10877
law 10907
subst 10880 10876 10747 10906 10908
+ 1095 5795
+ 5777 10887
= 10910 10911
spec 10902 64 10903
spec 10912 10869 10913
subst 10875 10877 10748 10909 10914
* 532 1
+ 5753 10916
+ 854 10917
+ 1095 10736
= 10919 10887
= 10736 1
+ 64 4943
+ 5753 10922
+ 5777 4961
+ 1240 10924
= 10925 1
+ 5753 4943
+ 64 10927
+ 1240 4961
+ 5777 10929
= 10930 5795
spec 8023 4943 8024
refl 10928
law 10933
subst 10931 10927 10869 10932 10934
+ 1240 5795
= 10936 10779
spec 8202 64 8203
spec 10937 4943 10938
subst 10926 10928 10870 10935 10939
= 10736 7148
= 10735 1
* 10753 1
* 10755 5
= 10944 1
+ 59 5276
+ 69 5597
= 10947 1
+ 64 5276
+ 5777 5597
= 10950 5795
refl 10949
law 10952
subst 10951 5276 4943 5606 10953
= 10947 5610
refl 10946
law 10956
subst 10955 59 64 7208 10957
subst 10948 10949 10922 10954 10958
spec 10844 1 10850
subst 10945 10946 10922 10959 10960
= 10735 64
refl 10916
law 10963
subst 10962 532 10753 10862 10964
subst 10942 10943 10922 10961 10965
refl 10917
law 10967
subst 10941 10916 10922 10966 10968
subst 10921 10923 10870 10940 10969
refl 10918
law 10971
subst 10920 10917 10870 10970 10972
+ 1 10736
= 10737 10974
+ 10711 10917
refl 10976
law 10977
subst 10975 10711 854 10801 10978
subst 10745 10918 10871 10973 10979
subst 10745 10871 10748 10915 10980
subst 10745 10748 10749 10868 10981
subst 10739 113 17 10744 10982
subst 10729 532 127 10734 10983
mp 10725 10726 10984
intro 10985
mp 10722 987 10986
intro 10987
gen 10988
mp 116 987 10989
intro 10990
dne 10991
mp 10716 987 10992
intro 10993
gen 10994
mp 131 987 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 158 10710 11004
intro 11005
+ 252 112
+ 11007 1
= 11008 133
imp 11009 89
all 11010
imp 11011 89
+ 569 127
+ 11013 1
= 11014 11007
imp 11015 89
all 11016
imp 11017 89
+ 11007 8
= 11019 133
spec 11016 8 987
+ 11013 18
= 11022 2745
+ 4899 1
= 11022 11024
= 11022 1
+ 112 252
+ 5 11027
+ 1 11028
+ 532 113
+ 4899 2543
= 1 11031
= 11031 1
+ 10753 2745
+ 10755 10675
= 11035 1
+ 1 11027
+ 5 11037
spec 32 11027 5386
+ 252 2745
+ 5 11040
+ 569 10675
+ 17 11042
= 11043 25
= 11042 1
+ 1 11007
+ 5 11013
= 11047 8
spec 5222 112 5223
refl 11046
law 11050
subst 11048 11007 11027 11049 11051
+ 569 8
+ 5 2465
= 11053 11054
+ 576 8
+ 5 2480
= 11056 11057
all 11058
spec 34 252 987
spec 11059 1 11060
spec 11055 112 11061
subst 11045 11046 11037 11052 11062
refl 11041
law 11064
subst 11044 11040 11037 11063 11065
+ 10755 1
+ 17 2465
= 11067 11068
spec 5018 252 5019
spec 11069 2745 11070
subst 11036 11041 11038 11066 11071
subst 11036 11038 11029 11039 11072
+ 10753 113
+ 10755 2543
= 11075 11067
refl 11074
law 11077
subst 11076 113 2745 10311 11078
+ 1 2543
= 11031 11080
refl 11030
law 11082
subst 11081 532 10753 10862 11083
subst 11033 11074 11034 11079 11084
subst 11033 11034 11029 11073 11085
subst 11032 11030 11029 11086 11083
+ 11027 13
+ 127 569
+ 11089 5070
= 11090 1
+ 1 10753
+ 112 11092
+ 5 10755
+ 127 11094
= 11095 1
+ 112 10753
+ 1 11097
+ 127 10755
+ 5 11099
= 11100 8
+ 127 25
= 11102 10661
spec 5529 5 5530
spec 11103 252 11104
refl 11098
law 11106
subst 11101 11097 11028 11105 11107
spec 5539 10753 5540
subst 11096 11098 11029 11108 11109
+ 252 13
+ 112 11111
+ 569 5070
+ 127 11113
= 11114 128
= 11113 1
+ 1 532
+ 5 4899
= 11118 8
refl 11117
law 11120
subst 11119 532 10753 10862 11121
spec 11055 5 11061
subst 11116 11117 11092 11122 11123
refl 11112
law 11125
subst 11115 11111 11092 11124 11126
+ 11089 1
+ 127 2465
= 11128 11129
+ 532 1
= 11131 5526
all 11132
spec 23 112 987
spec 11133 252 11134
spec 11130 13 11135
subst 11091 11112 11093 11127 11136
subst 11091 11093 11029 11110 11137
+ 11027 8
+ 11089 18
= 11140 11128
refl 11139
law 11142
subst 11141 8 13 5328 11143
+ 1 18
= 11022 11145
refl 11019
law 11147
subst 11146 11007 11027 11049 11148
subst 11026 11139 11088 11144 11149
subst 11026 11088 11029 11138 11150
subst 11026 11029 11030 11087 11151
subst 11025 113 17 10744 11152
subst 11023 532 127 10734 11153
mp 11020 11021 11154
intro 11155
mp 11018 987 11156
intro 11157
gen 11158
mp 116 987 11159
intro 11160
dne 11161
mp 11012 987 11162
intro 11163
gen 11164
mp 131 987 11165
intro 11166
dne 11167
intro 11168
intro 11169
gen 11170
gen 11171
gen 11172
gen 11173
mp 145 11006 11174
intro 11175
= 5537 17
spec 9888 8 987
+ 252 18
= 11179 1
= 11179 13
= 1 2384
subst 11182 2543 112 987 2550
refl 112
law 11184
subst 6950 112 2543 11183 11185
+ 1 10675
+ 2384 5
= 1 11188
= 11188 1
+ 2742 5
= 11191 1
+ 5 3847
spec 32 127 5386
+ 17 532
= 11195 25
spec 5293 1 5294
refl 5538
law 11198
subst 11196 128 3847 11197 11199
+ 2742 1
+ 17 2453
= 11201 11202
spec 5018 127 5019
spec 11203 1 11204
subst 11192 5538 11193 11200 11205
subst 11192 11193 11187 11194 11206
= 11188 13
spec 5293 5 5294
refl 5844
law 11210
subst 11208 2543 10675 11209 11211
subst 11190 10684 11187 11207 11212
subst 11189 5844 11187 11213 11211
+ 127 13
+ 252 5070
= 11216 1
+ 5 2384
= 11218 8
refl 11080
law 11220
subst 11219 2543 10675 11209 11221
all 11055
spec 34 127 987
spec 11223 1 11224
spec 5528 5 11225
subst 11217 11080 11187 11222 11226
= 11179 2453
refl 5537
law 11229
subst 11228 8 13 5328 11230
subst 11180 11215 11187 11227 11231
subst 11180 11187 5844 11214 11232
subst 11181 2543 112 11186 11233
subst 11180 113 17 10744 11234
mp 11177 11178 11235
intro 11236
mp 9890 987 11237
intro 11238
gen 11239
mp 116 987 11240
intro 11241
dne 11242
mp 4566 987 11243
intro 11244
gen 11245
mp 116 987 11246
intro 11247
dne 11248
intro 11249
intro 11250
gen 11251
gen 11252
gen 11253
mp 126 11176 11254
intro 11255
= 7731 1
spec 106 0 987
= 7733 1
subst 11259 5 1 987 7737
mp 11257 11258 11260
intro 11261
intro 11262
gen 11263
gen 11264
mp 111 11256 11265
intro 11266
= 7758 193
spec 100 51 987
= 1 6
subst 11270 193 289 7777 10471
subst 7762 289 193 11271 7760
mp 11268 11269 11272
intro 11273
gen 11274
mp 103 11267 11275
intro 11276
spec 95 1 987
spec 3 1 987
mp 3 11278 11279
intro 11280
gen 11281
mp 98 11277 11282
intro 11283
= 7763 1
spec 90 0 987
mp 11285 11286 7767
intro 11287
gen 11288
mp 93 11284 11289
intro 11290
* 69 193
* 5 193
* 17 11293
= 11292 11294
imp 84 11295
all 11296
* 59 0
* 1 0
* 5 11299
= 11298 11300
ind 84
* 69 0
= 11303 1
* 5 0
* 17 0
= 11306 70
= 1 11305
mul0 1
law 11309
refl 11299
law 11311
subst 11308 11299 0 11310 11312
refl 11305
law 11314
subst 11307 0 11299 11313 11315
= 1 11306
mul0 5
law 11318
subst 11317 11305 0 11319 11315
subst 9293 11305 11300 11316 11320
mul0 59
law 11322
subst 11304 0 11300 11321 11323
mp 11301 11302 11324
* 406 6
= 11326 1
+ 82 69
* 406 5
+ 11329 406
= 11330 1
+ 83 69
+ 8453 406
= 11333 1
+ 59 5
* 17 11335
+ 69 17
* 112 11337
= 11338 311
* 17 6
= 1 11340
mulS 5 1
law 11342
refl 11293
law 11344
subst 11341 11293 11335 11343 11345
refl 11336
law 11347
subst 11339 11335 11293 11346 11348
= 1 11338
+ 69 1
* 112 11351
+ 8453 311
= 11352 11353
spec 5978 59 5979
spec 11354 5 11355
subst 11350 11336 11332 11356 11348
subst 11334 11336 11294 11349 11357
= 11330 7511
refl 11328
law 11360
subst 11359 82 83 987 11361
subst 11331 11332 11294 11358 11362
mulS 69 1
law 11364
subst 11327 11328 11294 11363 11365
intro 11366
gen 11367
mp 11297 11325 11368
gen 11369
gen 11370
mp 87 11291 11371
intro 11372
+ 112 17
* 11374 5
= 11375 1
* 1 18
* 5 11374
= 11378 1
+ 7116 64
+ 5753 5777
= 11381 1
+ 70 64
+ 148 5777
+ 148 1
= 11384 11385
spec 66 1 987
spec 65 5 11387
refl 11383
law 11389
subst 11386 64 59 11388 11390
+ 1 5777
= 11381 11392
spec 65 17 11387
refl 11380
law 11395
subst 11393 7116 70 11394 11396
subst 11382 11383 77 11391 11397
* 5 113
+ 5753 59
= 11399 11400
spec 73 17 5165
spec 11401 5 11402
subst 11379 11380 77 11398 11403
* 11374 1
* 1 11374
= 11405 11406
spec 66 18 987
spec 11407 1 11408
subst 11376 11377 77 11404 11409
gen 11410
gen 11411
gen 11412
mp 81 11373 11413
intro 11414
* 17 10495
* 17 193
+ 69 11417
= 11416 11418
imp 72 11419
all 11420
* 5 7763
+ 59 11305
= 11422 11423
ind 72
* 17 7731
= 11426 1
= 69 1
+ 59 0
+ 69 0
= 11430 11351
refl 11429
law 11432
subst 11431 0 11305 11320 11433
= 1 11430
add0 59
law 11436
subst 11435 11429 59 11437 11433
subst 11428 11429 11423 11434 11438
= 11426 70
refl 11422
law 11441
subst 11440 7763 1 7767 11442
subst 11427 59 11423 11439 11443
mp 11424 11425 11444
* 112 10509
= 11446 1
* 17 9
s 18
* 112 11449
= 11450 1
+ 68 17
* 112 18
+ 11453 112
= 11454 1
+ 71 17
+ 406 148
+ 11457 112
= 11458 1
+ 70 17
+ 69 11460
+ 148 112
+ 406 11462
+ 406 1
= 11463 11464
* 112 6
= 1 11466
mulS 17 1
law 11468
refl 11417
law 11470
subst 11467 11417 11460 11469 11471
refl 11461
law 11473
subst 11465 11460 11417 11472 11474
+ 11457 1
+ 406 11385
= 11476 11477
+ 5748 5
+ 11479 1
+ 5748 8
= 11480 11481
all 11482
spec 23 69 987
spec 11483 70 11484
spec 11478 17 11485
subst 11459 11461 11418 11475 11486
= 11454 2745
refl 11452
law 11489
subst 11488 68 71 987 11490
subst 11455 11456 11418 11487 11491
mulS 17 8
law 11493
subst 11451 11452 11418 11492 11494
= 11446 311
addS 5 1
law 11497
refl 11416
law 11499
subst 11496 10495 9 11498 11500
subst 11447 11448 11418 11495 11501
intro 11502
gen 11503
mp 11421 11445 11504
gen 11505
gen 11506
mp 75 11415 11507
intro 11508
= 11293 9319
imp 65 11510
all 11511
= 11299 48
ind 65
= 11305 1
* 0 5
= 1 11516
spec 49 1 987
refl 48
law 11519
subst 11517 48 0 11518 11520
subst 11515 0 48 11521 11310
mp 11513 11514 11522
= 11340 1
= 11337 1
+ 64 5
* 6 17
= 1 11527
spec 62 1 987
spec 61 5 11529
refl 9319
law 11531
subst 11528 9319 11526 11530 11532
= 11337 42
refl 11335
law 11535
subst 11534 59 64 987 11536
subst 11525 11526 9319 11533 11537
subst 11524 11335 9319 11538 11343
intro 11539
gen 11540
mp 11512 11523 11541
gen 11542
mp 67 11509 11543
intro 11544
* 6 193
+ 11293 193
= 11546 11547
imp 61 11548
all 11549
+ 11299 0
= 9443 11551
ind 61
= 9447 1
+ 11305 0
= 1 11555
add0 11299
law 11557
refl 11551
law 11559
subst 11556 11551 11299 11558 11560
subst 9293 11299 11551 11561 11313
subst 11554 0 11551 11562 9451
mp 11552 11553 11563
* 168 6
= 11565 1
+ 7987 168
= 11567 1
+ 60 6
+ 69 5
+ 11570 168
= 11571 1
+ 60 5
s 11573
+ 11570 17
s 11575
= 11576 1
+ 11335 1
s 11578
+ 11337 5
s 11580
= 11581 1
+ 11335 193
+ 11337 6
= 11584 10497
refl 11583
law 11586
subst 11585 11335 11293 11346 11587
= 1 11584
addS 11335 1
law 11590
subst 11589 11583 11579 11591 11587
subst 11582 11583 11547 11588 11592
= 11576 193
+ 11570 1
+ 11351 5
= 11595 11596
+ 502 1
+ 11464 5
= 11598 11599
all 11600
spec 29 59 987
spec 11601 1 11602
spec 11597 5 11603
refl 11574
law 11605
subst 11594 11573 11578 11604 11606
subst 11577 11579 11547 11593 11607
addS 60 5
law 11609
subst 11572 11574 11547 11608 11610
= 11567 10501
subst 11612 58 60 987 9571
subst 11568 11569 11547 11611 11613
mulS 6 1
law 11615
subst 11566 9569 11547 11614 11616
intro 11617
gen 11618
mp 11550 11564 11619
gen 11620
mp 63 11545 11621
intro 11622
* 51 193
= 11624 193
imp 56 11625
all 11626
* 51 0
= 11628 0
ind 56
mul0 51
law 11631
mp 11629 11630 11632
* 51 6
= 11634 1
+ 55 51
+ 218 51
= 11637 1
+ 55 0
s 11639
+ 218 0
s 11641
= 11642 1
s 55
= 219 193
refl 11644
law 11646
subst 11645 55 1 987 11647
= 11642 193
add0 55
law 11650
refl 11640
law 11652
subst 11649 11639 55 11651 11653
subst 11643 11644 193 11648 11654
addS 55 0
law 11656
subst 11638 11640 193 11655 11657
mulS 51 1
law 11659
subst 11635 11636 193 11658 11660
intro 11661
gen 11662
mp 11627 11633 11663
mp 57 11623 11664
intro 11665
= 889 1
+ 11299 1
+ 11305 5
= 11669 1
= 11669 13
refl 11668
law 11672
subst 11671 11299 0 11310 11673
subst 11670 2 1 11279 11674
mulS 1 0
law 11676
subst 11667 11668 1 11675 11677
gen 11678
mp 54 11666 11679
intro 11680
* 0 193
= 11682 0
imp 49 11683
all 11684
* 0 0
= 11686 0
ind 49
mul0 0
law 11689
mp 11687 11688 11690
* 0 6
= 11692 1
+ 48 0
+ 11516 0
= 11695 1
add0 48
law 11697
subst 11696 48 0 987 11698
mulS 0 1
law 11700
subst 11693 11694 0 11699 11701
intro 11702
gen 11703
mp 11685 11691 11704
mp 50 11681 11705
intro 11706
= 113 25
imp 11708 3844
= 128 8
= 127 5
imp 11710 11711
all 11712
spec 40 17 987
spec 11713 5 11714
spec 11709 1 11715
= 135 1
= 10557 1
spec 14 5 7759
subst 11718 13 8 11719 987
subst 11717 42 8 11720 10593
mp 36 11716 11721
intro 11722
gen 11723
gen 11724
gen 11725
mp 47 11707 11726
intro 11727
+ 17 193
= 11729 10495
imp 11730 37
imp 38 11731
all 11732
= 7731 7763
imp 11734 104
ind 38
subst 11259 7763 1 7767 987
subst 1793 7731 1 11737 10514
intro 11738
mp 11735 11736 11739
= 10552 9
inj 25 8
law 11742
+ 112 6
= 11744 1
subst 11745 10495 9 11498 987
= 1 11744
addS 17 1
law 11748
refl 11729
law 11750
subst 11747 11729 10552 11749 11751
subst 10555 11729 9 11746 11752
mp 11741 11743 11753
mp 36 987 11754
intro 11755
intro 11756
gen 11757
mp 11733 11740 11758
gen 11759
gen 11760
mp 41 11728 11761
intro 11762
+ 112 18
= 11764 1
+ 11374 5
= 11766 1
+ 5070 1
+ 17 112
+ 11769 1
= 11770 5822
spec 5018 17 5019
spec 11771 1 11772
= 11766 13
spec 2746 5 2747
refl 19
law 11776
subst 11774 18 5070 11775 11777
subst 11767 11768 31 11773 11778
= 1 11766
+ 11374 1
= 11781 5821
spec 5846 5 5847
spec 11782 1 11783
subst 11780 19 20 11784 11777
subst 11765 19 31 11779 11785
gen 11786
gen 11787
gen 11788
mp 35 11763 11789
intro 11790
+ 17 13
+ 135 17
= 1 11793
spec 5846 1 5847
spec 5017 5 11795
refl 26
law 11797
subst 11794 26 11792 11796 11798
= 11764 113
refl 20
law 11801
subst 11800 8 13 5328 11802
subst 11765 11792 26 11799 11803
subst 11767 20 26 11804 11784
gen 11805
gen 11806
gen 11807
mp 30 11791 11808
intro 11809
+ 18 193
+ 17 10495
= 11811 11812
imp 21 11813
all 11814
+ 8 0
+ 5 7763
= 11816 11817
ind 21
+ 18 0
= 11820 1
= 18 25
= 1 7731
refl 7763
law 11824
subst 11823 7763 1 7767 11825
refl 8
law 11827
subst 11822 1 7763 11826 11828
add0 8
law 11830
subst 11821 8 11817 11829 11831
mp 11818 11819 11832
+ 11374 6
= 11834 1
s 19
s 11766
= 11837 1
s 20
s 11764
= 11840 1
+ 17 9
+ 112 11449
= 11843 113
= 1 10509
subst 11845 10495 9 11498 10525
refl 11842
law 11847
subst 11844 9 10495 11846 11848
= 1 11843
addS 17 8
law 11851
subst 11850 11842 11839 11852 11848
subst 11841 11842 11812 11849 11853
= 11837 193
refl 11836
law 11856
subst 11855 19 20 987 11857
subst 11838 11839 11812 11854 11858
addS 18 1
law 11860
subst 11835 11836 11812 11859 11861
intro 11862
gen 11863
mp 11815 11833 11864
gen 11865
gen 11866
mp 24 11810 11867
intro 11868
= 10495 7701
imp 14 11870
all 11871
= 7763 2
ind 14
+ 0 5
= 1 11875
refl 2
law 11877
subst 11876 2 1 11279 11878
subst 11257 1 2 11879 7767
mp 11873 11874 11880
= 11449 1
s 13
= 1 7704
spec 11 1 987
spec 10 5 11885
subst 11884 7701 11883 11886 7779
= 11449 193
refl 9
law 11889
subst 11888 8 13 987 11890
subst 11882 11883 7701 11887 11891
subst 10510 9 7701 11892 11498
intro 11893
gen 11894
mp 11872 11881 11895
gen 11896
mp 16 11869 11897
intro 11898
+ 6 193
s 10495
= 11900 11901
imp 10 11902
all 11903
+ 193 0
= 11905 7764
ind 10
+ 6 0
= 11908 1
subst 10446 1 7763 11826 10471
add0 193
law 11911
subst 11909 193 7764 11910 11912
mp 11906 11907 11913
+ 168 6
= 11915 1
s 7
s 7707
= 11918 1
s 9
s 11449
= 11921 193
refl 11920
law 11923
subst 11922 9 10495 11846 11924
= 11918 193
refl 11917
law 11927
subst 11926 7 9 987 11928
subst 11919 11920 11901 11925 11929
addS 6 1
law 11931
subst 11916 11917 11901 11930 11932
intro 11933
gen 11934
mp 11904 11914 11935
gen 11936
mp 12 11899 11937
intro 11938
+ 0 193
= 11940 193
imp 3 11941
all 11942
+ 0 0
= 11944 0
ind 3
add0 0
law 11947
mp 11945 11946 11948
+ 0 6
= 11950 1
s 2
s 11875
= 11953 193
refl 11952
law 11955
subst 11954 2 1 987 11956
addS 0 1
law 11958
subst 11951 11952 193 11957 11959
intro 11960
gen 11961
mp 11943 11949 11962
mp 4 11939 11963"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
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
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0)))))))))) :=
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
